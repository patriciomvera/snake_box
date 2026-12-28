import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10aa13) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c629c51883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235462855)) (.fork (leaf 0x1021e434839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x73066)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e27c4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446784f)) (.fork (leaf 0xee1d439853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e851) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0xd618c2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1b235c64859)) (.fork (leaf 0x15224444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021c434831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x1422744a81d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431823) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da374688cd)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5b036)) (.fork (leaf 0x1762bc558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1141d9)) (.fork (leaf 0x19623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10ea1b)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x20220430841) (leaf 0x131832))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x106a0b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc53837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842f851) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b23544a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10d1e3)) (.fork (leaf 0x10e195) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc78881)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c23646b859)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x106131) (leaf 0x1be35c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3785f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e234467851)) (.fork (leaf 0xf21dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba344668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61d439853) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c861) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45683d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842c851) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5588f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1131c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778ed)) (.fork (leaf 0x17e27c4d897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23646b859)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846e8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x105169) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde19c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16228448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x10616f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f42e83d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x107151) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da39462865)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5589b)) (.fork (leaf 0xda1a432825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca31461845)) (.fork (leaf 0xde1ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43a869) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10815f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021e42c839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd219422825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722c454889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc54839)) (.fork (leaf 0xe619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x104131) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c437851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x121892))) (.fork (.fork (leaf 0x10313d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xde1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea39452865)) (.fork (leaf 0x1422644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7506a)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439865) (leaf 0x12b826))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1762b4558a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0xf61b435863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x2022043e861) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce19c23827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10e1d1)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xf61ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114a27)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23646b899)) (.fork (leaf 0x19224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45a839)) (.fork (leaf 0xd619c31823) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2022043f879) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee19c1b827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3446688d)) (.fork (leaf 0x10416f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1a433863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3746d89b)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e43b869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5382f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc4b837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842e859) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1a432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023e478881)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca33462845)) (.fork (leaf 0xf61ac3184b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4d81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10317b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3a472865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5a034)) (.fork (leaf 0x1762b45582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1722d452895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1c61cc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744c895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043c841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x105177) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10218428821) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1141dd)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3686b) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x2022043f861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619431823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109151) (leaf 0x1422741081d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da39452865)) (.fork (leaf 0x10d197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde14427847) (leaf 0x72064)) (.fork (leaf 0x17a2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b435865) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1b235c6a859)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c457831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434859) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128e57e863d0fd912865b08b1911c229f224fc32709ad127650a89e089371eac5f987a888ef1a5442a44718f5a1c4c3b9446f800e21b441588a088d71bb43778b6e88d30fa431a862a88cf043c5a944659c9e00047284463811a021a230cb550eea1dcc495834b0bee011c5a8445f869a00ac1aa445396aa1dcc5f48770889b32bc658843f8c7e2d5a21ecd3507e634da210cd531aaa0606398873316b206045b0440f9a862e946a2440d9ade35c40d4c1a90ea22d52205cd6107fa358a063c68b018e2d6a083cd211a3e33cc5cf8cf481fb342407e8d0a8017002c68d8d091a161024005844f08a2346c0838cc919b233ac00584510876346c0838d1d1a02340c6798cf519ce335c22f8cc6881333745ce8cde820f342c6848cbf17263302005c461020e114466d844f199a113465e8443195a1034205840f084210f4204800b201a402c61e400b8016312a204c40918b110f621e8c6288431084638440f881e3202205c40b1921103621f8c9e820f1144227843b0886112c6778cf119ba337c66c8cc9199632fc6608cb9194e32640838417081a31e463d8c7518d2085463341079912320c642810708a51186228844f087634146838cf319ea115c6758cd91996117e65b8caf171e32c222bccf519e633745cc8cde88ab115463283e718cd11562068c6888a71b2c5a94451999e0fec668444f8876113465d443b889e114421d8417081a322c6468c8518f231ec63a8c690426319a228c44b1935113e2218ca8889b1134225843f193911362218caa8897324c0018c94888732841f48ca2887f102c21d8c8e8817103c2058c7e881f10842078c6e884310f42108c60887b10f421f900b201230ea21fc00b189110f62048c568877102c20b8c7c8817103c2058c6c881f10842078c5e8843108421d9009200e30e221dc00b188d10862048c54882f102c2068c6a8817103c2058c5c881f103c20b9007200a30da20bc00b1889103e2048c52881b102c62d840d081e400c8008c32881f002c620440d8812313a205c40b081a40148018c34881b002c621440b98a210265a68c4c80172d2461f400980122f9c005440780122f94005440580122f8c005440380122f8400543ff80122f54005400780122f040054005800a2dfc00343fd800a2df400343fb800a2dec0034003800a2de4003400180022ddc00143f380022dd400143e980022dcc00143e780022dc400143e1969e2d2c5b543d9969a2d245b443c196962d3c5b343bf96922d345b243b780162d1c00443b580162d1400443b39682002a1d8cb3500150ea6599800a874f2cbc00543a5965a002a1cecad700150dfe569800a86f72b440054379959e002a1bacacd00150dc6516800a86df28a4005435f91ee001a1adc8f5000d0d664798006867f23c4003433d91de001a19cc8ed000d0c8e4758006864323a4003431f91ce001a18ec8e5000d0c6e4538002863322940014317913e002a18ac89d00150c4e44d800a86231d1c003430f8e8a001a183c743000d0bfe3a0800685f31cfc00342f78e76001a178c739000d0bae39b800685bf1cd400342dd8e02000a16dc6ff00050b6637d800285af19cc00342d58ce2001a169c66f000d0b3e3368006859b19ac00342cb8cd2001a164c667000d0b1e3328006858b198c00342c38cc2001a160c62900050afe31380028573189400142ad8c42001a152c61f000d0a8e30e800684e7186c00342718c32001a133c617000d098e30a800684b3184c00342578c22001a123c60f000d08de2f18002844b177c001421d8bba000a10dc5d9000508662eb8002842b175400142138ba6000a107c0070ba20012106c0070b9e00120ffc0070b9a00120fec0070b9600120fdc0070b9200120f7c0070b8e00120f4c0030b8a00020f3c0030b8600020efc0030b8200020eec0030b7e00020ecc0030b7a00020eac0030b7600020e8c0090b72002a0e7c0090b6a002a0e4c0090b66002a0e3c0090b62002a0e1c0090b5e002a0ccc0090b56002a0cbc5a7001106562d080088327167400441918b0200220c7c52b0011063629480088317149c00441898a4600220c3c40f00110616205800883071024004416b864200120b4c31f0009058e18e800482bb0c6c002414d863200120a5c3170009052618a8004828f0c4c0024145862200120a1c30f0009050616f8000827f0b74000412785b60002092c2d70001039e16a800081cb0b4c00040e1859a0022060c2c9001102c61638008815f0b0c00440ad832e0012055c195000902a60c98004814f064400240a5831e0012051c18d000902860c58004813f0624002408f829a0002045c147000102160a280008107050c00040818282000203fc13f000101f6058800480f702bc0024079815a001203bc0ab000901ce054800480e3029c002406f814a0012036c0a3000901ae050800480d30214000406781060002032c0810001018e03f800080bf01f4000404d80f60002025c079000100ce03b8000806301cc002402f80e20012016c06f000900ae03680048053019c002402780620002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2d8a49ace6d11c639ba11dc23b16b124ce1e0890513c124be5ab8afb12571c643f14923997e0274660491b9a3e348437c86f707c1246675c8ecd1d9e3afc7608eb317a23aaa48ac3e107f60f62486c8c31335242e2f8877491ef1c943d348f586460c7453248f39032205c2d748eb92b223aa478cb570e322d5c57d88750fd123be3f48b5691db1c643f448eb92be0f82474c35b067229a2473c181013a201411d448996c21054244847891cb2d5c57e87e491bf3e242478f8a919b1e9445882ad07c1232e5358c1f14d922fe5a982c905aa1b523f0c7e116ad22c63d082eb0f4922b61cc838f07b122ae44787290f4122a627d845e906b37dc6fc883516ad09161228b58893f2d8c283849e914f2d540d384eb03c51dbe3b78b54835306a43ab8b5a914b2c2c5ab48a396a61b5c16286e38dc60f8244fcaf914622ba244ec14507b1226e26e84e716d9226642f885d10c62d445aa804501e1224e0228b5490ff15f41ec804101f121de0be823a890b121424383d890df02f405f83be909b10d421983be906f2d7446289f515f22092414cb5d132e307c4cc42c596a61b5c16286d2904f14ac1a7482593262d72411c55708361532308c9b30c2226a2410cf8915263e2a40fc9d113aa0f823dec7bd16dd20465b184d5179e133a401cb5b056e066c2e0480196a2000c01f83e101ee03c45c685728fff284c50e8b6e8fbf1a6c4f047d996b2152c2a0823a8f9f37dc12a8df88f9b1f3c3e68b6e8faf2d6c3a9884a8fab2d6c1e0875310a11f0648083c08f1b2d6c432878c8f731ea45f787a68f6f2d8428384d28f33273c4e483e08f1b2d6c3a6867b1112214a3b1ca95152e2dba399ca210e651d466d48dbe8b871d2c2e1474993662ff44d6411382262d4a3a3cb63084e141c384474593362d723a1c8e1158617f23a0c5090e111cfe4d98bff13611cf646c89b08d7b27fc35e473b850a2d6a39cca8118462a1239bc7530e6b1c3c3824733912e2d0a398c72b14f91c262668b628e073ee42018fba8d8327fc360470197720a12308c2c90c211bfe47e89e88dfb238458c89a88df72d4c08ac2bd02291bbe08a8b528cb30f8445f899a8b7f28642df410f96a62e44087409d813a19645a946ed9dc23bd218dc31b07811b467a683ff1e9d1ade7ec86b68d9f2d4c15b810e8d9720445ac46c791aa0f82360c67d11fa27a235fcb5b0d12213a35ec68911fa2792202c4051fc51ade2028fe08d6719f435d468b8e961cac2e54679911e222444c862116b119de5418b608ceb1b645f786da8ce72d645ab8817102119c65b08a7f18622a0a32ecb190cb919be33b862a8cdb234c4d84643964e190a335cb190b7e173c16783e08cd31a244f346678f5e1ecc5b746659f1212247c5466396aa1df43c6876e8cc32b24266465f92962fcc4a4465d91c226a232dc9cb16dd10167ee84051fbd18a63148b528c8b2d6458e88088c4f2d4c30586268c871cbc404463f8f661eb430a85cf07c118e65ac85cd163a173c40682f107c118a63698c010da9189e5a988890cf61b4a312c8fd0bc1188e50a89b08c432d6c11582828c3f287c4f2461d8f4230543d1461b92a2254c5b7461985aa0f8230bcb550eda30543b5461596222c5c5b7461391b22502308c35f07c1183e6fb824b1bf1181e0bf8509040117f64a18c27128117b64628af914cd0a1e1438b5a8b47168c5ae45e996c216c4250428385062d6a2f1c6830c55178650a89ea8bbf22244264585880a161204ec09d0cb62d62146cb5b056e0a322eec28d16b5176e20283e30b09176620984d28baf0ca419283be8bab0f842d788d31291174e049864116b9165e19685968ba3142428587a08b9f26a419089ae8b9b2d6458e88088b970fcc38687048b9305fc23a45c795fa2b8a2e2cb5902e609122e1c72b0f4117061468bbb050d16fe4d88c25135d16f658c89a88b771d2c2c045b995ee2ae459f45b795e22c3c57245b590da21cc5b745b3928a308c4a445b1947e29041e045af92aa253c1f045ad96b6164411881bb050516ae35e8b508b4f284450b8b6e8adb15b45958b588b4326e42d045a593ee27bc5b745a38ae6265c2d0c9bd07c116763608b508b371e942bd8b61084e142c26b45698aca15a42cbc32b077d164e5ac856b0b07026c11d45818e562904382457b8f5630443d24437884e2d8420d8437161215ea2bfc6410c7a2d4407b857d8232046c1ec457b91862a3c534457996b209145d582408aef026c58e8b588aeb0604403809b0ae208ea2b9cb5d13260cf44cb45598ab21f8a2b4cb510aca0fb41df82e7069915965a883ed011a03ba2afc7290e562d642b58b608a6b2d441f6809301dd14c61d183a1077d14ae1c1838907b114a67ff900e88cb119472d452788ca3962292c4651cad148e2328e548a431194729440b881635b228fc40b1ad514762058d688a33102c6b3450f88163592210c4211abd14362108d5c8a0710846ad45018842356227fc4211aad10f621e8d4089eb10f469f44f1887a34f2277c43d1a7513a621e8d3889cb002c69844db88a23362263c45119ad12ee2288cd4895b114466944ab887632da221c443194d12a62218ca48897112c64c44558896325a20bcc8908aa105c63d44a788aa31da184cb4d06110bee5a482fa82c32d240b0415f9692057a02ecb4d00b912964f18c2b13cd)) (q (ReplayFast.packedGroup 6 0x257c72644ef8a4e13bc4c08e3c89df257c72544ad8a4a12b44c08e3a895b257c72444a98a4612a44c08e388953257c72344a7894e14742048d4b0a05129e0d68d7688ab115428c850109de352222ac1ad1ae910362568923081a12a422a84a712c51c7638e8b568bef17dc0238b50885b10b45b08a36952b3ebc2858fb0951328ec3888a42913b3cdc79a889d1e6a0fbc79b489d93f62d72170c00106aa117c44e82e08f7b26ec4db87bd0b41053e1f981b102f2053a457c001120a236c4574a8796b6069c21e48f78f5a23da4b6cb5b111225b220cc3f3083205540a7490b96aa1ec4485408787d202d404d8086932b25b45ad473585ce2d744648af913291cce1f98734801300243994a8596322d8458e8b1f0b922d622f1c3e90bc519ce1158672950700245a1447188e22d52197c32f0939228657d8a3915c516061f985808b770fcc2dd44ab89562d8a3f5c69b08d11aee5a886bb17ee16723f4c9e3181227aa089cb570fd62fe43f4410f821e044a345ca410d15214e4298b5a81670fec059447588ea2d82407c80f16b1202e4058b588fcf1f9c5ab47e58fca2d5a406c80d16b1001e00388a08eeb1dd45aa43cb87962d72540c001115d29fe53f8b6094fb2a1c5b04a7795022d8247cc00511f129d653e8b6094e72a145b0459f880e167a079c0f316a11ae635c8b50909f213c5ad484b90962d6a4ccc99916b929ae4ca8b5c94c700041704997932e2d72517c3ff145d29861f9814e87930f245ae43cd879a2d721e7c3cf16b90f4e1e98b5c88230ffc20843d187a22d7252bc3e9010d03b60768b5081ef03dc5a840ef81de2d42078c0f116a103d607a8b50948b0f9c01a447f88fe2d8223ec47d16c111ee23d8b608a5b100c29641e383c62d5203ac00300e907960f28b5489ab13545b144cf899e2d8a269c4d316c513462688b6294870fcc382423f847e2d62120c24116b108f611e8b5885a3001c168424384862d6226bc4d716c51dc63b88b548ed71dac5aa47738ee62d523b6c76d16a928f62038b3e945b00245a1485190a22d6a515c7e316ad04360868b528217042c5a9428985122d6a145c28b16b517062e08b5a8db31b645a9462b87d218aa36ec6dd16a51b4e3698b528db71b6c5a946d58daa2d4a4edc85316b51b5e36b8b528b5321245ad4491801216a2245c48b09222db2278c72916b1112e55a88a514cd102627884091a5234ac6908d1f020e276c2048d29020e347c6908d2b0dca2d4c6858d0f19f2112c66e80c719bd276e5a8812116a634246878cf9089612ee66e869919bd10264ed84bb1a16342420484bb1a1228b44ed8a2b089633ec67084ad12461034254845512c6129c6398b8518e928b625d8d0913b62d4467a8cf91456112a204ccf319f210242254a2b99ba02ec66f4a299e1a1e647874a2396b6212c60c884e83c307845aa4a2193f21a242524a1b86620ccc1df4a0f96a2217c31e85aa8b7b23842de4a0d93c230a44f34a0996c625a42694a059b461ed46d24949943e23f44a448ff883e0efa303c0090b1e16a2014c0310052181a088c11116a517961f388ff0c1217924b1c963190d12ee25d8d128eaf1d5c7e94a038eae3f424edc4bb1a2910362068cb29247248c66149d9808600c41a7499396ba2314504899293af2d5c31d89d196ae20643f3438b9d7e0e2c76049cb9bee20746fc49c796c6138c285841309a926ae78689bf1e1d268604d8a1916a5052e1a6814b069d266e3e1821f07c2261e00283d8930338d415a8e3292fb38147038df71bf237ac5de8de292ef3afc4ab8ec0901320245ac497596a203bc5ca80ec92e727ec4fa8327069925c658f8b1916c20c1423f496f911221224b6c695109125ae42e884a92d324244f0450b958a142c5b0489582fe11f2446c35517060d42362c2f307951a865ac8243047611f403684848c832d8c21584e58a1212aa266c17d11062d62255c4d5179a133223cc5a513cd115e4dd89b716dd114631e8641089f2d4407b8b8301e511365ac86570b990aee288819f09b10ad64468b5b056a0aec5ac889516a510f65ad82930e750a165ad8293050a10ee1198231077d108639787a0881f0f7c4df8b5c881711e45b0430987ce179207ecb6108fa11d40a488e3061103ee5ab8afb01931c443f1400b881e25a420584210886354421e84ab089a002c21d844f08a234c468f8d3319ba115c07d8cdf19ba348468f8caf196203243508b5081f732dc66580fd19be33746908d1f197e330407d86c516a503f666c8cc719ae33b468080fd1a2d11362268ce709ca041c67e44ab89ca041c2558d011a32002c6994969835a35ea207cd8f1b1a25a46be840f1afd25a62218d4d0a1a147c27ac1ad1af1110e27a89690976346422184ab1a0525a669784bb1a2634246858d2d1a422e8468f44bb888633fc67e84570897105c6714443882e11346744417897625a44b584430896258c20b496b881a32d24b4c9231989258e641860d1909257e72080071c85254673d80051cf9253e74489091d1524ee7a18a1b1e8113ee27d8fa5156e3e9a27dcb551f4a13ec7d347579f9e22947e644db9fde101c7f844c79fee00247fc44ab889a33b426d8923089e3322226c4c7089a1034255444d9246331a206ccaf16ae32c422685d316a106b66b781ad1ade10345ad87571ae106b65aa8d71035a) (ReplayFast.packedGroup 6 0x2d8a62ac6350c5530f65b185091879314e1af89b098a318ec4ce4c4f85be044a625cb53144a312a626c5a107c2234c4d94c4b96a6195c30586d2989318c43154bad96b60a0c5d68288988f2d643918817101d19665ae85a30b4218ec32c4c4596c6069c621cb6309c6204236ccb530dc2193436c4673845619cc5ac4c4196ba23145848824987730ec5b14c3f8ca618aa61ecb63036a1c2261dc1b50a221c2261ccb5b05220a9c14446738e4619ca61bc865180530d61f0835b06722992619cb5d0c762f2a614ca2b059a23ba613c96512c22dba460cba91181308e2758b550e322adc536499396ba2c244c942f591920bd45ae4c1f80f201cc07a4c1789d601141a64ba7847e2e9c1204c158e4e203a604c85d18071d3442a4741833e1d02600c50b0a0e250209ec8c314c904ee09e813b16d92fbe3ae81a70b512fa62d48c17109d2f9e3ad875907812f963ae84ce97c7068c1df4be1916a233c5404bdb957a1ecc3d247398e722d82466c941128a0c7c46647658eaa1d4c1e042d58ec21d94533400785aa0b5c0034bd98bde0c225ebcb5d0c6a2c245e548a988be22a45eacab716a92f3e3a9873297972d744628b66978f0f842d788d5129523065378a6d11821c5c1f0433f94da0cfc5334bc18e2e1f925dfc8b915012e865198ba09763089c0a74ba9951e2a441f04ba5885a109c5d1cafb15c5024e049843f887e2d425d0c8bb115d2e7e2678bb109ad23fe20e88fe973b0b9c5314b99845e08b41df4b9385260a74427442585d20efc0aa8425045a05e45304b8f886210bc1df4b898406081c1ec4b8785e613dc1a64b85884a2dfe2ab854c96fb24844938a6696f70abc149819b051d05ce5ac8173049e08fa5bcc03b036e29125bbc68d0c552dd651c8a3b07812dce51c8b7191b22a025b5c9fb07de2d725b4c9fb13ea27e45a884eb008a0d3a5b3cb5d13ea20925b2cb5b0e9a21744284b5f96b61d6c34e85a8969f13845b18413093d16e64fe840710e616e25a6cb5101ee2e340784b4b89c22d2619384d2968f2d440998b45812203ca5a1cf691ef5148e7ae8f390a452d067898f2495ab21247814acd9dd23c0a565cee91df92b067628ed8957f12a47574abb9d363aba4afce9b1d69253e4af894e957337f47094a9d9bfa386254dc5d71bcd2a666e88de6952f37446f6450f8a1e36fa0d6c1ad1b3528de6c18d9a933706b46ca49819b0636524a8c935159a3c9a49ac91515963c5248ac84915823bfa424c849157e3baa424c52115763b6a290c50113023b1a280c4a912a23ac2254c849095214042908e64909324d474e44a98eae12a455c8e2a8eaf1cdc54e8e148e6f1c1454d8dfe8e0b175c54c8de88baf175c54b8dd28c7f1ebc3d8863e8baf143c51b8dc08a1f13fc2878daa89ff06b427f8d9688c70fa4009853108c506b627481ad1b090f9e0da8b5b033e06e44b58b54806b003c00683e700ae175c01a4703873225744b3838f122919be3dd8217133516665ad875b11121a4442445958eb228d41f9872b0e221c12294c63107d2194c337440187e628ec39b439f88020e7a030c40100c1146e2cc851a861b166418642238b32088a150c595054105962ca8164882f105c56a4455882e343c22a87031a4d13a620b84e90a52344227dc4fb0ead258e4b1875695a313ec5684b3f92c62b4259ecf871f2d2cee7c28f9696733e1c7ca4b379f0a3e5259acf631ee92cce7b18f7296633cc42934b2f9e163c82596cf091e412c8e7858f1e96433c2478f4b1f9dc23bda587cebb1da12c3675e8ed096173af47694b018a3a3a9a232ce1f08c92bfe710846495ef37d47044af59be63822578cdf51c152bbe6e38ddc95b337246ef400b801636da56bc00b1b692b5668784e8882f2b5420b8ce495ab338467d44c79fce131a28fcfe5098d14367f38fea89eb3f947f544098812367a253c4091b39002e204800b1b41110e2538d8688132b5427a851f0a1a10242218d4e95ab129c6c54ad3894e3622263cfe9098d10167ed84048eaf3f2c3ab4ad19f921d5a501cfc714052b3e7e28a0289f73e8c27d49639f4213ea49dcf9d12c5248e7cd89228a4f3cfc29345259e7a1492368cf3b0da224ec7a346d18da23d4a566cf1115973bec560cee7157f3b5c55dcec313033ab44a8c9351d311476735851c8a3339a428c45039cce140a4a7ce630a0124d6290894f12a2398449a8e7092a3254473f494f929e3a32232ce3108c913be71784ee895b38b4256495f9c5212a2290cab90a42257c71389811c6d257e4af8e449573384454ecdfb1537379454ccdcf152f36f451bcda70a1f364c27fc1ad1b0113a66928454835b1c0c0d6850f09fe351c69184e8835b06b46b947039a1a14a66708cf6881b31d420644db98e61032263c529098e136c7fa44c7898e3ff2294c5290e06136c7f94703898e3fea27dc7031f6e13ec7d647038e063f024b1c9631f6a13ec7d549638e063efa491c9231f6613ec7d449238e063ef2293c52712763d2a293c6d11ead1496292893b1e9114963688f548a47148c49d8f448a471b447a8451d8a3a148c49a8e788a472544743451d929e3a5228cc5190a3a24d473b451d92a23a1228cc94f1d25140e2818519126a39d228cc9511d05140e4a78e908a03140428189351ce5140e4a88e808a03253c747446588ca14044c08e3e8a03))) (q (q (ReplayFast.packedGroup 6 0x7826c4c10709d234146844d87856a220c121444b9172112a6c2c34b179a0d4a6c1ca1f0d2a27822efc6950bbd34961fe83e0998f2dd45df4bf7957a254c6554b3196ba2fdc535499b96b61a2451149638cf6276a287ca951b222d446638cf513361d4468c850e89b7136c4b1489d913a2cc2291cd25113a148a491c4db12451b4644e86d095a72a54569494f98fa253a254ca9518fa10342548eb48a0731f42814737952a103439b8e188a3331f428c4b0198fa2c02253ca95094d110e54a8442835b103454a81ac88132a542044849881a31f454a88491df9140654a8c7d081a140255fc40d152a31f455f4a9b952a103454d4705952a10343824915881a31f454a89148a43103454a8c7d0a423b626c0c40d152a266a3abca95081a1d5a6bdc40d152a1cdc7094d79952a103428744ff952a103427f44e9952a10342744107952a103408345d7952a10342eb8dec95df002c5774ad980162b6256aca9518fa103456a4b3f89b62cfa27dc4db09f52b4626d8ad09277136c49d4b359a4a2cd2599cd251665149644e85248a4f227479985269aef34947af46859a4a3d82340c6810d0a0f026bac17d14c106ce34789e0835f06bc0d983be92df25bc5ad4d7396c205fc1214d7188262d826b7c1a916aa069c5b14d6d96ba0f0445b88249ad706ec0de83be9ad3134c5d984d69acf25f46e58dd491472d4c0fe85ff1145356e5aa890b0be21ec46ad4d65906620bc1f04d6396c20f845d488d50ced35862088b6c9abf2d5414981a703c12b165628708970303d45c080f2983729ac60d89969abb2d543ba8d5b981a1dba6accebf0e063b0267cc9f919f1355e3058ac3128135561c4804106a5174e2e98b569aa72c745704d518c9e26b26a7cb5916361cbc40746e59a421b9468f4d4d975228c439c4d4b826204bc44d4d4994622ea45364d4796ea2b5c1e04d4596b606d4157828a9a872be465c87451a83230c1f04d3f96aa17ac438876c9a7b3e246878f8a9a772d6c15880b9051134e62068a9509fe28143a84d3789d6069c69ac4cf17ba1342699cb6b13d134c65ad8293034e17721c3c385070e2db2697ca1513d917ee2fd85e7061134b65b184eb033e134a695c2af0bb934a6549849916c1348e42e8b5695af2be445d8a6680172a5456b8d291b22349c691800a9a53129c0054d27841635f2692cb631eb210b47ad4a959a861c746a244db952a2d8a206cd25081a17dc26d4d2596aa136c024840c9a47110c2044d1d8d1e19443154ca996b602e415b8ca89a37141c26c46058d2618145ec403996a202fc149803901dd34665028d7e9a2f141c23a4d158e461eec3d44d13852e324c5154d11867a0c744d84d0f95522a9c1f04d0d96ae2d6440c841705862032683c6930c0a0c22682cd210242347a681c8b914cd340615f8215078133fe3478693078133f602b82a299f70d6418f89b2854700e4522425984b20a8c36a4c538646314a67cc63d10492fde5fb874486730d6419c8a6a97eb33c45fa8bc099ef2d4c1f0860111452f065ab8817178133c65ab88170e2e23ba3f3cb55156a1c6430b42f994560be43f34a0b860a298a1f7c3ef14162d72677c03d148933b60b583e507b118a65a986570c5133ae3d687250f4533a617887a299cf153c2a646e78dd21b9c5b74c978596325a672cb5b0526069c1434ce38f5a1c8c24d4ce18a16251266dc56b0a9933665aa87ad0e2611c45f68774812f025c6404cd7811a021a66ac2cb19a6105a63ccb5b055e31e2669c2c705a61b52639c7ad07c10b264d48c7313660b241f04cd18f5e1e92667c09d0475333658e8657135122ce4598a8085970b2c16186d49997180c4664c0b98c6156c2c2481596ae206431d841688ab2d5c43688150225105e5ab87e518161f9a083c417020e1152223c44708f9332657d8b5699270a4c6498b56998f136c023840c998b3a7c75947cb9b461f2c6d244a38e2621c42514cc39f122aa47c5420b9b46082c6d24cc18ca60f025e4cb6108162f2423e4cbf8c1628944668cbd937a19344d74cbb9ed63df265ccb5716ba0b3431d88e4996f13d428f4cb59b461f0c6d24cb39b9a3752658c11b16a5207e786881f1e1d0b3616b82cd132d0b3e3a282cf104932be49e8abd08ae26ca656c22704520efa059c099016532ae4a28c21128d32a65ad829303360a1a5f9cbf30ba9329e5ab8817191d32966d187bb1b49328e58c857116c1318e2418c62994326cc16489a8993f37dc4178df8993b0a541488b6c993715f407847078e0e290a642c815190932663058b52992f22fc4cb4c958f5a1eac3d181a90cc130565ac88171829324e38c8b5491db0a4c5aa829711da2d5a648c5d30c7a03ba647cb57052e0a4c477871316a932366908d1f026604e41ec4c8b94860f0217fc2ff11dd32261f085a111a626d2643c1a916a9321640d8b6e99073c1478d4c818112295a63fc655078131f672e82f51cbd31ee5ad82b718f306d41414c778a0e135a63ac267048e1b52639c8d313660d644a54c6b98d616844d74c7185621882637c5af07c231b6469894a98d72ffc3278c4c84e31db4138877298d3302c3b74c679ede3e047c84c65881e0f62631c48116d9318613182a50da919ce1158b59188e2ffc3394c5f90320f8262ec2c31899316e1588b5298b31d2c3a783c098af37546f54b9f973e) (ReplayFast.packedGroup 6 0x10c05380930a7e150c2e98a490b22029c6fa8b5694932d542758b5d13ea27e45a889f716d628c470c807f01022d6c5aa808b16ae282423e8a2315422a9442b87fe92d3292470a415996b605640aa8b570c6a389c5aa45d38ba637d45ab45d396b62d540d185d31c3e288a2e9cb5d16ae174c5aa84eb1b0e07845a8804912d1387e4318b5692d3217c31e86b88ba727e46c38b508127029c0218b5d0b22150c29f8e1f0ba62d745ab8e2116322d745ab8e21074a2bf42528b5516ae055c0a8815500fe068c5ad8b6b13f227d44fb8b5109d601144b4837b1542299c23e88c90982024a4b4c08b08ea051c1ec8a2310ae37043ff896913b1174e71584a4887f174c21f4d8796aa13ac6c34e2b96aa068c5ad89f916a2011427581e116ae218c5114e299a1e000c1ec408b808a13ac5ab81a316b6130404589d91b82288a6f6cded16b5389e42e87651095388657e8aea9c3f029c2c88df516ad024e25784a514422dac5a8845f01260f6270ccdf516ad38565ae89bf0e8930365348c0d14dd384658d8aea9be72d5c6e8cdf516a936fe5308b5b099a2fa26c3c04503c125ae05381e707e6331a45ec041104f0c9c41340a78b22010c5ad80a682b305640aa8b5516ae2174434cafd145505ae02883d8819b0bc43d340a78d3a1a6c5ae89bf07e60f045ae8b5715fa2d7445d874513ba2dca049c14d02c62232045c151008a0f640a6816306a1010e1f9859116b614dc2a2809300861a2434e869b16a20f041f68e19120a2dca021c08b098616442a1853f0a8e029c04584c1098622f40498591019a010c0208b5516a22d6c432899a819b03341f6816b07da2d6c4b583ed16b6007400d857d10d2288a4b5cb53143228341a7802f10d237ca0b5cb571b7e285450640cd96a225ac4cd40a796ae2bec0b580cd14c205440538d8716a905ae1ec80cd028e05ac6e8840a9c1723745404dfd88322d545b28b569bcf2bec575496b92d62d6a6dfcb5b16aa27646e08a22998f127450a89df920e24ca045c8bd012616442a1853f0a8e022c26589de8d3f1a2434f8cb11c25277e4ef8b571bce2d54663807f16b62d5442e874d1bea266c2ef869f16a22d4c6df83d90afa384a6f3ca610199379651c8e1497232d641218b91047d36fe0a38dbf08ea2bec6da4d8796b6361c5b24cc796ae379c6fe8a6093bf022c5ad832f16ae277c53080cc93bf1a7c3448de51962384a045c08b16aa068c269496b90be2d5a18cc3ed182d022e5ad808b10ba2d5a045cb5716b637fc42882b512d61a741f9869b0d122d44269808b1b9e361c11d809d07821c6457d8b751b6a11d423e88e3028e02b41ec8003198e24044ef83191362273c6878e0b14d1331e5ba8cc715020bd40208e109c330bd445d83ca9c2b24045df4e1396a201041f680f49c230fb41a64e0b808238261f68da092d72d6c6ff896b16ad37fe0d484d29beb2d6c42e8a22917b024c2c885370a86151c2a284b91bea13ac5aa8dff07e629845ab8b5b0d361a741e0868916a21c6c2708ab716ea2bec6a38a67117a38226ffcdff16a938261f683ca9bff2d6c5ab885d144537f60548b5708fa2bec6ee486990d22194076804116a137ee5ad82b517d137d65ab80cc89432b0c2504df396b61d342ef4d0387822dd46814de992022a026e7cdcf16b5379e5ad816f1b9e2d626f2cde516ad0ee6344869f196203da066c07f03022bec5ad83bb15d628c45b084cd02fa17345ac865516be2dd2049c0cd09d6024c2c88b5b16aa348c497439990be1a7c658839881a71d343b940cd812616445ad85430a7e151c6f3859116b603341dc85430a8e034c6918b5503462d5c42f8b51007e370401683990176285450640d396b6024c6f481a3125e288c34e869b01a537a60498b55125d379e6f48de716ad37a65aa8d23125d379e0d18de515f6379c6f48aea9bdb220c5af4de983460eea6f3ca6103020fcc5ad8adf147228c45b084cd1aea20245ac865516be0f021ddcb1d16320eea6f2c15100fe0f640a3816b15f6102c6eeca311ba72c645754dd1946236d2658c6890d2a32c45a84dcf91062d92069cb5701262d540698afb16ea2bac6da8b1d07772d846ba8b5881a72d5c0ab80d287332d4442e886316aa00fc07840d394562bea066c3b90776024c2c88b5b0a8614fc2a380cd0982132c069859116b61a2419740d396a20e6456e8b5701a636fc1ec8041069600c46e08a2b125e37221ccc0cd07720eec04983f316b62d445ab80d31b9e01041a5839916b60c9c484832f0d3a1a6c1e08a1511b2197a6e7c3d9028e05ac23f8afb1b69372638e81e49b83217443181e29b7f051c0b58a3108fd034e5ab8dbf10ba218c0698b549b7f2d5c57d892f14562d5438e804514c2027c0f240d3808a367a066c3b90776024c5ad834d1b7e2d4402280d3019a2d545ab8899125d36fe5ad86891b7b2d6c511885f16ad36de0b881a314c1056e0ad848708b102ee05d869916a536d658c8aea9b573aac7648ecb12ee3a5c55d4da98d1e30fa6d3cca315cd01c6077807101e133464408cd0843f368c6d28217043e0f62371c6e10dc5368617984e10699367e0f080a503c52f562758bd497f72d4c36b8bfb0db5367617683549b37182c36b4d97823a047c5b64d9596aa1c6455b876c9b2722246044d8f956e0c9c2684d8d8b222b8a6c5c03d034a)) (q (ReplayFast.packedGroup 6 0x3d2734c6091199399e3948e5e9ccb2c744d74e638bea17dc1a64e6197521c5c5344e5f8e22290a72ec7b10f4d2c1e5838a3c9cb71c7c3834cdb8456336a5c2cafd0e352dfe07a8b9701d9108e5bf8b8508460efa72cc6351b7d395e4fc89e6818f030c06283be817702ec0638b509cab2274599419d816e06741514e5390422d82728ce3d072e2db2727c4ff1af21d441058d909c8339044d58b5c9c3f0efc0928a191717387c1a6411196a604445c586ee9c9b3c5c725cd771e521b42724c09916b1391e5508f8a8d9f2d4c02d86ce974f2e9c5ac4c738f6231ca722c50916c126364c5898d14cd390e18783e09c833c341f28f0e8247008400f8d211a3e32340918b510dca2d4a71fca1514190e5e75f83971d8138f676083931d7d2f4675f8bd11d812d065a085229c772d6c3a6888310a138de5b184eb1c6d38e64898e968f83240c3e04e378eba134a71aca1f0c162512636ca1518d938ce5a98a1f0da538c609086f716a1202e4068c0f101538be34186311b7d2e065c08b5098c7318c09881370909058e0b183d899db3c346768f0e9c5b2d646f089cb1c5737ac7004d8996a233d46c44c6792761a146334e27943e2d4a602c49d180a178270ac9eb180a278267ccafd19f1381e67c8b5c94df2bec53744118f9e183c5b640b38afa02ca1c3c3870821374e23a814908f915b67eb856d1fa9190e3218b588b9b2d6432a85cc9b7f1954315432587420b9c1928a0a820b2d4405c8105169936d60de800d065a00ec4ef4cc980760d32608cb5b07821a6c2d4448b823a047c245857c81b71a545c640d981b2036c0a5857c92fb381c4be8de11bd52f561458b9705052e3650c8a0c8ceb19d45a9489f9632227a52dca27141929560628a4494930b9c1ab49df877e21bc52243098c121d3c2f5830892d312545b645e58e9e17922efc5df16b51b166fb8d651bf1174e5aa829303c5150e4ef89e085fb0d445e1834e82df16c46e9402b805600bc076415396d627e43628b5c811702d405b83be81030fac5b640438a8616445ad85d31b7e385404080431492288c5c68b5502a213ac0228b571b8230442608e270949010e2a285470a7e150c29b859116b6010c0a985d31b7e38546da8cc90116332458e8aea8117022c1f9869d0d3605bc17e83c0811725a45ad84a516d60fcc045871d00fe020452a8a5b05ea269c4c48d470c56027411d82b517d22d542758c17098230424b4ce2b17aa25a45ab4bd5865e12945b58b61056a1c7403f808117aa2d6a715c4a516d62d6c1f9808b00fe08ec04e82fd078218ac21f83cf0fd62d5a713cb6b1bfb052c7134bd59bfa2fa44278a6716aa2f54022814b16ae0d3c6e0803107b136d66168cc91b69389e4ec83d89c3f2dac4f34e198d0a3dba70ac5450a6e010c1f9859116b6385434e869b02de2dd417e83c09c2b174c2c88b5b1446218c5ab4df396d6209a431c85d10c637465aa81a31b0d2ac64308ab1147936fe6df8a15141936fe02183f30b222d6c29b85450d3a1a6c0b783c105fa16445ad869b07e61a741e08a388823137444d8d9707d60fdc20845d38b22174a6decbc3079d33ee2888b4a8ba72d6c5a886890ba6288a56ecb610a1211d2549cb610a1211f253bc49715262d820a9c59116b6054c5a886890ba6288a464c69d0d360f02463ccfb0cbd043621f8b668217042c5ca810c814f2d6c34e80a682a7054c56e859116b6150c46480811492288c53b871d171a2d540a884eb008a387c0f18c11098212945b58dbf006227641ab88c71b7936fe1ec814b124236f2464c3f30b222d6c46481d50d3a331a6dec92714c9304619784d2971b37d45ab4a7782aa37ca524cb5b0d3a1a6c5ba48c982a616445ad88c903462d545ba869b1bea2d5a464c1530b22150c2a38b7516b61a6c4648b61146125ae50a89a8919329845ad84cd1b7e213c70f8d8682a71514021859116b60fcc0a9869d0d360f0429b816f05f91c6e58e8aea85fb241446c8a8082df1a741f9869b07821a245a882f5134e22ea0a9c15316a216446de415382de28540a9415782aa055c53442fb920a360a0b7c0430b2214dc2a28a490a8a14dc02189a7119229dc46482fd0086164429b854505f62d5c4b5871b16b621741f9816f13c129de5aa815502ae29a446284a516d60cbc60b4a49949237d45ab4a49934e38ac25249a796ba0f4c5c683cc92d72d6c38d885d07e638845158635078224144f18989134e2a020b7ca2b0c6a24141e041538b2223242a1854705ea25ac5ab89691c222d640b7815314c2068c6e8496b941a0bd44f38b6b13c22424464896b0b2237d45ab496b96aa068c02284eb02960f644ec81e51b920554534415382a2054c6068b5492d32d844b481511c322d524b4cdb71bea2d52464cb5715f50c361ff8b6e85fb0fcc04542fb96ba0fb41e940a783ba07547138b5a81272d8453e8c1114ed022e0ea8cc68087010c5ae859116b60bec2c880a70116024c6fa8b5685f728845a8415980a6043a049cb5b16aa068c6c38e1f1445022e049896b014e010c5ae85910a8614fc0ac84a516d627e44fa8b51011637d45ab408b96aa0114045814d1491022e5a8815107b213ac02288270e3a2d7457c807f002e25a44648a6905f628c417e830d011603f2524c1631b0925a6197845e8ba7217c5ab40938086024c56e89690b22) (q (ReplayFast.packedGroup 6 0x85461182891a760ad45ac87ab192a2c741cfc7b118d50e6e39585e8838b01cc1ec4193918630320c3cb630a8a152c5438b5b07d60ffc0a0813f099e3abc0008127024a0e847898b5d053a2d5c57e81870f5e1eb43d887b316ba168414e8a15192635dc44e8c4d13ee18520c3cc931a2639e46ae8461087e011c0c380f4818315140a0813f09ae2d8c27e850518ee142c3a084cf1d5e1a640008127024a0e847898a150a82152c5ae8af9121a0e845ae8af90a8a050409f84d716c613f42828c770e82133c75786990002049c0928f130a8214e42a58a211e16232434d86951bba28ec769870f1db22d4c575818116b22e445888b17081606440568b830322049409f80170022000414e8265039a03040df87d516da071443e8777080e064c1cf87750ee611846138bed11520e6a5c1cf1507ea2e0c5b6848b1e3e03da78ac0ad0322167c5b6848b04963c54079490d96b62a1c7958b5b16ba2be434c8a151da63b640c0872b0e3e2d64205890d16b22d6c5c88d3b03223272486cb530c1633447908289056a3a6c5ed87b11dfe168416588cd18e627744864f2b99fe2d4c794829d1926344c6bb8b570c6a34041e087e70eea1824483888d18e625746554f29851234ec15a8b59163a338c6358f278c061ec43d24f2196b2096c64e88ed04aa090a78fc24b1e2b10fc3f2439b82d20e6a789ca1516c6152c2a0854516ba2d5427584cf09ae3abc0d38b5b14422d44022896d16a62e2c34c88c91e2218941a683f507d628845a88af91bba2d8428284fd14762bac58e8b591e26060416c840b172202b40c8848b16da2d5c14c824b08a21f92789ca8916ad3c465b589f5182d2e2e71f8b8a9e1707640ea869d198d3c2600283e09e0716841f08d0f118623d447c4e2994ee38a277fcb5d0b42286457c85a314d627dc4f788c30c2a32f41f04efd9a2634ec5a94efb96aa1ec42f38d5c81432d641588241014208ea77bcb611a2e141c051847e9deb18ec2d149b7936e28ba775c6530da53ba65ae888d13ea240c4f54ee796c613ac0d388109a2f345c5b04ee196c2060468b4edb8f5a1dc276cc1d903be1d2c38787291d693b5e2758b549da728ec399474196c615042a283a116ba049c09f814100021d040a08b630a820e845ae812715f23774768474196b21d045ac8a311c222be23a0cb6115ba30f43a0818116b62d5420088c91d872c7450a84a5198e19547618dbe9da32d840bf8adc9d8f285437f4ec581320442761c979135d3af60bb8b909c4b215c43e88509c4721f442a4db181722d42040c3f50101316e62d8bac8a2b2d8428a85c89657389414e8e2288132cac2048bb71b3110262048db0976f368c6d28bb71b213aee5ab8afb14553ad65ba8c8a9d6329946168a669d5f35bc5f28b5a8dd71bac37883e09d5b2d6c441875d0b510c061808a629d531384174834c8b932d842b585c898ef109c63b4cfd835633f2753cb5107da01144ba4ea5811610ba348ca69183a29b2346c68d0d220f02751c209040a2db25c7c013001e2d845c7856b02fa102a73fcb5715fa105a3b4cb5715fa21c473f47678ece1da45154e9d9afe18cc5aa8dad1b5e082c6c889809d370ad41588c990f491c065ad8701050d3a665ae89fb132d31c66388b5a93af275c17cc2f907c13a5634c89e08cb7270c32d4bbd96aa1eb438a87728c532d4c5128628973728644f04af796b61cec5cd828a95e32bdc5788df71bf237bc6f18bbd1bc136ce57d8a669aef2d5c57d8c289a8708ac69d45c39586170a695cb5b036a34aa59ac69710952cce5a98d090976041a3b0c2a504c61b6a09ec7b30f5e1d843d685a507c22a8c09e489d9a862d72350c6a116c11a1644e86848a4f149c34245038a4e2cca256c4ad0a05129e2538db0965710246d946858d0a2cd24a8c6851ee11b463688f131e5514762918c7d081a2a544a845198a3231f428e8ea890f3146475248758a323a8a368c6d11aed149679785248cff02ec33f8b528ae32cac2b88b588d3302ec34c8b52853b21d45ab8879053a2d4243acb5510ea2d5a34bc0bb0d2e2d4a61acb5716aa1c6455b8c290ee623bc1568307186939860fd8e60816700840594e9396a2046c04580f49a9b35345b04e778c6a36a26fdc4331ced33ee67d8b629b4f15ac6d34d9589d636526dbc2b71bf535ce0a88db692c72d6c44489629ae32c745ac8b19194635ca302c74f0c090a5e149829719261dca451c1fb114533f605b8cfc95932d8c5648ac31ae2135a69bcd3716c5308e149829719261db25facbf516ad1d063a08b6296f313846114b4b8c6a2dda505cb4b16c522561968b7888c72d842b58894885f003423143318662282a0cec05503390c9621783249a4b257445689671a4917962f785e492d33e247c588df12d12f565ea8b5a9837306c5ae4d699ad22d8a5f4cbe916b52d3e3868753148528de5a78b628c672b4c51b45e38c6619542f14e9193f219f44f34b45968a2d42747cd8d16c53a3658c8ae89d172bf45734e89963a2b9a743c18916d93a16214842b077d3a0e57e8ae49d0321345314e7f8e1a28aa73ec6891cf7220c61b4e77885a10a473b4e7996ae18f4438892e9cef2d8473acb1915c939ce5b185971ce313842674a0b8852282a737cf2d0a491e8630587a080b3016452244f989f2167a736cb51007603d2735c5f70bd6) (ReplayFast.packedGroup 6 0x7264c1897f14cd07165b08a75185a29fa0dfc9f511fa27aa0a0c60312ce250a09fcaf91bb904f65b18c77175e1d1a092c77517da1dca060c5811dc2290a057c3a1024a049c09f814100023c4c0df8001028204fc093812507423c4c50a8b6316ba02bc060874d1e16279c4fb89ef1e222d5c57e885d181221f444581c513de27dc27684e11b2a11c438c877304e21ecc3bb87bd027a185475a8649135d07165c580470e3235743d687b10f661ddc3de86151d6a26bc3248c4c837f2d5c5ae8b5115fa18f443881bf0d061a1c1e0870d0fc506fe5a88a151cad064e3d8849a830f2d5c31a8a2a81830e845ae80af037e04fc092854b0a8a2be4060888d030e07145ab41878a8a050409f80c109ae133c7578b57015e06240e48b5b074200040a0813f024e049478980c103262d5c0578cc70d162d845b18545028204fc06084d70a0a06045ad83a116ba152c3a08a150002049c0928f130a16133c75780b91e522be42a08729030e3c820e4ca89198d07165ad8e590c6a39dc77e8b58837f27d4763419396c615140a0813f09ae142c3a084cf1d5e0e845ae8af9015e000409381251e2628542a0854b16a6182c66881c9155a2acc0df8cc711562d640c98ab3155a182c6688af9142a293c4f389ef0c2a2baa0c9ca3b038a1ccc3d881810e561ddc20582c51a1e064c1f041c98e822d4c3058b630a8a050409f84d70a16133c0d38eaf015e0004093812507423c4c50a81c903a21c543d687710f4e011c38f83c10bca241c6998ea883a3182c6688a1516ba331c38789e7171627dc4f780470ee21ec43d985a11dfe185462e89ae83932d4c5b18545028204fc26781a71d5e0e845ae8af9015e000409381251e2628540e487150f5a1dc40238b8a8393331c51d870f0bda299c3a08b630a8a050409f84d70a16182c0008127024a005c00883a11e26133c7578cd1015e28545ae80151c3e279c02389890ee21ec43d98efe838b182c50a87a50f4e3a6c44b88e708ae26bc5888478837f182c3d687a70e3e331a060cb5b015e00040a0813f024e04941d087411e262d8c2a0854b0a8a2d7427684e109d606fc05c80c10e822d6c0008141027e049c1d085450a9615045b181251e2602bc27684e109d606fc05c8b530c162d7457c8a150ca616f436982b5112e22045ea84b108fe07140e4871916ad072653289e7131218aa060cc5909c213b450a8cc716a62be45ad85410a9615140ec81c90cae19345ac80c111ce2a245ab41c996a6182c2de86d3056a2f54258847503022a245ab41c5942a2d745508aa508f107064698c72837f2d7457c8b5b038206fc5ea82891ade2d5c14e8c93052e308c1388471038a18d468941c596ba168457c81c503b2331a0e2c3c116ea03ec16a89891139070650a8b59163a070415a81c503021cbc394872308ea31ac28586030f621e945ab874f1cb20f020e2cb59163a17340e286090e9e32541cf87aa838b0f045ba874b0e65070658e8af916b62f541448d6f16ae0a746498271185211c462641bf95f2285415a82b116a6182c36982c50ca603040ec8cc6818331641588b530c160ad41e08b750e1e170c19f8c7309363a6c0c0850b08e902be0008141027e049c09283a11df21d047898f9916c6152c2a28ee316ba1a6406084ed15f206fc0578af91bb902be0e084ed0d3215042a58545013a0b042f48181081611d428584b10a0a02bc46483c116b61cec3a78214838307045958f791b222814253854b1b72371456c84eb1afa110c6cc8dad1b86376c57884e115f23d94276869919ba15042a28ed50ada26ac79181811a2e102c23a8eab0a1612c428281c503be1d2c51d870f0e521c7c05785ed067e232c5ac8de31d2e34a453b8def1ab232346b38aff16022c3c3768b211caa0724510869519ea2d4c6858d39153602646eb83d91c5237ac0018e031c3a13bc43a8eb71d9a3b7c7788f051e3639bc70c8f81167a07444208c2883a3383470b84ad1d3e3acc7648edd1dda3c0478b8e4b1ed63df47c9893b09f6101465b86b71406248c7c78b4316822b2c5608abb129e2ae46bd86c51b9907264548bd4838b1a644648b5b0e760a7464986171a02344a0e0c5e90d360afc3478b5b1a262d4c1448d3b056a19120dfcaf91bba2d82060ca1516c615141d08125027e050400084d70a160e6c09f85450e8205042678eaf002e004434c8001024e04941d08f13018207240e887d511921a6c34a8b53038a0a7413281cd037e0704150829e838b047c78583a116ba28841f58545028204fc2678eaf0002049c0928f130a82152c22780f1087e010457c870f1db2377475a8837030222342058b91071a02b40e247d581822d8c2a28141027e135c282850b0e82133c75786990002049c09283a11e2628542a0854b16ba061c1448f29056a2d4c3058cff0cfa334445887a517b6170c30e818105ba102c3d88b5303a207245ae8af91dfe10fc165844f18e6343c631819287372d842de82c1073623842858a150c12241c774836912810e6e1cd83c0842b085461140af8302138457c84ed0d3215042a5854503b21d2c51d870f0e520cfc4658b590fb208fc5508aa5092a0ad4057889b07fe22a434a8aeb16a62c5c15887d510b2219c5b748a996b61cec74d829d185231ca2f4c5e90e962a245ab45e98d3228544648cff07822d6c5a986090e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x280c35b4fa394222b027d0cabb18ba2b027cfcea11d653e767648edd1dd93e6e2ff87a29f2f368c6d2821f07f61eea6c5cd8b16a93e567808e4c9c2f385c2564f878ea2375c6f547578eae253a7c2c88319c53dfe7c48f451f153dee3d687150ee13dd64ae8c6c9ee70a640f148958e5a397a02ac055016e225201ac03b00693dc604c852a9edf1a344b74f6987822d2e3298b4a957f2afc1c58ac09ecf39447b1cabb15813d865ab863b059a105a7afc1ef0b4219342df410b82162d4a7aecafd15c524ae5ab8b0912553d6e6fb8f291bf1245648a89ab168122ce46788b29eb33afc7abcc271d81033e067834c905720ac5b74d51937a35427aac7191455304e5aa87b10be21dba4ebc6890cfa31c45a9472798261c9a024cb570c7a012435c826713ad3d1e6c88f469ea7287c4f44f5184ce16aa064cb0901913d1e6c08f4696e322ec5b84f499e520f627a3c7511a32148a393c1fd041a1c9a796c7ff13d93c9645d88db15012ff61918bf08f771eec3e183e0819b0c1c0664ae991762dca39ccca30ad62ba236ec6e3114617fc5fe86dc8e4f2d845d48a7d0e72235439383e09dab37dc7004e878e4e1ce2674c3fb07c11aee57e8b568b3b0c1c67440498d7601242ce8f470b5535b62b982cd07c1281e5038d6c809f00dc0274e4f957e2b025f8c94717e2252a6efc7bb03c5371e3e181e29b7725741f04d89942a27a21b3c03d148a0d9c1a8495b9032205c642895b07c103460688c16959f2b3c35b4c7d869a0d440c18e868a9f153c2a98b6c965728644f44a9594323a4249ac8d90cbd02ee05d8d888a4736ec05d8e4e8a3b3b5405d8dbb0a39103676a80bb1b762cac2918c7d081a2a5449a8f248a1f02ec6dd850e9a7336ec05d8d3895833b5456044a99b7602ec59584a88e6f02ec6dd8736963f3b5458f46ed9daa1bb20d6c0bb0359212676a80bb1b762cac4244abf817636ec55f4a9b817636ec54d4705817636ec38249159daa36ec05d8b2b1229360605d8d808eaf02ec6dd87569af702ec6dd8d7a9af302ec6dd8d7889ff02ec27f41078176041a3a8cdbb0ea1175e6dd80bb0bad2bbe6dd8aee801736ec0058dc71bbd2b5676a8dbb01762cac56a44059e5a101235bcf2d0d6d3b7676a8edc9b8b36ec6e24dc39b76370a76fced51dbd17e604c823c87df17e41f783548bf3281c2fc86b8941f18f442f8a0f04ce1ae2507c85f141e3d2435d4f4f91c229f2027c04f14893bfe1b3810e87df0fbc77f4f4d96c21c945488a729e9708ac5114c5f902e317a7a4c0491e8f0fbc1a6467796a619ec51286d919ed148617883110ced14066dd8ed5017614045608f2f0a413d1632283fb1a1d3d0e02280ec9e830bd44464f3f8e2236ca79ec60b058a233254eca9d09593ce65aa80451e713cee57d8ae29e732d540aa84f703c13cde5a98a1f1b353cd605683d8805f01ec01781629e67194478a417182e205445304f3189ee0d2a797cbd11d553cb67968b611faa2ca47eb4f2d9faa15c47eb4f2b9be225f253cc1810ae229e45e44beb97ce222442a459d8b562fac2ce42ff86220bfa794c81d04a62d625cfcb6309d62e7a6b3cb591bc637bc6b34f21805a0f625f6cf7d1e2e2fb2633cf1b18cd3c7e70c8f809e2b241448383c09c8716943a24cc987da33225f1c1ab17c5284655d87639572253a049ce4316c2235c04989b314221d8a024c5f700922d52789cb5b0562031c5d64eff80921ae277ec2f306a90c26343890706113ba647f8d6b099d3b865658b409da737dc1278df89d53094c6e58df91baa38aa734cb5101220fb45c04e5d8562069c14980b90b220a3a721c32106be024a714c2b1017234c270fcb6111ae024c1af874899bf348468f86f50de62dba66ec0bb16a6342c68284fe89a313b426844e995020f0225dc0bb09d2362205dccdd19be12ec05d8b529b73375c6f5839a9a8b21d475b4c679cde319a67ccb630b2232da274c4e9020e1b946854ce196c6106c2c88c448c0b240c3024cb7834e32ce27584d0984b1c0c32f4a738cee30945394c9f96a2046c4864c9b96b6217c5114c959d7e22b47604c799d9a246475f8ec1073e3a7c4ae86c518d712b47008e1698bb3afc6928ec09897152c2a2873a97db392c7b54b8393f22e0a4e8ccf916b90be64e882f89717183402b894680ef0f2c03b83d2970718f44ce4aff8f761e8a20cc17d083112b659584ac8a3b2cac28e494f9656253a277cb2b09dd2b665958afe88cb2cac23245019656140255fcb2b157d1486595852094ff2d446cf8c9a94ef2d7457e882494eb10fc3154a438a0e33823b4cb570c7a1da24c4ca1f1199260e2aa859e92ff2d6c2c885bc921b2d4401f8b4c91531ca4544489d96b61d644b6486796c6109c2694837867e0c441f047d98ae22baa360ca1f0d811f5657e8ae48fa32d540228d5e8f7b19ec42f88548e8338144be89cb1965191653b8d2907b110b62168b628bd3180c72e45e59aca2d5a2e6c4ed09c2232a2e1cb6309d6069c26745bd96b635145cb8c788b03241c734456d96b2220c1e087290d9515066d187d11b4913c664f8b5688f3182c44488b0873f3afc4b38ec08737380c6e58a98871b2d8c3a68ed717c90b5627684e114c90b0e6948e28858309c47218772854326f416189b0853f312c4478b52842b0ad474d84f10935074648386091281) (ReplayFast.packedGroup 6 0x3f446cf8161034a07d40cb451796c6142c48a8bdd17c9065e0cb81670a36145a5f2cb6116b21cbc7de4915935606545aa8b631212170c5ad8b571afe110c5cf8d911b3213ac5f28e0d16123e6474b8409001604fc4b68b611ef22d4c685850709fa14140838eab130224146578ddb15e214347fc8b591bc6359c70d88751d6e2c2c7fd8b5119ea305c18c888d1e220fd46828f2307d63b8c2528f4708221bb44648dd71b721c44544871f1bd6385c63c8e9f1b5e3acc6e58cb916460e3c54c8fc71dda1d8c7838abb1e3624527fdcb5b10be266a7fccb5b1fc23e9a4edcb5b1106276a46bc8d703893dce4828f731e293cce5a98f331c653b5657c871a87370e6c76a4ff58d962ffc6234fed9a421bac68f4d51984235424b1c1070976342c67a885f12c50e3e764838f12ba3b027ebc29303363f5a7f3c10713013f6e7668dae9f6b3be4565438f9d563a5c764839f1d7e3b0454c838f1fcd3bfe0c08a888f5333fc14f462996b215ac6cb857d092605dc126840b0a922e4209dcd210276347a1cfcec91d960e7c55d86c50ec512be5a9860b111e18a21b1c3631dfd06565b184c116aa3f6c788862516c616447068d7f088610245ab8b5b1f6a33d425d86331fb62d542608f111fea129434a8cdd195e376c3d48d671c36378c5a98d051a16148c6dc8e1710f23a5c00581950b0e12bc446818916b2305c1f5841115ea14347558eb716163a7c48c8b1f06323b8c6d78eb30d3a1a6c57c8f991e4626ac2f0813f1646241478a8b611ef21c442848fed1b221d8c5f38abb1d6a3b2c38f8eed1e0e372c65c8f1b1f8e24567378ac10d0a2b3478b8e4b12a23e0459e8ff71df224527fbcf6d1efa3e4c49d84fb080a131c35b89231f1a3e3c3328f6516853fd65b18507027e2d827edcb630b222d6c5108b50922b2b2c48a8fdb168134562ca8d149fdb2d442848d050a1e378c6e58a98932703dc0788b4d087e264a7f0c69b11922f9c45441bf942a06fa3d4c7a916c22d8c2c88b5b0a1613045aa8fb516a23c445d084a511921cb47decb61164e23840e24fb594422d6a029c05300e91ea65ab87a9142a06fa3d4cb630b222d6c5108b5116aa130478884a50d361ea45f38905142a27aa3d4cb630b222d6c5108b5116aa130418c8f11094a011434d8883095e130c42887a91b8134565d088c88f531424441850b1a2a2c2450a89eb1e2a1ca42e887a90c0616842d187450c76230c3dd4bf99e0e3c6a2fccf290bf22d624cccbf913313dce4648e589de726f44d84ea996b20af42c9439b9bc62d647b98ea90735189e5c8823f013a189a778cfb51b452fb65f68f8c9dbf3e241618f8a9db3368c3dd8da49d4b17fc3d24e1d818e21bc5a98a9516a1371600980151d4936d60f48ed895b300440078db48a332b6428c446588ca1462580cad9160114362328b00880b101428644f5880a13d258fcedf163d370e76f8ef29b5f3b7c77844a7894e3712204c4091b8913be70e84ee995f36bc6e142f985f22d421c3c4e7070d24fe563893f195d166e276859a9dd33ba45b14f6f9ede2d6a7b0cf6116b93e9e7f68b5a9ef73ef45ad4f2594663c9274dcf7b16a9275e34c89d69cbb08ac72e4cb7996e2d8a63bcc7716c5364e34a8d929a87350c5ad4e6183fe398251ac2af1d3502ce00f80b2912b28d444a4035816e00d2539ca7316c1396e3a58e5a9ae710ac6b9405d8c1a01720b0c71d02c1057e38e815e834b06947d3494f9fc2253a633cf0518cd108630484208c872d6432a88830c8505665a9811b02b13f4e6908d1f1fa63232627c2f1189d3fce5b08a910e4229ca7f8c29d0526212a064c0c916ad35ee6bd894e87df0fbc5a84fef91062152036c23b00da090a6ddc64918a91cde6dd87369fdb220c2d443ef87de0d427eecfdd1b7123e677c8f008e6f16845d488f907c11b765a981fd0db912b639b84ac843b08741e0482b9bee37e441a882a9fd71d4454b4fe995323f9e7cb87509fcb28540e8482993f60fb44144f5f83fe3d7a7f1cb0917053f866e58d7a8b7f2d4c50c85bf0cea26e43714edd8ca619d247cc8d7118623e2404cb59164e195c447872f10113a7674e8dc29d973b2c76e4f3996a2011444c8f389fbf0ad44284f3981e20a4c42841a196aa0a4c0d08f389fbb3f547004fdb994a32d440f4b33966612ec6548cf29d531d440028ea9043d04a669081291a3d3ebe6908d1f1f5e32327ecc9ef142627aa7ebc2b7051d3f564e58de295732ae44a74fd3800a1baa7e8cb5b17aa170405f843a9f9f37dc6fc8f49849e3d227e0cb61151e235453e4d63841e07f41068d629ee7378c700839b1f821b12129cdf71bf21b14129824f130d013602680ee840b08147b94fcd92a23e024b0cebf12c23b0255cca0315713f2e7cb87049f9332946ac4fc79d7e3b041cf8dba9f8b236c6ab4fc1996a1d427a8c60117f50be634182f91ea21ae26d5cb5b10de10f25e8cedd17a236aa5fec697050216a21adc35b17f904d609a8c629c37386c2774fbf9f1219147c54fbd90be213a7ddc8c31339058e01881629b5b36b46e14419834210627dcc3831b393ede15885dc9f6b19bc6d24fb38c6a3472764cec91db93ec602285d29f5f0ff43754fad88d62ea21b9c36906e62232015c02b07b13eae4c087509f5327d43f44fa786520d9a7d2c7511bad280e3a88a988d6f)) (q (ReplayFast.packedGroup 6 0x2d4431e8b8313f21a242d589bb10a6395c18a85a690373c5424e452d8a5a365a3f7c85d153911565ab885d08aa214408988870fe2206c3f784570b4e26ba38acb570e322c2442e851114ca299c6168d2d0e2a09c42d083168753286434a8a0c8577144415d8bc509ad0e7632c85a113310aee5ab885d05ea14445c58b090e3229945338c2d0e9a0aec38a82710b420c5e3b9839d04e22d5c5848c2911de0b0468783a9062e0c8c2318b590e7e285c2d385a5160d2d9e0db8b66991713b42694c7990ba2d5a63acb59057a301a43dc87b10a131be7cc893a98a3391c7c4425998ea09643b845fb8bf60f02618c65313512a365458a8d1f5930860cf8cb2980f2d642b58bff82fe08ea5f2c85d10952f767158e16857713ac15d4bc78c6628146d64bad96a604647624b8b956e135a0bacb6102ea121c5e4472196ea3b52383c7210e0d1c560ff820f0e2a0b045324b6783620efa51ecab314792cd620d84d6964b217454e40a99b9637540548b5695ef2b9c6188ae2953b212c603885094ab0a0459a4a0f90be1a2442549db9c0213ba496c4bb1259203632b880c8a17142c5b149ad96a233d466e499d8e3a357a4bbcecd163d258e3b189cb16ad25665ab8a9b12b1256e4bb8e9692b3272c3b1492d8c6636b248acfb116a922de462892c9157106c7394727950e08c41198726912325644ad480391060a74428473783de207a393cb630b2e170a381cdd51c591b7650b8b25112228b236cc9091a6d1b2e64c8e3281a302e4068464b90c22142263c64b0d95101620284c68d9322dc5b346c3935e30844d646b988760d9a355cb5b10be1a244ed45d192c62d6a2dfc9f902d915ce34c80b9053d14860b7869b13cd147e5ac888305f1146e5a9860b144a12f414f88ab0d19145e4708a251aad12b654e8fd5095913d62778518897f182c16244bd91121d645f3868d1dd510865f184ce87df16bc5e386010b650dce78b852486cf02e47eb436390f23ada1a8c22f010d0be65ac8723102e3fd2142c9bd18a1091e2d78c6f0c0632aa10bcbe7191507d65ff86ca807b06fc01e40d18d3203420b6c67d1ea5034671389e8807b2d8c5ab803d0a122d845848ddc81532a5c7ee404999e22f0414e843f12e900f65aa8049008a2d8c275803d01a205b41938a1513d62dac1a584c5097a2d5c28581f5169638d430588891282238c47088d916c22f9c2e884790f4a32fc0c087030ae2102c10b80a883eb034401e8b5516c601240b68b57008a28544f58b6b09d60d2c5a981f507e608620f2c60312ce32aa054c0a903c9086650a8f0b0fbe2dd45b883c083eb0c9c50a832b0a16165c1f481f5008a28544f58b6b13f2022c1f48b090432017c03480ef053a0a4c78589e116ea2dc476a8aeb17ce23245ac88511cbe0ad42ba4219942a0fa42858f7516123c2c4f08b7516e23b5457587d917ce23245ac85770e22397c11781810aea295c5c882b5087e23944198ccb1ac907d65b08f250b2a23840e883c082db2d545b1804901a23c4450a89ea80c301840b641f39b3e0f620cbcc5f0fd901265a8803d0d1227e40688d88807b03445b18b5509d606545ad81a7007a01143e885d3032e07ca01ecb5716a218f45848b5516c62d6c0d380d109d6142c0ca89f903ea10b42198bdd086a12f45b08f25048e0864115843b16b200f428b8bf506a2012414e8d8b1b3e1c7438187e518be0a1452a88e117150a165a98a1f0dc63d4210ccb611e4a2d444fc863d1612142c10c8b53143e27a20facb5516b6170c5a889f916aa2d6c195832d087607d46c4419796aa2d6c0d3843317ba10d425e841b032d07ce5ad8293008a069c275850b0b863b9c196832b050a10ec6d58fd10d3202e403f82b503e62d4c50f860b1e6e38d44f48d331c660b144a082a50d560d2c04e831f07c234943dd81330f4603b4392872300e62d845ac856b047d095e18385a084332d845ad81a7018e3c4c57b8c7b175a2d6414e82b50a2e1ae451582f90e220f0410c8420848f2d845aa8b5b034e13ac34c867d0d0e275c3418b5316b20f0428b87110e5a28ac3f2829d18be1cec14388030c0610ec15a87a3007a371a0fac9f90c7a2c245ad81a70d321a1c341873b053a28ac38b8711078222ec5d0899d16c228542d088d90c0630020d2cb6116323d3a075c4f50a3d037e5b0872f1f7903460d28b63122a2d5c4848b5509d603445a8888d06e62f74216850b16c223846158d150282146a068c1f5034a2d8c48a8bdd097e10b45ab8b0912122d54275850b0c7a217c34489f904ae011460b8319111a034406f80eb1c0e15cc6c381e31b3e22ec38e824717ba2d8425f890909d6142c288836706c614ac426888907f616541f487bb07822f9c2df424798561fb4166824684af27e40d2868916ae217c31e8b63122a2f74216890916aa13ac2858a0f07de1a2428d424796c2238429087370e06250c12b82470d8516fe11287a48a372d842ca8f4d1e2a36ec39b41f5834a2d8c48a8bdd16ae142c0fa8b588a2f2d843938d6283eb2d847b98fbd05b622520d2cb5b16c624545ee84bf083610d4219842d16ae2c244848b550a1606540cb8b510c7a145c1158f1313ae2d4c5a889f916c23d3450c81a5056a0a2c14e85ab0d9216fa0d2c6d90dba16847dd83e0832f2d6c5aa84eb0a160114446829310de1f4414285d30312) (q (ReplayFast.packedGroup 6 0x37d414e8d9e832b2a2c5508b610a0e11fa0c5c40b0302085a00ac0150d76377200ac017002a15142c88b5b17be2d841988a21037e28545a884eb0b2e1aec53183191e22223447181b70316142c0ca81411476396c2d085a30e8a0a846a0418b8a8a2d841988a150b222d6c5108b51002e00540df85971e2206dc5ef8c8b19ea129434a8d0b16a634147a38d911f323be429f8e0d1e46161c2c6818b0b222d6c5108b51002e00542cb8f11094a1a6c785872083172d5c6f18b5919ea2d4434a84670eb22d4c6828d0b002e00542cb804509d60d341f5888d1e220c6435d89ab1dc63a5c25d8ad3081206b46578ddb1bae37c44be8e1b10ea36e470b8e9f123236bc7828f1b00162bc42868eab1d6e2c2c3768b211cde149c7598f7916c2372c54c838f1dda3c0478b8e4b12a23e0459e8ff716822b2c51d87111cbe32e40c0871f08fa3f1c0c58ac108222842645c5091a5930b6395821697b337b439042ff98520bfc1f04a9d96ae2c240c38b7494a3279c4bd89b2948b0a7442e885f1d4e2d524b9cb630b22170a0d7cb5107da01c202cc1af00b10f365ae8dbd079901f65ae807d1b7a25ca3a0cdd51ace37c43a04a2796a20a4c7a140df96c22b0c06f4a0b96ae21c47aa497380fa01cc1e648ab878233fc5ec47f196a232745a646fb8b222b9a2ebc4bb15a636646d68dd70bae3f745ab4205840a2d52346cb550e9a33622fbccf5129d12b638284ac89b3378c6bd446796a6342c6828d8088ab1924315421f843e28145aa40a3815a028c11e443796322b821aecb5715f61f920ebc8ab16c506de25289eb02eb241446441738be635720aecbe309d61362087c32702e62d5c087842d1eb9043e0b98b570b562d5c0db8511021e0f9c505410f821e1a245a8410f8d2e2d840b98b5710ba06dc0ae851103ae1a5c5b08b5710ba05cc0db8511086e2d640bf8e8b19462a140ba8dd31526238c18280db16a6016c15e857d175a043c37d84851932289c04e809b000626c45b385a119161d3423841d789c237fc44683830d2a2d4c745857102ea15f40eb835d150910de0b98b5715fa3a2218bcaf916ea2b8a175c0ab014608020ebcb5300b61b3c7ef846682e705cc0db841b035233ea0b9c173036e106c67d417383ae16445ab8a0f16a221745848719036e05740cf84b905d6293c528876d0bee25cc0df834d07da05cc3a243158b9e317a175c1d70972067c5ab885d0b222a745078b5110a20ad44258a550e3205740df888d0706044c175845516b20c545b3800111921e5c5a742eb96121c6442e82710eda1dcc2fb8973069a0fb418b88bb118623245a782eb1dea0f8218bcb0914e20a143a289b90581075e0db841b0a22138426b40b7816e29120dbcb5710ba1c6458481b7030e171c2168a390eca2d5c0db851103ae13b426983e70b8e28e451d88c883af2d5c0db885d16121c640c3843716a6016c2888ae314622dd45b0831703ae1e043b943178d3a21520dbc74d036e109c09f8b60836f2d5c42e892f0c7a2d4438c81131612061c21b815d0a220c5c2768ab51716134c4468ccb0a8e295442881b703620e0c05382b516ea38843f88b59062a2eb41df852b12e202b46b843178d1a2d5c584871910ba144461483170a2234b218bc271060e0f844618a65185a2d5c5848c2905820d7c18b41d7856a067c26981d70402220c0bf8b588d1b2d5c5848719067e232c42e8511185234b4160443796ae2c2438c885d030e10dc34688a10ec91a3621b8b571eba10b45ab843710ba24bc59285ab16c222847ae8a3b0d1a33745ac817f1d1615c458487190c7614446b484ed1a5a09c41838c351e0611f221bcb5710ba2c2438c81870a2210dc0d487550ea6352c6a3443796ae2174497863d16a218ec58487190a222c940da85911b1e30ec2168427086610d42a4843711962d8443782c11c222dec5ac4d4b89da363c5ef8dfe99bb221442a4ccb8b2230ea65fc577047532ce3768b209933067c5e2cb8904012e0e67e83be960f18d44954a5f98e6285e42e87190ee5266631d87ec832f18ec0cb46f39a421bcc68f48878f621dc2429c30307b10c1e5ab87130ee60c1c08947ef8c7a24aa38acd3f07810576193815c8bdb2ad438c85ec8b572bf457b4583956a1c3c51d85ec82bb1d340ae452d96c205fc5494425857a160a0aec15d084a10b47ae8b56884b05742888b571eba21744508719147634b446483e710aa134c276852c826f352c09b8644870b238c666415d864e057215dc385069d095e50f8f1513c107b60da885082bb05742138b61027d05763a682bb02ba0ba4177871503da16445ab885d14aa214454e82b5084a095c2d583150226297a212c59116ae373c5ac41ed82ba0aec21281ec8e2b2d443448a151cad171634d8e588b572d9c67d445595662ab422a44258b222d5c42e8a5510a22a7412b871916a6015415a82ef05d2044c18a8b67084a14b63c08772862b2d4c04d822f022215f412785c484af373c5ab41ed857616445ab8dcf16b105ce089877304e2095a0aec2bb0b222d5c42e82f516121c545598aad062a0bd415d87150a222adc2698b570b221c645598aad08aa1fbc5a98b59057a2adc58485870b1a21742888a55022624ac5d6843f02ba03946ee851482bb2d9c04d822f06a2044429e8173047609042be852b03da09540ae852c862b) (ReplayFast.packedGroup 6 0x35e0228b5901ae0cdc1a88be3077e02dc07f8eff04750a8e02284eb00f616445ad80150a7e151c2c3858d17be0a8c110814285472d640bb81830b262f8c6cf41438afa122c0a1814b098211fa142cb6b16a2011404580ef1fe223244ee8b7284932d645a88a150b222d6c29f854707e6010c0db811901322dac120823b00e601fc5c0886314a904360868b5d17be16441518b5304922d6c00a85450a8e0a14128804301220b3c34c8a4514450b3e5ef8591002a151c2a2824905462d4c0868b5d050a094402181191ff639a2142c3e9011a03841a88b591bda027a086cbdf0b2201ec1518b531ff609245ad80150a8a14fc2a3822116c2141c167810d0b222d6c167869b0d3a151c00a807b04922f7c151822116c22d4c17a8545050a2d6c34d869915fa02541a2817706a210fc0468825064e0dd21a2cb5917b10a165f1825100fe0eec04f410d88fa11d4471869905ea141c34e869b06f202540098afd008a0e3c4fa828506fe0d1417a848505e60434749438f808a13ac04a8afd013e1c8407080f7172210fc0568df310490dfe6f282c30d750de65f184eb16910dd62958b68859f16442a3824917be0a8c1108b610a0e2d4c5ad8545144637d4193829d037e13ac0228e370b523e9c15a8b59059e02d404a83510b26026c0bb811101ae209a167cb59002a14fc2a38be304a2361c021807f0557026411d42a396b61a544b68b9b121238dc2838b610441094650d8b82849316447fd8b50844714441938d2c831f1d742694095812a3202064cb91049e2d6204fcafb16ea2baa03dc0c9121216445ad807b16ba132c26084b70a8a14fc5ef809f07e6086204fc90916b6360c5a98597013e2dac2f0409f9ff62d440228b5d15fa2d6c0c7843f0112088c5e58d850062027c1ec8169028a04fc23f418f87d22d441a88b591bda1c8204fcb5b071e02ac04f8d1508f9060e42e892e80f7032448485911ff62d442a2853716b60fb40c1809100f60f520c1c0430b2e0fa404683cb1b062d4c1a88b5901c73c2c39040e18aee3712064c5911ff62d44064824906310326070859116b62d747fd8b511e22129434a8b530d361a6434e8afd002a151429f854717be2dd468a8aeb03060efc2bb80f7190210fc6208825182e22ec06b80e3119206547f087110192060438f8b5919721f9442e8b911002093c01e8dd307b1060e2c88b5b094a1a6c1f98f150bc103de2bb8a5681c316445ad8b5d1ff62d4478884a50d2a2d4c34d86990d3a2bf402284eb0a7e151c2c3858d17be06ac1518251111a305c0c180e10b223fec5a88b5d1e2224142f040e191922f9c0ca8fe10e2234540c08b59172203dc21f82230fca063c070825516d903de1558b51053a217407b803d1b3e374c2be42ab90a20ad411d80ff01ee134c0898255053231f2128c1bf16b9092612488fd03ba079c5ba88d9177d092647e859116b6360c5a98ffb16a200542a28537037e2854785849d0bc21f7c1f68699119227f44f883cb07e610fc04683bf17c633f4151860d17ee2bec5ba80fb15d6215c30a41c9942a14846458b60802b07245ab80150a8a14dc2c88ffb05562f7c2c885370a8a00545ab81c904922d841958a1514c6238c180833116ba2d6c7fd8b5106320fb447e8625141a01dc32f89fd13e2254c4aa82cf10ae0e6430a83d904a226ca167c59116b6000429b8545002a2d5c0e4832b142a2d747fd8b5106320fb41e5843f141a232407d42ab934e2d42128c3fd0f3109265ab822084473704515892f1b91088657d8ddc83c30f042d8816f0fba30b20e4c01505ce2d72059c0b3049209445b6419587822dd4388821680f701ec24e8c050d322e020b3cb5b17ce25b200acb57002a0ba457c82e305ce039c17a80010a8e16445ad8f2317be27445a880451df204fc5b0819514762b7c4648f991916288c14e886110ae12944fd81c90806274467a84bb16b600044648df51d3a35fc511885710c20a746c8813f1ef22d844d58b51008a2be47b28ee309d6005c4fd89f516d23a5c64e8a6b137a26e47cb82230eb62f9c3ae8f6908d239641c78dc103c22d4c04e8b591bfa27643dd897500e615e40b082ab0442059a111ce0d09762b4c2048ddb13021d446eb8df112fa386c43a800b15e2143462883b7076a25b47fc8b531a16378c6828db9129e385c750895f12323ae46d78b0b1e0a1bb45978f1b1caa39bc59b8e191f023e4449d84fb080a1adc4918f8d1efa3dac7258f171e02332c77641c9993a29ac4dd84570b4e222c54182230b51065600a82e90b222d6c09f82f505ce27445a8804515f20b8c27580e701ca000429f854717be2bac76a8b1716220b3c14e886110ae28440e489fb16d21cd4201859116b6217414e813f0a7e2f7c76a8b591da22be45758b610b0e16344cf89a3134a1fac5f3896d16a618a444c869913c20dd40ca8a9f06f21f6a1baca6914de1c74388837506fe07841e084c3044a2a2c23a4735967a1cd2167cb5916b62be4511869d0d2a232434d86bb16a61c443ac821714ce062c428818106f60ad443e823b0b4a02641674cd990fa222c22b42238a1638da110c2230441332e7ab8ec8993b2d6c59ec43f0c6a25d45f3896d16a52a2e0c087a68fb705042d041c9904a1d143ed81c906f629a2508c4571c850b3e16782c28d771a74464869b16ea1c44534438f9446)))) (q (q (ReplayFast.packedGroup 6 0x99c30a85a519b228ba10ccb6516ad072678a821882872d6c34d869d16ea2d6400088c908021c3c72d81811722072457c8b5b0d122d4434c80030082046c2d0814316d620a43a282f51186298c1f088e30541050e07a843f028507260e483d916ae093c42e811283930b8c180418f9b9e2d5a0c1cb5b0d122d440c18b591b9e2d5a0c1cb5b06a22d5c21f8182812b16445ad868916a21a6400a8b550a8a14fc2a38b571b9e2d945ac818f056a2d6404a80990b2e133411d418f8086165c1a8843f030505265a88041023603c203ec5d71c2d01be2c88b5b00de2d7400a8b5514422d442a28055031e10fc0a4824116b207241a8807d077d092650a873e848301bc5ae801516aa16440a48b5b1d861d4c5f28b56829316445ad81490d361a740378b5d0e4105262c88b5b0d361a740c7843f00de2d745ef801516aa28845a880550a8a14fc2a38b5906a20af40e483bf0002232463c8af916ea1004575818111ce051c58c823b15262b74056809911c605241ec86230006313c2d041c996b20af429f8547008605e4155418f802a2d542c88b5b01ad050e0008b5b16ae01f442e88c90e1a03fa03ec00116b62d5c42e80a70fae0f0431a892a80df16445ad80e100de1a7434d8b7480df00545aa859116b601f40378043031e0fb402a80e115be151429b8bdf02860fa41df859705ce298c1e588e3142a29420a1c0e116ea00545aa8591014e2d5a03ec43f1a4624ba037c0e1002a2d542c8806f16ea029c5ab406f831e02441f68055002a2d540708db70a8e077c03784a5131e18ac04e8a3116c23b0c603406f87d2151429b853f0a8e01dc1e6807d05ce01bc5d38143077d063e5a88591002a2d545ad8865133505be50a865c829b285430941039e32392a070c01516aa038438c8b5681f73c546c140e1802a2d542c88b5b006e2d4c34a888917d100de00a8b550a7e151c2c88b5b031e2b6c070803716ae05bc2c88b5b002a2d5407d818f15b603842a3803716ae14fc0218b1d16b22e4408181e102ee08845b041038b222d6c00a8b5501f62d440c78adb01c2151c29b803716ae14fc58e8b9103022d3c0c1885d014e0fb42a283cb030e040c1e0414796b20af46b840e1887e348c51540378a8e03ec5a8818f01c22b6c1f6801516aa151429b859116b616345ef8b5710ba23bc794881d00862d642cb824f04aa092c01b818703c20f540e4800114c61d940a3814d109507265a883ed01160efc0e4802f1cd907865a882e705da022c1ec857d1c2507262cb8b5107da022c1df8e6d0076047c2be889b05da0d5a0c7cde716ad00de5a883ed07960b9c01b414d8d3e0f6207dc591002a2d545ad88650d7e03ec2a28537029a28044f98b6b16ae24bc57d843f15d623bc0a983cb07660e9c18982f516de2ab4533414d8d12129201bc351079e0f2c1df814d07b200dc749416f96b6217471d8e4916b6217471d8b65056a09020a1cb1d0b222d6c7858a1507e6010c1f2873f135e236463f410d87c6226a081c905131e178207fc86916ad03ee5108b5a81af060c5ab4015802a2d5a06acb5b031e25b205bcb511b3e02da03dc69d0d3601ea064c7191b6502de2be8b4c80f716c445783c080e702445c04015942a16445ad80c9142a16445ad80b7036e3fec07d80d516ca01ec06b8a150b222d6c05b81b716d63fec5a8804501aa2d9400a853f0a8e1a645ca808b1726150c07680431ba210fc039807f1b7e2e4206bcb6b16a2011427580d705ea23244ee8b7281af2e4c1978bef029629fa064cb5312da0bec30584bc816f03ec06a85911ff62d445ad8f0b00f60bd400a85450a7e151c2c3858d17be077c0f4889d0eb22d4c2d48bfd10a20a740f080c916d62f0c5ae8a7708a22dd417a8b6b178629dc21f8b5d066e0fcc0228e21170a03dc06b8be3077e040c05b40c996c21d645fe81e903be2d4402284eb1e7225d40a1843f032a1c447f0835d0302032207dc0d50b2204345ad8f0b142a01ec17a853f0c4a23f450689fd13e21f7c07d81e90eb2214442b81e115f6027c5ba81950e222c5c58886150302186c555865f14e236cc471848881f723f417a88c916e503562c8810d16b63c2c50a807b01aa06fc31288fd16ba1f7c48e82f30cbe236457d8b75032a0f0416c8b7c81ab16447fd82b516b63064441888916a609245a8810d1e1601ec00a85450a7e151c2c3858d17be3a5c14281df01f6035c07f843f01aa0a8c5b08b1911c22b0c2d8873081ff2d4402284eb01162d641a880ef15f62f8c1df859701b205bc05b8b6101fe0b3a07dc1df1ff62d4402284eb16b622245a9808b19ea12ec5698d0b1a0a06b44418de316b210240058f0b1d560bd47068f2301f62dac5e183eb06820cdc5ae8ee314ee3afc7cc8afd135610fc228816f03921d141a8829916c23de46c8850f13722f8c6e5896908ce2a644338dd9195e13f45788d671b7210442868e1b1c2e1d8c58788751d3e257c55d86ed12320e7c5608daf1dda2b345918f071e3a3c5c7378e4b0a4e254459b8f811fee2d0477c8aca81f72d6c7fd889901ea10fc07d42858b223fec5a8801516b622245a982b51832220c124808b142a01ec17a81b716d60d142c88b5b002a01ec17a8ffb183222245a98883056a092450a81b7050a10fc5b58b5101aa0a8c5b08220868b226442588c913ba2dca167c1770475) (ReplayFast.packedGroup 6 0xe344b64a6f85da0d4a2ecc4e10bb1295e5b581b68f6f10b451887b694a32d8427e8481080501ce010807294671a5c4f04a11920a0532507c1ab065a33ba2bbcb63034e15da239cf7708e63de24ebcb530c1622fa4e6c3e118e6098c3d349c796c6138459a49c596aa17d43f3466b93961b145ac80031da60f622ffc6530cd62dda2bdc5ff0f6215ea4e1c0ab1e41267e5b18a1b0e11004605f803b002108f60358079047925f63e58ce9043d257621d854c92ab08ac381cb571b961c0a2cfc2950b3d254e1e088d909d124665ac87291106317c0fa491596a2046473448c19452000c1f248af89da142c26a42498b42234c12446b98d3a1ae434d836716ad211e5ba8f3a8d731a2435c8b511cba1a545a946b98d3a1a6c3448b59122a22bc5b085910d721a5c4238b51052624644a988af16c2109c2c881a71181254e1e088d912a6236445c8de892a70fb40228b570aca06bc28f89531212165c1188d7307b228541768c251b09254e18c86d905ea13a2460c4eb118124667338b56922b1a6c34e8b74921b317c5ab48c1864e346a457c22116ad22566da83c08d731a2434b8b51052632c4486436796ea2bec57142078b5e197a0cecab50191050e103819d02862d82103c207071e2d62103c36704561a7434d8b5716ea2bec5714075840e014408d803f005201d21b3c3670d361a745ba8f3b16ad0d9e34b81a70b222dec4eb8b50833b1a5c0d388af0b2206741158b7b13ae2d420cec6950d122d445ac8847115e16445a98b57112a0d9c11982310b2e067435c800111910d9e457859116a60d9c3448b50915f1a6c34e85b1086d161612a85849157242447e889b89d601140a5488594d62cc421f80ee90d32d4407980f5008e308a424c2b5111e090a417c6131ab1209e5ab8220901f2c64570439f9d920e7c4ae8ebe9017392c7da8f188b7b2d6c65685bc9007193c4de8b1d1aa23992400c9e11c2a27ac34c8b6b00e51d965aa87650ed91fae5b18509084e13523eecb6308561c223edc2bd00b60802244c56b091101ce5a8857d00e60f62323c62f0c8e18aa25bc4bb096d1f5e69c852316a915c62b88b2916c11eee74c82f506991e665ae81ef03fe16845354753841a07fc6828fed16a51cd65a9867d143219d20b7c09d02dd1cc604580c70d762d42253c4a71b4610242218d7f1afa2ed46d2470b94222d72383c7c1115512b62568b56873b0e745ae45d790062d6a024cbf500910a0e1418b5a80b335e42eb40118022016236fcb6116b205dc5c880ad179101f66bc807c860f0c1c5aa44bd897a2d4a266c4cd1d390c4e69183128da7322c5b1407b946601ea35fcb2516b51aee5078b5a8cbb30845b1464b8c962d6a320c8850f7910c6218822d1ae918b64058b5886830e8c1a0422384462d8a0facb5903ea203a199c33319f90f961f28f0c8c532f1c74e401d803a006410f46138046007c10f41f7830207dc3d345fd808e03ba2ddc61b0b65164e51f8b608aef2b0c4e38b608a8f38945ad44558c5a11522a1cb630e122ebc26b453f94622bec460453789c2117a295c4e11ad114962928f171e3226ac7728aca876b21941da452196c6138477444fb94623a32266cad316c62f1c1208d7d1b3236442888c20821b0f6c08644c396ae1c644388eba89830ff451444b79e8e063a244cca31b4e11fe6178ae088af24241424135826a31ca206c909173d085e38f870b042d100e5b0847f175611ea10ec2db04390f967878e4118c90d561d982c0826b234c2fe894312ba0d5205bcb5116aa011405b412f98c604d4097848487ab2d545ab8719053a23c41388c5e860304645a242e585ca0c021e9c9c3145d0a0e1588cad05050cc6173833085fb13ac17e42a385462d82126c57d049a365a1e7c695079b287c4f043bb8da6048436f416396aa13ac48a407780ee058c1e943b796aa21943a68d5a876b2d543a68bbc87671c6457d833e871f3a246178d5286ff2d8c3208429077d0de657d8ae486eb2d5c38c885d1aed0d1674083be868302341a84321942a2c644708ca0862710fc49743038e322bec53642e389c23bf2167cb6309d62fbc69a42ab86420d644a142a386061452150cb0716ad0a6638785ba850b2d8c27684ce849f2d6c33d8c9a848336b45028e9c84333abc26741c9886610d42a48daa831f36445aa8d7d140a3eaa0c1c4fd0a0a365a0a1c509084e067c00a84aa81c33c3c786886d10e602564e289cd16dd01ee45c8e0a806f2c6c5724015802a2d542c88b5b006e2d4c34a8df516ad01be4248b41081a013e4d58ee4806f164400a8b55006e37d45ab404396c22b0c0e24037808601bc01b8ac30b222d6c34e869b0b6200545aa874d009e1c1c39585e9142a238458c85a11365013e46488bb00f5010e2c88b5b0d3a1a6c01b85b101c22d7201bc04316ae164400a8b5516b62d7434d869d16ea1c6401b40438b2200545aa853f0a8e010c5ad869b0d3a1c840e48b59080202640c0823b056a0862021cb61012a28542c8801516aa2d6c34d86990d3a151429f854717be010c0c1818f16b22be45ba80e102860efc0e484010e1e396c575818117220904001804f0b42130c23a88e30c46239c15a8b6516ad09065ab8af916b62d5442e8b650fc618ec0898b11111621f45aa871910ba1d34417824f07b200141f08c7304e235745568ab304e6)) (q (ReplayFast.packedGroup 6 0xfd414d84f887f30fe4289849092ab2d8c0de8746921f08ac7fd8b5691bb2cf45aa47bd8eb21ef2226cb59111e1ca422648db96c20c1428a465196a61a3c32886ca86f32c641bc470f8e1e303445c83c091af0f741eb8ea28dff287c37f48d18812129c2218ad31b222ccc6be48cb921e24744a248a591fe310a442cedd16a521de58e8ae08ecb3c9c60785e883ab2d540ee81d5156a17bc3b2486b853a217414448659a42347c0918e3118b9216e34b80250b51210e39485ca8bcb083c2f24607885a104c534456f8562141c1fc856f0c0d04f65b18327027920ee5ac856b10ed20965ae882500791a9e3538d7f10e22d5a406cb1d1019209617a8824906f15c458e8cbe9027066c14647eb834e1c020e9c1d30fb51a9e31484bb19e61ad43538a1913cd1f366c88a050a351e9e3a08e1a861f20dc46542f7861e0bdc3d347c5956e127a3e0ced701a908de10d82370ee1024e5b1809317be088a311c09d0c451efe27e850516d906ce50f81b2896f12dc54c44d190b621ac5b744c189a22d8a1f2c4c107c9143e6858b5316a23414287476b91c22b0c0e8404b80963c32109c21315b91b8e470896a8d7b2c2c5868f2f1d6d1ace6cd8b528d5b2d8459388d702a519de50f88db1e2a2502338c4bb1301198e17383188cbb2d8c27587ea8c031a247bd45ff96c613ac269439b8736385a2bdcb5b1c1e255470b451b9b3236b2274ce1b09de25547064217820e12ec685867d19e9077e0ec81df03d2085a23ccb51008a0fb40d78dfc88ab0cac53144379106300a21ac32d199110ce5ae874513f622120bac69b0d3a05d44a942d395f6369c1108b60858f0b1c1698674883f36a478a440d882a336a1dbcb510dc61aca1dac2a705662db21d4c1070976342c3608cf4870714b4201840b0302142c3d04353908a2782190c8c909390b6e46888b509d10b066f78e04855b368c6d287bf0f8a2dba14cc84d18750a062a0897c84fb31747644279817a21bc2cb82e7182d09be3188d1c848b24241938d56834b2dac4f3409396c61444193865c804f0c9c65b4025942a0a040138093004a1a5c13e80b916a206945b1866913c20cbc1228a0113e612ac22b840d187a142c5aa8b611bba2c6457683a914b20b6c5d482c10be2210c3b58a2d0f99069613e8281004e024c5b184ab0a120c845b040258d2e00945a98a1904fa0a0401384ab0a162d8c049851104de2d844708279081a0a645188b190c22069214ccb530c020a644a18843107609cc1568d5c85332d4c0fe8601054a250a13ccb530d2e2e6a137cb630a1212aa112c2f506a5024e140802716c61a5c19785c316aa08945a880930502009c5b18697065e170c5aa8383044a00945a883b710ca09f41c682850956142c5ac827904de141c24e8a1513ce27cc5008489186e21f414c8b5511ce1ddc2298d5d0e1e1ab43158f148533100478a845507c20a6415c80d68533234c5aa862b0d5a198c6ae82ab0f660a62049cc3716c22c6451880250502009c5b18697065e170c1db887d11163774579809306420f8214cc61513690896140802716c61a5c19785c316aa0e3413e84ab0a160e0c5ac802504f209bc05c8b531112089436587a10912239a112cb5314322224197838d16c228c458c857b05322d8458c8a3116a628645cd8889044a0b1470f83e085330a6446e861114f90a6650c82990bfe0f021c1c0df004e0a0413e83b50705098e131894a8707009c1408697093a242448286d9187a2d5428d8e7b1b610b6e5b08a311f81054e1f08c5f0c9e204a012c15316a202e40138025050209f45b184ab0a160e0c2848b6105b62a441d443b58a1612aa1c1cb53143211e430582fb0979054e1c1869702a60cbc5b14153804e0a0413e8152875330bc0d2438396c223845488725158619c20a9c2851a6e054a16fca150d790b6e5b08a9103fe07ec58c8a311a9a069416f8b63115e3522122c86516aa10344f04153876a2d52013c02716ad03ee1e087c100f503161c18a6e804f009c5a880bf017a03145b1406b80d601e412240c5909a030a013c42d004e2d8c0618427086a10cc06380c510862d4c5988b6101f60b6c5e78b5519f2142c7f98a73151e19da07dc0fb16a503165b180c316c610d421980c716a61ef421a8433018e22245a940c3885a10dc54940959b9612b2013cb63174a2d8c013842d16c20254061884d086d02565b08b6312122d4c1938516809702547874025966a10b434b8025017a019c02580c316a22d4c50c8a9513ce2d744528152804b2cd40628b350d2e28645cd83a913ce24245b5802516c503165a980c511fe2d8a012c41d083e23fc70e80251b422d725bbced31fa52da676989870d892cd659a89090d2e12725a4c8ad1b092296452855715c52d16099809101d92cf61f68045170d033e1f680ce966b0a0413e8b2e966318c46d4461f91fa187a597ce7116c52ca64718402964b0c9c1c64b0796ae2174150448b891612342498d9695f32d4c44486950d952b760ea81d915b73c5450a89408daf0b7c36b466f9b4a368c6fb8df91eb620cc3374ac18a86321c384403f87b22e2401f85d28daf0bc447742a5858a1b5c15283e091272d4414e885d112603ba555c17708f92a7e335876295272e945b04a8b8da62d821cfceb31d920e7c760466b9eb619aa4b6c96d16b529c64848d8292db) (q (ReplayFast.packedGroup 6 0x383467a86bf1b9e29cc5478241029501d601f8e0d1afe110c204800b1b96376457884651c361d0474e84bb1ff633d201fc0751a12041c01f8b5315a610244c38dcb1bb20b0428c8e1b09de383c3818d931d3902a6578819a807f2d8c268803f0b222bec571403f96c601d4684810716a600fc74b80a90c16287c167807516a602a450f803f1d2e23f43058b6309a2342408380bf017a0094266891d1242249c46585b30a162d8474284ab031e069c0648b54859f0ea46c9869516aa13d4444869515862d8453882ce89eb232c30f44cd91fa0342054cb6300ea34240838ad308120c9c2668a7d1bb602a40128e0f08ca386c6e58740815301d4684810716a602a403a8b6316a600fc74b8293034e036c38040a996aa364c054414b88ca052c70d44d180ea34240838b530a1e13446c98e0f09a22b4c27a80a88a1f01d45a9803f1d2e036c03a8d09020e2b4c2048e0f0a1e01d45a9803f1d2e148c50f860b0d1628fc5618cff08ed148e5b08075085a342401f8e9711fa148c34c849c8a47383c0838ad3081202a4149852316c61b4c05d8d2a8a471f3453e8ddb08ca386c6e587408a1f3a7453e8ddb08ca386c6e5874089eb10b420482230f9a29f46ed84651c36372c3a044d196c60c9c216803f1d2e2d540d384eb09a6141c5b08a3f148233fc5c6447791961bfa1d4c0a9042f0a4c3f5418f807e3a5c4658577015102ee196832b195902a67078ad3081235f43148a7d1bb6119470d8dcb0e8101d65b180bb042e01d4197869d0d362dd203ac217015202ec03a803f1d2e063c21686d30b261b4c5b0868b11fa0c820c7c18f0d3a1a6c5ba418f807e3a5c03a83a915a610246be862914fa085c6c9885d140a10dc6f1814b0a3213bc6dc8751031e26b210bc0a9007e3a5c03a80bb07522b4c2048e0f14de119470d84d115a6102450280b91b9637643a08dad0c5235f41498813044e08a42cb8477085a181410b868f171911de5398cf513fe11dc1478683094913461608dcb1bb111de4ff89030d0e278a147c42d042f16c454540a9807e3a5c03a83a915a6364425382171b22129c03a803f1d2e364c685810715a61f3453e818f0a1e2a5427a8d931a16041c56987cd0151085e7078a6f08ca386c3e68ddb1b961d020c7c9ff0d12129205dc075007e3a5c5b18477031e085c14780b9036a0adc65482871afa0a7431489c501750a3e3e68477031e23447078b630172110c6be8293034e29bc38084651c362964160421791a2383c53e8ddb08ca386c6e58740831f2bec38d80751b26342c0838ad308122d8c5ac8de3151e085c0d381b50f9a063a10bc2b100ea11dc57d80b9051e00fc74b8293042d0a3e147822b15c5063e0c78ddb1ace36e427a447796c62bec6c6426f9c36119210bcdcb15de364c685810715a610246ec8af110ba1d342dc8a051afa18a46ea87410a3213bc0548751031e26b42fa8e7d0d1227fc6f18c091bd61e04700876f106a2444557868913da287450984d11c463cb20cdc7a708c901d603a803f1d2e3a7410b8107171a342a03ac0751c1e35fc221840914fa376c2328e1b1b961d020a5cddb1acd01d601f8e9701b6342c682803f1d2e0b7c6bf84430812041c74e8a7d16aa33d429180a9152a13d201fc07516aa35fc2218409007e2d5c137850d1c1e2c0403a8d7f088610246e58dd90e823a740838d0b097633d433d88830c821ef43ad814a807f2d646f18a8f0a1a2c047078e0d16ae00fc6bf84430812372c6ec403f9ace37bc74e8e05020e12ec7698f5b0cde342c67a8dad11121a9c33d8d991b22066c5b184eb007e11dc3ad87590f1a19f450f81a48f1b287c45581b3126509be03a8d7f088610240058af11b9637620a5ca1f04de24ca03ac87f08122b4c08384bb1a1633d43c6887f08122b4c0838d090172110c6be8293097633d42538d9116ae21c456e8e0f1026143403a81071a16287c25d8cf5061219f45ab8dcb13962bbc57a8de1044e08a413789330e96210c345842d16c22bcc5b1407588122b4c25d8cf516b2378c113822916ae372c5778af500ea18c4497407588122b4c0838d0b097633d433e8a1f034a1b0418489330d162d845b1840915a6041c68484a71b220adc2218d7d03360114275859700ea052c7e74af38b2e1b4a137c4bb19ea041c1378d0a95bb102456981071b26342a43fc00b1b963764578850d16021d047078b570582383443f8e0f16ae364c685487f820e2b4c31482411afa364c1498b5314e602e467a8e7d1bc637bc7028ed31eb628545108b5d07da2b7443f8b6295bb1a244f0487f915621fc1894abb820e2b4a54acddb1bae3caa160cb591bc2272c1604a938232024407c401d9eb600742a08b68951f002c5788dcb1bb129f60058ddb15e129ce5a98d0b1a0a06b2537c00b15e229666e58dd8930f37845ac800b15ea2bc44e58dcd1bb11c163ac896e89b31c1426c46f59a421bd468f4125824a2d52250c72b09410b2613182c892c708845ab44d992c6136248dc1230252261c48d4a2d8266046444249e596a602e41588bac936b27f44f241f396aa0bb427581f29303011c022876c92fb195c50c89a889e31d8c6bd84f116ed14fe57d8a310a7e0f8460e8e6084c7098c4a0424791fa091a4b5cda31b4a00743e18f7e8a272f4476444f9802a109c2a644919d923b2c7978aba8537) (ReplayFast.packedGroup 6 0x2f460da8b5503521afa2efcb5317a22d4c34a822116c2109c2ef8bc517352f4678583670ca62be22efc22116aa1d345aa885d16a62d842ef8b5516a606d435f45df89ca16442ef4bcf87b60e1a5e5c65513512f1e3f98afb11dd2f1648486d2873f2a6c1cf4bc38f9617d21aac35516f1251e191865e8abb0bcc21a44df928630ac4a343f189be15741f8859e82773234249813a8dcf002c5788dcb094d11ae628898708d61b9a1f7c8fd07dd2efe74b8cc4977b117c7a447058e0a1d8a45cc43f148921967c48f8b198612647e9415190ca253a0a7c3bf109a05440a745418f96150445c46f99a421be468f4bb798a2261c5b744479d560d8c55244398872111a5dacea11d66144a5d7c95b1c9d2eae74b8f6290f7215c43d42419bf209046fb40238046008464a41fb83de07ec7e34ba9841a083c7e3401b8032006c64a4ba796c62bec1f38ae3114228ec464437994620de25cfcb6115ce2e942b88dd2954b3f6c4ad876e93fb0cac5c548b99e12087a324c7df1172065214ccb6304660a62232c9fd08c918be324862f0c551b9e7c48f8b18a234f455286e6898f20642634b45968a2d424a5c8d905ea2d244a5461397c20f822b1c6131fa513c667a867116a2280c278454d8ac61532371cb270caa1b8a5c4c69b0fd50bfe348833f05fd2e160368bc4925b2d546be87cb12592e0e7f586469703124477648a59b3222925bfcb59164e30520e9cc8503e905e60bc81d314c12bbe1a08250951f378c547420b9576210c5bb820b16aa35f425d8aee96f73d2412147858dae30a41f040d396aa1e140694b779f4a13ba5b4cec90e052cd634b802510952abe6ac8aae96672c1425d8dea89df378c6f58add09dd012e0258a2896632d741f6808d0a7d2a5e1b18a96963f3c341f18f0e960b31ac00e86469333378c4cc8b588edf3a7c58241159bc62d6474b8d450ede04543e586471d3d2a3e7d28a8e961b3e947f547c987be087a025c7c90095248e4918058961736541a64b058d9204524cccdcb18ae2662579cb631d0a1b4a577cde31bd62d644ed84ef003a2b766e58a029333191c491c01d18d513965b1842709c923ee28488668d6f1adc7cc89228a7f2d7417985570795121e0fd81ff041e14fa20acb61090e10540bb856b08151bbe5a9809902321bba166cb5d059a2662417c8fb117117d62fa87631d2e3d8c417850095a72d6415e8bfe80572d4402284eb113600ac1a749019b221db46c0890095633d8c7698f5b19292abe3358fa2955722ac7b54a999ace1d046e78dcc952f0e2c7ed4a95940a3e945028e0d16ae373c6f18a8f9bd6191a2b3c5670ac22db24b7c8e30cbd1796179835682e72d5455a8bbd18e605cc1f0442596b61a544b74013884a2d62007cb630026003c0d185e495170b046e687408cef3a7c33b4a7d96a22d4c6828cf51a1638345aa8a051afa2d5c4a78dcf1bc529ce21f86b1089d29be28584749483138c5204a598a062cda520c1ab1a69287650e8b54947f1d347c24a1d90ba1a3250bc2331ad5052e4ff814a94271d8c00e894e940f2ad4681495f9d42257a4f6c2b50511278e1a08d6a938b10b451884ab1c8a2d8a2eec5f51406048c778428996b617745d98288917322e45b949879f122a947c5495385b61f346bf492d9fce280a3b6cd910ed91c161408a02822b3f6c3828f2f1d6502d65a9809b00b615f405a811492231a545cd4903853a217439d452b8826141c193852a92033e9468c84ba91a31c645828ab31d6122a63ac88a885b70b6c6d68caf176e19c2323cdcb16ae31ac32389cb1bc6280a164ca15059122ae72588c11e2d22966d68d27020d224e5018d270be9100e21483051a2d058e5b08507080502960b180a51b0d22463268ef290ff3f247b1487996ba2c24535487596b22e6463a48598bfe0c945f1483b845a20ea42aca1716a9210e3198d668eb72d6c3ad896e906b21c44e248138ce2280a3f7c89118bd1fae50a89e0848f2854123442188422d8a3ebc09d0ca619545a98b59056208ac11d442189d610823decb570c7a2c2450547a78a1232623c6c01506cd1dbe74b8fdb0e0a356475986131da63a7c7d28bdc80cb281c5ae404d80ca0132083c1071b5a32bc5db8fe68edb2aec6cc8caf0f9a35fc7f3475196aa35f4502892c8e1f12ec7d28a051afd02a657780a884df18a43198af11ace09ba0d6cabb03591c167678dae8e073b3c6e146ff9d9e2c7a35ec8790d791b2643c8eb88d4f21d435e467790ea3ae2277ce0309dd191e7018e16894f129c6ec4641894e376a005c4a7001510262048dd88c6710246ed46298812002a300c7d7152d17d63eb8a9889771f5c6eb42db897618ca0f6c4bb15a5041e0838632838713b428584d6812b0b6c1e0405980b2025209bc1cf038604da0dcc1b903d917964528b628ba31c3c34841e983d219da051cb5916c2028c55545b19e2a254a256c0590959164e3f78b568a471d3443e885910a9143e3828b5a894329042504027804e2d8a27ac60116b513463478646899b217c449430186022d42232cb051561092610782488653079c18b4011865200421d4cb7f16a1077e51d81de859f2864618424183f617920cdc929124e1db20c7cb5d0c0a1b241e0407b920201ea0a5c8fd1a5d00de01b8b6080eb28c401b403f807e3fec01f8b5b00ea1d342e88ad30812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c347878e4107be272410f85c0835b2d4c6858d0503590e5674f84471d660c1c1ca8e551dda2cdc764827d003607ec20283e5088917ee58e8bca8bcb04bc70945df99fe2e6a25dc27d097517262b88cce8b8319ac55c459f8aa6167a234c68f08d116360d68c6a89733d8c5664393947628e467f89e0843b12e416d4093812608740148b630726202210ec02916b608742c88b62843b00a45ad821d16c1161e7bf83e517d90e4e5ad822b12fd0d2e1c9834a8a831fbc636410d9e1a0434787453d91b233fa297c68f0fd514ae67f85fa89cb238c4be421d96c6084e0da84e48423114420b41c5937219b2049cb6300522d6c2c8809316a602e463d8233056e16b450d80550421024e2958b6300522d6c5a980b9056e16b42c88c7b046606d43108b590b821b8c5938a1511c201542cb8093087621341428001158a07143968f150782084c4a0821d0389084e1098c228a5700a45ad8b63036a16442728b608a2b1ed414b44f79c5e1c52265c43f1415131e7bc8b611f223e4c7c48f8b19863df424c8aaa80e72c44745401f803e01ca010c01f004220021c8cb37072112ee1c784048973349c28d44a19e0207ec7ce416b820e349c0b54463944a330437e444598ce092a201ceab161e256c35343f191b233321cac3071e0239541768b371cde0e4613e8f1f080a3e441c7c93b04950dfe78b86d086db2d0c7c7434d92a22ce2194c9511f050c3670c8b3886173c1c78e43079e0a2cb2176cf051e390af63148af48017002c57a42a38c522bc214cc00b15e109f67e18b3e84a33f0c568424b9f862b3a124c43f0c5506660cc8c0a845f2bdc5cf405b83de016a108cbbb053108262638b58840b26645ab420394822d8a0fcc683189107a60f381e883e3162c1f841d588062d820e9cd3516c506e641d8b58836314ac5b141ad831a18020d4c4a116c1067e0fe824880230774194400d801a00420cbca97088d063616d84ba82f7342c6be810716aa33d44d68b3282f3150403e416b835a36b20b2c6ed1645057e13e8eec829f13dc2f24143892e2a9c6948aae809728a43e3804a816b09c4614830707c1024e284805506fe12aa045cb1d1d15016e106819680532d8c110802880a3074c5ac40298052036c028808b012602d40498b53057a022c02d802900a22d840bf850915f62b8c5cf88a114761e9c464809914b6042a05acb610a1205fc0cf8b530fb6080c15e805b0666109c28a82a311b61e9c05a8b9901320944085817906da219a093c5711a2d024e5ac808b00a2024c1c7408b96c214240288029142a23f40af86950d2e1a7434d8b5306ce109c045817f0ad6172415e8dd311c6049c47e8a150f361922093c9410c1a053a045c029037e057c34a805102861a245a9869d0d3623f409383670d2e2d642eb8dcf16c2109c5ae8509033e139402284eb016e16342c381e303e2022a0afc02911fa12720a7c6ef0f4d04ee09d848d1919043e34e8ff080f731444c3830d12d101460148b5510ba1c640ea80510fce1a343a685f3024a1ed43bd87870f02043c5aa859500f6057a087c16516c6043c5ae802902d6053c06d8b5282d72d8c42e8b591b9e1ab40dc859109c905961b3869b1811057e4648c08829f2d8421388db02fe14441a08b670fb5034e58e809e80a32d8c0148b5510ba1c640ea8ab5142a23f45c483670fce1a343a680d30e8617cc09285d516c21e1c1068509084e25040a688e30782172448c402996c608845b08509029e00a40498050829f2bec0618ae311422e9c51d88c9065e1b4c2698b5509da30243a68bd880a308845b08029084e177c02a8509029e08845b08029084e2f145c4812700a1053e5ac817f0ad6374c0a7832b0da5053e5ac82bd0ad605fc0cf850910ea2e6404c809b170a053c0b5412797ce1e3c3c8814c81172d746e982ed11ae14bc29e89a680a308845b08029033e13ac02885910d76161c50a8045084e177c284808b07e605ec6e78fa71106175c102869703c6295c10481271e71022e014822116c214242138d2d0656067c27580510b221aec2c38bc5142a01142ef808b1b9e220c2eb820510a2078c10481f113d62dac44c812794fe047c2b38dd280a308845b08029033e1972014c0510b2200a45ac8dcf16a903f655b84d281cf011c1a6405180a208842728b6080a300a45ac8b55036a373a014cb5504422d8421385df0a1205fc0148327021e236c3a68b5d06822d9c3ed87b500a22152014c22116c2177c5aa802916aa1c6442e80e7178e06e2073c1b516aa06a450a822116c21424213856b02fe374c2e488e308c6177c15e871910ba01545e880e70b1a161c25c84cb03f203f47a58b9903722954053869b000203943c0879d0f2e1e7c37783c1111a21545a78943149a30a469240fd857a15ac0bf84271d522e440368b67015a064409380e507b20b84446839507220fb45b68b5d0496044a073cb5503522d84213850910ba039c5cc81b913fa2f62073c1b1036a2d540d4817f084e1424754859716ca2e2c5ec402989ca16446e78b6109ca16442c3858d16aa00a4117822d0b2e1d345b2878110aa014655b88fa80532d8428484270ad605fc6e98463057a2d545c8806d1d5202b40c8874d07b20144020802904021ed40c6821110aa2db455b83eb069623ec07384450b2e03f4218830b02ca057a5ecc78110a9) (ReplayFast.packedGroup 6 0x13be28c84028153386c054840284ff026413f8b630cde2d645a8890f16ae3fec2918b5506122854438871905622bec5b0856b09de19fc48489050b462dd404f8f1518b2396c544890b11ce15d43f1863707c2344462982d5181a074c33488228cff30145a84669815e35aa291c5230cde2d645a8809916c62d5c7fd890f16c2109c27785c30cfe0cba291cb5116ae2bec344885f0a462d5c04c8b6316a21a247fd8b61084e13bc19785c28a472d5438c83091812148c2d18b751116285425d866916aa1d3450089f316de199c55688548cdf2d445ab8e2f163a19bc184809e8cdf2d845a88b571ff62d5427786d918090f0e1e1803c89df026400a8b6289772bb45888aea87cf2f8c2ff439f942a3c544f042df8cde39ba13fc27f05be2d6c5a88b5d16ae18f45b0809916c6109c3de8b0916aa069c25589f910490b7e5ae8a2116a109fe5b18b5d01322d442c88a2116b509ee43889f9073d07e64388b5d0c7a24aa094c8bb10f1026604c8b5682473b943f540c39d5612ea04ccb510252217c785809915f62e8c5ba8a530b4502665a887810252026460289050cf6342c5a982df1d2e1a242528a0113e628847728f0b10be266c13d8f231f321a045ac8f7916c233cc7b28afb07ce1f1c2448ba316ea23ec6c8868d162e2c4462485a316aa35fc31086e70ce20ab404e871714962c0409184ef01423e2c48d805903f10266094878116a2217c4cd827f16c61a2419780c316c2141c2ff84d316aa2adc3a687191a7e23ea03ccb5316b2026408880790af11a065a8812910be1a247178fef0eb2331a1f3cb5102522d8457d8b6315c614242168a3914761a0419783e70da6134c5aa84ed0e32205c3aa88fa902f34fc47d47bb96c613ac5f181d28f032d447fd812916c62d44344832f0186170c5aa830911f519264848910898f131c4a745a38c621f8a251c8170945144e755894f15621c1225dcbc30e090e7e5ae863d08e2304c2d1412996a204a44fc8c05094a241c3418316872b2bf4324438f8f7629aa0fcc403072905464828ae882532d6c1cf8e0f16a204a45b081b111463a5c67981ed16c6104c2708c05121235a4284868d0c660a8c286890716ae36447558f991e463b947bc891911f620843e383671a162d546bf8de310862c5c588868303f219c470d84a5134a048c3538d4513e628047878ef91bd61bb43c082ad1642320c1cd838f1d3e3c047598eed1d920544289439f96a230145ab890716a62462094cf651dca383c5ad8b6116a230145b18909127604a45a88c05120e23ec5ab412996aa35fc69b858b0b1e25447558b5716a2228c74b8c05120e208467981ed05b6210c70d8d4504de1a9c3768de312123e645b18f231ef22d8448c8ba51a161f1c1b386d3162e2c4434181f91b2212944d2867113e6280477c8f0f0f020ab459084bb151e39547768e9f02520e7a4a8cb5b16c6069c28385ff174a2d5a49dcb51180a241c5a98b57123314a41b349019e2a301247dc87106ce18c4497478f963a1f1a0a1cf891f16330c0a1416b82d61a32104c2090f1e0f8247cc32709d6069c69b87b71b190ede5a88f891f16330c69e8aa7076d1996332876e91b73f1c5d548d796c614240da841309550ede2f883b689c72d8c27181a709aa142c12348a393fe189244cced318d5225618e84de90ef2bec5ba8ae490eb1c947e34867946239d241dc8a31a791f1e3e38ae088ff2c7423f865c906b31841f0466f87ca320a277cde31bd6276c33784ee82533be40944821963a21dc3e3cc2f15cd12ee78084ba898f008c5d4828089771f1c3ee8e551cde3c7c59d84c7097512e600d84b88f033f6c3b7802317523e5c547407d83da0b6c319818d1e56386c3b78fdb0f0201f2409c18d1bd5203643887190fc5202e38b859d11dd19fe5ad867f0cfa316a0a5c14b0d0e1a0c1b3407595f601d222dcf891f7e116c036404f9c9a013c3f5433d867a0c743a448098ec619bc4a7458d970628143378d7f0b1919ee42f867b0a522faa392cb590c9e206431645618aa2158427c46f791c21c9458c8042824733cc3468b5112023e946908d1f02461bdc77848018fba39ba2a6c5510a9913d65ad888309e91fbe41a8b548d771aec7b247eb959a202a3eec8f906151f1e77c83068f4f2d845488e86818f2d6c0638c708b9326c42e4874887e328941f8479f901a2d623cecb5907821ca40fa479b88120a8a3cbc64d0ce91e460d484628f1f1f0c7cd47439b221d0a3c3c0231fd11e060118ba91f2d1dee7558e1b1a8a2a947ed8c6b048235623a1cb551afa2814409472d976a3bb238acac30e5e187237ccac319d519b60dd87dc87231c9457f412d9d2e2b52095c1fb1a7904a66908d1f025204ac0968c831cde0e42194cf6d065119963608e96825304a437c83e4871f39bc2938e4d1f9a19b459d866504fa3d94202838f098f3e4441084c687c73c3478783db07c61efa382ceab175e140237ecf3d16a51bbe1868b3b10423de2371c30911291b463af89888d77199472941039c9a040c7208fa115951ab63978ac30c16223c30e468d83da254a336ce6f0a4e0d347e6827d1f220e3c202465d963a2b9a324cb1d15cd18ae51886008c532c743ea439196c23de44b483908c4319046b3460195fa2c6c57543958dda0e522e0c24b08090e567558ef9072911163358704843f)) (q (ReplayFast.packedGroup 6 0x26b40d687511f7e0d0c0c68cc50502082c08a8ebf0d0d1f565aa82931a622e946c380450bfe020c48485971c2a1592371c6bb198a1a1e6a288428d07228c1a48992802705fc21684291d0a32b439c80128c470c2447d428d89262d8c02a809316c2142405c82b7036a00a420984e109a60cac1978cad051a34c438c8afb053a344c5d188a11476293c680861684fb3954641827c8927024c5ac847e862b2c743fd8314891b2d6458e872511fa285457d8cf10fce091c2f98bf285a32bec16843358ec62082168ca0b0c621b8a147c3ed1d7e325419a8a92828f23f40d986050781042638c87e7156a17cc17f40a38126028c57e8af6815b33fc12b40a3851e2d5405187690155028e1478b5501262bf405680a315cd02b65b181b501262d8428480ad00522d8c0da82b717aa142458e8b590452042402a8e8482132d8c0da84aa815b1f5421684aa8157202c341890081472d8c049839507da28542b88b6116b205fc2c5858f0a122bf405c82b7036a2e941178a850a5a238c245814704c2089c1148149060203cc5a6859707b20ef426980a3092602b417580ab091a0d0c16881091ac1051e2b88b5902fe2bf40a38ad300da02b404e862307b207144c280031aca105a147c09315fa2d8c0148ca915ee2d8437d85711b1a10b42c5858f052602e432e8b590a5a122c43d89f9094a1784341868712120a3a43dc0451699217e4fa86248133026441347879cde1fac3c34843854639547ce880104a1208675581ed1f3e1f74151882082df2d64158816f04751ef638787bc90773aac5828cc508890a0658786a700462ea41408b769043395413e481795fa219a3aac7630ea91cb6737872c861b2d7431e84c284a33c7c1868250895f3aac1b184ae901727e425247e39c9a092a13ecb3704f91cde7ca824a84fb09f47378737080917063e48f00888b07b47ce802317521112128c70f04a21702061ce9701851f865d885968f93378c5ac8a130a2612b2396ce4d0a4e092a1cbcdcb1bc6315c7558b5916ae0e6c662839684973f3459d827d0496101235dce1b0e590e5e7ce8e3d072e2ea420886ba8f2f39bc78087968f37393407547979c9a1e1e29380ea8ef72c5400446bb83da3e743c3876286173b8c0f68f01061639bc342816b01d73f3459d827d01d6092e125870f0e2e1aec65d415f9d5635146628447060e395459b827d01d6092c3878f1f02be39ba39bc737049505ae77181ed1e0205aa3b5cf8d0d760db239bcf1f0e1d1cb622388990ef50a6614c821d843a1902373c73f0c81057e64182ed1e1a3c3c7208f0113aa057a2e1cf630b863932372ccc50c8f2c3432346e19c9a1c142e1c4ad1e010d6e64187dd13560d6a292c67f0fba3c04292416b9dc605aa094c12916b9164e6e5879a898f28543b544af9d561bdc381895b198912a67558f9f095d11ae47389b0881f378c5b484c7095d030e289801d01850ede3768cb30ede3c347878e410f922a3a163cb530dc21e5a13fc95f1701093e4d586e682d705ac0ff810284270ab44e98ed883db3aac396416b9dc62d74726873702073aac081409996ae2d4404c8b6302d609fc5a98591049d071e19385fe82d72d5c0b58ffb16a105ae5ab816b04fe2d4c0e38b6316c20264213816b04fe2d4c32485c2838f364c5aa416b96ae2d443f18b5510e202645b1871916c2109c57d827f16a614a450c867d06122dd40b58507064e28dc163835482d73aac5b18b61013212a45ac8b5b04fe2d4c5a887e316aa378c7078cf31a12084c6c886e51afa071c3f78e97140a253c4af81ed02d618cc6b38e1b0cee124413786bd10e21c6457d8a190cfa3c8c7bc8dcb0b260b1c2898ee5081e2d4c50c8b510cfa3e247c58cc3076e2a9c67b89f31402225c235440f8d021fac15187dd1df239bc2938fcd069a1c3c3f084db1e1a3c3c7208405081e272462e86b70cd601bc37f8f8c8fc72d4413f8b5316c62d8404c842716b619f419785c28fc31fac7e6870f09b6101435b8f8d0dfe3ed45a047bd89b61e0665d84051f1a1ada1aacb5509ae2b045c583548a3b383c4a78eab0a261a043ee8e6f1e3e3c0459d851d0fd6390465d8edf0e2e3e343c0463780462ea454f459396ae21c42c9451d9c1e2b2c1bf8cbb0e2e136c20286b71f1a0db46618edf1f8e3d6c28e42c796ae18dc16387e08f03136c35b8404828732ec38b84db080a1adc7c6836d02863b823aac95f17023c02235cb53143219f42358bb70e6a2204326883a895f2da44ad8490895b19fc4ad868086b73b947ce431d86b623a4534831d17e10a8e77c830682f307b40b58633054606345808e1b0d4e32cc3768f0d1e1e39043b789cf02f112a613f84af16a1073e25684d91d4212a20e3c813124506660e781c7033108760f6821d0d191cfe3b68abb11491c5e7c98c6e84a33e44128470f9f2231ba37fcf6d1ef91b2675086c884fb3e6413e44db9f32136a183c6ff060d1bb637683068e0725dc59046f78dfe2c82373c6ff164506360c68f2a8d133e94795449189221c0a340c4911ddd19fe7648eee8cdf10fc04680ff16b917f62fe8b508b1b2afc38244e3988a138a28cc5190b1919b64058b568b931cfc2e440218dee2d8200cc01900410e3e60d838e841705ac10546698cda2d8a00fc019003d168e44984b68833089c20c452390f62d6a28cc16b0e1d) (ReplayFast.packedGroup 6 0x1d8c6e58a02846b257c13f82a30469124655a8b7518b217bc74d44399cb60f0220ec94f12bd102655e85b486ef194c62c42eb8be6221a16dc9f50cb109d6119823104ea267a157cc6b0af62a1c01a427d911e338a11ccf011e3e39343de423590020f32117cb690c6e12420dac8af0ec9063e57e863b09a2063a0bfcce1006e3112005cb591396378400584430a3618cc5458b011c361a9c37b8e55166e3f9c50187630922320c7378f1f0e1e136c20286b71f1a32ec7268f010d023d8c2808fc7094633d20bdcf9d0c6e09fa09dc2b1047208d45a984e51a2d003e14981a7188a003c380841d10dd024e2ab8531081900d63b68d9116aa35f45028fe71f0d004e41d8f00801b0bac5ac82af16c606d4014827d16c2142400684eb08d22e94269400d806a2d745aa89ab1df20bac6be84430b262d8c0da8b5901261024009858b0b1e09f45b0817f0a123de40068eab08723a5c7b28f231bc62bf477180291c1e3a3c6d3822f174a28ec23e80ab027633d416d86331ace386c2778cb31caa0b7c68589ad02f6204c08a8cc51b96320c222837688d32424196832b04de32b469843779cde1cda16fce7705bd004e04989c517450036006827d16c10036009803516ba024c5b182eb16b20abc00684ff04fa05fc5ac848903aa32b411d809d08d20b7a009c09316c6003401a8b5d05d62d6457e8b530172004c4f284ff04fa05fc0da851116a61f6c37d8da7045e2a1423e89c306ee1b3a27fcb63001a144401a8b5d05d62d6457e81b5005212ac6fd85bc887300d442f8b5c8813024c01a8b5d081216ac5b0440989fe10e474b8093006a2d7479182eb16b20abc6f18afd1dc62d8c0da80291c1e142446b82bd12120cb4195826f195a34c46958dcb16aa35f414e84430b26102477c89ab180a33d416d8d6718ae386c27786bb1966320c73785ab0a4e3de41258e4d19263c040c3883b05be26b227fcb63012600d45ae8afd036a06c467d8b61085a3a32249ce6f079910e601a885f16b90f3672a825086fb08045c642eb812600d45ae8afd0cb909be05c8699079a2d4a01bc42d082600da083c0b90d322cac5a94035904e2d8401a8b5316c6024c0838201173624245d286d284031a4c3478366820f209c5b08b63174a024c01a882716c2124c100848916c606d40148e0f0ac635f42978e9708723d941f68b5502fe1424255858f0b1614b46e9813b16c606d45b0850909562d4c2448d091576041c3198d671c363aac6a2860b04de1a9c50c8afb1bc63c8c7bc8ba30df6228451d8b171622177c67f89071e2a23ec73b84d10ca633d477286db09fe204c35d8b05198a0bac13b8261168e015476f884285d72d840bf82af1ef201b477c8edf0035092678a85de8403024c57d8201085a2b8a100cb63005206d44138b61092600342d183ed16aa024c57d856302fe0abc284803516a62e8c37d8da7045e228451d8a8503aa14b42ef8cff06fa32b44838f1504020bac03688fb0ca609241ec89c300820ea22d1cb630a1212ac21485bc8a5f00d45a980930bb110e657d8563104e2d84249817f055e2d8c284803516a606d40f884130b46138446b82bd0aba163c484832b065e14bc6028cad0d321a4c5ba8739087214b4350808d0bc917fe0758f01093222aa2eccb8d0d261a3c1b345a3806a2d4c04988fd171a14bc34983668ac7024c23f443996c205fc5b18509036a104c21c87e10579124e0498b5908fd0d0e7d982df95f63a3c4508a3b01590af62ec8b62851b342455d82bd0a1a1a9c6be81071eca315c635876f02ca3954684873f18ae31ac7b28b531afa0a343b1827f0fba39bc07582510fd6330c4b58fd30a010a366848d7d1fce24b414642b7844e32b42cb8662803b34247f38cf516a613c43e5801d0ec60a366848b531406158c2d1427d812606b2111ceab06c6082c77289ab13ea1c0c74b8e55198a09445b4835b1cdd082e7558363088e2084376821f04f9015638c8ebf1d82258462e896500a900d601a8220835b2bec43340558b6a35da01acb6316c2015401a8b55174a088a01ac05516c62d8405c82b7036a024c014803508fe2d640bf81ad16c606d45b08509012602e402a803515f611fc5ac8013064e35a42ff817f0fb60fb43f78349142a065c3f3829d15262d34169822f138614b20d6c1ad16c60c9c28481b5006a2bec5ac80131ad21374255817f0fb61ed407e85ff0ade1c641f6829d052e185c3a78047018a09845b1858b01262bec05c82b715ce23ec6898d71087e093407a41ad85120b4c0ea8cac832f24a448989ea814709fc3ee8f011cde149c1258e4d009e2c7c7b3401b9a8a065c66286ed1086395400d81fb05be094202acb6316c2142405c82b7036a00a450a87d5142a024c7558b6316c214247bc80a31dca02e415b81b50052383c1f68055092605fc6e5828d1eca2bec23f8de3002612ac0d68b63036a2d8428484ab04c2163c14a809315f6124c0bf80b9056e344c47687c705a608bc21f8d710a5a3d2424586231c2506b62c7858b05123c8c16988a1045e089c114852d0b2e122c6b48af31afa110c20486831d2e06b448388fb19ea0c040a48b4d0ea23f3c7df83430e8202a462b8c6b1d7e386c37141ad812602e43418e970052372c6be844308122e8c51d8f231bc60fb401f8d051c1e38542ef8cf5060205245a68d0b02f6))) (q (q (ReplayFast.packedGroup 6 0x3ecc11283f118b1089613e844d0cae2c743928f1519120fc429540ab91fa3ea2032cb5d15fa2d8c5a980b900ca0c9c0558b5d13562d8c0328327001a364468586e70eda2d4c6828afd1dc6383c01f8f23055e27946e587411c3609ec1cb8f65073a2d847bc839508e235f401a86bd071200fc0068d910dce1db46e587411c361af47b28a0516ba26ac5b1832707162bf47718f230e9e1d2c1868cf509b21b247ed816509223a5c13f8bf91cde08941e6438986363a5c3b7816507120f347378ef9190502ae5aa84eb034e16bc055438996ba2bf4112cedf1f7e18ec4de879900820e24414822489231c645ae8afd17ae281a238c8f916c50c6e5ae8bd7063617b451c8490873b09ec40b8b5c872f09ec5ae80650362205c5b0427b9c1e00346c88d0b0dce1db45a98b63055e372c3a08e1b056201944f28719140a2d744d583270172341457e8ee3007e3c8c2c8859f18e208ac6a18d7d1ade21ac7f386470d7a0e5c7b2882716c23de463b84ed04f60a5c138847119ea1ed416484d9018e3a5c364895f04fe3efc3b7824f17f239547378b371e3e1c3c26d84050d6e161c77c8f00872f01940d88b61104d0abe5ae8b59072a2d6458e800d16ba2bf45b186fb1c1e364468586e70582386c4e58de1140a26ac032832707162d4c05c8d051dc600fc791859f055e35f435e839716ba2bf46ee439796c23de40d8874718ee3d946b784ed04f633d44ac86c91fb6059472a8ef9190639bc6e58d7d16b2272c6f08a0516ba26ac77181cf1f3a3c04726832916822b2c2808e9717ae20bc18d84910bd902ae3db80ab16b23a3c10b40ab95fa2d8c03a88f916c101960068d911a161b9c3b68b53017234145ae8afd1dc62d8c7078f231d5626ac0328b551afe0a4c02284eb034e16bc7f380a51abe1c7440b8f7903f2085c6e5858f0b161d04054885f072a386c6c685d31d2e378c1cb8a3b088e2fe405581651cde149c67a824b0ac63934566887f0a2507e61ca8b5880cb2d744d5800d1b22342c373876d1dc6383c7918a0500ca372c3a080a91c360e740fc8cf508ce2c34323844702ca205c7bc885f072a3a5c6f1883b17f239bc293824b1c9a3be4780439d9c1e2d4c5b18065017216446388d431ade00345b18b5d16a6209c7bc8a15073a378c7918ee31b22342c373876d1b961d0470d8a051cba35f47f38647088e26ac68281f919ea13640f68bf91cde02a40b285270c02378c1208705159a3be42f146018636030c5668e4d06522d0477c8aca8bc7393456584a396820ca21cecafd001a2c7440a8ca711e21fe43fd87f30326322218dc71916ba2ad44fa88c505d60e72032c03f1c1e00346c88d0b0dce0b0470d840316b22d7457e8b63163a1bec4e58de113561db45a98d051dc63c8c6e58c5718d6111c0b2831b16ba26ac01f8e0f001a364468586e70582386c2018ee316b2272c3b68de11b96315c635844702ca2bf45b18b1d0df628145a980b91a0a3c8c2cf8d7d1fce280c3b181ed17f239bc293860116b2272c6e58de1140a36447f38a030ec62c743928eab16ba2bf43828cf50ed20c2431e85e30946019446d4601959a39343158f7906522d0477c8aca863718a418d8cf5096e1d8c0f68bf9035a39bc2938f7901d6393477c8f0086372d744e887690612178c18d432986521bfc59d871709b610143b586b68ba7372c5ae8afd0a32191c67a8ca5196a27e431e8d6d11c916be5b185910b3f2d8c0d381c90b5d162605c8b630b122d8c30085ab085a16ba2c4cb591cba16aa23ccb550526367c23c85d280af015c56c44f3960e0f021fac3f509e616242cf465b9e02013a16dc7b11d49014e7698fcf0afa014a01acde316b236445aa8d7d006a3f9c58242c985b62d72063c11b00a5010e2c889e3018d00865b08ac311c2285411585910042010c39582c913523c5415c865316a634ec57d8d1280a701041c480528cb3383c3b18dcb140518de1b0816284f709ec5ae463396ba2c240068d7d08861f345028d91151e19c467a863d101918366f1860c8c47099c517460d9b96315a2f9c22b1ade1d2c10c8bd512120ad41588b530c16145c0a6861d16c2316467f81810ad61f5c36545ef96a6182c50f8909048a38d446a82a48bcb2d543898eda8bbb24943f345d59c6a182c2858b291291128655a84a08b5f164439344a18baa16bc25045d18c1a290a250c5f3116d0bb6771876f198a3b8c5ae8c8305da128440f45bd96aa17cc3d88c6905d5168e42e8b1d086e1a6c04f458d89b216347b18e3d08210306097844e800f2e343478b550c0a28642dc8afb0e322ad45ba85d11a060cfc533874b1cb6027c25d82eb162e0f8400388fd0c4a182c4f8891f17ee16d43f340078c9a2c5c3a587330e322d8421380c114f2238c55089b10cb621b43d78881000d0bae1758b5489ff0d6c7b18e6f0d023c7c780870f009e13fa296c68d1b2236042964593942a23f44fa89ea8ac7364428888088aaf2ad4302874f0bde2d4c6118d428a5f342c3b68d9108ce14b64098d191f0d14466c88fe7096e1d4c2ee450d91423f8227fccbb09b613fa284cb59188e329c4f644ff9f1a1adc20244bf96a6287c25f44ef9caa320c73783cd01d625ac7268a030ea913963b1823489a7060453742af8eda383c15742999c1e0a64286821d1ace386c3538de30ce22a3c33b876f046a) (ReplayFast.packedGroup 6 0x30a2019c089056a07745b1819f00ca00341128b5d02622d8420980ff0066242447e89071e2a07140dd81a716c2104c2708a1f045615ac0a0812e838b0c5c5ae403396c6089404482b5001a01940ee813116c2104c07f81a7037606f4270819f16ba383c2df8cf50d1a00cc30681c5157a2b243ca832b195a21bc5448de316ba16fc67a800d1b960ad44358d910d1a188470d8a051afa19c45478ee3088e00fc20181311ef2225c79182191df226ac6598c831cde1a140758173002639320e2c00d16ba01940ee81310066287c305894512820c7c63987b9038a0b742e341c5801a2d8c5ae8065044a077404482b516c2104c07f860b143e25144a0831f1dc6383c0cf8d910b7e33d434686211c3628140d38d7d0ce22a3c223803f08063de46f18f231b961d0c77c89ab029a32cc383852b1d2e1b143b1830a828307f410781c5189a239c56f85ca825f1c340068ac916c2182c63987b903ee1c7c03683e10006121420588e30282250c446827305d21dd4437886a80273a5c00940e7837606f42708a1f0c1608a4656859700020ba467f83c10e0e34cc0738d0681ff2d8c59780bb81762f52019cb5d00ca16fc00681dd0262022415a8b6309c2067c50f860b044a08ac5ea81bb00662af45648795065621bc435812f0b961c3456f87e901fe27844bc86cd135d04be0328b5d025e287c0e286cd04ad04be112822b16c60ad40dd832b10de0a240328b5d025e220444b8afd191e20b42d287e8825f2d7403283e10a562ba2019c22b17aa06ec5b0856b07ea104c4a2894111c60c7c5288c7303ee102c036823b08ea120c2428505008204bc0ec8d6b10de00cc61c808101e9076605782e908a904c650f860b0d162b0c47b8f1503d2250429586c6811307745b184e100ca287c006860b16ba2bf4044813107d2134431a821116c2104c17881bb0b2e2b243d28c7305560ce444a8a6a826302240ee8b6309c201940068b5d0262242478a8ac90f420b742e34131801a0194112813103b23de45b08b5d03fe07bc40f820d0d8a02240cf8de3143e182c5028afd1dc62d8c707803f1e4636442df8cf50d1a188470d840304f60fcc13e81a71afa18343388c6b0cb2111c0f6816517f239bc29380eb18663a5c157427d96c6104c5978e73065a0cac05e828319a909ee01f8e0f033e00346c88b5d00ca16fc67a868d0c42386c2018225026207647bc81ff03de207c10686c50112378c5028ee316c63c8c0c78e9704f6069c6be860d0ce231ac35d865902ca3be4185427b826201945b1822503b22d842098b2f065a0cac6568bd5056209fa108c5ab16b907667af8b5c826302245ae813103b20c5a098cee31c1e067c0068d9116c601943058a1f03ba04c45b0841305e2069c6be84430f9a188470d8a0516ba13840448211159224242df8cf50ce22a3c223803f080618341128b5d00ca3de40ee819f1bc6182c7718e0f1e463be44d58cb3190639bc29380eb15d239343838f011d2e372c41d42199afa00346c88b5d0b7e33d43388eab140a2bf47718f23041e07f45d4881f02ca0864737852701d609ec4618e4d1d2e33147ce8acd1ec616843a289ef13ee20ac56e876284332d7410781fd103e2ea47718bf91f3a0b245df4211943e182c5ae87a1119a3c5416e85c682631a2c56180c19e2a2332044c06516ba39dc5b18b5d00ca08940ee82190c16287c57e827d0d16022431d8131018206042e58adf197903061fd856b0836287c5ae89bd183629ac74c82f50706238c4484089801a2d8c032860b03ba2f6c2708a1f16ba2bf4044890915921e8416d8cd111620b741f082ab11861d1457589ef13ee1852044cb63001a01943058a1f03ba106c178819f07e61a2c112856b07ea08ac2708b5d15fa16fc4c4850b15920cac2cb886f042202241f08a89030211d423e88e30882197c206835900be1724159825b018109f65ae8065044a2bf413e863b04fe344c6a1427d801a019450f81dd16c62d7411282191e2a09f40cf85bf0ad60fd420d822b0c16138457e89890a162b24255832b037635ac437821101120f841c98be101590e0e1c18475090a131429b430d84560ac447381c485e312ac597850b12122332157cef902d504c61158bd505623352044c0030f621eac0c0847d0d421204241848504b60ed40448131089d08462b583f5083608ac00687ad0f560604178847d191e0a24159812f042109f65618d5714f61e8210cc82716c107760328b5d1cee1d2c6b78b6300ca287c3058c591e2a3f145b084130956142c0a6419f80ca2d7457e82af072e003403282250c162d747d98db51e2a0c3457e8a1f111e1ab45b0821903ba09f40cf83e0872f0e5c5ae80651f660fc462c4397801a3ecc6da8f1504fa1c6450f8afd07260e241f083f10a550e2646188e9128e3032157c81516b9077644787b10a561eac0ee880710ed08665b1841309c2316410c82af00020cb4656430d801a01943568b61111e2d747d98a1f0c16089457e822b055e200c006888f04fa0e24394849b0f620c321c4cb5d1f663c54006827d061a0fc4295430d96ba067c1f042af96c6104c6b7874b18b212ac5ea8f150a16300452182b10c3a233c40a88050e4620d213fca1f0c160b2c25f89d7025233fa13dcf150c161c645ae8afd156a1814619870705d62dd43094225801a01945ac8a1f16ba)) (q (ReplayFast.packedGroup 6 0x33fc4f0419f96ba2d8c019871909da1dcc436893e830f063c5b08b5d006605ac24f842d0b8d04c60988c73146902d65b18033064e141c3348d3703621c641128b5d15fa1304255842d08520cfc56b886f0e020a740c38c590169063e0b5881716b905ae0328a1f001a182c5b18033064e08945ae8afd045605ac38c882716c2141c213856b0e8e1f14560818f126e24e448388911cee2dd419f819f0389063e5b1806500662d74112816b104e0c9c5b08507084e34dc38c822b143e003457e8393031e1c6457e8b6116c6109c3e28a1f07260cfc2838327158234dc2b5860b056a2f6c0cf893d11220d544368873127e3f6430a418f831e0d54137886a838b1c645b087c5067e2d8c2838327158219a469b8c7306aa07dc43581d510dd067e15a860b0c3a28d40c08c73038a345a0b5c1b116c2209a019c06516ba2d8c019801505bd00ce5ae80651cee00ca01dc5b30df20a92019cb5d0076241c5ba85c700763c544828c590e32241c75a818100ca287c305822516ba2bf4115855f006618ec6898d4303b22124419841680672d8c5ae8065001a182c019803b1212241c5ba8f150d162d84213815f120a316438c8eb50abe0894115803f1c1e067c6c886d91afa110c3e686211c36100c77188fd1d2e183435d8f79030210e47b28eab15fa3c8c7e38c7307c2000c0b58b61084e242415a82a70566022451a859b04b609a42858a6d08a61dc423e8495091e011c322808100e105ae0368edf1df226ac31986ed190633140b541d9897e277464b416b9caa39bc7ce8b370471057e38c8afd118623a41d98c0d0386050e19184de8113242422b8661067e31cc10a403b80663d940cf8de31d5608940068a0500ca2d7457e8ee31c1e00fc7918d910b7e33d434686211c36100c044803b03fe07bc1068c33103e1b1474b81310286145c032414396c23de405d8d7d0c1a19c463586bb0cb205940f68e5517f239bc07582511c9a12e47bf413196ba0ad4158827f025328ec2e3403b811200fc707819f001a36445ae80650b7e33d434686211c36100c0198f651bc63aac1128a051dc63c8c01d8b611ef204a40a180bb1afa19c45478131088e0d8c2c18a3b1cb63a5c7e38cc51f3a26ac1278bf91caa39bc07582511c9a3b7c5668f5b02bd04c670d813082bf19647b140bb96c6069c05d8d3682872d7404481431476171a0a1c00d00ca36447918e0f033e00cc5ae85bf19ea1a3401f86211c36100c044803b1ef204a411282b11a122d8c0a181a7006a04c20a1c065001a00cc5ae803b0252182c15a89890a1608945dc8b610e32287c57e8b63095610b4214842b071221bc63989030f561e14574852a82633d947718b5d1df22ba418d852b1d2e34f40af412996ba2ba462c408980ca287c1128b5d16c608ac044813116ba18ec6b78c5917aa04a415a82b113ad04c60c78b5d0c76019450f8393001a1c64305822515fa0ad41588bdb19a6325c3f68aeb1fb227dc4368614811300cc5ae8065044a08ac0cf8e0f011204c4006803b16c215ac5b184271ef22d7457e8a1f0e320e4c1c48c731d5636442df8cf50d1a188470d85ed1d2e351401f84031eca378c3058a051dc63c8c15a82b1146a1eac684850b030212ac6e981a71f5e35f401a894f088e33141278e550286396c7e38ef91ec626ac0b582ed159639bc25141439eca3c8c771800d1b222d742df8cf50d1a188470d82b11a122d8c01d8b61084e2bf450f871907260e246398a350a1612ac0d38035088e00fc2018eab0bda3a5c6a28cc5049e39546f18d7d140a182c15a87ab030215ac6e98faf129e2a6c7bc8f651d563b8c5ae8ef913562ba40b58c830a5639bc69e8f1f069a050a098c13117a9063e115863b15fa344c1378288826300345b18afd0c16287c11583930bda1c641c48c7300762d84213856b01ce142c0988a891cb606041f0806d048611f46e980031e6904c657485de81cf25144a081f711c6102c03684750586349425884c51e823032044cae918b100ee50f81311f8a3162019c06516ba39dc00680650112225c15a81dd16c6138450f822516ba2bf4019803b12123c5456483f30d161c345b0821108262bf411581d8807700cc10681ef0d8a2d740ff881f01120ad40cf8de300ca00347558225140a3b8c5b18e0f007e3c8c6c885bf19ea1a343108e1b080607a401d868b16c23de420980ff034e35f430686710cb231ac0f68f9f088e0d8c5fc824f1cde1a140758e4d1df23c0201dc1e9007e383c0cf800d1b222d7403285bf19ea1a343108e1b080600cc10681ef0d8a07fc40f863b01120ad40ee8b631bc608945028afd1dc63c8c0c78e9704322d8c2708229044e039c20b85971ce60b5c47f803b071d08665ea81a71afa1834338865918d61aec0f6816517f239bc34285171ef20abc075421196ba18ec7b0841713de27dc41885c70cce0b743dc41e98066022415a8065143e08945ae8afd16c608ac20d8bd5037607a438681d883d32d7403280330b7e33d450f818f1d2e3d7c0f488e3112107a67bc8f231dc6383c0cf800d1b221a343108e1b041a07bc3628b6301120ad4112822b17aa069c3068c6b088e00fc2018eab06c62d745028de31afa19c40ff86591f3e093c40f81ed17f239bc34284151ab23d8c5668e4d06522d0477c8aca83b304bc0ec81c591c62242097c86f10d6) (q (ReplayFast.packedGroup 6 0xda41c082fd14920d5c4ef82f5010a06746c3403195f600e47728b63034e13ac022829300660fb4707803f1e4600346c88eab006202e405e8699017e2d4c684860b143e1db40348d370db23a1419585970956142c27e85051486300418f88e3009a2d646f18621083202ec01d817d195a386c7b282b5054e3de45308dcb08061b2c16286fd054a315c04e8ed90482330c6358363088e01d438e8b5902fa260c1c98b8f0ad62aa411f869102ae064417a834b16d901d6410876314063f9c6bf861d0ebe1b5a034c03101722d4c50f800d0c1602fc34c80bd16c6069c2758045052600cc5b08a3115861dec0348b61006202e45a9869916c6069c03a8187039225ca034cb590076133c0e48069056a22045ea82b70b6e23f44da85ba80d30fb40228ac301722d4c097877b1462287c305869915f6069c1498f37058a01a450f848707dd01a613c8319010a0bd46c38c0d11a22a32026cb53111e0a94391861d1bbe1e8a01dcb530c1624241958245195a235414580ad056a00ec453403195f62d8c0d384eb008a0a4c01983ed001a10f4672817f056a2d8469b86d90062182c50f8065009a041429a808f010612ac6c3850b19aa1b444974031807e383c5b18217001a36440d3817f16c2372c25382c11c36100c5ac89cb1ef2339415a8de1087a16bc75580391dca0114149803307da3c8c5a98d0b1a0a2a4c3b68c5718d60d8c22380311eca01a40418d87006e228416840699c1e00cc01c85af16c6085c0d3843d19ca0ad40bf8b611ef234dc5a98d0b00623d94772800d1b22372c25382c11c362d644e58de10eda315c63584471d560d8c57d83ed008a01241498a93007e100c7918597009a023403480f902363efc05a8f651396372c006876d18ae31ac01f84031dca0fb47918d9106760f2c068871905a228e422540d19afe3f9c77c820a816b3a5c6628843163a21d2032c16d0d6a1ac45158a0b133900de3b68c5718d633d464f84b71f7e0cd2018cb5915f60fb45b181a7008a0a4c5498d3709d60bcc0f88037095600c4046806901f202d41e540318b2e06840aa81eb00622d8c57d8b59006e0192018cf310062121422c855b03062d3426580f8816b156c0c1406596b22c7417c872509c500e65b181a709d62bf401c83270f6e3a3c01c806516c60c9c69b889f16c100e6022829300660fb45b1816b143e034400a83431d2202d45ac8b610072287c74884eb008a0a4c484832d04de3ea43f481b313c215a44c5869307e62dd42d8403982620c6417383c5007203bc5138cad04da09e46b9817d00560b4c11e40d196c6069c275819f02d6287c006860b15fa2d8c0d3829300660fb4484832d065616fc026818f085612ac2858c0114860c7c0e280b90d3203444c781d9111e2f0415241d996b202ec65682b51aea0a9438e859d11c907165b1816b143e00343058909031e069c149803307da16fc026842b09563004521831f0a162bf427580451922085c21e8ce501e22d6404182b5020a2f043758d8703d6082436a87f51cfd067e69b84cf16c2072405a418f96c60a4c0d3803307da05ac48485bf009a0fcc195832d143e0034305804516c22e841228cff11aa05fc05c818716b202b465688a705160ad401d418796c22b0c518888f16361e9c2f7417f96c616bc10b807516b105ae57e8b63034e13ac022829300660fb45a980b9152616bc648817f0b1e162c2c48b61030e2d8c05c85af02d60e545ac4187872a2d645d282d31ad2061c02283ed1cf2105c75380f1078e0ef424585850305061e05281e30b2637f20bfcb53017216bc5b1821703f105ae1588468801f2d8c0bf800f16b104c647e8fa8825f2e1c0a788fd12ae38d2056cac312120cac2d98cad05160ad41c882a4809b0cac0228597009a36aa032cb630b2204ba019c03316aa01945ae80ad16c6069c27585910b3e0724267890904dd02b62e38b5d147628e473b80ac816b28c42e3403396ba2d8c05a80150b8e00cc03284d1147628e4056403396c602d45d9803300ca2d7457e813102d6061c0c78e8f16ba230c5b085070e320c9c57e842d147628e43db80fd05aa23d4551835f0e8a21e44f789f70c6a1d245ba85df162e199c11b418f96c602d400a8b5d0b8e2d8c019818716c2141c0328131016a2ecc1938b5d085a03f473b8a39147631cc38c8b75046e177a0c3cb63016a005444f8b5c82d72d8c05a8bb3002a00cc1938b5d09c21edc2e3413180662d7457e813116ba2d8c05a8015113d04c62388b6081033e247c588df12d2125404082ba825f2d8c0d381c91dcd049e34280ea816b2d740b585c716ba02d448380651cee2dd205ac71902d6019450f8b6300660c9c1128b5d15fa063c5b081b10a0e34dc33480b5030e13b425a81c50bda173419f80c915ae0bd4093893d112200cc5b18065044a05ac0c7832716c234dc2838669016a061c27684b51ade07140d88b5d0bda1c642e68afd067e2b5c06482f5024e24c455e8ac7143e31cc1aa877110da21cc0978abd158e2d742d283a5033d04be4f486930d1e10e443b83e1074a099c4db8b6e824f06f40068d6f0e32287c3058b5d15fa04c417b812703de13440ec8a891d0606042b881d5195a04ba093cc7307c207dc3b88273129a238c0938ae483b3287c1938cff078234cc6838d55008e3d1431b8d84838b019450f8a3b1472) (ReplayFast.packedGroup 6 0x1aec37688fb19ea19c4323883b01461f74780821f0e5900ee5a9860b15f628545b187090cc23004521803b0cda234c15f82a4811f2e8c51d88a115f613ec7bc8de316b200346c88d7d08862d54502851b0c821d0470d80a91d563c8c5a98d0919fe0b7c0a38fe7006a12947728e970d62111c0b2883b003a1f747b18e6f006f1fac01b4085801a36446be8fe716aa2814221851b1b96191c75589cb1bc2280c3b18f9f0e0a12b458e872515f60a74653848d1f8e04b2030c5251e02018203ac54118bd01ae0c9831480d3234c46340658fba3c047378061809e049a02ecb551ade2d8c6b5808d07d20fb46da888f143e182c1f88657078233fc68383bb1cd5015632688bf1361013623089670f0900ee38c860b029a31646bb89888063242428b8b61143e182c5b1832d0b2e3a141f984ab0a16053467f86fd06ee1b2a017cb6306560cb44848eab001a36440078d7d08862d54502851b0066383c01f8f23005e06cc38c803b16b2378c3108cad1c36100c0268bb31ade06ec26484c51ad6023419785e1180a145c3498cf516c22dd43388489151e0d8c02e80310126001c298842f1eca3a5c04b8dcb013a3314501822f0546395402a8fd9131e26344bd89f7125e2ab4361886d0c2901566028e0f1b22372c00e8eab198a342428b8b61091233d433881b316ea3de477c8afb143e182c50283ed1e463b9422287dd1cde3c7c59d806115122bac25d8181162e11d402a88e309fe250476f879519a9018677281b316ea301467a8ef9143e3c8c2ef85b1012a1cf417a83d107be273c7d7851c80bb2d8c48481b3065e1a4c1b3404d921200bc0d98b63065e1a4c1b3802f1212003428b8b6116c600ec5ac8afb143e182c5e6800f16aa164433c8c71084e12ac28585f319aa262201dc909005e287c57d83930e3500be5b1832b065a2424755800d1b22003c6be844316aa281428d86411c1e00fc7918b531a1634147f386891c36100c57d8719005e2ecc018878f16b2378c01a8cad05620d8c4358dcb1df2280c50a85e1180a13ec0168cf51ef23a5c061894f198a1f24254803a805f003c5aa871915f600fc707800d140a36446be84430a3619046858fe70d12386c2018b531a0a2d8c195832d12123aac791802f009a00bc3c7404d96b2378c01a802706c6372c14e8a03142a178460284fb005a33d47bc8e970186253c66287c909520a8c3ee8e6f0d0a092c0278ef91e0100ee15187dd1e0239bc01cc04f006f1a14125403180662d8c1958d6b011a0fa40dd800d1ade2bec1968909001e2d5450b80430a6210bc5ac80f7013a28542f085090e4a027c2e786c30c5a0f841d8836f0eca3bec5638408805f003c5aa871915f62d4c5b1832b065a00342c8843b18e22f544818b591aee3aec15a80df142a0cbc38d8ba5057e28e42558b7518b2142c2c0402d832e249c30b4027995a3eda007cb63004e069c2758327001e1edc00a8afb15c5009e5b1800f002a069c2758045052600cc1f68027017202f434c80bf04ee09b45a9860b143e00b405c8b53143e1a641f68b63005e1b04184827907e614a4499402f801a02e45a98a1f0c1609b413b80bf0d3202f45b18015034e13ac022829307da00bc742803116c61a6419740319ad2142c097804d16b201a413c82fd113605c40be8b590e322bec169806d048600ac45683d9087e250c0018767082e23d46b2402f96c600545b08a31101d00b605281e31abe00b41978b62805b2bec0168e851ad2142c03482791bfa0fcc03f8091005e00c4032848900d900c65a28a2717f601aa017c57316b100b65b08a31101d009e5b1800f002a069c2758045052600cc1f6800d004e00bc50f8037007602940f18d5f005a1b0433e8b871bfa27640488a9301f204cc35982b51a62089c01c816100c20172016cb6309d6011401d8d5f0e3a069c14981e3014a00c4013802f006e287c3058afb00660fb407881af08f200b447e81f307b20d5c4ab81690b66290c2ea82bd085a2df42f0406596a6182c4478f3300c901a650f88cb0c3d01365a98a1f0c16223c6da88a10ca23ccc62c86fc80772d8c017803b0612003c00a8918807700bc5b1800f002a00cc14980450a6a2bec4508ae31b5228ec124403984522b641be82b6806f2d8c00780150f1e2d62017c02700622bec7558b63001e162c00a80391dca069c2758045052600cc1f68e0f1e4600346c88b531a163414549876d0dce00ec7bc804d1b960b4c3a080a91c3601a46f18c5700ea00c40138e0f006600e4772800f16c6005401d8f79009a01a46f182d30b16163c5d2802f061223ea017cb6309d635a427e800d1b22342c373876d1b961d0470d80a907da0a4c0228b531526341457d8eab1e4633d4078853508ce146408f811d0306105c1b184470822095401b8f6505e6053c2ad819902b600ba03acd7f014a078c6af8fe71bfa1c741cd8363088e052c5d28cf5193e03c429a80b71ad2158c7df811d03061f941ee882104aa06647b24069801e2d8c00a878e809b1e3c5ac403b96c6003c00a8a31101d009e5b1800f002a009c48481b3093a1a4c1b3402796c60cac196800f002a2d4c013878f16b100c65b1800f002a2d84518880e804f32b4714400f96c6069c275803315f600c41938811004e003c69b8b6102fe2d8c0d384eb064e1edc05e8327034e13ac022829307da))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4150898508d63ad207ccee501f23de4239816e81f3147467a80e90d5e2c2a07bc8e3087e2d645b180f10cbe30d426b818308da384c5bd402196c22c64010406f80de0ca2035cd6f0fe61fe4035406d8f522d4a01dc29d001e2d5438c8afb1a262d64056822b1bc6383c0068d911afa110c502851b0c82372c3a08e1b005e3aac0198b531a123f9c01a8a0306c600ec6b7825b016a23f448289071d2e039c662856b00da18c43548eb511ce1cd2036c22f001a003c5aa8b5301ce34246f18b591b9635f47078d9119ea0074019800f016a241c4828b5500da03347bc406d96c600cc5ac8afb1a263be47558e0f001a36440078d7d08862d54502851b0c82372c3a08e1b006a0d8c0548f9f05463c8c0dd81bd0b22024c7b28e55045614c42b58427016a23f474b8907120a096c6b7829d0e3235dc6f180bb1e2a3ad45ba8e5b03023f1c0368edf166e13fa073c22116c10336345846281773be421f8a15001a003c5aa8a051afa00cc1f68b631e4636441f486350ca635ac77282e705ca115428e83d111c63ebc4e489b0816b096c5b181bb037a00346b7860b053a2d5438c8d7715f623b45ac822b0b22285428b839316c2109c2b5809302120d542858a4313120c7406689cd0eee039a01dcb530c162d5438c8d7716c6164457d86790076241448380b50e96316467f80ba816b2d4c3058b630b22285407b8b63084e2cbc05a40f78f222d8201dcb5316c6145c5b08427007502ee3298e32816b2d545b1842703a60a143308c350ee607044a140ad9bc62d64707800d1b22003c6be844316aa281428d86411b961d0470d829d0e322bec0178eab00660fb45b180ad04c2097c6898867087e2d840e984e109da185c02386af01ea33d433887430c8e0d8c05a844709523b9400e87630542264408d82530192179c5ba40b59b9600345aa8a051b2235f4221851b15f6344c38c829d16c6097c130886716c2074c27686170d5e33d4338864709c23d947bc8d7716b2089c6f186410e82386c0548f231df202ec08c80b51dbe1d3c3a5820b1dca0a846a340bb81f2241c08240ad801a2d8c0078d911afa110c5aa8a050a3618346f18b591c1e19046e587411c3600bc75580331df202b405d82b117aa35bc0dd80f711fa241c74b8d45021a23ec5aa410d99ea02d433887430dca08ba05dcafb1c1e00cc007802f001a2d8c6c88d7d08862d54502851b0c1a219c7bc8b61053a1c646bb8d131df202b46f18b590c82372c3a08e1b01523aac7918b531a123f9c01a8a0306c602ec47e8905120e3a5c662822f060e045421f8291052a0a741f68b6304b60acc0e984e109da04347b286171906011c3578e6f01ea0f347c48f8b026e25a208acbd51ade034400e8e7901d2242c7728e091a7a3d9410540bb9d56383c0068d91001e35f42218b55140a146c3208dcb0e82386c684803506c62d4c57d88671ef20a7438c8d771a2600cc30680ad1bc62d6405480bb001a2d5457d886716c2344c14e8b63056a096c5d2803a81772f546b780bb0d6205b205dc01d095202ea082ceab001a36446be844316aa281428d86411b961d0470d8afb1a261c6414e8b6309da185c3578cf50ce2191c1b184e11eca219c7bc8d771bc62d640548a151e462d4c00e8f9f01f22414082874b18b233fc31a8a2d1dca3b7c41041059eca2d8c2768d7716aa30d43b982711d8231cc69e8843067e2a7477240f9816e2d4a05ac00d1b2235f42218b55140a146c3208dcb0e82386c75580f711fa3a5c6a28907120a341457d88671ef2344c21f829d0e3235dc6f180a91e4633d433887430c8e331418380b51b96378c0068cf50e8635f46c8867116b20a745aa83ed16c63c8c3b1821f1da63d6c64181e11dbe39bc1e68f651c1214dc02382530f62357205ac0d1016a342c77287c913561f743cb40f79a0a0a745aa87191aee2bec689800d1b2235f42218a050a3619046e587411c3628540788cf50ce203dc32384471dca263c2f040f795f6219c7bc8de316b236446be844316aa281428d86410e82386c0548719142a3aac79186710c8e0d8c05b8d0b09b23e7c18380b51dca26ac4c78c831cde1a140758e4d1e0212b438280c3048204941238783094103c635886a313d103467558cc515f6219c7bc8b550e3235dc05a8ee5135639dc54e8c83087239bc7e386850b8603aa05dc60b142a3aac5aa8f231f3e0c1c05a8ee515d226ac4c78c831b1239bc67f868501d628ec72d8e4d1f8e12847808e971ec612b205ac1ed016a1f74780820f03fa39bc51486850f3502de24e88a1174628ec67f40b583da1f747808e6f0d0a03ac7268f0d1e1e273c0b98e97020502b66f18b59001a36446be844316aa281428d86411b961d0470d8291052a0a7438c8afb1d562d8c791858f09f63de47478d13015a341404a8d0b1fce00d45018363014a23f44838e9711f62a746628cf51dca08bc0bc894f014502b657d8e8f1476228427d8f7916c6163c6f18b59001a36446be844316aa281428d86411b961d0470d80a905220a547558f2316a6342416f85df028e3f9c01a8ee5120e3a5c08a83b711f6007405140a5942a3aac5aa8a051afa3c8c6c885e1180a00b44c78cf51d2e3b940bc894f0d76028a04acafb1d1e28ec45084fb1ef22d8c2c78443140a146c320874101523aac79182df0bbe051c77289071d2e) (ReplayFast.packedGroup 6 0x243401bcb1d142a234c03485fb1e29004e3c78021001e2d5457d802f1d5600346c88d7d0886281428d803307da2d8c707803f1e462d646f1860d0c42386c20180551a0a372c4338f79012a21c4439886d19ea0c040a486710e86191c1b1803917663be4009800d16aa28146c88d7d0886146c4388cf50ce2191c1f683010e8621b44398afb10ce3de46828eab1e461f4c6fc87631f3e12a4151804b1a1602dc47e89071d2e3aac3e3836716222c5c31a8f591dca3d8c292883b006d012e221851b0ce2191c7558f9f0e0a02142568c5d00c1004e00988fd120e3a5c662822f0546012c6d483668097342c061806480273be40068d6f1d562d545028d911afa110c28d86710c8e0d8c7df80b71a16253c7cf84a91d5600345aa8a051b2235f4221851b0c8e0d8c01f840305462bec4338f79142a2d8c7918ba30f8e17845888b171eb20d6c1118e6f1eca1a1412580a3149e2d5438c8f230ee202a43d88667009616944f88e4d1dca004a01cceab1c1e00346c8800f1afa110c5aa8a050a36188470d8b5916c601546e5809510e233d4338864706c6008401983ed02920c047df8de30e8621b44398afb10ce3de45b08d05007e100c79187011d1e1bec51d80a5001e2d5404a886d00422d8c5ac805515f61c0437d8b1710e62c447ac8eab1c1e00346c88d7d0886281428d86211c36372c4388cf50ce2191c1b188671ef2341401f84031bc63c8c3e9806b1bf2342c3ab8705039e12a425682a31df23c042928038814b029420f80b6814b342c4a78f9f09520a8c05288fd1d2e030c3e487dd1cde1a14125804f1df23c02052c03316b2372c006800f16aa28146c88d7d0886146c70786710c8e3aac3108e1b06c634146f1894f095200fc2018f9f05462c5c5888f59005e3c8c2f08ef906b6088c7378f650d0a092c15e850b014a110c28d86710c8e3aac4a78f9f03fe07bc51482530dc101963e48064814b0294256865a814b2d545028d7d1b22030c3828241048d028e02381971c11025657d802116c62d6402a82b10512219c5b08229001e2d5438c8a15005e00cc1f68d771d76028c5d98d6f037a35ac742800105ce02b430b8d5d012a2acc3bc8c730c123ad446982b91362270431f40a380422d8c5ac8055001e2d5438c8ebb087e2bec4338f791a0a00fc707800d1b2235f42218a050a36188470d84030c1a378c755803307da3c8c380858f0b163a3c0358d0b006a0d8c05288fd120e3a5c47d8a9d198a33d40798ee5081e0a8c4a7811d1df2028a052cb630e02162c2c78d051c1e1784539811d1df20292056c43f0d5e17f204acb550e32185c6ae8d95038604d2035cb6316b20084380858b00aa372c006800f1b2235f42218b55140a146c3068de3142a00cc707820113ce29cc08e8ef9012901560078b5500d621c45b18b5900aa3be40068bb31d56383c6c88d7d0886281428d86211c36342401a836316a600fc201860d1bc63c8c6e5801d1f3e12a415180b5120e034447e8e9716aa21c46c88d7d003a33d457d88671ef234247f38a050fa637e404280ad0c6a3b9441d87dd1e0239bc081812681a336a41b340b5816e2d4a056c90706cd02a65aa8aad0f661dc2047c87119ea21cc0708cdf0dc102160ff81ef0ea618ec51487051dca320c256878680d72d8c02a8ef91ade2ecc0078e0f1d5600346c88d7d08862d54502851b0c42386c684803506c63f9c5a9803f0806378c5ac87191e46372c75d8a0300d623f448289071d2e331411782a301a2007431886af0d521a8c75a8d5d0eee3cda035c0b716a501560068b53001e36446be844316aa281428d860d16b2008457d8a1500660fb470787011d1e228405b8a3b19fe3c544f3888509a214a461f8a73168e1bc409c8c5d07ca372c047403b96a6182c50a80550a7a12fa010c00f16aa1c6457d8a15005e00cc5b18e0f001a0a7414a829100422c746da8d1311da35dc37d881d0f1e00ec68280ad00d602145b181bd037614c46b780df084e2bec58e86fb16aa36d450a888f01523c541f48d6b070a2e72054c60b16aa1c6457d8b630726262428589c706a902166858ef9104e3de40428cf51c5e3c5407840859e4600346c88d7d08862d54502851b0c82372c3a08e1b1d560a742468e971a8a1c646bb8afb19e23f1c4e58de118ae31ac6628b6901520a8c7f38a030ec63d8c25687dd1cde1a14042804f00dd02b65b180df084e10fc58e829d16aa0fb40e98709050a13742828617008e1abc07a811f0306122c2b385510bb626cc36188d311b2195462c83d480772d546da8b5307e201b2010cb6316b202b40108eab1c1e00346c8800f1afa110c5aa8a050a3619046e587411c3603dc5b180ad00662d642c8803b18e206f415885ad068235ac4268001142a00bc00780b511fa241c07c8b63037a14c4173845511c62d6411585910a9a00046b78afb1a260a745aa87191aee23b4148829507da15ac04982e5020a10fc5aa871915f62d8c31a8653059e0f444d88adf07b61efc1aa41059d6a2dd40c08355048612c45de40f996c206a423140f79a1600d41b18de31fce280c5b180ad00662d642c8803b18e206f415885ad0a620d046b582e7109a1154471822b0a9a00046b78d0515f6344c14e87191aee23b40548295142a00bc1f68f230ad6024c1728f651df203dc47e89071d2e331411782a31caa)) (q (ReplayFast.packedGroup 6 0x2d54003800916b22d842b5802115f608ac05e8b63017e213438c859101722d4c50f860b172e1a6401780310002005c17380af068a238c01b8d6f04d2012c0e884df009e0034019800f16aa001c0048b5916c215ac0108f651e463aac05c8d091c1e00d45a9860b0d32012c0098e97198a28146c88d7d0886146c3208fe70d12386c1b1803f0806378c5b180bf0b2202f4426802f0062005c6e58a03045e0a8c72a82e7172e1c641158afb000202bc1a288e3006e00ec67a8f790071013e56d8eb516ea1c7c0c088e711d2172433a87610c31012e00380b916a600340078b550d3200245ac822b16c215ac019802116c616445cb8719017a02fc4268afb005e00c400082e7015e005c1a288e3006e35bc134804b1b963be47b28f791d56383c5028d911afa110c28d86411a123f9c3448e1b006a0d8c6f1803f08063c8c5638abd03861e543bf8a890ee2114c3b98cf5003a03847cf84a9095e39540278f151c7200e2027c6990939012e5a9860b1c66194c4738a89198d00e626880bb187d00de5a98a1f0c162d8c255828b0cc2300415a81d11c6612fc3298adb18b22dd40444021845602f45b180bf109a164405c8423015e00bc0184009800e15cc0d6800d001e2d5400380b91c1e28146c88d7d0886146c3208d091fce1a2470d8035001200845aa871915f63d94755803f080602e45a98a1f0d323c8c4f389e1171a13ec4838e971ef20d9c16f87c715c613444428ee516222c5c1b88ef900363e2c6288d3d148e16d4133861680432d4c5b08f791df22d547b2800d006a35f401085d91d2d00860068d911fce28146f18dcb14063aac221851b0c821a2470d8363007e100c7918cc5045e0a8c01b8e551dca26ac0108c8319ea39bc1e680eb10ca00e201dcb550e322bec5a98a1f0d322d8c4388309019e14a41638b7509620d5201cc5c11c9900de66283630546006c7c48f8b1986125c24c8aa7118219ac277403181722d4c50f860b017e1a6405e886f1ad632b41f98bd50cc20ad4508803b1c66194c62c80c0805f2d4c5b1832b1ad632b40188bd480130034007800701723424707803516b22d4c05f80bd1afa2d540198b6311fe00bc01b8521000200240198eab001a003c00380b91a12383c01a8b530c161a645b184e116aa35f401780bd16b202fc47f80371592004c74b8cc5140a3644221851b0c823f9c3448e1b06c600fc20182f3019e33d470480cb1a3e103c1518d6903e23c8c5b08f791df2141427e8dcb1bc62a6c5ac8eab0b1a019201bcb5316c60cac6b580ff00630ad4018402f817a02fc5b188ff09c207c41798eab001a28146c884430a36190405c8d091fce1a2470d8363007e100c5a98a1f0d320fb419789e1171a35a448289071d2e033c70482e3198a33d406581891a3e103c151802f0d16118a017cdcb1bc62a6c5b1858f16b23aac791858d0f921f747378f230d0a3de412582df0245008631e84c28027287c23b400b853a1c6454e80c915f626446894009898e0332003c02f001a36440078d7d08862d54502851b0c8200cc5b18e0f0042004c0058007163a36d400485911a862d4c1f8806c8013378416087251c362d8c0068d6f037a06ec06f8427009e2d546da803700aa3be401f84031396164457d8eab1b2235f42218a050a360fb47918dcb18ae31ac1b18bc1125e282c7e3882707c233d41808f790eca1d0c76f850b158e2af40e18763138e03842de8f9f09523d942578e971caa2cdc27f4007802600cc5b1800b037a06ec298800d0b2200840078b550e3200bc7558d911afa110c502851b1c1e00fc7918b591bc618846a1822b1c362d4c68482891872100c01a82b505660d8c0258b5516a600346b7860b17b6342450a83ed015a0b2c0738dcb001a2d545028d911afa08ac5b181bd037614c46b78591142a3aac791842719b6024c2b585610aaa3d9477c8e5100ba21c43e984f11bf23e7c25482a306b63954737800916aa21c467a887316c63aac5028d7d1e462c4458b8b19000e337c0478f791d2e01ba004c9631ef23c7c3778009007101763058b550e322d8c6ca86171aba35a455981c30f5e31cc3df88d305560ffc30a87488097209c5b08f79084e336c049856b0ac215542ac8f651df2372c728887109e23e7c25482a306b639547378f1f0dde012c01c405596aa003463984270a62164438c83ed087e02b46ae877110e213b455a81c317160c0407989830eca13f408f8183023a0f842b3855107fa25740f082e0809f2d546da8b5300da0004482805c80972c5c004cac7001100e67558f9f16aa21b4439807b1eca2bec5b18f231bba001c7bc8e9709fd002e5b180130b2200840078b550e322bec50a802f1d5600346c88d7d0886281428d86410066383c01f8f230e020a1c39d8c4b16b2378416082b509d219cc11982310a9215ec4e58b1d1b6a037c20181d7099e1c24142866106c6372c6868f6509ce141454182471f8e3a5c6628b690546395401c8b630a0a139c5aa82b516b22c7457d8d0d1b9614ec38c800d140a35f41f68f231b2210fc056861710e221cc43687d30a6a03cc6a7879f068e02c47bc8b531a160f2c03d83e31a0a3be40054039925e282c1ae887310da33d43a187631ec612b43ee8e6f0072180c3b287151ef23c7c3778a1100da316468282a91a3a01ec685870f15aa136c02787808073) (q (ReplayFast.packedGroup 6 0xd9408b400b96c6001c5b08507064e004c334802d085221bc2168b59001e2d540d8871915f62d4c0058ab50b722df40ce86910766245c49287e715ca0a7443683a50e0235bc17580a90bca18542d383e10dd20f4a005c03f1c1e00346c8800f1afa110c5aa8a050a36188470d8d09006a1af47f38b5316c6001c5b08507064e004c6f18b5903621c647b28f79071600cc1f68f231d2e19dc00e88710cfa002c27684c11f7235bc4858a19058e34f4013895f00421d8c6e58a028017003c5aa801d10e2383c0068d911afa110c502851b0c42386c68480351d2e19dc01f86bd1fce2d4c5b1800716c2141c19380130cd200b4214886f085a378c5ac81b10e323d947bc803307da3c8c1d980c90c2e0bd42f885eb1aaa398c3628f7f096a1c040058dcb1dca280c33284e4806317740ce402f9f12020422e804108b500867698f5b117a3f3a00ece0f001a36440078d7d08862d54502851b0c42386c68480351d2e19dc01f86bd16a62d8c0038b61064e004c0168de303621c6457d8f651ef20e2c01983ed1e4633d400e84ed155a2acc7dc8ef9143200bc5b4835b004e0a8c7378f891f16330c4328e5501d62a9c24c88c11c9a19ac780867f1b96140200eccf51c1e00346c8800f1afa110c5aa8a050a36188470d8d09006a3a5c33b803f0d7a2d4c5b1800716c2141c19380130cd200b4214886f085a378c5ac81b10e323d947bc838b00660fb479183b301920c0c17a8d5500423be467a8e971a122d4c5aa8719001a28146be8d91053a185c6e58047003a03144af8faf0cd62da41ad8027054614047378f891986395434085fe80431c046b784b500423ee40138faf083900be4af894f1a42347c37986f51f5e1bc430a820f11a60cf43088606805b004c707800d1b22003c6be844316aa281428d86211c36378c0038b6103621c647b28b630a0e3de4193838b00660fb401f8f23093e1f142558ac1005a341405c8dcb0062372c05c8b6316c22d540d88719009600dc74b8605069200ba018cd0b1fce00d450186bd00621fbc1758039001a00d46c88d7d08862d54502851b0c42386c67a84d90d92378c5ac87190042094c0e78026806300fc0068d911afa110c5aa8a050a36188470d86bd16b22d840d887191eca3de45b1832707160fb47918e97006e19dc438890b08a626043da80c500a6031c3b18f7f009d00b65a98b6300662d845ac80070a0e004c2558327158206c40078b550f8a127c334871915f600b43f7860511fa0d24175802f10de041c1828b7d1242058c5ba803114c900b60078b6300662d840038507002612ac5a98327036219a41f68e9700aa1a6443782e71aaa00ec67a800716c200040068b6316b2141c00983271582003c5aa81b10e323d947bc8d911afa110c502851b1e4612245cd81d51272241c0c085e91d6a3dfc1298e770059015674b8b6300662d845ac80070a0e004c2558b53143206f41938ac10362003c5aa87c50cd2383c0068d911afa110c502851b0c42386c6f18f7907da3c8c244805516a61a3c349836680ab2e6c483836707d239dc2948653110a29d41df8ee519ea21a418281390de23bdc12983e51b960a32027c95f004d012e5aa871910e2185c35784c2806f00346c88d7d08862d54502851b0c42386c01f86a70172378c5ac83ed19ea19c43a18a8f0cee00dc01cc0c70a2a052201bcb6116c615bc05c84dd09ce2d540d887191eca3de41c583ed1e460084013895f0ec61f3c30784111f9e0f5c1c3403189a2343a017c82f15f600bc763892916fa308c5ba8535187d00be3478cff16ea3ad443b8f3f030215c449281d5184615946b5402d9dca0a62013cef916d20d6c151849280432d547df8f7f01221ec43b882970bf9004e5b18bb316b2003c5aa800716c206c438c8afb064e004c05c805705620084016842d096610a47428739004e32b404d8111014203645be8624805b00fc707800d1b22003c6be844316aa281428d86211c36008468580350d7a2d640098d051bc6001c0198a15006e28545b18bb3001e2d540038b610a0e06c419380fd007e383c0068d911afa110c502851b0c42386c0108d0b006a1af45ac89e50026372c02b80b91a0a1c6457d803307da00c467a84d90d9200bc312802d12420a74532802702921bec3228970806f28344f08e97120e19dc47d85f7005f3a5c4af802e80632d5443886a50c2d00be5b18ef916c2141c1938d6909ba279405c858b0b1e06c47b28f7907160fb47918b6906b60a8c7378e55079a005c7c48f8b1dbe3efc772848b092a26f402081591aaa0fdc17a8fe30fe100865b18b61174a004c6e5800f000e00cc707800d1b2235f42218b55140a146c3108e1b007e2d840d88b630a0e0c9c2ec8e970d4e3be46b484dd14322d642c5858f1bc63d947bc838b1e4608045cd8937120e23ec67a836705be19c43a186531dca2a3c4d8876f076e19dc72a801712be1d8c3e7860f179e1042009cb531c1e00cc0078b551afa001c684800d006a3be4009868f0d260d9a009cb9b1b22110c502851b0c42386c5b081b10bb23a5c33b803f0d7a3f9c6f18b591eca3de41c58f23120e0d9c16f85291dca1dbc1db8e551b9600744af823517020d6c009401786b63e7442180139f123e2c6618f011cde126446087e2801301c460f826104ba15e2003c0070ae6258c0068033001e) (ReplayFast.packedGroup 6 0x39543ee8f01018639bc0818acb1e3e32ec377871709b6101435b8f8d06da3e247c58b41093233b2009cae3147212f2007cafb0e35003617387ba80172dd479f83c080132d8c26e84fd09ad001e4398a3c800b258c004800b16c6069c275804505262d840038013174a005c5a980b9001e1f44453871d115200144b98591095600f419b8c911d7621042e2881a800b1c7405c800714420034441804505263a2c4508fe1094a2dac6488a7f000a239475d8c5f0fee20fc3e1849a801f2d8c0038b6100262e9457e800d0012220c00581a70e9a21746048a3f0d3a1a6c0108719001e36d44238b7500b6351c4828be10b2206d41f04021801a001c0058b630012004c4418c090d361a7451f885d0e9a2bf438c800f108e2dd402d890517c216441f085770ec9005e5b180070026288400581a709d6011414986951b2602ac50f802514e2229c6cf81a500e237f2009c00700160a4c0228b6309d6069c0048b5d0d72004c05c88831812229c6cf83ed1526006a009cb630016001c35c829f00132d8c0038b61002e2d640058293008a069c27580131b3e229c5108009017239742e388a1147623242528b6b00e2006a004ca2116c613ac0228b5315f21a540558a1f004a0f3c538809d034a1b640048dfc802f2d740058293008a2d8c0d384eb0026367c453800700422d4c17d801680432d8c35c83ed008a0a4c05c8a93003713ac50a832f141a37f200bc00b000e1ae402281a709d62d4c012800701b619ec197847880272d640058b63000e364c5a98e5d00263c2c00b4013800e2d8c0058b5d16b2364c5a98e5d05260c4c753830911f5002e0038b550e9a2d845b1800b0b22109c00d83270a0e127c3a38275171609ac57d88550026003c51c871a8027001c6c98b530f6a031c57d8b61084e02e45ac80790ad6004c36f864507b22de47858005147628e45ba8c73119218ba00dc01b15fa2d845b1800b084e001c5aa885d001a1d3438c802116aa1c6457e800710ba00343a68027110610dc007805b0d3a1a6c51c89051166027c63988070935009e5aa871915fa2d8c003885d0e9a3c2c1ba8a9d0226009c27084ed04e20c3a013ca150ad62d5438c8afd16c6109c00680071b262d4c42e874d004e2dac0d285e1036e211448484011ad20c343c2850b1e4d009e0038b5506ea035c5838a151b262d4c158856b04562d8c2c880b910ba1d3401389091e2a074c0a0826518e602b46ae40279e162d54583809f162e1c6442e8a9d09760dd450a8d9316a60ac41158afd0e9a0d4c2f08fd916e227dc33384f31d6a357442a814103021e141338aad172211bc2d2402196b2220c51f800f00b628e448288bb11661f645408c7307c2238c24d84d30ec9006e5b0800b16aa2d7400d8b59000e217421b869d0b45006e0038b550e32217457d88ef003610dc3fe869d0d36027a00dc00716c62d5438c8afb10ba23bc1ba80d7062615ac11583ed0e9a006c0108007001a2d546c9885d16c61c6457d8a1516a623bc18983410ad608ac1f684270b2202e4013890903a635a40de81bb04ca35ac298898305ce298c2b082e50306117c2368f490c4e113a013ca1513c21a7c7858b8916ea28541a98afb16c62d546c98b5310ba1d341ba88ef004e2d545f08b7311b231cc17a865f009a126a013ceb5064206041f98b910b2e3d246b480051b3a142c0f287848043066c312401b800e2d546c98b5310ba1d342768d9510aa26043578c730752001408d857d1e923af2005c00716aa002c78580178b8e217438c8a9c80172d8c0038b551b262d4c05c885d0e9a2d845ae83ed0016242400b8507062622840078b5913ca15bc1698ba51ad213b42738d9510aa086c3da88fb018e007443440179d56002c47e8e97001a36446be800716aa364c6858fe70886281428d86410d122414010800f16ee00fc1408f6516a6241c7728d051e460d9c47d869b0c5e33d402c84471df2351466282a31caa3b947bc8b61003604ac00b4021800e2d5400588fd12122d745b1874d1c12217438c8f3b149e260200ec48b0025003e42e8fe1086d002e0038f0b17120d9a003c221001e2d540198b6300161c642c88007064e0fb45b081b10a0e31dc3a38325084e255433484ed09ce13746b78d6b08762bec298886f011a10bc2b0809d003a36d458e8021085e02745b08427027626842e783d5051100863928027005a21a443884f714720d5200ec03316c6002c0038b61064a0c9c2c887471ad602341f485070cd221bc0d88afb1ade31dc276800f16aa1c641f68b5900862d4c025801d0aae0d241758b7501de0a7417f401d96c616441938b6112aa141c33483250e8e35ac437843b085e268429880970ad60fa40d88afb18ee13b421383ed003a2de406482f51aaa0082016c11f023a04046cb856707f1009e58e872516a6223c50c82590c7100863228012803b28ec78a839280272d845e4816302ee214a005c1ad08fe001c5b081b116c6141c193800d1b22003c6be844316aa281428d80331c1e2d6430680130cd200b4216842910de002c02b82b1050632b46e584b5187234ec4358031052a2d645b08b6300ae3a1404d8429195a0ac42b7800d1b2235f42218b55140a146c3108e1b1bc606c47b28f79064e0e2c1f6803f1e463a5c7dc86a7004231ac33b802f004e257c3b1874319ea03a406e834f06d6)))) (q (q (ReplayFast.packedGroup 6 0xae0028b5b0006218442b80011dc63a5c01f8e0d0052007c5b08ba5002a00c45a98d051a163fec67a8d91043a001c6bf818d1c361a9c4d580111d56351403e8165142a0544233868d1ef23d940058909065e1f7c7ec8f2306423c2c7f08b75013e185472a87111bc612ec58b8c51166e0ab46e585d3129e144c0f68acd17f200aa013c5430406009c01e400b9eca00145ad886110ae0a746bf8151005236447fd8cf5002a00c42338d0b16a6011457e8543071a00f417a800b000a2d6c4308857053a3b8c74b803f1c1a34140148ffb19ea364410e818d1c361a9c4d58eab1a8a01f40b28a15008a1a3457e8883111620e46f181a5102625d41cd843f198a29dc53589ef137626e41098bb71eb2253c7ce8f6317f22b3452c802a801716a45af86970d362324005843316ea027c38889bb162e29a41bd870a8007001c00f8151000a2d6c5b08ba5002a00c45a9801109d62bf46d38a2311920fcc388802d0a86074c01e81ab004e001c00f800516b62d845d28015002200c45a981511446232438883f3005a150c01e82f50a0a002434d8be710a21a740ca87930f2a151c04f8b1716ea12ec0ef8a1509d6011457e8da700023cfc534837b0b4a1c2c4128745080e10fc4df89a30b420d444a1800312ce10841a780e507d6062c0598644804f0ba42248b9909f1001e00f8151000a2d6c0148d911ff633d45b08ba5002a00c42338b53002213ac022821d0d1a2bf46d38eab00023b8c01f8e971c1a1d3442e8dcf16ca37d454c80a70e322a541408b35056a1a6c4648e1b032a19dc662844707e60604127802d0a86074c00485050396073477c800701ae23bc21f8c9108a217e41a883b9030a047424284210a9e0ba422c400793563b8c0028e0d16b600a47fd8cf50d1a364410e8a991c362d845d280150062119c54a844719063d9428189ab1dc600147068b5b00523fec67a868d1b22087454c8e1b16c22e9400a803108ce2a542238c831eca029c6fa869b16ea12ec0a88b65004e06543a6885d166a151c38c8b5309d6011457e8f7903a6057c0e6802f11163e247c58c51092e12642d2857f000e33644cb402f805e07ec3c2402f966e3e7478083731e3e1c3c26d84050d6e3e3465d8f231c9900b6195832d0b2e2e64337808680570dcc78f870f09b6101435b8f8d19760dfc77c8aca8023007c0028b5b16aa00046fa869b16ca1d342a380a7001b027c5aa871916ea222c42e874d15fa054450a84bb087206543bb88550eea2ab4559870b0c2a33642d288c3059a0f84475862280032d8c4b1800116c2141c1988327003e00145ad8ba5001a13ac06a8b5300661a6c34e878d062e0d040ae400d80022d54016801c8003258c5b18b61003e00145ad8ffb000213ac02283ed005e00440028ba5002a00c45a9802f003e2e9457e8da700020d040064011802204a44648a23053a00cc5a9888914e23cdc5f78319168a367c1e2802a806700145ad8a23003e29141e2832f063100c65ad8a7112d9003600a84eb001a0cac1968b9917c613e41e184d4805f007c0028b5b1ff600046c98df5014e0c4c5a9869b062e3a9c1a88015039a076c00684310b2d00065aa8719003e2c240028b5b10ba1d341f68ffb1b2637d41698b630626151c053885116a61a5c34d8847013e2dd44458015068224ac0898375131e26144c883a7000e00bc17984e1104610d41168b990b2e0d140008ac905c6238c0138c2709bd00be5aa8a67181a2ab418887ff16de23ac517812101ea011c6ae877d0efe050c639401f96c6088400f8b610a0e2d741988327000a2d6c5d2802f002a00b45aa84eb1c6e03545d18b530f6e13ac022800516b63fec0d181ab17c61cc42b483e9021e2dd2017c01f003a2d72016c00516b637d4053869b0f1900760028b5b064e2d845d2896d16a62c947fd850707da127c2a184ed09ce2d54169871910ba2d946fa8313166a260415a869f01ea2eb41fc801c803f007c41340259b82367c012402196b610943ac8695143e2224305839f03ce36a425e88b9109d007e5b1801f000a2d6c7858b5d05a600b44238b890042242446e402d96ba13842ae83ed0a7e0054598842306262e645aa832b1679009e3048793032900960488dfc80432d6c6fa80a70d360d9a00fcb6116ba007c5b0800516b62d8c7858ba516ba0fb450a8ef91e463de42128b53004200541a08025002e2424195832d0b2e0cbc0228b8900322f8c5cc83f302e22dd425588c902ea142c4a5402596a62d8c7918b6116ba00541a0800d002d00860028b5b005210945a98d051b223fec67a84671a16151c7b2868d1d563b945ae803f1d2e383442387c70f1e1a6c3178b11162e378c310884b1bea14b470d8861148a2d546bf86bb07361a9c7ac80910dda33147ce835b1de2372c72a8f011cde1364081824a803f0fb40028b5b16c628547858ffb0eba30643a68b55008a13ac010800516b61d345aa80450eb21d745b18f0b174a0fb450a8ffb002a0e34484832b065a19245c483211d2a2e645a98b750b62236400f8cd705ea197c2cb8d8502e222b2010c8470d36213c5c98dc11b3e006c0488a2d01d900360068318802f00147068b5b005236447fd8cf5043a1a346e587411c362d4c68284671a163be47b28f7916c23b945ae8e9716aa35f453e8dcf1bea0c4c102837502f207b46f1869f088e) (ReplayFast.packedGroup 6 0x14c41f385d1141d001e5248b9d12ae25ba001c46511fa222c43e8c1916aa287455a885d0e3221543bf877d048e32ac30d8b03185100060068b63000e0c9c001800516b60de45b08507072a04a44508ba516b2003c0028003001a00045b18007064e002c0048b54801f003c71b8f6f00462d4a007c00500122d52006cb5d001a2d8c0038327000600145ad837916c2141c4508ba3174a28ec71b8f6f001e2d4a006c003000a00245aa4007801a000c0028b5b000e182c5128011000a2d6c444800315f62654007801280232d745a58599062d001e5a98b63001a000c007800716b9003e0018afb000200145ad8b6311422b8c51d88c9065e288c18c83ad14890036001800516aa00265ad80a7108e1a6c6fa400380021514001800d001204f406f400d800a00246e78b5480170ebc18c4009800215140048003027a08845b0400996b200145ad8b550e9a002435f8b52801300042a2800316c6088400e802316b9000e0028b5b000600442e280e280070884002801100562d4c50a8b5916c215ac5b184271ef200340018011000200145ad8ffb0a8a02bc29c854b02a20a6c0048b5b16c637d45b280a70d36232415a809f032a0fcc2ba800e80133c2c00b829d001200040028b5b1212006c1908a3313f60fcc266805f0b2d00263dd85430012002c1f4806700c6017c01e8505032a113c1778181049a08fa00bcb5b16c6288c34d88c9013e2f9c0ca83f310a2060415a8837001f165c3dd400d800600140088b5b16aa1d346fa8b65014e151c34d800c8007000450a83a1074600441d78b63000a2d6c0078d1500062d5401e84eb17c610d44268a08801f00040088005002e01145b083ab001d005e5b1801100020e841d1800516b62d543a68001075e3c2c6fa8b6502a21a6c464819507e61ddc1df8855156e10d2008c011000a00045ae83ed1b9e2d5406f8045001d00461108b6100022d741f68005002201140074011800a2d6c5aa874d10ba212c34d8b65056a029c0008b5d00422d8450a8f2317a60e841f683a316c60c4c5ba801109c20bcc2ae83c9077e0fcc0dc81751192027445a873d14ba273c52f4011802e2d62007c02116a628541d083a316c62d6c2a2854b0f7624242cb832f00320fcc6b988c916e6236417a8b490cbd00064b1800f16c60c9c0028b610a0e0094008800116b2009c0028b5b0022003c5b1832700022d6400f850c804f022c5ae402596a62e94016401196c6003c5b0800500022d646e78b55002a04f2007c00f000a2d6c0008b590b2a2b0c397888316fe131c50a864311c22c9c51883c11e2a098c5f08152801f00145ad800116b2003c5a9865715f1003e008800f12122dac00dca1513d50046007800516b624246c18001001e00940088909093a00145ad8759121223247ec8b591106285400d89eb158e2af43c589f700a1006e5ac8883142a284436e89eb0c061e244fb807503e900460028b5b004a1d740008b59001e2d8c27a8dcf16aa01145e6888316ba004434b8b95172603b40f18d9f0122006a008cb5d000a2d6c014800116b2003c5b18dcf16aa13d448a8eab1d2e38346c88cf5043a0b0470d8d4513963784682852f18d6331401f86a71afe342c772807d0546372c00887dd1e4639bc29385110ec600943ae8045179a0cb47bc8b61110600bc0028b5b00021a6c013402f9726052453f81e31b3e361c2b281f30ad20a3c7428d8500fe3d8c0a2816900ee1fac20585330495009e0028b591bda034a012c00116b200145ad800f16c613d46f68dcf16aa2f34196832b110621442eb85a90d2e3ce4012869b0e422d62012c00516b600045ac8dcf16aa011434b807107322d845ae85650ad22f8c74283f310c601fc6e08a7f1b3e07cc46480831b0a01dc450856102d205142aa818308f5003e007800516b600045ac8695004a007c14f402580022d745ac8fb3000a2d6c34a850f04ad003e000800f16b22d845a9801f1dc62d745b1800516b600a46e78b5509d601146bf8eab1d2e38346c88d0b0dce0b0470d8d45007e1a9c6828f791106272c6f084f51726213c7568cf503a6367c6e0852d00fa009c6358dfd198a39041278dcb1e4600445fc8e6f0a4e372c6bf8b631d56272c58480490bea2b3472680150495007e5b180051b9e2d5427583ed000a2d6c6e78b55008a220c27a8b93109e3ab40128ea6801f00040028b5b16b21a7434d8b75001d000e5ad8ba10b2a131c27940018002007c09f400196c62d840018507064e00145d2802d16a6007c0018001004500b65ad8d930f81008e0028b5b16c22e9457e8da70a0e0c9c016804509d6150c71b80d5002a228409488c90b520ad4011402d800a2d6c5aa874d16ca37d405385470d360032011c327004e0d3c1b2836b06c2042c77b8f708007000c5b140119f3a05ec011801080572d6c34a84250eb60bec3ac8f6880232ea47e54003800a2d6c00188a10056007c00180110002001a015cb5315f2194c0b3402793f61292003c00516b6228409488c91446218442b829d15fa2b9c27580451ff628540398b17065e069460b897505ea10fc385838f157a268c4d28fe518aa0c5a001c00516b6007c5b08ba5002a00c45a9801115fa369c7fd8151142a001c001802b004e2424195832d065e28cc5cc83210bc220e441e84f919ce2a244fd85530882060479c818308f9)) (q (ReplayFast.packedGroup 4 0x1a74005852310a221840048ac7157a00344f889ea801b147c5ac8883190a2dbc3ce8b1311b21c94103400b942a23f45ac888317ce236432f88f303ea1e2c3c4814c80131a7434d8a1511fa147c5ac82470dba1c943278819162615b430d893480072d8c0028b5b00062d4c57c865316b61a5444e839e8007000c5ae81bf0001000e0028b5b0002000c3ac88fd105e0c82001c00516b6000400185a90d361a74006800900160ccc5b08341109a001a005c963000600245b0856b000a000447e8b5b171200145ad85a90d3a2d842138a15000223f432588510a8e0fb400c8399001e12144178b75013e002c608400f96b6151c32585a90d3a285447e882f15f62dd404f8c1109762c5c388861b0d22197c32288e3031500362ca80fa80171c4425d818b162e186c4b74009800600145ad8b550e9a217442840078a0e0c9c42c400392c600040028b5b037e2d7447e8a1500062d842b58c19105e127478587df032a0c8441c81810eee0b641f981d515de0492001c001037e2d741a0800516b600045b0800311fa28540038e3f146600244f54007800a2d6c000800311fa12740008b5d068223f450a800516b6001c2cb83f3105e2322003c00116ba0fb4275804506822d842138007002a1eea004c3a111fa2854213891d0cbe236446483f30b2e) (q (ReplayFast.packedGroup 2 0x1272002c005013100060008098800702644b18b63000a2d6c0018b591b9e2d54004800716c2141c213875d038d001e0018b59000a2d6c4418dcf0d56002442d8b550bae2d8400081bf16ba109c0228565000d00260028003000223f45ad80091712002a004c0091f4e2d62004ca1511fa2d6c5ac88830d36) (ReplayFast.packedGroup 0 0x40028b5680032d6c5ab8001000e2d5c34e869b06ce000c5ab400791fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408042008848000000480000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408042008848000000480000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408042008848000000480000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 178, 207, 210, 215, 219, 229, 234, 243, 250] 0x408042008848000000480000000000000000000044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
