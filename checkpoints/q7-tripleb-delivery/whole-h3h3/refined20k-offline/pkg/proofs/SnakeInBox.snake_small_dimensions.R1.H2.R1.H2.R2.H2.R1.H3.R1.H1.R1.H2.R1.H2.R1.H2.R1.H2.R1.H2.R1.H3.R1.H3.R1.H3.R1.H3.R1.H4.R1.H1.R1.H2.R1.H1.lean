import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16ced229c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c698cb)) (.fork (leaf 0x2022043c861) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61b435863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1857032aa)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844e821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7506a)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x11e23445883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2c45682d) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2bd)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c32863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8a1)) (.fork (leaf 0x11318f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631461883)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235469855)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b45582d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x16629451883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x1da2f45682d) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45689d)) (.fork (leaf 0xe619431823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x1a228448889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021f43d875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c41803) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca19431845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xbe15c2781f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x11518d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1101a1) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642a849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c23746689d)) (.fork (leaf 0x19623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0x123816))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca31461845)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x111197) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e478881)) (.fork (leaf 0x17a2b45282d) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce394718a3)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xee1d439863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10e1ed)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722d452835) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1518f2)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c857) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19224444809) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122814))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110a1f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12222408809)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de37c6784f)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744c821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xce18c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x6704e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac33863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x13a2644a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635469853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1da3346588d)) (.fork (leaf 0x1d21a432829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4778ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x20220438861) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1da3446684d)) (.fork (leaf 0xf61b43582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec39863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15687c)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc217c2781f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10e18d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c456831) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623445883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b45288d) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x63e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x12223c46889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234466851)) (.fork (leaf 0x1021c434831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(finish h)⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c658c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d432825) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842e851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1141df)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0xde19c2782f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1141f5)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xd219c32849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1548f8)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a2344580d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x12789e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21e434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xea1541a815)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xb215c2a849) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3746684d)) (.fork (leaf 0xf61bc3584b) (leaf 0x121892))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202304588a1)) (.fork (leaf 0xea1a432825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c69853)) (.fork (leaf 0xe618c29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1161ab) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1538f6)) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21e42c855) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1a433827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xae15429813) (leaf 0x85)) (.fork (leaf 0x1da2f45688d) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2944a835) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21642b849) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19226444809) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c688cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2ac4682d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2b9)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0x11018f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437869) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1558fa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1131c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x72064)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x120810))) (.fork (.fork (leaf 0x105147) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4d897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14f86e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b634c6589b)) (.fork (leaf 0x2022043c841) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61b43584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4781f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1c61cc35863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc31833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x185703604)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x79072)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623445883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2c45682d) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bf)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11518f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac2582b) (leaf 0xce595242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3a473867)) (.fork (leaf 0x10f195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e859) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10e1f5)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4e01c)) (.fork (leaf 0x1da2b44682d) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a625449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1101d9)) (.fork (leaf 0x1021f42e83d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21642b855) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023045c8a1)) (.fork (leaf 0xea1b434865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10f1ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1be17c2b84f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1141a1) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e31c61847)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459893) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x1822e45b899)) (.fork (leaf 0xf21642a819) (leaf 0xda19426845))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1962ac45883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de37c678cb)) (.fork (leaf 0x1da1b435865) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1a433827) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5)) (.fork (leaf 0x15a2944682d) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce39471863)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1101d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10f1ed)) (.fork (leaf 0x17a2844e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722d44a835) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642b849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15226444809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x122894))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c634c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1da2b45588d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10218428821) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8d9)) (.fork (leaf 0x10d18f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467891)) (.fork (leaf 0x108a0f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15587a)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e891) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d42a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6a054)) (.fork (leaf 0x1622b454831) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a472865)) (.fork (leaf 0x16a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc31833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722a452889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1b435863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x104147) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x20220430841) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a23344684d)) (.fork (leaf 0xf61bc35863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762b45582b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xfe17c2b84f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x10f18d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1762744d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642a819) (leaf 0x20230440841))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x15623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x106151) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f4568a5) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce394718c3)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21642b819) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x15224444809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19422825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b3)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x116a2b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c62ac51883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10d1c7)) (.fork (leaf 0xd219c32829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b839)) (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xee19c31827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x5702e)) (.fork (leaf 0x1822c4568a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635469893)) (.fork (leaf 0xf61dc39833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x112a23)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21a432849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1161ef)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b897) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21642b855) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14624c41803) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235469895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b45588d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15629451883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17def42a6)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10813f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x7)) (.fork (leaf 0x17a2b44682d) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619431843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1922a444809) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x129822))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2b45582d) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2bb)) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x11218f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59833) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x184f022aa)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227448821) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1d42a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x73066)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0xde1b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2022043c871) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2cc53897) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7a248cc230fe1123e4578abb150d12362ca848b876e0ed416d4489928a2ee2243c3b307620b6a1bbc96d06ed11be4b68a0a88c70e241c782de88b74154832435186a23afa22cc3511d79115e1a88eba88ab0d4475c445386a23ada186c30d1bad11461868dd488830c346e9441b861a3742204c30d1b9d0c461888dc887e70c446e343f1862237121f7c3111b850fb61888dc086370c6c6d543eb863636a21f4c31b1b4d0f7618d8da4878f0c6c6d143c58016366a1e1c3471a850f061a38d40877f0d1c69f43bd868e34f21d6c3271a410cbe1978d10873f0cbc68743318662340a1a5c3311a010c4e679834b062633921cac34b19c10e4e5d88658870b2ec432b437d975a190a17ccbaf05f1017e5d7805e86f3281c6468a0a86ef28fc50243759772151c179837a86e31cbc3988bce86df2ef44568abb15110da64568abb11c90d9e177868312ee19da089c11317690d967688ed305eb234c17a8bb886a33acc0008eb4869307445db43358122021a196c35b008e0d8a195cd191a36028218dcd9f05f63682188cdbd1b7e05de5db81770eea2efa187cdad181a36ba186cdcb06023732081cd8b1b1235746028d5e81fb35cc07e8d748017002c6c28d731aea0c2c0058341068e36140818d331a8635540058347064e36140818d871ad635b46ae8d5f1aa235041a88d308617351c6018d48820735d46b98d2917f634aa005c36502060d1c6a283411a6e0cd4693832f1a2e0c3c186831106360cac185800b20c64184653400b801632d2185c30b19850cae1958ccc86370c6c66d4311862233aa186c30d19f50c3e1968d0882070d1c1a08327065e0cc46ac8d5b1a8e35246a18d331a6a34a46958d231a22340c0818313061e338c6728cdf19a60624668410399e633b4677810306910d961a38341064e35bc6b88d5d1abe0d346aa8d431a6a0d466908d1917e6346a1a6cd5f1aba351c6008d4886970d2c66782e719a10d2e1878cd286931c1c5da43479a720bfc69d4341864e0cd4692432786820d1c1938313061e33d467b8cef19c6339466f8cd3030e33421a3c3311a090d061978d12866b0cd4198832d1a0d0cd61978d14866333f40018cfe865f342c1778d0c865b0c341938cf8861b0c441868ce886230c6c1888cd886370cac18d8cca86570cac196906120be3292196c00b19650cae1858cc0864f0c341898ce6861b0c441868cd686230c6c1888cc886370c6c193905f20ba328a193c00b19610c6e1858cbe86270c341878cd4861b0c441868cc686230c44189905d20b63282189c00b195d0c461858cbc861f0c34662830f0622416482b8c9c8623002c655430f861632e2186c30d061e416c82c8c9e861f002c656430d99760c2e5d78cb680172eac65440098012315400543098012314c00543078012314400543058012313c00543038012310c00540078012309c0054005800a2f7c0034301800a2f7400342ff800a2f6c0034003800a2f64003400180022f5c00142fb80022f5400142ef80022f4c00142e780022f4400142e197622eb45e542df975e2eac5e442dd975a2ec45e342db97562ebc5e242c380162ea400442c180162e9c00442bf9742002a15ecb7f00150ae65bc800a856f2bf400542b595f6002a159ca6100150ac652d800a854f238400342a191be001a14dc8dd000d0a1e46d80068507226c001427d9126000a13dc88d001509de445800a84eb221c005426f8efa001a134c779000d09763bb800684b71d5c00142578eaa000a12ac7530005093e3a8800284871d3c001423d8d76001a11ac6b9000d08c635a800684571acc00342278d62001a112c6af000d0886356800684271aac00342118cea000a0fdc671000d07d6337800683bb19b400341cf8cd6001a0e6c669000d072e3338006838b199400341bf8c56000a0d0c6290005063631380028317189400141898c46000a0c3c62100050616003861f0009060e003861d00090606003861b000905fe0038619000905f60038617000905ee0038615000905e60018613000105a6001861100010586001860f00010556001860d00010546001860b0001053600186090001052e2fd8008829317dc00441478be600220a2c5e50011050e2f180088283158c004413f8ac2002209dc55f001104ce22d8008821b115c004410988aa0022083c45300110416188800482030c3c00240ff861a001207dc309000903e6183800481ef0c1400240d786060012065c301000903261618000818f0b0400040c5857e0002061c2bd0001030615c8008817f062c00240bd8312001205dc187000902e60c28004815b060c00240a58302001204fc17f000902760be8004811b05ec002408b82f20012042c14d0001020e0a580008103051c000407f8286000203ec0cb000901ee064800480f3031c0024075818a0012039c0c3000901c6060800480df02fc002406d817a0012035c0bb000901a605c800480cf020c000406580fa0002031c0750009013e0398004808f01bc002402f80da0012016c067000900ae0178000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xef4335832b073e0d2c348839519ba2f9466f46f5877e35cc35c8bb31abe358c3758330861735746b1830b06611bae6a380d31a911ba650e86cf06f11b9e18e831f05b51b965d988630d1a12ba369cbb7033a05bc1a446c1940a322c50545519782147428d8b950aa11afe5db816b03be076a35ecbb9148e23a44a3446b88d60b6a08ac11517691a463488cf0877f0efc6be46738ce640a235dc673204d1ae61df8d7e86570cac68e466b8cd634b235bc03f00c60d721c8cf2507223c9a35ace5d104e397a359cf6913b23daa358ce5d105a397a357c2ab089e1c3c08846ad94862ed207cc35b01f20d72355c00505bd1a9674c82ab1d2d1a567358e5d184a397a349cf2512a63c9a329cbb301d22ffc07346458dba21322a8c3211409152e2a88bb915e2152c5df462d86c62f8c1af456585ae0f2a02dc05b0ca62ed228ac549078907660ec8bb6878b147461a851487832ef416b85c109350eb64ea89d1179d0e065d980f117c603b21a6cbbd05ae16bc24d4347972e1912155c34705562eda1a3c88317690d063518710864f15945e1431b82ca0a4c0d9431187022ee2187cbbd08ce149c24d430d85ce18b208cc97712e60b7207ecbb502262fe408c40f5881e102c5e640d59412323c502400b861e1a4c1868311065e36ec18d83c1075a002c1938341068e366c6c48d9d1a8e0d3407a8d491a8e362c6c48d191a3603543738bb281eb348469a80fd1a92351c6c58d891a5234ac07a86fd176903f66a18d311a82355c6b580fd1b010eb61d68d51078a040c6b343c1878a040c1e08d6b1b06002c6ce469383363792187cdf71bea1a4c1878de68d270cbc6db83f308a20fae0cd8de2865f0fac34983bf1b060cbc1e08d6c8d2736641df8d7d1ae635d46cb8d8b180e36221dfc32f1ad2359c1a6833186263532197c313075a354a189c3bf0d261a5419783310d220c4a34ac32b1a3d1a4e3358d2e8d231a4c3488bb519da194c677469397722edc677805d19d91a46676805b19dd1a3e75280071d4d1a1676f80051dc119e677683211ddd19d633a8bb51f2e113c7ca46759f2a112c7cb453d9ff214f47fd4673a04a16dc8114671a08a0c2482343c3a09a002482743c1875a355c1e1866b068234ca1d6c3c10ce20cac1d646718cd634c20cdcdd91bb6066c5e043659da60d945df82f71da119be5db85490cda12fc0b681df03b119b65db81e3009a12e2145ce5d0516397a335cd29016e34aa334cd891b161cfc39c82e08ccf3c7c7988f331e4a3c9c78c8c391e1d07561d482cb07a5074631886f0811b2edc0e8808d03a9199617082ff05bd196623482cf0949195e176831d0589192e47985008c8716dc2cf463590462084258462f92be2f3a315cbb9127e252432782a705c2255c5e742a792aa0a9a314c6870fe10a9e4ad82e0850f2ef41538287150d189e5da86990e2608d440b4625977a2a246428a8a8c47188441d84f68c4320f441f84b08c3f0e8c1cc82de8c3b01f403a82488b37166c5e140d787fa035c20145b78b6e2f0a30dcbb50e2a182430cc72105c107fe0fe81ff05b5185e291852d1799185637b8bb28c27064c308c15d03be06e202dc05b176d183e5de852908d2126a26ac4d509ae0b7a306c48108fe0b6a305c5250a5e2f32190cbc111ea0c845dc4609976a1c5411087108c0f118c1ae45a18b5e119c2d04605950a2ef2136c26d05bd180e04d80e88c031cec39e8bce8bff2af455c8ab715760b8439a8737179d17ee7ee8abf1fbd17e65068c6d141d17de1248bef049917ce190851a8be32f0428e8c370a2d131e2668c13098d15761d5855c8bdf28e45228bce8bd31d043a18bce8bcf1a0437845e5976e2ee42b8854f0a7e0dec0e880cb011a0b7a2f1c8ed05b91776434884e8bb717041e545d99822075a2e7c833179d0ee61dc86c50b1d0dfe1bf8bb88b9b384c71442719cba09c472f45cb8d32205a2e3cc5b0e35045e08b8bb48b8b2f0423985490b31170e5db81db182612e22decaad190e2ac22dcc7610eb116ce5e08515188e14622ccc5151781164e8068305201d1646233859e8b1f23a4506458b9ed2104c7b54589976a0a9408c458782322ed22c2c3ab0b3116063628bb4816f02dc3528bb48aff3d0c7aa457d9f420c0c7d1456da05e15b22bcc4730b2915d623385968ae32ee42a7837e8a6f14dc81c456d8a6e40da2b5cab9156e2f3a225ca5108962ee22b2c59f183e16522b1caaf177d1586410881a8abf1afc33b455d8b5e16622abc5b50aa708042cd45458b6a166a2a0c3cf185a0f4229fcbb70a9e12e226ccfdd09b23f7a29bd033060e40d2282c505176914d651185008a571dcc5df45058e22318c38941db83b62eda280c6c509f7291c50444f7929a253c5e742f585ea2efa271cbc30402138a27acbb91282322449f44ef976621a426d44e38b6216721c1c3831771138618385e889bb16645e1442d860e10b42f444db9766288c36786f089a72ee417084b11182251a268cbb702ea15241a4449986321262264c175098513163b982dc897f104420682de897b2bc425cc1d5176d12de41c84b08967250c6438946896325444a582e0895f1bd45d944ad946e29045e744ab971a12a2253c9d3094d12a650d8a13179d129e4eb82e0893f1be45d94499862e0b6a241c473177e119c2418bbd169a123a24ac11b023a) (ReplayFast.packedGroup 6 0x1fb2407c87b10b6214a406c1df03c612fa14fc29f10a520260b78716900714e40b181b1836230540d947fd83be078c16f47f581360f2a3f6c2d70a720d6a263c4c7177d1fae01f81e3036d1fa614987e782ae06ca3f2c037033e00c23f1c6d50ded1f8627b882909611f767b9858a8ec33ca479e436586ca3c523acceff1e291a3e77f8f1a8cf31a3c33c47579cc639da3aace631cf91aa63328e4c8d4b38e472646919c72394a204c4091c51066e0cd8e048d0b37ac7024673833637fa229cdeb1bfd0fbe1cf86a51e550e7e1b286851e2d0d961b2839f07de114c764436586ca3c021cfc673073e1d6474746738ce21d5c73c46718cd61d54732466b8cca1a4472746658cca19c471d4665881219ac715440987da102470a43ed83360fb4700433585de004c243833483370f1c0cd8dec8cc7112c52943a3874625644b183990cc9192652b86488cc3295c331465d95ea19822f0cb770d51164e5cc865c8ab72e5c5a9453d972e22ea030c55b00c10bf62f082fc86270c4c3b0434b862635e41a585931b210f1e18983c70a7a35ea23cc4790ce519d633a86728faf3f6c7f547d59fb23faa3e9cfdb1fd11f367ec8fe88f8b3edc7e447c19f6e3f1a3dfcf8508ad1ef67b38f788f733d947bc47b19ece3dda3d7cf651eed1ea67a18f568f4f3c8479a47a19e463cd23cbcf211e6d1e067918f368eff110478543519d060d423bece8506a11dee72d8e6e8ef3396473747779cb639c23bace311c89002e0058e208ecb002c70f47619af20f1a189c7610626353a3b0cd4b1ac90f0e81e83c288a340ec1e143f3a07a41021f5d03b20810c2e1858e08872b0c2c703400b8616002c705432f872a37ba185c76107d611441f9830b065e36e23b0c3951be51d7e1ca8df0878740fc1e14537a06214da339d01f0ce51aee80d86ba88f33fdc23c46759fea11e222ccff108b1115e7c9845688ab3e4422a457d9f1e15f433a8f9a8afb15f47d346a59e261a161b28efc88833b3c220441b9d9a106a1f8cecb07e119e676383ee86cb114c33c86851d8a0d9476a46858d0a3b8a33cc6791de10d4674a835087bb3a4c1ee43bd9d220ef2347ce8d073d114e3ac84530d1e3a2c3528e9a8d1f1a3c75447599cea1d5e73087559c961a4671b86719c4e19ae70884099bfa0fb60cd8de8878f363c1a5419b8b26066c20483ed1b6236341e3419b833637722c9cd770a7b352c6b0432b99be0caa22dccdd06550f0e22d83c30ce2412a1e1c3c320a5116e22d853d0ce2412229ec3c320a111e623c900b0a7a400223cc5932029116622c90090a7a3ffa22cc5932025115e22b86751f3d115e2be8faa88ab115433a8f9c88ab15f47d44441888211541b28edc88ab1a1477544418cf23be220dc41b08820d9476d44418d0a3ba220dc6791ded0fc61f8841b06ca3b6220dc6851dcd0fc633c8ef487df0fbc1f883651dad0fc63428ee487df19e4779435186a20fbc3528ea287df1a3c75843dd88b20f743528ea087bb1a3c75743bd88ae0ef43528e9e877b1a3c756439f88aa0e7c3528e9c873f1a3c7554395872a11041858db507e10e560cd8de086970d2c20d83ef07ba36ca1a5c19b1bbd0cae1de866b06560e7c1a583950d2111b623c8bbf08da29ac5de462fa006152c802444f9f1210e47c5444b8896113c5da462b903e2ee44118825104218ac46182e10c9e250c153862e891b2f0c2e9848c8ea72f0c2eb848c829f0bec0ce816f029d19f600088f11192227233bc2ef0cfa19da32bcbbf0ff21fd4554408785de023c04346018002195a232c2fb08ca05640a740af85de033c05780868b232f0c2d785908abb15745e145b985f616e2059c2ef0166021a2ffcab7157218042ff45e797661b1c2f3455f85de157a156c2ab05590da60028368878b0f145e04751880630c4202474f8dc21f441b3474d880e2fe420046f397661bcc62f849e8e9706d460481b6819b0bfc066459d8b3a2f0a2cac5951785167e2cf8bc28987130c5df4749800e223a3a3c00111391d165438bbc8e872aac5df474195662efa39fcaad177d1cf61838b808e770014472473795522efa398cab1177d17d649f8bb886130c242fa40ed81da2eca378c6f117651cbe3798bb2858b000416246a7816e2ec435343038606298a259c4b317711c964a48bb88e47251c5dc471b92822ee238cc9431771126e24d8bbc8e2f0bec0a7445d8606117238ac3010f01159e177808681cf039c5d940f181e22eca074c0e9176503ae0758bb281df03bc5d9403185ce00c20ebc1d7176d128e2518bbc893b12745de44a189422ef2266c4cd177d132e2658bbe860b0c142b341d383a62eda03bc00300ed147628e8bc08a2f145c5e0451b8a362f0228cc51917811c4e17d87588577001c15d451f8a3e2f02388ca8917791c3e5458bbc8e0f2a345de470586122e7a1bdc37b177100260048ba48dfb2a0c5de411182222ed2087c10f1769165e2cb8bc28df31c5c5da46f785de19da37ac71b17691bae3888bb48d731c645da45fd8e262ed21f4c71517690efe00485fc86632ef456f85b70c090c2e1f4830b1b2636546c58d8902060efc1858d93020636246c58d950e4e35d46bc8d630662351c3688d48877f2ecc0918bb51ae635e46b183311a8e1b7c6a4430b8d720efc6ba8d7306160efc6b986f50d721bac1988d651a96))) (q (q (ReplayFast.packedGroup 6 0x1b7e04c83ce81a7034c36f8bb48daf3c3c5dc8f2d1e5e0ea63498efb0eb107e636b890283e3383470781f103f20b7a0eac3a9059621d40ea46198e3e1862536c1b3014a06d235ccbb507d2318435c4a6b91d2288c5044a65848e02b41254a63823e04845e64a6187520bc44354575820a0b7a02ecbc30b5e15d202dc05d00b62ee203cc07900e2091252fcbc314c2120452f860c94c32f0c2da859d0b3e080c2434a5f890e20fa52ec103078e26d46b94a5b8db21e14328889c86632ef4452833086c30d6461a8360946b28d41e44a59813627ec2e08a3598760f2a514c3ab139b16d41e54985948e1b74502493f976e05b40ef81d692630c04170462f945228d45e7445b8c5e116c4c2462f977a116c7eb87d713e624c2227c45b089e27347998f411e5a24fa197c62f1bf62edc6f38975065e380c70b47bf88b624c23afc44f0f7d15f6227857c8cf318bc3af4671928619e21f8c94307e10cae317832b0ce239f220dc94308351dfe4a1877e872b18bc1ca4a578c5e0cba0cdc32b0c5e066a185c62f06150e7e317894306560e7a1b2c32b0c5e250c1b246a98c5e0cac354466b8c5e0cac33543ef865618bc4a183ef1e7919ce195862f0ce5294e195862f0ce239da204c62f065610221f6c62f06560fb21e3c62f06560f1a081c62f0656040a332c62f06561994729477580161dd233ac45b0ce911e622d847888b3116c22c47c5939a1f123e0c9cd0f811156227845488af113c7c3845694a327347d94a41939a3ed251bc6c70d960b7217bca350e0905ce0b98716805f06cc01781b885eb2efc17088851186158a077c2f705e903b60778be101d928ce50880fb05bd28c60e98c1903b528be0208293100528ae79283a31e4d289e5e0854f033e166250fce5d0512397a508c417083e2f324fdc09b0b820f222a9cbc30bae154a4facd8b0e4e36222e5cf490b16172a4f9cfe51fce17ec7e68fd093e310e450649ed852603a24f5ca3f142103ae5d980eb17de03ba4f3cbc10a62064c28d46039766010421b860293cb05d40ec49d997720e4479844d988b63f5c26c87d708f211644eac5370d7615b44e149d3902631dc408431390fa1f6c18949d1977e16f4468856b15de1cda274cabf09d22efa3b2c86901362eca005c62f0eca002c4ba8df880170e5400549cd97823eb42368fae8c5f36b40b28dae88b718bc5e0432b88b6011419549c3a0860f0a2a3c6d70d3a1bda025cbbf05e6151c2614033809600cc01848d795aa2b4c1704845886210ec5e6462783be2112262cbb50d32189c4088651098915062a088d705bd26e605b86a3080126de175840d0e9926d66c581231b1126ce0298057176a291c5dc46db8dae1b6c16e405580aa00d601a8030936310e450641898312061c37549af8df2072c37549a981421a341e841f597661c840fa8614934f317439749a5976a0b84327861a93472ed438f86990df126860198049006126762a485208abf1a742af472b91920b72053c0a701111ca63958729179d26562948516931b230c1b4498b8986132c17580bd05bd26260bb81d6927f3cfc7a98f61127d261e351881c930b3f5c3eb893109b33f947f384d91f963f424c0ce5d1062397a2e5cf4d1eba3dba1a5c4b10c6a172a189c69d1021040e1898103069525f604b87fc86770cec19e81b292f73c0c78c47bb9c1a1eec7074541812e10442a049759c1a079c70744239ed2108c7b5496f9f7e3f424b5ce351c7920d672e88351cbd25a60b184a084d3205c134881092c302a4066493f8f7a1f743df8f810f82115449f4825903e20924adc95b177d257e3b48abd0df9237e41088de92bb362c6c4813d826e04f416f495b85e2131a460c2e1094e23044e74825904a2f3a4a4cf51128f3d847b940898112159a4a2cf731f01250e76082d91d8525064608724927f1f347da89311f8624e67ea8fe4926319d422c85370d760fac2b684508bfb073c0fd85fc9257208c170490f9c7a3942235c46b17812436411869b102d242e5e085290be124262da859692071a7c37b48fb976628b431f8bb30d1a21cc37848f592c225745e7488f977a221444748e78a961462472ca17144a15aa471c54b0a9e17d2454c8a90cf92386298804106b5237e3b8881891bb077c1d148db8a96146246cc1b5181606ea46bc2d5081a0f4a46ac0f90ffa06d2469c8af0df920be5e185d7064d1f86258882f0fc1233e5e185d70aad232e4268c7510a522f6319830c91770a5c42948b788d62eda45ac19705b522ce5de8bcf0ad62b6438848a390f622042b547ad8c120fa40fd88848b7b16f45df47a58f5a1e94312489f8f0a1e0c16e489d8c6e0c3244dc15702e21c5a44cc157031e1c5a44bc301097d225611282350df1224e5de8b4d11621d122dcc7830b7115863b8856091230b8425888c30e49223e5de87070e1e22b43b482e0911b2854510856a9117299c53482dc911322943a348878d32208c437c81b18e6205a0f6ca6710dd07a60f481ed097d221655d8abd05c1220e0f18877807e1d2a43acbf507a117665db85d9097121be453867c88d7145c60c851e88d311a4235460397660a4c301486b85960b12422c15f037120fe5e185b5040a166a41ec5b501260f2a2abc557178520ee5e185d70b2a20e6104820705b520ce5e185b10406165a416cbb30526023c07448278072) (ReplayFast.packedGroup 6 0x19c65bb867087bb2ddc1ee477d96ee1df21a8cb7706a10e7e5bb839e86cb2ddc1b243ef96ee0fba5d0c2df097e0b441e8493192620b7a5cfc52717812e7617282c4973711a429385208b570f4c1e782d112f916962d285ab16c52e662d58308972f122c26e4b93978211cc28d4b919782117c131c5290a35097e131825f0691133e0ba84ce971f101c03783fc8b67153c2d946679e3e199a4b5ca470dba28645044087840a0edc05880868a5739ac2d086b512d513a62e9852a89cf139c27482de88db11b45e04b8b8a66149c31247c39c1a1f0c70749639e4a258c7934b8984e2399a45bcbc10a6222da2d6c5ad06112e165df8737192e1d0a5c1ca1911d217e25c0c43914322382266c09f09992df65de830f0a4e2df25bfc0a10de12df605c84a2963f025458f4b7b947e163a594c0a916512de65dc855500b20dea1c0cbb302360e025bbce89052e3a1a185c30b1bf6380a5b7cf3b1e720eba1b3c6c906cd2dae5de876b1162234e37e8c970c091cce5de8b4d1046208444288d305c11cb6396873305c12da632882dc96cf1a8c4d74b658a4e0b341ad44c9977e175426449099786121c484405583320152387cbb3086e0104329433595c20cd236ccbbd0e8a320c38746d58daa1b6416e4b6383ca07845e64b618d021bda5adcde70d0a385c70c89751bf2114a574c11915d12d665b7800883df026c12341eb83d607bc25f4b579cba0a1472f4b5587a22fd41e94a958b7e0c22520c09303ed250e5e185b10b391dee5a2873c8eef1dec3bb8e5d1cbe39546128e4884571cbc11586f091bb2e5442842b98c0a0ae438848a39772221c25984b10fc21dc440c8a99152a13d23e2c76b02ca1da446e81b68f5b2ed445187ac8f832ef42b58bcf168a1d1222bc4570f890fc622b87c0877b0ef41f84395872a386a185c30b1c391f1652087c4888329047e2441b8836250c2208f0c9663106c784498b88363c1a448c98b177d17964488bb880c7018c2f24b1182fa2cc245fc8bf162109b6010826c83f325b434181f8967b28b459e47f58b821fd202ac0d100a922a653388a8916f22dc5e04b518fa21a0c3f1489b831e226a3f2c3190fc9123e2478bbc866b003419a4a618b6e2d4201ac053006911d618b847514c12d4e4c181f8969f256430f8963126128c65188bb68cf71f2c33d86970ded07b64b981ec96972e542db859a91730b645d688b88d0b19e4342446f8f9611ba09dc13b17992d0616282da967f2f0c3068596967b1a344dd4b3b8c1a0b124ddc8b1169a26ea59cc8d1177d2cde2398bbe966b2f0424c8b338a4e145a22acf8108a92cc65988bbc8a7714ec1844b31910a1da43a24b2f8ec61c4a368cbbf1576231439f446f8d061ac208bca1d08dd034e06986d1176504565da811517d2045a3afc75f0f8100d6068819100692cb61ce83a117992cae1f684090b9a25d46fc405b80b62eda594cbb5022a2fac2c34381976602541c04b2791e223cc5904a519ede15f65288f7f0af92c964348b14824f049c3938bb496472ecc2578c570c292c1e58386ae879310e450e82d707912c863ed87d905b92c7e010801f003209ac1364b1d8042007c6c58d8912ba049c5d989f517692c6e16c871093e721f430c871c93872ef47dc8fbf1fae1f5c33a8537138615b435d89f308b12c6643e8bb4962f0a5c58ac85118fa213a4a2cf61128a1152589c2d90e8d0e8679283a11e4d2c4644588a10e8d0e76793839d1e492c3e7928c391e4d2c3654385e391de178a585c9e7176d2c2642982ab10fa2edc5da805902212c1e02c8bb68b3b2f0c2cb8c3f0b3925065dc8a3f12812c1643c885f10a52c0e5da8a470dd506ee0dd8be703712c06091873917652bfe364867f0f961ac2076c0ed176503fe07f82de95fb091c039824c94bb392435a8e511ccd27665d98d5f14b9199e33389d895f7078c0de4961941e319c502426d892a2582135c26b04d92be65d980410526039a265c4c301ee132a575c97f13060b72358c9830d421bda34ace5d1cbe1ac441b8bce8b4339b434a8e491ca10dfe1d585d70b410c465dc8311185e0dfa439cbb310e62baa57ac63106192bc64c0883505c12bae5d98a230c7e1cba574ca1d140d2b9e21c8a2306c12b960ab81bc8acb0d7c614835c808f011c02780e683ef10e450e856483e707cc0fb8bcc95c702c42b34ae1819e034416d46b781f21adc16f4ad594823f0a0cbc19715352b4e2a7834895a3219456d8704959f0b4416f4acd98520f3a564cbbf0a92132a273c4e7157e2efa562c6e30dc20b72561c10f17fe0442560c6e315412ace0b286fc956303bc3a64aaf87a62fc41e645dd913e1772556c0cb0e992a860aa814d15412aae43e88108ae301642b84a9f953e2ef2554c0b508052a165db8a8500c72ee45db80510a9e0dfc031853e954f218c34686f0953714c454d4aa190c2227c4274a6f94de2eda54fc74518de1c1a54dc0410365181e18a8606952f05c426140eb807a03aa546c8cd0e8d04e65d98139051e039a545cbb703ae2fa40ec4a8982ae0a4c1234a878d9e288c5034a8580b21792541c43711c12a060ad849a94ff0b6445383ca911323b44444a7b8f0e146a53ac0b7022d29ce0b38bb694e32b3439d4a6f809a240e152834889df2ecc31f84ee90cf218443381b490eb02d4088471f879e0f4c04982cb05b5)) (q (ReplayFast.packedGroup 6 0x188217ac18502fe060c17a44d99faa13643eb8fbf1f7617ec643464590fa1912148c1e1052131ee2208fd48727016c1c947c98f9231ea35dcf251e4e258c35d4cc78c9e1ae2662c18b0de107760ee86f09987172426e4caf976e37ec4ba866a961f379c5db8dfb12ea32ba36bcc39161e1b5a660cf19196932fe64a82711ccd298e5318bb488430d443bf8c9a88333da47b5841908422f3264ccbb91e1e1a4c64c4cbd86020b7a43bce7f07b907ce0f98877188d139e7ee84e71fbd32ee3e3886310a52f760b18bdc9973385c61943fd876e0ff22c2c5b50b0932de29c8c2c8f971a0c3e54cb59e5a30e233bc6970ced32ce50c8ac506f10dc61b888849963193c38d437386da0dcc3164caf88a61732656c203040a0b6a655c44b0bf132a63648ae88f971f2c2a341f39ed23dac6238421083207ca1fec0b107f9329e73d83bd1e05157e3ed855e994b1dc455e876910421c52604c20d045e166a124c2491812092a651c5cd1c7d32863fe874a85f303bc17c426b81ae09aa64fc5cd0d4927be72e8e3d19350e267b48f6b08460e2237ac6990de924c67828f18871327bc49843839e5a30e47a642e997720ba41c48382993b0a140028af099373d6472a852b1cfe0f744c58e511cce1e8478e8e7b1e620ef46188f030f52326678c844e992b38fc6024c91877a38fc73d8c059c9229747288c04991b39ec1de4575880e2e3c2ba4c8b9aba2ecc5da8d7313ea1aa2644cf610f7a1f743af84550f9a2b547ea8c879fca11644ea413182622f32320cbb310c61902642c5c90b4e166a2d6c2950b5932065de8539093524e63e68ad512721efa63fcf4f1eba162c7b74291852206d263dc773165d31de055811498eb014c06887e498df1b5416e8c6b8ca20c32404c6510c1118861038808896f188425b46478b26191a634cbbf0ee22b2c3a14b5196ba1d02300c60105b50a6614c843f0b592a065de85b115011a7e34f8b508937126c5de4c678eb21d82561cac31769318e002861898c3049420b80cc98bf3c9447a8f2698a731046294c5d8fb63122531ca6301f931662a78bb6988b31cc6224c57808a04ea62aca471419314e6228c4283bb07742574c5195622ed2627ca1d0de131263508b60988f108c16f841d9ed210747b54a4d840630ea004ca4d001131160bf81831879310e4d189a4988305f40c08c3c8abf1a042af4c0d852e21a460646f58306060430c86f518b6268a142ce5d050a397a61ecbbf110a1d042de88c30ee20b8261dc1570e2d309e3b885bc97ef0bfc1704bf58ca21c625e9cc2705c12dbe1b287608d9b1b3431986f091f71a742b045819366014c2c08a0c8d772564170436b92da28fc506435f807200c41b5835e8c03122c30045a981ba23822b6c6bb0ad904ee1ad835f021204ea2d1c5a30b522f32320c68d11f619040d94b2b97ea2f4c59549c397ee270a22dcbf708b513665fb84d8889f2dbc5fb844e8f7f2fdc3df476196de1d82195cbd317ea0caa3d4cb6f0f5115fe5b7857e83372f4c0cd436597a62fd41b246a997a62fd4354466b97a62fd433543ef97a62dbc5fa83ee8ce72f4c3394a5397a62fd4529440997a62fd420443ed97a60fb2081cbd3020517365fa85cc8ccb2fd45e986648eeb2fd43ba400b97ea002c7188e468a6f2fdc29b456d97ee15b261ccb6f1e7d30de5fa8e2e98672fd47164c3196de3d02617c28d03c206e25f3c64117ce0d8a320ca2d0c821bc2616c1630b621292613cbb91186309c2f24c2b8d1a218c60e81dd0de1309e62d8488983b218c3728c1d0de5171e2e386f8984b2ee452586510be9188e5e185a30b92167a25bc623096e13da610cbc30b3e30842cb4c238d86186437d4be788722f9a495c82112553076022843906b5304e0ac87168937058c2d8849a873f2fd45b78bd3073e1d845fc83ee93ab2fdc23c89d4981f09c47244c0d82ba06ec05d824c91af139c17f88d6980f2f0c1938203091530167348e350d49300e5fa8bd30ce625d42e64c0185022f323aac75507792ffe5238b8297fb30cc1ac404f80f6013c07f4447888e0efa5fdc69d17d52fe67878b0f1e212fde5fb8bbf20562dd48164bf7a056177c81645a19cae16822b8c571177107ae155885283d307a40f580f4851312bc62c849e850b0a2414282de901305644044bf59c461f7c7124bf3978214c42354bf1807e0e3c2b24bef95aa3f525f5c8f111e60b722aecbc308ce2f0c2eb855c97d32ef416b830e916b066445a47578eae19c222ec42f08b92f9e02286f097cb0b5c1b14be3977a2aec54f4bdf897e0eac1ea4bdd8b6209325edc4670b6225a252cc43714b12f660af81b68a6714cc28c4bd79772112402c8bd48e8f0b74575874697ab2ee42a7831506f5053e0ad814e93b32f4c5da8d7313ea0fb21e3cbd3078e27625e9cd4701a635225c4ce3f1ca22e225e8c98b1e392f2e2d7846700ba30842cf4969977a14a44b445578bae0eac2da84dd189a155a3e8c7cf0fa20b725e4c46712850f1e1e3810313ea35d25e3c2ef05b92f1635189ce977714c428c4a5985ae29624f4c615095e2c8c0228297036524c620e89e912612ebe20880ab0ea12eb6792861f1e4d2eae1de8e671cf52ea67928b4f1e4d20a64148714974f0ff461d83fe974b172c2be4ba386e60db41af410d821a0f4a5bbc3cb00ea0f4a1decb770779) (ReplayFast.packedGroup 6 0x18b614e8b988c03120430685fd89162b8a2d4c60d0c011446177860c8a1715ac5e78ad70e210fb65c68a4916b10eee445888905b90e065d98ba319a50dce24c833d0fcd08ee2eb8aa882970b7444587630c0904fe3628c54826716dc2ce40e594da0b7a060c6e30dc22b1444588a71519029e11d804f178214c414c804101ca029c1b98509062a0c642888bb90fd21d2c24c813f011e08142458087176a1b7452389f115f20d642ca8b11018204cc0a58bcc86e708ec0728bc1009e2e042fc838104762f04298837319bd0e065dc8a47176a021c1c0860d18ea2eda1c0cbf3176d0d7e06986dd07022ed2053c23b008203945e08531143a029c18a85110bf22ee43f48a4707761262053c6cf047603945e088e113e20fb42fe85310c5a0104285829314da12042d4835f08c61834102848b014d17f65dc8a47176a021c3068c75176d0fb60278bf3176d0eee0438bb486db1f1c49587f084772f0411d82010aad08ee5e085fd0a122ecc36788bf10c61a342988cdd06da3c3c50e8aa7008a0d6c6158c1d169a312c5df85fb08ce3ee47e5850b08da379c6ae83c70d0a03947f68efb0a96013c52b830b001639243e386b5188a1de449590190fe239cc0b287690a6e06cc30c8669052a08ec14682191aea0fb45958bb11c7e0eec7218f7b06d6166c64d814b0b922cb266ecbc11772153c5db48bf917e2f041008556996339cc55648bfa0322f042fe8c4b177e22fc6588cdd1e1e379c72485fb08ce14246ae83c70d0a3fb40278f7b176e25d465c8e73155933762a78bb6996322fc5d98a1d0d9e03941b548bf99be2f022fecbc1009e17f445f82030b3a16d245fc3190932081448445fd809e2fcc5db445184061142219c2050b3a0904219445182ae1674219c23b03650fae1f5845081cb2f041908ce11782152c658846d18962edc2a78bb9188a17f42a687c70a1612045a683210a62013c34688630d9e287466e8c2b008223842d4843f01ca10cc54d81b503922d8c3f285a70b92087c45f4ce197662a0a66ec92b0fe21da43b182e10cf62faa622cbbf188a0bd266dc77317d533363af87dd199932c6027832117e62eda619c8f118662faa2fecbc10bfa08042ab45fd978233745db8975009e336c5df8ce10bfa32c4787901908ce17ec6f38a5706423fb47248dfb1c0632e47398f7b155b3bec6f38a57061638d47208e550a5621dc4c5800b0eee1dfc78e87811eb23ee47e58a830b1635741e38b0f0d221a946468f030cce3c643d4844f0f5e3c9479389630ebe256457889390eae11543ac8f7318722ab25fdcbb517f62c0a658c54f176d17f66708cdb177e23445e08cdd08da152c5b98c8918821dcc5db854f0bfa2fac17786c70c1a31d45d945fd976a292c351887d139e129c2fe8cb099c32f0466fcbb90a9e2eda2a2c3ab0a893376027832117e62eda66dcbc10a922eda66cc5d3180e123265fc9171e4d32ae7818a5d94ba323264acbb3145a18cc5534c598206114a624cf1d161b3cc45e549b993723d32125c5b50136092a556cbdb1ec1143e3408b0c809f2f0428384fd009e126a089ca3f1705013e6248bbf178217ac283854b09fa143c2868149172a31645d98b81176e153c5dc81ed06f2034c36e8ac5176a0bec3b980351912122c02788e9195601041498bb5006a06d453681c70392044c561849501620b6c1728b40809f2384316804108660a4c5da81b514da2d8c0e381c90b9203f424a804f155932265df8b7311a22e1262cc6e918b22ee2642cbdb19111a4671a8e3d0d2232fa62ec29304822a6a624cbc10a922eda61bcf631ee52d0601a8b408ce338d43358757181e19c2619cac508dd1b1e3638c5c9803397472f828b180130c63b48714917f122c2cd45ab886e16aa37ac6f517690cd600980150669128e0a684a28efb05540b488be88371df420d435186a2106a3bfc77d0efd14de1a8877e87e714dc1f943eb8a6e0faa3d4cc310f512f6e6188f52979730c47a84395872a30da185c30b186d0f7674083dc9763386461945df8bbe2dd45df4b11990a2f0a2c2c5851785296e4b88c488d9b1b345d947cb97962f0a2abc557178506060c08b1084db007c136462192ee1f2a238c4710c411f2653487c885130a245d941eb81a607aa475cbdb1779021e06780868fb323ac52d45b98fb229a43b985b880bf016c02f438580b60e1232ac05b176219525c4cb891929335e01d811d03c6013403b49eb943227aa4aec77315551cb66c58d890e5a2572555c6a31555261e5b98773130d0c0e2ff83030ad533562d8859699a72ecc2ff88850d120a22171c2e30589294e14b884e8ce3294c3384be79e3a3cc2278c4f309e20b7a5d1c86d10be15aa1b6cbb306da2f9c5d143bd9cce1d52195c32b07792a9e5538bb299a3063416e4ccf8f5e3d843af8f73199b115449ccfcb177e2ef47dc85fb1271332e2e686909993048c07e4be19e622b544a4cc31129211520dbc1b917c206da197c32f18652d6e5ad8c3298733cbc61c4ca98d8621f465d49b99e063302282c6b51ccd0c3602d830c880f1d3420389b90896141239ccd8b025a36221f7c3ef0ec2362c6c48b1d1e4a3c9c39c8b4e981711241fe449d893a2ef2251c161195112762518c0b093904c66c4812f825e04c2643c88711be0b823ebc09115c51cb6002872c8167023c0594621831e)))) (q (q (q (ReplayFast.packedGroup 6 0x2efc2f584fd189a150c60c8fed12f2052424d85b1185a17ec4588abf1bf62c3c5c48c8d16623c7479887a906ca2ecc3678bbf0c82131426e811916ea1cc21b2ce350d4a20247828f19196a2f6c7b087bd0fba115422b87cd0cea0f0c2b684591fca3f54220857d18fe1d844418f0f177213c41b28981106a0a14258800515e218ec4898ad715b61a52526cbbd1f7217ec6fd8b0f1712323459883a910121a943548e35026219042d3c5a7198513c658e84f1026120263ab880919d10b965db814717862e545dc8bc1009e323c4b58bb50a1a13f46268979010e0a4c3098bb5006a3064653804102ae1d2c16d8b41038e072417284950ffa03f405580d30222112c5044a498e8231cc2b1404f828e013c5e14147828e2f024aecb7312b927be4c58c488fcf3c743f346478c8e0e4a404c28b02611c660be876906d913165d986cb1929114659883a8886721e440c41478a62051a117cbb510fa310a0facb630e95051e5db84c517862f9c80c896d1ef615245df8cf3177a17ec7dc854f1e1e2ee44ba8e491bce3fb41178d5d078e1a1465c81f50a1210cc6798bbd0a962edc2a4854f177239245e18be71f722efc2fd8f7b098a08bc0fa846d188a14245d986cf191e25e42a68c19169a218c3468aa718560db4022816506b630bc0d981470276086458844339ce62ab20facefb1bce295c185800b12ea35741e386851972390c3bb8e550a561dfc5d986cf1fda3064441896d2032323c4bc854f1e1e2ee42a48fcb0a9a152c19385170b920c840fa8aa7008a1144219849883eb38d471e81f51e4a0e7419483250e9616b45b141f59012291c7398c9b050a0014578899b0c9e07d438c48099bce295c185800b12ea0f1c3428cb91c861ddc72a852b0efe1e9c7ac8d751ce621dc64d898b13020a1478e80051e6219a43d48b2b1896113a117cfed098a3bec5e18be712da40647bd8bb70a922efc6798bbd0bf63ee44bc854f1e1e2ee42a68c1912ea39246f38a570532329c020874b03c237ec7018cb9045e142409d8b11043e32c2117cde714ae0c2c0058975183201043a58dfb1c0632e472187771caa14ac3bf81e1194e055c14c8fed2032153c78785491f96153419385170b92126459682050866165c71a8e73045e27ba262cbb70a9e2f0c5f3896d1eb24064647897712e63dec2a48bbf19e625e42a58fed14923fb42a78bb911d22ef47ac8f7b0a922efc2fd8fb912ea39246f38a570616152c526846d0a122be45da8d7310fa1b741f68a4712d6040c5c386851972390c72a852b19e238d42628b751bce295c185800b12ea1a1465c8e430eee153c5dc869320323c3c2a48fcb1832329c5878b8907ba106c3d386a5181239743aa8b311e3a3cc43d48c991e0a39cc3ab44c5976a21f45dc8bbf1882131457188091641293660c85170526306465383730632055c102890894932ecc6ae86cf078e37ec5878a4d14922ef44588b4d192a2a9c488814a94932ef45dc86931e1e25d46f38d5d078e1a1465c8e4914ae0c2c7218e550a56002c3bb8b8907ba106c3d388e9177e17ec7dc8fcb1c6a1a945248a471ce632345988f1d1e621ea464c8f0517ea1d5a524ce3508da31144ba8de71aba0f1c3428cb91c92295c1858e431caa14ac005877707ba106c3d38d75149213fc5544a4d9832145c60c833d06321d2c0e18a4d093208144844cf19772291c4748bbd11622d346784bf5930220d457144c597722efc2628ae30ee2310440c888b0fc22fd2679cbc308ce16c45f38979176e30642cb8833040a2cd2398cbbf14d21dcc39846cd976628b43664cf1977a1f1c5dc887d07da221c571895f03022b6c445865111452d665dc88e90f8e2d62677c63b0e5d152e2a58bc099db0a9c4124ccd9f723d647b087bd199933ae79887a8991735745d98bb51ae6322c4fa8ce98eae1ad433843a99e0a199c78c87a907523212673cbc308c2174c26e4ce18ce21aa467043a9996a0ea461c4ce58d263bea671c103078e35d42808d5e99c31ad43ab4cdf83be06ea66ec8b1093533166478cc50231334e45889129217119c4854ca785262a6a62ac46716691b36366811898973c645c48ca6983b1a844e74c0597723c441c88cc08b8314a40b185c109490fce578800305090f0e1f983c297cf029c5de84670a52126a5ccc209040e2cd259ecc010ead1b9634e86ea826304c46c544ff9c9235741e384530b9a1a945d9875512920caa053c0a717822edc37284ff0a9e142459e8bb896b3291c43e888715c52cf65c18a47176a2be604380350c192b8e5dc84b10bca193c25944ff809e2f0405386e5176e153c5dc829303262e0c5238bb5010e2fcc27f83728dcb2f0437282010aad1b965d980a717822edc2a78bb90a92064c50c854b009e2b8c59e86cf0dca2a9c11e863b075614c42da86410b3616742ef846d1879190610f82190c812b8e4ba8de71aba0f1c3428cb914ae0c2c7218e491caa14ac50c8bb30a9e2ee4474813f1aea3dec00587771fda1a4c2a48f0f0a9638d471e81131eb240645718e7310ee106c3d38dfb161e30143528c8d15522922571c5b50b3a0814101849917e52aa65988be70f5129266ae8bb3177e17ec7e589751bce11b42338c451f7239cc6468b311e3a113c78c8f050eae19c44a4c9810cd122fe5988f1c914f00ec3a547e79e622522057c209015d) (ReplayFast.packedGroup 6 0x1b3c06989ed176532c62a78262960f15244f349eb85a22f7a162c087058925e64f58bc28e1f25e45e146d3976e153c02c86d2826b0a5c431870e80f72c1c42940759766025c218813501cd01a603a8069080501ae03d806b08052b3656683cc993701f45668072993319e45db8dfb1c06245264ace3d1cae14aa037c06900de0f32642cbb30d1a2874257407380fa01cc1e64c7f852e1f7c4274c7d85ae0f52448c8911515131e2ba84c68a0b0f1c33c8e03197238fc3328505065531de7f289d588b22752637cbb703b2132c3fe4371976a22141b8864f07d114965e081930a86149428c4c578a86146262acbb5023631da628cbb51aea26d43394c4b976628b42f3414f88d2053a415c82b0fc1117e5e0845f0a9214724eac47913aa15b45ca83ea98930eac2e9859e8acf003424380930acd310604580a5151530ae14b81630365306625f8aae981f078c02885d897b312fc4068bd898172ee44688a4b0be9302662a8bc097eb2ecc04d82930e1d1d561bc8a0f0b9b23c4562432b878e19e47018cb908a617343488e350cd60cac607875497771f7c4654b9796ae1cb25a0c31516811ed63da8bbc9723174c1798c0b0dcd27ae2ea84dc86eb11241ba496591d227aa40ac965102925e64bc86948a1f1e143c181190a1d044e4b681128a1f2ecc28784ee92cf0aac4b340d18b722efa018c0d100612d065a08bc297132ef44578be296eb08047244b6d8afe1eba5b5c96d0dd12d062a78b41189a279a5a0c54f0ccd0a662f58298967b32b44844b298b6a026c21b848707a92ab643e8aac80132db40044af980aa0b6a564c96d13012ab63ed88ca95532ef43b38abd0c491ab602c86ac949b0aac56146d3854a1b4a513ccad19a91ed65a68bbd15be2daa0ffc3e90c120dc20a7c2db03fe053a272cbbf02ea2b2226fc4e509be2f32137c26f17791bf60c98b9084df1d9c37e826f0f69280e5238beb01a90e1e16f846300a20e1a4fec2a509a111be370846e84c7064c13149f397d60dda4c0ca430dba1b020a3c19f028d25ae04f80bd1515259e0bb834892b3080c44d491592ea32e241acfed08b120564b38bce90270e8459e4809902631f440a48038dc61b841dd47e7977a1d9c55e87108c632fac44f82dd0c6231ba3cbc7df10ad1d862e88bcc8a2314445f5404b977e174c02546958402175c26e4371956e2ae41b844478ba2111a338c05b00b21baa333c193177514b610182050dcd13f614b886901d1133e4c587e687531754267438f90c21f4442742998a5a0a621b2c2010b62053c1b2434190fa0d021b2c5d7172d0b965da811b16510b1663a82da8517153c51381470b310a06028838f0621051e0ce82da8277218c367884e809f2edc027854f1781013e027896d1eb240645e182e513fa280c4bb89790a96051c5ca8f7b1bce295c185800b06ca38d472087771c9239541908149176e25d45dc8f0f11d22fac5938bc11fda3bec2a48c190a86313427e85eb177e39cc6408a690ee614dc1408bbf0ee62f0c6408a6905f6152c2d88163196e30bc55f87310ac62dd407784dd058a081416d8039100604ec45d814510fa3142140cfb91bf6380c65c8e3d0a56394443b867113160a046468f030cce3f2c5df85fb0f5232146228f031e3232d41d48f2712c61a9448b8915161e158c08183c7157a22146ba8d5f0d3227ca140cb891cce2c3c72e8e5f05160f1c140813b00823572338cf0f17721e9c3cb8f251e4e258c78e895913162bc4320ce6707b913c60ae82de86cb2f040a38bc3172a0b94190804f0a962edc2a4854f189a13f45dc88e906ca190464042e5976e0b942a78bc0825b362c6c4812d09e10ea63d483a9190a1d5c65a839d18010906120821f09b90fbe08183c71aea32a46af42e59772051c5e18b95009e05242a58bb712ea39246f38a5706162f047f685490a86313427e850d0bd62efc7e58f7b1ce625b464790191eb2338c3428cb91c863954295887705ca3bec4c58365176635742808bb51aea126c2fd8671176e2f042a48bbf028e2f0c62684fd009e2e5428682e51fda17ac7bd8bb9191e338c1b2849b0bf630644418bb30a0235d45da86cf1aba39cc4ba8de70d0a32e47248a570616390c72a852b10ee3bec4c5800b0eee106c7878f1d0f0225b47ac90191f96150c0a48163185a30bc2788b2b1712323478186671e321ea41f785b1009e25e40a38149176e2a9c0228c571006172410c84dc87df37ec1f746719f72190471a8de70d0a32e452b830b1c863954295800b0eee21dc20d8f0f1e3a1e045dc8dfb161e2e243528c8d10120ea2320cbb30d9e323c3e38b4d10c61a34615884f198a095412d876305eb0bd41b643ef9c6a3c3c5dc86710eb230e45ed8f610f7a1f7422a84570f9a19d41e1856d08b23f947ea84410afa31fc3b083ef05162cb21b2c1470a1a2a0a172cbb712ea379c0a38bc3172a2ee45e0804f191e338c3428cb91c92295c1858e431caa14ac00587771ce621dc20d896d1eb240647bd85491f962efc2f584fd189a150c60c8fed1e1e25e40a4896b0d262ed46ba87a705ca2ecc6ae86cf149a051c5e18bc11772013c6478b950a960b945d986cf1412291451c8d5d1e1e2edc4ba8de719c61a1465c8e4914ae0c2c7218e550a56002c3bb8e7310ee106c34987a712d635d45da896d1eb240647bd85491f96)) (q (ReplayFast.packedGroup 6 0x2142133cfb9177a2ecc133863f04de095c228426f91d22ecc5168bbd19a607b445886cf10d213bc625822b113e12c41378aa90b6e265c23686e9172a1672133c26717860eaa133c46d03762e542988bb703262fcc4178266849f093c1e246058bbe174c5c242678a3a093e199804e83772ef44588fb9129a25445d985ef02262f0c47486cf09461ba453583ab1a1e1c14225891f176a0e04127846d14d2222c17388bd0c662edc28781930a6211444418605052e217c27b8b43156606c40dd833d06a62c2c02781c3038e175c05a82668c0b1b344cd424f929a2ef45d985ef0d9e254438283810dd222c44a788e9057213fc3838b43132e13dc14486cd04ea090c12788588bdf1b3c5c68a4514d513fe42f886d129a2ef44588ba31a3613da228cd5d078e19e41858bb30d9e28b45538e351c822f0c1008e491caa25444a58af11cd6002c3bb8e7310ee106c1018205093218343ef81ed0bf6044c7ac901911d23dec349853108a22e542358bb688a3128c5358d0f0bba24846ba8fed1bce2d6c5db8dfb161e3c3c4ba89fd0d221a943d384ff1f961d5c22844a197661b3c5168aa7178616c423386e90e1e21b44a7885f14d617bc5af891f123224741d58163052e23a4673824717ba028441b86150a3e12c411084a10ee62ba445e88411086205a250cb850e862b1c250451f8ee2142e5e185b108ce339c26e85df18d22e1447542f7978616c42338b950b3a08041018cad09320b34027851e858322ac489425797660b045de800f05ce003417b8bc105822ef4008800d1766149c12b8039116a259212bcbb3145a1b3c11584db05822ef45e185b111d20044007800d08ce25a445a8adb122612c4565850b132e095c60442f78232142c0cc8bc084af2ecc51686cf045612c43b7894f172a29ac12b82f7162a247448c85ef04b62d7c55a450b8a162f0a160c011001e0b9c0068bb3145a22c45e082c11896222c36788e903da136c5e1822b12260b744a884b1110a1d743888a8f132e22d4285c6e9172a3022160cbb300722f0418c85310022003445a82e7052e21a46328965036605944588bb3145a23a44898951129a253c15c846d14d2145c5ca8ae8857322c45d98a2d057218143128b4707020b0428585ef171a282256dc53119b9214648c85628e0b28b45a38adb10da1c1212bcbb310be1bcc13a885304ae214268ecbc10a9211cc28e4d1b96861c1a66ec2d919b9336602d893e81db2ecc24a80ed05bd335633f828893cb2edc2a489e49963011424f48278632209a615c5ed17991d862e48760933b064c4ce4c1b99aa2f0a583c63f10d21bea57cc4b109650e561ca8e0d0616295c6f38c1b1c1d1e265db81950f110df6022837c949f218c57c450b8a162ef2282cbb5096e12c4527889486cb0d945e1414b82962ef2060c96d01810dce61a8372881310242824af399622f02513ca2717850a2e1458bc08e33061438c4a8d99b22f0a415c2c1105527f65838bc092e327f45db427384e62f022b3c2050acd25964348c2a92bf299c546437586ea2ee237ec5490df9098e1318bc08d2b25b44b246678d2a2f0a2d3c5a717850d061a08bb48c5b199c5e0428185022ee221dc43b0c5915162a28bc286bf1b3c1af492992be2ef2103c54b15e505ce23e820702e502be1d980ae863f0c844944089819e0222051c0a31781015618f80548d8f25c4363469f92e21a7a68cc0991599345e00e801903e1017e545805f03ad130e02087e884d70b442068b548193031c06484c28087010c074426784d6099a60bcbb909ee17bc25943c1977a058c29c83c08a3f2f042cc8c170a3d190e2ef8642865b149c1964795976621a40ee47938f261e5437849af935e0b8268ac2d70bb52e7e1908b9f08d52e761908bf2871f227c1c742c7858e2e7254ac52f1529344e2158b62981b09546684af990d2303457c4d1185ae1fd236fc2cb079516ee2dd842b0dbd00b60ec802d0691343e36e8a4701a931e64288c791099259e5db82ab02ee013c4b381d3982a074a686c8630e5e12bc31d86871109342e04c8d0988220f3a683c1770691180e06986cf0c0534165a081ed1771340e5e0819d09020f12680cbc10a4e119c2354b3b96760b6a057c091015d33fe23683c499fb02441e843ed90fa2bbc1f64ba1886e00f45d0492981de24a41bd4be58a4e2f9267dc8250f8e21ba22ccf630f7a1d7c3e68675078615b422c8cf99fca3f5456a84550b163dca610c5b71841326e2258a08899b133426140d188ce11cc0688bbc93c7326c12280bb013a28c24eec9dd13c62f3a546c8a51519252667089490ead33de07788d1080114162828c8c99eb112c51f840299e7287c0f84cf18142026c277457188c615c259ccbb90a922ce25becbbd05ae2df264dc08b014a28c2124c09919360922567c439097e2b341e98099159d26de5db81930a9226dc336816c914f229c16f41ef852607ba0b6cbb70ffa0b7c0b68a8a89e3220c2788c2e95f3220c16f40ed812e03b22d5c80d0b55131e3738af88147153c18a89e68113028c044430f977a056418742eb977e077c0f187fd05d6131a19ac0b106691f5e57080350fae0b6a671c2ab10fa19bc5da427982ca1dac0dc42738a9e098a136c26d04e609e45e64cc390b621e442949d390fa274a607cbb70326153c6074cb797660a4c01d865293db) (ReplayFast.packedGroup 6 0x25a2587c8851116095a569c03b01e50dee27b8912863b2ee4176831d06f527ae00e89ea956b325443b499d97661b3c55a4959933a2efa41ecb9514151e862cd8c4d09b91a265e089af189a028a126c19315a502b60ae80ad0499156625f8d1905bd111e2ac84468a671a245db4281862a0a02246c533178111ee00b8011178611ec2464781876620f223ec47d12b112163c087a117f23c72042c0851ae6040c5ad8b0f090920ae7358b751ca902160428d7502062d6c5878484841b01642a7837a810b02146af83c716b62c3c2424085976e02140c98bc0810b0cbc2428b0f078e35745db8085040a2de424c8bc0810b00d4656801516f20214361887d178220ac7398c8d0402392471a8e3d1ca2399c72e820d194d292e5dc8a4711922fac2fa482b978212644154453878e114a38ec6a314961c725c1cbc10a62347238cc8630d1a2d3438c40e181c203f25bdc7df172a214a415cbc10a62145c5ca8cba8fc30c5c18c8cac8b9f253c4a6882b0b9e1f825bcc00f002e32b2218c6cf1975109e04b842708620f42083ce5d1802083c1e5810707992d1e5e085310a352b6e3678a3f14d5240e5db8175120502160428adb065e121458781031ae60f1c5a38d5c96a725745754b47976e00d4006849917812d0e14884fe9667008c00e8c1895f72ef44568abb0e0d23ee47d8b5881c72ddc1e587fd01c606d256dccad08fe2f020d9c219043e06ca563c5ff1a192afe58e8739197a19a20d8c21f043206c2372ce0319711b565da86d50dca0b723fac11917051c1e3838bbc890b08047398c90808f3f742fd8485177900f6023803d06c1138643f8824829f053c3fa44df979a138455f84df177d101e3a6840717692ad66278bb291a7234c5de436b943a0daa547ce551cd5100e39c8c9c80fb2ee47878693198101b6036807d080508be461822e8c1f1f0c3074a85875616d456648e18596238253ac49910d5292650e8a0f8d1a1bea1a2c34516a927764bb855e93af177c64349af935e2f0248ecdfb176e379c48e49af8a9e0c5431644b588da152c25a8740897711b40bb84bb0e7d268e4d1899d910a17a20ffc1ff176915e62bc8bc28d1305ac0ef868893372aec55e8c4289d3193c274499791161b424c9c03f03c606d2056c0ad017606e24bcca2316f508d65da86a310fa08d244cc1cf0e492076170892b0d36207211ac625148608d44d745bf90fa1a8c13442e38b7e14ea0b7c16f11310b2616482e28a3f0b742f1851e92d3026c2da86de8e0f1c1c6388710928728246498a069243341c597491d92ea0caa313c5390c4d246625f8acc91b32edc25f802d009a15340f48a308c4f189c40684bf007e2362475c54b0a3904de09b809701cd02f6293854f0a41027e05e809f0d11231e33f8b5289f723a427d48bd98c60b7a45bc03f15f522ae5998bc0913b16bc1a682d7157e1292436c315116d217e0a6815110b32fac51f85f48c13025c68441fb8c120fa40fd82e08b5716ac0da48518ba217243b0860b0875210e620866d097d21065d98297008203a210ec315043a2ee241bc3ef161d08761908984842b067c29880391106085425f821b8a62077c3a542179faa1f4c63b4215843606c410b82151599086e10d821d15990ade2fa82b70e4520be5db819f00a625c23dfcb950dba232a3dec0d31409056e0ad8017195a16c457e47bb823232ca2bcc5d30af1089640c822510211dbe5da86dd148e18223aecfcb09823f3215cc14d0bc60ae23a3ca8517711d0e0298bb68e6b1a6c4eb89ce8e1f2ee444388df06962f4a352cb5910fa237a348cbbf16e623443a14689976e07645f681da8c4b2ed43518a4310fa1b7437c460f8f762fdc0f845e994922efa2ccc2dd118e1d1a2c0c193194d147e575895e8a1f16fc5b1450b8a6212644ce44ff8a8615345e644e992a212ca250cd1d0a3a152c39b44619fda347449c445185b611a460943ad977a0b3c3074381977211241798b7883232edc0c882a500a61afa17bcbc30b5e11844bc42cd9e9a3d8c3de875f0f9a33e43df414f859e053a15cc785113909be1d689dd159903b65028961141e034c21c80ec84cf28b431f8adf19a5097624c8d0084af177c2e984e90b7906ee5da85d7016a0a9406b811100d60b7a015c9050056241c12b8bb3145a2f0c47484670b6206ec4348adb122609745ca82f7040a167212ecbb310d2149c5e185b108ce1ba438784a1040608146568499059a2edc02789e683772ecc3678a2d1786119c12b88e909b608ac0dd8015076e08145138b950dd229ac4c989130962247448c851e83772ecc51686cf04562f0c2d8846704ae23a40dd8bb30d9e312c5e185b108ce09745e1850f113e2e540008cad128509765db8193162a2e542ce8203181106ee56d891309620bdc3748a6b07561c3c48e89190ee2142c1018cad09320b340278b0a8057253c4a68951176617bc5e188e90d9e28b45de88b103da06ec5ca8b870702099c15c84ff0e0e2d0c27b826f0c661894258875d04ba0b7408c86810bf22ffc144844b123a24642f486050ac62edc2a48473032616640998b21180e2d842c0802b14e909be5de88b1129a2ecc2f786cf12a206ec5c3838104ce1c1c2db84ff11d2253c15c8b951f722f0c516825709b608ac2288997096216742fc825d08e609ba312cbb30d121cd4144426f923a))) (q (q (ReplayFast.packedGroup 6 0x15240c983c4901314a44b242318fbe0aac4264213842608c440443c7878e2ec46fd845286930d245db4cbd884a1ff22dbc5b70b3532ce6658bab15a232661388bc899232ed46b989f50ce5270e4ba8cb889b3110426c89c2991f25d464f4c8d81320f3243acbb5054a21d220bcd0f0642279a179c47d08e60bcc3678bb3010e12644fe438197721b9c1c042f3882e0ebc23e8c9105e5105e23e81930ba611cc2a483270bd617b429882f3082e25b451f8550882f32446478c990642126418c831717ee326c058841719ea035c6464c9988e627f2648c53103260de4374843914322ecc149808700821844329849919221d2a179cbb905e62f5a648c0950d6d32365458415083e1ff2631cbc10a92340a356c3ab0ba632b43ac41d1946e21a40e846718d5a19c24f0cbc30ba616124efc73d13c2277c1704c418dd6063463c4c238baa08043ac4c2188a6327a60cc1190dd1300e44f8aa688f72f045e1847b0af20f141db8146882f05c426083fd05b510565db8a8b14ca105420b87fc97ef2e5406a4bdb97b62f0c23685d30b092f6e5e1820504062edc2368bc1093227f25e5ca3f1306273a5b0ca3f13062812364c6c916c12f267248c9e90530c8418a8bb9147e22623dbcabd0f6e20a21ebc3d707ca1372295ccad0df903465db80d10a562e544d7410382062ec46fd8c58956b2fdc65147758eea2ad25e3c90b14961ddc6348cb29347268c5df492194d22482587c161161d066e649819a96f33ccc5e54b379e662f6a3d4cf330f512cc67988bda890b2cc42424b2b96623c7a4c5c98b09092b8e4c58f1e87bb39a41ee4ad19cd23232550ce551cd90e561ca8e40952b0e54721400b872a002a185c30b1c81292e1858e4292170c2c0054685965638fa1e3c3c70d0919e61e386788207040c34248fb9a1a2eca42fc01514e900f601e8bb2908305e452540bd862a02f212ec25d178116665f5859882a706740a9424d849a2eda415cb79176d1f9e4858bc08b6716cc5e047e390be2ee23d0c86310811c0e5a48ad08dfb2f245e14465852a2a5215cc1510571063e0c784648b8f171c5da43e99786175c10483b70f41042e02d82ab02160fa230acb37176d0dbe30a8bb283fb1e845e1416f8d3a1f6c3f1415b83fa05ba007c00f02b50d4637e8bc081a303446fd839481a32f040688e731786318c72183510d6a21dc634882b0aad03461978bb70a562f0463b8efb17862e545508c7503262e0c5df80d11aea040c64c40d197862e546368aa117822ee464c83c70fce357c1d789f706de03445dc8a4711d22f0c3e580af177a18343b58adf1842234c3818c0281a32ee43ec886115422f0447d80d1178e18321b7c3af17862ee464c83c71abe21845508bc105060dbc23387cb11f52a866b9810319311c0e3ec864f0e062c1c343867f0f962ef456f888b111d23ee3e3887d10ae21f43e38c071772291c5e088e9176e0cbc0c98783078a152c57188fb0ac2227c3858a4a8fcf040c1e38d751abe288c2c7452b9542357c29587c710fa20dc36e88ca8a5739cc1e3867906163264631835110ee14ac6484665976a35d44da866486df2ef456f876b06de18fc431827d18321f9c61184b0983323b460c4c238d0e308a4afc8ed12fe257a550ce7317862a846548d75020619e41858c631c860d4435a8877105631a45e08556954332a46ba810319311b2e3658aa0980723fc259452b9bf62edc5da8d75136a300a1f7ce731bf60e547248c4107de0d4464c852a906f37ec1ca832f18c639cc1a88877106e324255ac777156932ce43b8350956b2ad41a8452b8a5621da63bcc771bf60e52649c1030cf132467218e3f0b4131de739853718822f045e182010aad31c63108a1d02322fac09f4c699c921ad45474c658616318e0058e430eed14ae7218e550a55313e5da8d75136a066a625c3951c6a002c72087769883392400587790eee1ad471a8e4098772d8c0da406b976a02ac035811088cb05c42324ad38cd633a2544cf0f1e321b5a481ca230d9e250a2b3c0130acd21c65dc84f7179e2bb4392420d841a2ee2355c09b0b6a080c54444ad83de0a4c0ae82df092a2b4a254c4a9095a17e22fbc5d116c513e658e87390d5619a205fc0bf0bed135e4b584f909ae152c2f443bf8a9a11341df47178a9a0efa228c8b508a1155605f84a483a721c43a44167976e15540ba8903054a01640e9415382a6059c240871698733d642e540e585a214c40724c19944618fc489485590aa31b442b4899913217d2609c46d0789301e3e3887d110d30163c3851897ef25d45db46d7980a1b5c65a4bed976a02ac035811494cb2edc5b1819315151d662da87a08a7732d461c8bf90eb110fe04d8a64853b10fc14e853a8f87345c3e18c9c97bb10dc6884bc596b632b2481cbb700b21554481473b96e62f122edc0930bb5173e456873b0825116e5e081931a3910ce2e7843309ed10a67dc8fbf13862e5422d4425885210945b145b3832616ca2c7ca470b1d2f4e5d9868709dd2de602c853e966f064c011801f003615240b64b25863212643068c3a954f1b3c592404b966e012a4d3cbb30d9e2a9a30ac9a70c29224e5de876311252dd6057860c9603362c6c48b1d16022ea22c6c58d0ae62b321a4c1d30691091e2948163048e02844f4400995de22045c68008842f2b5410b4b5b886e) (ReplayFast.packedGroup 6 0x2f445868f610afe14063d88f730ebe115423044cf8326152c7dc9019178614c46fd800b12ea001c21b8d5d0cf2380c65c8a950eee3dec21c858b1e921b3c4678c6919121dfc7ac85010a96001c4ba8dfb086e357433c8e031972064c2988fb9119e32247ac800b152a1ddc634877f20322f0c7bd858b1e92247c79387a70afe1ebc3af84cf17a22c347b08f7308aa1182280ca09122e3c9c3d3857f099e1ebc5e8875f161a251423044cf9ce621da1bfc4cf08c10c3e2808a09176a02d43578cf5097e04a407a42e988ce2e641bf407197820aac02d8071172a065425c8507078101be5dc8bb5089201ba038cbc3000e30a41878bc080df2fc4174891905be01bc0388b08861f2ef42d782ab00b6064c18784b910fa119602e8591176a16bc680825d0aae02c40338acd07b6043a13ccbc30ba611cc2cf4007978616d400381e303be20341e982d10ab1001e0038b951782064c5e18b83177e26bc5dc87990a62283c7398dfb0556218c02d84b903b612f42a6854302ee256c13c8b95119d09e643e8c891eb2119413c80450c7e1d2a232c58b1e9226bc7878bb90d2635d464989751c0632e45e387a70afe1ebc54a8c6910ee2ed47dc8bc103262f0c5c190191fda28d41e786df06a6103c4e68d5d1ef61d7c49c84551ee63d8458688bf14ba328c33984650261283e5e185b5141d29ce0e2849e94c712645f94a0f941e078c0ef880d07a60b442ac4a0f800e2e545e081930f322f0c5c18bbf135e2ee477d90191ce62e1c5c682ab00b612e40ed84bd02ee256c5078007172a233a507cfb9135e3c3c5dc8bc103262e0c7f6858b1e9225d46fd800b1c921ad443e887919121de46ba8f590a6e324c7018cb9152a31a443b898b17a215fc3d7891b161a3d847b983f112723dec22a491b977e3c9c62f891b16be2e124e6cbb50a62064c14e8a6318ea036c0678ae1167e02040de495b97862f041e5805d1a02020c2ab479997862f045de82d70b5e0f2c233805d061e019459a4195832a04ea003cbc30b6a001c3cc82d103c6077c2ac4125976a02ac0928443022122de24c85208fdf239c626851a8f33001c4068b548bb716f439f80ef17ad16ee16b85af07a5001e5e081930a62001c022813b0f3a1d2a2abc50d0932019402e44f189e22efa29fc64706f9143e1c986610f1913c63fc892b11862e1226dca69165d11a60c9853e86f7272c5c2400797822f0c003880d03c6077c5aa82d10b6a1562003c0071786064c155805b0a7e2ee42e184b90a9628c40bb8c8906f50fbe100855686f72ef423383c084f3288c36782ab00b6028426d86fb01b2037c38080fc800f2f0409d81950556016c298850f177e11a45e1837b08da119c13585b508ca342c3fe84b90a9a150c2dd82d904f2001c07a83cf01260fba003c1950d9e218c00384f10f3e2b7446987070fde21fc47285ff0df509e61358d0b0ffa065413c85db04720f3a2ddc53114521e041f7c23f047216ec306437b80b60aac09d86cf0a1e2efc2348fcb0a6206547ac886304d616d468587fd146214fc25c8bb91e1e15342a183ef05b20b5c165846506f60f3c050809b0126088c11f82390de222dc0de8acf0072054c16d43ef84d616d468587fd0a621b3c4318b5514521e0428980a1044608fc11c86f1116e06f45678a730072126459d83df0b090dee7dc85b50bf639cc0ca858b1e9237ec2ed80f5000e13c43cf8add1fda234c7bd8b452032199c1f7887d10fe35d462f8c930f4e380c2bf89c30f5e2a543af8c690f9a21dc4ea8fe51faa2b5422a8f731ec22c345e88efb144623a41bd44658bd611922edc7fd032a1e6413c84f1052a03d2234c531032a2ef416b8b55101a0f040b18d150bb608e423485bb807206f2287c1950556170c0f181df101a2d5443e82d1176a1ff42ac8baf089a110c2dd850e87970b5c2d783ca8b0f256c230411b976a02a408d858686b30b4425f835901960eea416cbb30fd220b416d40a78666029c1e245c1943a10e4135452b8a562f0a0e8c2d70b8105460a8815503a126964618cf7112e2692091c1231491256e7bd845491130e4458648838fbe1efa138c2711755085e7b087b11ee61d7c22a82168eb338d4659475187e2085a353cbb911922262289c09b1399140e1e98aaf079a2ecc050843910c61bc2012cb950642128c2398a1d0a26140c2868be90d9e250c64d8bf917222ee44b98c03004a2eda347c86319a915d65d284d8899b31a471a8c9489373c0c571440590c6283a1ffc2dd15d6233444440bd88ce02f21ddc3ff187e10121b7ca2305120dbc3198aeb0cfe0eea20fcb951409105e782868e85e7080c0a982de85e314a424d42eb88722832112cbc114f6313460241c1976a290c36e816d90fa2d9a06bce7310ed01b611286a7102100962a483ab0ba611cc20b8bb505e60094178895b099a01a42ba40258ba611cc01283ab0a92105c5da82f305d611f40c9853111061d2c01c82db0162035c0b64069832614c444140258756174c5c782f10eb2307c65683ab0ba601b403481930a9211cc20b8c49176a2fb42f685eb0156318402980250ea201ac20f841505460704305874a97f311f45db4be98d9e281c5ca851c8d771aec1c88bb8976333ac5a487a896f32c345bc8b4997f23c6256ecbbd0ed62d2456e88d292cb05943b58bbd0b5e2fa2426cbc108e6)) (q (ReplayFast.packedGroup 6 0x6a44ce81dd024d06965de8fb9169a17ec0d283170d9e2f0c5da8a1d10c6016c2258443141a09442848481124204640c389a714922b846644251978628743e48119030e269c4288326834b06ec72486b50e3228ac2108ca318b216d46568de7167e06940d4876b012612441284047935e2ee41b58f591ef6064c5c18fcb177e3bec00589751aea324c7018cb9152a1ddc29b8f0f1fda2ed4298868d10c60d741ad8bf30a4a340447382d908da011c5de8fb9169a06040888de70e9631640f181df03c21adc6518a2b07460bfc2d087a710ee2f444068ceb089e3c641aa8bb90896110c39288c305c22ac442881dc86ab06ec655431f95c203f217ec87d0195088e0e5822285f30e5c1b042bf86320c5c5ca89af1772064c5e18b83177e0aac02d84b903b612f42848177057e24bc17c8b95144d0be65de8605064d0afe155805b0326076c0bb8b9517862e0c5df89af177212f400386cf109614c4431868d00d62874506897312ee0afc5ca8a26857f2ef45a684db0e960b743b5864d09e21fc2111c1c5080904465de8b4d0ed62a7c46985ff0f661012065cbc301960c845da853110c6001c346806b0d9e0aac02d81110a62218c003868d00d6032c190835b06ba03e45da83550342064c50e86cf0896110c2268449022e282c5dc8977023224b448b8207177e01bc0f181df03ca07841d283a705fa0afc68082230bd61d8215fcbbd169a222c3b186570fe1044608881df00e21ada088c193000e0aac02d8469177201bc374407181562b0c0388110856b0c8410342239a022d942f582f914661d32037c9770a62218c346806b0d9e01ba103c5491725032e0038bc3143a2ed43678c9b0a62218c346806b00b603544a1820703c6077c0dd81090ffa1adc303831706322ee44978937019614c423382d306c2040461640cb977a077c0f18a1d1286326c298880d05a20d641b080b101960b6c3a682fb0c0a2ba45608966840f1b3c0038193143a281c251853110c61a34035806e824f061c29f4109976a0aac0558ac30d5e01c60938c8480df25cc2ee874a80d70104022899c800f001c1d58bc280c70eac5e1400780e2305400382ab00b601bc111832111de23a45e08bb9049a05dc1a78bbf00d6018c5ca884b173a16cc2368bbd165e2bfc1ff406380b60c844748bc1069e2efc5dc854f06220aac126817711de10e45e18273177a1c0c031888110f61c344638981111627244e089cb0e7e2ae440a830280c72ef402d832111d22f041a78bbf1772153c47784390d9e0aac4318bb501ba11240a4820d00c60c7c1fd82ff02222214093813b0e5e1a3c1b788f911ee222c121871080d7016c60a832111d22f041a78bb90a9e0c4408481e103ca2f0c43e82ab1782016c4748bb9049a05dc4778321176a081c224846d00c617cc035852f0ec109ce5e0846704e5081e5dc8bc106420aac02d8bb50caa11243308063063e2bdc03585df0e7e1cdc15a82bf040d0d3e1ba8b18846718cc115422380e2001c21c86cf085e10d45e081e103ca2f0c3b0834f172a088a037cbc1000e10d4217807103c207940378b9517861d84111406f800e10dc21a8c29085e01c440681df03c610e4367886317860d3c0d0806f0bda169409d89190a061e7405081c5095e0df4380864680df218c3678007087201c42178435069e0c845e185311852077c155805b10fa01bc3678007087201c42178435069e21f45da835517862e7423981e103ca1d842c88bbd08da0c8440681df03c624b42f4862d0a9a169426f8233123101be5dc806f088e1692111cbc303be078c155887d176a088c1df85a484472464111859a86ab03bc4938bd6869f07840f28bc30ec2077c0f182ab1412112c1a785ed189a169448c822309b90d3e0f081e517861d840ef81e30e2e169448c82230b350c3e0e2853e81c33c9c78789ee80e301c45e040dd81ba03820a4c1cb19dd01c6038805b055611a45dc81930b862efc25c854b146205dc00384390d9e0d5c1aa8437061e2e5428383c1029204ec0c6888b0cfe13bc3a5430f9bf625d400384371aba19e47018cb9152a3dec21a807106aa0d5c1a7833900b60aac2348bb90d26064c2e184b90a8615342a58a3102ee3c3c2c58f490d9e0dec7398bc3203234047dc830f1eb2233c6348bc710fa21dc3d38bb51aea15fc3d7875f08c211547b98f61161a22fc52e8ca30ce616d43a581310c7e103c281437b977a34045e1430f977e23441bd8978829317bc5df8a6b0e0624bc5638562810711b45f94071978201c402d82ab01062e540ca85c3177e17ec0ed81771f9612e40a4854b1bf6002c4ba8007086e357433c8e0319722a543bb8f7b086a30a477d84390b163d2436784690a62150c2838bb91e1e3fb45e190191ce614dc26786cf0556016c35f85d7061e249c4058b84899f31a443e8c8910ee2ed46ba8f5913162f442bf87af08ca3c9c5868f611ee6115422b84d90f9a15f44ea8c391fca32d47ea8f1915aa3c0c7dc8a5d0cf2380c65c8ca30ce604b46164465922e247c5044083978201c46fd800b12ea001c21b8d5d0cf2380c65c8a950eee3dec77d858b1e920aac02d819308d228c429884b90b862ee478781770a96133c155805b032612e45188bc300ba020c43e8464899f3ee45e19019099e2e345c38e730a6e233c6348879191221dc48d8f591316) (ReplayFast.packedGroup 6 0x5ac2da806903421bec10d8ace810331145df8959187a0b8407788d10bbe0c042008069097d00965da83ab177a119c293805d1a02188c1e2834d0102155c01283cb054610bc21a84fe83a71a744374169874a0c3c5e0831f06aa0d9c0c6837b10c61f1c3678853171a2e1c1cb8bbd0756064c5df89650f0605a40c68bbf124a153c0848c13157622142ff892b0d0e18a44378a7d0d2e089c16e867d13ee1bec181878f03a505a61df85b507f611b419385970bbe237c1d3816905de2efc17088c30e4a25544ab8cfb0422080c24c83a287f719fc0b48bbd0f8e1b3c5df8863188a24ac1b6886f168a1a7434b8211072630f41708a0d0cb631cc50b853d0f6e22e445943bf92ca2e1c5c683ab0f8e1b3c5df886311160b746228001119224ac2da89590bd2268c34386290bfe29f433e89f7164631d40438cad167d0e9e411869710dd0e961878bc1063e0d541b3837b10c61f1c3678853171a2e1c1cb8bbd177e0c8449388f1140227e41d1808312b217a434388870bfe05ac37d43a38d9e227c33d808312b10e5e1d584671a020c5c18c8a2686f70d546fd8bc103260c7c7bd854b078a119c23f8e731fda152c681862d06320dd67a489231e4e24f47878efb0d6a392400587790a6e1e9c2bf90191f72162c16d8a5f195a024c542840d08220f9c0f88f590f5e1d7c49c84551ee63d84070887718d22a5465c8e030cf2324c6ae83351ae50dbe16d8a5f0ace024c1f28a8486cf0c3c43187c710a90d7618787c710c621521adc92d11e23034644435988ce02f45cf88eb11310d5e2258bb5054a01c21aacbc107dd0d3e63a8b74868f28942ff432d8bbe16da18fc68917710c3e3e38006832b065447d43098c520b8217eccb5166d09d65a289de832b09d40ca40e1924624f407042f98ef62f3a169c43701220f2a0d4c1cb03521cbc05081f6859b22fc44442bf9e0604ea158cf25073a2eb419185a516ed0a7616b85af0b762ddc65e40ff85ae16ec5f2832d16ee03fa128cca3199508ce15e8bce83b71dcc64441bb8c9e2ed463a81a9839629ca0d2c54f0c5906860208cb0832b2adc55c85ff0c5e1c0a0acc1590b761fac25f416b830e0c3a09dcb2b16f104a65de8adf0ed61b2c2ee812791162294388410f8cfe222a033cf49059901966808339079500965e083ab0b5e164402e825d00ce01940128acc82132f0449e89350a9e33fc2f440fd901620145c240cb900e20045c2407190ea17b42f58bb5075608ec207840b03d212e40ed84ff02d604a40dd4063927a24d42f44047978211cc28a402587b60f9408740078d9e0aac431805b000e28740238025064223bc47488ed17822ee40c9834f177e2f0c1398bbd169a22c403887010e1210141b388f90295009643e8063176a00945e0819317862e1c5c68b95008e1b3c0038a1d04461a34155886300b6032c22589ff0212049c01280cb000e27fc5e0819317862e5402387e71772247c07e4127977a049c4dd83930562271432e8a5510f2198c49b891f125e099c0918bbf0ad6029c2f4407197722ed422480710e8d029e041846d014d048e2e989b681fb2f040c98bc300de119c07e8267014d03f65e184670221032e0128bc3172a011c3678007143a0aac02d8123008e00945e18b951782064c3f3852908be2efc03780070556016c09d8bb50c66131406580fd019e2f045e184671066097209dcbb917822f0c233884b0fea1f240884123977a049c5068bc310962e5408c884d0245049e5da8bc103260b9c31984c50a62032c68e80fd177e036c06787b50c1a0dcc28b41238f922efa088c333190100960038a1d0d9e00941d78a06804b001c36780250e1a0352012cbc3004a2f02037cbc108ce2652012c53110c6001c346806b143a1b3c5da8195008e1a245dc8025008e1b3c0038689177214c450e8c9b032a088c34682ab10c6016c23384a30dd228244b9810900de0ccc18b83190222143409d84b9031a1ff43dd800504860db45a68c808223147441d8c03009d01be003868917721ba44b98467008e1b3c34a819500b6098c2ee806f03c6077c3fe81bb022100965de846504ce048c5c18025040d048e003871910fe21e44318b4d0d1a06543a58bbf008e1c1450e86cf1936088c02d84a3141204244978a39126e1ff42b580050bd20db4170888b063608ca088c2d3009d011e02383ab178503e61d78a0c808f21f402340dd98ba07f2023cbc11786064c43180070d1a016c155804701ba26740c386cf143a088c1c9865b068e0df43d5879d01f204ec5ca8b83177e044402d82ab000e1b3c50e822310c6011c06e868d133a061c1c9865b068e0df43ce813b172a340418b83190a5504465de8733169a1fc2023c047178103e60c387b30a7d032e50e86cf10c6048c4d3404790fa0bf45ca819317862e0c5df8b87171a14c443180070d1a01ac3678a1d04460aac02d8bb5008e0c840d08b9d01f20d6c680839308da11fc24082d90cb604441a3874b06fa077c4d38495063d011e0658b9503262f0c5c18fcb177e3bec6fd800b12ea35d46498e0319722a543bb8e73135e3c3c5dc90191fda212c5c38b8d10c6001c346806b143a1b3c155805b1ef60dac023831706320afc0f181df03ca07840d281e103ca2f0c298819300d60aac02d84670c4614742a68127024a1ff416982f8824f168c5e68309053a))))) (q (q (q (ReplayFast.packedGroup 6 0x1145ca8852808b002c18f88e906aa1f1c5df830f1782064c1ab806d0ca2316c327804508da222c34e886f0c6a24ac46181bb07890116022831f00da193c1ab8bbf06aa301c442800b0f8e316c1878bc103260eac08480d916b225641ae8561119202dc385869d113e01a44d240d98a9618b418c8a5e808b0d5418f806d00162efc3e3864f06ae301c4428045061e2f040c983ab0bbe237c1a58c87187a230c57d85cf0a960364246856912220ccc281406d86ae218c005831f14460eac5df806d08da03d406f832681eb072c31d864d021e1bea06fc355177e1f1c18785df11be2efc1ab806d192e29a4187800b07560c7c1aa88630f8e288c041833310ae06341c985930f161e2431f82f50b6a252c46185cf0a0501b6187800b063e218c3e38357008a2ed45e0819311d2288c03680df0396073c31d81490df610dc0208c750a62028421d80f50c1a0cd42b9858d146a102c20782d90666244c28c8adf168503d6298843b0cfe010421b81930756218c2cf83c517e6150c2a68333135203d442b82910ed60cc444f40df80da0c3c5df800b063e0d541ab8bc11446037c5e0806d0a9618b418c8a5e81bf311406f8b731eb20c3c00583550f8e2efc7f6831f10c60d5c02289751aea324c7dc901914463dec349858b1e921a247878e7310ae37ec7018cb914962f1c63487a710ee15fc3d7875f127211547b98f61161a22fc52e8ca318b2379c3c88ca505e9037e3e38bbf188a0eac46f82f514be08542a2406d976a2f040058a2310c6037c23f84810af601b40e5863b02921bec5708c75036501b65e080df090211fc1aa8bbf0f8e0c3c2ef800b063e218c1ab8bb500b60864187835500160eac43187c71782037c24085690326016c2a58857031a0e4c32f85e10bbe18b4199833909320f4c177880d07ce26240364219988a30f4495868710de08841448ae10fca0dba0d9c0a10c01037e2e8800b0756218c5da8bc10326288c02d80df039618ec0a486fb0a6210dc21d83c517e6150c19989a907b60f9407a82a31585037e1aa8bbf0f8e0c3c2ef88df00160eac18f886306ae2f040c98a2301b2311461e82f512561a1c43785b50442165c1448219043e2a6a06cc54b078901161aa87c71782064c00583ab177e119c02285910a52177c47585f10d4901161ab830f06aa1f1c5e0819300160c7c51183ab177e218c233852911d601742c885df11be03640228c9714f229dc03780df1296230c2e78226808b2efc3e388df10c6311417a8c3d12561a1c43781b30442011437d435797822ef423383c086ab002c5e08193063e016c4748355172a2b6c535853506ad0d561d588ce865b14243eb424d80b605dc126431f8f8e1b3c1878863063e2e54429431f935e2ee2184c2e1190e0cb40c04303911e2bec4eb85b685eb24ac170886f0d0e08845834227867216ea108c53b1e99074e70189c283532efc5b981a907fd06ee2a5854f0e4906a63b985bc834b24ac4c341a1970e2e3451186cf158d05ae02d81e70bb105a64ba8ca281bf24ac1844081896a1462012c1a51781002e5e18bc10d9e0c3c431800b004a2e5462688dd10a606343e781190dd2028c5dc40258d9e002c50e82230d1a2f045df8863004a2ee406f8a47148a24bc51c893702d206340408bc11a020c5c18c852a81032ef45a6816b177a1c645df81ed169a1b3c50e8223031a0e4c2c9878b0f8e1a3443186e9170e02040b0867b0f120b843b588af0fe2234c56c882482d30c3c43187c710a9037e0058bc1004a2ee43678a1d04461a345df886301be06340b48a1d0d9e119c6808b9f062e0c6407c8a2682d32ef45a681a1177e2ef40f68b4d064224b4493816912ee19ec0418958834328340b5c9770232222c121848f06d905a6496818d177e2fac606888b04860bd206fc30f10c61f1c42a40818d9e2efc431888b113e30340b585630bfe2922012c54f062a18b2005c30f00162e54218400b97820d540c986b51c920c7c7a48f7b1df6162c6fd800b0ef2020432789630a6235d46498e031386292c634877f004a28fc49d8f591e1e1e9c2bf87af203203647dc875f08c211547b98f61161a2f447398876804b05a41aa86b51c920d9c6fd800b0ef23bec18f80810c9e35d46498e031386292c634877f178214c44b1858b10c6064c7a486cf1ef6016c80c802501b23ee47398877131615fc06f82ef0cfe2bfc0dd8f590c1a1ebc436875f1e1e0dfa06fcbbf0bf63fb43278d75192637ec70189c314960734707896300161de477d8fcb01be379c3448c591e1e328c21088d106b6226206fc783113e2fac353854f062a301206cc1c507561b3c43185af05ae16440d48503086e0f6c1f283cb01b2037c08a416986aa37ec18f8081178214c40c98f7b0a9624dc49988db1a063fb41ac8317063239cc1ba408186aa1ad47248dfb00161de42c583ab17820c7c7a48f7b1df640647f68081148e28fc48f893b1aea3d647938f0f1926380c4e18a4b18d21dfc3d3857f0f5e05a42338d01062e0c6451341699f721d7c49c84551ee63d845868bd11ce621da040c37b06ce06341aa87c717821b3c5df830f10c6214c5c68b87072e2ef41d281690d12020412d888b0f121e2c2c983930c56074a040c169061e2f0418f835506f6218c3e386cf072e2ef41d58193177e3114495886f016e020434388870442) (q (ReplayFast.packedGroup 6 0xd6e7878bb9117e0cb21acc87d0da90ca6792801906522f621abcbf517690d567828f190dad0d2e6728b6e866701042d543319cbe20c472e4185804600845d6417d82f605f435d41838306061435d40198032006c5d6432d961a339415f431f961a0c0a184c0b31785035e0488498816702cc10080d686073ee47ac858b199d0bd67dc8f590b163d8428040d7935e035a132c62103da0b7206bc2651772194432780b301ae2f040c9804681af2f042988bbf1772064c17a85b90fc2239c04180d685eb2ecc5e08531008206c2150c4670b2223ac2ef86a48537162c7ac8bc10a6240647a48b0d1ec23dcc22a845708c21f840374215978231d410a42758406121c5e2426788262b32132cbc1176602cc5da8c7504332f041018205042b183453141cd96c616943fe809708560f3a0e1ca210e0506ce09a897d10cd04de09b8bb281c311cc28540d7988a24ac43e87c7180e21bc4ac869d0e5502ce10a80b30c9e26bc5dc40b3842a26bc5dc864d01c208640f68bb301a205ec0be86bb1e1e1e9c5e0853108b62ed40e68e0f039606cc0598bc10a62064c5d98bb518ea0104177860d17e60f1424c829303862c92059c2dd0f921dcc0598b73147e32241ad8aef15da25b413285f91572286c25440b381ae3bec5d98bb51ce6357c33c8c4f1aea270c5258dfb18a2328c2d0887717a22f04298845b032631d405980e084332efc5e0853108b50856070821901ae00945dc81ed1e1e3fb45e08bb301a23bec6af86790f8e085480c8fcb04ce1b7432881930c4221f46fd82dd05f61d8c3e487730b72379c1978975008214c42298a4b1946168413a870b18ea122c14d80870c190a6e3a985950bbe274a13acd730536119c2418fb912560a244238e7310ee262c5e88275130e3d6213ace730a622ecc02089751bce21f43e385fb1df6357c429829f10ce29b40f38ca50e5a28ac2048ceb1e063c6413a429b9782064c62e859c85132d341b6874b0d16079c65282e084eb3dec227402597820c54012426797662ed45e08c75043e2f040c98531008231d45f983c5062e021c1498b2503860b6a132c18d181a222c2ed421f8c1a1204067808f0bf9070e0e18ae481672f045d98f7b136a357c0c6889f05ba379c17d840909163c0c5d88f19043e1d4c23f860d15c202ca130c7c710c21dac42a824f8fee1fc210fcde720323fb45e08e4919c214ec59b8ccd08ce0f142ce8493009d08665df82159782064c02341cf994637ec339416d82da2ed2070c0e1135e2ee43278bf5176905a6468882881c303845e083ee81c308643e380d71782064c02389af1e1e2ee42988bb312ea05a47a480d11df6357c33c8c070ca2316c43e88851bf640647018cb9149631a40e78f590756162c02e8fb91ef6085410f89231e4e1e9c2bf87af0ebe161c7b98f6101c239cc43b421f8632301c5dc821f08da16d42ce421f987a177c52f42158a62064c0418a8311ce085210ccbf51769085616c8c450611073e43e8bb907da1f1c5e088d116e61a8c5a98c870e76276c1508081064208744a08b87043d0206040846a838b0a6c39d416997822efc0c9804681af2f0406b85d70a89035e10c82151abe19e44858bb31c921ad43bc826104ca099c0e581cf039a07143278d8b1c1e37ec6ba8c4f18a232e4525816918d2394406b841b14321a4c35a8e491abe23a480c8cd315be3dec6f38fed135e064c3548f0f1ce60ef43ab87a7117e3c145448ceb16623334233824f1a01099e10a821904c22efc1d5805d04ce2fd45da426783da301c3288621110a0b74445889284cb0984089821884c326bc5dc421987de09842a78bb904322ecc3278bb50756099c23f84810659086613082150756153c5dc854b0f8e2efc5d9805d04ca11b423f84810a1231143eb8bb5180e21f410c8c83061109962da859c84c309845d9805b032609943278bb5066a0f1423f84810c1a2b843f2426584ca119c240847f08da0eac0c98261042a2ecc13a87c7177e2ecc603887d04322214641848d0612230c4a585cf086e12641998cfc84eb2ed419a84990fad099e2da859c82773fb44ba8e491e923384782813b00ce26bc544426583260f12130c9af1771089e44687030ad5088e13a84f6844309841328348843f2bb467d4219980e1f1c43e8302842b2f040c980468367216c43c881f0e9105263708b6082231ca437c410980b6152c1a440df81be002a07ac00b01bf2f04022c193008d002e367830f00162e5465d400b97862efc08480df180e0524328800b008a28b41118c710222002c0a488e90212037c328804518e228b462d83b9177e301c18787c71782064c111868d10c6119c07a852911d6179438781850eb6190c1b64111977a221408740df829204243e3800b008a28b4111868d177e0c3c4318111177a2d340f680df0306208c1b6886f0ec61a5c668885681bf01140888bbd169a2efc00587b50f8e28b4111830f10c6215c0c6850f01bd044602281091782064c233800b00de14a428e81b317820c3c3e3819300de119c005814911d201144318857031a1e0c3fa891f04ce04420d9c333009d05264d78bb8821f2ef4534889282132f0c5e083ee81eb1f9c5e140df977a037c534878881bf2ef40c68393110a164c36c878b0ec61e2206ccbe11fa901165e186cf008901b602d817703ad01163e3830f10c6) (ReplayFast.packedGroup 6 0x2ef42dc87c715823064367901919522f040c9843110fe330c5538f7b00a63fb41d58d5d1bf6218c2da879d0de223941f78f491aea2ed42c58e730cf2242c701891514961ddc77d85371f723c3c7ac8c6910ee262c5e8857f0f5e1d7c7398679149631a443b8f490b162ef42fd876b1f722ee45e08f5912ea1e7c06c8ce317b62c6c28140d99f96085c3e68a5d13aa073c7f28b0101b103fe5de876b06f2282413e8a3915ba01ae3e082c311650196367838f113e23cc57a4053977a0dec5dc8bb30d9e13bc43981c30cfe17bc2ff87c7025100ae5d98431055632a45da86cf1782064c00d8aa705ae149c1bd8bb9005616bc23383ab0f3a140c03580650f96157423883e900a617ac286825907b223640c88b3a80cb2f0423385af00ca149c16b8bb30d9e064c6548bb508620aac1bd8bb90756006c0158aa70f3a140c035880d081e102c4ba90191aba19e46fd8e03122a3bec78788631eb2043c21c81f7104e028424f81230a9a150c16b85270b5e119c2f5850d09fe04bc3f680ff035e06b42aa82ba8247086402e410f8b1600ac7a48e731aba19e44858a4b0eee14dc6348877131615fc3d78bd1176610c41558ca9176a0b5c3678aa70f3a140c3378fcb081a10446ba8fed1ef6218c1bc86f1045619fc5d48c03161a23241418f611ee6115422b84d90afa172c65a8f191e0629740e7873903a2135c2ac40b5954e1e0c60c40a78cd235d4339406b8cda210c25f896b094901965e0837b1772006c01585af08ce2ecc1d584ef11d22a1c2f780a10a4e0b5c1e58339176613bc33f8bb911d2288c5e986cf154e10c46018193040e089418788c90506152c24485e909622b2c032849c80572ecc3678a1d0d1a0544374897712e60e3a00dcd5d0cf237ec7018915149625d46f384531946168448587771ce621dc20d801b1df6262c1bd8f0f17a22f045d98f590b1600ac5ca812d1e062ec478c87af014e2ef47dc85fb00d63ee42c58f591aba19e47018915149625d42298ca30b42242c3bb887708362f0409681930a6234747e58fed20323d247bd821680d717ec5e08193172a14c468e8fcb1fda40645dc88631eb21a3438c806b0e96077c5158f7b089d029e1d585310326119c16b82e91a0201741e28f7b009e0a6c7928329064a16ea015cbb308620aac6548bb50b163d646ae86791bf6380c48a8a4b12ea379c2298ca30b42242c3bb8e7310ee106c00d8efb1316029c7a4857f0f5e00ac5de85fb1f720eac1bd8f0f17a22f04298819317721b3c80c80b51e060cb478c8f611ee60fc47f68f7b05ea115410b85ed15aa3f2c21485490ba6081c15a81230c2a338c2be8c9b0e9a172c21c875d196a0ac454540a79782006c0158bb3143a218c367868d03ba01ac5de8b4d134e14c40c98b1503160df4324878d0f12096c121848f051100ae2c58f5906f62ee47398d5d0cf237ec7018915149625d46f384531946168443b8f0f00363bec5e8802b1e922f0405a832d1ec23dcc48587770836262c2bf87af1ef6115422b8f031e3240647f6853103262ecc6548431176a35d405382b51f9613642be85cb07de0d72053cbc11aba379c7878f031e32162c7ac8bb90cf237ec7018915149625d42298ca30b4221dc5e88f49065a3d847b9845512161ddc20d898b0afe1ebc22b80a717661b3c64d85af07562f040c9843903ee16ec11c8626814f0aac6ba8bb5203225d46fd8f5900a6048c1ae8fcb0ae900ae16b85af07562f04298837b17722ecc431868d00d61ba44cc8bb3143a218c367868d03ba269c5e0846706f62ee43e38b150316331412187f105e206c44118b0f03f9006e1bd8d5d0cf237ec7018915149625d46f384531946168448587771ce621dc20d8bc103262ecc7ac858b00562e5480c8fed014e2e541d58bc10326119c2d785290f9601bc28e82d7067a0ce402783d307962f642ab801b02b1029e5de8fb90bf606840968b831f96052c5de8bb31446218c34689a71162043c48886cd014e1c1a0a5cf491ef6085a015c37b177223a45d981951766288c1bd8bb911d21b3c64d8bc11aba37ec6f3845312ea19e47018915194602d40158bbd0bf63ee480c858b1496168448587771ce621dc20d8f5908620aac0918fcb04762ef44748bb3144613144d38b4d116207b448884a3029508ee7a48fed1ef6085a0cac535176904b61f78a5c816b39cc1f78a5c80cb06545d9402b86f62ee44748bb30a6a0b5c2d78bc108ce40641d5858b06f63c3c6ae86791bf6380c48a8a4b12ea379c2298ca30b42242c3bb8e7310ee106c5dc86930f4e23a45d98a2303261b3c4318f59176a35d464d8b1508620aac0918fcb1fda3dec543806508ce2ecc51186cf10c61a3401586cd132226640ee824306da263417840659e9215fc3d780531c9229741ad8f611ee6115422b84d90afa172c1aa8ce10e72074403284eb09da1562032c0b5115601941e288330aad02d62f685eb0259014e15588051016014a038c77b182d014e2eb8bb5016a2e9c07783ab0476203409181930b5e15743e582590bd601c454588d900a6152c0af8839170a0eb2091c3ab175e048a1bdc68917850dd651d8a1514110d9e7ac87dd06ce3d821b7cf590f5e162a1b3cb3116922cda10bc48506b615fc10b43338b6a0cca071c041086e038a1aece491e1e2ee41aa8cb516023382199c2930665))) (q (q (ReplayFast.packedGroup 6 0x175c23384e2817b04b45e0852717862efc3e38159032602f41d582a082b3006c5e18bc1025a2ed463a8d01062e14aa096c01b14b22f0c2d782d7003610dc1d58bc100562efc3e38b95158204bc5da8c750a4e119c096834d0136021c1208a8118fa12641ef8b3a82972f045dc8b40825f1f1c0974053977a2b7c3b58bb90f8e21f43df8c07148e0fb4474803501ea12cc4518951129e12c44478053168a305a097c87d0f7d04b65a08bb90b7234143dd402b97862f040c9802b0a62043c23985d3003604b436e812915360eac120412d97822f0c01581930036174c2398bb518ea14c45e18ca70986122c120410f972a347207fcd751bf6316206acbbd17b61eb403e40a780b6134203ec8fd12021c1a035c95312a2335c46b402b978600ac5e081930a620eac199801a806b2e1c0e1402b9782064c5e1801b01fe029c01582d9006a029c00d8bc1032604ba01ac62d17ce0ebc035402b814e01f400d8bbf0056043c0968bc3177a03fc07a8bb901aa0c845ce88f301062ef45e0847f170e2e3452386dd169a21f413287630e8a07fc01a8839043d035600d8bc103262efc015810f0a6204b45e18bbd01fe03d45dc8a47096603545e08193003604bc05340d591ce17d44618bc1177e291c36e819301ea14c443e80d4825f14c462e84c307d21262053c01b1782064c5df802b021e14c40968bc3177a03fc07a8bb9148e1b7443e80a705b222bc02785190642035425940a78056188443e807d170e2e3400d8bc103262efc0878531025a2f0c5de80ff01ea2ee452386dd169a04bc1908beb01061d8c3a280a703fd04be015887d0f8e01f45c38b8d025a2ee45238bc31782064c5df810f177a03fc07a8531025e11b428e88eb11c618ac54c8a9d103104be5df802b025a2ee45238bc31782064c0878bbd01fe03d4259801b0a6201045a6812f06360a1a097c12d177200ac5df8a4717862f040c9810f177a03fc07a84b3169a060443e801b0a621b7405381fa81ab0104053874b03f6079c652407d8056043c5de8bbf025a2ee452386dd01aa23cc5e08193003614c407f83210c5a40645e180f5025e3bec7f68f7b00fa0fba097cbbd1772291c0208b4d116223a425989050636234a07fc12d17722f0400d810f0056064c80c8bc3172a31340938f7b1a1e3bec7f6832111e62d1c03e80ff075501f66f38a57177a2efc5dc81ed0fa20cbc5258a470dba2d344ba801b1ce6301c634804f10fa18841f68ca904ca21dc16c88531116357c3b188651bf6114c3a28ca306e2297403e412d8d122f0a07ac0f5061104a63e3887d053d049e5ca88e91a1d043e517801a820703d418440dd815e10dc24c88e105b500ae015801b176a2f040c98bc30a62029e04384c3042901f6781810e80d731742a9402b80fa162c7a48bbf00d62ef42fd8fb91ef6379c52b890b1aea040c52587771f962f044ba90191ce63d6401585a110ee106c05380dd0d122f0a06ecfed042d029e5e18e7307de297203ec0a700362ed45e0807d18ea3bec0358f7b1bce295c6ba81031496064c4ba90191ce600ac2d0887701ba3c0c7f6810e81bb14c45e180dd0986122a087c0d113163c3c5e88bb11e322ee45e0853100822efc5de85fb1f723f2c0c9836f0ebe1f344ea8fe51faa2b5422a8367196a3c94793818302fa06143e281b30511029e3448bc280fb2efc0358bbd0bf63ee45e18bc1189a2e5435a8f7b1bce295c6ba81031496006c5da89b51f96064c4ba90191ce601f43448bc280fb2ee478781ed0d263fb405386cf158a357c17d8dfb106e1a1420486650f4e168432088bf00fa31d4782848b19c203fc72440a7977a2efc5dc8fed11d21a4c7878bc3172a070c2fd8fb9189a1f1c7bd8de714ae242c6ba810314961ddc7e590191ce6330c0158bf70756168451c8a4510ee15ac20d8dfb0f4e037445f807d1e0a029c72480ff98ba199a053ce730a6201046ba8de7177a22c45a687c7176a26d46708d5f10c61a3465d8ca706362acc3f88ad709c101f65dc869300fa029a06ecde71aea00ac5e18e7314ba02142eb80dc814f3d646758b3106ce3d8422a87b90ea101ae517801a8057040c6518dfb18b1006e5e1801b17822efc23a847313fa0c64356401b978639cc1bd8dfb003600ac0358bbd17662e5407a8fed1aba19e44858e03122a292c3bb8bc10b723dec05380a10d1a1a1c33f810f1df614dc09140a78756162c5de85fb1f7240646ae86791216292c3bb8f0f17722ecc36788631ce63d6427785b51df609e429b8fcb01fe3d241f781271e920eac13c8fcb1aba19e44858a4b0eee14dc2c58fb920323c3c5d98f5907de31a443b898b17a2085c2bf8a5d06062c3400c8183030a1564307830119461864053412798d2362c2578877087217044c58bd1042e342c2bf8a5d03e20c0c6518b0d0ce62ea46038d7482473d241d590191e1e2ee42da83ef150a09e4634841110ee2ea44c58bd10afe0c7a087cbbd0ed62ecc3678adf0572068409382dc81ff2ef42dc87c70ed62ecc3678863143a269c5a681ed0f2a05443f882dd0e661d3c3cd826081b30b7444f8af480d72e545e08d0106320c5c29540538ee21eda015c37b1772006c0158bbd0ed62ecc1d586cf0f8e330c218887f0b722b0402980a10cfe300c5f5888b01fe10e450b8a250b6a29fc035405397660dec5dc801b0056) (ReplayFast.packedGroup 6 0x2e0c5df406797862e540474065977228fc4748af8800f2f045e186890f8e02d40338bbf032614c40878bb9003611cc05e8149147e02cc06086cf1976258408b800712fe019404840c181662fd205ac067177e064c5c140b397861a245e18bb9176a1b7400d8a4300ce2efc2a484730326010429880bd021e0eac4a18d0f140a10e40ac8625016604a466c86510dda264c0da813715d60c243fe86b701ca0bec2f685eb084a035c1e840b380362ed45218159025e023e06f80b280cf2f0c344806680ff10ac1364067816a023c033807f0182024630181930a9214c45e18b93021e185402087e917860eac18b87c7086e126457080910f422f0c0488853055619b419a856f1231030600d8bc300ce2ee423980bd0a62064c0878a3f176a2614060801b176a2f0c03383ab0f9e25745e18c2281832bac3288158817b0c844fe407f9786064c5c14067811e02d400d8bb911a240645e185fb1f9602f40c0806700fe2ee45f58aff17e901fe091807f18ea14c402081930fd2037203fcfed0c063c3c77d8e73065e25d46f38b9501fe328c52e8f031e323d2452b8a4b0b4221dc15f8c77131615fc2f585ed086e064c29880410522006c7bd83ab128606447a684591f721fb414e82d30a1a1264545807f036d019e00d8bc3177202d404780bd030231d44da832f1bf61f1c7e585310326234451f8f0f203217ec7bd8103018205f447185f5056e1c8c2408467069e183428c8aef090e3ee40488e73026a019c6ba86dd10fa062c5c3885280cf3d2477d8c771bce295c5258c6910ee262c2bf8fed0a62064c4ba8c5919462974781813b057e3c646af8067196a3c940c2832318ba038a0c8c7c719862ee41ab8cb5197628947928f27165a21fc18388f482472e5421b85310082064c00d8bb9147e1b740918129130a264c0da865315d6025c32880e50ffa1c8c1cc836083172dcc3e3887d0d46301c2df82a719f5060621b85310082064c00d8a3f176a056431286dd0ca2002c0598aeb172a0874094813711a905f60c9801b1772234451f8bc3020603040a5c8eb0be902f6298819300362ee44688bc305f61f3c53480bd02fa31d406e895d16e61dcc644873f0a962bbc3f7832102960d5a0beca690f9e006c5da8b730ee6070443e86d10349052e3678b0511ca250a05eca690f9e14c40c9801b1772234451f8bc3171a2e545c3810316e61dcc3e4815919121cfc250884b0a962bb43f78abd069e2434190881919da1c8a047c5310326006c5dc8a3f178625b40f680bd0a9211cc0a58bb9003628fc0c9853112da02f42a48bc308e6010417d8b0b0aa20c8424c85f9011e10e44f6414b958a154205ec01b12da02d4298804103262ee451f8bc308de02f405a801b177225b429880410326234451f8bc318da2e54081815918ea052c00d8a3f03262f0c5ca810302b231d4636896d0a62010417d8773042a322400a80cf11ce0c841b589f11059052e619836b13e217d447188eb1a0611fc570882c817b1ba40a580bd18ea1dcc644854b0fde0c8418b85f90f7a10e4416414b803625b45a6853103262ee44688a3f17862ed436e80090d3e08745018a0b17021f3c53487631426286c16c814b189a1544407854b0ad6158c3a28255092e294c54d414b976a1b7400d8bb911a228fc5e181031a02239c3a287ad0e3503062888b9c816b1f1c05a40bd97d603044f940b582fa006c05a8bb9172a2b040a5818110c202f20c1cbf5176906060a486dd130a25fc1c7417d803602d45ca8ac11772052c0a4888b0ed607b416e889f0ee61c4a0a5c0b510c205f400d814b177105f609780bc81a32b0436e81f9071d02d65e180b50326011a05ac0b51772006c51f80d117ea05665da86dd0681052e2dc8c3281a31b3c5dc801b11a228fc5e18aff068216e45f58c7511c60dac0688d0305ba2bac24389b11152144a091cb95195103d632787210e3903463c28af4816b002c18440539186252c1b4403d887213ea015c6170449006e00d803d17862f040c98046803700ac5e08bc3003604bc5da8c75007a11d4356403d978200f45e183ee807b006c0be843717860eac0158bbf007a2ef42dc815910fa1f1c60380b50ed603444308e7317821b740c98855119603d46fd8785171a2e1c0a58d731926380c4e18a4b00a61a245e140539772014c5238b0306e22fec77d86d50d3a12cc4208a670a96048c01b8319091a1c442da82d90c120602091c3c51fda2f0c306809117863dec0914181969e0d820a5cbc1016a006c63a814b178505f60158bbf007a2ef40ac8bc116822ee42dc887d0f8e218442a878504c905665e08bc300362ed463a80b50297021c5e1860d075616d452f8b3f195a080c18b886b05960f7c59440b5805604bc05a412d977212dc35e40b597822e545df803d177a00ac00d88610f8e02d405ec43717860eac5da8c75189a2e542da827504d6021c4b4809b0b0a0b6c566815307b60f9425f8495009a04540f58ac2807b00f45e085271786119c0c98517062e0c64295403d805604bc01e8bc11786006c5da8c751a020c5c295403d8036296401e40b58ed604b201ec02b1782052c5e1801b172a1f1c56080b5017a149c2338bbf086e0b5c4b285af025a2df41a6823f046e00f45ef412d8f8e2b044308b4d1a0a16e4562838f11961a0c127874e817b2f0405e812d1786)) (q (ReplayFast.packedGroup 6 0x1f7c1008aaa823735746488bb281cb38d46ae8453193e03945d94117972a3062089c1190ced0446367836a82172e545b541099e1e2ee443b8bd1065a2c345d583311455040e3208c9907b903fe1aa8f4c81fb12c416082e081cb25240bf80e481eb2e5453540f19e1e2ee41a5839e818b03143ea85fb1f9903b60cc8c0881cb38d43ab840315a503464b680d081c72f042918c5681a32dcc06840dd95722adc1b88699022103662d78bde81a3234451f8734800f2f0c0038bbd178203445dc831504e503465e18007177a28bc00d80e314861b7406c896d01ba2e5420f88f111e61f4406840dd800e2ef406c8bc101c603742338d0106320d9206ec01b12da2d040978467173e064c00d86a310fa1f1c5218527008e26145df8b8d01ba21ba071cbc31782038c5dc8007177a0c5413940e39786036400d896d01c61ba40c140e397822ed463a8007177a2e5468083170a55037e1fa8c5481bb2e1c5ca88eb0c5503665e183ab000e2f745de40d792ea1b9206ac097078500b64ba802c81833efc06040c99e1e2ee43d38ce51315031e22087d2818b2b543e940c195aa3f5a05acf631ee902be7b087b88153406433a40a7a03211e204bd0190ad9024605086f6811f2cf45e1407f8a961fba03ec01710bd01ee1038bc080eb05445d9407187de2f0a035c9770d91019e101815280cb1b8c15c4055859a0d6a025c3c70d0900f643e86c301e900d651b80d8805b066c65c40298afe1ec2004c8591771001e5e080070036019c02a8bb5012226044bf89830dba00b41558c79001200a42a78193006a006c048800700aa2ed45e1806713020ebc6114035806a05ac606803c805b006c02a8bb500ce001c01680910012064c2a780291302260c01a816b049a00f65da86dd14861f1c5b981c10d4621f46528c41132e207201acbb514860562016c193003601545da8a430122134402d8158805302445e18009177e05d40254009978201545da86dd00ce001c5dc88e906ea006c4c0898312fe290c048803500d6234400480290a96152461287d11116203c438822716a100a6003801b00ce01545da8bb9130225fc4c186dd012201ac474837500520aac63c8075012200a4608800700ce0154035819300362ed44c0802d05562ed45dc800911a223a436e8a43006a016c08582b7181604b40ff8b0300ca2a8c4df827b00e100b60eb81e3000e006c0338055176a2b245dc898112fe260c36e8091178600a415583af032601ac0168bdb001223444748375007a290c01a81e700ca19443e882dd101e1d8c4388227168a1b642d7854080eb01ec606807480cb2ee44748bb5148613a400488d10dba00d4605812d03fe1dbc5528c3109a500b65dc830103be176402d876f00c900a6003801b00ce01545da8bb9130225fc4c186dd012201ac474837500fe006c5da89811772064c36e88e906ea13ec56483af1786290c01a8bdb02ea11cc05384d1005a12cc3d680d506a20bdc014820900f901fe03d807502ee016c1a4407b97722ed400488d111d21b74521803500ea19443e8888b101e27445ae887080eb2ed4521815880d7006c5da8981075e2f0c6118bbe80ab2f040c98091054a019c003801b00d6257c5e180af011e303c299854f00aa1b4c41586e7098e183424381e503c20b2416f8495012e02a403a8adb11d2146c0d581a701ce03c421e80b480eb031c06488ef173a17cc3e885ed0bd601d4431807b022e0314689826c80eb069c0d58097018201d403f88448193240c4a1854f0326286421c80c10a4217b42f580c50399031e36e80d305c90316222842701860832060c1ab034e039a05ac0d3128501f64748943075610e403e847106a216bc16d80c7018a0ea45bb84d4811f006c0358bb911a2019c00388e9029228fc5e1895f0326024415280350f8e2dcc05a80c10dba034c3718ac511161f243b981a90e6e1b444248abd0a9620740bd806500b6023c084811b097a088412f85ed0bd6094c3fe81e503c2162421281210b4a137a060c007006a0244035801b177228fc47480b500ce05244af87c711a20a94360894319862854060801b000e2ee44748067128610e450a809100d62f0c3e38cc3075628fc5b988d1022602bc01a805b0e8612cc27a82b712a218d447e890115de089c5e78b4513be053c49440c18182152c47180fd1912303463c40c196e62ee41a48177191227445778aed192e20945e780bd93821dea05ac01b16e61f1c5dc88d103260a944f2897103ce016c65284b309ea25444a5863515de2a4c552881d10f2088a035c00701222efc0b38bb911d2006c51f806715b6064c4b8805b054a27940f3854902ea29bc30a882f17861f1c05785d508e6132427284cb18de03bc24a80ed05fe025c391897f0c6a12c403587690e2a20143b68ac512860a7c21c80e70356068c5c9817301920b6a048cbc30d120242059c6dd10fa232a048c7c70036019c0038bb9147e23a40a48091176a056436e898106ea25fc0598c0d0c8902ce5da887d0d461b743e380351556206c5b889c7137a208411a8505104a22b45384091800e019c00d8bb915b62fd2033cbc300ce2f041f7406797862e545c6806701221a2400d8b730f8e2f040c98007006a2ee451f88e911a212cc2fa88e301662f0448288ff078a11b4233870681672ae4548843281232f040c98bc3172a) (ReplayFast.packedGroup 6 0xd6c5d5810705a20fca089c9af177101b65d587c3041101860168bb71782080c102849917e5017e5db8061005a077c5de8bb717661b3c5e08203040a126460f81ed03c2017c2dc806d022611b430682e700962ecc43481df02fe059a089c02d176e2f04101820509322fca030c0251771017e01682011782307c0f08fcb176e006c71a8e491ce6080c102849900d214c40c98f7b030218b402782d1050a044a029c2cb195900b65e0802d00c22edc02f8bb703be01842c58f49177a17ec7dc8f591aba19e45e08151090211cc7e5801b1c6a0c2c0c3831509323dec0498e73150a37ec209840d01ae32540d5887716da1d7c3e68071015239241f5890f012e07345f78455128e0d6c5d58b5707e604240298efa830f2edc5e0819303a62f042988d5d030e37ec06b405f97722f5c18a854f05da066c2a283df150a017c04981470a31066e5dc886d1781061e0308bb7178205440ef8bbd1ce6357433c801b1c6a0c2c64a887700e2392448780e30a8a17447bd84731f9611b42c583ab1e9217ec7dc8f5900fe1464622854f03562db43af87cd01520fac04b81cd17de11544a3835b17562bc4001810282a316d42ce406b9782064c5458a6500d61ff2081c285180201ae217826a80c301845dc89af176d01865d98a1d177a2f040ef81ed176e1b3c030846d08fe120423981510b7221a403681fb02060bbc34089770fb619dc0358499110a30f40a385bd00fe20045c5879310ad05fe5e085310326239a081c1df177a07b42dc806d176621a43678a1d006a0b740c38075045626b40814167977a22146228c3d05c231cc3b38aa90f461e7c38a87f30ff2215a0a8c3ab1ce6357433c8bb7003638d41858de7078e325443b802503562f04034806108e63f2c2408f0f03be2ef42fd8fb91eb22c442c580710a8a39242e88f7b121e05445e080711c92074c2da81930a6201a4012801b1c6a05fc0898b5707e612fc168804f0c5a126404983d5085e0cdc0fa4151993a2eac45f81f90ebe1f3405483eb012e07345f78455128e06c40bd8756822735746f383c7121e162c33c830b192a21dc0d58f0f03be2ef42fd8fb91eb22eac45f81f90ebe1f3405483eb012e07345f78455128e06c40bd875682072ef45c4816705c101b65d988690d9e287431c85e70de6072c01a40618b3a16d2025cb2102260b72016cbb700c22f040258bb5176601c472485b50b3a11b47398d5d0cf227d46b9802d14962edc00d8e35192a21dc1d582790eea21f40ef81fb0b163d243628bbd1eb2291c0978167026a266c62981e705c2066c0a885bd0a9600142428b6d02061d5c0c982490ffa397c03687fb1605040e7e5858b03be2ef42fd8fb91eb2070c586894707e21f3405483eb012e07345f78f7b08a901864d78bb880bf2f045dc854f062a0eac54280930c1a015c188833f0689012e5db804b004a2ee2025cbb500962ef40ef81ed176616e44ee863080972edc5d98bb50d8a2ef45e081df00d214c40c9821708da11cc4d78bb9148e017c5db8bc100d22ecc4d78bb9176a1b1452381351e1e2ef410b84731f96357433c89f51ae600b45258de7009627644ba8c6503be17ec7dc8f590712006c71a82510206106c0648dfb123a32bc45f806112ea2ecc4fa8d5d1ce633a2030c1b30362251c1f887cd01520fac04b81cd17de3dec22a405f8b6a0eac03885450bbe174443e801b02ce314c4cd8249188608bc2a588e7000a12ec18c812d0ffa076402f815d00c230bc15782ac842f16742da421584ee08ca108cbef039907ce0f9841902ba30ba03bc1e900ed07fe17e839d03fd0826128820784e22f245684019830a006414241ff85fa204c0d841fb8bbe15120fccf590b1606cc1c881b883c7251c0b986b303c507ae16b853917fa1fb20afc97f0ef9027e0af809f094904ee58e8739027604c20f3c18500321aec180855883673c3c5dc81b7037233944bd41b19e1e2ee449881b081ff105c10840d59e1e03fa053c1cd014e03520d8c2fd19ca06ca0d7c1af19ca06c20f1cf49070506d62c581b483c30eac13c41df97822edc5df8549178611cc23a86ad0632067c5a341d3886a0a5417140d78cf2035c5db41d1976e324c0e941cf9fce20d2053cfe5014d07367f2883483873c1459540a99fda02a2057c7a9015d06e667587ae836f1ea43d741b58f521ec2025c04b0b4106ce29d8b36836314ec7a741af996a3d3a0d6c297109d010e0218bb281bb03745da40e581ca322a0bec1ad02f902b636280ac832306445df412f825e2ed20d6c02d156906a60168dfb0ce62ad40d48bb6835721dc3ba80c8835325d466541a795d6069651f8beb1409068e5e0854908e6279c18c83170d59068627c8672806b2fac01a419b9c6a2edc6ae86791bf6035c71e811b02f900b60168bb68333186c44b8406832b2edc30a806905bd06465b9816683172e5456d417b976e37ec0bd41839eb2162c4a341818a5a153c28c85830a3505466fd8151176d05f64ba875882f725d4610417580a60fca09ac135176905ce2c58c3682d70d645da4167977e2af4613415397862ef45e084670781054608d8c8e829f12fc1e68acf16fd04ee27582de826f25cc601412f8d8604ba09ac721198d04be43e86f4815b2ab4601402f95fa2ecc056802f117a27a2096c3ab0ab104a6656861c82470a5c43481b88243)))) (q (q (q (ReplayFast.packedGroup 6 0x44e5d9801b15fe2f045db81930a6203045dc81df08b6002c06c8bbd008a03045dc801b147e2ecc5db800b178214c40c985b503be234417585f511c605fc68180f106320ecc1b58a5f07ce1c7a06ccbb9003628fc0ef88d11782119c5cf814a806b077c5d985b9006901161908beb00fe076a005cbc11766011400540c5961a0e0c06c40c197861a245db40ad9f722ef4787835b128e11544bd83831eba294406080c5015202b406340ff83862c3420b80ff01b306d40b980d8820f24c41c882fc82070e440dc40f197820f1428c83190c1903663af84550f9a2fbc05480d881cb28fc4b685f881c7001c5db40d9839a025c063c3eb172a0f0a05ac0d315c20bec4f940b191161662057ca190b1d02b604b81cd039e17ec7e6896e814f18f4669408598b20822035c3211409018600d8bb9147e077c4688c8919b6226200dc01b1785017e6ae8bb31756081c5ab81a0805b00643ab401b978200b46268bb70036028c5dc402f8fbe02cc5da401b978200b403083ab176e17ac2f68c4d010a01ac10282030932279c2a180af17822edc0168b9500c201c40178c4d00d60814101849913ce150c3ef80b31aea02142c58f591e9235746fd80d70cf2006c71a830b1ce6325434481ab16da054c0ef81a31f963c3c4ba88771c92243c2fd8f7b0bd617b45d5835b00be03543ab8c9f0ce62c040988383081e25ec5428cf11df501ae0428bc1005a2edc00d815300c201c40178b9503461a244ba8e490b160eac7a48e351ef617ac2f68c4d1eb216142d385df00d6152c2a18131015e35745d98dfb01ae19e41858e73192a06ac5b68fcb178214c443b890f03be17ec5d5835b128e017c22a845701aa1f343ab80a9193e0f0c33980971aea07340568bef14ce23247dc80a70e8101ae5e0802d189a01842c285df0756169c5db801b0b6a0924042815303be01c40178bb3172a2a9c3c387850d9e068c7e5879d10d217ac2f6806b02ee02c4001866d0556232c3ed8b21111623242de8605110a2bbc109822b068e127a058c0610b163d647a48d5d17662f040168071172a00bc6fd80d70cf22edc00d8e35061639cc64a86cf0d1206ac5b68aa70f3a21dc724890f0f0e21a41d585b503be054c2fd8f7b189a02c45e08531075616d416b8c2d12d6053a058cfb90ebe1f3405483c3012e07345f78455128e0d6c5d58b57050a0b440a740af82063004221839b0256102c22e408580c2162c7ac8f491aba2ecc0168b951bf6035c33c8bb7003638d41858e73192a1b3c34481ab16da054c0ef81a31f963c3c43b83ab0b6a17ec7bd8bb51ae604bc08d89f5148e05f40f380f506b63bec4dc805e805f2f040168e731aba19e45db801b1c6a0c2c6f383c7192a21dc034806100e239242c583ab1e92077c0a985fb1ef617ac2f68c4d172a3d6434481ab16da00bc1028203010a12641ad89fd13ce3f2c2a1805f020603540bd8756805f01842c58f591e9235746f383c70cf22f040168bb7003638d41858e73192a1a240d58b6d10ee01c4724890f032625d42988069075616d40ef81530bf62ecc3678f7b189a2e544f08fcb1bf605ec568835b00be035407287571aea39741988b5712322b3c0508229045a00ba053c163113901865e0802d176e054c5ca81df176601845a08aa70b722ee43c2811680c32edc5e0802d189a01840518bb880c32f040168bb7189a01840578205040612644fe89e71f96013c0538fb905ad02be05a8bc1005a2edc00d8e351aba379c1e389751ce6064c0ef81531bf6114c10486790616325443b86891e1e22fc0308e490eea12145d98b9507561ba42988069143a17ec3678f7b0bd617b46268f590b4e02bc5e0802d17662e541d58c4d0b4e2edc0c981df143a1b3c2f585ed0a92174c44d89fd064212645fb8c9b01620ff467a84c1082902be7e580a71f7216c40b181fd185e177c59680af17661ba44bb8a1d0d9e2f040ef887d1a1e280c59387731176204437f8246815f35d407281b1126202bc0638bb31ed6108c20e8389131e293c0ee40c780be0b5c02782631e1e35746f383c71bf6114c104893102c62f0429881af18ce0b5c77d8c2d06720cec4b5813b01b203c41148e5c816b2edc5e0802d0326077c0a98b9517661ba44bb83ab0a6201a450e86cf189a2ed4523887d1a1e192c501813513360c84445825713fa01fc4d18c4501de249c0cc405f9eba02d422a805e814f00b45db801b1c6a35746f383c712ea39cc0ef81531bf6114c10486790616325443b86891e1e22fc0308e490eea12142fd8f7b172a3d640538bc1005a2edc00d8e351aba379c1e389751ce6064c0ef81531bf6114c10486790616325443b86891e1e22fc0308e4902f61dd424285310bf63dec2f585ed189a2e547ac81271a1e3bec190897b13fa279c7e5854303e606cc3af87cd01520f0c04b81cd17de11540ff8946814f35d407281b1126202bc3af87cd01520f0c04b81cd17de11540c14061978201c202fc45714a2031c63d80a6805b2f040168bb70dfa0814101825c805b2edc089805f0b160eac6ae8679005a2edc00d8e35061608047248e731782080c1028499183e2ef47dc8f591bf6035c266890f00c211b423f8473028e038c7bd8fcb10ee3d246ae86790616077c2fd8bc102fe074c4d7862d188a06ac2a68b6d0ebe1f3405483eb012e07345f78455128e) (ReplayFast.packedGroup 6 0x58c0e780b7008a0bec5ca883d15d628240df8b1482832ecc1d58bdc827b015c5d983ab17b904de0518bb8825b296400d40b797662f0451f8045172a06cc5358564808b2f042338bb7008a2e7c1d78a0c80af2edc02b8bc1004a119c5dc831515e5015e02b8a2f176d015e5e0812d176a2edc5a080b7172a015c5fa412d8dba2f045db812d0fbe0814101887d04ba2edc3df8a2e825b04b45dc8a47176e1bf45ca8bf711e20504517412d976e2d0208ac467022902260048017086e022208fc3e703f90456239809681b3054c2dc851e80df0e841ce80090a8a092c0e9876104fe2eb202acb9500123dec06c8055128e115422b806f012d044e36e8a0302f2050207fc53108fa064c24c807a81db234c388846d0265031e3fe819a805b38d4104897b018e00b408340e98326006c04d8041043601a448c40cd82822ee205bc6fd1a020814101849880df01bc00a88b4810b1d5c7e580fe80af2ee40a681370dd1014e6fd81d11bce2edc6fd89750109010e0c0894d147a06ea01bc205040600dc02b80530b5100de5dc82050406126404d843703b20a640048c1f0fbe04b41d58037017a31d45df8cad0c1a076c000886b05960f54205840f07b20f7c1f0811514be047c24a8b950bda13fc5be81870c2e16e40a68a7b158a2fac16e8c03046231fc0218112806f026c21b8c1f025a08141018499176a21f452386dd03b600dc3f2805b033e26840768b030d72077425f813d016e03a410580cc83bb2ed40ed809b086e307c0968205040612644d080ed05bd010e021830c83b721f41d5809b086e081410184990532307c3ef8cad0c1a21ac16583d50816103c1ef8a5f0bda1efc0c340ed840a2ed436e887d013610dc60f87df002200dc3f2821b00b613f43df8b0310aa03b40f0869d113e07b45df41d9976e09d401b809b086e31d43f28bb500b626cc36e86b9052603a20e9c5b5087d073e2da81ee82c310e450e865282bb057466f414d977205340b08c1917ea2ee45da8d0f11e205020e6c75f128e072e22a8096838b07b42dc8ac50349050668788f30281069e22a83f1012d069651f8b9512da1d54468841f034a2c9c358899f021506360c985311772234451f81a7034a06343f183af068201fc0678498836b1b3c55387830f0a069a0d9c5b50642126450483ab1481025e7e58bbf177a3ee42fd8096820f0bf408340299e92162c01441978b9217da044c6ab090e022416d407380e60912071cbb9062a038a0abc29302ae065a0d7c13d0dda039a012c0250035051643e879681db2f045de86fd0a56080c0764141964202ca085cb73183900965db8bb3143a03941908bc10216009423985c518c6067c54640259766042c0128bb3143a0394190810b03be0344363800a81e7064c2948163185e16d432c82cf0c1a0c5c5fa886b194e01a400a80f700362b6c08680f309e6051464682de81e71834079843509fe098a079c529032603cc1b184ff028230ac5cd410d885e04341b140cf8b6a08140fe8093010e006c1f38acc8113081404480cf012616d407d84ac812f1f341088096830f0a4c0c980410a6230ea096c02313d502a62da812c802f004400b8186812f025c054406b8a3a2e54035851a829f17340a7400b80162eda06cc0d701b1030661a80c082372fac08d404b958a012a070c47d01c103ae0758bb28207040c0d9410f821e2f0a079c5eb01e5041e0f18182818f041c0d84097812e031a02bc0570fc9001e6fd8bb7000e312a0d6cdfb176e001c71a839483572ed434c8895102d068e306846a834323140e240fb81f60f3a0ceccb70509038e23183108013038c00440bf977e174c05f416d87be0f5208ec96d16e6234451f8bb502da0564328873b0d4621f42538b2104d103ae08e80ea81e714bc2d640e981e61c9c074419b8526064c30988a683332ee42a78280830f121c5ad41818a9e2ce207dc0fb0a2505fe2da83ab079d05f65dc8449041905c60038e351ae60744487897501b100560088015172a2f0c3068bf3176d059e2dc816a82a30b9c59f414f947e2c9c5f58a5b0d621a84050814b939e104c542413b8a960f1209acbbf176a291c4688b530d4618943a0873b10de2bb41598214826332540d5412b8a62130a045c09d01160912003c0070011044e4f1808d0f0e06b2052c0a50225049e1858c95151e33cc372411b85ba1b6c635411381760912078cbbf0a9211dc54b40d99ae62ed471a8209175619cc1988b96814f2b7c4a880a68183130c24c40bf976e2efc2a4847702e2067444840bd98ea11d465640b9817202fa030c1df00362dcc4688bb30d9e260c3ed86a10122099c5e540459782119c60d400b8036077c5dc88d102a6020c0bf806112b100265d986cf1786002c5e08c4d07822f045db8193001631345ca853101822ee400d8a3f03be23445d98b730f8e10c4661887f061e16d400489fd08fa0c8424c83ab12860adc0498a25142e239413784e105f100260608bb31772006c51f8b95178210c4187887f0f8e330c57f81df16e63134004854b15da01fc2a883211286289450b88e509c202f45e740098036077c5dc88d103b60022005cbc317822edc0c985310182002c06c8bbd03be006c089896d075e03045d98aff17822edc0c98531177228fc468845b01e2006c5e0804503bd03c647180f1012616d441f83e71599)) (q (ReplayFast.packedGroup 6 0x345e08070801b004c5dc8153005a2efc0f68025176a1b7408e800c805b2f045db84730a9200b45e08473004a2ed4006896d176e2e5410e89fc805b340c1e2819f151900965e08bb700961524239800d00262ee4020832101ca10e40128c75062e32b40888153010e0b1423d814702562e5401681c5029202d40758044809700340098bb9178200945db8c7500820c5c656832101ca30d451f896d02a62efc46881ed010e0b14306814705f604ac56281a516e603441bb806b026623ac0dd8169191222143b888c105c2129c35080cb0ffe1fec4ab889f10aa1cf442e84aa808b00340098bb9004a2f045db85d3058a02fc06f80f080832f045db819300262ee4006853100f62efc03f815303da009463a8c89010e1dcc3068ac5034a2fca009cbc1002631340518bb6802726bc5db400d80262f040068bb9176e313405140138036004c0068b951a1e2ed40438bc1176e01140c982930bda31342f580410a62055c0608c750e960a44162848b03ca0b1c063809501560d7c508816119362c7c1dd80c3009e146a009cbc1001a39cc0228bb70326006c626832102ae012c47480a313fa2d1c77d8071009e004c16582c51ae5012e5e08bb7001a31340518bb8808b00340168045176a2fd2022cbb717822d045dc8b95154e1e143c18116805b2edc5e08b4117722e5436e8aad022500365db86891ce6006c5e081ad1bf62edc0a980091c6a2ee40168045177e07b40258efb00ba0194006801b17822edc63a805680cb2ed46b981d1192a04c443b80650b72046416e855f1abe05c4724807080cb3c3c5e88bb9176a291c0a98bbf03da3d640078fb91ef625ec0fc875f0b722c840b5809702320b742a384551356041c65f85f880333c3c7ac800f1f7206b40048e351ef63254098890f10ee2eac5e88b570032162c08481b90399017600682e700af2f04306801b0b6a026c1d5843700ba297a025c153005a2ee40228bbf03da003400d8bc1176e28644748adf00ae2ed463a860d0b72012c56280650c6e334c48f80f9064e16d404d843700b9012e0a98045177e00b45dc85b915be22c40f6800f009601bc0a98bb911d228640538adf0ece1eac07e406f91a62f04006801b176e2ee40168045177e015c5da8c750c1a04cc101849917e501762ce8203195a1264165816d10d5015e0a98bff0fb216e408c4045801a2f045db84730ba60c9c1da8147008d00b60068bc1176e03845e08bb70326006c149800d00ae006c00680450059015e5da829900d205740ab80410a62030463a82c50e96183424582c7116e0c9c16f81c9038e04940cb404597822edc0c98531018231d40d1402d97822edc0c9801b052600347398d7300263bec0168bb9148e1b745df8bb700362f0400781531df6286445880af0b0213ec0b28b87171a266443e80dd0e8900b61b980828027002471a81ad065e325443b8f0f00a622fc6fd8de718b204c45db89751eb22f040078fb91ef601c42c58e490206327c3af809708aa00b40c1400d97822edc022801b010e2ee40a9820517820edc2bc8bbf03da2ed41778013001a03345c38b8d02a62efc0f6889f176a291c36e800f0a8a24242ef846d10fa03742dc85bd05ba046c0c487a50ffe2152022c1931ce6002471a81ad1bf6006c0438d7303a2325443b8131040a2f041db85791e1e3d640078fb9176e3dec0298293117e011400d8087176a21f400d8087176a2ee436e8a1909f62e345c388e902a622c45db820517820edc2bc8bbf03da291c177800f01ba015c32884b3120a16040b280ec80af006c1498153178215e45df8bb9001e0b74445825716961b640b28a9a808b3bec14c806902ba25ec62381b700de041c0d3403f817602740eb400f808a00e41d5800f008a015c5e0852908ce2edc16b803f185a017402b8bdd17662f04233852905ae30b4022803f0c0604b40078163176e064c2d887df040a080c656849910d6005407b87fd05be048c42982ab10fa027c5da8bb900e603ca02ec05d00ae2f0423385b109ba04b418b83f910d5017602e83370f0216ec16d810505e5017602b8bc108ce14a416b8c2d0b6213740a1805d0bd62e545ee8bb3025a058c5db819300f22f0423380a3176d01e65dc8adb021a01845a381b5185e13fa039c0610369003e0228057178214a40b18bb70326119c2d8809905ae00e40078295051a0eac1e58acd085e0cdc21584ff0a35003e02b8009013216c4007848700e5011600481630b62011421c80b7013201e40048045016e026421c8163178216c451181f70792209c1d8812880f32ecc149807901cd02de05b80450872015c5e0852908ce0b546168101020a2b9c4fd8bb2816f011421c8057178214a40b18bb70326119c3fe874b037a0a4c5d981df00361b3c51182d7113a07ac1b087ed104e1e045dc8321062e126451f88d1195a11440c7806702ee187c34881bb027601ac5ca89830369011602b8bc1176e119c0968137027a002402b86031782119c29482d7185a2edc0c985b1147e02dc08080450c0628fc5e0852902c62edc0c9846702a6081410180ff166a12645df8b95107a01fc44e8b731412260c3988bea808b01145ca883d075e25fc4c182491806328205bc057028228fc5e08bb703261b3c40480b7040608143678bc10a522edc0c98467166a126407a8564816f28fc5e085290012) (ReplayFast.packedGroup 6 0x26c1d580050b6a2f045db8d0b14520f3c14c801700323bec1a9834300060b1463a808700ce015c16f84950bda013403b4003801a002400d8bb70b6a2f041d580e91bf601c47248e35000a000c6af8679024e39cc43b81ad01ae1dd42c58f591e92003c7dc8f7b176a05c42428b6d0ebe004422a81830d120d6a008c87d0b6a2f040078010803300245db800d0b6a2f041d580e91bf601c47248e35000a000c6af8679024e39cc43b81ad01ae1dd42c5801b1eb23d240078fb91ef6262c5b6875f0042003c7dc8f7b001a162c7ac8f49001238d40d68dfb0006357c06b8e730eea2f040388e49000a19e4093887713162db43af8bb70036005c63a80190d5a0afc00e4021976a05c443e82bf03061154008401d8306072a00ccbc1001201c47248e351bf6000c6af80d7121e39cc00d809b000a06745d54011812e0454005c1e111062782001c00d0756006c2da8bc1176e005c074800308e6078435689e1172a31d40174003976e00342da8bc107561b3c001801b01360f3c00887df03fa0f7c0058d751ae631d40438bd700ae291c5938b951411002e006801b013616d41d583cf178207f41ef83db1ce6104c6858005176e002c00e854f062a0e1a008c6cf00222edc00685b517820eac074801b002e026c1e78d0b000a0b1463a80870902080c033805707ae161416f8b9507b601340598a4d119500465db800d0b6a0eac739801b01360f3c2098d730d12002e6fd800d178200240388e491c6a0014649812710ee07444878bbf0b163d647a4800f1f7206b40a98f7b177204c45b6875f012e11540c1835b00322eac0ba8efa80070034004801b01360eac2da8bc1176e002c001820504060044010801704ea00dc1628147004e036c097808b014a079c0eb85490a9e00c2010c007001a2f0400480711c9206b40088b57151e000c73988770836080c10287df000a16d41d58d0b03e2162c00d8f591e9237ec5db8e351abe035c4878bab090a2db400b80e909320b140a38bb510fa02cc3df804700aa26bc7874011800a00342da83ab1a16006c16f803b001a000c00d8275178200342da80050756342c16f8023006607842f6801b01360f3c5db85eb03d2152400187df0816103c0cf804909720aac01080110006080c00d8bc1058a2eda010cbb50dba0082019c01b001a16d41d58d0b175a000c1018bc1176e00cc0068017003500ce16280319ce600345e0800900e239242c58f59000a3d240078fb9035a37ec71a8f7b1ae6324c0e88127026221dc5b6875f0062357c5118efb003202b2018c00f1f723dec006858b1eb23d240d680091c6a37ec6b981d102622db43af8bc100e239240028c93024e21dc00d8bb702e20d6c0c18455012d008e1d58bc1004611fc176807c80472f04001852d176e014410287df001a006c04d85b507560f3c205840f1a160014656814705ce00cc01880d3176a21f40118bc10a5a08145db85770af60a2a011c0230bda0082011c00b176a291c43e8bc100061f7c00685b50756006c04d8a2902a607841938bbf08da0fb401180b3170e27dc06e88a900c6059a011cbc100d22eda010cb7b0f7e1bbc06381390c15000e00d802502a62f0400685b5075607f42e98bbf176e03a42dc800b1ce6177c00d809b14520b646858005176a35cc36e887d148e007416f8ba100060084149801a804306bc2e386b90d321a74328888505ba222c33e88c90e7e27dc3ff80b2803b37ec0068bc1001201c47248e35000a324c0938877035a07443ba890f0b6a0eac0fe85d10036026c1e78bb7053207a4205840f1452162c7ac8f49001e3ee47bd8b5703a602e45d5828f090a1d84596861709fe2db4182875f071a0d0c77d80ac80172edc3448bb8800b39cc00685b5000a006c1d582d116650016002800d013616d41d5843701f500165db80411aba002c01a8de7176600141d5803d15e237ec22980d7001238d45db8975041206b464a88770d123c3c45f8775090a054c010801d09ce0614011800d0b6a3d245e0800f1f723dec03889191c92024c0bd80ff0eae3f2c49880c480831a245dc403583be2ecc011801d001a16d40a985b9006a0eac0308beb005a25fc567813e806b1a8c43e86dd0042008c5e08bb71772153c33880e2805b00342da81df075601840a985b916d200d40a9400b801a00b41688bb30b6a2f04020804500863bec1d5818b00160c5c19c8cad0f022cfa021c0091c6a06b46fd8d7503a21dd464a8877176e00b45e08531176a2ecc0ef80450d12032478780410326357400e81530042139c0c28005001a3d240078fb91ef62f44021800d004600742da804b0766024c48c404b801238d40d68dfb03a2325443b8bb70d123c3c5e88775019225d40a98021003a139c0c2800d1e922f040078fb91ef6183407f84991f96056c0628e4912f6243c025404380fe01ec6448fcb0ee20314334897b035219cc0368052801700342da8bb3075601845e08bb7032614c43678a3f14d6043c0c585ef144623a434481df11a22dcc0a9807f0a320204005872500862e8c483822a80972eac198805e808b2edc3448bb880832edc0208bc1176e064c0ef83190a6201fc4688a3f05ce2dcc5d98023003a00342da815307562b3c03d8c890ee62bac0a785f880831a245dc402d976a00960068bc1176e31d40444013801a0ecc0678bc0801b))) (q (q (ReplayFast.packedGroup 5 0x19cc00a8c9f0109007e5e082e70dc6107c52f401d978216d41d5800307ce07f41f1800b176e2ee4296817c8037002c1d580030b6a2f045db801b1772007c1f183e7003a05f200fc00b00362ee42248bb700b2000c3518a4303be2dcc5e08bd5003e2f040058bb908922edc02c854f063a1b7400683ab0026000c00285b517aa2b340cc831507f20264049876505be0c440fe814712d6023401f838b028a10b415482a30055007e07789ce8037000c3518a430dba00341d581530026077c2dc8b730b6a23444e78413159a028404d816f005a2fac45482eb16a9002e1d58bc100e2054c00981df00062dcc2da8bb5001600843b88121062607f41fc83f70036222c0c8801e80432ed436e800314861a8c43e86eb0026002c0e0800d07562f04004807102a6077c2dc8b730b6a003c0108003176a1a8c52181c10c4a00341d581530026077c2dc8b730b6a0fe41f383f700362bac00f88d1139e08f417081a1159a02840b780b0804307f43ef8bbb0f7e06ac4378b87171a167c52f888505c211b417388c515d604d44e781a1070a0af45f1865b0ab6298200fcbb50dba000c52186a310fa1bac02d8bc117aa2eda00dc00307ee0fe45da86dd14861a8c43e86eb00b62f045db865117a9002e43e8bc108e616d40054015978211cc5db8b9518c6011c0cf808e8027077c5e08009001a2edc034801b1c6a06b41978c95002e190400280210026007c0544013804a2f04298800d0c062edc0348193000600142da81530ffa0b7c0ca874b00ce184401c8013090e126416d806100fe00546448b170ee61a240c6402180062f040048bb700d228fc0038e35035a0cbc64a841b032625d46f38005001a3d240078fb91bf63dec5da8d7302b20eac02d8021178214c4002800d0b6a2edc21b8609018d00865d98d5d13ea19ac195848500420034002801f0151008616f8e7319d21a240e181b101aa00a40b9875f08aa025c2a4893e80372edc3448bb8802f00145e08bb7050a01a400b8bbf178211cc00d85b5176e07844f08b950fbe02cc05e8bb4802f003400d809b000a0fcc0018b73118a00844c186a1002e052a010c1530b720014142800307e62f045db802102aa299c4508599033100860a985b900360b74173800d0136000c2da8bc1075609d408f8acc803b14b40fe401b800600342da8bc1003608141d9809303fa0f9c566401b82a62f045db8005050a01a40ef85b917660fcc72e8003001a16d41d5819900c206d45f58b9500320b74173815114be083c1f38acc8033000c0af8152802f2d5c50f800317822edc2258a3f14862ee45da83150ae1004608f8a848007006c21b800d0036) (ReplayFast.packedGroup 4 0x1d44fb8b14800b2a141f183e703fa080c53a8cac800300341d581530026077c2dc80030b6a2f0400080050006000400686e10fb61a840488a84800b001451f8beb0bf210e40bf8b55012622a456282dd03aa107c1738cad02a10016001800507f2002c5e08bd7176d0016000800d0756000c2da8bc103fa1f7c00286e10d4202445424005800e06b40068bc100e2392455080170c82106c2da83ab03fa39cc5d584850406081400581530026077c2dc85fb1e92003c7dc8bb71ef600142f18beb1df62ee478883810722126c4bd8fcb0189001600381ad001a2f040388e491542005c320841b0b6a0eac0fe8e731756121410182050016054c00981df0bf6000c7a4800f1f722edc7bd8005089628fc5dc8f110702153c02c88bf1f960c7465682e701b23bec1c8897b01890016000800d0756054c00981df0b72000c2fc801f08720b744458b55119a2c4a000c01b1aea002c00381ad001a2f0400480711c922a8400b864108360eac0a9801303be16e40018b730bf600142da8f49001e3ee46fd8bb71c6a3dec208841307ce07c40fe82031ce62eac242801d147e23444e7810b0d362fac00081530026077c2dc801d000628fc20988d102162fac1f38bc11006036420f82e714bd000677d81e7003e0b740008019058a2ecc6ae81b5157e)) (q (ReplayFast.packedGroup 2 0x2f0400480011c6a37ec0018d7303a2243c0388e48800700040048dfb1c6a000c5e080708007392448780d7004a3572000c00d0756000c2da8bc10002081404980108003000c0a9801303be16e40008aeb05ce00341d585b51782183400280030002260c009897f113e054c0ef85b9158a2bac050809b0eca) (ReplayFast.packedGroup 0 0x1786))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800000008804000000000000000000004a020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800000008804000000000000000000004a020000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800000008804000000000000000000004a020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 85, 87, 90, 174, 183, 187, 219, 234, 242] 0x404000800000008804000000000000000000004a020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
