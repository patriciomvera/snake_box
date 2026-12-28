import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1b435865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeadce252)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738e3)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x138840)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xea1941a825)) (.fork (leaf 0x1021e43a869) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105603262)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x122894)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x140850)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x7506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12e8ac)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc157b2f4)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12c651278)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac32863)) (.fork (leaf 0x11518d) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110e1a268)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b3364)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x144681286)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfe1bc3584f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf25dd256)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb8569236)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x124e42274)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0xba15426845)) (.fork (leaf 0x15224444809) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x133836)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x124898)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13e675282)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfa1d432835) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xffdf825e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x133e6027c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c5d89b)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x115623444)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe3dc037e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x14968b514)) (leaf 0x1ee3d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 2 3 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1b43282d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xee5d53a8)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb4561234)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1398c2)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x720dc1a833)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10960b264)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x123896)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13b66f4dc)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x11620c05803)) (.fork (leaf 0xfa1d439855) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfcdf23e2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13065927a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17e2bc4f88f)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11361f26a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe0dba24c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x146685508)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 25 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12d82a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbd5732e4)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x128649276)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c2884f)) (.fork (leaf 0x19623c45883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10de14426)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdb5af24a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x14167b4f4)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xee15c1b817)) (.fork (leaf 0xfe1dc39857) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe260)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x121812)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x136e6627e)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17e2ec5b8b3)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x118e2a26c)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xe75c738c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14ce92522)) (leaf 0x1f63cc698b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xecdd2254)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb255d2b8)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11ee36270)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x102a03) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106e06262)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd1d9c336)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a66d4d8)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2402803004003004)) (.fork (leaf 0xf21d439865) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xfbdf025c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc357f23c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13d84a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e440879)) (.fork (leaf 0x19e2bc4888f) (leaf 0x2bd))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x111e1c268)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdfdb824c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x145683504)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x108a0f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf45e1258)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba56d236)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x126645274)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xa213c2684b)) (.fork (leaf 0x1922a444809) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ce12422)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x142854)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea1d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1308b0)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xca58d240)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x134e6227c)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2ec568ab)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11762726c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe5dc4250)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14be9028a)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xe21bc3582f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xf05d9256)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb6565234)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122e3e272)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x14624c41803) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10a60d264)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xd5da4246)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1418d2)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x12222408809)) (.fork (leaf 0x1ea1d439865) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfedf625e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13e8cc)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c4f897)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x114621440)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe2dbe24e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x148689510)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5b036)) (.fork (leaf 0x1e61cc31833) (leaf 0x160eba296))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf85e925a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xbf57723a)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12a64d276)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2744688b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1348b8)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdc5b1360)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x14267d4f8)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1422741081d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e00260)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xce595242)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x137e6827e)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c678cb)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11ae2e26e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1298a2)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1468dc)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 30 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d4798d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x1478de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12a824)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb155b2b4)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11de34270)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x620bc1682b)) (.fork (leaf 0x1021e42c839) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105e04406)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd159b244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x139e6c280)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2102202402803004)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14c868))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfb5ef25c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e88c)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d653278)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xde1ac33863)) (.fork (leaf 0x15e27c4888f) (leaf 0x2b9))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11161b268)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdedb624c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x144e82502)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 24 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3ec798db)) (.fork (leaf 0xde1ac2782f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12c8a8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb956b236)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x125643484)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xea1942a845)) (.fork (leaf 0x15226444809) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10c611266)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd85a9248)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13f677282)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xda1341680d)) (.fork (leaf 0xea1942a835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1005f93f0)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x120890)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13466127c)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c5b8a7)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x102151) (leaf 0x1368bc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x128820)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x149e8c516)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 29 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xe21bc35867) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12b826)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb5563234)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121e3c272)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14622c41803) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x109e0c264)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd4da2246)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13be704de)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14620c11803)) (.fork (leaf 0xea1cc32855) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12f8ae)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13165b27a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xe214426849) (leaf 0x113e2043e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12781e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1448d8)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x5602c)) (.fork (leaf 0x1e61d439863) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf75e725a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11d80a)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12964b276)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xba16c2a853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10e615428)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xdbdb035e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xd219431825) (leaf 0x141e7c4f6)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xba16c0e81b)) (.fork (leaf 0xee1cc33837) (leaf 0x150870))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1035ff260)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xcd593242)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13766727e)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de39c678c7)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xe7dc838e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14d693524)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 26 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeddd4254)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb355f2bc)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11fe38270)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1622b41882d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1328b4)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd2d9e33a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13ae6e4da)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21d439835) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfc5f13e0)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc3d802fe)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12f65727a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023fc4087f)) (.fork (leaf 0x19e27c4788b) (leaf 0x63e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13583a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x145e84506)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 21 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x5)) (.fork (leaf 0x1021c437851) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf55e3258)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbc5712e0)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13b846)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xda1ac2684b)) (.fork (leaf 0x13623445883) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10d613424)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x140e7a284)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13a2540e815)) (.fork (leaf 0xf21dc39837) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1025fd260)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcb58f240)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13f84e)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1722dc5a8b3)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x117e2826c)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe65c5388)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14c691520)) (leaf 0x1f63cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf15db256)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11b806)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13a844)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x18628c41803) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ae0e264)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd65a5348)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13de74282)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x15222414809)) (.fork (leaf 0xf21d432835) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xff5f725e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13365f27c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x17a2ec4e89b)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe214426811) (leaf 0x114e22442)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe35bf24e)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x148e8a512)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 43 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x6604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf95eb25a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xc05792f0)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13c8c8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x20238440861)) (.fork (leaf 0x15a2744680d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110619268)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdcdb2362)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xda19416825)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x131832)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xcf597242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13866927e)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11be3026e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe9dcc252)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14fe9828c)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 16 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xda1ac3284d) (leaf 0x14785e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xeb5cf252)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb0d5a2b2)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1388c0)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1021e43a839) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04262)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd0d9a244)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1408d0)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x79072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9611421803) (leaf 0xfadee25c)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x11e80c)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12ce52278)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2444788b) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x110e1a432)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12681c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x144e82286)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12c828)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xb8d6a236)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x125643274)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0xda19426845)) (.fork (leaf 0x19224444809) (leaf 0x15587a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1338b6)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xd7da8248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13ee76282)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xba1340e80d)) (.fork (leaf 0xfa1d42a835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xffdf83ee)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x120810)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x133e604be)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de39c578a7)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x13683c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe45c124e)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x149e8c288)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 2 4 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xda1942682d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xeedd63aa)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xb4d62234)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12163b272)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x12622c41803) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10960b414)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd45a1246)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13be70280)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12620c09803)) (.fork (leaf 0xfa1d439835) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12f82e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x130e5a27a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c4f88f)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xc214426849) (leaf 0x113e2026a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe0dba372)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x144858)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x87)) (.fork (leaf 0x1e61dc3a873) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12d8aa)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xbdd742e6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128e4a276)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1962ac45883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10e615266)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd219431845) (leaf 0x141e7c284)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xee1cc33857) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe3fa)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x121892)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x136e664ca)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc5d8b3)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13783e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe7dc8250)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14d69328a)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 38 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1b43582d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xed5d3254)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb2d5e2ba)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11f637270)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1021f42e83d) (leaf 0x152874))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x107607262)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd259d338)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13ae6e280)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x640a813024043084)) (.fork (leaf 0xf21d439855) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfbdf03de)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f2fc)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13d8ca)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023f44087d)) (.fork (leaf 0x15e27c4788b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x111e1c436)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb836e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x145e84286)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c437869) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf4de2258)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbbd702de)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x126e46274)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xba16c2684b)) (.fork (leaf 0x11e23445883) (leaf 0x185703604))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10d613266)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1428d4)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xba1540e815)) (.fork (leaf 0xf21dc39857) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x101dfc260)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcad8e240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x134e624c2)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x17e2ec578ab)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11762744c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe65c5250)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14c69128a)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1bc35867) (leaf 0x149862))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf0dda256)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb6d66234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12363f272)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1722d41c835)) (.fork (leaf 0x18624c41803) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d418)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xd5da4346)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13d673282)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1322240c809)) (.fork (leaf 0xea1cc2a835) (leaf 0x168eca592))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfedf63ea)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x132e5e27c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x14227c4e89b)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x114e2226a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe2dbe37a)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x148e8a288)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 10 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5d03a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10613f) (leaf 0xf8dea25a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xbfd782ee)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13c848)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2744888d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10fe18268)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xdcdb224a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xea19431825) (leaf 0x142e7e284)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0d416825)) (.fork (leaf 0xee19c2b837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e003fe)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xced96242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x137e684ce)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11b62f26e)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xe95cb252)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14f69728c)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 27 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 38 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 16 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da1b435865) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12a8a4)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb1d5c2b6)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11e635270)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x106605262)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd1d9c244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13a66d280)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfb5ef3dc)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc2d7e23c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12de54278)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023c440871)) (.fork (leaf 0x19e27c4888f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x145683286)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf3de0258)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb9d6c236)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x125e44274)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbe15c27847)) (.fork (leaf 0x19226444809) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ce12266)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13f6774ec)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x130830)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc9d8c240)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1346614c0)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1622bc568ab)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x116e2626c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1288a0)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1458da)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 40 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12b8a6)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb5d64234)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12263d272)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x18622c41803) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x109e0c416)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd55a3246)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x141852)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x18620c21803)) (.fork (leaf 0xea1cc32835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfe5f525e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13e84c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f897)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11462126a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe25bd24e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x148689288)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5702e)) (.fork (leaf 0x1e61dc39863) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf7de825a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11d88a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129e4c276)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2444688b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x134838)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdc5b124a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14267d284)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13a26c0e81b)) (.fork (leaf 0xee1cc2b837) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff3fc)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xcdd94242)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1376674cc)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c6b8c7)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x129822)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14685c)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1b43284d) (leaf 0x148860))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee5d5254)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11a804)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x139842)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1021fc3783f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x108e0a264)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x123816)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13b66f280)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1d439865) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfcdf225c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12fe5827a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x17a2b44e88d)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1358ba)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe05b9370)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x146685286)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x85)) (.fork (leaf 0x1021c437831) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf5de4258)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbcd722e2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13b8c6)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xde1ac2784b)) (.fork (leaf 0x15623c45883) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10de14266)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12589a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14167b284)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xea1541a815)) (.fork (leaf 0xf21dc2b837) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcbd9031e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13666527e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc5a8b3)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11862926c)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe6dc6250)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14ce9228a)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c5b877)) (.fork (leaf 0xde1ac3382f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf1ddc256)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb7d68236)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a8c4)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x20230440841)) (.fork (leaf 0x13224444809) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ae0e41a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x124818)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13de744e6)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19222424809)) (.fork (leaf 0xfa1d432855) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca15424845) (leaf 0xff5f73ec)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13365f4bc)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x17e2ec4f89b)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11562326a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe3dc024e)) (leaf 0x1161ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14968b288)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x6a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12e82c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc0d7a2f2)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12be50278)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd219c32863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110619430)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdd5b324a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1438d6)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15a29416825)) (.fork (leaf 0x106a0b) (leaf 0x151872))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1318b2)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x122814)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1386694d0)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11c63126e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea5cd252)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x15069928c)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 38 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf8e40c85ab0f650f8641388150d5e20aa1efc7b512021ee21cbc39710710f6629284f487af116c1eac17108810f4e22d8440872720741c943cd8626229418a43cb988a0f7c62343c39916119c64641f1993607c464e43b58b661eca1d5c6410c7e07021cdc3050ff10e5e40c83938b66193a1b7c72906dd0e2634288f30d150e1e2b588db0ad90e0634c85290aa10dfe45c836086df1c9c0e0414f829e20da1aec5f711ce17e21acc55111b6153a1a9c3c5114a0f1a1a8c6ad0d090d3641c86371032193a1a3c72b03810ce61ce83a30436210a198c43f10850b3614782cc865f20343fd4327906e16bc2fb432186820cf40ed431d829220da18dc6fb11ea1bfa183c80d10220c3a182c7af0f62070217ac81710850b6e3a682da85df1e1c3c1884e85bf0c1418381be85b71d440ef42cd850e06fa165c8370c02238c2fd42c39136193215ec47708750ade21d82a586060c040df41b5907e1cf40da874085470bcc17781be85070a2410c427b85ee0bd40df427985920b3c0ed4277997a3332102c205163509d61028b1884e7081458b4271840a2c52137c205162507d60fa8a2e84db07d4516425b83ea28aa127c1f5145109360fa8a2683f307e4510424b83f2287a124c1f91439091e0fc8a1a848b07e450c41fb83f6280a121c1fb140109060fd89fe847f07ec4fe423d83f627ea11dc00b13e508e610689a8846b08344d34233841a2692118c20d134508be0808986840f081c4bb422d840e25d2104c20912d1083e104896683fb256410781fd129508ae1078946843b20bc25f404d90620132020c82d0081086e40b86cd0f6508661b88360842f0bf40df42158b5217fa109c1e309fa1c7427a420b965a1b3c5974205961e00045884203828a20da023c83d0552011c15841ff92fe2604039c50500e620fa03ec51700fa20e20fdc9f703ca27e20fcca15142e036e2da883701b616dc41c41f7940a21fc50341f5944607a4512410593ce279443c89c28017002c4ea89e28017084c082820d135608044ce820b131a081c4be81f903ee07ec0ff820303ea002c6658cc91219002e005891a83eb07d44944203840624ca0ffc1ff128107ee0fd895083ef07dc4b041f9840a25ba082c20d040204041038209137e27044d789a91332266c4c8898912ee25a410a81fd03f225244a589451272041449b421592b215944aa4213841a080408089d113a6270c10889bb1352266c4c3897f10da2602108c9c3135a21dc4d7420f841e24d40f08936841f07e449c420d933e079c4d042018202082c4c54101841a083c10081fd03f2256c4ae89551292252c4a28939020224da107c20912d5083610389788417082c104820512d9082e103897a8413258c0018964840f25c40f18972840b07dc100895e83ef07ec0fb894e83f707fc0fd893e83ff080c0ff89308407080c1028cc9198e242a102c00b1231080e0fa8926840307dc0fe894c83ef07ec0fb893c83f707fc0fd892e83ff07fc1008cc7198a2422100c00b122d07fe0fa892483fb07dc0fc893a83ef07ec0fb892c83f707ec0fe8cc51986241a0fec00b122907ee0fa892283f307dc49581f903f6330465f890283f7002c48841f983ea247a0fbc1f703f2330c660890483f3002c48941f7924207d6418891c801720b448740098012233400541f38012232c00541f18012232400541ef8012231c00541ed801222f400540078012227c0054005800a217c00341e9800a217400341e7800a216c0034003800a216400340018002215c00141e58002215400141e38002214c00141e18002214400141df906620bc42541db906220b442441c1905e20cc42341bf905a20c442241bd8fba002a0ddc7ab001506e63708006836f1b7c00341b58db6001a0d9c6d9000d068e36b8006833f1b4c003419d8b8a001a0cdc5c1000d06662de8006831b16ec003418b8b72001a0c2c5970005060e2ca800283031484003417b8a3a001a0bcc51b000d05de278800282eb13bc001416b89da000a0a0c4eb000504fe2738006827b1394003412189c6001a08fc4e1000d047626e8006822f1364003411589ae001a089c4d5000d043e2598002821312c40014107895e000a082c4ad00050406255800281f3001c254800481ef001c253800481e7001c252800481e3001c251800481df001c250800481db001c24f800481d7000c24e800081d3000c24d800081cf000c24c800081cb000c24b800081c7000c24a800081c3000c249800081bf122c00440dd885a002206cc27b000902f613c8004817709dc00240b384ea0012058c273000902be1388004813f09bc002409d84da001204dc24f000102661238000812b0914000409184860002046c2410011022e0798004811303c4002408781de0012042c0ed0009020e0758004810303a4002407f81ce001203bc0e5000901d6071800480cf02ec0004063811a0012030c08900090176043800480b70204002405980ba000202bc05b0001015602c800080a7015c000405180aa0012023c053000900d60288004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10ee21d8842888b111442146438caa20e2313c651107117f62fe88368bff17fc41b430f861e20fa310c0010d81123600286e483e707cc246461d8d0e20ea30bc6831075185639f883e8c23000412841ed83da1eb2307c1e5017d0c36186883e86230c4441f4313862620fa18bc317107d0c5618a883e8863078c02f42a9855220f2015c1e10055052e0a58836854f0a9c41e40f583d203d20f7c1ef0861051e0a38836825f04bc41a460b825220d2092c1251069181e0958834825b04b441a43f587ea21021f7c3ef10810fce1f9884087e30fc4420459b83ca166a0e3c1c7107107260e48838838b071441c41cb839620e2300c2b110790abe157883c85570aac41e45f987ee21022fbc7fd108517d640088428bdb1fe442145eb8d1220ea2eac8031085173e3ff88428b931fec421443d887a210a27ac1e309e9171e345883a8b8b1a1441d44918d0220ea120c009092100f601e883c8413090410489ef13ca16044f3420993aa08222e1c83b0d0623ac34345c190761a642474127824e20d2149c293053206fa2dfc843103218dc26d45bd8d2e140c2aa45bb906e03540a8814e8b7320a41af45b794ce183453445b585ce0c8418c45ad874206fa10ac8370c0a08522d0c8370596062c30481de8b330fd4420451b8a36255a104c20913b90f0e1e18c908b2f0f0c64741ff83fe260a283c50713251656081810b042d014641e803900a20aaa1fec1d303a220f40ed825d07fa0ac22c9c5f9106d16460d688810361163e066808b035d16365c082d1170505160f182f30289161e55b865d157115965e9875317a902be41e82a9015e0aaa2aec61902d2077c2a7c00503b5152657a820d15e5149e5628ac7156e2ae4555889d1545148e3af884e8a43193c41c451f86be21d41b442ad855a20f228ec6ad0d0112d62a0868087f31a5434143ed907a0ac443182ac87cb107c1e243db907e0c8441f82e706e20c5a0a6c14d106d0f161fa88ad07d9090e1308465078108ee3a7874b109d08d612e83db078908be3ff8715107d084621280fd07f10836358883a840314542b541fb87ca210a0fcc8370b6612720fbc1e1096907d638e87190381040619f833b1099002e0fb824303ea07e41038a1303f608d4117800b0202080410689f313ea084411d89af13ce15244c0423b930e266c11d89af13ce15744c8423b9352265c4d389bd139a27544ef422f845e26dc11d8105139108d611d8105046a27344f0800b13e9090e0868a3c83ef29445278243147e07dc5204243840e283c125826d0467043451d4207848608cc10489e1040e08d44e7423393e208244ea89dc8413081c4e589c9042207f44d9420783fa08bc4dc41fd8466147428f82070412146c0fe451f83fe261228ec5071329146e4a984d312a9001e58080071605146659d80051679145e41e8b49051a2d2a22ccc030f4e3012203cc61080e318a1e1c3c3191a116464543c38786210a286ccad03e632ba11cccb5001232da11ac22f137a08e42838201133108be11a850d03fe08ba286c507132d0436518810d146220ec2ea8a32821b20d4519810d1081070e0e188388a0f263c03e89908a0b27944f3858d0b0e077a1a6cb7b171e2e445c08b8316ea22c45b64149907216cc354834c828b01a402f4075906e051403a814889ef077c279c1e703b513c6134829304a113be000828509dd13b638284ec89df095c128446d8f961ef21bdc37b06e211b42aa44ed8e12077a275c72109f613d2274c5610aa9139e28081e30e42141c1ec413f906e17ec0c5813f03bd062e41b849d031617ea272c2e105ae076a271c8370d6616b424e4077907201dc270c07903b5137e5e98bd506861d9441f44dd82d2049226dc8430ff223f4400421785f2085a0e6c1cd107111062208842813f0cb404f833289b3175441d44d78ade05e426ac57b03bd0ff641e81cf03a207540ed82d307fa2132261c16d02de06fa25fc83d0562011c1e483c1017a02140ed44b78d36089c41a409d813a076a259c841081a040c1f744b186f20dec2ab43fd907a0ff416a82b0895f05bc02f44ad880a0e7c1e043dd87b60f740ed44ab875e0eb40df41798ade05e42b544a984f20aaa253c73d107d129622a839d088d01de0e181c900ee128e0e981da89431d843b381de893f06ac43481ae880f101c420449d8bee20da24dc84107ea22bc1f7449987460fba24bc58f0b22213a24ac4fb0aa1124e30e8621109d0d1e3968346891f20ec2e8863f0d05122e41c84490b66206418287b2890f324c23e8c94890320ec34c84808787322c64683c3101e20fa242c83b0d5618dc34344838d321a0a240c83b0b9614a4356838888ff119418744719106052a237c7bf0f8a213a016c02d107911b6280883e88d729b454141d7956e075c55c445d8afa15fc1f544538f3e1e02228c83b0b961a2a227c84107521074216444d8e8a20fa225c7d70869112641c86b30a1e18f41cb443f8f6e23d43dd443590820fb446083f0885f157c2b28558885b0fb4420442b98ea07bc63b434397a60d0c5ea4427988a311c3e587cd03bd108634c883a88371ff44798802882f2e945dd4415981e07b460843fb992e0fea208c2fb06bd103e45b844288170e7421e4409907614dc414868683e307c465043fb83e2327a1e6c3cd107d0fae40a8813109d0f9622288950875)) (q (ReplayFast.packedGroup 6 0x220c0e447bf83821dc40fb47ad8d2a1eae2e5868c88cf115423347a9906a182c43e812e867b20fc12f833d062d1e861d1876a8f3b210c23b81fa8f1b176c248478b908611dc1eb44e989f613a41f04785892223a430e478382fe05f436e477f906a1034067877f0216049a3bfc835081a033c12b8763024d1dee25b861c8ee720e40e880d503951dc62ec85d703811dae39f88370ecb176c1f74763820606fa3afc4bb02551d7603e856a8eb71bdc37d819f027d1d662e985d103811bb617e80930dd91d5e15588a3055d1d5641c81d300f2071a0c0c17b030215c23a7c5010af215523a5c0fd106a1a5426c85c68e8b100c39f416188ee11f42f6415b82b60584190474381fa20d426c848288e3083430e41cd906a055401c8128839720e40e5887103990c7641b847106391d0622d846788ce172236fc289012e1b7a39fc3ef111617e22d6c39f0b591cf6067841304c2090c45f83be8d231a9434883888e7700bc04b80fb00551ca6065812c87af0f5c42147178312061c0df4713907a00cc37a468f8d4a1a3c30e470582a205541904125906a104c0678125110a049a37fc15102aa076a37ec071061d1bd641e826108260aa2376c07b00ca12ba375c22709091b9641a803902aa181a371c8350446030c09346e18806126236fc031023200aa36ec29b053a06fa36dc83d0f160e1441f426384c620f236ccbdf17c20d0c5e386d797522eca36ac83b0b961a542f546d3907617642a384908cdf30a461c425b983e2fec12d466797ae2fa232ecbaf1791195e5d78bc28cab2e1c5ce465396ba2dc228bcb5d16ed09be13785168ca32af4569455d957a2b622a4c24d154d148e5488aa68a372a445564245848a2a0a086c10d14bd14665228a5e8a1b043452c4507948a296227bc2470cce2f62123c2470cba2f12123c2470cae2ec2123c22d0caa2e7a116c20b0a922e22105c0070a322dca003c20b045a091c0038b248417082c5af422d898208b43298aea898312243288ad4891310ac2918abe8857093428d8aa8849b09342868a92849b09142838a84848b08f41268a6e847b04341228a5a821b08f40868a4687f320ec07e811b07f220d2170c2e10e0e1c3c16b84f68853184c0b3855c880f20ec2ec86ad0a7a1a021ecc72909f2078c319851107b10f0e3d484c0808710a402142e589120b920fec1fd0cdd083e0fe89d9041e10ac4f6423d83fa08f420389da856f0adc1e1466b856e19aa22cc4590cd51b466218c528d83310462946bf9886314235ecc4118a11aee6128c348d73309461946b797e609ca35acbd117c91ac65e78be48d4f2f445f1469b979e2f8a345cba517791a265d38bba8d0f2df45c9468596fe2e4a341cb7d172919fe5bf8b948cfb09445b4420595be081233dcae1040919e655a8ac88cef2acc5644675956a2b2a339ca8b1539002e0058a7a8ce3002c53c466f93b208f20fec66f03fa26d2337c9b1138d08e6652823884db328c11c424b994a32a2119cca31951081e1038a628457081c530400b840e002c532420984562922103c66f046609b41258209040e2842337c22b149919b61158a4a8473329c11c41f1993207c21e1cc89078519ae64383c28b2f32142cb46699906165a15bcc5f056d116662e82b685633164158427598ae09d2139cc0104e509c65ff8270882b2ff420a84591811105620a8c148ccf2f0432ecbad0caf2e6c32acb850a932dbc28cc20b16b509465958250849f2ca41274249964e092228bcb23048d082e00385170a322c841058b308a33146459f45178a2e2d32102caf1040908fe577823e84632bb4118426f95d208b2003c65304de001c573854915ed001e0038b048ca72b44328cabb0a472a9428dca8f0a1b2a04283ca6b049b295c122c10d148508f64f5820e821b10ac086824d048a28244f4823c821b043451a442b93ae101e4d889c483ff25140ff4277928607fa11cc277047214346594239847232ea13bc277080e14346584407847232e215bc2b718e6101c63442b7885631f2158c2b118e2101c63342b1885631ea13ac27518de101c6324275885631e2139c27308b23032139c415183109c61388459181509c620a8c1684b7096c22c8c0684b71054609425184a2096c1058b3884b714645a342518a2e2d52127c24f04a2082c59b42518a322d12127c51716a50926124824f04162cd2127c5191685092628b8b50848f091c124820b1665092628c8b40848f145c5a74205840a091c2a48afe848f001c586423f84ea08fc2a48afc847f001c585423184e608c42a48afa8463001c584422d84e208b42a48af8845b001c583422b8456096c1048a0d049108ae0868a38841f083c1278247047e282a107c10d146d07fe118850703fe08b4107822b0a3508be63587d518d90276000883d0562011c04e825083cb115c2348465045d035e4218473056d02fe0f2811101ae02fa26fcbd317aa137c291446d8d9211b2327c0010dce1b2c360405f83c6019402f44b590761ab425a44f1800213c2325c37906f5192641d8829096913ae0f184ea8a4b078c29284ea89bb20d401c84dc895f078c25744958a5e12521f0c1e307b10ce61ca8338801300241f043c5878a2102095c55311aa1562094c835025221ec09546478d7200243ec87a510550e261c4883a811f079c04745fb8bf620da221c4431085) (q (ReplayFast.packedGroup 6 0x23c62e288f10c2d22c65c088b11705199e333825a9177309c6154443908610f445d84428df71e7c26886fa92231e7c2b5490f8f3e1e243c0412f906a04bc432812c91bb20ec24888dd0bd50a36146883c817702ec0ed405d835201740d7490d90722a842c3890b95562b02401c8bf100524260aa813090bb203442e44a383a2128a475c08f03a620e22fec8370b521f4c2c988eb0bf90e4e1c98838920f00c41544527958e149c5508aaa920b0bac23b84a48b9b133c2e684b903ed197e32f866103bd0d461a8883a8cc72adc3318ab8914320f415688a105550ff61fe8903880620f2474c3e703b61f2c4744051815e01440ed48ff97be31345f78c3d04e223f645f8c2e8a8f20ec2a388f691f71834165486b907e0c5c4358310890720ec3ac848291ef039407088f710750ff61fe883c91c71ef447187b691f31a5c281855091eb20d420688f487fb1d5c01b83fc91ef1a543ac86168007000c1a481da91eb00ec09344a9907a0a0425448ed8b9620d2474c00303bd239e41e8261097d030e06188db844606a246bc83d07061f1246ac0c70781086e3e9821a8dab1b5441d48d18b861874106814e8dab1aa436a47eb96da2e345ac865282d314ec3f5416794ce29a40b3816903b513562bc84d4860f0984183460b907a098420182a88103049c040860a919b15bc46b8572919713442b747ad8d5a1eb2205c84308aa102a464c52d0aa9231e20182428737210c40c839a91672754082430d907e22cc18648a5907e01c44528465116722cc18743518a820d4243ec1e903bd217e41f880d10bd212e41d85371052170a117c22f109509de29485c6817308bc43e827717222e8c5c580b88fff08bc3ff46b790fa1ada12dc27710fa096a13ac22f04e9105643e84148cdb0344336426f901e09ba003c0d1101e07fc0038b768493203c124448981a207fc2448ad8849f203c127467d901e19f2115c0d1045508260688208821b07fc068810c840f0344103420b81a2203c0ff820a8a9303440ff8548885703440ff842a848f07fc40780d1048d08b60ff80d1101e08b45ce450d83fe034428644c181a207fc260424581a207fc122423d81a207fc11e410581a207fc082424d81a207fc1268aac8ce7002c3394459845e116215bc22f056d19ae117866a856308bc15846bb84ee1aea35cc2770d7109c643e827084e721f45fa8272918b09dc61048bf84ee308a45ec52f0a66070201ac127006a04b245bc83f04c20dc4173830e8a3b147441d48b583ae2b12332c0f1098a135a331c6650cc6077a457c38d06bd0d1638f8721038102c61a280b103b5051e0a3888b029d22b641a803b04460492455c83f05ce0c841e642e197020b845c148a79082109408c842c90bb1e2442e434b89a21f4c37b41eb956e07ac55c4345868a0d2c426428b850a0a2c0df48a5907e01c4232830c87ab210c23b83d4914720e440c85b30c85227e41f83750799226e4f3858113c9225e4d6852d135d225641f8bab068607f2340c83b0c6e20ec24286ab11d21a02449c1ff01a208f423582450b6e2952444c3ef118a0fc2185c263061601cc25341b180d6074c0d84885819e00ec20981308da308bc61f86c30da219ac158887783e219a41fd88788c4f189c47685208ce30a241bc837f86fe0d8a005c0d10ce22214529887f10ee002a442c22b001521fe4198a3e84ef210460d83a31839034650280d1140d07fe43f81ff097a09da43fc835107a09dc01f81fe90fb2fe41c28bf690f332ac11c48778412081a43ac53b0a1e13d2439c5b7148121b641a802f080a033c093472982a21ca20d1c1a30f7521a61ba836a8a7f14ec29f81c0805700bc01548638afa15fc427485f907e098c42ec503094d113646a844c90b701cc28183cc8c2b06dc0d986148ae3077c26384d6808b15e42848570805b00b4022802a90b3143c1f047938afa1a7c2ac43858f260e1441e47938f2620fa42bc03300550e1e28a838686bb0d7441b47b38d960702302c8370c0a16a42c941a383461eca42ac40507dd214e1c6851e81732e845dc8bcb0171214630281de909730fc36887ff0d87313462783cb186e30ea310c6c30c410596533816514d1197e55b865f1571083e2db8a550a0d07f65d98bc717b504160fe8105041d21260de884e908f2d845ba461b94ce186c5344845907e01b41a083cc9067299c0ac8a68869f2f4c1a78bd4906330ac61d4117906e07e42d981168bff299c30c8a688b4f2a3454a419b906e20e42d38643033617fa417c0cf0351111e22b84468cc32adc3308ab889432f4c2508bd4833b033c1e3418d831a06741ef482d94ce184c534480f963a098c58f459d956e198c55c459b8b3a166a08bc1170bfd02e635a86d90d6e2fbc35c8271101d02de05b80b903b507be0b181ee9057077c16d86c70e9120965e58bde904310742fc481180961cea407c6bd18461ffc401cc2f100330f462647ff88b20ac40f8866904660fec136465b8cb6077a3feca9515551cfe39f88408ff713e427a47f9833a066432147f58aea23642b7449b9082101424d47f18af2142c2b847ed88b610f23f5c51109e91a8628186a10aa11eae34c87aa8fc31c34385884e86f70de42bc837a8fbf1a5422847dd887611dc41c47db8126025c0df47d98faa0fc23ebc7d5084a1bda3e2c83d081a00ec15441c9838e) (ReplayFast.packedGroup 6 0x14c420b410d912e04322a4c89712d61522215c89712d610aa123c53112d6225c3ee82468a1b225c28644c1912e25ac2604245912e25ac1224105912e0412235c96b08d509364b58897049919ce4b58672801725ac0058a8b153d07c60ae81f087f705741fd49878a622e824c2c96b151126064b58a8686db14c45d1421f86da21341c58368817b180402380bd0945054e10f81530259072e41e81cb0c01226641e86970b7a2604095465b8d9a1ef2222c843088a226421e41cb870a072a32cc6590cb5260e2818697107a14a426a85590b7a260601f897f870a0aa2307c0cf08ae0f02069c0d30c1d1fc629487a30fe215c2116c83d06f21f12105c96b0a62225c1058655090e08b243bc15d0cd621da4bec1d7154125ee41a80c9025e021c0d74979908607ec0be82a492ef2b0c546852292eb25ac44b850d08d621fc122455d8aba08c24b9c0db093925c6209812692df1e7c46540d981b2022c0ed496d84f21d5a1c8c39104812506287895a926305e44a042a7907a104c153452790861c6c498448791622db20aec15d1926207c64a415d890e20e20adcab10a4d04060ad815d0201119e22a884308d2119c48085ce92d729f40b98a7e916b2104206873e8c7320e45518aaf116905ce41d863902e620e24b4c84305f611dc315496790860bc42054881910219e2315c8430c5610ea4b2c4a30b21258e23b894a92c300e416788a0895300e4254495f8b5a0fba4aec8fd1879256e37386e90381241e1c189068ec7042c3b148718ca209ba01fc4bd007e20d20e5c03f0aa101fe03f808b0395173613086008a6b14d437485cc866b0cd443883368373067c0dc88e292b32adc0ec8ab892af2a340eb8a951215255622b81ae92a7033c4a9419d873a115c0ce4953844606c21bbc38306ed1716420839d0899031e29b85c4817f031c05f423d912e275444d823c9167225c4594951952e2aac3ef494f8d462de24a6c455073a102c44c8444833b10140ce43d788ee0bac1eb432d837e01ec196494b873a0bec223462b91861102314c6290c5607024a4c39d0cf1220631c883a8b8b1a642e2487d8a2a1d221e4c40d07e10b7e088811905bd08fe1318261047d0dde41f8261114908d612e823511020f221b6c36d06ed1d861a4876110f9251e41d86970b8513965c084e5170522761188ac115ad21765c08399170508fe42e883e818b03141e04061861e018418b42318fba08c2102c7dd0cea2ac41028ac50cfa2b6c343823f082e1a8c34d8b790d6e2e3c35e8ba3113a1ffa137c7dd04dd25163ee823e8cf71f7433d49438fba0812105c7dd041508b63ee822c921f14ac487487d90fa076a481c903108109961328610845f10541178c27185525063cf875a927f20ec2eb84b487e710141f9405780ae01640e145b1903216c40d1493d9086203438a85f692770a54401c42508691a265b08b7b069a19fc5d18689176e1a6c5e586b717be1af449288030ffd0cbe421871b065d24e642188290e4617b243ccbb3179a1ad435b86bd08b207c443c83fb0cd20ac46268c3d11fa249449bcbdf0db224d62b28bbe8b4f2b1429385870b4d0e8e1d18840924320dc37489208c3f299c30f8a68919f20dc26886ad031520865c0870f17051f7e0eb8ac08c6321042e586310d1d1b56311883b0d521b5447087de8cdf312c613866e85d3311462387cd05d1113e4208821110e113a378c6f1027d021604283c88ad714442b54631881a20d20e7c1d5039e21322c4c6310c6607021c3c387119e1d3a2c1c5830b12109a3eecae5044e2b8a103c7dd040e223c52e4207840e29d2447ca6714d229544478a528a632e6417f8b9685d331141748c46842714c4109408d835202340d5443388d210cc2fa48e9907a100c12b82a88fdb210c13d87ec90430ea441045398a7214f40e048c589f613d245fc83d06e20984023489d976e31345e58c3d17be249447e46b985ce0e3435c48859482146441a8a7114e620cc52985068d7309fc35c486f906e13442ab46bb8a521a321bbc37710991ae61b883688aaf20dc35981f8870f14042bc855682c71e8c1c3415d82ba058c1904315907e0c5443783168cf3210c22b84428ceb19e433a8ab715722abc551889d154109ce13986ba849309cc35c423184620922115c22b14e91f761038a768d7722fc35d4415917e30c2128c41517ae2fb2127c24f101e09445b5476b849e2d9a351c24f16c9105620a88c484e32fc41384227844e1a8c41a46fd907e119437e427790761ab413b47298e5220d2332c0ef0cc91d1611188848e4b14a4352857d0add1a463ef883a8d1f1dac420462f8c5a210c31786230fb91856347883a89e31a4441d444d90820a243a243f78faa0fda0b4c72502d10e6638384e50e1e21f2174c3e911d106de1cf82e904b213c20a3c147106d06ce0d9883f036e113430a426b87320be413584ee8f0b1e1441d47578eae20f228cc66d0a31189e31388389267205c2ea4931901a173a497c81b0b9d24b60d3892b819e20d2494c841059a249e20183ee924b2fbc138492389a21272490c4cf0eb5247e25e82a8923b1c5442143e189f60f8235bc6b70d71246e5ac8b60923308f4122846b1066294a48bcbdb122b23145f584148927299c2498a688393072441c49138aaa233c2ab48518c122142475c07d0a2a23aa25bc83b096e)))) (q (q (ReplayFast.packedGroup 6 0xa4413443979072206441b85b3072e228c08b81a382f6068a0f5c66103d610a2271c8370d52150426884e3128224c23fcc89704151eee31b85f683471eec0d187f903bd257e33882890126025c4af49d185360e7c1f7446189a224421bec2890c6108e6230837c83e307c411c49cf90761a5c29b8978939b20d41ce84050c1d265e0c481871251186634d89968b2718642c949cb8d9a1e8c1a549c989a205e22b5c6ad0bae1dc429c856a938f1d8c1f745fb81de17ea229c54108a526ce5ed8270916b0a2445a4931906e1ab43cf8930893b20dc356849c933f1dac5bc44cf899e20da4c4c8370d52176426581f8892f279c24b89e4899f1dc40e084cf0d5207e2116c83d051208b232cc6230cb2193232dc053037d09b640b865a846708cc1364985907618b434b884a930316a43da49799076188c35485c685af2d6441e89ad0fbe2e045c182d70ca525064a0891081af11cc4bc80d6824304840ef49638d2e09da4b0c1050a0d250e5c7894c87a70bc41e94877935a1f7c41086530cc621c20b1c4d10d66058a13acc2d1876313c15882b703e208e44cf82750796312233dc95110ed146e5468a950a3626ca1fdcbcd17bd0b6662483fa85a7073c16c82d2885310a45334411871a104207dc83501f62622127c67b049d1a2e4a1824e8cfb19ec33e424b928619f20f8c1f1049508ce0f8823286db0db4345495186da2ee24a6c36d176d08ae1158984840f081c4c2494595ba251240fca73130111f640f847d107121d643a883884f709ec421493b92c220f2483c9071079054e0a988348e3b253442143d787ae210a36ac17112c5194649d884089fb1c7427e454f8daa20ea026c4d300990cde2a7833681b3018c06c451392a20cda137c65104dd0e4e41c86350a261aa41c94875954618e44a88adb15ae251443a42b5856a0aec28f480f901e311a4e2c45708792706037808e934f269c62247c38f86311a432c6b717be21920e5c1cb055926fe560855c8a9f153c4a8411f823e04aa169c2d3094517ee07885fa89130bc410c4231891208c24cbcbcb132d09ee22a827b0889161e5e68587176520be22b882e90031af440049b788d6146a4c3cc2b0da119462a481d70ca11276265849c90c30ac41fd46279072207428a86b30b66189a303c12d10c2181a442c88513011f7e5c689868b2f09fc429454f8a9e2b022c3c6b917510fee15b827503e2165c12583fb0471153e2c38aa283fb07f411744f3936e09ba0e1cc45188e109c1f483e709e504de09b81c283fb07f448a41dd8fbe20e20eccab71572198c0ee81d90a9d26f63688c27185526ee20a8c3c93730aa44bfc03f0aa111b6236897e8e172e043858b8285af1c1c16b826f112e26de2d586508d132e045c188210d1126d6365834a90c71f04431411d823a154234fc5030afa1a7c33248b1948220d441b8a55106626aa3f5c98711621faa4d9c33703ae2b024b8c835007625c24d8cadb128926be03785b492ab033c4aa462594e22602196c217065910a62148a6889fb13f431249ad9716261a169c2d3039d26ae283846a935305f40bf81be90eb1a8c118815c8c4b189443a42e98ece0ba24d3c995188d265e5ef88ff8d6e24944cb487b977e0b840018b8f0d360db435b8bb70d7a2f2c47f41ad835621ec0d649a588d62a5a4d1c6cf0f7926864ea889b04991d8635689228b5711ac29142678642099a2bacbd317aa0d3c3b0443f8b561f3421f45098a1215d24cfc59707f526765b18b748ec31d9c3b0497392e6071a4bbc52310e124365c589871765225e5338a6902ce079c44b4337952e0cda47fc8ff0ffd13860198126866f2a844868aab12ed099e19b833304ce13824cdcad7046126664e189d51136152243bcbcb0d6a1b6435b8865924a1af447e8c3d189a0ac443b46119086162419742af855e20f2134c2690c210abe3008865055d1306260826e932f1af447e880190021ffa4cac3e707d2076a4c5c5390382235626681f69173115c46a437d86fa07ca333c6530ca90d8e41e83790551091e4c588b906c503460688247177e159433349938ee601da4c8c8130ba9263e5c087e117051b1625d857b025518863628620815302a4154498d923e154210ac215106e077c26285a08ae31b2438386f8857b0bec15e45018a0219922aaca530ae220da08ec11d0aa9262e1c2878906c1262601988570272181a4bfc7a7008921ce11385c68ae314342b84363870a1e241b1485985f61e72055c0ab10b10d265e9834917a915c6235887303fd0116022857091b303c42b848598152049a001cbd317aa0d3c00184a08c2713ec42c45fd906e184c2fe48978c2618640ef47f18d5a1fc2332c897107915d607b80f309aa15d446980448bf7135433284c511b215d2090c115024217ea0dac1b509a925ae0f381de9233033c27b48af85ce0a0a44bc12b007e21e64bf855490930bfc38d88ae901f1f0c3e4884e8fbb1f2c0ef46898e0e077a0ddc1bb109119be61b8c3b0cdd19a633483fa8a6311a41e044f788d20f020aec53102ba1a2212dc15d10f108be0ae822e83ff25ac44b891881a314c444b896b0fba096c40781ff01a213dc5f442058a62057410246d182ba1b4205cc53102ba02e2449c96b112e224a3ffc15d0ffd19562988654800f25ac44b87dd000d122644b896b09111a2e298868a882f) (ReplayFast.packedGroup 6 0x2541c883a30b7e20e40eb8a8d0522270c459866d040e2a645518aaf158a19cc33a8b590cfa20f42c6804b0a521a6436288c106f60e5461b889b18fe1c6c399871517ce2ea45df89d5021a19e44ab89450d461a1420b8c55159a12044cd8a5516c225d41a6852310e2145c4d68c270cf5080e04a830907220e8c2df883903ae2a3414888b30cda081c54c8aa3155e2b14339867516b219f441e804b0a521a6436288c106f60e5442184250e8608e426d8a55102e205452e8bbf0cf2255c4a286a3076e174c2e8834513a62b343c28c27101207544cd8ba904060f8427d85610cc9080e3528c55108617442e98345186e31fc3ac890f0d962f9c43284a10aea137c3e080490f9e080c1ef43b7812a1a644dc4391889a20f21bdc83d0386109c1bd8046852302541848291074616fc41c86ed073e17c4460842507e10a46184809513d220e402582910dda278211cc6ad0f5508a6200822904710e0606788da865f210c18289ec861319440888119054a0c2422b8173073a10f431b86d51071021604283c0861302544ee86bb0d561b5441c42df8d321a0a163c5370e85080e1068202855b0eac2e4429185f20a42150c79912b61e0214fc4ab0f39087e1c682fb06d5083e4d487ec83df1aac31a878483571f6c1b0415d8c36187c0ef409b90a2180a04ac425052a02540ae809b05fa17c421a415d812a0a5421288a7085a044410b40df8902295204ac095108623cc41480df03560e8c14a8529138622cc33682070016315463f88430096226c4ee8651073e0e5446080fd0be230dc56689df147e2754355820f11262a8c54d85130cea18e44a2899b049e1dac41e858d0d0a05742c68acd1136270c449884313be1aac5518513133620e429486990d8a2f9c63f85650e2a205c613893d0bee2a340eb852310e22d8c1a6836d03aa2ea44a686a70d6e0e341b4837b084e1af43ff8c4d187a23f44928bdf0b0e26b45ac851682bb0e341af836900b21a64362837b084e163434286b91752105c1c28bbf13ba277c3558aa3107208342408a55147e2b341ca8c371182226c4e18be7052a012c0eb8773184e07bc54686a116b212f40ae82ad059e15d20f7cbbf1126148c4388b6316f602e4003861b10f5075639c873706e2247c1c041ab889a20f206fc095108620a414a8852812b0e7404a8295084a10b416f88a71052012c14889a91389025614a80950822150c1ce869911e60a5421289e30b8e1aac36a8838812b109417d844480970a54025408d908618b4414832e80970254046804b108614a42e0871b0d32109426c89b90c82243a025cbe7107a09845d482a11072075c551804b138622cc3368207012a02344f7839501be27cc5468a99155e2b1456689b11086120452a8a5d0cf2255c4cd876b16b22d841a6894d001619dc127858d0d0a105c44d8c270766311461b8c7f18aa096c4d6851710e227544ba852281bf025442187210e3e1d6438a8bbf107a09845d4858d05422a8c41c81d70096270c459866d040e002c33b889b13de309c1d98c45072a30dc0468c7f159a12044eb8a55151a297454c86790c72255c4d8899b13aa093c3b589750d0a148c20b887116c60d345ac8517135a315433d404b93de0e8415088390132012c41e408d871a0a8441c81d7154627bc04c83a3012a31fc42184251052208c4138be718aa0e541d083b9076e0ecc1de84d90ca23114613811901fa17c410b84c3159a28fc37685b906d208244e1854300a627541848385040e226c4f288b309e2224c0058773041e144c33b8a9b0c722514127808d06122ea461b87150fd22efc41e825d16b221d41a7800309be0b1c3e787c11345023642f808d035206ac06f81d5107a0a7c12e84a303de087c23c839085431aac04a8843084a13644ef429f85420a7c1f889e706d127ce421862d13e320344e949ef889a20f24f6c81709b502fe0b680be8adb15cc46f856c93d706fc26180be80971bb402581be93d3210c2df87b10f5e14e434049e785fa17c235dc6990d7524be4218637125d243e4ad890e82bf057c0ed49e5841a277a432cb61069a2dec4a6867f17960db435a886493bf1a642948388858f076c13c8049058d0dae3ed837906d50fce07e83f289b3136421a49db8a82276a4eec4d90ca1276e31186ab0e9517c608c89dc8407036c2f882028cf3083c314c87f0c490c0e62a82b080bf05fc02f4095884a277c2228095073a19e4181862913c1111622b839d0a521a64222843d107218a4355890b09b210b2485c1730b8d0cc60b8847706610f2607e83c88c5305f40bf8292893f1a543148616878f242c4cd4211881a0842107c5190c4a083c40f42018d560802045c0cd093e022c1e345a583a2276a2cdc5a50b35278e26c842c93c3109445389dd08591f0e3e18c4493bf0e7414a8699084a10b426c852907121aac36a883893bb04440df49db819a127a025c04b0dbd27661c6836a93af18b434a89b893a7173c48085c89373185c46f85ea90431a5c341c5370c2d197e5b686870d062e045c1882116f21c1c351865f12832b044a248e58192076a3dcc7bd11ca1ee2399c83d0e661cc41b889b89263160405a4527908620a429348d5924a15945ef403d807a2352494cb8f06d923d61ce849a914720d411188f4912f0e744944661906e20e42d98117034714840d186428523)) (q (ReplayFast.packedGroup 6 0x19bc4c541f7899a1fec41e86e90e06210414486db0d9a1e640fb82d1081a12e441a47038e0620ea40ac28910811c0e41e86e91082174c41a840d0bb220dc07e81070d9a1e643eb828907e119be41e84b90f1a20d2187c83d107e0984151830f00c201a42d688e685a320f437b870303ee0b44337443982e610e2408c8170a8a23bc2f6480f935a21dc3838b808ff7038c072853e8fdb0b9c4344439887217b23f4c07913811f462c184008f831aa4228429990820a6445347bf90820f240258834864f20dc26887d3064d1eee113838880131f4400447a58e4213a23c6c28907910d1e49f83468ee720f414488be80131e940044741907a0a241c846f18ab20a4e01f883c848320f4147871283130e3c1204187830e0624149416b916605aa0ffc89303fe20d22eec9c51085079622b81e5108508ae0e084cb0f7d08261158a67040e08245208a3f111a29a225ec837106a03fc2ee40a18a5a0282020c835097a010210ec83d007e087210fc27f043d09164af88408463091411842dd848a0b72377c6ef0de1035e06b8842828b05bc0a247338d3220ea24fc49f107d0fce1f988408a27144c41b43b98d2e0ee21dbc699076d19164eb883a847314a411c42df85be20ea198c3311085185e4ef883a8b4f208441d444592c620ea1e4c3c910810846140821087a70f4c421443b916a210213ac2750889103e421840f0875106e20d8842817f0e8405f4297852e20422aac83d06e21c4a2a2c9331085007600e801902bd13d6011801f02bd12de41d862d0d2e26e21ddc3bb108110b601d86e287ab1cb43fd41d590520d1c0ea43bb851220f219ac3210669051603d8144835b014c02c81ac8487033c209824283df210421688870bf1011e2018046828321041cf844c821f1df441d810f05be20ec0f788430c7e19044ad410f9076172c41b82651076174408781ef108621040a0877d0eda1dd42a283a1073e1f6c373895b12260eac27a85610f0907be41d81ef0b9620dc2e2883c83df20ec3be86e70dd207bc1d582de83df21041ce81ef10720d6c3ce41ef90761df42a283bb0efa1b9c41d854503de1d621ddc69911e10dee1bd884282831df40a088371076172c34c835082d715542d3414184ca05ac322814082d720ec0a086950a8a1df430b85d109f2256a0a0c16b0a8a0d543ba835b0efa01cc0b9883d0dce120c0a0874082d71ba437384b707760f5441d875902d615140a0807306b61dd41aa874110790f562a2877d0e6620e441d835b05be0eac1ea44fb89f6120a3a0c8c50d8d1cce41d869911e10ab61568842896f20ec3be87750a8a1b9c25b873312b6120c31f88c3108512de03981a9044e1b9c41d877d06b60d542a284b7107a01cc27d86c6896f256c3ac848f096e210c220847710711cce1d1816b0e8213ec41f46d193a6210a363c83f04c211fa132c28d12061cfa129c25304c91aee232825909b11a8623781de8d0703dc33c467b8d8e1be438386008cf313540ef850b0ae519be01f82aa8cd722f41c44547881a228224fc06f06820c4a21ec43d11090f1641d88290c5a151c24f4111908204441d783c48ccb2104201839d0e7d193e42188190f7518d641486b88b9b20f420185cc8c0f31fc20a88bb0da117566268c3d11fa24941a18bde8aa704ac2ac855300e60e1418745c9907614a44a345b98bb620ea2d3ca53106e20d451f85b713550b76118899a85ab2f7448a41cb87da072a169c1d103a60b4c16a82dd03b512a641e840d0032006c2544587860a07041a3864e8a27054406a814c818b101406244bf80c212fa278c0fd0f1a20da1f9c42507e5137e41d87710969012641b80fd084a012226cc0cf0959111661b8c2d187619bc6278860887b19b441b8a5514ba19e21afca950c722ac42d343378a5a0d7a18cc835080a033c37f80fd07bd09361308318846322cc3368a5d0c4a2a5c12683370461059e62682b102cd10c642080fd080a27421ffc84101fa10641ff83f088571bb41de4401901e31121f0c7a30a161d221efc60710690f061d1839d0bed0e060328380877b16b44f5425184a2261a0b3c66b0cd208ca0b2c0690861057e5338a6902ce20d42db883702ca057a1dcc2270d3224b21dbc835044e033c0934391907a0dc4305437b8c6e17b218ec1730c5a06b2184c843102e24e20aac835044621b2024c15500920c72148c8971081096e54688391546075c4bb4231916619b452e86250a0e11ac28d8a8d085608c44be855c812b150c1c4404b852a0c24421804b0c5a1a5404a89f30e3e1c843ac86170612210c025809513e6150c42442038eb2275a0eac3ab02c1012e18488430406190431f809507220e8c2df883903ae2a3414889c3116619b41038a9915462abc56286730cea2d6433e883d0b1a012c29486990d8a23041bd8395186e226c63f83b703aa205c5df890f17ce275462a810d159a120433c89b114aa255c351897513361a142918b6110e20d3428b836d135a309c33d41d5876e02541848391074616fc1018291108620e4320863f03ae2a344e188b30cda081c54c8aa3155e2b14339867516b219f441e858d009614a434c86c511820dec1ca8c37113631fc2ea8c2703aa2ea462a8acd090226c452a86a314ba1a1433c841712ae266c5b0834d129a243c5f3825b135a145c438852313aa25d21dbc3091086) (q (ReplayFast.packedGroup 6 0x5400689a90701133e41b87d3099d111e0b884468edb08343c2476190761dc422245b58b6a20da3a8c841083e0f22396c5430711103e20788428bd717ac47085c68b33101407e85988ca720ec29486808c7b1fac4d642a383a60d043f44219802600341518218857b005c0078013108612ac15e4613935a1f7c24386528a7720ec240804b106d118629d850f08c111fe31e861288c7207443e4373907e01a423f422588d2115420d41f388c608941b981f28e5303f440145278b5a126a046c843011a24042934713860a210a387c28d052a272a381c01f003220fc1b888aa881f0ea4207416791fa059a198c45706611bae37589cc83bb13440ee46eb84c6129a24cc0fd080a1262367c95303b51a7641e803b081a0de414480ae8d2720ec1d584de8d0b1d8c1f8467f906e294c2db856a8cef0d7c4d843e18ea20f82064c761106d020e41a80c9010606ba0b5c16b0a4505460a88836886f0e8c23e8437083519be349869d109d195620188408c3f19fc342848716f117d626887d30bae1dc42f0c79f0d96256c37b45b58fa621ba283c8b30a0d15de28a81dd8f4615da0cac1dd1335063e0c78195024d15ae52e862487670ecc622455d88ca16922adc1df0e1e17322a4c1c912e5146e41e837911d1011e023883c89f7150c11188ed0f750cce41d86ad08a10af64218717057908d611a84a280c7145c031414f955e2b12031c14f10ed016e02d80630665026e2e5809a89d3187c337433585ce0cd226cc85d1359130654681d70981125607680ef11b10f461e8884088eb0d0c41f44718d32244c378838505550f46212828107910f3e1d187d5079e1ef206dc3a301b60f443db446b88fa11dc2fa415181aa054438140878f3620dc35689cb08c2134437486e70a2215ac19381c08107020c043812c887b2044421440f908611d4207443387460c221fac6ad0bf50f162a481d70ab900fe01f855286ab1cc447c434d88fa10ca19ec835019e25c2197c83508260cbc41a41478202051a197c7290e0a0c8401c87a8861f01cc45542ef924620da16fc7d507e90b1e41e838300761bd2138c6f110f102a641e83830151096e41f82e7067909461828810842300e448440d3924e2102060c0c101a5080e3ea81ee838b0a043188837084a08444f188348243233c090419380fa0646356854108c105b64ad87990ded05a6163883a82c320f42068281127504f60bc856f027a077a0abc72b0e5a20ec3ac83c482a720fc23482610619053e24389ac82672dd44d6880f1705049614088028163080c41d4029805220fc38d884d106e20ec2a0882902e620f4058837906aa1b6c163812503221704074890e824b100c0b6816f059a20d40b480cf098603ec21a40b1805220fc38d883d0806213441b816d02de0b344488171107615044148173016205bc0a785ad109a20dc41d8029107e1e7c41485410e36049441e840302da05bc166814f037e095c30085ad109a20ec2a08829106e00a441f804b0f3e05cc3c286a50d5e1c6c0b8876d0f0e04cc40287e105de1f3c38086cf042e13ba099c82902e61b42092c2650f0102c641a88ad01fa033c0e681530f1205a426181e10066049428d82a9015e04a41db86eb0ef608940ed815708e213a4197830502c201e40e281350266062442b80b106ae0d6c1994169906a05cc12b860909b1053e014883f0f1220f4201816d02de0b34014883f109a20dc41d804b029e0aa41558ba916b22b340eb8a550412002c2a088290d022a8c33b824b116621944d886a316da2de433f841702321e7c0b9871b184e05c463f8781021e00b441d8541107e1c6c414879f0f023154373826316b22b3443289b10d461e1435286af0d022ea452a883d05be1a6411f84fb090610f4253852502d2266c40488050ac22efc5b087e10ab60d345ba8b83097617942f0894d135a15d451f8a6917962ecc353850708d62f7c5e3825b04922f6c32982710caa23f432b825083231e1441d869909d2120a0a7c71b10761504414803f0062053a014c83d080605b40b782cd10761504414826100521c6c1c88371007e064441e816d02de0b3435d87130985064641a8191120e053a0c8c83d06e205b40b782cd080622fc23282610b5a231c0c880cd0b69053e3c485c10d321254487402988ca20f41308403109a20dc0b6816f059a20ec2a0882902e621843c2820d072222fc1b8830f005200940c983db077e0354044814e90c320f40b6816f059a20d435d85550985146e41a840d02a204a20b3cc3d0d7e059a21ec43d12ae146c4308aa290cb2954104843d1536056c31c8a9710c31a0445841938322064c186484d82da05bc426485184ae1362426c83d107620a40b984b50b9620d420685410b86089c2ed82cd0d1e138641a840d0b5a033c2704643851a256c1bf43658f4e1e7c1b2437786ee20fa290c7a3040109a612b8268885b10b441a417b8c8605ec29048498a821e7c0bc48218b5a11323ffc67102821f6a304c46908ca115c41f871b0da1131641b84c50c120b2a3fdc7cd13011c0e41b814d10ce053a337c61b12d6057a20cc41908462132208c2950821032e0a880cb0261175603e8515038d07de39187990dd21fec0fb8781105220ea25cc4f505c10b465d98bcd0d6a1adc35e85d50ffd07de0fb87d3106e1f5437487031082038c07080e51076) (ReplayFast.packedGroup 6 0x16ec05085030a4a033c4f9880d09721c7c12e8043096e02c408386e501560c14378846b031e01da021c697015a210446f856309a617cc2b38041041a1aac41c867f0b760284021883c8427210c40b893c840b2efc43d89590409018e4e189d50cc613a444e899904de2d8403183fd17662f3435a80a9926e23fa051c043115e20fa050c83d08060a2441f8371058e09843b9830f04e1010e1448671048e16f2020c20d0d5620e4420883d0b8a210c201828911be1a5c41a82130a66170411f883f05ce0dc413087730722247c054802704e2154c020807309f211a402188ab060a028c06a846b00ae028211fc843068a27ca109c841107a171410988430a4a27cc38f80b0842722bc41f414781aa051a07fc72113e502b641e80ad108603fc1468664821320fc5d582d0815b20f407f85370ace0f542b1877502120c144148841051a14dc34b823f0dce171430886d1107e11a41b8830d0c1601cc05686f081ff20f41d488410ac6084c41f80ff106a100c1308843105214dc34b815705121b441b884670c16247c0a982e7015a154a1d4c6ab1072084c41f82eb075220a43c543a9842620fc3558839107a210429b83f90df9090642083a907c9084e3c480ff106a15a42b38213107a1c1429b878904821aac41c8477090620a442086770c56199408c860e89071e2429b84530e32120a382c84310521c6c229460f850e1c5a048c40510860e742c580910c1d169e420839d10a9090617f878110520bec42140ff908220f407e80ff105219dc42140ff907a03fc3c4853709a6158c35585bd1072023420682890e76169c34786ed095503fe41f82e701fd031641e82610482031207fc83f01fe0dc441e46fd873a265c48241138226156207fc6fd01fe20a43c5883e8dfb1aac41c4315907e098422a831681ff20f442085a7081a03fc41f8261062a1c1437e80cf0d8e0dcc0d085ad006604c237ec243107d0cc619888428a8f151c41e458b8fe6210a25cc83d081a0a24116827083ff07fc4388b59107a199c25c820a849b119412644438d5a232a1a8c9c311360432063c351018e1b5441c40c79076042c41a811b023220dc3548351018e20d41ce883b106e1aa44708829088605cc228444388ae110a279c8391546075c27945838b06109c2c584008bbf2aac2abc1d71139059e5e586a717be1adc49281668a4f2a343f243519076046c2938843105204641a888368a4f20ec085869910690c261d1830880270c5c435831100e60e1434b8550801f2104009800f0206149a252c2eb094911ce2028472897b20a440144a78dfa20fa239c10b1111111641d862d08890f0e23985c510790e9e41e883f08aa0dc41d3421d87860872245c38506e2129a1e1c4bd0786177a239c4730916252a0d5c28906f206aa245c83b09160ea40b88839106e1f4c268855706fa20f2239c4730915213e202860e876b20641da448b906e1f4c07286cb0daa122a40fc83b0c5a1a42407c89b03fd16e63ed86708237046c2dc88368243134409088ca88a3114441d4035906a101401a47eb906a03f420681cc89cb139441e47dd92520fb41b6467f8a521d0c41b86ad047213c441a4279907a076c13c8036890f146433f8a40806f0de401b43fd92861fac1f6c48716e90bb641e84030b9a228436d897e818b06fc2d680c4859320f416483ec82cb01ec176816487bb1adc05c8801177e235447e43878a520e1a10ac8370d5a172c10a42d387fa0b4c41e4235908605c43ef41d383a60f7411a43b78d3220d420283b687e70e8c1f9435985260d623dac7b50ff61f7228cc5190c4a207c4478506806f00dc3ab47e5936e22743f281d7101d1bf61ba86fc909b275444d850c903b189443f8104887b10544de436f86de10f2228c69908a1127641b85d90939204639486388b57141c2d5480f954216aa404c841081a271a401c83b0a8212123fbc8391546075c5558940878f2d6441e89430fd60b845ba84f512b22d844d283c68fe726a43ef467790820e7414480d2820b0414312881f111e2582339c6730ced1a2e29187290cea18e4345410d8f7604323f5cb9112991fa65c8895086db2e441b6476b971e254230fc76b0c3d1f9e3b58b7a8d471a8c30f47e59586266a104c20915311ec61048a9a801708240054207840e2a62394c2071535148e103800a83ff07fc291466d83fe2a5a28cc8b30a310f16459866c820b041428c423184620f120ccc3a3033116be2d7884084a3094442145278a4e21022f0c0eb0bc108ae29c822a8a6714cc41d451d8a3a20ea10dc7b1043516662cc88408a3723d4420429b8e52210213ec29b0a35054e406815284d309f41344125824a21023efc94910851e363c6884088ff1c8423f4439874610e2090c179024114ce29988f68f7b0d1432746778cea19da345c9b10d1519de33b868a8f770414336414f90722a8c0eb814e87db09741f640cb8826032a3dbc46908ae106a203c7f30fee1edc1a284070b8a20f2203c837080d1ede41d87a90b8a20f23d4c8370bae1ea228ec5d70a391ea641b86ad064d1a164d6861305c213d4137433996da2dd431e4199872a066419c45af881a1a120ccc19904d9086e2d7821a8f0f1f9c3f288dc897f172c2ed849b1069030e038845b01850e9e41e883f04c20bc425f40c382fa030a1c0c3a71171027612b809c801b))))) (q (q (q (ReplayFast.packedGroup 6 0xb420b3c76b07da1fa206ec61f0302105c0b340bb986e2efc5d986d9178e249447e822f100224546228c4717b61f341f48002809f0a14027406196da07fa01cc27f00720b3c1b882610caa0aca027c03b0826095c1b1404d8af213fc138403f907a0dc413086010aaa22fc1738455007e02ec030831504b615e42dd851306760e6402680dd05c60b9402741d996c62dd431e40f98046008427240ef81da03bc34440f781ee03e434441b58032006c272418d872a11320c3c323079906065ac82d0828f210420f83950b3104de3148518826b04d409b414190820a040a34113879e1cfa083c83d00760e0c13082c711520a9a07fc74b048103ae01985ac81730dd43ed829513b102a60bd81de814711dc25281870869018e3ea84250e0101160ec8843015220fc02287210c5a203441e86970082210429782890e961b842fb88130c9e2a8c0a38b6d01fe209c41184eb01c2039c1098bbf18fe31542818ba9062e2f9c61b80430806270c08989d511361344273855f085e0d4452a842701462264464881d0a1a1cb412e878f0172054c5668c271556018c2f2821c80c7270c1e285230e5219d45ac88110cfa1a8c20b894f13aa226c5518839106a28fc2498141051a09bc0318b611796145c07c86b50d120f72022c52901d60764421883d0d2e0104316884105121d2c37080a9107e20343278503062e010c21a81130faa133446983450b6201142cf865881d7309c34b804103b2210c31688410e9620f4054883f04260c5c02189c3078a148c14484350faa140c0898403154620e40a38b6d177e31fc62a8ba917ce2d6461b81071066033c4ea889b099a234c268835114aa1894286872910220e3c0a986750cfa253c351841703fa0f1441989d506a2189439488430012148c41c86970c5a0a243a586e1107e084c4068c7f0a062ea45f38c37031a091425080eb0e3e08fc2fb81b51046204c3968acd0bc6179432685590f2606042c1898f040907f652086e5046215d40e18338820f1a5c02081d9108618b4420874b107a02a441f8213062e010c4e183c50a460a2421a87d50a06044c5518839028e2db43708bbf101a31fc62a8ba917ce2d6441a8a3f0a321ca440886750cfa2754083823d11361334268894f0d46295420b818d09421a6c35b8acd02820f1c5b08bcb16ea2f7c342892503f90ce61688618836b0a2441f8503048e06d405142458d2e1d641c4418d8c5a168c326818d074e166c3d9818c8427210c4068715102e106c1d1844c83b3171441e4169954605a441c41538cda21fc4d241418a322a8c41c8213061d042641e827f059e00da083c9d5020a226c11e80b98f7620441c78833147e19b43fb40a9862e010405480b900a720f4420828906e20b9c29482830c461d2c42186e104c211340a0860b080609141d08293004e06fc02981530c9e0d541b940b98b8a20f2054c529107a0c5c1d486b91072210c316884115462d6402086970e96275444d84d1098e13343dd8a5514ba2b341c4861d103a1a2c41187290c7226c435180a90752210c020883d10820c5c457837105120b9c1b4862d0e961b841918817127a20f4420828906e211340a0860b079a0e84013865a81532efc5ac8b6d129e20f4420828913aa1eec52e881d115e0dc4566834310861b8463f8c5517ce30dc613804304c211340a0860b0b9a100c02389c30742009c0e181d9037e014c0a980a9138614344a787bb14ba2074421862d18fe30dc2e88107147e20cc4d28aab113a2d843ee8b750d3602e435b8b830e16200438688fd124a2f7c5e583fd17560d1434f83eb0bed041e4e1894f18fe210c61b866d155622745b087dd16ea041c05c83450d3e2e0c38585f70e1a0faa054c835148220cc3368999046209bc5558b610a2e0ce43ee87e90d3604245e580a8879f0f3c1f843a98b8a20f20a3c14710810c5e18b88430b8a20f218bc697008218b420441a5879a069418b43a78d961d621c8c37713310e3e4d287f6808301043168623107205cc4b4430f9556155a178c9ad0fd102ee41e837104c2018418a88bf01760aba01fc2f1107a0dc41308455058e00fc37a406184c2115403042d196c202b2146c83916b2253c1fe855716c1084e44d866c831f0e7441e840305120e9a0b4c9a50bbd04564148168822704540894147884a1efa084cbab0aae2d8405681330211041e5d58b6116ea02b4084863d0d0a186c13740ad8fce0ff203bc5c1047d010e4208403048901062f98a55001627543dd8a5d103a1ec433a86ab10222a8c41c85631136237c35286af18aa21040568be7041a1a5c269883d16b20a2420185c50cfa210c63f8041104611340a08acd07460e841ca89b10b7230dc35189c30a1a010c41980fd0b760f443c689a501422db45558899129e09841d98ba9184e105c1098bbf10f6167444e8b6116ea02e45c1898f0de6204c3e383ce808720f4201828917ce295434b88350086270c4ea87bb14ba207444d8a3f0cda2aac41a8395186e20f4201828916b21ec400586970a0616f444c804b0d8a11c43c7826304ba09841d98b6d1752309c4a7841700c603e407b86c90e0e11bc2508689091a1d341024043907e0b9c1b882610ee60da448f8271071e154c039885b08be051c4554041815a20f42e288431082100c35588390ace158c46f85f3041a1a5c269867f0082) (ReplayFast.packedGroup 6 0xf2c61b424b922e0ac461586c2836f30ac0db424596b21a8a11fc18d178e1adc0c482378d7a24940b2895d042707c4626821284632094117c6b7124a087635e895d02ca313411982138562056a107c4150d7d07ce20a8c3e839f23f435f41b791fa30fa0d2cbcd17c106365e586b083132f2c5f041698a4619d2005c00b0ce9059663f845882b731fc3344157990219a20a9c82910850486090883680b7016c41c4151842600e209bc20f108504ce1b78842807f11e401f41238f8220ea086c473108103761ce8308806f00dc41e40bb81d21782051c4bd107502862f5883a813705bc0b240779112210203ac5190cd9012e355852900950166086862480ab13645d940538a821aac3c2404d85be1bda025c4c70af615da024c7d10b0a160a01fc237031100e601f8039108220f402488290ce2025c0498820809320f4024837700710126024803f0c8a174c2e8883d108208fc1448664809300e4456883c807f20f44208843073a113201cc8410072063441e403993860f140258841107a0a2401c803f107e27541a881370e52226c02a805909022954286815302b6148c33a8acd1362093c173852906e20d0c5d58c551046209c61b8be70d2e2efc201844d0b8a098463f804d123e0124025883d007e20fc2e286ab00a5012641c8aa3009201d461380dc80eb31142c183b10aa501664e183c50096210441e8289007200fc41f89d506a204dc394889b148219b40ad85230cea2b344d8824f047a20d420688330a5201541a18bab18aa208c4138c3717ce1a5c5df85c504c231fc613804d00b2012c41e803f107e1714355805280b305a406e8c45188e160c1f480a0807f015401c804b107a2b3403a8077090229545ac814116da270c1e28a5d026e20444d8894f0d161a8c5518839113631540228be7177e171463f89d500922d843ee8b7503fa00fc2268841080620e42948141101a140c41182890c5a1a5c173837105061d04130809b06d217343788027078210dc3d3882108ba01ec02c87cf039215c416185a3130500fe5d482d11796309c35b803f017606d44d64077959a270c1e280751482146440889b10d16012c420883d00aa050441a80fd081a20cc5b6880d0a0631545f38697177e17140678c7f16b21b9411e86a3129e05a45b087dd16ea07f403b82890792108c20683ff087620e417383710506026c2aa8369086e20841c5807b00b207240f981ce80ef2ea41688bcb184e00fa03ac055107a14a440688410c5a1a5c40c847f0d560e2403a8759089a1c7c1e0407593860f142918a410a321ca433a804b108220f402a8141159a14a431686ab0e9620d4206843b106611fc40c889b16da20342818c5517ce1a5c5df85c5019e0f0463f86e50e3e27543b0866d14aa2d6404d815b13420b741258ba91362197c5b082d1082e2dd45e581fd184e00fe61b8bbf0d6e02ec4d680ef038615d406e403980ee20fc1a18bbf17562b345ac89c3078a148c02a862d0d2e012c420883d05120dc429485c314aa297409b87290cea092c242881113621a8c20b869b154620e444d861d041a1d0c5f3840304c21dcc2e6804d007e171462a8c7f00ea20fc1a18bbf17562d641e2852314aa297409b87290cea092c35184170d3608341b882e70c5a2f9c420803916da27540248b6105a22dd45e58bdf124a09cc21e8915112a26b4051885c80eb28fc4ea804916c20b445e58bdf124a09cc21e8915112a048c212838d05720b0403a833482472db45ba81330d0a186c1c8403f908220fc294869706862efc5d58b59078a148c52a8a5d026e1ca433a824b102226c435184170d362a8c41c820d0c5a1d0c5f38835148220cc01c850716da05a45b082d117962f7c49282730246100c41f8289007d048e63f89990266225448a8c550879028e03786c680ef2b3434b80550a5212144e183c50c5a172452a8a5d026e1a2c5ac881113621a8c5518839108219fc44d8503107a012c5f38bbf080601dc41a8a411066033c28386e502d22d843f387dd03fa028c42082890b4d028e63f89f318aa026c5d489d504de145c31e8205176624945e38273087a24545ed8bd50aea1cbc08e409b8e821cc41ac407780aa18b4299883d0b8a01da024c3c514ba04dc2868153061d00e641f8261051200e40a8804907b60fcc1a6404985ce0e34024815104cd01fe2d4809a80ab210c2e2883c809714dc34b88410096028c42188290c5a10240468041107e01540ab85c10da2202c403883d0806098409180730f3e002430a828905da09c43f0856106360f544ad40558146210c316808d0096015403984ff106a18b434b8409008220a43cf807e824711a445b407f907e20f413083bb06e222dc38182af08ce0e643ba831a80ab028c4218835036e18b4046883f107a098441486970812083442081150a6e0b9c03f8385034a0154197407f8aa20a4c3a04055907a098420288430e821dcc3b4812306421b4423384ad077e0c1c062805500fd06de0518843105214dc34b84848147171441e404b9082012c421862d022a049441e404b90820874025883f084a14dc0db88290c5a0fe411780a3107106de10e8841009620fc0db839d05d6102c14c89a8845f188c420853707f2194210ec835108203f43284205977e081202dc07900b60722102c6d902ce2f2a0fecbbf0d621a6c5e583431752)) (q (ReplayFast.packedGroup 6 0xf14103835f02d2093c1228151010e01ca041c837107614a4356803503ba1e8c2fd809b0aca2db454689c3051a2a541e2820706be1fdc41c81d715462aac44d89d502d626fc4cf8169049e09140a884d118aa294c61b87d3010e109c5f38b59017620dc3e980350f46134436686f91076002429486ad0fea15f404d8b6d151a270c1468a95078a081c1af87f71072075c5518aab113627540b589bf133e05a4127824502a2020c41188f30366205c38a85f704da20140dd4083906e14a40438be70d5a17ec0ee8427186e15944ea8c55184e020a05dc835147e16dc14884c101ee07643338c2702ce2ed4142408396da270c1468a951556226c0b589bf16b22d845ba8a530a1a20dc566848105ae29040b3820b176a08da01ac837006a20d4240403596da20e40eb8a8d13860a3454a8aa31556226c4ea816b137e026c41d8035159a21c40ec8841072a090c5d48bb30796309c1e2820706be1fdc4cf8167106e12045208169049e09140a884d118aa1f4c3d4806111e619040ff807396b2082c5f380c480c3033c1358841072a20dc240840d107211ec14486ad0a5204341be880909860b2c439807b09ba074c2a44035906e1f4c61b8841013620ec1448b6d151a270c1468a95078a081c1af87f71072075c5518aab113627540b589bf133e05a4127824502a21ab429484d118aa294c6138083184e20ec00487a9106e30dc420809b16da2a344e1828d152a0f14103835f0fee20e40eb8aa31556226c4ea816b137e267c0b4824f048a0544529850d0d5a134462a803511e619040ff8b5917ce2d840fe8b750d6e018416b8acc80c3309c5df8529040a24944ae86c102ca07c40ad82b1189a1b0c6228c470f8630ac1f487c90f961f3400184d709aa245c3cb8bc70cde2ecc0958073175100d65b68a8d13860a3454a883903ae2a8c555889b13aa05ac4df803503b221c45664035907600245df89d5106e1ab42948c55006a20a44118be7184e20dc566845114822efc61b8b6d151a270c1468a95078a081c1af87f715462aac41c81d7113a267c0b4824f048a054404d8a53106e141c1098b6303e6059c102823b031a09246228c470f862f1c3e487cd092e018201acb6d151a270c1468a95078a081c1af87f71072075c5518aab113627540b589bf133e059c04d883b019e30dc0b4824f048a054441b86ad0a52134462a8841047219fc3bd812f0bfa00d4232860917522f9c5d981a2810720d451f85b70d32172c36284c10e5a2d8c0ec824702ce1d3c213823b17ce02ec14c407385261d0201ac403024e00cc149803505122144261808300ba06bc0d481db00e6001412e84d5077e12c405e41bd906a28fc2db85aa837314dc3c482a0823f191c08f41b3907620dc420809b07460df446e87e30fa6090c38a821b0f5e1b3445e84d10f46272c0ee86f903661bba08fc6cd0fa6134429487a307c21be40dc84ed037a13540ef866f023d09d61028bb3178e092204fc8dd0bb620d420280cf0b861dec1db80350066130c4bd805d03b6027c12e82fd09c22462030c061176908ee5df8205031a08ba0f6c7c30092100411d878f0e121e540f6426788fa11dc26d421d978e0872125c8370fa618120ffc71b121d031632e81a5124a03142b286a7122e099a062cbbf03fa195c35b82d518560312068cb59107a07fc32e81a5049624946228c4712ba0fa400182e10d4e245c06886b704e9099e35b860684970694492823f126a099a124c6b7124a2574360822f02ca3114623823307d21f340ad80030495068e0c68c27178e06940d1822f17a62f541a782e88347249461386a7122e09240d1420b96b22db4529820b106d0abe29486ad03b90a6641485370a6a0eac3d541dd8a1615e40ee42139072075c5518a8d1386203c438420b841620b40ff41f396da2dd416b40c583e6083c109409b908220fc04d817312ce20fc41e826106e203ac14c80c510810a6641b88350901031623283710d760312148c60509ad07ae36583050fa60ed204dc09b107a210441a883f08ca098435d837101d603120f1c24b02b5026e04d883b0a5a20dc34c8332839f155c0f541a3984e30ac0f986c30562056c0e78232813720fc41e809b108220dc41d8843073a090c41a869904c2100c1c081a30a6e210c1ce812310721c7413d82f7018e0a420d1c2890911026e04d884081d720fc1798372813720f40d1883b107e090c232873d01d61aec1b8809b0189068e41e883b106a20fc41b88af105208e2075c8370fa60e8c201883910321aa42d983b50cc2068c365811b0b961dc414c81e301d604a2153c8370b661f4c26886b306b90a6641b84c90b2509d6360827483d72a845558839113a07ac3f2428d878a121a0c3cbbf0686061a12fc25f1149061e34d8186843b26cc124821c84cf257462682b10d4e245c35b8c2b041e30ec16c4105820a14620b3c91b02cd054648d87dc80db01b401c81510e22099c2e2883c84cf210c41489f2830f1adc133406d8072061c0a88723107e20a43168467107a09841c1884101ba100c14488e700da0c3211bc6a707f6092411b421382ca084a142c6a707f608ba082c87f0ad50166082887f00b1061e421818f108105460c381510b8a20f20a8c1511079061e1428039107e0dd4173836900e2061a142c841051220f2133c825046d073e15b86c1039e) (q (ReplayFast.packedGroup 6 0x2a541af867d159a26c4351894f01d62ea420b801d0d560024294847f0d321b1430b85e50eb204ac365857f0afa0f8c35087b8803b29043f5823d0a4e2d8416881fd16ea04bc4d680ef084e0072037cc55000e20f40128063073a0e8c144840308fe30dc5ac83c5151a03641038835147e069428c8b6d06be19f4037883b159a14a441486ab0c6e1a644d88be70366171c36286a3129e1f642e985d10eb2012c1a286cb177e193c1f1812309422ea420b869b011215e428040eb88ca09841b882e7077e0da421f846c8113309c2138689033501be5ac83c5151a03641038a3f0a320d7c33e8a95000e009441a81a516da315441e8063073a0e8c144840308fe30dc613826104ba0ecc5d4883b159a120429488290d5618dc34c89b114aa2f9c0d985c70d8a1a8c4a785070fb21d6420b804b0d962efc1f184a10d3608bc412894305a203dc27487e48097066402540638512100c39f4025908220f441f837104c201a4003840305121dcc3a0860101d60a4c41a8025051203ac41a883f0e8201a403185ad004e194c144883f06e220ec414837e80c7021441f402583a616b401380251076073c41c80690b5a20ec29481190842100c41f837104c21194173806f07b60d942a981e9019a03542bc84d5077e0e64364808909021704468814b0c82190c03141d3810a20fa0e7c82906fd06e643184d4836b11341ca8840810b0a242018371010901a641f826100d1047629481b480971e8c3668715009604720dac6ab0a1106ce08d8616823b0b6c23140bb97aa0d3c1a485750e6a1bfc05d811c81bf0f1428c810501be29020d6c4e909e50696420853a8007309c0c686b7178e08fc0d289250005064e41f82e708ca127c12d81da82bf2a344d6863d01f2057c2794169978e06d4486406f907e1194037834105ce0c42075c83f0aaa03aa0b0c29b052a210209bc8410502199205ec83d0826033c130846506e2090c2aa8137077e02f40d685ac828b1c542a24137907a090c2aa81450b5903ae41f826106e2090c07585ac82471cdc0d940e7907218dc41b88390d520e5a06cc20702d1021641e846504c222fc4738085135d02ee11386990259000e4ae8c45188e1b041f487cd02ca000c0f181f0815b039c31d839a80d30dc407540079082001c01a883b0a5220dc0348843073a02b441a8699017621040348234817720e44408122815b1aec421839d0a36003c085813680d321040038837090220d401a8295080a033c41d8465107a05842aa826104860dc42d683bf05e601a412680d907720c740d6884b0431001e4208035000e02b441d40b38ec6126a056c83710860e7425f8235017620e2003c837000e120204fc0490ebe070a041cbbf1766081410e40738aea01ca003c841006a20d40038395083a0a540f74007806a210414a8837000e20ec2d9883f08fe020c08d85b48107112c24e8082800f20ec0038829013e00d44208839106e2b3405686d5107e001c04f8c5510521c6c4ea86410c7e06e2056c0dd097e12d204fc007108200d405683a3073a0e7c41c883f0e3620a41c688370d5a14ac3c4883d08a61ea40c986e70dd2075415683ab08d2027a056c035106e001c41f871b10521ab425f88dd0c8218fc4874007907629044ea889b17ce2104059839d18aa001c41f856517522b34056400797522a344e1883903ae2a8c41f8035159a001c2c6883c816720dc3568529107220d441f8841006a12fc0e98389044e073c0ce884f02e21e1c059882f12aa0c2c0ee84a2839f2ea44e1883913aa290444d8aa3006a2b3441f884118aa073c2b280ac839f2f9c0eb8ba9107e2a3436a81ce83bb0e1425441d3806a2f9c5d48a8d138620e40eb89d51482226c551883f080e1c545668c55039f001c2c6883c815b2f9c05641b9975220fc2b280ad03722f9a056cc27151a270c1468a95078a081c1af87f702d2093c41b883515462aac5298a410a0e073c30f841716b20b44353821316c2145c31e8bb307f600d441e858d1072075c61b822f188a311c3e587cd0a0a02b20dec805132106ee52981bd106d06ce13083710e7226320d7c1ed084d02b63538c37148220d46138a53106e145c4d68bb3050a0fec6228c47015a1f2c1f387f90cb906a64e1884c8347119439e419b928608c20b5c1fd025d02b66138c37124a257413986c102ca08cc0ad82b10d8630ac1248475122d00762ba8230800f0f14103828d06be26c43398a951556227430f816b10e22d8c3f387dd186e2efc6138a53106e02b40c6812f135a001c00e84f50bfe20b40018072825f30dc5df8c2704e900d601a883a8153138c23085f48137066c0544035806a20dc04d85cb0bb6043441a409b8176026a086c84110861f7c3c185a6818b0df442040bb906e1f4c437409b806a20e4421847702e2115c17d8440810720dc0f58082806b00d441e40838f52133a01ac8370fa6210404d883b051200d4201847f0b6a26243b885db00ee07aa039c1c30461018646e87a10b7d00d641c88410daa20f441b8035106a120201acb6d151a270c1468a95078a081c1af87f71072075c5518aab113627540b589bf133e026c01a883b01062b3443881d902ce21042068289106e134462a8c27072a0f2c1218ba9176601cc47983f700c101ce41b848114822b344e1889b0a522db41468a95155627540b589bf133e) (ReplayFast.packedGroup 6 0x20f401380eb0cc9009e01380ef054e20e2077c6d51081009e013883d01f61992013c835107a21041ce8027048620fa013c83710820e74013883d01de05fc0be8171059a20ec41c80030c62273a077c83510820e7441e824310821f7c41a80cf004e03bc00140fb90820a2441e40ef880e1e2441e884108060e74281885f0a621baa075c83d05122102074c841107a103407e87d881cf12ec07440dd90820f0c2c440a9906e1aa43e980a8804f20f407786b9107e20ec0a08837004e20ec34c85cb107a03bc42080e705120bec1c683370d5a242c3ef4027908220f441a840d106e20ec073828905f603bc1c6833708221ab406e87df073a162c25f80cf02e6042c0138873024d039e41e80ef0d7220fc41d8141106e1204420839d107a210414480ef01d620ec41a844f0d7220fc0a087ef038a080c36a80e68017034c00540f98412002a069c0d30f6103de01a883705f621041ce80ec81df03bc41d8039000503be420803510760bec41b839d01db1a5c420883d0c5e0df413b40eb907603ac01c800281d721041ce88371076000c34b82fb107a2104294862f06fa1ab43464055904a06245e98bd5069e2f1c3b3805481d315ec2ac40b1977e0d0c04f858d0161037e0768682813f2db404f8b59108d022e5b6899d011503761d2830104d1022e5ac808a815b210c07180ac81b3039407481ea81a70f14082828c81a3313c18140bd989a0c0a05dcc5502c902ce1b6818c816324a434d409f86da1a6a045c6130fd102263098bb4810b26b45da407380e620ea029c0531075020e0458002809f013c41e407b849e091203ac433022a0a240694073908214a441e86ad08a209dc2ed8835081a01da037c7d903320fba01fc83b130a00fa031cbbf06862092025c83b0a52012a030c6cd102e10143e981990ff6033c1a9405b8d1e0e2202cc0450fad012e42183d90b8202c447b87af0265008655189c313aa01d401040478166210201fc039106d0086555819480331dc43014007803220e401087551106264a001c003108620f42e28006804b13543e381b88007001c41e81b500050076211803e80072d6400e883903ae001c4208003107a2b345518a8d01be2a54555889d16c20f445b68b7501fa100c02381cd078a0364103814f0cfa26c435187e70fba0a242e28c55004a30dc61380bd17520b4402c8be700b601645f389c3078a2a34103801d029e001c41c8841000620f441d8acd1362075c55180df152a2aac44e8b59051202f45d482d116c20f445b68b7501fa100c3ec8499089a012c0238a4101b219f435187e70fba20cc2e28c55004a30dc44d8c270d9a205c38a83e104da06640de8689023e26b452a89d51766034202dcbbf03fa04bc4d680ef00e501661e28a8d040e00740a7800710722104001883d10762b344d881d71546037c54a8aab113a2d6414480bd17520b445b083d116da2dd424c878d089a012c07e8403008e073452080d90cfa1a8c3f387dd0a52033c05f85c518aa009461b87890e36114c01486e90dce0ab41d580bb01ba099c3538059000e309c4e1835706b608f402d89a702be020a02cc0fb042e16b403d84af039204d40cb812c809720f4001801d1072210414480bd1752270c1e28a8d040e00740a7800710722104001883d10762b344d881d71546037c54a8aab113a2d64168816116da20a45f380fd0806011c0e68a4101b219f43518b610fce1f7441985c518aa009461b8c27047a13cc0ec8bb302d620a45f38823001214a43d186cd102e1c542b283e1050a070c0d786a50929011e0038025034a2db45ac801d1072075c41e8acd15462a3406f8a95155622745b08b75078a0364103814f0cfa26c4351894f02a201642408a55186e309c02381a900c5011e5ac8b6110761a6429486c50012210414484030b8a315422683a300c21e243c88be7008e012a030c83b0d3214a424786c5070e018421381ff17ce012a02cc007107a000c41d8529004a1a6436281a516da0024420801d10720a2420185c518aa2d641e28a8d01b2081c0a7867d03ae2a8c61b8c2710521134411849917ce011c56680df090226c454a8a550d46253c555889d16c205445ba804b0352018a001c83d1082001c2e28c5516b20f1454680d9040e00740a7867d1072075c5518025186e20d451f81a50a322db454a87f715561a8c4a7805910762b3424085290d32227452a848f16c205442838b7500c6059c0378be7000501be3c4806103fd000e36282890806309c0018bb317521dcc04281230386061c1d181448007309c0018bbf0d9a205c38a856507c2109c11b4063951a26b431e80f901ee06b2030c83b0a5219043d2861c80b3001c0128835034a2db45ac801d078a2a34103814f147e146454a87f7129e036433e86a315462aac41e88410512100c2e28c551072075c61b8c27089a1ccc1d1883b159a120429480091052208c44e8a550d8a2f9c5b081510a0e2dd4023804b03b226b40af84f301ee079c0ae404b82ce08ec40b87150aca106c14281230dad011e144809f084e01241d9864b008d007641e88410512100c00385c5003a009441d86ab0c6e018200ec841000e20f40128063073a0e8c1448403103230dc44d8b59184e270c1e28a8d01b2081c62a806f019e20cc3c6883b07a21f5429488290d56208c5b6804b17ce275408e8bbf00b2)))) (q (q (ReplayFast.packedGroup 6 0x1a5c07382710afe004c393875913ca01a4420883d0512002c366846f0226036c2f8832b00ad01a633c806f00d204641de4013874620fc41e82610082210c0058817044a0c8c00940598e7e1a3c2fc88370faa1ab415784d100b1018641a883d1082103400580390f460dc4020884305120984030883d04c22104206800b00721e8c1b8804110860a24366804501fa03a401a804c80c320dc3e980b3055e134433d806103bd016633d85a0809b01bc37c867b0ab50106020803901ed0106420883d0512199201fc7d3001600d43f886ad00fd00d600587a3015500ce0058033107e00fc41e8841073a00d40508839130a08d201fc843007e20a441d4035908220f41448665106d00ce2958095107a00cc0208843034600d2020c039001620ec042883b0d2e00e401987d300161b34020883b0066261402c404190720e4c4bc85d70bde05b2019c83700ea0254420883701fa20f420680330072002c0fb80dd00820132019c83b07ae20e4019883680eb01d441d4041808220ea026c00b0f321b34420839d04ca013201ac03900160f6401a405990820e74005879904ca016204ac835012a153c4c283d71071025641b883b00ea025441b40758016210441e88430c5a01d2020c841107a010407f8044812b171441e4059907a21043328287051e1c5c1ce800b0d9a09ec2078059022100e604a80b1007102ce005852907e902c604a8137107900ce005879b108220f401989db048102ae00580f301bd02564218841107a025441d862d0c6a19fc0758125106d02560058843102e210441e883f0e2a203441d86970c5a106c1d18141038a20dc13b408d8b4e20d2033c835044600ec3bf4049907601b441b86ad1082025404680490b2a0be441e8289081a02c4421862d0ce216e41f7854300ce1a44055408d907602c442180b30c5a023204ac0b1108620ec420883d00da20dc41a85cb0d2a030441d806d106e1ab404a8670818320ec0588843016618b404640b3907e0b9c02440b185f60122050c83b139e0a243184049907a0124058827f10a5012641d806d106e012441c854f106a02c431180c1107a02c441d806d106e012441c854f106a210414080b3014213f406287710002087a062c83b009201b441b89cf107103060468107107d028641d883d009201b441b88390a9e02c44208281106a00ec3548623107e151c46b8255014202ce42083af096502c641d806d106e1f4c02488390d52188c41e88410162012441c883b00da02a2058c0b101661a4441a804f0182210c40681490a1e1ea44c483050f790306420828903560e7425940b1907a0a241bc883b00da20dc02488390d5220fc0c782c7108602c441a4049908220f40248597107a01240608843107601b441b84d10fa60a241bc86ad016220d4206803b055602cc1b483610f4e024c04b8571024216b43b240c1907a0124059828906f220ec036883706d20d843d38093012e12ac35680c501a200ec206820303de0aac15a84d10181034641d806d106e20f4024837905120d84049809709561ab405988350c5e1a42060c571024102ce14483791076150c1b0404990820124421839d0661027e41b85d91241012604f883b0c5a20a4024839d08ee111a058c83b00da20dc2e58695012a0d82050c40d050220ec1b582bb07e21a5c08d80a0813f210441e883f107602c414182890126025c2a180b310860af4255862f013d02ce41d806d106e1ab440f82c7106902c6058883b107e20a41eb40b1907e0f5c41d806d01d620da04fc83d107601b441b82830356150c12a86ad045a1a4441a408b89a623ea043c83d06f200ec13f896c810b1504043407b8f3e20dc26889b506961b2429f831b049604f2039c515103620aa02dcbbf175220fc412818902d215d2028c2cd00a101563cf89c8807f210c38d804903ee00fa024c8430e3627c201fc63304a100e600588370c4e1b5442040358016086c4ad89ca8067002c0228200804f002c022852080431d8c060400b804e210c005803f0005003e5b6899f013d002e41d800b0072000a005c027106e002c007883f000600cc068400f907620f442082890f5220ec41b86a91086210441e800f0006100c34b880d0c9e1ebc3d0866a801f1c8438f84ce8017012441e88410512003c173883b06e214a41a18acd1386294c069863913622a8c41c800b106e2f9c0138843177e18d4479836916da00d403d89d50f4e1a5c44d84810d5a1344221817900e620d45208581186e0084151899f08522174058826f01162674031892504e602cc48b8bc7010a2d643334049907a003c41b80d10d7200d2019c83d08ca22dc03482e7106e20ec0138843108218d401a81a10902111407685db09c1003e0248839106e20ec3d48003004e210c240883510761ab4294838d107e20f4420840305121a5c4068503088a016c2ed85d9001e0e7c1f88345058a0afc21b832d039600cc131848b0ead0126613883f006a140c41d8027108618b434b8a530016034c31c8acd136201ec41e8841080620dc144889b090214a400486ad01d620d4520805b104600840398c37175220fc5f38027177e210441e8b5900aa0ecc02484b881a3009c0758842816726ec36080bb0466056c0688c27106101565b6894f108e060405986b70d7a02ec119815b017a257402a892481d720ec31685c8804f) (q (ReplayFast.packedGroup 6 0x84421400d80560032014c029108501a6039884280cb0364421406380560242030c6931085017e21b884280bb13ec421405b8872210a02cc1f71085015e30b884280ab1a0442140518902210a027c449108501361c4884280971ebc42140478e36210a01ec63f1085004e01e8013108500f617d88428077042441e828908060b241bc8049106a088c3e2806700ca05bc4b240398ec61d12018c8410a7500b610686ad132620da015c84100560e74226883c805720ec1e186d500431ea441b88390892133a00bc8370192046c2e5808c8023008441c883b001a004431f864112b620a400b871b08a61b6c41e83bb0a56001c41a8403005620ec00680110c7e19044ad8829002e1c6c22986db107a0eec0f080310552098c2c3402b8856000447483ab0eb200f200bc01102e6009401088390dda20fc1ba82e708ca00e41de85a5005a064a008c00d004a008441c883b105200ac37683bb008e1c6c3688469017e00441d1844d1079004626d8029107a169400b8403006a0044016803a808f008441c800d107e0b9c012807106ea20ec4148007106a14ac3b68785003a1bb4114804d113e182401c8845067e0cec08083bd0be200b40ed84a30d5a033406a814d034e088420c403b80a2076a01ac83d08060de405f86ed042e10ac2d6809c8057008436a8838804300340038835107618dc01a400d908620f41448664800f20ec0018049044620f41dd8379007612a434e800d1086001c41b86ad0056033c02780330c9205cc31b883912ca015c4a9806504f200840df403b808e00344218829000e20dc3568541000620f4116840d0076026402580930fb600543b186e3021e01ea025c0030446011c1168099107a00ec1bc804b001a210c41483a3008220e400388370d5a15044b783bb0b0202d403280590b5d011e0308047000e20dc356800d108620a42a0817509e20eec41e840d07dd011e00388370d5a150402a879f008e027c00688431052016c0238007106e134435685f50315016e02d86e70d25016e268879f0df61bdc0cf813c808f001c3e98836802b18fc28e400d800e20dc356854100c20eec0068055002a0e74023805b106e13443cf86ad0a8217d43ad82ef0efa256c0c1849080b71f540f74015801a1e7c00388370d5a150402a896f000620a43e983c3013e0eac2a685c2801b000c0248223000e20dc35685410776067422b800d073a033c25f82fb002a19240b9805d0b1e021a023c50f10b220e200ac39d0bba12fc0b98491002a011a025c007106e012c02d804b000e20dc356806102ee1ddc3bc82ff0006210c02486d30a3a137c0fa8001107e030c3c580b9015220e2025c007106e1ab40258185064d012e0018007106e01840bb8063108601240b983bb0096000c003883700c201f40bb806310861ab417f83bb03c21764265802f107207e410183ad075e12ac3ed805e809707040fa8001107e0dd406183d300e2012c3ed831f0fd9018e35687750ef21dbc395863f075608ac265854b0add01860038191106d00be376829e805b025c0164007800e03f40864007800600bc41c86ed000e013c1de405b90521ab43698346805f18dc0018035107a088c07e833c800f000c14e8097005a1cec269879f0a8200bc00388cd0a9a028a003c003107205c423b80070d3a239402d402f80060a7406780610a821cec3cf84d303c220a440c86370d562334488850f005e0c1426d402f805e20fa030c05b107100be1ba8097005e088c038893080b720f401d869d0092088c20680fd02621bfc0d881710052210a02cc83d081a0a243cf800300b2033c111883b00920de401d85410556016c15f80cf0faa134435680330ae2048407e813b0e89016e41b80fd0422032c01486ce80b31a74001405780061bb42d6402b880a033c1118295018e0a5c0178155012e20dc09885cb00561ab4045405380c6016a028c83d06f206fc1458031015d013612f883e809720fc22d82eb0625005e23e8819000d00560258843002200542558017054a07ec23e879d1072035c41d81ef0faa013408d888b106e16cc3548117033a22040bd809b0d921ed2026c04b0b4e210a025c8291075011641b87d309a21ab442482148083210c40c837a804b0094004403f907e0dd41864039907e0964253402d853a04640164035907620a402940338b96176c4514027906a088c41e803b081a10b404080510251003622b800c80070024001402580da20ea009c39d0bb9002e0018009801214a441d40099076210441e82890016010442188170c5a002438a880d0782100c347844d106e1112004c0090082210c012800b00721e8c004883d107e0dc442082890806098400988370fa6134433d803e804b20d441e8841081a0a2403b87510236111441b4013836a20f2004c0091072002c0138163106d002641f8061107e20f413088410806002c01c87a306e20a2402c883f107a098442084030082210c01c800900161e8c1b8862d102e0a2436683a300261f4c3d688e309a2110c33d88230049004e420839f107e20f41308403001600e43d183710082210c14486cd106e0114013803500260bcc2f887d90099004e41f8033001620f41b8884105120da4009832310b5004e019883d107e0dc4420828906d20a0c02088430c5a002c02588230f461c941cf840304c2247c1ec8009102e) (ReplayFast.packedGroup 5 0x3c022800b000a00944ad801b0c410046001883f08ca01c401f883f04c220f2004c00300222102002c00310820044002400180120002005c0090015009e0048064804b002403040238012015a010c00900a1007e004804e8037002438940178012011a006c1530013210436a8009001a20da004c839107616cc00687d3002e20e40048835053a018a004c00d054d000641b86ad0b962104001883d0f52002430685e9007201340008538802b00cc2e5892a8027051c41a400f8b9606440ba84b4801320dc26886ad059500160028009107620dc35684cd1091002641d800503ce20dc3e984cd03c220f429e89890d5a002441c884100060a241bc86ed02f21e9c28f821700a220d40818026801720ec00a88428013038c07280e1099e20e40b880131081001641d8841000a038c07280e1099e20e40f0800b05f600ac0174005899a20dc3e985d90d5a062c3448b5914a6002454680f90412038c07280e1099e053c33e883903ae0b2c551853d108200140018bbf0dda006c5b68687003a0a342628acd009a1ff421384a1136217a42f3889d001e06ec4a7898b108e21c44ad82f10cce2f9c0298089124a2f1c1398917041e02ec119806d017a309c0db401d907a20d4033822c803703940108841000600c401d400581ca00844208003000a00c401d40058012039442084cd00b2078417a891d0d9a0f843d18003000a20f4420805903c21e8c3668003123a0bd41bc881500360074266853d0a41007641c80bf0046000c3a9884100361e8c26688150a7a078405f837904521bb400e87470856085c01a85ad05a615cc129806b003d008e3a486ed085600d410b85ad04fa13bc0358325065223ac0528366800b20dc01086ad0bb21f4c38786f9107a04fc38383790806001433d82ab006e0dfc251825700ba029c2618590803f01e405b808e80370bd4011801f0632247436683e10f4607a400d844d02a60e7c1d085b8803701040148023003e0c6448e80411072009406a81d10046131c14487a3123a0bd400d802d098e03c43d1891d05ea07a40b9805b00be13542b6402d8b4a157423481e50f6e0124497803d0096071c01685390eb900a641c882b005201bc0b981e480530bd4366891d07c21e8c0f4802500d220e405f85a500521ffa020c041015a0154025853880df035401281d1051215742ea8049907e0124201873e80bf100c01280cd123a17b42e781e509ee020c12b84c303c214443894049923a11f406a802503a2007c00d805f08d2033420185a5073e130c0b785f10d9a044c21a86df132a04e407a400980920022036c15b0056055a009c02b002500c601888428043))) (q (ReplayFast.packedGroup 2 0x1441d40078006001c41a8009106e210407e8223067a20f2004c0031072210441d80090b6a005441e40098006001c41a80cf10722104202883b002603f401383df02b21f4c41c85b30d52134400f8018800f000c41d883910821aac00280230236010c41e40059082001c00888350a56005c0048837001a) (q (ReplayFast.packedGroup 1 0x2fc3ff4001800220d401040018002001c00186ed017e10c407e86dd085610d40a1873a80030024001800710761bb40004009800e000c376801c800b) (ReplayFast.packedGroup 0 0x1082000c41b8000800700140018007107a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900000900000000000a000000004000020088000000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900000900000000000a000000004000020088000000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900000900000000000a000000004000020088000000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 87, 91, 101, 122, 157, 159, 204, 207, 228, 231, 234] 0x4900000900000000000a000000004000020088000000420000040000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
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
