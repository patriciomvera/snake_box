import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d45689d)) (.fork (leaf 0xa213c26811) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1742a81d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0xea1942a835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcad8e240)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1aa1742a845) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5b036)) (.fork (leaf 0x16e2644b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10616d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca19431825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3345686d)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd9dac248)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0x101153) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16625449883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61bc35863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x10218428821) (leaf 0x131832))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0x1b21e42c855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc357f2fc)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219c23827) (leaf 0x110619268))) (.fork (.fork (leaf 0x102139) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629451883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19623c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdf5b736c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1a21c42884f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21a432849) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b8d3)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe17c2781f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e89b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4688b1)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdcdb224a)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xea1742a853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb6d66234)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1cc32835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12789e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1a214427849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ba36c668cb)) (leaf 0x34c3985b0a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2781f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x101147) (leaf 0x121892)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbdd742e6)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ca1d436865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdbdb024a)) (leaf 0x3703005c8b61682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c631461883)) (.fork (leaf 0xb215429845) (leaf 0x12a824))) (.fork (.fork (leaf 0x820c417829) (leaf 0x110a1f)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f637c6d89b)) (.fork (leaf 0xe21b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb4d62234)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a472869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11f80e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1662ac51883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2444688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2dc5789f)) (.fork (leaf 0xb615429843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c4c859)) (.fork (leaf 0x104169) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0x10c15f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744d81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1b21842c855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x108a0f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e80c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12681c)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1aa1742c855) (leaf 0x12b826))) (.fork (.fork (leaf 0x820c416829) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744a815) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd7da8248)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23346584d)) (.fork (leaf 0xc21742a81d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x720d412815) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x202384688a1)) (.fork (leaf 0xf21d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102145) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c32849) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc214427849) (leaf 0x128820))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (leaf 0x16e2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742681d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xcbd9031e)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1aa1d42a845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x107131) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbcd722e2)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x1ca1a432825) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c4e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1101ef)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12589a)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631461883)) (.fork (leaf 0x108153) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c32863) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b234464889)) (.fork (leaf 0x1b617c2e85b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4581300)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c698c7)) (.fork (leaf 0xce18c23827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c629451883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1962ac45883) (leaf 0x143856))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdfdb836e)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc214426849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a839) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1101c7)) (.fork (leaf 0xc21642a849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a324628c3)) (.fork (leaf 0x1aa15429845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba15426845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x124818)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da344668cb)) (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc7d8830e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21a433865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2744888d) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1a21842884f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ba36c6a8d3)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ca1b432825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdc5b124a)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631c61883)) (.fork (leaf 0x1aa1642a853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744a893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b435865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb5d64234)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc658523e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c62cc51883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x340580a012223846010) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61b43584b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1021842f821) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2744681d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642a849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c436851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19623445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1aa1642a845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x10f195) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ca1d432863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xa213c2684b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043c861) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd8daa248)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346584d)) (.fork (leaf 0xba1542681d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x109145) (leaf 0xc9d8c240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2744680d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1a21442784d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10f1e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1aa1d42e855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x6604c)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xbc5712e0)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69853)) (.fork (leaf 0xda1a432845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12581a)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103153) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16626c49883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61ac3184b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232462889)) (.fork (leaf 0x1b21642a819) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61d439863) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc3d802fe)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c31847) (leaf 0x110619430))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16629451883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15626c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdfdb824c)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1a214427811) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a432849) (leaf 0x118629450))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1be17c2781f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xda19416825)) (.fork (leaf 0x17a2744d895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43a869) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x10d1c7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc05792f0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea35462855)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea15429845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x85)) (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11b806)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba344668cb)) (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc758730c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da394568a5)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744888d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe25bd24e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10e1bd)) (.fork (leaf 0xc214427811) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x11218f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1b235c6a8d3)) (leaf 0x34c398570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x130830))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca35462845)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda19422825) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdbdb035e)) (leaf 0x1141b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xea1642a853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43584d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb5563234)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xce19431823) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11f88e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1c62ac51883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2444688b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe0dba24c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xb615429813) (leaf 0x129822))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0xf61b435863) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb155b2b4)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466851)) (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0xf21642a849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c436869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11e88c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x14227448821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12689c)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1642a845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb956b236)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3946686d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd85a9248)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c6284d)) (.fork (leaf 0xc21742681d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x105145) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xd219c32829) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1722dc5a8b3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf37c)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe214427849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc217c2d84f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x121812)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa33462845)) (.fork (leaf 0x1aa15422815) (leaf 0x12c828))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbd5732e4)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1b432845) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1131ef)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdb5af24a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631461883)) (.fork (leaf 0xba1642a853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be36c6585b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb4561234)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe619c32863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1622b41882d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d234464889)) (.fork (leaf 0x1b61742d84b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc4d82302)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xee19c23827) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c629c51883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe05b924c)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe214426849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x112a23)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b859)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x13a26c4681d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xc21642a819) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1aa1d42a853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x87)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb8569236)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31843) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x124898)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a23346588d)) (.fork (leaf 0xba16c2681d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ea1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21a433865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1622bc568ab)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe214427811) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1be17c2d84f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ca38c52865)) (.fork (leaf 0x106a0b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae31c61847)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x760d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x126645274))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca19422825) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4748d1)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xba15429845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb6565234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469893)) (.fork (leaf 0xd619431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1722d41c835)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b63346588b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b85f)) (.fork (leaf 0xea1cc32855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f636c5d89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12781e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13625449883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61b43582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb255d2b8)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x1021842c851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c336)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232462889)) (.fork (leaf 0xf21642a819) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644a889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c434851) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f23c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1a433847) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1aa1d42c855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x5702e)) (.fork (leaf 0x13e2644b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba56d236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xca18c22825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x20220438841) (leaf 0x141852))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd95ab248)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xca58d240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a433849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ac4759826313fa291a138c54b0a4d00e648c8913024100d651d8039148600d44ba8a3912a209c2150c3f114890a7e6488ca6853b336c1608cdc853323fc57288f8852f23845234295894a292213fce9d025e3a7a13ec121107e238213dc9df1606279213cc651147509de6e68de084eb38d40968e3684e73af4139413182623b1a139c1311d8909c62d485ab0cd622cc49c426f8d762b7435e426d86e22124524426b8cca1892134ca450aa60fca133c7570eb6295a132ce6d09fa39ba131ceb10b063aca098cec102623b0a12fc78b0f12047210dc21b147d096651e873715ee1cd212bca07141a295a12ac4d715721362128c8fd162623da122c1190241090e42289f51331045608a8a46846f22fc08e422b948a08ac55d83f084570fd45224185830a1c0452442259492134c26d807309f2047a110ca3f033a15340a74207875a081a081c8f5020623ea10bc19d09d10856525877d042327ec4ee420f848e0c02106ca3901460c2c085420b920a082a08ac11511ba082e484812084131aa451c42078752046a102caaf0f35080652082b7153a0aca08aca4711b2045446e41f18836106408d41ef947211f404c810683db0fec200811e83d73b84778415582aa35020f0c1551a7d077e0aa8d3c83af055469d41cb82aa34e209ac13518a5071e09a8c50837f04d462741bb826a31320dcc135189504fe09f8c44836f04fc62141b5827e31020d9c13f187d06c609f8c3c8287050c61341af828630920d6c143184506ae0a18c208353050c60f41a78016305a0d2c14d177d068e0a68bbc834305345dd419f829a2ee20c9c0cf1739051e0a38b8c8317051c5c5414982922dfa0a8c14916f904f65b78151027a2d820c3c15116b905ce518837282db28c40c3415b86de212c52441598d0628843f441578da61b5452b41559a6a000469b414f842228fa0a5ca4307aa00bc1ee4145972a2e5c053c639014e291a0a1cc1b024e307209fcc3918760684520413b98522a54615413998aa315c09bc1cb03ae28f43918a3e826b311c0958c4881a3301c6028bd9151a2f6a005c00b18022fba005c15501a205345e081411766052c5d18147172604e409b813b027e050c09a800b1dde3bb4591400b80162cc209ac135167d050e0a18b48827f04fc5ab413b82762d9a09bc13716ed04e60a28b8481a305340a080cf028e05245ea8bd7178a2efc5d78bb1174e2e7c5c68b7f029e04f409c8b5f16c22d6c5a780d11699053e5b78b6b029d05560a68141019e2fac5f68bd917b6054c5e88bbf17622e745ca8a7b172d054e5ed8bd917862a1c5e2415182a22d2c0918b4c82a304e45a7414f8d5e28ea0a6cbb502522eda0a0c0cf02962e82067c14d029e050409e813916e22dcc5b58b5f16c22d6c5a780cf1699053e0a48b80829b051c5c7414b829605240a28b828297051c5c8414996f2000c5bd4147970e04945c44145826e05045ba4137827604dc5b2413b827e04ec5aa413f828604fc5a34143828605147768eeb164105160058b2e828704d459e4141826e04f45b14137827604dc5a9413b827e04ec5a2413f827e05047758ee9163d05060058b2c827f04d459d413d826e04e45a84137827604dc5a1413b827604f47748ee7163904f60058b2a827704d459c4139826e2d0409c813b1dca3b8c58c413b80162c9a09cc135166904de09b81391dce3b9458d413980162ca209bcb37026b28d4599400b94622c92004c00915aa002a099c00915a6002a098c00915a2002a097c009159e002a096c009158e002a003c0091566002a002c00514ce001a095c00514ca001a094c00514c6001a001c00514c2001a000c00114be000a093c00114ba000a092c00114b6000a091c00114b2000a090ca371466294a08fca351462294208eca33146e293a08dca31146a293208cc869000d045e4328006822b2184003411390ba001a081c85b000d0406415800281ff209400140fd8e2a001a07cc6ed000503d6371800281db198400340eb8cbe001a074c655000d039e310800281cb185c00340e38c2a001a06dc60d000d035e2f2800281ab178400140d38bba000a068c5db0005033e2ec80028197001c2eb80048193001c2ea8004818f001c2e98004818b001c2e880048187001c2e780048183001c2e68004817f000c2e48000817b000c2e380008177000c2e280008173000c2e08000816f16e400440b58b6e0022059c5b5001102c62d98008815f164c00440ad893e0022054c49d0011024e24d8008811f0e74002408d87320012045c397000902261ca8004810f0e4c002408587220012040c38f000901fe1c5800480fb0d34000407b8692000203cc1b9000901de0db800480eb06d4002407383660012038c1b1000901be0d7800480db06b4002406983560012033c1a70009018e0b6800080c3032c002405d818e001202dc0c50009015e061800480ab03040024053817a0012028c0bb0009010e05c800480830234000403b810e000201bc081000900c603e8004805f01ec002402d80f20012015c077000900a60398004804f01c40024025805a0002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7860f08e9904c63a3a0f0c27f1d45077e0ef833f1c65077e13a8e3e83af075c19f8e3083af09d471e41bf837e075c1a78d6083af0d4c6b741bf86a235f20ddc1bb037e0d3c6af41bf86a635b20ddc3511af506d60da81bb069e35720ddc3531ad506d61a88d78836706cc0da834f1ab506d61a98d6883670d446bb415582aa06cc1ba8d2483670d5469941ab83c206ac1ba8d2283570d54698419f83be067c1ba8d20833f0d54697418b83ae062c1ba8d1e83170d546964187830e06fc0a48c310369061e09c8c5c82a305440dd81b3035630ba0a8c13918b505160cf834d028a062c0a8818706ad10fe2fd804b14710d8674983611d290b2e70f8e1d0596387423f8e1e859725345234197859629020b7c12703a2065c0b7443d824a18a43124177824e12ac0bb816e869328f43ac8348864b0aec0bd832506450be609282f884ab292427d8254842f284c10b8a4088770e9452244398616083a21aca4b13ee25ec4ee44318ebe08ec6038c050da21b2c1bc8161147107f649a8aed127907ee51e81fb152207f2066c129019910be3a98a3e885b1cfc51e442b8896291a214c0011065109e4cd8a488217042c51c44258d4a28e2211c8df148d108646d8a4686b300041ac441f91ba291a20ec0030c3910664478a42882f134c5244415824e05ba209c449148d0fe62278a46825b04b425143f788a2291a048c125012104160828a38820f041c51c4109821228e2086c10d14710f561ea8a428067048c01943d387a6290a1fac4db14910fce2688a4887e3135c52443ef89b22922097c12f0ac1084e1098a3e868f07ec51e40838006020a0fbc1f7147907fe0ff8a3c85630ac452042b385662902157c2af1481001e0038346856b0ad452043ed87de29121eec3dd14850f6e1ed8a4287af0f5c52143e9933a29221f3c73b14790f9639a8a3c87c71cf451e43d98e6e28f21e6c9a114910f2e4438a42878f0fdc52243c587da29121e1c9e314950efe4ed8a4a877b265c52443bb93ca292a1dcc9e114950ede4ee8a4a876b1aec51d43af824a18921d4c6bf14750e7e35a8a3a835b1af451d41a18d7228ea026ca4913720cd4169404b809a012c52185ff147905260d681a1181e30440688a3b17de2fd45ef8149073b2f0c3438bc4834306845f740399bf200e46fd41f983f228f21cdc3af0766046a1ccc933161224e21cbcc8b0eba3232121c24314910e56258811a87272b14293435786ae2db20d0c1a117f106960d28eb68723069475a4145828a2e621a6c34d17510e3e077824f06950e361438a9705150e2e42288e0871336a42018daa8697049420d834a870f37e44858dfa86ff25b451d408794860f5404383d686f70b8c1d8893486f31d8c11f812106ef001408f43759a36061468c437399d6333c663437187b2290a1b7c94d128e290c1d283d486c31554522435d94860cce1ee8a6b07b1086652082b5055a13c402982ee834f086451f410f9472043c535810a8347290415c82b4832717c44434185866629020c1c13b0549054e51e813b062e07e20a6c45d1216291a0a1c60702830fcc522413f8246179a09dc183030a28f209ac8ab114e0472078cda9082636aa067c937161a24ca005c13b06ba04d409f8147186e050c0d181930016033c0a0814d182e30640a981a7178a2f0c6038c05172a2e5c078868f1471069e5ce8bb1034e2f146038ba70d5a28ea0d3cbbf175a2ef45e98be717de2ff20c9c193179a069c0688be28347069c06881a317ce2ffc0058c1886bb04e4630413b98ea31cc1ae8c63027631921aec147186606dc0e381af8272317a0a3c1af06ba06845ff814703462fa21aecc1503422fe45f741a1828e2f945f18153029304f45e44147827a064c5e7413d83420d741b0814702920d5c09e4361828a2e6a1aec34d17550d5e522835714762dac3038b6886af28fc5b5806b16d10d5669380071a510d4e6b180051ac90d466b882e31ae50cfe715896f1c51098e19f826314923a2c4dd8e88867f290c19f826314923a244de8e8a867f28f4744853d1d15098e74485331d1506960d28eb3066a3ac20d2ca49034a3acc19f8eb0834b098c52541339da204cc76940099db2002476d41a383262f4c0d2834d02822eba0c9c1a306a205140c94351869a2eb20a2cb95028a28e40528b96869f29146ab83851aa90ab61568a40869b2e9413c8ba68697026c04843498be61cfa1a2ce6d0a0639ba1a1ca49133a2c1c4cf43418482295215bc2b714810cfe2b9833b866a292219cc8150d690cde39c8a3c866b27e42bb8a4a865f28ec35c80e906571b14090424b8492092c08d43298a5614d452a432594fa0a22191c2bb02f60a2a18cc10b02221fcc0248a3c862715f415f8286860b290c295841707b90be6125809085ef0aec124817105150bc65248531095e134a177c4f909f6047a176c0d901ba046a174ca4507ee25d451d42e7912e228409042e5948e21144a388a913ea0b72171c3b514890b8652388dd160e237a074ca3b0d7203a435a42df83da0f5a16ec8d9148d0b4e4cc8a4885970ab41598069058b0af408f42c18146041a155c91b123a0482154c93b15de24f2152c28514ee0a2212ac17d04a908de1da8526806b373c4648dd0805f230411b402380461694525402590da0472011c023006a00bc012822a854722fc436893484c7)) (q (ReplayFast.packedGroup 6 0xe041e345b98146029416e45b790de16d64a38934821b28e40848a77021916ce29b81c10a4d039673789851cda39bc4c4859501ca0f9a2d8c09d057a0a2a160ca39009211f416045af947e0cb40ce81a68aab16042aa42618ef6290413085ad865a0c022d3c3891b3a35fc6c4459f9916157c3b58a3c8ad736cc6da83891afe1102296c131072209cc2d141c7949227d441e82d2801705140e3852d18ee147c2cf800a8a5b061c005451f8abe318a27bce410976390a0a2cc29027630aa099c4f7028a10fc09944f7947a13dc0a2856b147217f409944f7948604cc027814489eb13d4523851f0a5a290a165ce1f1c3a169c16584f71485169e23f8a388b473b3c004459f8292051a26ec6810c0a137201eca3901ba0c3c01e81068b330e5c63245978a9613a202cca3d007a14c40c081f88047016401180328b2b26b44d581208b2711e42408a548b2312b423a81fc8b1f20ec16945118cfa1a0408e40db876a036c1cf4113822614422c2c6c70d92295a2c1ca4702b618dc16e457b95c20a5a2bbc9bb0a6714cc524420994721b1c3fe820886b30e0c1ac447f8aee259423f8a428aef258452345738d9e1b3452b457180ee047a204c409023d15be3aa81208adb09e41564555814615520a8cc8b046a323209ec39718f206ca068c13d01a205422b5c133009605122b4cdb30acb36246ce456399161da464645619cda26b4737402b821600ac083455f9916089c64644ed89da2aec278455d9212191447d455b9ca6398a2accc8b0ec632322aac18105050aae6fc82ab1bf5153e0b1811e8a9306041f740eb852e03ac16e454184b6097408d453f849a093c08d453d99161d7c646452d9a8609b46a244f79c3a120c70f44f59a86056c6a2431189ee13d2183c311060e2952292cc07180a05860b08167023d148e6f88e048a43381470a451f9a860db46a2451d95e20cda0a6c14d023d13d627a8a548a3302a408545158e3a1c8408e45139972333a288c11911f9143e2f8811c875f18ac1d7450787522b940d040e38796038c20c427d948e0454105863504f9141651d86c30c8a0ed2273c7f309cd0cee2c2833a8a03291c31a845286db056c1b68a4689cb290c29b804907a90ace1588a99056504fe08e84e5027d13fe3f684e78e3e1fa20b5ca3d010e087c1a3416982d605a452a44e58e561ca408e44e3838a046a270c7270e4a047226ec5f1027d06660cc841489b70f5c55b83da89b3291c3178a0508a7291c422845289af20ec21444d5805a00c408644d38236092c0b7443d8c7e10f2268c4bb094a12d4524833593ee0eda111c5630669029e0538a3883f728f4111804703f512fe2ba8335866a0eda06fc3ab01be12fa1cac4af07290b0651c831705810cf6193833d14a907de51e853b030207dc54f81f8843f087c111811e899f028c21544cb94860dac29d83d4898f220444182d2866b0cd42c18a48898728f418b817503f112fe01f81d90065120e241895d148d12ce4bd897d023912b6256894d08fe291a256c9531485125e4a689471296290c51c853700920f5a0adc15b108e290a229ca47128e0b72201c4031485114629783a50a4d11366ea8dee889737546f444499b5e3712220cd851b310d566c28d9e86a30d541a8437d99c233d21bccce119f506e60dc8cca86af32d4665434f996a33420d8c1b1194d04e609c8c82869b31a464141cb827231f20d9cc6918f9062e0c584531b61062e0c584511b35062e1a6818b0366072c6a5434d869e361a0c5c27f03161134686427f84fe112c67b427f84fe1124671427f8372110466641b983720d5c65b41b983620d3465441b1835206e464941a9827206c463f4139835204e4635426b8ebe08ec1bc4263917618ac092877f0c9609aa0f5c49706f906de2d88518827b04f40db4151827a2fd40a8827f181906a609e81a903d62fda0d2c2630349115e22b81a4895339ac73d44a79cd239ea251ce6b1cf112867348e78893f392c72e449d9c96396a24dce1903bd12666fa8e0a892b37dc70444939bea3822248cdcd1bc5123e6d28dba891b369c6de4489837e36421a9c3531b210556680815488df340c0aa444f9a06113a235ccd719d9119e66c8cee88cb32bc660400b8016327a0e3c00b193906de5fa81a8827b06dc09e8bca836f2f1c5f040099d9200220d7cec91d99051e0a38c86830f051c642400b828e002c6444149830e31b20a3c465035e071c0db8149028e30d2232c18718e111760c38c6e80133b2c00441319d7e04c20d2cead03490e46754839084c73a1c13144579d0a098a0f0ce8303c10cfe74081e083bf389c0ef41d79c4a075a13ace2304ea0cfc717427584ea38ea229cd9708a30d3c6c141bf9aa206fa1a9cd53037d06ee6a781ba836b35340da43519a9206ca1a7c1cb06a20d4c6a3834f1ab10d4e1a98d6686a30d446ba41559a2a0552227cd1702a906ae68981aa86eb34440d5419f9a1e067a1aacd0b0315072e22681cb06aa34241ba8d1c86ab0d54695444d99e6112e66f8449999211066598357994a0d3664781b998f606c609c8c668353302c0a8413984fe04e40dc81b1185a30240d441398272316213fcbf303d72f1c5ee414596b60512099cb59028900260f5800902663b5a004c0091dbd07ae0f5827f02663b5213fc0091db9098e13f8e9b04c63a4213fc27f1d49) (ReplayFast.packedGroup 6 0x1a9e19d89f705051a96285850d023d1a8e645876d19191a8614e8ce48c03143430045398a7215dc52144098a2218a2078cda91b5603c4204469f895a251c27246118c22291a34cc00502411a5e510877b09fd180628586008d2b16f41ae428985760a22308c611022909a652281ed04d11a4e0ce860c8b6f28842db4691857e0ae452a419780a2065a347c77d0efe0472346cda905ce36aa30dc4850c351a2e51f832d03aa088224fcd07063634120a3c49f028e1a246404147828e3262344cc8b191a31e45548c768d0f1b4436b81208d0b092425c85e085032aac14045ff88ea17fa33cc07f01020fda33ac08f01160fda339c67b0cfe0472337c8f5161623da066c11f058a0284021c05500b6010c0664213804e00c4109466d98ca0d3451e8c95192e157c63b81b2883f291c4a6841e8ccf19a43f4429593ea0a52035c06b147519961448a7d051516fe459896d1265119e2338cd3198d16b652489f705a513d64a388a9127d12760ea85ac8597290c19485be84db0b2c13641df83be09b20dac1df0939067e0cf81b48293052464c449f828e326a136c26d093d09d61368e58837f09d46fe8e12837706ec27a81bf1b25198e0dd8d8e8bc706ec6c6427584ea178a0ebce1703ad19862c68a40863f1a1c51d431b863628f418f8807147118565818614899f291c2c084ce8bcb16242f2457b8a6e15ea2efca410b1a177a26ec72109b9113e061844e8113022452145fb917e17ea312ce6d1cde0d143124199897206622ebc5d7148d136e26d8a4282e7056c0b9459f8b3e32321a6c1450699197e4a5866b127119762d583b88cb727ec1dc4659896e12e408d46578ef60eda32ac9f51495194e4228a428ca338540eb430d8b1a0eea019c06500650c0e186830314a9193e070811081df0c2c143409181de0242326c2cb09391926206841114a9181e0d481b1053e157c63b446388c60e1c523406b80d6181c51f40438086014c14346479472027408746439c0218c62f18e1104e90dee4d28e6e85670e9431c837a80c30acc520405b80b60184143405580aa0174143456f8eb215ba2e5c2790c61118e6fc84631bf5168e00f801d0a4a28e42e88a3a895339347298e6709520d8409885a304e60e442e5833e8a4314840eb44119b5210446d5440d9b5636a42068a448823104452246418a6e1902012c86f0049190629385b30e5a28fa31fc4fb032a13b208bc117178a126a188c31102be0594177463d811a047a02bc28300ae0a2231dcccf19c9171e51e85f90b8d0a362c080a3051918e64a38a428c6f24f45758932858b0aec1624631819a0af4520408589d20214278462f94921bf4169462d916222d408e43ad83ba00341d6803f0c4d16de34186288547251c45485b705460472314c8b312da0e62137c26f147516d645485b48c4f046c17680328c4b142452a462385fe33c22ecccdb0bb23372310ca3d061e0d1a30fca4306e22ad41eb461d948614bc16f461b88f6295230cc4ad1271185e1368e568c2b0a8c49a886f04bd184e05182e48c2318cc090460f8aa61142306c54d09d1182e2a684f08c131a2c344811c833307440cc436d82760ef20adc36d02b6290a2ffc4ad1269029e2ff8a48814b02940534333947a14dc19946018b2a000c08f45ff884e2bcc1e64333809207e216fca43074a0b7a044c089011a0cca2fec54b148917ee4bd84d68beb05d42f7c317050517b6521847d09c9135e43684d68bd7290c022858388fa160a2f4c31f0505179e3fb87f3020a011451c458f909e13ca20cca49023a12cc2c741178d0e28ea071c41901c6045c09045e59496163445983b8847f041c02a81088477322c646823b047e047a195c6c30655160e521836b0a5e0f5220ac1f900de0d1a038c28300e20a1a0c7ca4306ca0f720b8c171031e10522bdca3d0a5e292437f89bd07b113fe40a84fe80d701ac52244f78b5616941db4385870a291224dc0d117dd1226524883b0099119652389fb0b051176523857b08410b2e165849a84eb0b2c13a4145828a11721a8c4f506a106d627a81b4837713d40dd418789ea12220a4c145030d04e60a28148826704cc0a28138828f05140a341b9828a04cc0dc418b8266051427a818b1b89072e0998145039509fe0a2813304fd06c60a28133036106a60a28133035103460a2813301a1115e005846486c30d8422b41a586c206920f0c36103c10cfe1b0833e893f13dc24f449d89ee12720ebc2cb03ad077e1658e1b03bd178e27b8e4684db13dc724415b82b609b452345e1833610520e9c67d118224ca016c1f9005a07fa0e7c1cf03a6046a2efc19d0569177655285268bb70a74674444f94760314301832e869328f41a485f30eb2113a2ecc7c70f8a04822ebc421160a107a2eac089023d10b651e842d089f2bcc19b41f7947a012418b81f686a7290c200804507b506ae27a82cb09ee0d845208cc7053a0d5c672837919fe06ac22781bb06a636342478da104ee36dc2498dcb0936377424e8df10942381422b8e150262075c2d18e4904e6395c1c88e651cea0cfa2e9ca470146160420945d1980e1b2c60245cf82761bfc14545cd82be057419445cb9cee397c73145c9947a17b42e3c80107b1171673685951cdd170e099814503520a7c0d8839718f1170618781c9060116fe1eb85bd87fa0ffc52a45bb83da))) (q (q (ReplayFast.packedGroup 6 0x292c129824b077201ec10b44f58d0625b427a479f8d4a1e7603f84ea89eb009427a479b8f3628ea32dca4b0ef6196a3cdca251486169452588a50b520b62114c22914a91c6e318871b1c0117a614085e88f33070429f4797811601fc3c94193948621bc0c94295852a0eda3caca550d220c541434793833a13ba3c8c3fd07ad0b0e16185bc85b325b4341839883b3009407141d183b2074216ac2d905aa047a3c3c13d0f0b147c0e147839362295a3c0ce7d067d0dee1bd8e6c80870274021477980d60e7a3bbc5c306ad18ee65c863b033d04f61a681c3027a1baa3bac329025d1dc615d87708ee729040ce82b50442017c16241d183a2046a3b8c17f0549037e03280de8edb33941ba474d8bc61d323b5c05b023d1d9e6db84908c43188451e46538b4a22a452543cb8ca60f2a3afca3d062e0cca308c0f102521a3204dce4d0dda37c424c864d013504c609886108e7b29146ca83890e7904c641f845c801304c400447038c6a1c0a3abc0eb01c60a5a062c0c301891d5670081d68e8f198c6d046d98e8e1a32319c6331212238a0e2c1c50db11d4e20a811e8ea3301c3438c048e9f03440d9474d9b421ba66db86ec8db7379422546018aea028c1434169980e05a460241a38642068a168cdf31c0908f6645823d19190b3e16882cf0b7912a673686011cdd11be64586db1919026e6ec84a8802b0054006809a875b004400783ac837711bc0dd415582aa06ea0c3c46f030d06be0aa8186826304c40d744918dd212423a5c6e91bbd1bb63748ddc829305243764147828e1bb21baccff06e91bae64b86ea86330c6c18c47098e1228f2386c70d148d1b5636a8a428d2f1a0c34b42238976088a1bec06b030a06820b6c13b02d90d461be8a40837306e41a846f9980e301437c85248e9338146f28df0895338146f684a880a70ab402982b48d7b33941bc45219be614821beccc70d790cae6f28dec818b28ec062832a853f0a7c1a742e1929a11f417041b983720a741be464b8c9609ba336c66d0dd51bbe6da86ee8e2f07b41ef45698ad21c5a3a3c12b01e11d0e3a183508df3001434342c999b6337416486f88e8b113c090452d894214b2350c6a114810b3666d8cdd0bb20b34164837684eb09d473247438e460df239fcd81148629146ca838908911cf66ce873683f328f402481f882c7058c188473b94820c9c0d1473999fa0dd231ece6d0d4a39ba01bc0370c79070e64a86ea82ef070c0bb418f87f6063a254c6511c02185c31884a88e6f36cc3774735949627ec3bf83b68c430124310473183660a7a397c94703f90abe55582ae850b0a1454882868e5b0a7c65d4723853e0d5a390cd8b1b391c6e6f687199b661c5e3778dd88ad715ac37747159916323411d81290db51c4e6f68642833f33e40cf4711853e32ec66740479486011c20083708a5b399473a833f0a591c3e2b486ee84ff09fc1a8470d908a27d4075470b9cda114c73747098eaa1bf41f3467b82320a5a2a7c15d0a9d10f633d843c8e0f0e246bf47058c92112622084488e0724242eb4657949627ec32b42db99b60b6c66e43f187e2292237bcc770dee28fa2b4cd95148a290c6c083890ad11bde0e586f68e03082c31982e08df7039c08e41e183c214b237cc2db023d1bde14f8599073915ae6ca8a451b1636742b546f185720ada36dc75f0ec6048236cc1750d090ea62c6858907750b5e66d82d719b90cae195844f0c062b941d4439182520482139c39104e5181e335896d1275176e451896d0cbd0e762ed839d0c0d12a636d84a883571b6436d81aa8b87176c1ce85c288931b6422444918db2124213bc6d904ed04ce1ce813283730e742ed81b883970e740e5427f873a176c13f41b1873a176c0d841a9873a06a2068c39d01a10a7e2ed829e88af176c22b400b8bb6002c6578cc282631b6c09842738db609ca377c6d91b911bb62ed8cac8dd7176c65546e98db2372a0c5c5db0db20e746ca818a8a5b1b6c0d2852c88a71a940948594826b291c524884501ea047409a80e708a503d607a80f905a51a9e35386e793ea028c52346e58d4a13aa371c6f90b590de61bc819e83f314ec0fc46e182f21aa236fc07505151ade42286b687a7290c29d83d28dbb060435446db9d72198475d46d99b7e22dc6e0437399aa0dca16dc2cd14810b5e16d82d7023d176e650825319450fd65208cc719a6176a1f8c3f5152e0fc236bc2c50719120e2418a428dab011c200861e8da7011c16f44e38c2e39920e6c1cd09c51b3e19286c88c3b0df41a8443f9486047c022861c809f10fc0278a3c8d9b0dac1ee46c9858a047c050828a8d8f336c1648cdc8d8732c414e8cb90c7510a608e862d085105be0bc816e8d830e7451d8bef0ba206a235fc2c5056d126e24d839d873a28ea35eccbb199e1a8235dc5e31b41152652485310a910b460f682d10b791ae61ca85dc8d6f291c4a3829689bb21bc26e46b582d206821b4c0a501461082112ca49023e0da411246b3833e339467c46b180ea047a107c309041d127e35883be82ef066c0bb419f893e067a1a8c49f06a10dd624f837488df127c2374155893e05520c5c49f03151ac657e83ba8d5f19ac4a8893e8d5b0cec1dd453f894a14c42934041807601041564211949622a4108409b83020c2429f809b050513ee524817f09f60fba354c5810505) (ReplayFast.packedGroup 6 0x157651e85370c41086610c866c869328f43f9871f069114ce35f8a408a5b12cc525418393ea060a142ca430a5e1b32122c62f048a0f32050c0a1050913fe19d85750785100e123830906490b9e06080c305ce100a273c9bd0a6513660e183970cd912be63b8a3f147a318c1cb873087830e1c6e841ab8356067a071ca471486251c52489f513721adc38680e286f30d941ef436f9152197a1a8ca430a6e005c00c86d2862b101434842f1814a01c2167c6ff0b590ade2a983a50b65009e0138104854b15dc293424b8a9a16ca11dc317058a010c0bd82a4845b29240c082f0839f28e404f847902be0412019c1cf006508660a28a3f18f232043c341ad8b4a19720d5c49b028a32040e183508307292c51088a9076d02d604b80b482a3291c45584d880cb322c646823b147a0e5c51f81510459016651e831700b101862c18a4280030004512806111460aca030c6831475000651285a51496000403084bb114a195a030ca3b00c216940008a251496060c452865b0cc21dec27f81d50aa62904196819d0d2608841c1805f00ca150410c41838d0628ea000c001147502ce52589f50165000651285a905aa176c0008a390d06169452588a912da24e452180610a5e0d7420083fb06de00fc52082c5030612bc1ca824b012e0c2c1c641838b52289416a8061148614bc2a985dc81cb1dc402140db902a139a05ac1810bdd02ce25983b68153251c01281fc80c3018451d409b876e0eec12985de80c3018451285a90bb501860308a3a812709e43bc4061947229242d28a4b13ea182c5128001114a29040ce85a905aa1a0c4b685bf127212b41a980930976146c25c84b7076e0ea41ea835d04a600fc1fd811b058a018415a8279015606140f680db073e04ac06a820b0782097a049ca39144a16a416a80010d06169452588a512da24e42568353148206742a98315056e28942d28a4b114a16a4341831505aa29040008a3912da24e42568353033a024c1c084df058a0bd415a4093944a16945248a4b13ea22942d48683062a0b546c08a41000228e44b689390d3e12b41a98e7d0b7e182c3068e0d033a397c1c38ea70aa617342cb82170e4e035406980b50752161c32d855d0bba290414e8bdb093605140a3800b198e11ac631813d197e0fd40c383891b2a123c36183750bc636846db8491196206746f28a390aa602cc0b482cf1c9a3794520829d17b6126c0a281470016331c2358c63027a32fc1fa81870712365424783750bc636846db84910926193451c8093198e126c631813d1972333c0a28147197e0fd4520829d001611ac6f28e4d149209e447d8bef035a00d42e180e50355024e0c18329012602a45f785c306ae0de46c4873d0e96026c6f88dcf006a381405188fb0ca2172c30b863d0a590b3e1678d8917de1ddc1bc42b789e21e4c3308385070219bc162827905ea0ada1e0c10111f90c561238a40859f28e439e83c701360b3c2de83c11b9e0c54051828b020a0574311463984ee124a311c07303d9183629583ff06b90b3e1fd8401059d182e51d8a43144a16a416a45e9870213aa2e6ca4114961a4c10b83a907721e2c259440b858a102c34845038382087c10e42d591460b62167c2d5059d134e2b087010b890aa617183a50c720aa218dc31b0bd10f263ac83e684fb27ec13e40e3948621144fa83cb01c617c4259862e85430e0408f40018b4a000417183b1074a290c5258a211152251c0fe8a3a80870b14021811e82df09240b742958fe6199a03fca4913721bd44be8242800328ec00087df00fd074616281650d2101fe000871f0e4e04dc2d28a4b114a0a5403f85a51442292a03fc1d10c1e01fc52442958b4a292c52185a90b6d074625d8294824b0674305407f949622942a989f507720edc10b86610966290403d807f024a0cb43b98249021b074408d80650441000651d810d00020a82116c22d023d0c9e045879c854328e42d485da821b16945108a4a819f0aec19340af80be0a82000ca3b0f36000455b8553094a1772000c5a5149622942d4868312da29244fa8a21127212b43d38a41033a1e6c0ad8553000212ec05383b70752094c19682b50a36140a000c5a5149629244fa8a211482154c3cb80010ef61a5c0ea85e5065a091c3b940018aa617743d38d810b5216945258a210bb61e6c2a988a50d0625b41c48a41015e025c0098e0d019e24e4256800107920c2c1768106815f154c2d28a410f360e243d38d810b5238345258a210bb61a0c4b680cf114a24e425680010b66074429385a10a7216945258a4913ea2884452868312da033c0ce860d09da02bc03283ac815f0f2429c85a5149629244fa8a21114a1a0c4b68939095a176c0ce815b0aa61e84269873b06da02bc28485cd05fe04322e6c5cd02ca1a92306ca49149628841d485e512f6097c09180d309a604ec3e783d88003126c0a28147001632c465e8467149629244fa8a21033a22941c38de51d4e000403d835f042e18346e783b90b0e162c73e85b304be318c66380d5027a36541fa86c3030e0dd424785e304ee36846db809b0e7a36240cf87d50bba02cc1e4852b0c461ad40864503857a0aec16f80450f3e0b12193c2bd087d060e19386f0815f14d429583290a061a44057818307791e9e51d85a5149616a42db47a582be1e8e0b2811e8a0714242818a548f43)) (q (ReplayFast.packedGroup 6 0x288c18f8628882b04f451f84150aa6291220ac13d147e07542288a4485b7320416d81c2827b29040de8d81147616ac09e85a9063e18a210fc2150151084623386f0827b2a945f780d1037a36043798cf1027a0c3c26c8a4517de03440de8d81082e1bcc09e830f009216ac2d285a914760844523847d043e08fc3358628843f2fbc06881bd1b02105c379813d0a6e0c3c0248aa50e2e1cec0de8d8117de0344379813d0a6e0c3c5528049082a00846788145028e087c37a848302aa1ce4371473b82f6080a26cc145028e098427c8c7702aa320439c84d90dc51c5e2d585a50422291c23e83a5027a14dc02481ed07be0dac52489f707851bce2d485b7147512be11f80310e761c5a20bc5a917de034451d8a45082e1a5c51181bd1b0212bc09e831f0c5112be1d284bb039214dc2a58526882f0e9425d8a3d039214dc2a58526827b33c40a2814718c604f424181550e72105c257832d03aa10e2378c6f302a91b8e65f83f488372904663829d08d50c46068814483e3291c0f88310882f32fc65d837286ef2904663829d0d8506f60de8139028e2fbc068813d0906061c65f83f485b70b6c2e686a306ed0f961b3835c837b319420b8145028e002c3a98a4518c61bc46328a45037a000452382ff082e05140a3800b144a106c10c83e51482331c3ae877b19620a7465e846b0dc51d7663280db14751bc63788a4a8ea71bd465f8467030e0fd227cccc71482002c14e846a8907002c65f84668837002c65f8467030e0fd21f2c2c118c506f620b8145028e002c6318c65148a0f9467881af1482119c65f86f5037a091c187832d0602036432c82b6882f03445f743e587ca05140a3800b074e00340198c771902136465f8467030e0fd21f2c0d117dd02ae1f28a3c812b129427c408b9472043c241810a805b00b4045841681230254055841b04ba024239ec01f002e0c2c162809d048e0e3239dca3d06ca14dc3a943d9809601241ec47318a6207041c9428d82fe0b141464615853a1872110c7e10c2904de09b871f0441142e7368e6f1356142c6458c8d0b9a0e443858a3d0ec61bbe2af8a3e8d53028c35444418dde36542204311948e11f418843e587ca0f9a381c2710305192e3258a3a8e031e2440a82948be3028c18944e1947a02ec05c89b90be2138237ec5ab00111bee25d84a5084d1bde6ca8a45091a123c38385e28ad737b42b58dd8880f101c18a42dd82b60b7237aca3f18ee0e5c35646f387ea1ce2378cacd056d1b8e6698ce9030d1b6e12f80da8b6716cc1ab4567897619842b3827a8dab1b8c52445c78b8e053227cc38109f213ca246c48d1b2a36820d9c49b03651b4e29b85268d431a840cf46ad9902070a300c0a3050e18043564667948e0a5c4a686668c27029430946cd86420cc452a424184821d7451e46c7948e228c14b4429909a20dc214441d8eb21072361ccd319d11afe6458c8d0ec21d9452b43e987d229221c8c6a307211ade658829d04fd081e52180d905da081c1af84e48d6311f452384ad115224e21f4c13b06da2c5c1f4469f944216fa2f0c15b07b5155e22a83650825141e52183250a6e0d440c7811e844f089c3b48a3c899737e422c8dfa815f29140f68557015e16ea260c3fb0d3d12f65258a211166134223fc5071475109625e84c105050a260bf828883f328f40c081f886ef1b1c1bb85d8845f08bc52a4371948611f402484ca834f291c2bc845f0825013e1ee847f009d01b603b806d034d013e5218371009e0d742124583947a1c942c1417982f21782355ca430a6e0e9436a46418c8228f234fc36507b50f9657c83e484e312ec13843ef87de28f210dc2e30a4e152c522403381ba00fc01941a7947e069c53a821a8723158c1c88064807300e4001814c8cff28f40e0875e8cdb19b4525466f949622b4059466d896627dc1e1455193720b3a2a3c5470aa22952043ca430a6e012404346678842117405281068cb709e415845bb8b76047a30cc5df11e911ce2398618855f0abc15642cf859e292232bc6310db6380a2bac0a305061a9c2ba83ba8c5f0c7c3f0830089c328f427083d8836316240d84255949214c412a45c3805e292a2aac3170aa916ce24d85b28b63091c18585b0873b170c1ce8a3c883f107c0ad83d48c47291c06080c70416229421046218192031c3a88a3a8c1b0a7452045f98bf21fcc355458d8dfa26b44d1413f823a181409f44cf8806133a0a4c1491916051c09c8c6518c62a9c64641b18b1a292a098ca4712b604c2086c10d147d00ce0088032835706c40d544d389a6291a305c54d0f310aa61d882a881b719a406d45ef8e06291a258c6b7148d0f0e52583c316260eda13dc27b149505be258816e829b05346fc44d989b2086209ec13d0cd9173600d801700c9130e010801d00c90fbe02484c2875f23041d741ff8096041a016c3ef005a07fa2e5c52f0bb9075e0eb8e011c060e1c6e8844a8b8f04ac01c45b38dee12ba2c6c58d0bca2c5c1df4571834e053c35840f981f21bea1b1ca3900560392116ca490b0229241b1822c83c339c475381e089e713cc54e84ee850306042c082810db905366fd84630299133e18486d501990ce651d86050cfe0ce2016c02d0ae10c46523836b099d058e188816302ba0bba2c1ca3d0de6171a0f1c1e503c6041a2bbc5370c3d053e0d38029029d) (q (ReplayFast.packedGroup 6 0x1b8e0a3839c8c8b290c29783a506ce0fec1ee453f8a9614fa14fc397053e1af43918cc68c5f1914137418b996211243c9878701e20b5c0c544f98dd213e43c9878705ae1aca2d1cc770c5e28fa0c5c5a3031519ce5ec867314710dd63b686e306e918be51e8c63072e18ba0d1ca41048e068a05dc1db017504c6105813083c339d40f046fd94821bf43bb8599017d1d7672f84a68dfb1c0c52046ef848e10343c3830301991b960a286ee886b292c45f84348ce3127c1fa41e189320782318c2730df913be1c184ee8b1f14442df433f86c20cfa2b6c6610ad908be117834c85870b1c16142db998e198c16d86c289fb268c27e858e8c2f14441cc445b87fa11ec1ef445588aa116c52a41a7948e0dac23e81a68a3f112c0df44ab9cbe39d473b8e6d1cde1584731850d0c6101b60368a49094a28ec25588b3144201b452481d5148a154c2d482d908a2290a251cde509450cfe19f800889571694525422f8a3e1ab2114c22f000608a2099c0d10a3e04ca235c26509311186729846a845337e46fd814d08c2116411444a388ae37b43268407094219441b084e3001239d419fc33f04e506fe70081be8933185c251446b8c2e399a233cdf31c0d115e6f88498880f37c470343b388ae11aa1cec39d08cd002e005846686c33a9c1b041a59d4e0692139cea704e50ebe5108a4a869f1984372428d80320a3218ac671075d0abe203831480470ecc0114179855e290205fc1c3069d02ee2558178806702ec05f400d801a00ca214c75d1489070e1a68428826704cc0e146f1830a014a29dc27709290ef60ad83bc89f714ec27d406d8b5201b21e7c15b079d01b60368a3b0b6e1694525437987f60de20d3c1ed0b7a027c0d342b789ce149a036c54d148628ec52285a514961dec4fb8a211166290425e81d50362067415b84ed0f0a28f434b832d029e01b408f82fb00a515ce06185c6883718940ae84a886f7002c20d415786f61bc40ab857287230e4430e46999cda39bc2b0850d0df1136e0a28c810ef2072c26d876885870b0c0f645638ac61a8c34c4797999e10a430a872c8f27008400f80f081870304061868c81970324065868c8f0f005c00c80f08f0b292c1dc84d10cc20212398c54d094a1cc23bcc78506991a6634c80648ae739b4737837b0b8a26a42b9461589861be21e9c1b30e4618521b8ca43009211f41b58371157a0f4a363c9470d8d1dde14f87028cdf11046ec4579990219ba1f9c57907e51dce3bd8a4a8e2f331c38b8a4089b710a428f872c8747290c1d1840109b51dc639685f88ed3333c38147639ba21ba23afc73709e909f652388a504f91d763a384f88ea737e42308dfa8d3f362434f422f9bf237ec2e3846108b208ba38bc72d0e2d1d36396829e8bc732e42f1469f89c21a7a3a5c65904951d0e1c4874c859f056c167473b895a11d449e457794820b142ef43f18aee290a0e6ca3d0236073402c42ef94920bbc1f847259482331c14e87428c6318c472944f98dd2169c27c463b853a18ea38bcccf0e070a7435946ed99621bb227dc36b07bd02562a58094844b13ec112427d84fa291a18dc7ed063512d66c484b48e0328f42b781210bee02aa379c66b0c5119a64dc841886ab362c1aa44c18982290a19ac335149516be5528300865f28ec334832e88631cb46468c8b14762fbc21885ae83f728f40e0853703f51bc673689a91cdd1a363468a4307122912078c0f114891bbe1a686f518c9136e23b84da8dd70e5c3a7872281430af405045bb98ee16ea1c8c3910e451a7e27c8d951b390fb60a08ac107d91a2e162853304f218621f2c6830d3d077652183fb07c9008e0ee80228c0f254430345cb894a152c1d285ca8b5f1cb42cc8428805328fc0ea85af00521a2a1f8ca49094a0fc233cca490a6212941f8434d869a070c3758689036519d633a867909d5136e02284da8ddb0a7c359819f0dc70a7431646318c6200e470046b186222fba339ca3b17de17440e5466f8386147c06845978e46147c1ab455d896e0e0c2cb440f8a9613ca199c55d00de0cca18ac315081e0b12205c7390ded0c5618a840a8cc7126c1fa462f83661c8a316ccc50e4517e65208cc7053a178e667876c81a303440e186eb0d121d3a2ddc31119021bac37a8c650e9d160e214872d18ca0e5c3778c628423115c10845518e06292a099c311026513e66dc86ec89eb36e43a544919b721242246c663091913863318da289b3178c24644b58bc6368a1bacce706e9067e673819e8293052465e449f829232fa005c1490015051e0a38cbc8937051c65f439d828e002a1a7c39d069d0d5e1ce835688530e7465d434d89360d320a2c49b02890346068834c823b10a408e44838b76291220bca2109e909263928700827f19cc09f41838306292a0bcc24902f1063e0c78a42882b11dc35843cf8aa2292205fc0bf0cdd0e9e129862e80670e9c01942eb893e292a10cc60308fd055631682d8827b1b2c32741178b5204f41758a3f03aa33c463c8149148213e419681550e721b8c10c811708710bae17584b505d61dec25e42eb947604f40de8a3f082e10546c08a4503aa0e942a982b7054a149c51e83cf07a2000417580a3148d0bae51e87ed14921bfc270868313ee0bfc1758107022225442c186cb083218ac2fc4417827a28fc0ea8a3b037a3604520832d0872) (ReplayFast.packedGroup 6 0x9dc28a864d0f0e030c07f81a48adb1ba46ca86ba89331d5424c45158842193438c8545034914161d284f58a961e7a24cc1b5034b138c24c81a48723172c72642d78efe0cd2065c79301960b5c1c844e794421b6a0d2c3ed034a18c2270c275094e0d84004827309b70fb420e856d0ab512f6328849589c60fb2005c495001512ae0a4800a8947127c0054495845e127a249c41f093d067e3a687030c5a067a16bc7930f0e0b5a248cde503ad10c6291832b070e10c20ebc2db065637b40eb42c3948207b40c882c30569013e36282e7009d11ce2228dd088af1cfc16d444d86aa19ba220c387067d001e2d28006887f0e9436944319ba21c62210cde507390dd63a68374826732c409942e78be60b9a117c145045e1b9220fc5bb062215e220ece770f01069673a81a487db39d43c043ab9b1613821b0ce7d06c10e863b38456873b124422b427784ee115a1b9c76709250d062488492867f124424a41c383860dca18ac72d06e50c0e22084f485fb11046ed42db8e6e376a0ffc1ff147104ce09986fc819f191406742cd826612aa0f4c5d703d10a36010828c853f191421f427b85b6290212dc5970b6505de12d817684cf0fb452241338266160a07fc62b0ca1001e07f8a4b1442001a066cc8b191a08f41a04007949616a406683a10dde03fc51c867714820a7451d86290bb637445ec81451962051c1bb86e31b02061c2e88bef026632e42fc84d904ee001c66386ed199e1af434f8e0d1cbe39f4522870f1bb2172c7268504800f28e407f85a90cee28ec40a80c5019a0e8414c85c50bb637445ec81451962051c1bb86e3149618a46c081870ba22fbc0998cb90bf2136413b8a41053a383472f86ef1cfa29146ca83890d761ba413385a9147228ec2ed8dd10dde03fc5258677148a0e2406683a117b20514658814706ee17445f78133197217e43148d811b2a1aec374896d116639f440a80c505321714371818709b209dc6638ccf148e11cc2df82e31482383472f85cb000e393463284a30f323764181870e84cf28f463186c10b960a7c726876883eb292c4f48a07077507ce0fa81f30d9d040e00285330aee09e4081426389d6023c20940cd948a03fc1318a4b0ef628e417a82fd0b561bbc21d84bd1482172c2a58a490da6149c3cd8a3d09ce1c7c37f85c90199098e51f86ef04c62924297854d094a1bbc0ea843b0a4d098e52585ab147203fc3bd86ef13ee0f0c2a684bb12f610ec0ea824b0a4e28f429c86ff04c6292c3bd89f7078625ec39387a91475098e2e482f5019a2902104c2e307560f92102ca4b117225ec13d40ff8b5628e407f85a90bb628ea0f4c41f084103fe37780ff0b96291207fc6ef148a0e246e88a39149616a451d86f31b0236546788bd9028a2fbc2e881330936136c07f8a3d18ca10c41b987390d761ba41ce81af091e09dc7268a491c1a397c306870f1bb239f46f2841c81ff37446ca86ef148a0e246788a39149616a451d86f31b022f640a28bef0ba204cc24d839d035e123c13b866b0b7e0b8c4b688b3148e11cc26d8e4d149229047068e5f072e39f40f48e7d09b637446ca86ef148a0e246788a39149616a451d86f31b022f640a28bef0ba204cc24d839d035e123c13b8e4d1492383472f86630e721aec37482050dde291451c8a4b0b5228ec4598a4913ee25b4335893912aa25142df82e309b614dc0e487a104e20bac3c78a490dfe292c13180ff0b5a26c4399820904ad098e5258a0d140e099c51c82630dfe20043d4851501a61d041048782840b318c36081c3059a1c3c6ec8de5083907a665883f50e721aec374800718c61ddc360870f1bb20cfc226873f0e49033652589f710021bfc347866d048e081418a4007848e14dc1a88403061216742d0818f0a0e1b2406682c503e607a42be83f107fa0ffc2de86cd000e014410044db948228fc5228e7d0dde0e246e88a39149616a451d86f31b0236546788bd9028a31e4117849b17de19cc2e8858306e61ce435d86e9073a06bc24782771c9a29247068e5f198e136c3878dd91bca107212ec25d09391ea6525868f04c619b2173c60305cd1e9e02f8268826704cc37247a1874a14dc0e4827109ed1e7e32c86d28f3b134436942cd998e333c52087170d661e742e6855905991e766588a39147617445f78bd90df91e6e5258a21086910c65ec834d14721b04218479997b228e451d8bef0ba20d5a376cc79147e28e451d85d10f3112ae376855f0eed0efe52584ab077d1de62a585dc8c57171c29142058c5609e410282008a0b3794512841c89572c5c1dc441d9bda0cfe282832b0c9a194427184a709560cfa1c5ca4713ea0e2a173c6c505ce1072377c5a5149628e45218a3b0b521de232bc5fb0d1d18366638bd917de070c30644678386333a1e0c6430782119a306cccf0d41151619586508a53151429485dc8adb09947264467889a195a195c32b08cd14166f2845686071af43064299947625b42824289881a104414c830305110a6620887930ddd04c60988a4684a309442b682988f332f645f786730b2d0e861d08a450b962922345c68b14810e861d085a514950e862d48a3b14861de451c4141948a0e0c1d081408c1f129430742ef949214bc17747779962318c05f87768ef319ac2d586288eef1acc30645738f0e15ca3b4c5690945133e0c78247099d))))) (q (q (q (ReplayFast.packedGroup 6 0x18d44848623008a100417085e082a31bfc52389fb02a219a20a2c7a104a6170207fca3d18c61baa036ccc7148201b438140c38b4a292a03cccc700f1026620e8e5f0ab501e65f7806c801701e40058a47148616ac16a8a3a80f316ac0058a470b4a292c72f8a4319e202640e48079094a14c410d8515147501e66bf805318ee002c523837b035e290c4518a4b13f617bc6ca8387128e373c7068a3f1492393403c838b18ca241409c86e5036611bc33187710e2e136434f85650a76030c2b081250ca2379429140c39486002c52481511c9a291c4518a4b13f617bc2d583871b9e38340ec868d0e320b4432881251cde261410f8a3a813335fc678805318ee16ac0058a470b4a0dec0d78e5f1b2a29141c38dcf1c1a28fc51e8c63072e04e437a8de50cc61ce435d84d90c7202640618a4b00f212945238a4113f6290c4a38151108a26e40c9866d0966098434740c3858e1944291869f04961c5a04cca3d1486291c4518a4b13f617bc1c389471b9e383413e868d0bee1ba42918651058e05444dc83cb004a1c7451e85f70eb2147412e407980f22922045c74f033d00b65248531030200b42a4400b94860b5c00585b7147501d618f86291475002e16b8a43147616ac0d581c919e22904314831f00ea1294298821b0a2a3744459859103fa05dc1328d7f00a631dc3798bdb001606bc2ce85a10b4a1b940a2867d0d020c3c7068a451b2a02546f2853f07360264045802b02c60b245f7840f070a0f846d48cc70cc6123c39c80c30cae19b2061ce5f1c9e0954061852505861aca03acd7f00a631dc16b85ab14861bcc5ed800b035e16742d085a50dca0514314867d0d0207241878e5f1166383451f8a491c9a0c1c03a866d0966331c3318c6506421df434782eb03ea135c39c81b317de02a40128a0d11d613641568dd103fa36546fd8de50d42250c4a786390d3e1afc2918651024a03fc34c81b88357014c51f8a431afe16ac16b8cf1148231dc6318139147a0e5c3568a3b0366127c18a8739094606bc26c85a509ba0c1c52482651c9e18a433e8e5f116638346ca8de503561df438b80a9069906ae5208a430b560b5c51e8a3b00a628fc26e85a5060e29246f28d951afe33c463b8c6302720e5c35681b3093e0c5439c84a3035e13641328e4f1cbe38341a78bef19e2014c51f8a3d072e31dc63181390d5a127c16b85ab148628ec3798bdb03660c5439c8d7f1b2a1aec52084dd0b4a0c1c5248a45012a128c0d784d9094a09947278e5f13f60e1c2f2863f0a4a06aa1a7cdd101861c5a1a6cdd101850c1e314867d116627dc37f89b9096619b420c83a90d1e12942fd883b0bfa13f212ec25d14790b5e2d28a4a859f25b430b42c38dca31dc51f81cb05850b1e5248e4f04ca0492161c4670b321c42156c2d70a7a1c420ecca43148e251c3868845140a07644be86d481c70d54226842101c509864dc85fb10760e142c6840e80f3290c0a8807884bb17dc1e441d99486291c0a884b1128e21140ec41ab9bca35fc70681ab0aca0d0409286510a460c0c0dc8cc684971d3c5f741ad9bca06b2071c5450249035e26587530d9901b62dd8c77147e28f463183970e9e1c42029c5a9148a035c520806d001a0e94029830f04ba1d2a029cc631476014c52385a51496035c2d583871bca397c09c838901c636041258e4d1492045c7068dcf00da33c42ed8bdb069a126c1fa873909b218e43268d950d761ba42918651024a138428586990c8637b438c85650e2e2fbc0d440e38b4a292c1258053148e29242d581511152038c51e807f015228ea125ca450b96035a10bc6e906e606b6291812d8ca2049632681a481f737b406940e3861e29042d2832d03aa28ec03aca4b00ea18a206bca43148207542d28a4b00da10e451d40d3880e126203cca43148e22a403f802501c5014e2d4857914820cb451d81d50b4a292c03688b300a60c3c12e85ab00ea18a42df8a4305c61d2c12580dd04c2134203ac6810cfa0e9c3364053948a16b42c1847d0af228f437f8a3b12da169452588b313ee29040ce832d0a9a075403683a5001a16ac2d0859d01a612ec25b86590a360eec04d83a90a8209740c780530586187c1ee804501f6056c08f86fb00f201d4163834f025e0874183838507d604b422c825081a7075452085830b560e942d6859708fa28f451d896d0b4a292c4598579033a0cb42a685dd056e06b412981250b4a292c3bf877d13ee0ea44bd84b30b1e034c06b878d0af504960928693010a0ad41568053070a01e413c811f11ea0d4c4eb82ce835b07542c183a50a9a28f42bc82b7148200342d585ad0b2e11f437f8a3b12da169452588b313ee06741968335035a17943c2843512fa085c2ae81250a220e142a082510bbe014c4768079023e15c4137800306a603b42ca83bc8b5b28ec2d28a4b1482075403684388b2f07543078a448b0701b42d28a4b148228ec0ea84391485106652589f70c521a0433e866d0efa10622bcca4903aa15e43078a448af301b42d28a4b03aa28ec52084391485097606c825c88730cb421c8a23063e18a212dc1cb04b515de1aa83028a2b22a4397432b85c624ca16bcbef01a21e5c51d425b97de28ec391861504b500be52589f70dfe13744dc802f05ae106207fc44d065637b432881df09c2190c1e087530e09030e35d84290aca) (ReplayFast.packedGroup 6 0x5c472f8cb118c604e40a38e4d037a291c05d85a91c1a33c46e78a3b17de0fd439c84d91482066c6f283870bb618e45ed864d01ce1ddc29281690b0e0212073cde5001632c409c814717de0fd439c8a3b0d3e148c32881a509c2142c34c8643035237b422687248177291405d8a431b0206f400581db00d228ec72f8dcf148e292c658854b0002018c51f8c770a6e14bc1cb814918c6393409c86f507ea16ac2d48e0d1482331c14e85131bca1db41c385db09b218e45ed864d0b461af434f85230ca2049427086990c8637b422686b717dd02ee5258a4713ea049c2d585a90ca612c44a382210cba00cc30488e90731018e1d281db04e2291c4fa88a500d2003c00985a5034e1984520865901761a140cd82b709e216742d0813b00c6068c1a1824302b6142434a40a9948e0b9407380a8834f288c1dd40638276018c15b82d280d328f429b83ee80cf01a4033866480df01bc36f417f80160c2c0bf86a9048e29020bec00b000d05de5218d81071206f4247408b81a228fc63b83970115057606885e282a318dc39d8106828b0bb408841298252057c20d412d848e127208bc24d0dc104266588311028e16ec1fa8c77147e28f463183970e9e0dd207fca49147a08b40e640c581460c742bf8286818709941f640c18e421d7c3838302813f0dcc2d38340811331dc07f8a3e801316ac00440798e421134383871880a72f6c13f4011949225ec0e3400b8b52014c00581c9018600443bd8a21148a22cc2a583a50f39014e0618053147e004451e8697147500462d2801080ef13b42078195054101b635d8565005d013e51d81570c5e1712017cde50ebe10c4210812c802333c40088a4500ee379400580c3022e014c63b8c63027228fc51e83970d5a19c439c8bef00da123451d88b30b56331c52085cb1c9a292472f83891c1a12ec268877d005e360425a804e80ef33c40088a451bca002c061811700a631dc6318139147e28f41cb86ad0ce21ce45f7806d091a28ec55285ab198e29042e58a490dfe39342a58e5f074a0e2470682b70832360425a804f9b2a15943af843108421944326812509c239b473785610d32143401c86431bda0b6c38c873f1ba206e42ed8bda808f28f44d8875b07cd004600581c9148a004406c80dd0a0900460058a45074a0e242ce85a1018616942d5804f1ba2072429b8049061e011c23e8cf1022e38340298c77147e28ec03b827100220ccc03c866b1b2a123c044800b148a030c0238a3b002211f418780490a6e072419980790b561bca044cd8106e21aac2f682df1c9a0d7c231809f02222fbc36585bb011222cc19a82530b8225b41be4089875a290433885410e72170435d81850dd214ec0628e5f0e1606b203cc347074a12bc0844011818629140e4800b0a6e0e94023830f009e16842ce807704e228ec1c485a50b563744024847d19e2045c706805318ee28fc5f78311092609ec39c8089080200440f7866b05ce379438586290b8e397c6c083711b2a1bdc35d8e4d042d00460058a4503920e9427a8a450016011c0248a3b074a290423e8011018219ac4b6807881830b0400540898a6e13ec1f883cf07bd01de024847d149201dc27d801d013e069c0ae811080ef29241b584fb03da05f4101823900ee0fcc2de407983920c3c05181c5041e044431386cb06f9013e0e4800b0a6e0124023847d018622a452283a504e216942d58735042a28ec05485ed088e013c06c80dd09e9013e51d830f0bb6041a023c5ab00f2002c0278a3d0a6e01240e4830f066628ec0618a47115233c40298c770182393452283a504e2169419a8735042a290412980a90b42167472f854b0da612dc25c82ed0b820c845f780890b7619c439c8d95008d030600585cb148901e6005804f147a292418781c903f1013e0618a47115227ec678800b022e014c63b8a450b4a086c02780c10252032428085d91b020514726815118c604e437a867100f21ce435984d9096a397c0bb8d950ac905de00583a50712030c52388a91c1a05dc0d541518186291c45489fb009e18d40058a45074a012429b890903d1051600585cb1489013e5228e5f00a628ec10d8145009e290467880791b2a014c51f80c302a23604005811718c604e437a8c770ce21ce426c8e4d0d7607642b2800b0712373c37485a50b56291c70684410e3206ac32684a908c60b4432884e10c8637946f641458016172c522404f843616742d08aa5018616942d5800b148a0e945208a3b148e22a44fd8cf1061e012429b827109ee172c2a586d3096e12e41768145009e210c12580a6809f002c1d280490a6e291c06188a9042a1cd405483210112360408b805318ee2fbc2dd86710e7213642e58e4d1cbe0e24706804f0186291c0298c770ce21ce472688a9042a1cd4054812b0ac23654023404f8ea204840278d95043d092e08c8666843f12d42b281aa811339b473783450c4a142430d8790808f360400580c3022e136429b83a50712291c45489fb1b9e383435d86e90f1e379413b81250ca2148c6fc84630112047c0f68047092e0b72027c5bb147e0e5c52388a918ee1c5c0e58bdb0f1a19ac4a58465009d086e0058a450b9629220a8ca4709ba01fc0a841ab9b9e1ba40d58a4683b30a7435941b386ba056c07541ab88821c6409283870a41064e10d851482ef291c4fd84a90c7a)) (q (ReplayFast.packedGroup 6 0x60402c807b067602d402b802c80f7015401b8a3f072e28f40e48309149207e4521853d002a292c01e855907720eec03d894710da21bc07c811480f7145451d40699486292c17185151475016e4518054807b00f42d28a4a807b00dc51f8397147a072400580550612130c2e68a41048e00f419d89f50086292400f8059016a00b201ec03d1486015402d82e30762145451d405b9482091c005803d148600dc51f8397147a01541848c8d19161d843b2853d0ab2229402d8069007a290c070807480d301a4105807b0b3a17c423c80cc80f70e5c51e8297071620fc52480950e2901a66468c8b006e28fc3b2876100aa00f4521805b00c900b61ca802c80cb00dc51f855900aa14f410588a5072e28f4184859d0b4201a402a859d0a9622945208247006e28fc1cb8a3d00160c246468c8b014600542f88845019a019400f8405070209ac1e386330a3101a63638115026212c40ad80a5021629240b1867880b725644ab8256807b00dc51f8397147a072400580550612156426185cd0a6e012403483a503f2054c52485a50a96292c13889f5114a016c520811700fa131c272808705be056c38a8043013a109c222845302321174333803d01b20bb432c807a80fb01541d288a5006e28fc1cb8a3d03920c240fc8a4913ea14dc138804902a6002c26185cd01fe045c01b8a3f072e28f40e4830903f2292402a89f5074a012429b8c8d1916007c1fd837900fa09aa07fc715008603fc222857f0afa116c066407b80f613ca08bc055074a229401b8a3f072e28f40e4830903f229244fa853704e201240a9853d0ab2253423e80ff02421c541fd807c81ff2924421867b084d01f6452870d036501960328037147e0e5c51e859d0016322c52081c50b62033451d81e502be05a200ac0a3001628f41848a49045a160408b8015039901565238007001600dc51f8397147a0c2402a848108f2064c52085f10199015601b8a3f148e001c051800b072e28f4184807d006e28fc523813d000e0e5c51e84c3032601542d48037147e291c0ba8397147a001c18480a300ea03fc0038037147e291c2d2819314820e5c51e859d00160c242f880cd081a0a742aa8e4d1ba201246bf8de5198e1a24003800b196212ac28585cd098605340a48e5f1c1a1b941fa81870a261db426c8639024a19442b6852281ff041c3798a3a80ab290c29b804901fe001c52180490a6e028c005830900aa10ec1ea40ff85be291203eca490dba045c12780fe80ab10cc03e85f500aa05120bac5a5149504f60d58a47000e002c01b8a3f072e28f41848c8d191609040c98a410be204f400f80a1057a16c42bf8a3b02ea07940d38168827b001c0c9800b006e28fc1cb8a3d0612291c52085f1047a32346458241027a16842c9413d806e28fc1cb8a3d148e001c09e8a41061216a40e28065014606b401b8a3f191a322c1208397147a291c003813d032629042d481c50b3a072403280a3047a168422a83f706b628ec00382ed0146002c18482d90de60c0401e81e30236199414882f8835b290c043820700920b8c1bf8150835716945254169814600dc51f8397147a0c2426180cd08f205a4088864f0de6081a066c397147a168406641a7800e057c02886cd0401064e1238a40827b22cc2d28a4a80b7091c5204037800e00dc02d8a3b1482091c03085a5015b22cc5254061861616a419680a91265016e4b68a3a806f064c2d0859d191a322c118817d000e0c2c09e8a4701460b8c01b8a490b4a016c52083130c9216a4706850b1c9a1734261814d1bca37442af8c631cbe36040be8a451b2a05dc31c81250ca2148c37486bb01762fba02dc247148100de5238a4308fa05f41858c8d191608c426180610b021674297836b050a00fc2e98037015a016c22f824f0a8e1ae20c9c007032616945254193861616a40d38a41065a064a0d3c247148104f6003813c83470acc522413d8346169409e41a38b4a292a09ec1a7034622a409e817d0616157c51e86a3191a322c11382ab0d1232c40a484ab18c6130c2e68a41198e0ddc2d4829d065a010c706801f0f26158c3108a3b17de0dbc054841f01762f6c1cc89390a2606ec1ab8d81095a1af426c84b5148a000414f8cf11492393430e850b06aa1d7c19f873f05fa0b443288e5f0249069e4b68a3a8347091c520413d948a0cec0ea8c8b191a157c51e876f0d1205f4658814918c6089c2cf84c30aa6000467885a91c1a228c09e830b063e04b4520413d94762fbc37c85db12da1d3c5ed8939073225044a48a431b020e242d283f504220b345258739091a12d412b83bb1482331c25d829d027a114430e8a491c9a0d542858e5f005d064e51d80a90c5101e6658807882d311e40e787a30209057614c8744827f0fe4015805b0ba904f65f7825a824f0c2c070813d020d03c6287813e80f31c64065807881d71e9c08f40e7948e1b64078890901d6108c19d82f081c7290c1d28537099d02ee520829d198e32c4188814706ee0572054c31f0d0616ba031c57701c5004e31e815f0c49003e5228a4b148e16a4093854b0026291c2d4800f128e292c45481270b5628ec0fe886d0811004e0318a430026076c2d48a43097616ac0c98a3a802728ec2d58a4b148e22a44fa80a9076d003e5218d810a6e14bc29a852b03b6152c2d085ab00160934009800f0cb2) (ReplayFast.packedGroup 6 0x1a74076819909aa09bc020807c806305e426f8e6d0062020c11982290d2218e42438e0d07320a7c10c8e4d0485036e003847d0a6a0f5c2cd83988063001c15f801b02ca00c43ba81d0811f080413c8618810329140e98007010205f40478289074a28f429b81c105ca291c0fd827105ae12fc123823a811f020416b832d015a06c400382d7065a0004523847d014606742a6830b1476053c06d808e83630b1412385cb0bbe0b9c524408f85fe00aa040c0ad0a9a0674177800705ae06c40428081097611f40c18a468103001c16b8085064e12ec0c182d106760714209808f010213aa177c01f003629241b382ee85e3001c16b85a912660e641718086829f07540a742c38ebe0b0a104c5a5041107862d281e0821b169408640558b4a015203ac5a500e9003e2d2800e80b7169402d40118b4a004452540638b4a018a017c5a5005d01b62d2806c824b169409240d38b4a034a175c5a509c106962d281a4840f169410342218b4a0882113c5a5044d07d62d281f48407169410142058b4a0812173c5a5077d07e62d281f883df16940f741e98b4a07a2172c5a50aa1079e2d281e683cb16940f241e38b4a078a0ecc5a503b1060e2d2818283a716940e941cf8b4a073a019c5a5006508b62d2822c839b16940e642e18b4a0f0a0e3c5a5038d02ce2d280b28137169404d407f8b4a01fa0e2c5a5038906e62d281b8836716940d941ad8b4a06b20d5c5a50355068e2d281a2830f16940c341818b4a06020bac5a502e9088e2d2822314950b762d2852c85b716942e1407b8b4a01ea0b4c5a502d1058e2d2816282b316940ac40ad8b4a02b20afc5a502bd054e2d28152828b16940a2413f8b4a04fa09ec5a5027904c62d2813085b3169432a42d78b4a0eba168c5a5076d04862d28120859b16943b942c989b212d41514115822a291a163cde5056d0b0e22082608487148c1214219948a3654156415785fe33c2027ca3b009e055c10c42b7886215cc29141f18146103420887930f0e07c2139c2fd04e509d613a84a709b60022156ca431b021d0a13bc4f904ed0266230875d01320022065ccb10ebe032c181422b80d608aa0eec4731b9d022e0458a3c833f290c29781dc8187393c524846108d6030c00440659962067c03242ab92da28ea152c3870e910a8e6f282648543097c2b240e79b5621cc6d5887101cd0a661c3853a822b373c08a428d814611f408842898b56169451d8289000e29240fb8a43147a0a3451e873114910a3611082e30c150a2600a8a4684fb00242b083ec84f71944136824084e737b41e0426b8ebe10c2132c37307420e1c3b142638b523832120ce4f1492397c132824084c337446f2827684bf2904663863a84a3144c128404d81460aec038828d0b9e013212ec61100721c6a07dc20f01f5096e4b68a3a84af092c066425581d215ba128c6bd005a1c8a055c56f015507c616280c50f29037e06f81f083c3360439f82fd1bda101c32884e303c20f042ad416b80920c5c0e083a50a6e05aa127ca4706ca0e04131424b82c21a6c08242498aae291a121c64d047909062508240847b128411e4241892a002211ec4bd0011069e1f6800881f703ec215405d948201740d340eb948a0e940754239848e002c1444009801216941b042378b560e4c19585268463083c283422d85d615d452540e38016038a009c013000d089e2048a4a80eb038403a8a4a813f027c52242218a2a292a099c2cd0265087e2c4830c802b005400340ef801603ba060c0c11489086e34c8006842f002c39e4215801616c2108c00b0805082e0058cb1028e1ac20e5c3f50422102a045cc63011504ce63b8a3f039604ca004c20b0011002e0058006841f002c003420b8b4a09ca104ca4b0f1610f2086c10d1495015602a8a4a840f139c52542038412292a0fcc251149507be3798a4a83d30f9452541e78492292a0f2c6131495078e1f48a4a83b3159c52541d39166292a0e7c415149507363118a4a838f105c525407f80fe292a0e2c6e7149506e63538a4a836716dc52541ad8b7e292a0d5c5b51495068e1518a4a830f17ec52541818c52292a0bac1d3149505a645f8a4a82c725ec525415982b2292a0afca0d1495054e4e98a4a828b275c525413f8f16292a09ec8a9149504c64be8a4a82431e2452541199212292410585950256145a08bca4712960d2426941158e32042a086c6831152068a085cde5070e1c4a07fc0710ed503ee038813e80af290c23e831700ad03e663180d1196231dc3a7874d0d7a022466340cd947625b431740b5810a0b1415a407d8aba043203dc25f149501e633e8a3a80d319ac51d40658aca01e202dcde5070e03ea02cca471b9e0e1c28f40578142141a02aca3b082e0e8a021c017003a007c021403d94860e941a9402d8b5600b201bca41048e14ca016c007148a064c2d2805b006e28fc1cb8a3d0392002c18485a9005a00dc51f8397147a015401e805b1496072400583090a7a27d41dd84bb0a9610fc52189470c26211402b86dd0a62262c11b875680af016c01e8055006e28fc1cb8a3d0392292c4fa83bb0976152c21f8a430b5201d401b8a3f072e015401e805b191628f42d4800b149607244fa83bb0976152c21f8a430c260c241df894700d209c40f38283054a25ec02b886f026a110c03240579486145451d402d9492))) (q (q (ReplayFast.packedGroup 6 0x81419c807a80a30ac43308de5015a25b410281d900f61814074868d059201ec0918e5f059a290414e800118ee32c40a48377198e012451e8c6302721bd4289876d096a094c01e8e4d148a3654207856507061d7c15b811b036a128400483ed09c619447068471069500160038a4514860e9423e80050982000451f82cd009228f4185807d0a9e1e940b080a300a2000451f88150d06017a028ce5f0712094c520831318ee0dec658814906ee0a746638c6302721bd4289876d0376360426c88150d060e5c01e8e4d14922fbc07c8081000e290c52282cd14820e9423e80050982094c18580a30626010c2bf82bd0f4a153c02882cb06620802040c47f05be07b42548d95065208ac2458e0d00d901f600382ff0519017e4b680c9018e03340ae86d10209001672f8007148a152c6c082cd14820a740008c77196205241bb8cc7009228f463181390dea144c3b68a431b2a1aec1bd81bb09b20e2451f871f05ae0c2c0228bef01121af42b282c30ebe00fc02583a508fa028c40a8683072e00f47268a4900fa007c00283fb0702063c31e848305d2050c29c80e903421c242b786870df20cbc216831917b611b413f8e0d0c9a017a03ec54b1b0236541bd82cd196205241bb81bb09b2290c1c483a5147a1c7c52082530d92047c09d87cf085a09643ac85390e16177432c80911c1a01b202fcde503c1012651d85a900920b8c0f44049947616a40d9800700be291c52180490bda0d9423e853704a60b3418b8a41064a028c6e88a3b0b52098c0008c77196205241bb829d198e00f47268a451b2a05dc35582df08c62fbc20f85130eda0864130864d000e000451f88150d0600f47268a4905ae3794056896d0a4624e472f86510496138c23f84a70c061c2c0d3405f800e28ec34185a91482048409f82cd04a60b5c0d1810d148a017c2f6844500ad017e003813f14761a0c2d482d7024236540d18a4502ee290c02482cd062e098c0008c77196205241bb8a41053a331c01e8e4d1b9e25b42ed8e5f039e0d4411785130eda086414c864d054a194404c84e30216129c2b480090d660fb40ab823f0c7901067268a491bca0b1c328809909c60974253827c807b291401e813d00820aa412d4041808229142a584a50a621772020ca410082290c2e58a44808316a401e80411b9e083c14e805f1962000463b8149147e28f41cb83f5095638346ca8de5070e06cc5f8810901f206ec37b84290e8e01f2020c007041e00f416b85810082091c51d830b021a020407282d500ab17ac00340419476001c10782d7147a000451f824701460c2c04086d708ea01042c0803d05fe0d8c0f380551489020604a8a448083001c10785810146129402f8001147e28f438f803d027a0b5c09f830b008211d451d8815052a0564104824701c2085c0ff802b06360d8c112813b000a14e4055404185ae28ec05c80bd008214bc0aa8a4280fb027c152827a80831294020803d05ae01f42e58a4480fb290c0d582e30ef2291202fca45094a00f4020820f027a0b5c2a582b3000e0c2c0c985cb0bba290c26684c903ca0a0a020c683147500f651d800705ae0c2c341800b0b52291c2c080a3036607a44b68a4305c6073c297836b02960a142e9808d05f603fa01bc96d015a000451f84dd05ae1abc4368206800300045218a3b0b5206ca018c13309f209dc2b2864d056e08f2000ca41000e28ec34182d712da073c0188a4903ee05bc0408253148a000401e8a470366028c2c080cf01dd00c60be8cb117de0c440a3837714760a7466383b3008202ec0dd8031006e16a402f40379ba21bdc0418260806301f41c38007148a020451d8a4700fa1a0c01880a30aa605344b68191006d01f6020807d17de05f405d8a3b1bca148c04785a900bd023e6e8808280fb01f432885a91c1901f60ef808f012616a403e40938c8616a4706408f9cbe09d2020c007006205f451d86830102094c16b8c6318ca14dc02483170b5207040208a4708fa17c4056896d040606cc17883f1148a015c16283ff07fa09c419d80b1067a026a041c5a90366086202fc04100bd01f602f8a3b0082291c6e88de503d206cc6f68a451b2a36041c487190aca0cb4003808117de28ec341803102fa028c2a6819d12da291401b8203015a11f46638253053a32c4081807d003e0e0417884c104d2318c025806b01a209443a787cf0faa1f7c63c8255085901f612985330d1609e4080807b01aa1f541cf405f800e06742a6817d0cfe28f40bd81c1062e012429b8a3b0d06020412982d7015a25b410181b31272073c11b8a4502d6021c25d82bd013a010c125833b043e1bc432d83b4806f001c129817d00420c2c0ea832d0faa00dc0378093043901060008a44807b001c00080de8063067419681fb006200045224031800e291c022801b0032005c0408a3b0d06094c16b8a4501d60e942008385015e0aac056808f01b60ae405b800704a6005c00c801b01d60e14047817d053a32c466383b317de0c440a383770a9a291402f850318c602ec0dd86f7074a02bc6f28401148e11f46e88e5f008a00c40038253011e28ec0fc854d04f20a6c47a814502a600f40b3826f042500f6003854d0036005c02f850303f604dc200847d0146011400c80030bce020c11a82330d22121c1cc893905be0a7c01e853902b60f8c19b82450276) (ReplayFast.packedGroup 6 0x33c415e82c50c7a021c63180d107ea1ce435d801901c2383401782a0803329040038d8119e2002c6588bef0622051c162808707ea1ce435d82bd061604b404585650ebe00fc2d48e0c8023001c5208a451b2a05dc6c0800b048e0c2c19d82d9008603bc5238dd10b3a18f415f82c500ae0d9418284c10492004200bca41000e291400085cb149228ec1718247061621bc436887b10fa01d42d780171482001c000830b00ea04b451f8a3b12da12ec09882dd0bba1444113864b07a2049a00bc01706760b640778a41148e291415d82bd058a0a4c14784830cea093c04284690676088c07a82ce802f001c520800b048e0c2c169821f05c20f3409d8135042a199435282c5051e17a2008c0111482001c631800b19622fbc18881471bca3654522829d19e2038470680f301ee30145ed80bf03521ddc0e1876d0e8e00c2008c6cd0b5d003e0038a41048e0c2c005819f0dad000e5208007148a01240228019002e397c000800b19622fbc1888147147625b46f28d95048e0c2c67885cb005229247268003000e011451d830b00ea079408385a903dd000e0bb82df00a2009c5208007148a172c024804b03c604ec51d80030802292401480450036006400b8e5f05c60c2c1ed835105be14ac0288a47001e0b64008816d05a606340c484bb026207ac0db851102e60e0c27985090232165414b836904ad009e2958535148e373c00781b9070e0fd431c8739055a0a9401380a50b72073448f84a91c1a194409240279482001c5228401008a006c51d82470616002c145804f01c20bb432f80270281008e011839480a3001c5f78a4506a2318c06880451b2a05dc6c085cb1c9a292400d8019002e0e2418580a30b52014418f8069020d01460038e0d0002002c0518cf119622fbc188814707ea1ce451d896d061624e412580cd0952097c036404f800e2904123830b022216bc19881d08097001c0228019002e21f429c82de8093001c171815b10f60d4a023c25f0ad100f672f803c8083373c6e881dd086e0d6201fcde51cbe0e74163803d8ca218f4092403b8cb2046c12681db02e100e672f85cb1c9a069201bc0070616002c26684c9050500ce2b480098ca237b401d4001947600042d481b2800b10a4020400180021a0c51d4001800e2904123800505ae083c0008a3f061600cc521847d148a0e942a580370e3e1ca43958009147a0b6c25d8231097e028201bc00714762904123800505ae000451f8815061600cc0518a4308fa29141d287e905fe0c6401b81c90a6e038c01c82710cc213fa01cc0071482290c23e83a50d560bd40438197046100de003803d1c9a36545228177006e37441078a41053a32c40008c7702922fbc20f83f5198e144c3b6821904c216a4706864d1492001c72f8a45041e290414e8cb118ee05245f7841f07ea331c289876d0432290c1c48d9502ee360404486bd0aca15a40368de5058e37b47368e6f0ac2194428680390077190c04c40378b5238340038005041e0b5c0008a3f007a29240c184bb148629141d2854b00120c2c520829d1cbe31dc658814906ee331c01980a308fa0e246ca81771b02393451d8bef102a091c20f87e905fe0c4c2ee8513063214dc29585350eda017451e8089052a1af4015863d00d900ce5228005007a29240008c77147e0b5c5238dcf027a060c0198a41198e0dec25d81310c12152c159820f19620a740a486c314762fbc40a841f0a261db40dd86f7006e28ec2d481b2806f290c10c800905321fa42ee8537147a02243fa86bd0ad2000451f8a3b102a00f45248005030604c416b80330c12397c09e82e71c9a016c0af896d009d0096150811480131c7c32040059476001409f8121038e001409f8121004a07a40028049147a29142a58037000e04fc0908005004a00f45248001147e012451e80f102c6137408e896d148a0ec4341816905ae291c2ff8187070a20ec0f2830b1482094c0048a3f102a01ac0038a49147a26e451f871f073e03a4479856f045a10bc09d81e301fa1c02004c3c504ce122c236846901f615fc24482af0b9d00165f7800118ee0dec1668cb102920ddc520829d198e012451e8c6302721bd4289876d0376360426c80051b9e291c1c38de50c7200f47268219054a06d45248e5f027a28fc1cb80890d7a15a46f687550132138c02c84a70e7e00241f681170436014a002c0070076001452082cd0576028c0008a3f009228f4185825300ce01c419d812b102a1a0c09f803d149202b44b6803f000e0b340518253000228fc16b830b000a01c419d803d149225b4056803b1482290c15d866500e603140378313102a1a0c09f858b043e0b7430286b50a8614ac09783ff148900fe32d8339076a0b7403d8687106e044c053403b800e0b346588cc7009228f40008c6302721bd42898a41053a001400c82bb014628fc18582f704a6019c038833b17de022435e866500e600f4524801d0c7a04ac6c088150d0631dc1bd814906ee1db40dd8051000e0b345208a43000a006415d80a30616094c033807106761994039801d04f2017c15380070092000451f8a3d0e3e00f452482cd0146094c16b830b0b9e09e4522807d0096011c01f847d102a1a0c520813f015a25b41da833900ee0b7432c81f50c0200ec0af8319021e0f644db858480bf094c01e8a49000228fc15a866112da)) (q (ReplayFast.packedGroup 6 0x31dc372859112da181c110825f02a200ac6e882c90d3e00240038a41015a00040028a4300ea000c51d85911afe33c4005824704160ddc39c8dd10d3e0a746588cc7076606bc18585af00220b2425a80a3041a00ac0968c7706620c8426c802d001a393472f801314823794123800b042207cc0a6801f001d004e63183d300c616740094009947a3194140821107a639340a6844d0c9a148c004400f8a4600f2006c00714820034000800b01460c2c01582470b5e085c354838d084a13141498076801b001c52082470616002c0518a490b0202541b14005800e29040568de50002002c14e8cb1198e0ecc0518003061600b4678847d0712003403a820b06ee1ce40dd85a91c1a04b451d8c770dca25b40c08607044207f412f81750d0200ac1608dd11102123451e8c6307a60eac15186e9001e001c52082470616002c16e804d029a148c32881df000a15ac321400f8b962922006c389074a00342d48007148236040de800119e2002c6588bef0622051c1bb8739048e02b451d800312da01842dd825f059212d463b8e4d1bca331c0168e0d035a18dc326831f0582318c1e983550ebe0b1c32880990e7e09ca001c0ad0006152c522400d800e028c02a800e800b0e4404c4003800e0b8c0018a43000a0034520800700020b8c6f280031afe290c03a8005002e0e1c10b8d9519e2002c658824704160c2c09683f50e721aec0e585af148a00546e780e70c721ba4152826304f500360f2800c802b29040038e4f00022fbc1988c771bca36540058cb1048e0c2c0168cf1014616042f886dd04720054631808b04ca1d3c2b28cc701961c942188449036a075c1204017800e29046ca8cf1001632c4123820b17de0c2c0968c77083e0fd439c86bb039616bc1988a45005a291c6e880a30b0217c42ce817f0dba08e41c68a3d18c6022c13286e905221d3c2b28cc70e4a019421884491bda112c24881df001a030c1e081bf1c1a035c0a6838f004614a2006c0071482091c185800b084a00dc2ee4005800e29046ca8d7f000233c40058cb1048e290c03a820b06160fd439c86bb039616bc6f2829d149239340f28005148635fc2d4800c800b291c6e8801104ca005c30e800714823934678800b1962091c03a820b17de0c2c0968c77083e0fd439c8d95148a397c663825f0112159413183230c9a001200bc00700ea29040038dd1048e0c2c2d78a4700221124678800b1962082c5f7812d18ee107c1fa87390d761ba412f8565089a10c42488ded036a02641e085a91c1900460038a410616002c12385f106620c840f8857f0c9100360038a411b2a0004678800b1962091c03a820b17de0c2c0968c77083e0fd439c86bb070e37940e5886f10da292416c825f013e1594663884503ca393451d802d1c1a06040f782cf0c9a01e45ed807f016628f463280f506460f4c43a80c1031636ac13981d70131000e0038a411bca36545228001001632c4123830b19e228ec5f7896d0622051c0018477090a11ec23e81cf1c1a291c6e7831f01520e1c0968321066216ec0e583f50c721ce400685230852097a006c65104da189401c40039cbe000c00880070002002c0518a47070e373c04b809d19622fbc18881471bca365452282e319e2172c5248e4d03ca18f40bb863906ee1ce4156800d008e016a008c0071482000c72f800117de29141c482e3001632c41858cf10b96292472680170022006400d812d0b76097c5208007148a3654001801702ee37941c48d81000233c40058cb117de0c440a3830b05c6397c2e58a491c9a004400c801b025a0fd439c86bb04ca31dc01685650ebe0074010801f010e053431e8c6301a61d3c6f6872508ad00760038a41148a3654001801702ee37941c48d81000233c40058cb117de0c440a3830b05c6397c2e58a491c9a004400c801b025a0fd439c86bb04ca15943af82c7036a091c1438a3b12da331c0138007148229146ca81771bca0e246c0800119e2002c6588bef0622051c1fa87390d7609942e58e4d0ebe0b1c0da824706160a7400e83230c7a022401c861d0e7e1242013c11f004e16a47064027805e194401380990afe0452006c0070b760344006874b18c5009e52080070002091c18585af066206140968a3f0e1604a43238069089d006e0038a410002002c123830b05160a1c5228d9502ee36042e58e4d19622fbc1888147147625b41c48de519e20c7c07080dd01b224e470686590bba14e429b8c6301a20fd439c86bb04ca006c5208e4d1bca36545228021003e0e040a6803d09e6148c35282ad06da373c4678dd08037006c0a680271482001c0708e0d148a36540bb8de51b0233c40058cb117de0c440a383f50e721aec132864d01ba036432c819d0336022c176856500821d7c1638032804f009c12f806d05e639b426f80b4804f290400380010016091c18580dd01b21964522828b003605342e58e4d01c238346ca8de5071236046788cb117de0c440a385dd0a6e318c06883f50e721aec51d896d063e24e4274866105e6009c328826b0aca097a013ca41000e29146ca81771bca0e246c0800119e2002c6588bef0622051c1fa87390d7609943268a3b12da091c04c86431bda097c299856904f200d447d401b800e290406e80d90cb2065401d807309dd00660038a41148a36540bb8d81001632c45f78311028e) (q (ReplayFast.packedGroup 2 0xc1108cf1001632c45f78311028e0fd439c8dcf04320a946c08a43037a136414c8e0d0ca2077c52283891b2a0014000800b196233c472f82eb0049001652285a9000e2904706800119e2002c1238005148601d410583770e720a746588cc7076635fc0d780ad1bca028c001830b005a16bc0968a3b0022) (ReplayFast.packedGroup 1 0xb5616a40008007148228ec0028a47027a000c123896d00c100065f785bb000e001452380011476))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008804000004000000000000008000880004000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008804000004000000000000008000880004000000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008804000004000000000000008000880004000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 86, 103, 107, 123, 182, 206, 215, 219, 230, 234] 0x44008804000004000000000000008000880004000000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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
