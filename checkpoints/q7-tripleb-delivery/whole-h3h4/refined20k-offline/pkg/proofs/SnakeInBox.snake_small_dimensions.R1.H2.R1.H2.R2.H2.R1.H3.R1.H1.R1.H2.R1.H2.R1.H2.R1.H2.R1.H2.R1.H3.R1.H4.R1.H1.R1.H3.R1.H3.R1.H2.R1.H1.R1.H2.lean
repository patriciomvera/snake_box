import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12d8aa)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x115195) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcdd94242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1422741081d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe75c738c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c678c7)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11be3026e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfe5f525e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec4e89b)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xde19c27847)) (.fork (leaf 0x10d1a7) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10a60d418)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2844e81d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13a844)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x79072)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xfb5ef25c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2bc4f88f)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x111e1c436)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd1d9c244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x107607262)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744d895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeadce252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde13c1780f)) (.fork (leaf 0x15629451883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1308b0)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe45c124e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1722dc5a8b3)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x117e2826c)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xba16c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x10d613266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023e460881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12c828)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x13b846)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f44087d)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16224446889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x122814)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x105e04262)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1298a2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11de34270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc7d8830e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1322240c809)) (.fork (leaf 0x340380600a113826048020) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xff5f73ec)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe2dbe37a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2dc578a7)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1368bc)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1aa25449815) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622a453889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1338b6)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf0dda256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xb7d68236)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc4581300)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xfc5f13e0)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x110197) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2dc4f897)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x113e2043e)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da394668ad)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123816)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10960b414)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1ba2844e895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xecdd2254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11a804)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcbd9031e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1541a815)) (.fork (leaf 0x1c629c51883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe260)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12589a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10e615266)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbcd722e2)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x12964b276)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10ea1b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbfd782ee)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf7de825a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16e2644b893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x110619430)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x140850))) (.fork (.fork (leaf 0xe615429843) (leaf 0xced96242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1318b2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0x1b235c6a8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x138840)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe25bd24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba16c2684b)) (.fork (leaf 0x1171a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ae0e41a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2744a88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12b8a6)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb6d66234)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x124e42274)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xfbdf025c)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de33c5788f)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd259d338)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x108e0a264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ba2744d895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a824)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd260)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1288a0)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a26c)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023c4748b1)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x10de14266)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4d88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf3de0258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x128649276)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x72064)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12e82c)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12681c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3344e88d)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239464869)) (.fork (leaf 0x16228448889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x106605262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x11ee36270)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da394718c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120810)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x19222424809)) (.fork (leaf 0x1121a1) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1005f93f0)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc024e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2ec568ab)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x11762726c)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1181ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf1ddc256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb8d6a236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11f80e)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee35c5b897)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x114621440)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd45a1246)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc53827) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x109e0c416)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10f1fb)) (.fork (leaf 0x1422744681d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xeddd4254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xb4d62234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x122e3e272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x121892)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc6250)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x10f195) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x134838)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf5de4258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12a64d276)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10e1dd)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf75e725a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc33863)) (.fork (leaf 0x1762b45588b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x110619268)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xce595242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x131832)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11c63126e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f821) (leaf 0x14f86e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfedf625e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11562326a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2744a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee19c2b847)) (.fork (leaf 0x1101a7) (leaf 0x185703604))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ae0e264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xb6565234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13a8c4)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xfb5ef3dc)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be33c4f88f)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1328b4)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2744d895) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x139842)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xca58d240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7a0d40e815)) (.fork (leaf 0x16629451883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x101dfc260)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd95ab248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10d613424)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4d897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12c8a8)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xba56d236)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x13b8c6)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x6a054)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf95eb25a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc4087f)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11161b268)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x122894)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x105e04406)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728e3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x11e635270)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc8589310)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x15222414809)) (.fork (leaf 0x1101a1) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf83ee)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22844c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe35bf24e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x116e2626c)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10d1ef)) (.fork (leaf 0x16a2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10c611266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf15db256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xb8569236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x125e44274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846e8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4d82302)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e638c59873)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c4f897)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3946686d)) (.fork (leaf 0x1a626c49883) (leaf 0x141852))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x123896)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x109e0c264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xed5d3254)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xb4561234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12263d272)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e27c4780f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xee15c1b817)) (.fork (leaf 0x1c62ac51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe65c5388)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ba354668c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e195) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd219c32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10e615428)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf55e3258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x129e4c276)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc05792f0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf85e925a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdcdb2362)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e440879)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a268)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14224446889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcf597242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x129822)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1388c0)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xff5f725e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac2684b)) (.fork (leaf 0x15229c52889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11b806)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc3d802fe)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfbdf03de)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc59873)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb824c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3544e895)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x113e2026a)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13625449883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd2d9e33a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x10960b264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2844e895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a8a4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xb355f2bc)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x12163b272)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13a2540e815)) (.fork (leaf 0x15629c51883) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd3f8)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe5dc4250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13783e)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12581a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d22c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0x10616d) (leaf 0x10de14426)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20238460881)) (.fork (leaf 0x17e2844f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf45e1258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbc5712e0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x128e4a276)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7506a)) (.fork (leaf 0x1822844f89d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfadee25c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12689c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3345688d)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x111e1c268)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239454869)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd159b244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x106e06262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11f637270)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x130830)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc037e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11762744c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a452889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023f478881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf25dd256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xb956b236)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e46274)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f88e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c4e89b)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbe15c27847)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10a60d264)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x110a1f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xee5d53a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xb5563234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x12363f272)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcd593242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63d479873)) (.fork (leaf 0x111195) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12d82a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13c848)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x113448082c709661ffc27444518df6113e363871c889b24043f784bf09d10d8617683608667242415784430dc21d12048c32b066602441a3828e8897240c07683810229112621385cd0b59111e48288c50c5d1116150829d051d046608c890288871d3c3a482ae8883109c3a78720887f0bbc1d4441d89da240212cc7bd0839095e12b82590505108e10687a1083b1f04157441989de240220bc3d5073d10563b087650511104e1cf825384a6094414144118e862422106c90b0f3a08343d0440f848208f4141440d83da0e92205cd751b090d661ac8bde88130d645ee440786b22f6a201c35917b110061ac8bd686530ca457e43ff86522bea1fec32915f10fee1948af687f30ca457a40f181e22bba1fbc0f115d90fd60788aea87e703c457443f181e22b9a1a6c34d15a50fae1a68ad087d30d3456743e5869a2b321f1c34d15950f860058ac287bf0e3c53943d7871e29c21e9c38f14dd0f361c78a6c8793043c528437786ee29021e0c377147d0dee1bd8a3287230dec518435594460e441aa8a14877b0e4450843b791fe157a1d6c8ff092d0eae47d847683cf079c1b243a585a60b121cdc9030b8a26542e14399849a0a0a1cbc90906fe0e360e9821486eb17242a585aa86e7146c28e891c86b32f4c0008bd4822b0454481434f9492292c03fc47300fe242a043c495010e24121a6cac7056e2b22078cae315ca03be077855d01e22412077c0ef12050ca657882cf15e50c8655a8ab3151a2504547400b80162a8c558400b872e0d341c78a7506d6299c1c68a5706ee291c1ba8329069e0d641b983210016360c6c089d68017002c4f24321864227ca1b9c37313f90d661ac8a0a869f0d3c50d4329865228aa1bac37514710d361c7836b021e0ddc1bd8a89151629e45398a6314ca296c5298a4114660e641aa834d142628545078a03028228021ccca2309f6287a1cbc38f06d6043c54f8aa1151a2a3c1ca8a8514e629945288a49126e292a1caca8f151a29dc49f8a7887230e444ff82b114010e461a68a02871f29a415c8a6a86d7043c1c68a54821f0e3c1c8836b06aa0d345128a27143e284c50a8a0f1406043c500439186f628d21c7c37714850e361c6837b06ea28da1c6c37714890dee5168003145d0dde51d82b314790dd6194836b14510ca61a7832914310d3e1ac834f14110d661b9835913f50dce1b983751b0235fc4ea43758016278a1b9c32113e10dae1948355142d0ca61a78329140d0d3e1ac834f13f10d661ac836b1afe35f44e9436b801627821acc32113dd0d56194834d14090ca61a7832913ed0d3e1a783551afa35ec4e843558016277a1a7c32113d90d3619489f5069a0d3c6bc8d7713990d3e00589da869b0c844f4432986520d346bd8d79139d0d3600589dc865327ac190c8fd13cd002e47c89d8801300244c5800a861f00244c4800a861b00244c3800a85f700244c2800a85d700244bc800a800f00244ac800a800b00144968006859f00144958006857300144948006800700144938006800300044928002856f000449180028567000449080028563000448f8002855f23fc47d8918851f23f447c8916851323ec47f8914850723e447e89128503002c47b800884fb002c47a800884eb002c479800884e3002c478800884bb002c477800884b7002c476800884ab239c005424791c6002a122c8e10015090e468800a8463233c005422b90ea002a114c81d0015088e40c800a842f1bd4003420f8de6001a106c6ef000d082e376800684131bac00342078dd2001a102c6e7000d080e35d800283c71ae400141e18d6a000a0efc6b100150776357800a83b71ab400541d98aea001a0ebc571000d07262b78006838f15b400341c58ad6001a0e1c569000d07062b38006837f14ec00141bd8a72000a0ddc537000506ce29a8002835314bc00141a7895a001a0d2c4ab000d068e2548006833f129c0034185894a001a0bfc4a3000d05f6250800682ef127c0034175893a001a0b9c49b000d05b622b800282d71154001416788a2001a0acc44f000d055e226800682ab112c0034151888e001a0a7c445000d0536220800682831054001410f8826000a081c00708220012080c007081e001207fc007081a001207ec0070816001207dc0070812001207cc007080e001207bc0030806000207ac00308020002079c00307fe0002070c00307fa0002069c00307f60002068c00307f2000205fc00907ee002a057c00907ea002a056c00907e6002a055c00907e2002a053c1e30009026e0f0800481330774002409783b6001204ac1010009024e07f8004812303f4002408f81f60012046c0f70009022e069800081130344000407181360012035c099000901a604a800480cf024c002406581220012031c08f00090186046800480bf0224002405d80d6000202dc06900010166032800080af018c000405580be0012029c05d0009014602d8004809f0164002404d80ae0012025c05500090126029800480630144002402f809a0012016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x149e52c808714b514965598ab50a4e14941574663987e314c62a8c45188e30e44b68c2e8cbf01cc036465b8fde10a4381871c8caf1b543d246518d9e1c9231cc7f70fe62472318c6410c7e110a2fcc00103d206bc0d545f3920616fc0e18167055d17c60be81a509fd178e3cd890a8387240c27a81c30b7d178648186a70ab613d22efcc8f192215d43ed890a8bb7244444f89c7114d0e6612483988307060c48241e7921e0dfc0f343a3874624422ebc69f09f916f60e983348b77161448345b58a0205d42d4c50d055d165e09881330505165634180b88b1f04cc036458d831204c406b81648ae30d1c1a4828e86130c2c18482828a771d5c3ae82ae82eb14040ba84fc8a671e74485453183160a3a294c7d70fba0aba0efc1df045224720b1c15f1266058a1b8c371121d13d62dd8902893f072c1a38497867e251c19c449588ca13a223dc5eb0bce247223cc5e90bde247222cc77f08b1115648385810c2619aa202c703051100d6483868300690d866a18d4509ea22ec485421d88860abc360872283c30dfc2ca411f920e1a6c305866e80731a0c33540378f9a1f241574035920e15f4259869f09b500ae36583c304c100a64a2811a804f194448e4025806e00d40278039000600a40158025004e0ac40f0811f1222127c23c8361043a14a44834361805600a408f89110436240a0ebc4430e3d047e08f802503c200ac02781d70439086659a8b48840b2df40c78b7e83af00d401c802703c200ac4808037092a00a42cb849700060ac41b08529120d047e014802b06c2240c0f0804f0056009410c804d0052009c0128035120200e4158802b000600dc0f082050ae22414202811f02d626640eb8683120d101601c8027005600d40f084548433086448741d780fe241407f8495039210144db8495120e14c429981d6880b16bc305860f0bf212a422883ab08f610142c7858c894320343f441d78ad2242a08fc5a90382075c250853b023d16a634189068b2b074c11042059206009c01281e1005600d44808037009e00e400182050d06241a2a0c4870c69135e4c98506840b081410c890e840b240424a849709c608142b484d712161b3c1574539920e15f4339452d8f4a242a277c2ef0a71086e48782fd070215e2102c9010dfa12d438f84eb0a16110a0f0c037006a24040278039005200ac01280270562081448285b50b2a0d842a0821b06c21a9c1748439121e0b8c4b9852f0a5a1234271828903c211dc17684ee843724244af821b121d15062e4857b0a8216a22cac5b5040a00dc01a89010072000c014802b004e165417189088b2b241435382e9087214bc24382af06c2165448744ab918212aa08fc903023e251c08c41a9837606a22dac0290056240c487838106bd16be48281c103ae18da2d1c5810b23151c29f435f86be243a2b9c7550ae50d7e1ad897d06bd1366487837f09b1081610282e3121115e61ad890e8a5734b417d8d2e840b009c01480351202165c2bc8037007200ac2958003120e24041b082e908721a7c25985910afa243c0e482af040a219c26c452b8a56241a2cbc683120d165626c8867040b25cc171852d040a11da2c8c17302fe1422186c30d123514ae01a80390056009c4b9852a86c30d844874579809a00a401285708aef0bd41d34575991e0a8c64845738a22207a2b8c90301da046c1c0890e8adf0abc36787a48adb2304461849a8ad7228c4dc88a88a53240424a86830afa14cc0e4890b0a5215a616389710585127e24f890e8acf31a463d455f998e0bac664453d9a9e14f22aec24b0585155e17e839e8aa70bd41d045338d06138c22886cf08da119414482af0b02072226bc90102fe11b4275890b096a135a298c907097e235c337421992120e2410c44d7846a0b0a269c4d309ae14cc29844e189c2356229ec4e11aad099e133890a8a771a9448342e9902a0ba44844539875e0e9a29bc3a712a20e7a29ac9010d0612cc2754205840a081c38d453393221412298c4d309ae140a26cc2ed06b507262d381c90b49075e0ec81d70b45135626a84d90a0514be40a84390959086e484837f043511e623c8900896312c422e452d8ffe1fbc162452b9202113425387ff058911e623c84a7120d14a625f86fd09d61c7c0bf844284cf09944ae82668a3b0abc22186fb0d821c8227dc5cb0b9e24721c9c2fb072513e667f834b1a010e4e1b4834306f20e4a27acd43078a3512277c86706b513b63a389950e89139639387330e3d138e38e89c30e3513866a9830d1aa9115622a8900838307040e185a289bb1854309828889471dec25144db8cda26e433944ad89fa267c27f44ab91862472254c6110c1e0a2224bc4971201129e4808683096613a2252c973058911e63f78478835306a42d24455920e1a0c22a44a38ef20a2208fc11f120512864828639136e18c224fc86105ea0d7224ec5bb135616f224dc74b0e9a247224bc4e9133e139a24ac7ff0fde0b1a23fc5a51356168a197c32f12ba0cc21b0c86106c226041ae44798ff21ffc485823f058911de484873f13861cf2226c9010d0611321b0c86106c10b2e11a82ca88eb269c23a44238846242a23ac54705121bec364871c88e70cec4b1833c88bf165c2cf839a88b71a7c33644598efa0a2210ec909043a258410c421d843a242222bc60b12210f9e18683e688ab) (ReplayFast.packedGroup 6 0x2fac1fa46ad97ce0fca33dc4010d5a1abc5f2867b17e91abe3578c028d5b1ab46084359976a0d621f2cbb307c90f365d883cc8d632eb41e044018ee610043588bab0d822eea358c6b117911dce5ca876d97021da65b5876796aa1d865a3873d9666161659083f987c62c3a1f8cab907210f8e34a858507f20fc456c8ab707c516162c28b028d2b2a94295ca7b15210d3e507834e881728341a743df88160f7c34a8d6a87bf0f7c6b9440b881614ac34a8d688a570f7c6b843b38a5634ac1d98d208a5714ac69a46b58d6a34a41d98d1e8d6b14ac69945278a4e349c1d98d1c8a4f14ac698440988121aac66244098abe3342203c4070d56330a203c55f199d100e20186ab197d100e2af8cca87fb0ff4201867b17f9100e3578c0a87fb1ab460c43fb87f60ff433d8bfa87fb1abc60443fb8d5a305a1fac3f507f619ec5fc43fb8d5e301a1fac6ad18290fce1f983f50cf62fda1fac6af18090fce3568c1286b30d641f986c117850fce3588bd087cb10241f286c117810f963588bce879b101c1e686c1177d0f363588bcc8783100c1e086c117790f063588bca877b0ef41fe837b15ba0fd21dec585160d0e461c883fb07e60f9456d43918b0a2c121a7c3cd0a4e0d3c1e08391077a1ad2301cd2307063492209c8230a92180c29f40e792220f3c20940d5856e041c07380d48d73323c64885df0d711b6e16a86da88c30b5448588b30db51176159846108b911a6159846908b9195e48587cf0cad1ace483869f0ca116461e785bc8b1f0ba43ef82c88aef241c46b8650892b24441d7857687df0adc2c8406d8566021403641af8566163a0d5c001035e0bc40d5438585d61f4440f435b920212e424a42e7856612c214ac35b121d0a4e1498963052900261c2800905ce0fba275c90109d6265c20c44ed89da242226dc4db120d027615c809c8b7f16fc48145c58b8a240a1cfc39f12210e9e1d389108c6f18dc48246338c66241231ac6351209001e00386b28b83170448145c38b86240a130c26112151afe00086be85f70bec43b46f9800a1be21f6c73d12110c3e18783ec817302e448044e989d22402273c4e712011d7e27589008cdf19bc483466b8cd6241a257c2b9095d1d763d1890a8eb71e7c48543b781de0eda3acc00103550eb604383ac8eaf1e8448544538006114a3a9c2eb103d1d1e3a389088e8b1d1448447418e8224223a1c2b701a9097e12f890a84c7098c485426584ca242a134c26912151cfe159806c816702cc48040bd817a240205ac0b5120102de05b8900817702ec4804033856200ca08dc11b120504161678104822f045c481436386c6243a1aec35d121d14fe15b853e82f705ec48241818302241239cc365121d1cd618788e4843f087c4844215842a2422397c8a312211ca645389108e4f00244754715913e2442338c671120d1c4e45489108e232294488470b914224421d0c3a112211bde159845c8ce719cc483466d8cda241a1f4c669120d0f4e00483ee86f70fa41e98abd157e0c841bd83d3157a2acc2898ab486f724045518aa715260dec051ca77014629e21e9caa307a500de647803719211bd6483866b135e19ba22ac9070d0611520fac1f503fa0a0a379c3db01da0a7a378c2db0fd60b1a29ac901085214d2377cb2f0ba22cc2376c235088a09aa21bc2f90505106e15886ff086e106a375c7d10fb22472374c363121d1ad635a8a2087a70f4c555436186c23522373c3611a8d0d3e1a78a4c8a4f149c52e46e592161b5c3fd879c8dbf05844a181648db7242c16d865f8dae1e92113cc45044e311a120c2b30482197a322cb7d0c8a2dfa369cc8f0f863242325cb7d0c962dfa365c9030872218c27a442d92061a7c21685c48d832ee41c78bb68d7b2e2c5c68b7d16fe2dc44ab8b688d7731143a88c468d731f4c48e462f8c5e241235bc2c3127a0b32352c69f0cd1194626486688b7b074c19f4537921e0c041c0835a89a3110c32882ae823b0474481444781d603a4482869912050f8611a82c886b70d8c4b3835a87af06dc1e1832a87931efc3dd891c872b24142498446871f1a94483436b892613f21a6c53712210ca60a881590e350ab615687c312150a7e1c585bc85370ac420d4233868a0cba087c29f0536246a078cc450466311a005c6b70d720ca4078837715c20d341eb83c90016043c1b5838f15862b141ca83e114f229dc55a8ab31492292c05284d112010f865288a6507c229e455a84f314b50f865398a6114e22a1c54d8aa315590f261e48a8107c20c8454b43d787c20c841eb8a9b155e002c56246b98b0a2c2a35bcb0d16350fae2c28b0886ef0fac35b83d3155e0ddc1eb8a9c8d6f2b041e98aa315550f4e1bb8a99152e0e541bdc35514f90dde1aa83c915050d561e986b70d720ddc1bd86b506a91ae61a78a4e8d6f149c52f46b58d6a287421e8a1e8d6b242435a8a1f0876287235ac903143e011c50e46b1978a001c5e346af97fe001460046ad981a1ab460681fb181d1ab64848701181d1aae65d82e919790ece68c83711a350d861b08d450766350a1b0c36112211a566b2830f1acd0f7e6b680091add0f5e1e48a8707be149c1b58a6287930f5c34a834f07911a562938a60869f29241a7890100fa292a2c2caff120e1614580467b97e607545f8417982f22412332c2ed0121065e5be819716fd))) (q (ReplayFast.packedGroup 6 0x144448e496192161b6423885328b6b265c296403f855e10bc2da40338a16121c2814025804a00fc019436787020d9a173c48d05cd257e42c855108fd073e0d881ce84171c7c105871c839f073c3ac44ad892612b224ec49d1205145e2b884728a2b145c28a891c92bb07dc4acc2e30d6d236e22188db055d255619a833d039602541474951920617244a5c559073523d622188f48f9f319463c8c870f9d251e077839a91e723cc392494587061d023aec9310eb921863a78860845b08b4147494387a20ea21bac5c90a960dd44c785ac92830da448d493f82ee068c27f49398b920aba49bc5cb0b7d24d627c8d068d871b0c35f493182fe05cc27f412d965e04b4598492f81c60d24239492d96fa193c5bf46318dde2c7c34a43b982b20ee41f3454198e60e466418c9486ab241422186310a810c861aa8321072124ae21584290169102e2178744869f102c215834e9253308c61c45e5965e17945984927891a0a22492ccff109e3402025c0b9009602d203bc90b00ee0a841334923991e0aac648492199ca33d248fcb5316b524661d883a88ca72df43298b7e8a53323c2948c90922f069c0c28756838b18d40e2862e922b14b40cf85329227074419a43cb8d8e1afa1a2c3cb068a0ce2486c42f0e8121862138861116d23fe67884f90fbe33dc68388ca91fb2f840dc8be291f732bc16f8cb091f32f8436c8be282b30d140ac48f78dae20fa467c8c509260e540e286348f9f1f3c40e87d1194e1f6420388ce91eb0abc26886cf11e7263c391424583b6091448e48f1956a2acc062c0c501960a3a477c53f051123b60e8849691d70abc12c88e98dc21ee2473cc871931239664c8ca691c70dfc39c48e19212110c15786e10e8d237e16a82c491b71b4439048d190b21102467c7df19b6232c67488cd99ee341a156c2ad051d232e40c86ab09c21e1c1de853d07ed05661a1891a829f053c0ac84fe8c83190415748c981de0cd245fc57b0afe0a2245dcb5b16e110de21b890e916f1c7c4dd8720915b190431a48a98dc20aba453c641091618d2452c811092610e427e456f88c61bda0aac71d02aa1c92211c90b08460964237856e91470ed41d048a192161b5c45e8532913f10a442c871c912f123c37b429d92021fe4214890108e21a2c27441718d060a720b7c16f02e20452440c67d0a7121fe1cf83d5120921de04f80a1050504f609f813d104d193633e829d8afa19d2134c90b036a0a7413446478886193432340cf819e033448d487587d226b43374873827604e44134871883e0a6a437c5890b0e0a22435c43712061b162c5835c805700ac48545f38d8a1b7435f43ed9206218c2e785be840f0fb43a082070be5217610d890290b7160c2c082889093108414d482d85e60bc4141424d849a027c416483d8d921afa093c67d0b7619ca028c36f086d013602680510175048609081270889120e241845c907716ec01c407f80fe240208cc38f0cdd00a6481802902310f161da83c50e1510de1ae894b0e710bde17b84368d271a4c33c84da835b06b43ac483983a21d62277c4ef122120de48883d5073e20d609f813d050520ce0d88758860b0c1c1828282905f01ec130482d810a01bc0d7482989821bda16fc2df0ff6242a413c1ff04020a0a412c82110460a22323c49b0c8e110a40fc8210dc61afa40ecc99193615d46418c6b18e5206e483857d0cfa19c20f3c36f121e0bb40f34817868a0f2c19f480387b603ac19a440399ae32cc20147819926328a33dc67b19091df66378c848ee731bc640476d989631821e0c3c118691da660f8c348d63307c61d46ad8d621ab23b3cb83172d1d865c18b9c8e7b15cc5b646c196ae2db2357cb5716e50fe61fc8b488d532c4459443b387662c8a34acb11164519ee33d878118e119ee200877d18c510061f986c118990fce1e086af186d0f0633d83c107e610045f4467b8cf630821e0c60507821dcc5d746058b461db45cc45a38b0a1da45c245858ae61d9c5b745738ae61d845ac457387f21cf45a543f987c6161459b43e387660fe459243b387660f8c58942eb8fea0bac2b94565920e162434f84c50cd112c63bd84630566181424784b08ac70adc41186130b4514ae35485648903205c240449991be158a1ffc8df09310fc646d880286ab0d541ff439186aa2a9c1c8869515750ece1aa83f10a562aa21b0c3b306c11ad635a83608f370ecc3cd48198d6a1e6a40accfd1a191fb667d8d0c8fc333f468547df99f6342a3edccdd19dd1f6666e8cec8fa332ac20447cf991a327a3e6cc8b193d1f266468c9c8f87322c64e47bd98d231f23ddcc4118ad1ede6218c568f67310c62c47af87fa30aa1accba306b11eb65d283588f4b2dec5c747a396f22e3a3d0cb7b17211e7e5a88b628017002c5a043ff954e0fc21aac3ff06aa29fa1ffca7b15290f7e6ae83de87ef356c1ef43eb9aba35821decd5b1ac10dde1bb8b2a80170ddc0058b2c86f70ef458a43778f3e0fac1ff83f706f60ddc56f479f877a2c623cec3bd162d0f7e6af83de89c3354427043619a820d823cdcd3f06c11b9e69e86e68f0f34ec37343b39a2e0eca35acd1507651aae68986b48a4f3444293440999721022203ccb7080d157e65a855f0d5633022afc55f19991e0662f877d98921b0661986af8cf630721fecbef07f90fee5f683fa87eb) (q (ReplayFast.packedGroup 6 0x1dac3f4475f8ebe05fc274471392221c2c4db87128fa31f443ed440988121f6a1fac4090fb10f361e683f4919f0ddc59f47db93921f6a1fec9c919d50fee1fd88f907fa30b2346c3fb185117761fd8c26880f32a420345d98aea242c29485dd0bb21ae20cec19d0d1a2402366c8b30d99220607a88fc83eb07d414182f713c9073e0f9823d039d20be3b589d48aff242c1e1882e8767241c34f83b2898f15fc2634867921e219c176873890ff233c482485d8afa16ec42e402b8d8e00aa435c881120d20ce435890e903f17fc48886010bea21fa3bbc779103d1a4e2fe8467105108ee3498906835f08ec30581af010a24120d7c60b120a01cc0d7436585e207444194051921e07b402841eb87060d920d6c1eb05fe06b2261c7770985106e210841a8eaf1d5c48545f985e209240e885f890eb21d44834a038bf615142c0853e83cf079c48743ab80fa0eaa2f4c5e916611aa63ce86a8940322e438849ff85fe0c0414149d591ae27524fec8b3122127ee412872e93f312fc34c860b02e127de1b7835c93eb329c20349f3887213d238ec4290e3927c63b189108b8317342e049ef8dae227a21dc7d10fb1011e023843b1205273664a855f939a32942af4161908a3402097cb2f08f22cc2038cb2f025e2cc2034c06900e2058249cc5cd1271181e3048607051127b6010801f11e2144c48048e5990e2394203496d8d7624223c0cc4512da311a201c781080527ae483857d0d3219c2202c70508092686484880d0e8310e43a04701901a13f2319c90707d2268433845f78c6a26a4319456f8bee12442b741fb83f61c0448440c982b2030c06485708137026c14749e9920a2d9c322899796e22e1a4c3c429132d258e1c0833b12c6133a331c663130d14c60c4853093cf08fc32ac3b50751025e19a80970679192e5be8b7f0c96195448e4665878606d4332494186da250235ecb8d0d7a2d9c5b849e5839a08dc41949e385fe20e2496c92d0ca60aba20dc57f083527860ce845b88b6241a4efc9c919d127761c08334899f0e0419e44cd899e133414449db920e133c4eb4039920e216c01c49d781c203444eb890693b31a6c317407f8cfe11c4274407d80fa01fa4b3c96700060a3a4ebc67d10b619aa4eac5ff117222aa4ccc003054e0a3a37ac9070bfe19f437a4687833a057201ec6870d0602cc01e8900926f24dc483444d920210a422649378d32206a107c9090d76313a0aac72502aa083c15744c38986225a34bc9030d2e24da2d4c50b0b51140628089990a09023e0ae808f02c11936077833881bf10e428040d781ae037c3a141ad846e07440d640a7814e0a3a2a9c69f0c9910f648883af0aa5011e023843d121126be1b783d693372a8c19049438762250a4b7c40f11bd21262628583086a212212fc90b12de097a4bbc90b00f626bc1e1896f92de098222dc4c908b5258616782ae91fb209441e48fb921622e44b045b5921616d43ad48cb920e12fc46b86f48c07180c67c88151336232a1d9c4b30ce50d3e47e8b1d069e2a3c1d989030dde08623e7c60311f625dc62a8c67189e1f3a47fc60311fd274e30188ca8d6b180c35a47d191f61f42201c97711f6100a293c6030a4d157e47d855e8f3b23f43ce46ad91f21ab21fac8f907e9168e47e834f0b462e721fdc8f907f51ebe47c87ae86f723f41bd437791fa0dda1f9c8fd11f20d3c1f943c1869e23f447c83c08e7b23f41a7873c8b0b23f41a7858488030d3c47e88f9080231824e8c34f11fa0eca302c8fd069e18124e7c34f11fa168c5cb43f991fa0d3c1fc43e391fa0d3c1f1432191fa0d3c190457391fa0d3c2b98b728f3f002c3cf467b91fa23e41a7867a9033180c40c43618c060d823cdc6030f351aae30186aa8fb725dc3ed47d992ee1f62203c8fb080d102647d8cad081127364bb8cd8939325dc66d47fd897212f414446d98ffa1cd20dcc6d90372242a4e3c0eb0e851a9635289069387242c14489bf0d8e14ca4e0c205171526ee174880d101624240e9828c85870b8c16147578eb626ec3ab49bf8ede1dc414449bd81320a3a4d3c5ad134e169a4dac90b046a111413349b1921e0e2408485788553240416b803b01690a965be819516fd07be15282a9123507a60f481ef050526be485807b0786097a4d6c9110c16231438a43e185aa0f824d5c90b05aa099a289cab50a262aca051ca7714f2028c25b89008a83242c63685750a8119a6483860b120e047c34d89ad0cd12676481869f0b891b3641282890d9a20fa4cdcd0919e233d24cbc68b0b49264667f89671a0124ce1a788fd07c608641fc86ef163d202640487e8817701ec03e8532816f240405b89330175262e076811c9313241c3368671098a13724c3cc311212314c62a8985844e30e460d8c2285970b5416545e98bd22cba4c1c60319f224d440a879b0d5625ce27087870a7a25ca4c0c6fb0dfe0a224bec1ed12f30b5c252c4a5058d25c6341807b1201002e47e8b0d12e2002a4bbc90f19a60c0c66a48fd95aa037456b46038c06243a47cc8f911fa242a47dccb1195e23ec4bac7ff120125ce6b183de92e30dec1bb44c7898e10cc424496b83a625a61bf833489df24441e784ee92cf213c42682ae92cb021c2498290828305b40a08288915b074c1718296914f229c482414d8a06053427e4511920a121c456450f8a1e) (ReplayFast.packedGroup 6 0xb3c28c445d890a117254ccb8715312a8634a8218953f01ec3764a9d827204ec1414a9b8496256254ccc3917360f346114a978c1229ca4a7c94f02f52a5610c8b5c95272a8c289857295231a7c4f94a8b84321b024c9cc8f1922248c3ee46e7890e264a29ec6e70a7925866128c388fbb1f744b04a8999062a1e6278a6d18e514ce4598532950b0654002892c869f31fc5ba891f173e0f942ee8b71170e1edc61e8b9b18a60f345338c230f7a30e41a74a5b96ba296a541c0050a49296e5b389e916e2296a540cc83139927465cd83cc92e708645ae8b70814f0a5c03180a68eb31aac4b941cd839a1d62302c6050d5923361fa84070fbe277c46689d094ff240c34c8950943b1b5c45989149367287448148ff98ea320c44f88ff19290a6e4ea8289086a0a6a3b6c48f0d2519b634f86a5136619b21e0c3c107e61db453ec22718350c3e16c830e94f71da43b64a798f821d5a2b4c5690ead2926488823f14912726483860b13d50b9e25482e68e8703643a146c38dba1b0a29fc55b0a7d105e1258416892316a4275441d8c1212420a8c1510839124624889c894ef0ba401948a188e22282153c923051e00fe64782a7192100ce019803e94eb24542214999991e324449189990a5129ce23282e68a671b5c299474784121d1a4c9c10101fe16a42838993006506565be819516fd29c6125834c9147244411f88a294df0ae4157410581ca0412161c24f0ed60b0a106c20d122e0aba509c3c10ed9260e48184390bc11d1e484841113261d1a47fc57518d51e1e3c3853c8f9f092c4ae46bd8d7a0ff447f46038d7a180a306c6bd13050d3e50986bd0f9d028e051860d069d24ce30680a31265274e35e88fe93a31af44e9476d94261db22d1c0a30c1a168a3deca130f79159e50985668783028c30683c08e7b028c306873c8b0b028c3068584939f028c4e846058146183430248cf814618344e743f9814618341fc43e381460f8a190c0a30641086630682188ae7183405185728f3f18343cf400b8c1a002c5a88b648cf7284c30680a3119e19ea270c6bd09c114f635e853c94db284c6324a6b8c1a2d3a534c60d1699299e5098c6694cb0f1c1d8870a91431fe445045038d3616a426bc4d70a05254e48883a712a60e82320c4b30b5213c2200c63f0c810fce3068a1301460fcc3b6898d080125ce35e879b12e5298e1028b6694c317f44354a5f92220d3409c825294b72e245a986c09447296c5114a5d805e088252dc8b300f6242a50bc3db142d06460c8891a8ec31d841e64a2581b2289252cc80d01bd295e2468706864b0c941938260840f05d4103498d985e1e0461846bd9a960f746a6453b96ee1af2091c4430a7624241bf81f703a60b8c10f41218242048c0874419883a263420c49c1810e141a0cac19503260a3a306cb43026e2d1221ec90516d22dd44e04137920e183409b8904873f244412583d5073d0e8e488823f08790e7e48883a3073d29561ea897e94a70bdc1ae470993be33da383c7070e120a22528c7670d59290e3b9840285bb0b745214a4f956a2acc29185211239293648782f500a1035606c80d4830714c40c1499b8146266a452cb5d16e22292525c5dd1879178e48587f908e2178a524c3af05ea10f44a983a6851b0a0c042828c92ff0bd41258918874725fc1d145fd8bf617f4144415f81b6057a263c705098d291e03e807b0eb52916083810904ad290e48581b712ed258615387d712c1024614781b5012129061e68b871735024e049828e947f157c6724a3d8a82157a51dc90b08e228da1e6c8cf07991ab646786ac87cb233c1f247ad919e1eb21acc8cf06b10fce46783f28783233c1e04401919e100251cc1d309d928de48588b90a6512d625a87ef0fd125864b0828e928b0dfc4a2420792122034103405b8ab6104a02cc05900b605e251ac0ed068128ce077855b13ba240a031c29700c60a32518c9010ff210a42744a2f922222e43b1872e945b07dc1c4835e8cc730fc3314675896619fc33a433181b60d241984a2b8da631fa48fcb8b0d7a191448f4a299222182c46a88c30e21289e22184d1084e22da0cfc19f0f1e1e2c0aa4a2587860572511c3c7116a0572181c303121d28462198a108b83240c21885c08bdb2cbc2f68b308387240c21c869f038522961028b8686a30d4c1a8422d8d4e2292078cc45188e03c411645c38b8a170c0238383042928862d6898f931e16aa50fc6790d0a247250ec4310b9a16fa4b3c005055d154e46b85ff0aa50d461a8896692d325a41bf808d811a0cfa50dc48f09f9286607789688af7034c079857b0a8e156c5074a1781da27720c6c18d030e246a50acc450a76311a467cba9033a2e9a1bbc8cf06ee2534593437786ee2cf24a6cb2f16622c7c4a68b1c942731741278c5a942312f44384a0f904a23ba506c23f11bd282e0ab82ae8a33146428f82ae941312cc4804a0782620c044e34a05929e056a4f2c493029918062fa85ff0c02241448883d1047e155a471c2fd11c5275626084c50511272623286f68fcf1f9c0fd82c4853f0a7c1c581d312f60cda4abcc9913ea277a47ec4b30ce923e62af889f992a325c3698c7f0ee512b62e4854d0b551116364889e825720442564123824604ac22247db96fa064c5bf47a58d360fa23d0c7a50f422df45bf8b7516d2255c5b347d98fd6)))) (q (q (ReplayFast.packedGroup 6 0xe8617686f3074105c634f8170861f0db40cd830e874323f41d0891115de19a448248fd91fa2282385c8250e1523f60838109099212cc17183990d6e24020b1c0d902c50e8645081070212094c47e83b1026e0bd41d0860b11fe241254dc54b07ed064e06d819302b523f657788fd15fa194447f890491fb2bbc57e8a9b120223f434d88ff12092c8625f883a839b09240e6430b8ace1f0a00bc013002e0c2c40a4b1b8a8e101239ac6850e692c6643b82c4962f17942f682ae962b19f42a885aa962311bc1fb4aef95de22840848107073118c64cd86308d0f06743434aef85da2c444808aef122226e434181f709660e2457186730d361bcc4824b1195de244446b81f712b1108e45c84228b5b287c2d64aef9622235c5774abd953a2af24f7c7f913dd2c4e1b88738962307dc577824b12ba157426582fd12021a0c4dc81f707122b8c339869b0de62412587c2e90599124648084b30d060724480868309212c2e1ed8b0a81ab04c406a45058a0a268c27f4b0b83a628d2584c07501390256141859701a9018e04a8062960f1fe421484e28d032444459868091fb1a0c47e4b0581da133a544c125051d28161c78b028e6b1fdc39a4a01922217fc50048b18abe2a2464a4687940a1a1a39ac8d311621cd2581c6830966136a580c5bb06bd2bfe480847108992be62648af895fb16ec4504afb86e21ce257cc5f50d36049a57bc5f50d3619ca2f5c1090bd52bd6586863095e7343c3554af181c6133a0b0c16119fd2bbe17e874695db15342d44aeb826e19ca574c19d0d0602d2573c90507a203b40bc466b8cfa17f4335499796b6265c4e846318d522a9c3188a2c86d71a6c1b54ae5820e04e4074874288f7062423d4ae38b7615e240ac389136215e42f5c107050511ee06d816282cf17ac23d815702ce0f2440a4ae18bfe19f456e4adf8ed6093c4ac4add8cd6268c3384adb970e0f92552caa505052b2e2ee8aca8a9f03ec2a783f680ff240425e807e869f266c1a74ad9892618d2168c2d105c20b224e2c3c314390e0e1c1890e8bc727142f14ad798a61ef256acc6b0ee512a65288645083906ee25481bb07291cf620e873d0c8a29421a7c6a9154d07ce617890916ce241460d834e839b07cc0e645d5921230bc35d8a7a840f24244818699099210e42f085d5040d2b4607882b91429294e48184390bc21e9251dc2d102b1255e67087c91912255a113c9091862089c55849578876255a4e9c97d03da027c0508a528d03209438943eb8ff228ea1dfc8d30d0219c2187c3bf061d0f7e1f583de92af255c4e94a7991ae12824d0c69f12121bf4264880d134210e45684a57920610e44088a57045a17844ea4a5f891a13f252bc69f0b0e21bc4ea8a1a852f07543d4829693d311bc53c48ef8be224c43ab4155922a055429644a189921282203cc95080d081e48489030d3e203410347018d1a30f2200c86f11dd0fde2fa84010c410ef61de83f68bab295c38040e7879e297c07345d393d2274228ccab50a322aca20fc5d30baa247203fc9010ff2107c03f43b38cfe0eca569c3210d292b2e61e8aab98a629521b0cce719ea34243558361077a2aac1fb4ac5958a31ca554cc3d18a61ef43e18aa8819f2ad40678ab2919b32243be88cc825710e4353812a955330e452a8979190e2aa2555c53d0a4e340c27c4a9f98361eb2535c77d11f129a65a98b5b0d5e2aaa533cc891931205631c87528f5b1ac44bc8a6d0d7630c43b4441d96a616145288a63119d065e25c841c83232df45bf819703210d4667f83511a011d661fe8cf709f2341c40a87588abb0b8c2ae42e781ea0344173457b81ee183c2bd43fb8f5a0fea1acc35907f51ebe3d687ae89c30d643d743eb89c20faa1dec4e107791ef653387bc94b7299c63c4a5594ce31da1bbc37714d50f965d083e4945b2cec5344a1d85aa2a7a2e1c39b0b851e963d289068b2b06742ca42ab8556241a299c5331215194632889068cdb19b44834a11943a242a47fc13514a916262c48a1091c7238c48745538992154a450ca2d121d0a6615083db046a0b8c04181d305311996010801d0cc9220607088808c2f04dc30b48499596241a20cc8a112150bc620c8900839f0bc40e743658dfe212211bc23706c9168e2d18a5a8ecf23fc2a046ad8ece1ab2568c1750885233664c8c9511992b3e09d806f02b92aee55a8ab3157623c24ecc9050926276255ec3b10741053634d814c919f233c356406182f201840c048a5970e1d822d1cabd11490f362d183cc80ff01fc4804acd84321aba3b3c73d040a1d9a1c8c391080d29b66288a6c959712cc34d82aa95931a643194ac793be274a562cc2315612af655e8b869587021c149406380c60a5a242cab51566121447847a593aa1e92349c48d0d251c8e36787490e452b0645c8910869f1aec1a74abf8452091255ec64516d12ade55b86ac9577001428c46518d36194255cc3fd19ed2ade54587668f0310bc280415182a213a2107ca6d0f02083a558cc3912f12abe34d8aad89960fa2555ca5b040a2e1a538c3590f5e0d3a3a3c911079e29c210bc2170e8d031e06380c88a5f14bc4844aa9993231cc4fa8c830812273435e47dd973e0f92155c5f50cfe19ba04dc2ab0fb9018e031805501352a9e59c8a68954b07a441c428d87320a324bccc4f14d907960f28978890b) (q (ReplayFast.packedGroup 6 0x20be07789628e1722fc29f469781ca0cf2345c70b120d197617686e886f3240c07683811646020c2f5895486870de41a1833a8167240405980cb14b119660fd8707094917c6174880d05910b7616e890a86d720441b545ab922a14b43ea82ae8b230dfc17e8590887f0f3c21f4557879e155a0bbc63702ee18ba297c4390be1071e0e3890e8a0b0b5449544cf81d211ca17bc2f700a1071e0e3890689370b8c297422b92020a743458471133e139a0e3c9e90ee21dbc42d867d0ed6071c4be809f15fa2c9434d869f120a240c59183810bd60a520e3c7710ede216c33e85ff0c2e234c46a88850ed6093c4f4895d1212126c2a888b50456216436b8365107e283c176834b01de071c23989630706240c34f843907da26cc34b82af108e082448e880708ed126e3b8876b049e209403f895d06ca2422115c5510cfa22d42ff846f0c4219640d1865d02ee040407c83f7120a20bc42c86d712ea20fc11585510cfa22d4237810101f20fdc48288ff121d08ae2ed88d5121e1864127895d1212126c36b88590ede1dc442d82ed06960f6c11582e90a0a10d421c8a0f120603bc267422b8d6e07ec47985ab045618e2245c48b0f821ee2537c5e514de04b256ec43910221a9c24984fe855b00dc00182ac8127024c071828e958f203437e84b4957b24443b783e691c324443b183e6914f229c4704a3983f6086a504c4cb094a0b54504455d83ee1572486c9090e9e24324a7c1d51471145e17685168eb7242440884ec8b6b1d6c2da807d01690f2e4c083ca82f3253c0bc4aa58aea3252505c0ef01da18ba503c85b0b4926c634c853889d713ac3af8a0a83fb243c0fe89b093d32404259829c851b0f6c14649d3921e0c042bc498b833a136a4adc80d1655252625984c905a22402438c91105fa1d1a427c46305e1200e481838113150f4e17283d28ca70bb450b439783a6200a063c0c7072d0cb6198895b0659153637f88708a17040407f851889e30814329890488db12cc23687f90a1610a434184f0834b1534427883e82fb06940be8504880b2604202895d1211019e16980668bcf0ddc586837a82ab0b5c0aa41678bce059a4a1c3991549228e4e9890e90d304d44a143f99676240210cc3f9043120de5038906902b0e84487442581f61092402cabd12211f1640a890e8a9f040c2a740e781ce244223ec13308f91db659e890a8c93096c3244411882224223b2c38b1615005e00b890e8ec32b844834171896605c23a0cb03120d0c1e1838ae487670ecc483473593d2242a1dfc3bf120d0fae1f5890a8d670e0c43445f78bee24122b5c56b1221186642f873481ab0be406a461795ba241a0cbc765032d163e3b2876c8b130b6c2c742ad855a323a250c7411211120600e80190259116e011801f0259113648385ff0cfe2b720d7c1af121d0ffe6708ac6861310ac05a41af920e08040ff82bd05820c2410081ff0b2e06ba184c911106e04f418480850e7e01f4126844c84830f6c24f41af840207fc0d789030482004c04a411989920462120c1f7058207ec413808511ae242440684c90fb20904485421f91ae162410f41af921e08040ff82bd0582241c1ff890f03ee242448381af0ed607ec46b87eb09410ffe4888837027a0c24042873f00fa093422641af87fe241c46b890f040207fc160890b0afa1bd42cb86b308b606bc0ce8971104e289223ec08504810ffe2648906843f116425a4049843e012410a43ad8bd6086a08ec7611221034649c839a8127047459f809281930344069847d09020ffc30c83ad0192185a335c90710b619aa2aac911153a228a175c7c5100a0baa2a1c5550a86100219dc33f12920cea596c8271419175e039813302b905ee3a7845280cf19f416d82d512022d0421487fd165a1c7a02fc06700be05ea156cc9112460ab2064c433098a175a063c1f71211030606480c7018215c25a0c545130d2cfe08e803102292cf603c82a104c906ae0e881aa967721dc1548282967315f4256418383062412550c82512210e5e48482e3072d1ca61e383b50e510d762dd835c8f972c744818b0d0dde2a82046c08d06691f1e3e387cb12392cde1398c8e92ab112c08e803112a925a60e98968966b241c2ff881a843308644e84af1851e15c45784b33992e157a596c75f088515262ff8289104a15242004b2b8dfa1f6248fcb5b087a2ddc48f41258ba204944814b29808e10e41cb45a3836e09aa082c28f0a62041210cc99b0f3a2c9c5538b5d0ae6168c10c4b2586020bfc43b4b2383a20bfc50b4ac9869611ca503c86f15910dd62be837490ff241434d887e8c830934503882682ab1fec16a8154884b03f421286409513093404a48cf96d2233a244c81109121ee21adc9010ff20d6a04ac2f701291926324864694c7243c176838106c5263e60d85d492eb240423684e68f371e6c3c383bc8b5b13ec2be85ad143e263a2d6c57d09f616b216dc2db12e9233652a87c9119904b65978b310dde240c0968a888ec3182c38a475990ee0b5411a82c488231d344318410879b33c43ac417f82fe0614003421993361e745938aa70d2a08645348b530b0a0f34531876095fb132c26d4aef884e269a518c7db15750e860fb83a08e17216c57044e792021fe421484e6865b036c1a4832c87cf2444459870a87770eec1f348fd880a12d2232c4651461) (ReplayFast.packedGroup 6 0x23fc482869b0ed204ec439889f12061c2c2ad84390b32171244fc3cf121e10dc10d89750bd51f4e4df803912121dc43b789810842241c42d829a896f16143e94039913a22543b587710ede2334480889f096e00e2466c185121d227e2ae890e8a472ad42918ab287ff33843e4843b11ca0ffa348c13508f5096e348825a8fa712a44674185849625720b9c173030a18d23e5c3710852138a3e3c77d113d1f0609a89188f6f0e3c43a414d93aa05323dac9110ec623142b547b38992235c4ad479b85c60f823b4c24b087d1d7e33889a50ce51d0e1b8836f0e491b36636890b0efa2a92362c9110d2b241c2598668844f2404214875e841f089c10789788d0f244412583a68cbb0f741e7872e876b0e0432e43a58026003420783a487530ed417e83a88ceb25e4536898d0ed1198e5288655890217b4542464f8b0e19d2308c90b0ec623ea1cac9050d4e156c1ca4281920e00d413ec3a1120509c63088a7284b70a0413e827104b6172c50f80068c93216446d423783fe08da072c0e506920ce2323c9ff12d517064d989a90b81187626583e8831f193c0c789048bab323c3e98c908ba308e432a45b5986224241be87bb14fa17721c6c90905c60e322c8c8c515b1162e4818b1d0dde0b622a1c91f0fb914d63e084888a5b2a44481450989ba05c2235c61d16fd11a6480899f15da14d2223c0ef088e13d220bc7c7191d0eee16a8b1886fb1ecc3db898d18790d16174880d04960c621a1c99b0d290c8e24988110a11045607681148637161c2f040278e9a1d2c32480270c8d0c6641386b685b32c9c55342c193aa297c14441e983d207ae16b8b188387034c07980f70c26150a0c6c3831229062e485852d0ff616d20b2c3830702240c2be85be82b70b6451d40cf8dfa29e2057c0af031a0eea054c4a30f6a1b8c41482888147241c57289030afa056c4838ae512061a7c05084170b222c0c55183210f3a0ddc0058b1d15ea2d843d08b53123e2e4c3ee83fb11fe34dc1ed82ed15fa028c09880eb01b225ac58687cb121230bc377803512e229a421c8a8f121631ac4e8868d187a1ecc0b2890715ca240c34f80a1082e164458180a302622bf44b88c6b15460c843ce837700162c7457a8b610f422d4c48f8b930fba0fec3e58a6913a21a3417683db01d625ac6178c3d0f66159c484843907da242c01a8a8f0d0a132c11d86ef161a036415b88ff1a6e0d1c1a488f1083a30943318c3914aa02a443286b91a1e0d9435d89bf12f231cc06784f919e20dbc18b8c1b19c2175446640cf90ce0b046508aa912ae31fc18d8a230dae0f2452386868153241c57289030d3e028420b85911606028c0988afd12e231ac5c98aa306421e7458e8af50f9629a44e8837716c22d4c48f87dd0d1a00d45478b0d0dde0d1c1a488f1083a30943318a5505da0f6c075896b185e002c3d083fb187a1ecc48589090872036415b88ff1a6e070c2df89990b32167c2b387c9185e30e41a58909120e132c27c8cf106ca1aec4d080a9137e3284670831b0d9a343c343861508d2123c067416586720cf40ea81cb070626cc0e185bf1a1e14a42e88105003623c420e8c25121210e461786bb08ee26844088ca1019f31fc55440a99212241c35d89a112f23284639843b19121f7c64c89f513be33dc683879b1a1e1aaa051c90715ca240c34f80a1082e2bf42c88aa306421e741bb800b15ea2d843d08b53123e2e4c3ee83fb11fe34dc187809f07b60bb427c8cf1104e0e6414185f903a2278c11b8c1b0686242c63585dd01462b9404f80a10506209c1cc89e303a2241c481869f05da03bc585833b062602a41718b2903d613d2054c90903d611aa051c96b12260ce41a28909185e0e0c1be8349063a0c6418f86bb038630f4067868719c21eec62989a1133202a42b38a5519421f24051843b14d21f7c4e88c23187225e46398c89193227d44ef8cf71a0e1e6c68786aa82b7241c57289030d3e028420b859116060c3c04f83db05da020c03a818b02b6132c09880eb0e8603640b2858b1315056e4138399050607444f1834312a603bc0ad89030d3e0bb418c832306760e0c1bf89090d8a11aa0adc15b063a0cec2be8b0b87060dfc23589089607132c2be898a92a7074403a82ed12260ce41be831d01820c640ad809d033207ba2c8c90709962b94481869f0142105c2ff886a882f240c34f83db05da244420b824b03fe07444f1895306460c64362859106760ce4484838301de11aa572c09f01422c8c04a4835920e1a7c29c4417922220d420b4ab196ea2e2a053c049014d29be4848c2f0d762ac2277c911047213ba36cc5ed14dd18165a982050c091a2634488d30db116a6151875285e316a41784655879e19522abc55712210bc633f82f0822b04544814ae1921e0dfc0fb857893e7241434d8493038904561c581148f8f1f1c648444f8ff2113a235c9f312050bc623582f09507216c42c8551130d25c633e897114491c5e38c87170b4929de4f685e5150604b21b3c36f06cd13a623184e8912f1dec44b43d5875e08e41ea83a893ef241430589d893d3242c11a8268938f16045a0499f88521692248c2e314ee24221adc9010d0610a41ad87f9160e1144367885b092125d641c831311d9257e4fb890e92ab03644e3491d8cfa257a1e6c9f50abe10241e649158b7615e245fcb21120d))) (q (ReplayFast.packedGroup 6 0x273c55347c78bb600e4455442d9206173421647c1920a2da41028ab68b5716ac27d4777955626144e8476b840a265a3b3cb710ebb0814520473b96a62af21cbc3970abd1cb642c84ad12722bbc157471d8da631fc641409186620242211c42312151c1e48180ed07b60bb418281788dd70e0428b42bf857e328236fc67f109d1b3641c8b53123d005e48781f7002d1a1e61189a08baf27644fb81370745081e1d882068a5f23cc2c484ec840f1da44398769027223fc4828769026e19b42eb8207121204ec21c89070d32092c37d800110ba29fc01a857712021d6458c834512160b6c01c86c711e6048c297875c8cdb0ec40008769027617122ebc3b100021da42eb88730ed1185646b82688baf04ec1d689028b93099c4d582db0e3a24022e2c3070b87209c1d6459b9552242a2b4c57d14fd129e33e837487a30dc45314207920e0f4434d83d10ad224040008a4d040d094e1d88252840f07b4483885d0c160dbc484890310ce081c0f682fd11ae257c253897c840f2ab4103897c8ad307b4483885d0d0615a417e869900a2240a2b4c4b309b513d642e874089bf132c16244a790ee022c1e7897e87a3092c1e8443f85b60b1a1e8c2fd120a0f443e042f1920e17fc1d9422785e224020ebc22703ad10ce3f788088803309435843d7825a2a521b3c887111e185a155c69d055507c60f8810906cd094e54e8253087d0eae48385ff10d50e5e3e386cc863b1a6c4f2406d826601b2188c38114690b0e3648776856321dc4be429f90820aba117ca6d120d089663f876681e303c44b6422192221de44d6421595ae01043de41cd813e25ba0d7c283105a03641eb41898dde05a65698a8a82bf06240af40c98db22a2a059cc99190e014e55589d10083263461c400983ee0f6c004891105da074c53986870622238a004c3db053e240c176896b01de241c34f81d3001207dc1bf857d05c6170c2e48041033a05a4259890109960b2c48584c5098229cc0e68571009214b439d872d0e6e2ca400181e705860de416388b70ff6166c47a88f30d8e262426e840110fa23ba020c00905c607dc48381690966240426582cb1216131426081d306fe0bb453981cd0ae203241ed829f120615f44b580ef009214b4396869f0d961cdc43285c300060e5c2e485cb03ce25641618379058e0e6445b87fb0c320104059859b11ea23cc37582210d8e014c4c484dd080202f443e807d0ad105a61ed829f1206241c34f837f001207dc2be84db05da25ac07781d314e607342b882e3009214b439687370b8600d42cf859d1202028c165890b03ce22da064c04f14b902ce02082210b3e167411288b6801306bc48384c911ae0f6c14f89030d3e0dfc17683970afa15dc26d866d026e185430980090ed61164064890b056202140fa400986fe0f6c14f89030992235c34f81d305da29cc0e6857112d6205c1718049101a1c1c3f48009016601ec3ec890a81671fbc48040098fe201240ce86df02d2061c0048215045e08840178a5909be02ca064c19d0c26185430584c907b60a7c481869f05da25ac07781d314e60dfc1cb876b049e1dd422c890b13760ac421983c303ea17140ba85d700e6032418e826107561fc416a859d094d08564a08738839b0b8c0fb83db053e240c59482ed12d603bc1bf89070afa1a7c27a899d0532242c15c81d314e60e5c57081e70e720de418883130d0e0734140893912021b3c05186f1129a0854016824d05052a9e3778a9480b7161c02d4a2d921e209c10d494d8e6e1cb439246a98d522a9c516894d06852b962fa89368a0b01ec2824ad994a204b45454abd959a29044cd8ab1840a28ea554c2d50afd2a965518513139d2a46586832094f32c343604a7386fe0cea47bc85911ed29b6341853894d308e41e78a9d07512986159885a94bf1f742da4a5b8dd624e252ac9750879291e1a18a8a94772d9c54549b5920a1a64317483d930220f2134c9070992047a032c90b046a26d41348065051d288e4828b69040a27e65b88ada86430c845538a2d129a2b4a45ec89d0b15106620c890a869f2c34377834e8bc72c343ce44198dae22f42f184188a871e7c2a148cf926625d43d08839119d275e49989750f4210f446749d198aa29524d4cc5514b51ef662a87bc8d1b314c52d437d8d1a0df24d2c68d187d17762ee837c9343177461f43e597120f924cdcb8913a1179e2f38b5e9317179c5b0400b8bce002a1bbc37716bd25d61bb8b6092670ddc00546af92661aba360c9330d811e764998b5c8d53266c354464f93361e72190c3210d510de61b883830e7102be05580ae860b02141bc40938126240a00ac015060917ee2fd864e86cf0bb41b345ab8b56242a1e5c0f7079525c65308906897b12f4483495791ae27e2385c70b120d1f2e1b787ca8b83170448143b5876a243a223c0e9088d25561c08b0a92a706744b849498262255247dc0f5157921a6265894890530bbc43442718ee209c20e1c82303851826246860910512396265898a90131bf440444bd897a275a2b7c77b0add150e3d08542919f1f741ac45438a860d62466c90516d208143d1489d86421e7244cc90516d20814558429f81da0a7a41cc90516ce191455847d387060e0427a470b8b0e1a92182c305107100e63e980391212226444e88950ee21dbc127890f120e216c30b82fd0762) (q (ReplayFast.packedGroup 6 0x1f3464c8a6f087618320f9cc1b121230bc35d8aca838f19f44878381120a04f4018869b0c2a071c4be899702162bf20e3c13d120a1a4c48783a1121222e42ff836503e615440e388250ac623dc32e810b06960bb44b1849701de07541e58a0e83e707cc09e8905079a243c17e83cf11260e8448483650d260e043368289056e280c07789130b86003412941f39a6e243c09e890519e20e8448486bb183619f430a8ca11a1e1a4c34d8c2f11720e043228b6700622e4c67082ed09f224bc586837b12661e8c0f98aa3064225d453883d50f3a2a3c238874108da10a43fc895f129a109410e885a83e7241433e86151942343c5c98c6b12121aec6178c1b120a19145b38b0d06f624cc3d184e10f76159c63f86a912ea20e43ee8a4b15560ffc491899903e60dd451f43d5956a2acc47880cb0a1d0f3609e89050cfa18546508d0f0d26243c1d08c2f121222e43228b6700622e4c57286690ec21a2c58f84cb098a16ec3b7800b0c9e25f417687a3183633c44c486bb0df6158c4ba8ce109f219b45868d37145228041a18a7107ba230454a849f079907ce6708c7f19e20ffc0f9803f07ad0f365978b310bd21b642c985ef0c721c8a1b6c2ed159104f6488824b121e244417e83cf069903260648a508243308c5374085922204f41cf405f8872171a018c0310456242a018c7d70eca32845c9803100be24041598d0f0966243c1c082ed046e1fc4570835f04561b7c0fd820118da1434042890f1376242421482b30c9e24cc4c489750f42306c2708c2f046e118c2ba867f18fe0b9c1fb88951a6e025441c8750810b0254482405f84562a343eb8901006a1d946508b93121e26ec0428b93151a193c49987d7120200d458f898912ea1e843b2890f1376306c2708b0d045631b407f84291a1e08d42ba851309660e042ff8ca10cfe31fc34d84db024e238c42d8b0107a22424617866d03f61aec3dd8d370ace1f0c02f8ce108762a8c43e853b0fba292c5558c87193227d44ef860319ca157c2a08a6f184608642f285ed0a39021648283db01da048408587f1140a02140bc41218aea31fc636864f12662c7c4c489750f42306c2708a550fba17742b387c3120a2c341a1890f05da343c1c0835f11420f544848c2f1a6e1aec5258aa3155621046438c23193229bc4fa85410812157c35e405f885219fc36484451342110403e83f68063240433f87d70bfe12f425983cd01ea13a4487883b023e241401a8875071e112c40180310456243c1c0890507b60f4c07684b30bfe20ec11a83b506da0484133805f0a2d0f363eb868b121e0e043b285ff120212cc43a838f0cfe047c48283db07a62e4c546864f006a2c7c4c48a550fba20ec40189d71a1e08d42ba8ca118fe08ac6368b0d06860ed41b7836d183604842ee8aa3115a159c4208c2f0cda1f0c6118a4b1a6e29bc0208541079920761b783b48a6f17ac29b44e992021ffc27444458ffe0b4c37d84448557235415547d790e2243a3b2c901121e12fc3b288d70bfe11544ed82ed1092241437980cf12111d96487891105fa0f3c57f890b04720d32113c5e50bda259a07fc901096603fc113404198fe01022efc5710ec9010640e8041190d175663f87cd0f86321c2ba8c6b00a50106346804113510d462ef85d506a1143e0da89c489231f5c24284b686a3107c2ec409b991e324400c89d90135058667f8d0102c224941a88991109a212c28782a1085e12444e08292947f2c7c1a149ad985e242438089ac905b20b44894a358d360b02165c2e30595133e17984ce94272dc43ce868f15291c4e125824f0e251a4e3b88692841f309461c820e93f31aec509460d93ea277c3068541147d063e5bf818f16f92796011802101e1276607c80fb1429040e08081031429006600c801b01e127461f0809f063126ee176805080ef01dc28b49ad8d762aaa4d0c32514c5158e48788b50bfe1a4c412865d05da298c18b8963092e03bc0ea856307960a224cbc295164a25f24c6c8250f690a7e17d8843053d262658686a892cf259c0964985952a2e4c2e946b198362a7c35889a8844b08942af496f921631b42ba8a4292db294424286c0914f27cc45346f18696258a347c45b157519de0fd86f08c7b25f44c740078cee1a3c31e800692bf03ec0818a9a84af095c4144169961a17940b4494d83f61bec4c0843710b615141b88986928319d463942278202089a471c4b3024e228245fc5ff12211d9e5b48767120921f6586879c90831aa45b48905108221f2451c89d14aa2c343ce8a22911f17944b9487d96e21d723fac97913511c7e3fa874b0e3d075e3ff82d503ad10ce25f84328847242c3b184228867235c219484f8e021dda292c5e50a49014e611805290832a5453b879c8ea31f742ee8a4b0ace0ffc5558c450ea2311a3b3ca950ecd205e46b88be901f2a54566480996b627e2383c9ed01e10e9e1e782ef074d014e4d280528b73243c34d85b9071e1c1c482466b921e0dbc45144e9885213a433547f1846e17aa2a7c82706bd0fde2a888b510b2153c46d810107ed0f5609e83d480cb242c54a879d0902116c55983c300c914f60e481d68167308c4fa89a50165149e48883cf05fa0e9a22cc53d1a1e149a067c7ef08b2033a161c6fb058510ce3ba84328e4f203c39345a38786168a06fc69f01bd1f6658e8903117a) (ReplayFast.packedGroup 6 0x263230ac6b906a2218c2df4603961a1bbc523420f841e31ca300c8250f8d0976672825c879b1b4c1e645fb8dae216458345f5921e17d4438421f901a1bf410f458f8a260fca15ecce70b1e0af22fac903006a24021fec9cd157213e418a40af82b202ba12ec58f07fa09722f7cc2f13f2242215eccf1057917a611f882886bb0d742e043f598da04846398c1b184630bc52581f319c2242c1fa8cf109f233844858909086632842ba8a6907990fd663f85d5008215d453483f484ab1f244e6843b04a90fd664183f5080e154a2ebc5750799164e327858a8ae724444628a2e887b262c21e4569905a0a0a2b0cc6b03e5154e6788ce109f217ea288c07b0095083e10781208747308c2ea80410c050d4e071835308e50d86174880d07c10af63f6836084d3001458b422386e60aba0b3cb0d0d51046635d868c80ef01dc40a890880ef01dc0b381190f66244208cc16700ee243c47f89050f660bd457c821b03fe080415e880480ef09a407683a30bfe059c46b867d0232154c485890f04460e0459f807684d3059c1d188d70cfa09a448243f18a8a288212ec4df04b90f363e48a670c05082e59886d90b26082a1dbcc8313b22a1a1d7cb0d06410e8e488890b047e0ebc293890e86ab0a8c13343158fda17ba12acce507fa15a449a84df0bd1091e25c856e83c713e42b941a999ca15a20b3c90f0352059c1c081e306be07fc1008a88844716ec30b41e38352059c48782ed0062042408381e3121e06a40b3810903fe2a220f1ca1707320a1435b41678062241424985f5121e242c1d0890910220e04176805102ce0ed41af81fb10c20f343b188b910fe231439a88ea82cf243c1768051120a1a6c2fa83a1121219f401885bb079a185c1df88d502cd073e61789090d761eea0d4c90f03520bb40e7890f03ee07f400987c48353243c01881a905da285c05181e28443285c0f1c28507c106a648786010062241412a88c50d36175c43f890903520b541aa81e3121e081c18a41e3921e00c42498811118a24dc4248761062a16042dd86e30ef21bec11081e3076e298c3dc87110e8615841f8824704461e2440043158cfa047c260868a84e7306c139425d87be341c2884255920a06a4487860105aa19f448883a3047e1a6c18a866e83532424487803104aa2354469825d035200c448782ed00a2059a12ec90f006206a412e460d83e61f0c4738603887627d42fdc7df0e1217be26f8d070bd30ef4288c6ab09790976018890904ba000c48782ed04aa180416a890510fe1a6c462849306aa144450582af0dc201ec1e18963046a25dc1a5826503720a8c37c425d9212243c176805104aa234c46a803104ba06a40b345c38f2a1e6447943fd87fa1f822c7c3fd19f115ce4ef87e08ad3277c67c45639912326a2afcc870f9915066438c9a8a5724cc3d1450f8f3e1e8a274c9330f41002e00587a089bf34dc40c44bd9a6e1e1a24ccd3910310f6669c8786877301f437b42d391ae24420ebc2d303ad02ae05583b884ef03e413b410b8216241a1d6c0f5107907361d6890e8027004c0e640af815a02ba182c93b060906861ec81a085570aac48344959362241a1d3c81d121d045608a890284a30e9c488401584a20052236c69f0bf50f2e07a83ca88c70f542b9444b8c2a241a222c569120511063af890682f305e4482442595ca241a1ffc3d50d5d0bce179894887ef038447d43d7909e26b21eac6a90f3906a617680a3142e0a141f041678b1e20443b185ff0cfa241443f88c50d36124c1aa89f70a2218d432188eb085e109c0b3845306e6215445b81a913010976487838104ba03b403b425d806209742ff890f07022414462869b0926282c03bc2d5046a01da197c371065d0f3648782ed0e8d097648782ed0e8d09564888909121e00c416a823f092a292430083a310220f742eb89050d3600c44f98911121e19f418a886b024e19cc51c8581079a0edc12a84990a56237443688d904ba1aca18ac911062a08040ff8a9c84a71a6c2598252879b243445343758ace1f22090cc1b02410c8e0ea8a16862b132426f43119212204423b427782022c42139cc2314de31ca0c1c4c90d3621d2040c0810305094e217850d0645071e56d8645144501961b889868063243c1768065121e2c8c01881c702122a220e3c90f006201941ed8b0507020ed41af83150c8106860d083d282870bb41ed81cb068e0c4209ec00b1199042e43786a480cb071c485813d120a19f430a82350062243c16a806500f621642a88237134226ac083810b0bd6274443b85a504ee24ac0a1873e8413082441f421d864a0ed2032c13d120a19f430a890f038e242c0188235154622746508d0f0aea31b45c98c7f05da2c341908975119e20e43ee805112ba306c0f985dd0ace094c0e3890b027a241433e8615046a00c4487806505da224c1e7866d04e6132c4ea83e1056e280c596806f043a28ca139c13d038e242c482867d046a00c4487866d075e0bb411b82d50d360e042ff84db024e216c57186e9056601ec100828304c20c4c26742539a6e0ffa10ec273135501965c9813d120a19f430a890f038e242c01882d515462274586832112ea20e43ee88cf19c23284687857518da31fc57288490cd21d8458f8a8f099613042dd885b068601943cd881d0cda174c0f98c1b1a6e0df46438c230ace))))) (q (q (q (ReplayFast.packedGroup 6 0x193c481816712ea13a460d8b9309c2241c0188b53123e1f742ee85fb18da159c48585750f862d6c650890516d208145b88a79148229446118053153e239c51e89f50812018c11a802880c7263c3b984031a1e0af2014c2e312060e240fb86f31646074c07683db06020a3419b8109008a00a403181e085cf07ec504407d90b22404483868308520bbc48884b3082e24242fd82c306ca204448584dd046a0ee4462869b09260dac26d858110b60b9c26a84e309ca01f441843b9882e2c7c6508b69120a24041778911120e242468786bb151a193c0b3897509d2306c5c984e10a262a8c34585e30a761f742ee8c2f14962b5c2fd890b18da2aac2ba8407040a2d4c036810102422944639898f0efa33c41fe407d9216204448882890946123c44b83b90e5e1ee41e382a300fa09943ff84e287fb075c0d089f508120ff220bc903120e0e821adc0d50a9d091e123835a880f12c41ad43f590b21b2432d43f193961c421e6c05315561cec4f281030db10e8e48588b30cbd09764fa840919e2097427c439183a6012218ac9f50812097655c8314837724143bc81bb09450546480890b04ba11c43fc8150870f216c2a6828882af240433f890b04ba11c43fc807f1172139c4e1815707e10d6e1618a8285df092c1e7890f05fa246213ec909120231cc2fd8c6c84bb242c3fc842284af31fc2ba839084ab24b43aa864a83af15d453341a18aea1f220afc85909c611d43648a0682bb0a94278412d92021a0c4f785fb025a09f4484412d90b224042148465163611fa092cb0d18360f0453d845b0bca2b4208fcb53161a2d9c36089050cc6107208cc8d7098e1422080ca8d154629e2073c3870341020604082ed121d02062fa805700a101e602882ed121d01ce17689ae80db2a340804057824a17d402b890712220bbc277890b06b60dc44878381060e0d8c08480e680af01cc1028125120e015c3d98ca11202144c35d8c1b0bea2a343278b530d560ddc586835b00da243c354837116d2226467882ed07020e8406a8b5b1a1e1ba43d78c2f16e2288c08487bb14962e4c56b8a4115460484360811914a2263c63a84f919c2095c1e683a280e7049448380570bea2414036c69b12020d6c487837105da0e0427586e880b3164448240578bea243c1c082ed1a1e306c546864f16a61aac1bb8b0d0d52247c3d78b5b1202241c341890b078631b425981250a2613e435d8ce1172600d422a87dd163e32842ee83430ace0164096811f120a2da410280ed01aa17a45b886af00a6015c1b8885f07a2215457d8665066216ec275883b03ee209c11d8a050d4604dc61781211546105c0408c730902097202bc5f5120e2404214890b00f2015a02cc90f121608d411b815d07a213ac2f5838f0d3601cc482806d01da0f6c02c415d921615d448785c518fe343c341842918da12cc27c805703f607dc0f988e713ea09546418c7302421cec240845b0bca075c3284057921e0e0417686830af22c0427585a50d36037402b412d920e234c46a8c6d1836193c5a986ab06ee2c34354891f0f5e17d40928b930fba17742b38901006a2c7c1a184551942243c1768d0f16b6242c1e184b309f205740fb81ff040207cc096837107a2215433283310b7613ac2f5823b071e1a6c20b890516d2081407685e90b2e2dc404086af090204842c78406825b057403cca8d0c9e2d4c1bb8b0d0d52247c2fa8125120e2e4c3ee8c6d121e24040fb81f3185e08040ff81fb18361aac3d785dd0ace11546508035163e343c48583c30a2613e42e2857500f20fd42cb809502862a8c039812d07fe12dc0af84bb131e101a1fac901121e08040ff81f718da306c3278b530d560ddc58686a9123e1ebc4838b930fba17742b38035163e0d0c6878b5b16ce2dc435783f4880f31cc3be8a67080e09520aec5f5120e2404487838105da1a0c214890b162615e458084eb0b4a1a6c06e8057920a03b408483c3046e0f6c2f5859708fa015c02c815d071e239212acce104a904061ff89ed16a62c343548b5b157a0404292425d8cf60972080c101044d171611b8a69001a1712292cb53151a2c343548b5b12020ffc2928abc8d7b12cc35e450d8a1a1e0235ec69b0dcd11561b284b311ae1154067453d8efe2b1a0bdc42f02f513ae2dd8740839324043fc83710f9607242d386cf09d50e3648084290a790e2e1ff8120824b241c2fa89090742243a040c90501020a3a082caa307fd008e0118125020907e6484838b008a07e41c64395872a24121ffcb53161a1aa45ad83ff07c61aba359c8a10b76241c34d874085cf1dec173466d8cda2902357ca41054a2d4c55e8a4109e313c41134651921608d41e1876d13d20a3a2e4c60b0ca10a86405877511f9098e6418019150d01e6485826300f20a8411a81b90b91098e48583c300f20a8411a82628b47103c2d14603920a2da4102860311491aae1bb84e88c1f0cdc4bd833484bb299c203825c8977306c6118c39097501f60dc807d0f32098a25dca9f12f21c1c25b4465920212ec23243958c1e0e52346cb5314f6279400c80f1032a1a32349caab0eee279400c81951481180e58e86031205163e54689011546163a12ec7c9139a10ec12e468d93da0fca345ca8d154a2402336c5750cda242a337cb53124600fc56c866d831e1f6c4cc465d95b62ac41f246419166) (q (ReplayFast.packedGroup 6 0x216c0ab4041921e24144808017121200c4095804105fa011c11c83cf0699011e4808031120e005c484800500820e74014890512060e0410380470ffa271c4398afa808f0e041ce867f026e15bc42d86730b720e1c4e38873162501064828031120200a44838005026e2444020890b08321fe4238857300fe065c45c86110606270c0df81b300ca05240a2832a808324044828017121200c40958057002e242435d8c2f183600a448286450c9e2d9c2958b1f02ce25d436687af0f762e4c3ee8a4b15ae240448389110062091c6708b0d068610cc650829d0556343c63681f3034210ec02088d3008e174c0908c7303ae27d42a94057920212cc4834047920a00c44838029000a04dc4808a9500c62cbc59882eb08f21a6c3218058808324044888695120900c601489070062240c480857d000a04dc1d94017802e08ac0144017921e240401489070cfe001409b84b3106a010448582f5000a240c0fe8017008e04fc0fa4047920200a44818907000a04dc25988a1024e1a6c482404398fe15d447340418082240401a8910808324040208029120e242c00281370966010a020c9031202241c0148117120900a64878871008e2424014890711ae24043f780810a7a0102023c901008e00a448388d7000a04dc0b84047921e011c48189010052241c0028137102e235c1c481f70af21a544818005120a04cc02b4047920200a43f78081120e235c29e804188521a0c1b2815e8053243c014890910e20a04480402999e2241c020869b0bea21c40028901008e240404085fb0051011e43984eb043500a6687890700821a6c48086bd0d762a343278b530d56306c5c984e100c230bc3dd8377005221c40b3891f0fba292c56b84b30a262a8c040825d194231fc4858c6d046a15d40b08aab0f86239c18a838b147901060308c1b185e2e4c3278b5306ee059c48f87dd149600a45ad8b6916e224141028a411846048402086bb0d5613843dd8ad70baa32844fa84091202144c040810114a2263c1128d0f057a17ec0234061920221c403680611202241c34d887109d62282036c035120501864828008808f31fc4b74029800a00a44838047120201844828699026e12fc1174061920200a44838005026a244409b8061008e232c3f188d70e0612fc085848f09a6130a030c0050102241c01481351202244409b88d70eea011425f87ef0f621fa2023c0471212240c483890f0741011e4818901120e00a42198911121e0bf4002813b02721bf41c08901097e1fbc51688730b762c4c341838c805300140148901008e04d448289070d3204dc259822e80ab156c1f74047921e240c1c0802905fa00144398135120a04ec48380811202073421b891500020dc4341899f0a8e1ff434d8aea8053240402a8061121204ac60d8b9316a6241c03085f5151a193c58f816716b630bc1bb891f0fba292c4808909010217ec6368b0d06860f34485891100aa243c00286bb0d5613843dd8ad71546144c259869b09d601b41b58121008e0e04639816f0052047c4c740619202018402a8005026e241c34c84b3045d01864818907121e0e8202ac055122200d448040559202020402a890900c201544848905040a2da45c98b5301022a8c480851318362a34327816716b62dc45208c2314f229443d6827d131e0ddc44c87dd134a1ac435584e10bba08542fd802880c317ec48540299942343c678802880af07e44ff4055921e240c48383a0808b24441f88714800b0014487402998da15d403e400585de241c0028055005224044ab891080532404483805505de24440148057000a2414004890911ae11b410f402992020bbc4888907000a01541fa8118800b240c483800505de015448089110062235c25882a101ee216c2264005800a241c17780551202244446b8694800b0204480890700aa12fc3f782ef12221a0c42c8045120e0154040812d121624041fa890505de24440028028808b242437e838d0b02160c0674029846a00a2002c85912021a0c481890501da0e0425f88d70fde1dd440584b50e0a137440b87b707b6045459f818100c201140498005012e11a453089fe80c72a5407f8b1680ab018c1778ca119c2015c02a811b120e240448480ff027a343c48486bb185e306c546864f0b2625d42748aa31202144c3ec853b0f5e1eec481812b18fe2c7458686ef04562a4c4858c6d19e2071c2ba856709f2183209ec4b30d3624442ff8031024e23141b584930962094c21a867f08520f444e382890a3a18fc0e0863a823724145b489010a262a3455183af0bc62dc402a89090d7630bc60d813d087a1ebc3dd806300ae228c5258ad7045631b40f982ef19c2242c65084f91a1e2e4c3ae812118e633c42eb405592020bbc483806300ae015408b8911120612cc33f85ff0929045e25989110bfe1a6c09388a080ab24140044043920603b4176838903ee0b8c14c85df0086078402a811b022e0e3c093425d915e215c344416199fe34044928161109a204c019407d8efa0ff2031c06312020bbc01a891080c7240c483806312120e82031c2ef1202241c6878b1f0d162a8c03e8c7f0c9e240c0b3897509d2306c5c984e100622d4c48f87dd0bba17ec6368567121615d43e18ca100da014c473825d1202240c177891100c61aca12ec121147a0972031c9010a262a8c03e8c7f151a) (ReplayFast.packedGroup 6 0x26042ad825d120e0e8439b8a5284bb30bc5258105133a117c2ce84e2820b193c5a9837709d213843dd82ed09f231fc00b8cf10052127c15388f101fe10ec3ef8119077a12f4090870913ea239c3fa81051251089e00a89b70af60fdc4ea41cd920e15f40e641ef8432079603b8b1c839b241c34c89b70aed07060e5849f068e09720c2c2ed0a2e2bc44a34007888a110c2be8699087227541f686c70d8623cc1118939000e18e2094cc2f1836179c5c98631123e1f740e389290686054206ec351057a1ae2057c90b18d618544d6830b038102763438c6b121631fc49487f5022a08ac54389f519060a3420481b314f627346478c91007e0d44598849080eb079460d401580ea240c04e81fb07ba243c17e8a39086e04244bf8a9d11da0c4c00a4075910e21ec4458713013a07ec03a8909111a005c4db83dd120e1a6437e86ff0df6243c17e86b705d210e451a82b70b0e156c29f867112aa037430f819d0af21664532899d159e04240888568813b241c04e84cb110e19a204ec017013a242c11c8887136e0f7448783a9027604e40318b2c813b243c03a8207110e21ec4458713120e242400b89b707ba18644bf813b10e6217404e890700ea1ecc484409d92fa0b1416d83670f4a19e42b688f3037200540e689030872156c29f8599133901d603a89b7110e018a03ac017030a243a038c07716a6243c1878b931482054445d8b2f166201c41138b670252008403a808301ce14c40f7809d16a629040a888bb165e2cc4038822716ce04a41ed81ef015e246a03bc077120d0e364848439120a0dac26288110d3e081c1ca82c0862b1c2418a438b961a0dec2c589030dde2c745c983430ecd0e2627c8120870f263c099435f921e241c1af85ff026e092c2ab435f920e01dc48189070d3e1324435434d944213ec3ea8030857b0e6c43182bc8693258403fc7f514fa01fa0c4cb1d0312240a19bc90700ee240c34f8afd12f90cbe0b288c88657010c11541179572045a18ac9cd022f048449081171a0611641de41c18876239c3ef89f502321c240e083bc845724a463f822a860b241c03b89030afa19f457e82c485df25840958a7d150d0bae25085890e490af61a885590b7e10c429442ad84b2146c1e442ab86921a5a13bc5510cfa09da150c1fb0dfa129214ec929038f242435d830b03e6239c0e34299927e24c4310427d8856269a111c5150445098e13e8a40845708ac07d8262851b31ac485877d0ac627d43e888f903650a0624988c511d50626586818884fb2d9c4b9426398fe31ac48588e70a82098c4c9425d8c9a0e6a123c9031246266429485d9003610c41cd816501de145a115cc6b00a624a4635890b11ce15041db852881b72b4c0a840378afa00dc15684270b9a036c2d38349065d08961bf85bc843f240c35389508187240c21c874f084e17344308453129e25141b184f7066a16ec4a3409d8186027210dcc7f0aea2a0210aca670e3a158a0fec9cf03f9083e5518b0d0642223c107416995462c34569816903f9083e5518321142507f65518a8b0d1e29e20e4c57518fe1fd402189f508122a1c0e4413d985e1c0409e41f58cde0324458413f80a6040421d87df02320ef425e8121027e1c220f0ca870193279408181490191071e4fa8a87038d072664189cd0365068655c87ed023206841ef41c79906273420481b28383048425e41bf897a010c0c041b395721fb408c83bd034312f40cbc12109f1060e520865502a106064fa81718e1204820b7c6830d362a5c42d86728017179c00541619316002a0afc1671315055e548898a8047036c00f801b0ae2008a0a8c80f0eba28ec4cd414993ca00640ca41478ec6122c475412d91ce075c369812c827f27d447385410cde04fa0a2cb69120a0814295413d92121aec07f4135985e24244b0813c825710044a0410b819e28ac0854127985e083a00bc01710e2243a00bc017024e241409a890f05fa001448081ed006a04ac481838f060a2b9a09fc4011282320a09ec6bb0fe904ce35d807c825b31b45434127824e241c34d8017000a240448781ed025713d4483412790e2243a05fc80f0cb9011e3038046815b29445b38a788047006c00f8022815702fc05680aa8027241c46b85c8801b003400941219a0e2bca08dcd0f0931046668784de822f343c35a411595ae157a085c7bd0abd04062b3855e81ff2b5c3e140e395ae1f22067c7bd0f91024e1ea853a81032a5429d407f8cea26a203ec97918e901b61e085ee80cf265c48740658c822442031c183120d018607b83ac802b004400a405787f6073a02ac543039d011e02a828880830b8c0f040318b96173c52d4017802e240401a89108053007c00d80e30dd5005e4818079000b243c4838029002e129c48183811202005c0208029000a0bb42a5803103fe08042cb40318e72245403240178082001409a8901002e00d44884017920200c44838911005219fc00b890b02a21d8c25c83eb0d8e011a00bc901121e240c00b89090062241c488802905da0184258805680c3243c002804105da240c1c0806115f608040ff859680c3243c1768903070224044838029138e10a448780410cfe005c48480050292051c0998131104e0d7c5808437021217ac20780010362019c3fe81c904c1015e0fd8981086e0dc44e3404180520104115890a808f))) (q (ReplayFast.packedGroup 6 0x1e92056cb9308b62c34318837b12ea007c2128b53123e1f744db89070afa27ac33c8017039a2abc48783dd19c213e4176802912d22c7402a834302a202b411a88de815b26dc0e189070afa07346508699002a231463f8cf1118610e4057401f920e2c341bd845b0c6225d4274801f00360734650890f0d322e4c00a88c518fe005c67883dd0d7604a435d8885120e2c341bd863112ea13a42be87db00360b3c10b81cd1942243c34c8b93002a231463f801719e20f7442c8aa308721d0454780930fba0fec0a084a509962c941d5823b16a60ffc1be80ad136e070c2b68439120e15f400d890f0d32230c46080610fe618e427d886307da05941a982fa815b242c6368575046a088c18582cd185e0ba438084fd039218b4056896082530d1c176857100520b744858c6d044a2c7460d857505aa08d461784e1060a1eec5a98128828321642bd8879110a241c34c8017118623044db82db05ae0b54372846112161e3c0cf805f09c61bec0a08539031a287a111c01703a61e6c1bf8b250119085e00b852308722ad455980cb13da243c4838699118623044db857d0386293c27d886302ca171c07785168387241c469868513d5001e1a388590dae241c30c890f118623040fd81f711a2001c2858523149e13ec431874d05f6085c42182ae800f1aec48781cd03ee30bc60d8b93110a0d1c2fd8a8f0c9e21e444181fb000e2d4c1bb84e909c21eec36b88d1132632840bf8aa3075d05fe3278b5306ee07dc6178c1b172600544628c7f19e2247c3ee81c712522a8c1ff40078af6241c30c8699002e230c460807704ee001c1d5405f868e089c483890f0872234c34c88c3118221443a6886304ea15f427d83ed05f6211402f4061920e243c0e68227068e088c36b88d3002e0184299817f0e9a2144114897d05421c920bfc907121e073411383470446018429981c3120e243c0e68227068e088c030853311a6132c0c6817e8387234c00b897d0542070a114c275002e10e434c88c31182027c59282eb0afa13ec12482bb07da05942f5857883871b5c0bf874b11e50636403822901bd018634c80171186230411a895d048a218c0c68017118a08d44ae824510c61e4430482a30dae10e44698699118623041ee81fb00c207b40fd872b11e501860be829307c201844b2849b09fa13fc333866103be08a4255852104fa02da0c6ca09094a1adc59282e9031a037c55f8afc80c310e444181d5129e0184221885b03860a6c2108a348527132c15a8ac309f909163c88609118a0a8c00b82350872220c4698699118623041ee82ff03f60c04174880706c20a4c14b84cb010e0184208850710b6091457e430188721a6423b817d094207543a5844312ca156420f84fd0cce171a17fc23514121adc174847709fa07544b242238dae005c43c88d3074611843d3823505d6005c21c888311a6230c46082750e96201c3a9857b10b20d9451a80010df617cc39289450446019c158810708890bae00b895d08721b5c34c88c3118215f442c84fb02fe218c3a683ed05f6171c42280ef12c60c0459282ff05620a84175417f9186230427d88590afa1a6400b8a1f09562bf44d384ad02fe25f4150842709a10d1e377890f05da338448382270d760734650869917260054462801707ba15f40db81bf00ee0e840288b53185e2c3460d837b0c6225d448f87dd149604143a08a8e837f241c34c857d163a234c46188c108721d041f68a8f149e2a8c4e741b7961a241c2be890f05da338435d81cd19421a645c98015118a005c1ee837b0c6225d404087dd036e2c7403b83a100a230bc60d8a4b020a1d0454741b786f618c44ba808117261f74483857d121e0bb467086bb039a328434c8015118a005c1ee81b700ee0e840288c2f1836292c0828741151d06de1bd863112ea02042748b930fba0fec483857d121e0bb446986bb039a328434c8015118a31fc00b8cf1118623042228247065a2a141a3839b0b9e0d2c5c987dd06f618c44ba84e905da13e4670890711a6328463f8235036e257460d8aa3185e015c5258741149e03fc547843b04321f7c49481190fea06fa1a5cc6b04c60dbc0f689550e71098e27c8ce119e2306c2ee830b08761f7c08c83bd097a048438489f511ce07cc029800904c506fe0df83bc868f1f7417684f919c2005c67883dd01de18ac4b58b67185e015c4b98a410e0204f421d87df02320ef425e81210e1227d44738aab0fea31ac49481b718350cb6218874f084e17341f6837308a508ae60d8c2f18fe31ac0f9810108761f7c08c83bd097a048438489f511ce19b4115425d86ae1292113c8c3044e1fcc46087f7121e241c34c89b713d615f433c8a1f09f615b4431885505f6218c1a5805f08720fb202fc2ed12c603bc02f42278d76073448789070d322e4c00a88c3118223144db83dd084a27ac43a857d0d0a19e45a98683099615b43278377044e10e41a7891f0fba097436386cf0f4a156c1968ce1151e32845c98907002e0e84617897d1836292c082432d888a0fb44ce8223143e0cb449c425d920e005c670869910ea132c650897d04b90cb64038384857b193c1bb891f00aa1f7421c86ef163a0fb40578a4f139e05420dbc3c3036e0cb450e425d972610945a9890713d61a0c547864f06ee0d3c48f87dd0d3221d426084390afa1aec60d88f30df6) (q (ReplayFast.packedGroup 6 0x269c32485cf0a2a00f201fc0170332066c03d857d07ba0bb41c9810f1236099c055814b04660dc445b803f0b9615b202fc0b7019613fc043862d0c4e2d9c5bf825b041e15b452084a1129e02ec431829118da18e42d484aa808f241c2be86990e822a3c48781cd003607b40fb8c2f0d76306c5c98b0d06f61bbc318897509d213843dd821719420054462801719e213e40238ce1154602b2023c90f05da31ac48589070afa1a643a08a8f136e073400d81ed0872001c0018c1b17262c341bd863112ea13a4270821703861aec0fb8c2f03f6328400a88c518fe33c446188c110b202d43f984fb162a2d4c48f87dd007e1c6400f8679154612b41ff8529017500fe45b85a70cf215b2003c9b7121e073400d81ed120e0d9421c81f7185e1aec60d8b93161a0dec377863112ea13a427087bb042e070c2be81fb19421a6400b88c311820f741768007007e221444180bd0aea0b5455180df18da0d1c03087f30f2a1c6427d8609003e05940e080470cf2061436182b90e5900fe0f68427120e15f434c8741151e005c4db8aaf084a27ac0ce8505121631ac4c9817e800f2e4c483857d0d32243c0e6801b0e822a3c586837b0dde18c44ba8217002e001c55180930fba0f8c1e182d50aea01bc17681f7185e07b435d8c1b09d213843dd89b7038607ec650803f18da02c433c856d116e0dc442c81b706622abc02f40b1936e070c483857d0dde230c46089eb110a06dc03089a70fe613ea01fc9070afa1a643a08a8f03da306c5c98b0d06f61bbc318897509d2138400a88c518fe05fc48e8262800f241c34c890f0afa0bb40e6801b0e822a3c0fb8c2f03da1aec60d8b93161a0dec318897509d213843dd8217136e070c65088c307ba242c6358007084a27ac0bf8923007e2bc405840df97261d04547837b0c6225d404987dd03ee30bc0f68c1b09d213843dd8015118a31fc00b8cf1017607bc0bf40bd921e006c0f6890b18d6001a058c99306a20374218874f03b6114a037c2ed07ba2dfc1528a85032a18942b8843103961f4c19f40418a5613a43228b5306ed00f6243817d126224fc257402f931e0a3200dc01b121e00f417684f919c2073465089070d322e4c00a88c518fe005c67888c3118226dc2be81c3075608bc29c8b53151e19e41a7802f12fa17e402881e706de028404f8aa3035e0af2017cb93120e1a6400d83ab16a6073401e89b710ea08bc547834f0c9e25d448f87dd0a8614e433c8883110a243c2be841b03861bbc10b8ca1002a231463f801719e2230c46083dd18361774017834f05da13e46708ca1002e33c41c08579161a041c084811112d615a40068aa3015900be58e8445005e15d416a8235046e04fc166875918da0ba415b843902ea28d419682af0df61b0a017c90b18d6037a00dc017039a243c18782ed120e0f7426584a500361aec46281cd120e132c487801712fa306c5c984a501622a3c327834f12ea13a4270806f005e013c0208c2f0f762c343778a09007a13e46708217194200546788aa3015901be48381cd1412242c01e83468037006c1c085790226041c084811107a6258c2b4815b018201bc0cc84b30179006e01e8907118a073450484cb121e005c4be86ef183631ac485801b19422e4c00a8c7f19e22c74222859302c226644c584e1027e2d4c3228425037e04a209fcc1b17260584270898b09f2338448f87dd0bba0c2c21d87df02320ef425e81210e1227d4473805302a22c341a1412981021f7413140df98362e4c32781cd069e25d427484e1136e070c483857d0dde13e46708ca1121e1a6400a88c518fe33c446180dd037e02043ee85dd04c619141028b5316ce054409f40ad8c9e25d41f180930fba08ac407846303ca2d4a02fc017136e27ac0ce805f00f6012c113405f92161444328403d9726241c34c8017039a02b416a88c5046a0c145a9890f15462274586863112ea247c3ee82170afa1d0454783ff0a8600f463685750d76328400a8c7f19e2257461780bb05b900f64878017039a02b416a8235120e1a640948a0908720b3417484fd091a15ec20280df11be2c9446986d700f6230c46089b70afa017c29c823b019615b401e801f11e504a64838015136e0fdc2b2812911121dc44378046825326dc2b28015120e1a641f384c110e902b6483857d015902ee60d87bb053902b6056890b00be073400b80b505be129205ac57b1216241c1b289bf015a000c42c86d71166243c00b83dd142214cc05d80b502da275441289810d860f2c15781d505da11140d28496816b241c34c8741087226dc0e181cd121e005c29c823b12fa06742b684e311e610ac4c080bd02d6032c28340ad936e070c4858907039a243c34c80171186230449e8aaf09962c9457e8885047610e42b6801f074614cc0c68229143d007e42c801e80bf21644db81c3121e241c34c80171186230402f893d155e132c5928885047610e4030856d003d017e42c857b039a241c00b88c311820d9411389bf094a11840a0805f1672287c330818c803f1fcc31c84fb10c60fb417d85c7108a20ba00dc907002a26dc2be801f015a15ec09488590af6241c4db89eb0cf2070c2b6819d0afa005c0e68aaf0d3218cc43a801b121e0f7403d82d5044614141f080b505d2159426087a5044e20944c086c909da1c841018213078a097a094c90b07ee) (ReplayFast.packedGroup 6 0x2a14528818916ce1a440788b1d15a6024c48186ef150e04ac49487c1096e30c410f8aba81772a1c06482ee816f204447788a908ed02d647a80fd144e0abc1b8837906b9017e407805e8163235443288c70e4d02b648880030239021e482820516d22d4c44e83771132021a055c37f13a5029e48888b3137e27ea03bc077002d025e11a895c81270c844818b1d0dde036a001c0031212231417181d307ba243c1bf81f7018e0bb44b4833f014e02360fb84d905da25ac016c089005a0e62043c321101101e648582d504bd01c648581b10b35006e1768029093e006a037caa316a6054452089cf00db063c51840639666086c56a406190c6214c14f405f96a62b6c0ae865c809f266459b808c809b07fc4f1403d94ea23ca017cb670311006e012828e80332d4c44e8377117a247c58e8903161a1bbc56980be802b30bc05d4007849a191a001c90f00062c7c00b890300ee2d4c0058b930bce2a8c548891f0fba241c00d83a100ae30bc63589b7007e32842a18015118a31fc67883dd05da00a424f8007127a0b5c0f986bb02022c34569802f18d607cc60d8c2f1216005c03b8b5319e212040268151003100be1538af1032a02ec15c807080332d9c0174007936e00fc00b8007007a25f40018903000e00f400c8481163e2e4c5518907003626dc01f8c6b002e01dc5a9800b0bce2a4448f87dd12160e8402b88c518fe07cc0808c1b185e32842a1801519e2129410081ff161a2a245698b67101e060c017402584020424012404d802e093406a8b23012a17ac4138024805f02ec494866f150e00ba01ec0190902231400189030052005c17683dd093e23c427c8b1f00ee2d4c0058b930bce2a8c548891f0fba241c00d890b0742015c6178c6b136e00fc650801518fe33c40518b6700f222ec60d81f304562c340808ce115a617ec0c18a8b151e24a4254868d150e0a32003c00312060bb446283dd093e00a400b807716a6002c5c985e715462a4448f87dd120e006c1d08057185e31ac4db803f1942005463f8cf1054e065400380a316ce01e445d81c718362a62003c01b1216241c34d8003120626dc01e86950e8213ac138888500f2160432c8006807b000c58f8017120601dc5a9800b1726179c5518a91123e1f74483801b0742015c4628c7f18d600a4153830b05da0f7424f88f109f226dc01f8ca1002a33c454783ff135a239c4fa84090fbe04641de84bd02421c2455c8ce1139a320c093811f049a2c8c58285eb062e0ed200dc9b7007e32845c980170006240c03b8b53163e179c5518a91123e1f740058015118a31fc67883dd0aea006c547803d0f3630bc02b804d18361aec52580ff09f20bb4014849f11e20ffc49487f5008627d420487df009e31fc35d8b5300162e4c2f38a91123e1f7402b8575185e306c52580ff0fea010c4fa84090fbe2a3c2408b0d023210741de898f097a04cc090821b1571013e00b807705da127c0ca807b05aa0f0c01486ed16a6179c548891f0fba292c47883ff12521fd402189f509f20e04678810502322c3467083bd064e0c7c25e86e9067a2c14090810d16ce2ae459783f30266086a026c03d046a26dc01f840c808f0ffc0a8845b11e100fe48388d700c500f611a800312060e0448380170996027c33488d7007a019c0d6810703d100f60018903120e132c3348883110a234c1ee8047118a31fc35d8003163e005c481807716a6002c5c985e715462a4448f87dd120e132c33488d7046a257402b8575185e306c52580ff06ca3284441888511a62c9404f801b151e0b541c0801519e2230c1ee85bb0b022b8c1b181fb104e0dc40748097066a0cf40ea803d10c20f2c14486090f2a170c10587490e9a09540518317090a2c341ff8b67023e33840368929026a10ec099804304ae00fa023c23b0ada0d9400b8b25013e0b541c0823710ee17ac15b89d301d2133c1b181fb066a00f40ea83cb0b861824144403f843606ca01ec31312ed006e46282350aea2e4c00b8003120601dc5a98b1f0bce2a8c548891f0fba150c483869b0702005463f8cf1118623044db86830d2a1d04275844b11a62214650806712ba30bc35d842900362c94571836303f60dc4003871f18da04bc05d8151161a2b4a00dc9070006240c1c088c5002e26dc259869b0d0613ac22580670d7608d44ae8c2f19421a5444282d50aea2e4c03b8b53163e179c5518a91123e1f742a1801518fe33c42f887e7094a143410081ff000e31b405d801b002e01dc5518a9116a612040a88b0d15a5006e5428a4111762d9c328824d0b2e209c4ff80d6800f10a448384b302de0f442274003800e243c0e6801b03da306c5c98b0d06f618c44ba84e909c2085c4db81c3120e15f435d81f7185e07fc0fd8ca10d3200544628c7f002e33c446188c107ba10e43a08365151e011c2ba807b05aa08d455180930fba000c0ce867d0cf2012c1ff856d164a21dc55780bb056e22144418c6d0b861824144802b0d7e23cc0ea863910c60fb422389dc80072e4c483857d0d321d045478b0d06f618c44ba8217002e23140e6890f0036011c55180930fba0f8c11a82d500f615d44db81ed0872001c60d84e909c2070c35d81f7185e07ec650801518fe33c446188c107ba125457e886907c20d84026804b05ca017c21c80030afa1a6446188c10856013c01f8859095a)))) (q (q (ReplayFast.packedGroup 6 0xbe11a82bb00ba092c00b8877121e00bc00b8aa30496241c15d890f164a1a6c43b8c6b017a0afc02e81e701561f1410085bb163a052c33e86ef012a2d4c487837f0e7202ac0448cf112d611cc13f826f18fe323c09f8316805f00bc2f5838113a500be48384570d3602f4481802f045e2a3a017c909002e02f4481822d18fe10e458e8aa3113a241c22b809512ea1a6c5c98cf118d6242c15f857d161a05740d181c103861bbc0b5844507da035c5a980190c2a150c04981cf061626b447389f50fa206cc4e68c83024e12dc559852315760294325858d005e2942107cb0d0125082e483867d15ed004600883bc840f242c5c988bd163a058427086bb0f76241c34d816f032a1bbc0e0822f01ae2d4c5478cf1161a00640b1809c84030284481890f05760e042bc8107073107f617487e5058d07d6481807716a6179a008c4bd00220f62018c9110b9a0b6c45980310db5004e0098910816302c4488415d82ba2442089c1131221000e00189108387070c48841ef866e244201fc03f122107a61408910828f051c488411b8022046a0ddc1bb1221016602c891083cb0e544884085802202120edc423122107660088526839b004412841c7858624420e0c3ab1221016e02d8910837f09c448840a9815224420dbc7b3122106be4fb8910834b004443841a391ca24420cfc95b1221066e00885548333152448841958c3224420c8cafd1221063e56f8910831b1d044884189939224420c2c011073d05fe2bd891082f328dc4884177910224420bac9bf122105be334891082db104c488416b847624420aac461122100d601a89108297136c488413b9042244209cc891122104be3b8891082571dbc488411790462442086c8b512210416469891081af235448840cf9372244205ec4cb120d023e482848702aa18d2008c011121d013e482869b091a18d2008c01105fa013c522808f02760f3c48c408f8022013c5228107104e0bf444f404f809e00441838a2c809f04ec1d8876880730da404840118022241a009c39513a9004600884f91726004c60d88ff120a240c00b8ce116ce0ec401c808f18d6013c46b88d511a6224c65087cf04961da44398909185e081c35b86bb05d22a8c1c6889d117a055c63f8cf100821b3427087dd0f7607cc078843b0fbe33c4481843915462e4c0098c1b11fe241434c8011002e33842be895106ca00d41238a35151e239c2ad8a0313ea02f2027c08f18d600e400883b109f20f3c5c98013183623fc48289030d32182c17a801719c2000c5b3804f11fe241430589030d32035a027cca10f9e092c3b4830f10e6242461782070d6e1aec17482e105ca2a8c2b28439117a055c51a8cf10d9a03cc2c385e10ab604343ee88370ce21f4c43381050c6e0e6c2798a4b151e0da430d81d9156a2c340c88b53009e1bbc06740bd822e02f454040d7822a21d2047c8ff120a240c34c860b05ea174409d8139011e235c08a8874811f005c5968071846e21da01cc2f5002e242c11c85d1027604e401c88d7165a01c443b403991fe2414481869905ea242c2e88139002e04ec305887509960454596401391fe241448180170afa004c4be80a102d9007e18d8902802323fc48289070c1600fc481890711fe241434c8011121608e400b857b0f9e003c484843905fa0f3c4f38a69027604e4000834506ca0b02008c907116600e448188ff120a15ec001860b0d32070c008808f10ea125446b88d51126092c1e78679120a111417e8017120615f434c86d710b2106c21c812b02d6110c00f81ed0d6e0ba44a78a350be6035a00fc6d711a221642218a27025e0abc00f85a1029505b60f6824b079e06ac54e897e82d7241424384d7034617da0a5c84711ed04ae0fd8981091a04aa047c01711fe241448186990c1615f404784410f9e15ec4ea8206811f23fc48289030afa182c4598039000619840a588aa8023240c2be88ff120a1a64305857b12120044449882102ba1874266855c8023242447f89050c16005c45980030f8e235c3e7400f801e004410083ba80d3242c03d890711ae278401a808f00d1033e44e837709d213843dd8b1d117a22ec52089290fea033c21d87df150e085433d89f50629058e3188b1d17260d0c0a8415d920e182c34c83e882b70d7c00b414b9046241c0a5882113a905560d184d68297224c44d86a48283275450d8288825f234446d412b84961adc17484fd0996275425286fb02a9025658683208107241c43887b3010604dc03b812b120a093448582d5046a0f0c038809508f60094328408390e204ac482890711ae093408a88750f6e2c8c1c080ed07b617ac0bc869f01062cfc375412b90e204ac46b8906825721c408a866881a30344481412989ba244208ec13102c504562648906817724a405d411391661802087c17701690436309870a821324241bf8390820b182c00189b4804b028401240ff96a607d2078c9090d7630bc60d8c7f149603fc08a85750ac103a6377890281bf01dc5a98aa3152222ec0b4899a81772d4c05d40db9336290403686c0806300c448586d50cae16aa06bc9030afa0abc49c8431065e0e6a034c265009601a44de40c995462a4445d889d06ee247c56d83e50fb62aec55181fc817f22dc33b871a817b0ec458e8b0d15a62d4c04989030dde04ac3e084b7156a2acc4f6851f0196) (q (ReplayFast.packedGroup 6 0xe24008409b98fe02fc4948c8314d603fc4e6809b14f502fe5a98151017501d6482800308ae27cc0f4405787f6177403a8056816f03a40b14059920a1a6c02c408598fe0a9c473405380a60dd2040c2e3094a00bc35b4063820228ac1ba405b8f061e4c388403d8f0a1e5c388403998fe24244c781331906018a01bcc7f185e26b41958101017d007e48780371216241c484801f02b606da00fc1a5120e01dc481857d12121a7c01c86ff0df605146788b93154622f444e803d087212742ad89d7163a2c3456981570dde02043ee8767094e00dc48589b30a52328463586bb1582007c00a8c7f13e202dc484401f802e0b5c37f81fb00ee240c48384391216016c1278175058a007c051890480b71c3c386890b002e05e42338981056e17e4158403d921201dc481803910ca1bec48386ff0bfa07ec650869f006e005c2be867d10d60514265854512fa129451082df0b6206944838a0300ee240c253890b0cfa15f42a284490a522e4c58e8aa3117a05845868ad302ae1bbc04087dd06b21a7c40d8c6b158206540ed816d027231fc10f846b025900e60d280771206241c253867d0afa00e4224808518fe00dc48589090d3e07046788017032214a45c98b1d154622f40b086ef02ae2c3456980810fba0d6402b8ca118d61aec4be81f306ea016c01b890b121201dc4818439120e1a7c2be8121032a2b0445f84a70cfa11242948a210b962e4c58e8aa3117a05843778157161a2b4c04087dd06b20fb463586c7025604b401e846f0f161c5c31c89390dba05dc3ad86f918fe08c45bf821e80b7275400a88e7023227d402d810c810b00dc4858ac1121201dc4818439102227c439a8332807301dc58e8aa3117a05845c989030dde055c5868ad301021f7402b8907121215f42538ca10d3e00dc635890b002e154467081530996061463f897d03e603c421d8039030a2e4c03b8aa3117a240c3778b1d02ae2c3456980810fba058402b8017120e054c265897d01e231fc01b890b12120d942a281450d8e1544253824b010a080c0cc803712163384650843b18d62e4c03b8aa3117a240c3778b1d02ae2c3456980810fba005c4be81f3120e129c07c852911ce27d41284199888614ba042c03712160614125819918d62e4c03b8aa3117a240c3778b1d02ae2c3456980810fba005c4838153099625f40f9890906ca15140a286c70aa233840b08057094e328401e87fb094a021467884f9130a089a01cc1950242091c01c4199878e07620c2c90712120d942a2814500ee240c253869f087200dc48586e3102210543ad844311de0f1c560824b0399054e4838077120615f434f81c110d6082c09b81851209051603b8903120e1a7c4ea8970825b1d5c483867d00ee240c2be84a712161124310834d0fe60832090c90700ee240c06b86a10401046e4fa810d8fa20942066c7f50259032e617813512c204b201cc8e713ea094201bc90700ee240c33e80370072243c17e8037047e241c03b89030cfa046c41a4039917e20d201bc9070996005c01b815b141a08fc48782fd001e07fc0cd403780ee2c74586837b12061bbc16c816112ea241c1a1808117261f7402b84cb0cfa15f448486bb002e30bc45f890f042e132426284c1134610e40df8a8f194205141f680d705aa0d8401c89070982268c03b8909120610e4262857d002e132c1b088bf0cfa00dc08681c710b2154458a81990b6211dc37082990e5900de03b8903120e129c2be8909002e132416a84cb06c2092410b8a8f121e2e4c58e8b0d0dde0bb401b801700f607b420683a5135e08f406c815307f100de01b8aa3043100de48389a300ee24244818439098a15f400b84cb06c213e458e8b0d06f61bbc16c816112ea0d0c0408b930fba015c670890f19e213246178701094e19f41768037024222fc16a82491942085c54786bb183624a43fa80e3087609444fa81d7150e0f841508c6d050e2a8c56089f10186096c1998b69053211bc001848b0a8a02a201cc1ef07c20a8460d80f105c20b945518a4b0072241c45f867d00ee240c2be84a71212043442c855115420a6439684430da20824276403999c20bb421d83c3061e09444fa80430fea24a410c8ab5156627b452780cd019600e4186425b8e7a1ab4482425586de07b439c425199c233c427c81708493241c2658ab5121201dc48184391566142c28f82a10665048665089090d76005c617813512c2038c21d87df0022048438489f503ae18f403e424598da242c2ba837484772c341a14239920a2da43b5422580ee109448141f9961a1aa41a18224800f03b400b890907b607e40034233961a0dec2c589030dde2c741a1880f0c0508a60ce8834844f30bc60d80f1065602fe21d80be82e31f7c0b840bf8fbe02fa0b8c1710021089645d818283031fd449483a1185d02fe0c080108117022c5124005817e00120f4c9f1102207a208dc81f120d046603b838a8023004408d811884471fac21f421f84c6243a092c125131d037606e8902811b023448741478006051a037c16700dd02c634e80b08147028c00b404d84920132096c12d0085085e178891084032cd448841bf8ec224420a2c3bf1221049e37a891081570d2409a40a585de049a020c0410289024e16b807b0b45017e5a9805e8113247c2a18a5e805f0924017405d920e1a6c0df885b0319) (ReplayFast.packedGroup 6 0x2a3c3278907121e1a6c0038ca102ae2e4c5b3805312fa132c04f80a1005e2ab4105816305ee257408280d716a6240c58e84450b260ddc37784390202032402a88bb19e213e40378c7f015d014e00b89071216061460d808318d62d9c3278041120a243c34d800719422e4c00180fb00ba25d40fb83a106fe25640e986cd12062c74099802f02321f7402b8053016631fc0ca827f01de183a02ec90701f613e45b3864f00822e4c60d84e10d76242c0b58ce1120a243c34d8157000630bc00f87bb16a60ddc48f88bb0fba03f4260845d091a071402e8905120e2e4c00f8b530c9e0ddc00380fb123e1f745b388bb0d76010460d84e1185e1eec27c8ce11942045467881b680bb33c402e402d921207dc1d082e312b2033458e802f12ea1b344be87dd07f6306c2da80c702120bb41bf8ae1011a00b428b811904fe248c0298c7f0165049e00b8907000e241448781f712b200bc4be8c1b1726193c48580cd12ea1b343ee8a4b07422c746358b6704162d4c45d869300c6241c0038ca117262d9c482811b024a08ec05d4115885e0daa07ec90b02d6241c0038ca1120a055c5c980030512260467881b7102227cc3718535012e048c20540fb961a1aa204bc90502ae000c40889f309261b8c0a34083802e241c00385bb0cd6241c0038ca112162414487857d12060e8403b8b53172607d458f816700aa31ac48f87dd03e6018c48486bb185e306c5b3811912522a1c092811a80bb2424670890b120e001c6508b9309f206bc0db4033802e241c482890f0d36001c0ab84b3045e05d448185bb00ba2414483869b02ae12cc117890300ee2d4c5c98aa302421f740198017120e241434d81570106243c2598b93045e240c03b8b53154604843ee8b25012d00ce00b8097120e001c04f89050d3612cc487803f12121b9c0ab8235001e08bc481807700f60b542ba8b6716a62a8c58f8a91117605d42c18b93113a01041ac800305ee00cc03b8b531522060c5868ad2806703ec40889f30926094c0d1807500660d5447440fb839e241c25989050d36055c487822f022a240a02ec90b07420174484866b08521fe41e884508107243c01f8909120e2414487869b02ea16ec2598157045e240c04185bb03f60e042bc408381060e0414a4083920a241c34d84b30dce05d42c18581010603ec07e88d10a061b244934097802e2414483869b0966243c01f89090dce2e4c5b38aa3113a01041ac81cf02ae08bc481807700f6001c11a82d50aea2d4c58f8a911176067c07c87e7059217c428680830786025c08a812d030504566178c1b18fe242435d80071942292c0c081c28153005c4828907000e0b5411a869b007e03e4484801f00f61f9c16485f10786025c2c08175151e1aec6178b67154622740208b93183613843dd8b5302421f740788a4b1942010e08d8b0d0085025e00b836501ae041411a82d5120a055c001819500b2124c13c802704ce09ac0a985c3037223cc3c687930f72065c0de810d0151020e42c8907120a1a6c0ab800308521a0c2d78648807f005c4838007012d00960128016800f04e408a8007120615f401f815d120900fe01f8115027206344848009121d01fe3778b53172608ec3e0407980fe04d2034cc7f06fa0c2c3808961034900fe00b890b078601ec03c80170272001c481857d13c21324093890b05aa1a7c1e1807b036200fc11a80690272001c481869f099204dc43a4069821a01a4488403f802e21dc55681371449001e00b803f120a243c0418006804b0094544403f82ae00fa0e1c8e702360e8409e41c181b20be44d741bf8fea040a052cb5303c2029207cc10d01f101d6086807480b3043402c405b821a016a01ec10d007900c608680308027043400941a1821a068202ec10d00b902c608680b082bb04340ae40a7821a029a089c10d0225000e0868002837704340e140af821a02ba04ec10d013900560868014836f0434115413f821a04fa01fc10d007d06ce086828c835f04340f441a9821a06ca0d2c10d0391051e0868146808b043402241a3821a06ea0cfc10d0d89066e08681e480cb04340324199821a071a0cbc10d0f69065608681ae832304340d1418f821a23820c6c10d033d02b608680ac831304342b54185821a06520bfc10d032105e6086868082ef04340c74175821a06320b7c10d031105b6086817e824f0434093416b821a05d20b4c10d02dd058e086816a82c304345504155821a05520adc10d0bb500d6086803482530434094414b821a052a09dc10d027504be086812e82af043422b4153821a27c2095c10d0255045e0868116829304344fe4145821a1cba082c10d0209035e08680d6819f04340674139821a0b4a085c2dd002d040e0858244819b0e842c9401195721fb40cb8010815730bc4848c1b0d7624a406640438d522d4c45d8043002e31fc06d8929015603344f28103029225b2024cc8f132609b41bf804882671114294824710ca1702096cb0d15a5049610a81d71215047e5b3811f024902ee5a988bb030602ea092cc1b16a629ec0a48124824322741bb83af123d046658686a90686046403b864512062904377897282332d4c0fc410d834a243a036cb6716a605a403640b399c2079c21d8c1b01660942080c0bd045901b65518a5100da047a07cc2d312f903a615882f904a902fe67081a903c6))) (q (q (ReplayFast.packedGroup 6 0x1ca01ec907000e0014482890f0d36124c01f8909102200f400b802b000a241c482890f01a603cc15b806500e202a201ec03d012e1b8c217831d029e0b9c3a2403d9022054c482849302ae000c4f9869b13aa053404788ea8057005c0028907120a243c0038169099600ac0fb82ca8057005c482890702ae00140b48225078600cc0278b67151e193c0208b93183613845a9837700f6132c00382d5121e32844848c2f0d761eec01e816f0c2e240c58f85bb02ce1b342ba823507c21f7406f8a4b030224a4071804b002e013c002890500f6241c0b484c102ae00f430b885b05aa242411a802b0b022604262800300b6044c47980430e9e025a025cc6d04ca2a1c13c812504ae086c20480bf043900f600b8909120a000c4838157000a05a426284c1044a0f0c0198031009e01ec26582d5121e067402880b900960c240ad803d00b6044c18184e300860dc42cf81930122199406282b902f601d2028c017000a08d403d82d504ca005c483890502d2132c002822500f60b54019819d017201ac025803104c202641478192809f014400b8033120a241c487800500f605a426084c509960b540ab8003033a2ba42ca82a90096013c089804502c2093c394821304c10146482890702ae05bc30b89030b760e9a027c01700e60f0c176836f01b202440358092806300c40858005120e2414487815700b200fc00f8007121233c42ba8c7f17262d9c5a98aa302421f740188c6d0c9e01041fd8ca10d762dfc00a8a4101f622ea018c907120a243c002815700b200fc484803106ca000c34d863701de013c0218149014e05840b68547120623dc17686f080872e4c5b38907121e001401f801f16a6001c55181210fba30bc60d8a4b00662a3c327804107f6073c0788ca1008500c600b8907120a055c02c8005121e001c0f68235001a237c5b38033151e193c0208b93007e007c5a9869b154604843ee83fb039e30bc484857518fe000c31a8487009e06b443b8095161a22ec06d813d0e0214dc58e844500da2854065802d802e0adc03d869b000e32840ab80030236029c2c18191011619aa002c907120a055c001890b005a0014481816d0092014402b8017120e24140018157121600b4002890302da01240b480d7000e243c2be869b03760524222843900ba07dc0bb8081028a1fec01882d70606245c2df87370169017600b8b67120e00142c9801f16a622ec0198a8f0c9e01045c98b1d02be1b343ee83fb120a33c448184390d36055c2be844503761bbc485800318d6243c0038ca102d2058c06b808f045a01bc06e8a1518fe00540f6897d00a600bc31181ab12aa03a202bc04f0836029a028c017120e001c482890f121207dc0288c1b05ae0202028c0171216001458e815f120e164c5c98905120615f40018157005a05b4024820b16a602246358c310d9a1f745b38007121e24240fb817702920514181811907ae018c11d8cf10dde328405d812513ea10240d4809b032a25640e9827f1431012626284c1014d0016485802d0292241c482890f0d36055c00183a1121201440b68005090e05cc2fb81a706ca05ac3ab4005920a241c487890b005a01241d0890900a205b40ab800302d2041406b8835000a123420d80a6800b241434d8157000618bc2fb81c501de16cc091890b07422424003869b009210e40298859002e1a6c48583a1121210e40b2816d02ae01241148003000e0d94053816b056603d41768473146a0ba44038005005e0c6408386e9062d014e00b82d703da25f40178b0f09f9001648586d70292001421584270b42062c03082430b59014658f8017120e243c003838100a207b44be8067013e028459281071286084421b40519216241c016890502ae243c1d0890906ca33c403b8b531726193c1bb816700aa31ac36687dd03e6018c35d8c1b009230bc0038ca116ce2c3408c834312522a1c09281b313ea263c20481a901fe31fc0a9806508ba045403a40498292055c00184c50982044c05381610cce0fbc2a3838101de0db447b402d802e31ac4858b670c9e01044838905121e001c6508b93005a16040248017005a31ac4858b670c9e01044838905121e001c6508b9300a2132c4be8c1b0d7613840298c2f003e1eec5a9837700ae2c7c0b386cd0fba07cc031811b024a04645624049921207dc1d082e312b203344818b1d12ea1b340cd855b0fba0fec63f842d0b6a012418581190165015e00f8b530d762d9c32780411726306c2708c2f0f76241c67080071942066c5518121075e1f7445d8cf109f206da029c017000e25f42c089050d36055c00181f707420b8c48184451306088c2ad873705da043a028c907005a1604635890b120a243c34d8007194205a4105810516a603ec02883a112062c7409986ef033633c40f38c7f027d01464828907005a160407d864f04162d4c1bb8b9300aa00b45c9864f120a241c2c0820b16a60ddc36687dd16ce22ec6178ce118d6242c4878007194233c417684f900a601445868c1b03e606dc031819b02362c7c0928119068624a4052405389f20bb46788ce1120e001c6508b93120a240c4c1819b070609540db402d920e00b41b2864f120a241c0168583098a082c5a98377121e2e4c4848c31019a0224093402d802e31ac5b3864f0082241c482890f000e32845c9802d002e24140418ce10066) (ReplayFast.packedGroup 6 0x144f54013803e004c28583fe8083241c0018157008900fe0038001002e0b5c01f804101460972020c2ed06de07b439c403f800e19ac00b4033800e012a00cc02f113a0ddc190891f17261f72002c0051216003a002c005001f001c00f80170002093411a800f13fe0f6c18780a3046e0f0c46f83e105a20a0c08e82e505e603ac0c3815906ae0cf2002c02b003220440024019920e00ac00c803f0d3e10e40238005802e0004551824d008200fc00280330085011e01589070002001c00b8365049a05240678153033205040a282b701461eac413815509490066015890706ca1a7c21c803f022e04ec00c88110281006600b8001007e01040028aa3049a010c1c08b230bd60062021c01f006200ac0178017001a00b448386bb16d2143c60d864f06ee22643d787bb161a021c2fd8a8f19e2035c0828b1d04662e4c04e4041808200040514041802e03e4483403f802e00041268033001200bc00f802d000a2c341bd837711322e4c3ee863104721c0402a8b1d00fe258403c81030002003400b8907001200ac051811b01f20e1c0924033964600561c085eb00310016483857d120e00ac34c81050066010401f8017000e0004483802b0872010400a869901ae041416b80f903da02f4002805302fa1404314839b0d96077c3ea80d0807f00fc483800d002e00ac0168c1b1546010400a80330006033c0b68365009205ac05386090f220434103403f826600fa020c001002e093459183810bd6006200ac015002e00041268b23070217ac00cc35b000100566488033007e0004483802b002e1a644a8803318fe05b421c801501f2028a00ac02b120e001c00f8017005e002400685e7154622f448f8cf10006033c024800b1922306c35d83650f5e05ac053815501ea120c3048a35024600140fd85c3161a00646358014807f2a8c483802b003e0034004802d005e005c00080a301f21aec00585e7117a247c60d87af0f7631fc586801901e2292c08d88e70fea02dc4944015816e0052019c907005600fc0198863132a1a6406b8105045a2b7402087bf03be252c1564041920e0004015849310220e0c176825502a6000c06787b907b60754398860f0186254407781af127e18ea01fc907005600cc43181530d32000c06780d7020a16dc56e8811092618ec0ee82ed079200f600083230f7100ce019802b0012000421c831103aa194a019c9070056170434c895104b206bc483802b02a6000c52b86e3091100c61028000805f2d4c00fc009003d00b60048c2e805724240044027961a02da004c0010012243a009cb53002609a40a84011800203b41ed80108027005c5a98046802307440268313068100366508007800e241a002c2e903fa00bc1664001802e00046368907000e001416a8b6700662a3c3278041121e32845c98575046a00fc484801f15462d4c09087dd07f6003435d801118fe004c3778cf10086005401380ef002e2d4c5c982ed01f615fc45d831f00de258c58e4027802e00cc5478005000215d44838905121e00fc003823505aa2e4c5b3801f16a61a6c55181210fba193c02083fb001a0044009890900861aec6508c6d18fe33c400a857d0dde01ec4aa82ed01f60c942bf88bb06c60c7c037847302222c72009c01718da242435d8907000e328463f8b9316ce240c58f80df19e20052008c907120a243c002803f185e2e4c5b38157003e2d4c55181210fba003460d8a4b12121aec0198a8f0c9e01041fd81cf0aea000463681f301c6000c4f980110dc61b8428c801312062c7c01e4011802e241c482890f000a00fc01580d7020a2424018800d004e00b40fd881119e230bc5c98b67003e2d4c0038aa302421f7460d8a4b0d7600cc547864f00820fec0e78575000231b40f980e3194213b44818b1f01be24a4543812513ea1024008839700da263a009c905002608b201ec01719e2306c00f8aa3185e241c0038ca117262d9c06f89cf1252029409289f50812004408f8396805b005c0028907120a243c01f8909000e08d416a8003094a0b34592802d032a0404142828701de2774481402d96ce243c002803f003e2d4c551809511762e4c09087dd001a00cc547864f00820fec2ba800118da31fc00b89090d76007c5a98907000e32845c98cf1002a2c3406d400d802e2d9c0198a8f0c9e01045c98905120e055c4878005007e007c5a9869b000e08d455181210fba0fec61789090aea00046368ca1000607b40d68a09001a07ac047853712062c74222820f045a01b450a8cf100d1000600b89070056001c0028b6700662a3c3278041120a243c34d81571726000c01e8c7f0aea08d401f8909185e007c5518b5302421f741fd81cf000207b407c81ad141200340f5808f0a6e240c58e8445041e10e40368a150e0204f402980cb091a00b2000c04f00022414483890f000a00fc484802b01ae04140188027002e1b5c42c83650292001c11a800f05aa241434d8157000608dc02882b702d627541448145011e1234304882b038a135c3c887950b860ca40fd82af059a1be417487331469014600b86d70292001c1dd828303f60acc47981610f060622027c907121e001401e80070086012e00b82370095000600b8907120a243c0028157000e000c07b80f501c20004053804b01ea24144838157000603dc07080a7007a010a025c2b101b2)) (q (ReplayFast.packedGroup 5 0x33c448186ef000a005401f85fb151e10e434f83650252000c00488f1004605941554003800e003c0018041025e044a005c02b001e001c01780310002005c00885e71206001407a80e10256066409d86fb079605e41ed803f19e207545b488990c9e0bb407288f10dde27bc2c58a8f11762b6c004c02f005a00ac00680090002007c35d8b1d0016179c44c8c1b0f5e1eec0788a4b16d2240c0028b0d046624a43fa832b13ea10240d0803915461812003c02d001a0024017801318fe006c60d8b93000e164c2f3891f00aa1f740788a4b023600646358027015500660078907001a00240178b93000e179c2c980550036004c48f87dd01e2046c67889030afa061427c8c1b121e31fc67081f3006e239c11c89070056003c34c8132800f001c5868aa30031001e678802f00560004016800d0012004c4878033004a1aec5c9801b18362c341bd837709d213843dd84f919c203c421d817113ea00a40038001002e243c01980d5049a209c3ac402998d607cc014808480670004591890e8037243c01f4015803e00bc586837b06ee162c48f8b1d008a017a009c90f005a00bc006800f000200240038017006631ac5c980150bce164c02a8013123e1f741eb806302360494051897d04e5005600b8001061e035417680ed07020934073814307b6028c5918a1712c615a4012827b0516030400d85311612005a008c01700020354126882707020bb400a80110e71004e01a8013161a1aa201ac02f172608e458686308027004c483800f005600240ab8003006a054c00280b1008606ec05686790606204421c8493007a1ea41e488630621004e58f802f120e003c0158b93161a2a8c569801302a22a3c2f685e50d7a06ba01ac02f1726240c58e85930dde01140a84033806a00cc4874035805e243c5c98aa3041e000405182ed007500ce5518035006500ee00380170442000201ac02f000200b44838b93161a0dec1bb84e900320d641be8701026203544a981c11206306c2be869f006a24a40bf8a8f008d00ce5518033007600bc0168007002e00045518b93161a0dec1bb84e900320d641be8701183624a417680490002028a024c047151e0f8401a8285142e240a01dc0010146005c48382ed06de07b403d82d50092103c01d81f110662ba4481869f02950126003840c806700bc0168b93161a0dec1bb84e900320d641be87010066306c494890709662a3c05e8047805600340038001001200c400b802f05da1aec3fa81bf161a0f0c03d82d50236049411a83e104f20a14143807d04d6285c072898f036a240c58e8a5111e21bbc2c2400f921e003c4854045961a0d0a021c90702ae) (ReplayFast.packedGroup 2 0x90f05da000400182410056241c000800300420074481857d07b615c40e5833b06720e0c077852c8007002c0088903000600ac003800f120e001421c869f10220d94094818f01e60502001c007001e00ac00b8001120e004400582ed07b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000000200080000000040000a0088000000420100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000000200080000000040000a0088000000420100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000000200080000000040000a0088000000420100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 58, 87, 91, 101, 103, 122, 159, 173, 205, 230, 234] 0x440000020000000200080000000040000a0088000000420100040000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
