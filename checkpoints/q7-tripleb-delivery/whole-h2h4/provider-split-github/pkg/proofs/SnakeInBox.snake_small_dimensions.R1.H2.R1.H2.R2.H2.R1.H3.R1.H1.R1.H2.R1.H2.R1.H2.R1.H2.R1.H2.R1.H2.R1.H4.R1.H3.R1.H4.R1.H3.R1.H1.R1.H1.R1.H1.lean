import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1131a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a224447889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c470881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e895) (leaf 0x139842))) (.fork (.fork (leaf 0xda19422825) (leaf 0xb5d64234)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc568ab)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c698c7)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xc658523e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c434831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45582b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b839) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b454831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b846))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11d88a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d452835) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xcdd94242)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625449883) (leaf 0x133836))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x5b036)) (.fork (leaf 0x1622bc56831) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb9d6c236)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da394668c5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc9d8c240)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d459893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc2d7e23c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x13e23c4580f) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c244)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3382f) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x16228448889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7)) (.fork (leaf 0x1622bc568a9) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb7d68236)) (leaf 0x37c3f8600bf1742d85703e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19623c45883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x104169) (leaf 0xc7d8830e)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35462855)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc0d7a2f2)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x122814)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x72064)) (.fork (leaf 0x1822c457891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xbcd722e2)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d452835) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16629c51883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xcbd9031e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a839) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc4581300)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43b869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744d895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11a804)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc53897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x123816)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346584d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6d66234)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2b45282d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639471863)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xc758723e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235462855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c456831) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbfd782ee)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1822f45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xced96242)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346288d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e634c59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23746689d)) (.fork (leaf 0x16626c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x1e22c4578a9) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643274))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xbbd702de)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16629451883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xcad8e240)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1322240c809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc357f2fc)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc59837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x140850))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xd259d338)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5602c)) (.fork (leaf 0x1622bc56891) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8d6a236)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762cc5583b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c698c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x120810)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462855)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e80c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x131832))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd0d9a244)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c436851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b45588b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1822c4568a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4d897) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xbdd742e6)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc588af) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x15a29416825)) (.fork (leaf 0x1722d44a835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121892)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec598ab) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11f80e)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f636c6585b)) (.fork (leaf 0x14224446889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1942a845)) (.fork (leaf 0x16e29c4b837) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb214424809) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb6565234)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2c45682d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x13623445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xc6d8623e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1d439853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbf57723a)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622bc4782f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822f45a89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xce595242)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x1822c4578a9) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xba56d236)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39471865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c63897)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc758af)) (.fork (leaf 0x15629451883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xca58d240)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d454839) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xc357f23c)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x110a1f)) (.fork (leaf 0x15e29c4782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb255d2b8)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xd1d9c336)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32c6284d)) (.fork (leaf 0x1de1bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x87)) (.fork (leaf 0x1822c4578ad) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb8569236)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b897)) (.fork (leaf 0x15626c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744c821) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc8589310)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d62b45588b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744a815) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45b839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc157b2f4)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758db)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc59837) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x122894)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a839) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x73066)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xbd5732e4)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d432835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5382f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da39462865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1662ac51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x121812)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xc4d82302)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x12223c46889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10316d) (leaf 0x123896)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ba2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b806)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2ec5983b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc758730c)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61d439863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b899) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c861) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc05792f0)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1da3ac728e3)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xcf597242)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6b056)) (.fork (leaf 0x1622bc54831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xbc5712e0)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d42a835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45d89d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xcb58f240)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d44c839) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc3d802fe)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744d895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xd2d9e33a)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb956b236)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f62ec5983b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x120890)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45a899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e88c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234466851)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb155b2b4)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2e45b837) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xd159b244)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17e2844f897) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11d80a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c64851)) (.fork (leaf 0xea1942a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2c45782f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea394628a5)) (.fork (leaf 0x1762744d893) (leaf 0x118629450))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x114a27)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xcd593242)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12781e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11f88e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e434839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb5563234)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16224447889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2246)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15642c84307824a047438742ff8c3e26ca176c891036104ee09d8a8e85cf2a443878b4d0e0d044e089814f03690b9633d8b410cf90b862c88b350b1d046608c81b485bb2a343248b410c8d0b3e0bc81b485972a5c46e8b6311ad0b060c681b4857f1ec4518896885030a0454a42bb95260ae458282c685730b2c54942b38be62a62158c7a510350a8654684df138a19220b9c8d502e6236a14aca9114961c12148c135151d0a265288a90850b2394142428785e60bd40d14281850222dc142c8e903690a0e43c887d03610a0654a88b302f222da13fc2ed05d2068a13ec5fb152109ee16882d7036509e67ac8f68844b08946c64277844a362a13ac2251b1109c61128d8684cb08946c241cd839a327a131c1cd193909860e68c9a84bf073464c425d839a325a0e9c1d31921096e0e98c8e84af074c646425583a6322a128c1d31911075e0eb8c728493075c638424783ae31ba122c1d718d9090e0eb8c6a8483002c631423f841e304a11ec20f182108e61078c0e846f083c606423583aa2fc20edc1db17c108ce0ed8bde83bb07745e9421183ba2f420e8cbc3042207445da422d84222ec201dca89007500e65448038845728dc29486e2844b36040008d8284471c4c38a87170e3206d4110c86d10e22aa210fc131151d08764a5894d03610866546864f163a19320f9cbe917d60176295805d1529076629e8a9683af319c0dd8c6883a7321464380c7818e17f454840c7951e031c54d41cf98ea2b7463b40f19942328c07880fd151a188454741cd992606fc64a41c998aa314c56a8c2a811b023461f400b8016313c61f81cb001607ec1078c4f0392300c6098c230016083c0ea8c4f0392314461b8c391856307c60882191801072e5688c16839330fc5fc8ac717f5002e10e81cd041e30540fd8c0703e62fdc0ed8be703b2072c0e781d303ae07240058f671eca2dda005c00b170907260e48b9283af075c5ce41d383a62eaa0e7c1cf1775072e0e58bca83b307645ec41cd841e07ec0ea81db03ba309c6148c171826300c6028bfb17e62f845e9821f03a207345d98bb5175e2e8c05f8ba0843f2f0c2d38bbe843b083c0fd81d5187630f461582171846304c602821997e22fa45608bea842f30ac5658c16842308445cf81b7174108460e68ba2841f30240de8c0a83f707540f98bf483ab07ec10781d503a207345e28bc7177e2ecc5da8baf174602f45d0420f83ba2f520fdc1db17c507ce0f981dd03b22f5a0f9c1db17c907765e68003179d076e5ed81b917b907660e581d51791072e0e781cb1771073e0e981cf1751074e0eb81d31735075e0eb81d91eca3d8c5ba41d980162e0a0ebc1c9172107560e581d1176d072e0e781cb174d073e0e981cf1731074e0e981d51ec63d845b941d580162e020e9c1c9171d07460e581cd1749072e0e781cb172d073e0e781d11ec23d7c5b841d180162dfa0e7c1c9171907360e58b95039a073c7ae8f5b16d9073e0058b7a839b07245c441cb839607347af8f5d16dd07360058b7c83972e2c0e4ca89170d002e5428b788013002458d800a838f002458c800a838b002458b800a8387002458a800a83830024587800a800f002457e800a800b001455c8006837f001455b8006837b001455a8006800700145598006800300045588002837700045578002837300045568002836f00045558002836b2a2c5438aa483672a245428aa283632a1c5458aa083472a145448a9e834329dc005419f94b6002a0ceca590015066e52a800a833327ac005419793d2002a0cac9e70015064e4f2800a8323278c005418f9272002a0c6c7dd000d061e3ed800682fb1f64003417b8fae001a0bcc7d5000d05de3e9800682eb1f4400341738f9e001a0b2c7cd000d058e3e5800682c31e64001415f8f2e000a0aec7930015056e30a800682b3184c00341538c1e001a0a7c60d000d053630580068293182400341338c0e001a094c603000d04962ea8002823f174c001411d8ba2000a08dc551000d04662a780068227153400341118a96001a086c549000d04262a28006820f150400340f38a7e001a071c51100050376286800681b7142c00340d98a12001a06bc507000d0356282800681a7140c00340d18a02001a067c4ff000d033627e8006819713ec00340c98992000a062c4c70005030e2628002817f130c00140bd8982000a05cc007097e0012059c007097a0012057c00709760012056c00709720012055c007096e0012053c007096a0012051c0030966000204fc0030962000204cc003095e000204bc003095a000204ac00309560002049c00309520002048c4810011023e23f8008810b11ec004407d88f2002203bc421001101c620f800880df0d34004406d85060012035c27d000901a613b800480cf09d4002406584920002031c24700010186121800080bf08e40044059846e002202ac2350011014e06c800480a3035c002404f81aa0012026c0cd0009012e04c800080930254000404780de0012022c06b0009010e0348004807b014c000402b809a0012014c04b0009009e0238004804b0114002402380860012010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x846108826100e631f412b421181e232a20f9c1f304be09541228c7a83e703c46534131846e04c40f98233042208b421044a5929217a435d823a838f071c52f8a7487eb2a344df85f30c9d0e360db83f4862f06ec1c6409b837603d4060809a8013002418b43b58abe0ed2250c1b906ad08be159822e891331542e08c52881b1034004834709121292242c5931656166221ec341038e0fac24284a088732a7421e8b0d087105ce0b98a96898b19fc54744c3887a2a7221ac43515390e961d28a9a89831c3454844bf8e122a4225ec70b152112ee3838a9089731a0454744b78d062a3a25ac65115190c2e1858a94896700043ce41c3838627b2258c96b153112be0e28a5c895b00143ef44ab838e1282254c1bd0aa5129e45c8a948947237454b449d91ae2a5a248c8b51529092e000824a8383070449e448b8376026a187c30f15290c4e1898a9486a307041a8431186222a52240c1bf0c2d04de09b8a8e874f0e9c54d43af875e2a6a1d6c3ad15350eae1d58a9a8247048c546412182422a3211dc1bb0bb9001e003823a858b0b14549447f92da2a6223ec96f153111ee3268a8c88f3193c54644778c922a3223ac971153111ce0e38a74859b0b3454942c385862a4a238c8db152d11be46a8a9688db286c54e4469943e2a72233c00914f1118e50b8a9c88c3259c54c445594422a7221bca1d15390f4e50c8a9c848f10dc54e42398372145a0eec0090949072e54c89cf07a6063a039c24700e6317462985c118a901ce22a8239187e072c11c8c3f08aa01cc0ee8c31183208dc09881f304660844210822d175a2aec5d741cb985630bc0e581dc80e701cc60b439b9c920e6c725445f99ae1a4466c42bf857e2a6222dc9af16b2269a210c421178108e611c8c46880b10147964459880a3caa22ac239189107ce0f98bec826304c45fe44539e0e3c2420a8a9a889f2a4c1398413079510062088401154d11363d888ba889737d416c8df6888f349c38d8d28887f39244758e4a8877349c3908d2888671a6c0ab81b5000a06ca218cd6705663592216c705152110ae5648334827304e4547442791ce238c5544337866e0d1419a442581de082c10243a9952214ec14a4379881e03941ee434b8fe6135c40d42c98c4a18ac0d842b38f0a2a420c0c18102fe068a120c349069608f629d85aa846b0de454e421781a6036c40c420f863a23ac54a41fb89ee075e1648a9283ab18e431d81b083a70ea454d41cf836e13320e6c6350c5e06c2058c0b105662a32046cdf505c637da005c1cf084a07340e981db1906075c11e8235001607540fd820f18c6314c6328217011a305c62a857717d502365f88c05011a305c62a859d17f502366098c011822309461b808d189508d611a8c1f04820724619423d8482072411e8c37189a002c632442581e232b20e7ccc1197e109465781cf196110960ed8c7f04b6098c124c0f11955076e1248425047231340ed823d187110966308239188e30fc62f8c5515ae314a11cc1db186a30cc10b81dd83a2306a0edc1d1046a30820e8c239084a109c0ed81dd08420742213c1f317dd10960988bfe88432a4c2108bbf09ee2ef2210ca8f177e00dc5de441f9ae6001c6ba441d9b5e00146d8441b952636f414f8dbe882f3a0c1be8e8488173bf44e38efe880b2a6479483d31e4d100e7a481c71e9508fe7a880091ea508f611a8c25047e04c40fd8c02846b08f420181f30469100e0988c0083db2a4c6d18da104e62a6a0ecc0bb027e04e209acd2703da34a2098cbf903b22fea016c4e3150a00b2026ca8f0262013409a43ff953a28cc3598a1e87fb061c0da43fb8a461b8a1fcc93f137e26b21fac55709a613321f9c5550aae06c21f8c9bd13590ef676d83bd1db9037606e81b487d32a644b68b5312dd0f9e4588a9487cb26a45a289b087bf0f4c54c43db88762a721ecc7790b550f5e4a0894303610f563258a8c87a728d42298a9c820f16bc08383d18b7606d21e7c3e107d62a9a1b8c37306e2068a1e6c3e307da2a9a1e5ca9306fa0b321e4c86b10ea06d21e3ca3107750f1654a88b716a622e2083c5af020e16aa1ddc8b31529063e4b48a9882bb05740c78aa8877326f43f689a8876f19ec54743b58a3e16421d9c6a70d462aa21d8c6a50d562aa21d0c04d03650e7e2ad8906873b1c8c38e8aa8873723ec47a81b487331fb44a589a8872f236454b43958fda206a163c2c715250e4e66e8cf28723237c59888d8860f0c1c548412591762a52071c0e3024a06c21c7ca8f02762b8c148438d8bce17721c5cf1103863c4a1c4ce191c5d0e1e74881c11d250dfe799837e870b2c2c21e43838e1e2a421c0ca93081e0b1a194c3291e790dfe1948f3a86fb24d454b437b8fde206a1bcc43f15e610d21b1c3630b610dde0bd818710310dd60b1816510310d8e59185b286bf2a343ae835e86c315e42c085b086bf18a41ad435d8f6a2a621adca8d0c960534324435586aa2a321a1c111068606d21acca93080e0b221abc5550a2d0d560ac81530c8d0d4e2f681b4869f2a4c20782c886870d0c0be8818869b114421d434382220b3a19fc9ad16d626aa199c68b0d1e2aa2197c8f715510ca679b81c51e710c96330865d06290c6e36586c903610bb644982ec863315f42c485b0862f299c53c43158b562cd42d6430d8d8e1b140d843098eba)) (q (ReplayFast.packedGroup 6 0x164a32ac5bd0b7e2aa2328c5b90a5e16d2327c5290775193659581248c9716e429785b08a6b10241ee44a18a6a1282324c9c505fd191e54684df138a0b241ad41c79382071a0bbc81d02ee206a322c26d0495190e4de8a988c8305f40b283968c7b2a6412c89bd031d0c5629d831485cb0b94547463185b606ca316c6890369189e54b8a4b0a7611ba0a8ccd702a233620f9cd270e4a34a20e8c45f198a10ca0e4c1d1039207ca312cdd31bd117ae66b86a119b108ae2f587670455188e76d89831db9188666b814719b10e461c88a9683a72a6c0e98b050759185e474853108e1185675c8ece8c271ca40da461193f627e44d4460f8492098a306ccfd1a09177e16485de8c0b252c302460b9a4e1ca46944133897a04cc2164111824a04441dd4609953224fc303c7b1137a172a302c7a50965180e14e8297034518060b38169034517fe70f8e268bfb363c1ae8d908beb1ec44b945df8bbe08ea2f9ca4b0a760ea409984bc8bdf10dc5b5846c8bbb1c4c2ee45e1847606c22eec7191551176e7208e5684df09bc12540d588ee035423c45d9859226a22ebcebd1da63b9a107c20f0365175638b81b48ba708a455345d19a0a346a290c5210471128e0c684a282332a5c29d847102e604642d845cf8e2e14cc25e45cd8f5a21a440f45cb831e054c23a44d189a2073a260c15b029213022e4c5b5166216ba2e3c9bd0f62035e40d80d71045171626d85bb0b2d170e14281b50f56129a2dbc5b90a6216c22d4ca9d02d6169e22882468b4b2a543d88a410775168626f89cf103514de29b82388b3f246426f859e822716ec089459f8a521d9c2c8459d8b72148c2ca459b89aa073a2c7c6310c5a06c22c6c6270c4606c22c5c52f0e3e12ea1b7c94f153a0dbc54d4583814215f6060848a8af714942dc85948af32a6423a847d0f5a17bc0da457788fa05ec0c745758f4e12ca2b5c6290ea915a6129824a8acf0db41b581a28acb04fc0a181b2854b2a74518893f07a50a8e15182a5034514264a38949036105c60b880a1034d13ee76f827689f33ad476844f59d6a3b2a130cea51cf20982279ce4f1cc513be7118e3e89d7388c71c44e99bf63842270c1ed1bc913766e78de4883f373c6f5441b883e106a26bcd2d1a8113366968d46880b101468b44cb9a02345a264cd011a39097612e8cf281e303c466744c7996a333a24fc0f1199110ce65a8cc88863107477084fb1d91107620b84fb1d99105e20b841d09f23a9a20bc4171d6d107620e826109ea39ea20ec26509e63992132c26509de3942132c24509d638ea122c24509d23892122c22d09c2384a116c22d086237f2116c1ed083a379a0f6c1ed045a09141328d9683db07b46e8422d886608b426e8d588867106426b8d428833102c2668d2e881710142658d18880b10142648d02880b09742638cf484bb094412e8cde84a303c41288cca81e3090c0788cb688071a5c0aa843286af224c28e81b90d7a14dc1ab40418832010201fc49f007d07460e8850883e7074462181f30816316a121c1d10486100c622438b87161012282c38b0a09140628085048aa73b6477645519dae3bb22a7ced91dd5153676b8eea8a973ab476145499d5a3b022a3ce6f04e915167238e5c8a87391472e45419c8e396a29fce451cb514f670c8e308a5737c4703451b9be6381a28bcdf31c11145612f8dda844b353411245139a9e0892288cd231a71143e6928d3a8a1b33ec686400b801633aa285c00b19d11426621824283a314240e88c1c8a133064618423f9e8208fa131cf3f047d096e7a08f4484933cfc7a2407380e6334a108c07319a1002e039800b19a9076e1088cb880e71424124826304b601cc0ed8c808a13084465e4507842232ea11fcf43047d0ca679a8328880b3c9420245059e46101222ccf2108b1140e78f845887173bec1c545019df20e2a210cef7084113fe77a842084ef3bcc13b44fd9de209da27dceb3082f13e475142759d0209d2138ce7f04e10e1e73e8387082e3a2a1c3c3871d3113e627a84f91cee105c74344f9870e3a5227ace6109e73934277ce3709d73884274ce0f09c337e4218cde3083b07b46e6425f9b3a097a12bcd9b04ad09566cc82548837365412241ed84ca106c20e8d9303da369220ec41d1b65106e20d8dc0844b358411242379aba08da119cd5b0465107e6ab822c84cb1374132841f1aaa10c46b4441f883e35da26ecd3f09af34ac266cd15099733fc264ccf1098f336c12eccc704a303c4659424398b207ca078c40b01e209741288c7918ae090a078c0f11949102e6208403983230b2098cbaf026109e65d68130847f09e411f84031e9d08fe11f8f5684f309e420584031e99102e11f8f5487170e2c787840b1e090e2e1c58f1888431084786840b1e0510861c58f1684ef09dc785840b1e0109de1c58f1484eb09d420b8e8e84eb0e1c74e427184e2105c7464271870e3a6a130c261082e3a22130c3871d2d097e12f826103da36b2130c41d1b75097e20d8dc884af095c12f81ed1b55097e20e8db884af106c6e3425584aa095c0f68da884af10746db425588363712122c24504aa07b46d34255883a36d2122c41b1b8508961128245086235c2122c41f1afd08de13b8237086235ba11bc41f1af908ce13a8233086235b2119c41f1af508b6138822d086235aa116c41f1af1) (q (ReplayFast.packedGroup 6 0x1db23e3c1ad158606ba1c6c2c907191f1669381e71a511f0e54a831115860c4a3e0c7fd0ffe0c323dbcacd04091e8651884548a1f143c68f8d108a972a64519818e8337063c0cd847e88ab2a741e98b4d08a915266fa88731bed09d613a854a84ab09d42a4423384660952108c21119c91bae0398ce68a971bac2a5425f8dd63afa12bc2570bfa097c6ee479f84ae37623cac2571bad09c673682708edb021c3ca4735952e29445484415882a2a4a10ac2150eda2a3235dca310d751bce1eb87a08dc3004c3cf44b3813e12ca36dc09f0de519b63368a9880132764004452f8a5e2a42321c0ab0dc1181607b86da8be717cc54845838fda181212cc25304b2190c41140df81be160a14cc2990f6d040e3f981028c3b0dac39a43bf89da18721decedb1dba0ef41df457d86d215f2263c507098d1a163428a908f7f1ffc3fe81b08f771ec44de881a8f73292c21b47b786ce19123dace6b04e11ece1fb84aa8f4708341038aa68f4306c40e685fb0d5e1e423cfc5670c891e6e3cd8a9c8f3b271426f881a8f3721ec51b87998d6619723cbca9710f6292c23847958112068a246c347091a0cd23c9ca8d09a61bda3c8c5e90475040e27681028aaf13b42ab45ef8bde2a723afc6b30e1901fe3af8a9880f701ec03f81a28f1f1ec42d0478d87ae0f922a3c5470a9113de128825d07261884661432386462a5c21f8a94806f00dc27b8a8e8cef3abc27c8ee90a0a0ca433b837f0a0610847728ec709e91bbe72983878dde399c1c3468d92f23b721d8ccd707623362316c68d0c591e2e314875d0f0e1d523c4c7770ea91e1e36086bf03611e160ac81b4864739241918e4a8efb0d7423f46b78d6e13fa3bdca3f08e51dd629d8a9689670f5c3d484b285bf37dc6fa82df152513ce27982608ee7223c54b4121951a048c55e81208edf2a4429987290e6f12f459f84be8ac3158428e86b10e6d1d8e07480ed03451d7e2f889bf031d0a7e14f8a9280db01b40d94043834e010c0d64759952234442238d1b1a611aae54684df0d550a8e04382a28baf13fc37585d683b30764547464f8c9e2a52004c78700111d4e175845108811d2e54c85ed031d1d1654786890bf212da39fc9d313b2109a39eca91019a04cc08c4739952214e436382948e6f223429c82388877349c694843b0e562aa239ac2f10e67094c14586448e6334dc6888d1a8e5f07cc30581b4877f0efc553461d8c3a0e32139c27315351cb601881b28e431bac75e471d8a4a06d21d2ca9b08120e9238dc3c1153515f607b857c8e2702c4230470f8d861c365258a228e17147c3d481b0814b029425847098eee10b2383c03507011c063808a988e0b1d740508a8c8e07199400181b28e0312c459d84748dff26f432f4661953206c428486608dfb292c548415780b60c3a06bc82301ae05f40da415599ae33640aa815703650f462dc83d08df716bc59785b28df3027405b848a8def2a342f889bf08ed00de01b8a928deb15742ca427384e62a4a09fca8f017604fc09b46f38a1215d2326c915123e2aa2248ca950c9a124220ec67b0cfa04c42fe84530839151e33d854684c319f433d826089f709e427d44fd84f213f220bc4530cfa19ec09885fd082e3b421c3c67b070d141e2298506883717f420d41ed88a617f409881ed1bd509562fe82548833114c09884191a8d095e2fe82568a2b17f428a421188a608420edc45303b503c6098845301e101ce2298072848b04c42fe8453048a38e2270c13108a617f4270440588a604c4202440b88a604c4205422d8262114c2fe822d1c21127e0988453093d1bc609884530832350212ec45302620972128c45302620942121c4530262090a0e4c45302620722286c00b0a19140613c8500871709e41c5450584f21412210c279084113fe13c84fe8a9719f42a545498cfa1522138c67b04e109d633d8e7104e91bbe33e8ea88dd719f475546e9923e11ca07cc0f501f2068a31acad30409155e2ab8635039d040e2ab86350b350406080810303451b8e4da89bb15511b8605684e7020d0d4616a8351154d1b7e3bc86330ea91b76442888703611b6e20480c1043d12d654684b516760f52327c90d0c9d1b5669381eb1a511b4e54e86c31496118a367c533072d1b3662a85c118a51af62ae8c168d7714240d887a912e519b6284866d03611ade7748ec71d9d1ad654684d30d571d9c23b46a79db6199476e46a58262114c128839304ba117c66242d585a60b54553426b84f609ac16646178c2e2a5a267c4e5099e073a351cde11526380c7028699889637a4348cdcb1ba51a3e6ff8e010896372c26e46878652140c1bf86768d0b12ec5a4842c8bb327142ec452f8e2e14bc25f468387862a6a340c9bd1361113e2278a9a8cdb2a64518850b8f52063a005c4530a161a04661867f0cda002a340c211001519fe3108cae8cfb3a7c1b78ea088a731d40588c7684f3114c54941318262138c13c467b9cea248473946779e8e08fa336c1db00e5170e2e18a948cd703bc334c40707b9199e22f8cb08ccb260c4c081b48adf06c40e6856f09da073a330c7a7031d17960be81650939173e2e78a908b5b2a340d882c90bca035206cc0cf01b216b205fc0bf017a16aa066c5b1019a16aa251c1750945197e54c81b50af21eb40c388228cbb2a7452585ee8cb316ec26d85c51652) (ReplayFast.packedGroup 6 0x352411b4483953a0cc404380890ace08d21a0cedb102e3b72109c4830682084a3fdc7fb151d25360ea83d7135d01b6015806c92973384451494793562d9c4d347a1953a24fc3d044d789ae106a201c40319b125166ff88a8927b10cc1c9493b8d8222aa49cc9ad168e26c20d4c1a915b206aa49bca8d0eda028409049358726341a498c393099515266fa8df70a9221bc554445989fa0dfe22c837e925f1b5440a485d90ba13a2496cdd51bd1249e265885a924b37fc4548e2685b737d416d8df68d1f1a3c45448659462219248bc7b1108d0486546820b01c2048248ac67d000a1cba26bcd11152230ac61f86870d9a1bc426b844719f922566838d110eb2346c44a49139462288a485cd4504651a1e6158c3f0d9a1012224c7b50a9a1c847698ee709fe1a1a01dc0370075084e109844892131ec45188110920b3b6c44c8edc8d131a242f6847a9207242c3f7890689c3138411684e911fb112c6e548f5888a130a476c4dd09d1238635786b10361128618684a091bf0c6c36f48dd89b216ec24248db8a3e0b222b5c6c30ad508ee36285fb0475236654684df138a0d6a46bca8d0c3e26fc3eb48d58436081c10248c987a21212367ca9711d21b3a3f2c6c10fc922be1ef84c28f23330c4578a8e8c5f18bc2fd87908fcb14e43f248af893e22ba45dc2850a4a0f1245cc4210d0d169629485a4916f24643d8881a916b063423a48b381121802218c38b08b210c2458c16f0c1d22be1c9866704c91a3e6f08a931baa37a434748ad9266119a455c51f094121963d883ba90c31f4414046eb8f520eea34bc6970d3606d235ec7a909211a9627681b08cfb349c31b8d288cf70f4432184e70cef2cc42da464f9256241a307c0a10915169e54e82eb0b4d17f60de81b48a07138427442098412086c10244f78d621282229c7a90c9d10c6194837f0c1d0bbe281837e84cb218435e84f684c3219433b413185de1af443086eb04c217f4098845304ca398a20ec8610d7a1a9213cc8610d7a0bbc375841c84ef0bbc43086bd0dd609e4229867d0cf617f4098843104ed105e17788610d7a1bac20b44e985de13a20f6c8610d7a1bac0f644198d7a218420c453d85de14f21c4c2ef071103c635e80f0848b0bbc35e88610dd60912270c6bd10c21382202c6bd10c21012205c6bd10c2102a24fc6bd093d1bc635e88610de1097635e886104b9094635e825083931af40e4439390c20e4a286c8610a19002e430800b19f6343a194c86506510dfe432837e91530bbc70a48a790c233e2451c86119ed22861778e168b4b24642d2489d934a26843aa45d58e2a1752116c86105de1af46f0822c8d0f2194282868680a32a34054812100a206b244cc817037a199244bc0b109622d9c38948959a6633f4265488f937e18a44d4488d8bd2152a444c8610d7a127c1c9867f04b9220e0f18aa689a3139426844cd899a08ca43ac0b10af921b64de893f1351014e1ef87b108e9013e029804f0245219679787351e610bbe70582ef1c162a5c43f8e0c85df2a541778e0c90c7348439847078e0e2a4a2ccc595163e166206dc21701b62d64410463783d6079c0d940e78c6e039c547486199da05b467748359d9e394c41a45d79cae175a42fc7211da5217626e885b89ae106a42cca93081e0a3c16148579526103c14d82c290ab243c490833490a71af461f86cd04a1090e35e824290a31e546f6484d952a2464426484f952a0cd448d884d8a520f9a2ebc7b50bad212e3f687f30361212602e81a6908f2a644de847483c309ec0f082d484871b34121484586fa0b2c29d8a968e172a54248870b0789210e56983349083159c04d483f8c7208ea41ec0b1031d1f2e07b80ff050d0ce619c87ca907708cc6988d44907301440d9483782d6124c3db4835870e3ae2022c30b008a0c4a119c6eb0465106e375841a846f1bac11b45138dd6144a112c6eb0449138637584e0845b1bac1164833944a1952418ca5f14ce1952252c5fb094920be3f3857702b606d2386c88b0e1920b601b84ed043d20ae48c84df0b2120a654e8a3710f611b2413cdef0d451d6e2ac875b0ea91e464a187908c1b34d439884470c1920761ef8a33034d205e38d868303651e164e383e88e07335c3548cd889571a0c381447981aa1e1423c4449889212aa40acdf51bee0234318428185022a52409c4d30361204600281b48e071c6c381480b842a2026159820485031c7414047d1952a23943e84619812a026430c85e70bf61fc2402c949062d200e549827b069d2006063823a8fff26dc4e989b28ffb37d41e48df68ff7104c54947f9953a1f4c23147f786d22c742bd46eb9aa608546a840738dd601cc3fa8ccc80e701cc67247f599ae33646628aed1985105620a8a9a8ac7158c2cd47f18a1217823f5c3df14620c3a3f4c0250047008c091426984d2092a3f3ca9909622d4423e4145828a050455347e58a3e08e23f1ca9708de2d7c24e47e19962131c5468ce119c6188466184328f930a343e447df8eee15642d847dd856612f22b5ca6d0eee15642b547db94da07543bb87d98ab21d52197c8ef065d1f5e54686890bda11e23eac7710b7a16d23e9c895152d1f463d784908f9f3bbc1b38a9a871b025c1c644f189e20b0a3e6c4f1058d1f2e1a08aa68f930cec19a46dd8dba12ca1b4c5250b72165a1b3c36706d2)))) (q (q (ReplayFast.packedGroup 6 0x15f454d40d5952e2a6c2be80c101620fd43c280d502b2226414283ab075a09cc18241a18a762a420cbca990f6224644d085a080eb2a444cc8a970536277c4f289ef05ee08d4144887d10f22a644df862900d601d43ae855902d6265c0cb87af113e226c2ca857b07a217b407f41978ab21d7454b853b15321c040c7874b0bce06c42698485096a23242de85bf032e05d44bd87e30342299455440ff88f211f203aca970a761ddc4ef823505120a6c207842b06fa15cc03a87e3006a09cc13781d701fe0aac1ee40598182181402c813693cb2a4454b8a9910fa2792464c75d119127963bb87b10ab20be23ecc75d0fb1252654c89cf0bce252415f47b9953a1b0c3dc493b81f6125c1ee489d829606ca43ac031058d21ce54c882b937e24fc0c747bf84e6189a224cdd3104e37bc3bd85171c8214f42a284488e0f0f0c494406b952201ac2b58a9c8cdf0df41a4873c81ff03fc4f241e9818e19bc10f41e583d207940d9468d82de037a251c1d10cfe252a21cc87315510aa63468eda80d72a4454d806b152e14ec17b807912761ddc2478a990f9626fc14d85590eba23744f4835d06ca18a429a816b05f227bc15484a307ae10e41be893305761c1c01b80330b6a0a1c2be80b107ea066c23f818f032e28fc32a4439952e14ec01a84610871128e0db84d3050e21d423b44618c960d2415d443995320d6438083e907be17b421c81b50e6a05ca1acc4a3036a17b423c42f98eba24642d089e30d7e2272035c48f00d50ab653887bf120d01ae03c82ad13d22a4454b8877121a15643ae88dd0eee14ec54d8a9906ba0d944df823502d60a2417c899700d62182156c2ad06ca2a6a156ca9b13d2123c11a840f05362a644df80790ab21d7446e835d0e6a2a5c54887770a7605ac4cb806b08c20d641be8335055a03ec1ee4359952e14ec3bb829b0ab2103c3f1803504e603ec1ee82a906b1118654c89bf06ba20ac48c84df0a4a206c0da837713361c02035ca990bda27c4230406780ce01ac0eb49f18292056c25d40e3831e038c1dd430585120e4201ac037006a16aa17cc30505f2091a4f7c3ef06f10746263894b03a21c224f6c5e7031d27ae3bb823c93d315ac54849e789221d2c14249e581ee068a4f1c4df138a212c40d49e1856604ca4efc49514da2a724eecd31046d276e39288110c6d275e38b83fa93ab17dc2f187f093a3136c2dd8592939714ec25e484d96be21324e4ce030a791a1e6158c3f0d0e1b344e0c85b088e21024ddc841080a111c42d49b98f6220924dbc60b08071b5420149558bf60a0a494c815037a1ff23d5c53b08e10a063d58280883310640da478195263784225895487e3212c1f844679252293c3c0846689430a5c25047ab8f5612424dac72f000619f212dc25b047d257619184f2822313344ae823281af044406b8124936302ac20c42719ca609c24d7c3d10b3126b63ab8594876f2a3c3bc83b692bf1e7c6f645e192be1ff22c7c58f0bc126ae599838281d703ac30748bd8a4a23a445e49a79bc22a4c6ea88831bd2372c2258944842f136c10b8596932f0f7c51882468493092413149898a3e0eea424c41910c11d663ac890a8d2b17e40da46939232157c40d84d5036114ce34986951551149e1ef88488953149c29984a8869b169c589834c93072c4c12349798f7a06d24b9c1c908652426701877a91eb38cc27548df85e61db21a6c2eb069913f675d8ecf1dd213fc1c5824909fa098a456c46511e920fe4a186bf0bc617dc41f475b8d5a1d6a454c0e112d113f61bf84fd1dca229e75784f49147372c44148a19c86395a44bca4f1159220e20f88a91bc21372420ccfd1a22106a0f0c465088a10e20efc1e103be0b523f2c0af014e0a022afc55f0fc920d66938d29026a220a201c40319ad1f0641a8ee289573b6c2558edc8d2f335c34b8cd88e1b29ac3e0870c837306e42b346dd91621db2250c2f30c89027e04f8093094105fe0bf80111081186604b80a30db915ae3ae856a8a27028c362861884af144c12b4225844a095a28ac5130a292216112851484b70ca412d42498652092229ec8a10a7921964508e2c8ef7228471542118422229a039c073114d08de6a582368e13338c45146e194da237a241cad3090515be3df856e8db7219454a46898d122a32357c9091529014e4e38052871b024c1c644b3812e12ca007c00f0dc10fde04b86da84270fdc109462f8d5e18ba27bc51d09ed16962d28a9481b7225c54c40d381a6036a302c605151d160e4428582807300dc01c45d79c82175a29cca910a761c22133c2670495148629c85208de324743bd441b8de2106a4b8cded1c0511262a38e57089119ee7198e3c883302b433d4233883208ca497c4e109d21f14497496f86fa210a4b6ce291c6638f24b5c2b312d3082c0b58204920724ac48146778a6212a2083c3d10cee041a4b3c3930991259617587c8876f13b41db439f94d61fbc495839e886313fc27e8430928f0a7c3df8842927324e44a347e18fc2228a454ce01115124e64de86390c76212c49c4963951e3314310822c8ed3297c4e087690dd125861e883f30b2d257e0df881492bb111c68946f5842a1bd24adcc2b19622a3461f86cd04c9255e12f8ed292ab37a44a2495388262a3a3fdca6d082a24fc22d86330ff524e61eb893892a30db41b5876c929f) (ReplayFast.packedGroup 6 0x16c44f8811280b32a5404a8eef07e610544ca898d130a264c54980f3020a3bbc24b8079012a0fcc0818a8f01f62a4c29d87cf07ba1db45468a8f01f6166c01b84d50c0a016406082b303ee04dc2be80b104321ad423b86a1063201a2167c1b5037a16dc1598153071e0a64167810485c7210c490833b15261fcc777807909aa0d9c0818a8f081224ec4e3881b06ba03ec04a83f30a760a643b680c105c6040c77787f3036e125c159877702a60e340bb8a8c85c70b8c01b80c5105a016409b822903ee15f4058810b04321ad454686a100d10b8e3b68eef06ce040c54787f3012a0fcc0db84970b360e340ea8a8d02ee07dc06f42cf80ce1592157c7830ee219320cfc5e502f2207a0a9c037056618143b64105951a040c5478eef132626542cd803709a213544c2898d0a760a641368a9906ba0d3c1a5881f123e064408287830ee219341978a2505810416325831911b20f22079ceef00e207940438a8d0eda04041df84cf071a2a3c01b80c10c0a04dc15981f70c9615f405882190d4206d40c6817908fd030e54980f306fa224404a87d31dde0fcc29d81b71536224c5b189a5131626744d181050592075406280c315262a343ea82410b6621141598783153201c40a9818d033e0f444bb86550c9a28ac374881b042a0d7431a82990c01054e24b87d302260d7414c817681e70df4448809510f62a541f98a9b108a0abc54d8eef1122025443d8a950fa6125c03c83f30a762d8c03887f309aa166c0818a8f153224fc4de89b314da28344fa815309aa224404a83f30a762d8c3e982b302f616c409980f307a205e408941539dde2a644de80370fe603bc20381b7105a05dc063829904da12fc1ae863d069e046c23a881f02a60f22157ca8d055e2d8c448809507e614ec15983150c9603340648a8d138a2a6449f89b3141a27d409982cf05810abe3f984d31dde101c3e98557099e0e34547803701f60134302876d06ce0a64136893b15320d74129834f138e24fc40f82e3136606f44fa82c083cb094c14c41778c021092089c47508fe207c4fe817d07a2044c09484be80e3125c1b3844e80d301c454a829b092e0cdc26a80690b460f440bb833b055e0f3c3e18321059501a62d885970b260df402e8215108613c43e6833d00d200ac55381e508ae06aa0bdc2b3052903ce26a80c7092e03ec04a829b081e0fcc268859b006e20b40f480f302f6061c0c68821108a2152079c3d1036a0d2407988550b2d009609c8025043d1b4e3698a9c8faf24fc44744a389461f823dcc04500da0c4a30dca8d0c361f5a369c7b916d21b4a160c74b058211d2437c27b032e016c0d445459c8615142a3854d0a02096c17784ff1dce3b4c39087b50cf63962433c3df08a211a242cca9306fa0f2c55f82b88ff30d2454b47cb937a0f923d5c94b08be1f823c7ccc3151e2a34657845f12791e2e0ac81530431035623880d5072d1e1647888f915511d561448a4b08691c06549840704da0b0a122c24509e604c4327c43f1c3d0936126826889f713d427d46318982242a2eece55070d0e8601583a08ba717c42a5450994661424511458f818e163a1bdc7b1137a0dea1eac3d713d9088e1ea88670445128e2838a8f198a333425145959a0a2a44690860c8ab302544ea452d922e2a62260c2430a0e33344a58894896b137c4e7865289672a443bb85f288f3246445e41118816044220dcd13083511860638138821b14b411c40f3821a03cc3ee4155952e24ac3d5415199ae33640aa8a8d08be2a3c0a8889c873f243c445839e838f1d8451581c687270bac3fc42338486141c666894b08660e4c44a8cfd04663442227c3ef0cd510e654b8289152214ec182434986fa0d242db442b9d8e3aec7678ee90a0a09241778421114e3b92035c29b00d50f562ee886904450ed64378438875b137c1ea42e385c618c21adc8770c9d0d6613982c283d30acc0f4428985122a5a17cc92b060908d622e843c80d708d454e8a9700d60d6454c8a3105f10d6611a8a9d10f62a5a17cc7b915210b461c4853e858f273437842359522123c11a8365153508d63bb857300d6103c3148a99152e08d41be82c705f2103c155893a858f0b1c22780370eba1d5435f86c11096158c3c58283096508d62b98083152e27ac01b875d05f215cc207862900d61d54361893b152e14ec15582c7069e09cc3f18289065608d20cbc2d105ae065a182c0cd02310be603c89190eba137c1da8a99152215643d8877705f10b6e0ad89ab098109be2f587030369077e10d85d2832f07940ef40d584e60f2a046c945134e0b6c046867d10b5020631188bb0d4d01ae0358a6d153901ae538806a80eb24643c7406b94da01ac1b28a9a80d701e44ef819700ea26844cc840f05362a644df875d0ab223744f7862900d62a440b585a7060a1f2c1ee8081050e09bc1ac837d06b603521acca970a761ddc54c85590eba0a6c207803506b22a6c06a82d708c10c162ac875d152205ac2d38a970abe2a6446e899713ce1f443d4830509a606c454d81bb09421db21adc03105ae0e02040c29b152e157c29d8777153226fc2ac875d13de18a40db803301020df442c8273096606c40dd8089050d02060db8a99152e02042f685e7050a06c423887a9051222bc4f3408195320fa41ac80810c950c162ac875d06b62322137c3e90162)) (q (ReplayFast.packedGroup 6 0x30fc2cd8c2b151e1b3426781c9083a03ec5498de103a22254485802d042a344426580670e5e216c3478e271c7a394c1c3806d141e28344fa8f1b007208140b38a9b00b2372c26e888b1cbe23047258e3310f6387c69e8a8d195e020c61f81c903a2224444982c909be03cc36680791856107444a890b0362378467e81db00e634242ca82370f3e37b4351877b1c82395c3da825f1dde040c54787d3119a233c425802d0016143c12b8517071214fc13a855d0b3600dc1398a9305360d3c20780fb127e271454a8a9b1d8e0d9c0828ed30566054c2a9842b105a0a44134829909e60e841ae84eb037a1d2c3fe84e880db3bbc3e9887b152a001c46688cf151a271426f889311222a64037884b036215ac041855d00f2040c164859b152600b4033803f151e08543b2803704e60a6c1a78857064e103c07d893f16c626cc0368a8f1dde103c14d82ab12760d9c54d406d95360414159878303d2054c03682990322042a01cc2b3007216c2085c35d103d04164488893151a0b2449f88cf119a0d8418c89610f1617b42f989fd08f901b654a8291009a08140b6816b10ce12fc23487b9033a0d7432689e280cf058c0b2802f153620940f28153063100b67778103151e2a34164855d0b3600dc041827315260a6c1a78857064e103c07d84cf00f2137c4e28a950542191c0588067005e2a6c016805880cf00dc1e881b50b6216640de82b300ba20b4148804d074201b4033831081e72a343b386f680df24fc54689c5059209cc77781bb0d8a115c28985e7062e2a3c0418a9b081203ec063855d05461db41b3824b07560d7423f898107a216c437d803703d10166149876d06ce15a201fc4971ddd00e615983d10be500be0b18165103d00b6547860503ee15f2011c893112227541764007800e2a3c02c82ed11220c342fd877f0751001e02c82ed03763bbc151805905da224418680070bf61182003c87b152a1f4c4458eef00f2016417681bb11260874448830d1536397c70f8b630116020c1b3876d021e2a54777836703761db413484091276271c29d80fb043a0c341938007037e17dc0bd85df151a2a642f180230aca0b3c25f4023852212fc54982cf0e59001e1be8a951dde0d9c0dd876d04d2102449d89c7010614ec04580fb02160c9c77783670106022c0448079000e0df4041853b01160acc0bd85b1023a0412003c00506fa3bbc204893b138e14ec07d8a9501e602c408f811d15320c5c54681d90416001c011806f0f5a016c3f588b50595001e0028eef01f610240ec83ed04162a6418b80230226001c0a283471525001e00a820b07de0df407d84090522048c01b802d097e16cc01781eb0b8200fc0038039068e0f32085c3d10b6216cc1598037071e07a425f810b1dde2a4c0e28298821704544e38eef07de082c0a1810b0aca18dc0de805b036a069443389a10196034454982af103d045654682c9100a2a62087c84312420cec09380830a7606ec3b68eef06ce022c07d8409043a0c340878eef1532102449d89c7043a0c342fb85e3097e056c23f835d05322a4a087c14b1dde0cec6e5892104d2102449d89c7021e050c0858565037a045418f805b0c6e069418082991525045629d8115023a12fa08ac53b0fba34a461582430a0e01cc2518d0b187e331436688891a0e3484398800b0a1e14542b281bd0ffa18847778409127604546588895046e1e5428d838906463abc07d8ec71a2212f42028777099a34f46e98687104e220c3bd8e270a82390c2a38e570f6a1c8476985530356055c17141ab9a7a3bbc24b8cfd12d208b478d84ef1ca60e1c21584f31c6613aa0a5c14b1dde0cec490836703761db413484091276271c041808b03de06f418f820b1dde03ec20481bd00b607ac549829904da0d7418082cd034a06ac1e480b103ee208c09c89a5100107be7778701006e2a4c01880fb081206cc0ec82b303de05ec0838321023a055a190ca930e020a64018830106060c840d9414b8fba0cba093ca8d0592115c54684df04d23bbc204893b138e14ec07d85570ac6031c08e86ed0692271c77780fb0296049c3804349826e00dc0838a9306ee0d222b1c3171531155e54682691dde03ec20487dd065e052c18b8a9888c31dfc1d444578bee177a0a5ca8d09be3bbc20480c7023a009410c86a9029606cc0de81b506ee2a4c1a4c77d05310cbe23084be864318dc05481a4863f2a642f48a330cb220ba171c65903690b3e05780ab02b620bc23f83df06ba0112134c24f04d10abe1ae8298838b2a641ae888c82af271c0ab419f963e207a011c5650366008c148415795321eb42a54113952a115c18f815681e72a644de80f2820b2a644de83d101e71eb423f818d1089030e06386ed043e00dc18a405981060162034c7f303aa158a02cceef00b20a6c549405991162a6c43d8a9511261f4c44882e31122025443d8a950fa63bbc1f9853b15362d8c1be80c3082a26544c6898513262a4c42280f309aa166c08184d1006e2a3c07d819f059e3bbc43d8a950fa6222c54d8891012a0fcc1be80c3082a26544c6898513262a4c42280f302062a3c2cd803709aa0d1c02c806906ba0a640a985f302da1f3c06f876c80d32a3c445849701f61f4c43d8a95066e105429d8b63103e206c0c8836707ba0fb403482b30b6227c40894069871e05140e282af16c6) (q (ReplayFast.packedGroup 6 0x17c435543858e6a1bf42614383912614da01cca8f028600e21b0c4df08ed0d7e2dc88e90ced0d660658484869f1cd452584c2869b15cc5388877069900ae26a87ba80531fa415d802b00510d36486892b0fde241a1a4c37d0eea1f7a197c35d08e90c866628a8f18561b34444431f8dfe2a62087c383021e12ea06ec15910320ddc06e431980f2022c2cf43178baa0a1425481b482772a3c09c8abf02750c4629d892b0eee15c42d843018bd617f40a842e38d861e2216dc93f05b5000e1cd800300a1009601280bb036503fe5468a990be226fc16582c901fd071639a8a4b03890b6e51981aa859f0a4c49d42af939e0aba165ca990be226fc2bb42c78ea21d340d5426b952e2a441868a4b0e7907ce13581b280d701ac0f98a8c85730acc0d085aa855f174c54c42a3870e23d472a40bf8a7602fa150ca9d127e0ffa144ca4b05110a5654e898307b50a2643d893f12250a06063842c84d3246426f89cf13710996546858d08ed067e0cf882280fb090c03e411b883a099454641098236042425d42618c162a4212ec55b12560d8a108c21119ae01cc0ed8cb1195e2bac66c4111822208ca125ca9512320a0201fc29b007d026604c8456846b0974260408d811a2a4a040c0811529087643b890280d3024c03441c7923e071a107c14905b507ce14789ee83df21f429041eb869a2a720f4c8ad153907963bb875a83c3078454e41d181661f920e2ca9d070a10d20d5ca9d08d22d8c1e9419d8e6e2a420c1c37d06b105fe3b582c682f71ca44ed4177945e1da20adc783112d055e1b584a082a721f42af400d801a05fa028c0511c91052e3d584a28033006400a81508283007c00d8150826316f44d64129938a187c19f4127927e1f2a013c2cd004e0b0a086c5190219048e1068234823f0d7412983c7152904563ae861a821f05b41448a09086904160df839a81e728ac41940c38bda0862025c2c3043e018c025876c80fb1e443c740258272009441c407195260ae455f82cc80df02c405082dc80db1dac23940298052048a033cee31e3622e2003c0071521016654689c509be0d7a028ce4b0646083a026c3d1036a14c42d9403f892e0d9c334402d89da15b41ec402381f6125c1b38534800f001c4678891021e22440038b63119a233c0168a990106022c7778497137a24fc549829b004605b43e786c313fa0c344f787f309aa109401782b30b620f444f8810b0fcd008e7778a93081e1f4c445887b152a0a6c00388cf005a125c19b80ef04e6008c08182ed0bf61182011c023043608a40bd80c715360d9c29a83a5075601f41e640238046001c016888b11221f4c449887b16c62334467804d00ce222c44887d3112621ec54a8007119a233c0168a99010630fc03c86cd1856331444480230486141c07886211296022c04489bd127e38cc46083df13fe27d45198f1b19fa225402c820b1dde2a4c14d8083011603bc13981ff0eee15ac01f8035067610f4028834f091a21ba02cceaf185630fc36682430a0e03c4310894b00e6342c66288891a0e3484306800b0a1e08dc12b8eef1526103c14d8de101de125c4de8e4b1cbe387c69e8177084a242c688879f099637b428b86a307121dec29f8e410a8e395c3da872100b232c426f806d10b634a406183170362212c268872f153601c4017406d9d5e2a4c14d8de101de397c3478e271c7a394c1c38eb91daa154c13084f309d62a6c03881d91b9601b2026ca991dde125c0448083010e022c549829b00de29b449f8177020a2a4c2078a950536125c19b80ef04e600dc42b8291009a0c9c1a3814302822a6c0778497152a0d9c29a826901e60f32082c6fb07a2058c082410f951e040c3bf830d05da17ec14a410b829e04a425d410582ea211a079c113036501be77780ef137a24fc234837113de00fc4b4406d925223b2033c88b11221f4c449887b000e2d8c0168a9900f230ac0418c3f0d9a090c28380f10c42252c0398d0b198a22246838d210c1a3784005850f01123bbc24b88c11c9638cc72f8e1f13460b240ea8cb11a7a18c44a7879f04ae37b428b86a307121dec29f8e411cae1ed413a806707be27fc5198f1b19fa05dc21280591a21019e0ea8eef134603bc24b893f12d211a202cceaf1bc22a4c3668c3f1856387c54a86870d1e389c71e8e53070e097c75c8ed50aa6098427984eb125e138426e8d271b96060c19d82530615008e4458eef15260a6c6f08891112621ec0038b63005a2a6403c8c2b0486141c039800b010630fc36680f10c42252c685850f01de125c49f88c11c9638cc72f8e1f03e6188c75784b31a7a34442f98d1f05661dfc3c187710c1a25a4662894f1e36222412b889512161e7c6f685170d460e243bd853f1c82151c72b87b50e42153c01189a305922a6c1ff8469196201c467e8a2b144a1a1c6e585491baa220c0988e271c7a0162011c7d310f6001c5b188cf005a2a6477780ef0be61dfc1598273011606fc05780ab1526103c14d89bd127e008c3f9859b006e13c40f48291069e0c9c25f814f02b620bc23f83df06ba1ee202cce53070e3ae476a8260807f1f7c3ed85890b0a0dd41e8403980620a42016ccaf1122224c54682c909be2a640798cfd0fa6222c43d8a95000e2334467806f036200fc42589c51182392c71982731cbe387c777856b1a7a020c2ae80790206) (ReplayFast.packedGroup 6 0xf4408380bd0909016654a87bd11ca1f441ef834f072101263618021040607fc2d3403f95262a6c0ff820300422a4429d8777032600fc54c8121152214ec3bb81530112021c08581330e9e1d343618a9d0262070454887770a762a640108121007e054c08581330e9e1d343618131153a012402c41c18346180c136815706ba05120c9ca95038a04cc36181ea829702840d64145812e212c4de8919127201a426a8825082a00dc45b82d903ad04c654c83d7077206c2085c1ff040600840448a9102a61cd4525834f086a2a741ef8287153226f402c87b10b9601241eb40538a761ddc18a802d006e0452024c68d02062a3a01fc1ff0402080c54c802102422a4429d877700a607fc1008203153200840908a910a761ddc36186c103d600fc54a89c70092212c3d888b709aa0f5c08581310b95014e2598133041e2a740e2834f0eaa2a5417b8153007e271c024884b0f62014c4a0869282630f7c1a7410b93e2042c23f4121907e2a4208aca8f018202a6209821e812310fc2ff406388ba1eca030c24f04cd01264e383ef00d62a3c08a8a8c804b1eb40da402181060d6454e8a6d1532008401287d706ce2a6a012c3d90382009400d802106b22a74536836f153207fc2b981f50262012454c802106b22a74536874d10da0d9c54d404983560f7c40e804300ba0e0c54d83670ff621b43a486390c760754176857508c62a4c13988d111a60a3413d803503ad00960108359153a29b454c80250e9a21b41b38a9a804b2a6c2b98359153a07d40ff8a9902620dbc53681ab103a01741ec83df0086009448c8e1f19fa01e461582430a0e01cc6848c3f0d9a03c40a5859512b6225411b8dcb0f2a1434287825703822a343108cb1004202a472f8f1b040207e41b387fb1dde21b409386810e8607642cc842b0b763b1c5498de1071237b409040218152009449080891cbe0f6403c8359153a29b478d81c106de2a6410181ff0ae607d414f81451dde2a6c0488a950042012440680248093372c4de87ed0fe61fec18d8ec703560f7c40e804300ba0e0c425894d03761db413f806100c60cd41be80490ad62a42024c0490b760d24548414586ce2a6a012c359153a0dbc536802507be06ac36586c9058e2a644de884b13520d9c54d402586b22a745368a99004a18e431d82ed0da62a42012ca99137a00941ac8a9d14da0dbc4d48367153504c654c89bd06b22a741b780b1057e0082012ca9b06b22a640128091953a29b443d82a50d921b2c425404b952609ec2098144804b3b1c1ec81ff03ea2a5470f8021008606b40d3805d01220df4491893303822a4c2098de100f215cc09880a906ce3bbc14f80891cbe0f6467e8c2b0486141c0398d09187e1b34078814b0b2a0d6454e8a6d1e361434287836f1d5e2a64101820103f226f40e387ed0fe60c6c0d58383144a212c4a68549155206ec0c982a913a609fc66c8cc50642012c3e488950062372c11b80250a2a1e5400f852b084a0e243bd85451c4e25146f48dd304660e84658409183fe07d41ec8021034e01740d680431d8e02a41b38eef053e397c1ac8a9d14da3c6c03c81c106de2a64101857303e6224444987d303aa212c3fd85c508b62a4c0dd86c90eda06ac03080630122372c1d0804883e70d6454e8a6d15321b4c548414590ea07ca024ccfd0a1a30ac121850700e634242878c3f0d9a03c40a585950a2a37845498e1f14da08040fc8573151a32c44ad8621112a08dc3ca8ded0a2e0e2409083a5006e19e409f804882431b347578a990b721a9c2f08e030ef6151471389451bd2374c1198cc513b2274c0794091952a0a7c19b833b101e1234189830901222a3409087b3028902a61ac839f1539006e00f801b151a02a42b2812086b30224043856715350c9e2dd80ab0e8e1d041ac810685c714941af42b7820e0ad627281b0827b139408340218112021c01085671535012616181d705220c9c3dc402180f230ac12186cd0a0e0ed40418c3f01e2052c024876d00c60184000808700422a54044827f03820f641b78eaf1532080c10081f90ae62a6c1b382b50e861cec3a0875d12b6225467e850d0486141c0398d090a1e1b3461f80f10296165411b82570eba2a340548621153a29b40d583df19623bbc78d8e5f0162387c54a85731526104c436845b0fe604f4193833b0586009c6e5803700a21e542e485bb0b72160435383830fe219d46628ec7022238cc224413d9526104c0588335061601741c1813d03ae00dc1208a90856b2a745368a99056a2a7453686390c760bb43698a90856b0b8c5484265951a26fc2698264827b1ee415b82b5052204f4081858e876b2a5410181ff073e07ac54d41c1883a2a6c547836f153215cc3bc8089010e020c1b385670c6629b421e88911126040c093845b0ff6071c22b831b0dc20a7c4ec89d3037606ac3ab80f30eda28942e48063155219340fd892307fe0ed446181c088af212c093443d94da1b4c548442b9526378440a852a884b2a4c6f0881512e1107654d8a9d06da0dac3b643ff8b7e248c2d843d987b21ae454e8a9b06da0dac3b643db8be2194a1ecc3d9010e022454c82db0ace2a6a1ecc087011229b454e856715350b6e16d8a9c87a71e1472543c78c4208ca1d2c5990e7616ba1d0c4df0611019631487d88043019401081a285632464158438f939e))))) (q (q (q (ReplayFast.packedGroup 6 0x46c68342438486131a163c2430a0d07260e484c6846b0b1c54e4111846a044207bc6c50ab102d607b80b485730d2454b424f8536093a0acc16b02b101260248a96855f0abc54c4227844e0ae204cc0a301310bc644382f080db270c531891100d907be35881ee841f143c1074225929e0892107c20f04490e0e0e4850683272a44688844703250dce38b82e286df21ec54b43618816270420d435f8f8a000a1acca99137a152a13cc41704f23b921a6c4fb06fd02d604e80b506e6122a1a4c53b125611ba193cedb1dba260438d8cd719b200640328905151a1a6c190c621151d05660b6865d152105360a6815907d1035e2e580d686371144189c48f06ca11020eec41103b90c2642d80190e062452180c1ff10950be6548877f0bf60ea2009ca8d041603a405087e88023004c008876c85e31b1c45542e18526123c1ee42c794960c3423142a58492126412d427d8e4a2a42133ca8d137e0862132cde1152607cc29588fd0f29093e14f87ca848f292c4e5423d927e2a6208fc11f1531087e5478cc308be071a107c595129d080e4de87a70729009654c882f029e009423a407d80fa132a100ca9912321ec42bd89d10b9606d20ffc88d15310416082805083f30f4c72441f586da1a320f9c5171bc237b2007c00f1535073e1218432838f33344a541c582da1b0c10240bf812e1dfc2b7892b017d070626983da8327347c69a419192ee25f4554416582162a6a0a2c9c5075904ce3f787ca82172a740b58ad303d5036e03e892681930aac6e540bd8efe08f203dc021152d0196381830080b333145478a8d19620f1a029c58b152100fe54c8a310a5900860108a90805b061c0cf4021953615cc0ff820104062a64010803f005a014c044808300ca2a5404381f9069a2a4c03d80370eee2a540a980bd006e2a540a987d100b20f7c4cb8a31069e2a740648287015206ec35240bd87a20d2405e803707be265c518834f153a14e406482870152122c45886330cae1c141fa40bd8cba036c01b8a95037604544d880bc81b70a1c3018755066a03244908849015102f627682850d7a06c203dc7770a760ffc54a815313d6172408387d512661f44472805907be265c5188a3d02420d3c54e80c9050e122c0ea86e30e0a04c2032ca9b1526080c0298a9510fe00840ff875501061ddc016803f040207e42b98539018e04cc016820300a62a5443f802103fe1d5429c80c715262a644cb80ad01661ebc085857303f2080401f808300a62a540a9887916be080c01081ff153221fc4cb8755152600b429c8065119a24cc06380db00f625ec3bb853b07fe17243ea81930dc602f206dca9515321ebc549820303fe265c043820101b612b4245886b0eda180c136885902062a3a032c0c70a761f7c4f5849d07a205d40b1806500f606c2085c283037609f4032876d02162a3a099c107006e02a427689548193031c29c40a981522a3a05eca650ec21bc203dc4ed12a620b2032ca991286047425840539526020c032839f00a5019605e802d03fe080c01081c50a72031c3bb807b153608040fc85730726019439987c90eda090424580370e0a1b7c08a4065805a07fc1018021038a02f42b9877700ca2a3429c80c7153600fc0998a99137a00b40ff82030042071403d8393010e1ddc0328a8d0a72031c29d84bd153608040fa80ad01661eb40a28a990f5a00140b2818702fa11d423f83df01621b5c123848b035a211430180c8828b067c3f9814515321eb44de81c50eee14ec25e85390fe6169c43381910db2152a0c8c191016204740d3884b05da017404f41918aee11fc4ff818d02ea0e420a2ca9d0da60bb430785fb023a1db4547810b08fd04ce1e88107069200dc0438a99040608040ff85a70c1e1db4301826d0e021fec161410b84da104c33283aa819300a431b40bd83fe080c0108a6d0b4d01ee0ff820300422a6449f85a680a72a7410181ff004229c401681c50a72031c3bb803f040215cc0328a8d0b5222c43b982f100f6014a034c3611519014e3bb853b05f1012629d892b02e500b635f87410e8e00fc0108a99040607fc2b98049152a01e4041806910fe0a0c5af8997021602f43d7802d0b0e15fc1f3402d953215cc01f87470e82012454a807901061afc0348283021602f43d781ff040600843608a9310fe1d544cb8b5f0d5a14ec04380890e9a1d3c0fa802d00922a5435f8069050621e454c86c10e82014c05880a104c9014e2b9874700922a5403c80830d7e01a41418203004207fc43f8755152614ec10081f903ea122c06384bb152a2a644de874f0266122c0638a990e8e1d0405e86bf0d821ab43a686f100a62a6c04d8a8f13a60eda029c6550e5606bc02e8a9b05c2014c490837d0b46251c0e7402d8346180c54d826d005a26f454c402d8de2064c23a8713005a056c4c68144805b07043d78b5f05062a4c01688cd0b4612b4435819103322164262402d8f5e14ec18a802d01922a3c2e6806b0289070632a84af0e5606bc02e891905c1064e4ba897b02ea195449987e2826724cc0298a9a80d315cc0ff82031532008401f8747152a020c03c853b0e8201a42b981ff04062a64010803f152a020c03c874100b20f4419381b50a4a1662034c78702161f441ef834f02e602f42d18068826302c405084768243161c2bf83c4817b121405e85c88217) (ReplayFast.packedGroup 6 0x392c191831d11f6116a00fc9450932007c05c8065108105066e58de1152633f42798e491c960c8c18e88fb02a217842a182448033372c6f08a93045a00640a085eb0e062454494885c845b30fc6f0868704590ac63f682b0811b37841d286250119168e46e81b48b3f33f44b382368b3701cc13b459387ca1fcc11a458f82d607aa2c6cdd5076a0ee40488781114502461e3837f09d214f404885da845b30ac116420d84fa12ea0fdc20d05a904a608182f103621e942c18273109624643bf89c509be04a44f18825082a0a3416c83cb03f60c522c5c6c505f108b667e88ed003e130433e822c8b13187c3b2868b02890f4e48483d3003e130433e883a8aff30ac2bf422d8d9a08b2212cc2b084908ee547861f0252212c11d85fb0c7e12da22dc1510bc2116a2c3c9c90772112c34845838206160c0d84585917606d22bfcc3f0d9a01f21f4c021152d08de1f482368af7254436e45738c5a154a2b6c95709f915962b2856c84970a1412545719d7211fc2a7826304921adc11c456f861a19722b6ccc3151e1a1c201885a8ad333f419386a712621596130885a8ac71ed42afc6ef09b91566377855886bf0d7c37745599d5e137675c847f0a9e10ac26e4557873612a42a9c5ed04cd133621584cc8637127418d454f9d8e154227ecec709f9152e2dc85988a6b08fc77185348a930dfc70f853d09d2389c2ed8945098204122a2ce5f09d1150e237835e8a7b38cc1bf8e3d070e13a229ccd111a362a4441d89b70865087e163821e89eb2a745258828872b2a6c76383bd09e9019e3778ee71d723b3c1ca80668a6f177475c8ecf1dd208fc12d823908423b8c24f895d068114d62108239054910360ef840c8013292400445319126224442585d88a030d7454c85f1146620aa053c5471c4e15344a282630982029c12d81050a0114b63cc8a9c8a1b098c286450790be3bbc2834521856600d227ec55109f909e613c800a8a3723b4277451992ea070a0e3c1c70485145e77784fe8a1f143c18245119dce1082287c7710f062aa2285ca991282142a25fc905020a1f020e4ceaf0c2905260a484be813302640da41999c6612b42ed87b504ea389c0e4415d833205720e4ceaf1c662a5c7638e3d070e1ed442f8551039210ae7638a9b1dce3ba476d8edd0c463b3c1e1842a865338cc19444fb8a82228412a84fa89eb153427a450d899a096a282c541114213a20e3c67f038d0726108850481e3072433f80f08a0f084477385058a0a092226ec26309b9141627f816e8a03175c11c432986fe38f42a3832909f715343da84f584c6217c12d8ee7099913c62ed84e98a8e1ed42a6885f04c63b9c26ec249099b13fc11c449f89ea3b9212fc25f0a9d11fe12f8ed4872b1c842a743879c8639621bfce410a850ca67208e5885df0e542884277872a143a131cf1b0a0108fe78d850484733c6c17742119e3a14020edcf1d0a0905be78e82ee81ef017411c400b84ee08440ed8ccd039e1c246828863129e21444848e411cae1ed43908ed31a3620ec6e98de9128a389c71e8e53070e3ae47678ee908420dfc005850f0a2a0eb41c4853f0a8e15441c580f706523d1a07bc23f0936098a05fc767093d025623f8a948127024c04a80be8147028c07b40b582de02d208dc349023512b62568a928693090c1a44145828a2a32078c0f11295132e1c485408993029c4a244a987361a7425444619146389a148c1370522031c1598684883f029c08243dd9522344422383dc817717ac381841e809f2a6c05d804f074d0f1e23083c6898f0aa42398aa888df34a413e8d26803f007c00e846e814f029c05587fc817302cc05c87fc8983005400b846e896b2a7435c84b4883f20440a840d19b96228c20f83c6819703440658818897b0e6c37743ab81a20eaa170cedb1dba188c341800281cb039417044b594da0b6a259c1bb0c0512c6022827a87f717541fd44af9db63b74154897f0c990de614d837887f70fec0da44a989520e6a256c95f07a511a66e9846889531a7c0fc4469876a11a224fc5f10969115e03d8d3c8707330c5478383093e115a23bc38308ed128e1b78a2288ef330c5478c3f18561b3424f8476885710ac75c43d392121a641e944a199fa10ca24ec46b08ca2a9a24cc781114512360c98cfd0b29122607d85348757032c40f43a795360e9c58983aa88ff246436d4477987e122422b44739db625fc76e42e187de0b82237c81515250ee623083b8843f090c10f8cb08707330c1c1446987a611866f08de8858b075c58382c488bb2a54443898888b70d844764457926a199c1a44449916618d2121c24312961c243fa81ce887b1a0c215443392ce0e941f4442b870e000c7294425987e1b3424f441d853e1fbc421441b926219fc1c94417939e17d2205c92b006905f60bc817d103d0fd625788f711e606d21f4cd1112610f7668d89dc839307244a587090fea25ca1c1c383199a1c2410f8cb112e50f661ec8a9486430d2449a8cb108be0c8465743d98f62290442685a4841f14341074225872a0e842878193044903c61c180f087a738143bd43c79c0a21921dcce050a790ede701886483e71e7c0f943b58f3e37ba1d6c79503e508de6998236874b34cc485421184223422005c211001501ce0398d08874301cc685439580e6002a08dc11b09910e4e08d84ca8693)) (q (ReplayFast.packedGroup 6 0x107419b830d01ee1db419e8247035209b40bd81e3004d0096093833f0c2228444e983a9048e19c432881070b6a00944bd8830809f2a543d8891906de28c4357845d024a00fc15f80d70b9606343f687f3109606d404180e3023a034c26d80cb01ba12e44c784a30aba2a5c46388cb06c5001654c893f137a01a4105883702862a4c0278069010e2a6c6888a9112a21d4c232846b152e0bac4b482b30aba082c41b815b1cbe2a6449f89bd1a7a0014547821b03ea05743b686031dde00040ab885506ba0df43fc8279152e14ec06687351c662a644de81b50bca04dc0cf4143952a1ec448c836f14621abc092803f0c1206340da83d10196093a027ca93153201a40ad8a9b1a222a444a8875308ca11ac39a8e33152e0bac4b482b3041620dc72f893f137a0014547821b03ea05743b68eef000209b40ab835d04f230ac1638cfd0b36372c69e888500e6027c431894f075a2a3c3108cc5084a10cc6e983b507723abc2098ec70d9a25a4159855d187e2a644de820b015a0e6c09b853f0b42206c2a38cb109c60d8402788a301a224a42ed87b510be3b1c2a88eaf0d9a30fc6e58a9919fa30ac6f081cb1c7a1bbc21584fd1d7210c41228ecf04c2050a13cc5f31402172a0a1c6a71dc504de61582c719fa166c6e5888500e6027c431894f075a2a3c3108cc5084a10cc6e983b507723abc366854308263b1c68d853b15321fcc04681cb061a0f1c71e828106fe0e1c2a387b510be15442158431097e050c0188136815b02b40658106800b082c41b8951152e2a4429d87530e6a25a4159855d127e26f44d88005015e17cc4f885f914020b9c01240058206254454b8a91041620dc2c582ed0ea60bac22889690566157449f89bd08720df413c89510ea625a4159855d02062a5c548820b106e162c176843906fa26c429d846505d6114414f87ed1096107419b830d0e72043419e824701ee031c0da81a90dba001402a863704da009a13cc2790ea6119423582eb08a2082c14d866b066e0cd41e6805503521f1c18180a108b509e60938a1113f20ea406386dd052e055c19a835d0606069a013c401004d093e4b4855d0566172454b4217815602b4066810706fa0eac27288550f4e12cc0d841cb9b962a647138e291c3e08b41a18cb0834f20f40d3415d85360cdc1e6837882b70e7c54b409f8d9a30fc6158d0501e211da02cccb1069233f429c805880eb24ac2db40698926157454d809f151a2a6403a875d00d20d3203ac09f1b9630ac1638cfd0b3601cc65782430b2a145454c8a8d139e137c69e894f075a09e454a8e1d12320dec1c48de11cbe2a5c719843f0a7e093c04f8a8d153209e454a8a93153601d414f891909be2a5c03487650ed6273c3d888190fe626941b28407133626844c9836903960bdc179876d0376212c28f8597042e0f142e188e70bda2a4423d815b02b9072e54b87b1139e0a5421a899703962a4439a85cb08ea179c29d815b07920654141842701a9093e7778083187e1b341b484991ba637a40cc801f049e187c662434d83d62a5213cca9b013e07aa0fcc39b10e207e2127ccaf151a007c4a28cc50d121ff2034ca8d09be273c15889190b22236c48c87b1151a273c26f859100d2147c2f389e2813f124c03d8a99151a027c54a8949085d05166578cfd0726020c61f4129861a0bb4086409f952634f413c8a971c66020c094839f1cbe2a645468a910686387c3668eaf1536344417584510aba021c044856708820d345488a970a7624fc54689cf09be1dfc28981030c3e0bb4344824f075219d432d867307e205142da8581013d0d366628ec7003104a61cf8e5f1a2204a4548434380ea2524178884a84f309e4549430999fa32bc688839315222a34184884084f338cc54b8d1115220bac2798e5f010611443668d3d1d5e2a642ae808701120dc420b84411c3e2a6c1a18cc51d8e00620a0c037020d00666e58c2b058e33f42cd8073195e090c2ca8515129e0eb461f80bb1ba60ed41dc846906fe151c1c9811b151a2a646f0808d0032389c27584ef028217741c38ebb09f21ed423f8ee9093e153c210838b04920d3476d8edd064e188c1e083c3130226d4494800304f10d0e5488a970a76292c14d82eb15322a344e784df0efe144c081861f05da1a24127866f10aa2a4454b853b14962a34289877f139e137c2ae89b10206080c30f82ed03620c34344809f021a0d0c0da8375072d13ce1cf8a96882f2a3449f89cf09be0dbc3d8891914620ac4178847909e6278c2f3841701ba11ea217ca9500ea1ec448c8a3108ba212a094cec7185632bc6618c3f151a2a3c22f86cd046633f41218d05058e01cc2ca81cf0b3e372c6e983b506c20344451822d1c5238f41c3859b0a2a0eb41dc837f0f6a09d454c851315263bbc0948a951c3e13ac0a085dd0ad9093e54b853b085e1cd4081893f0efe2844186824f040621541be855d0609150e6158c3f084a106a279c2c905e22a4224ccc2b0931091e1238a908993176c20f44998d9a02ea1cac4870729081e00a8017009507ee10381fa88b7055c3b6428b952609b414581d6883f126c53585448647162c54840bb99fa32bc1218d05151a046c12880ba806700cc30040bb90761b5467e84331076098405d431d8982107a10ec7cd071905462ad821c8123024426485488173372c6f08a931c92) (q (ReplayFast.packedGroup 6 0x4ca06bc7b509b9032e0028a9d153224fc0028a9d152e2a443598a4b153228cc23688931122032c068c11d1521032e5498a991522001454e86b3146626f449f8a97149614ec0558a9b1cbe3abc0028a9d15322a3c49f8d3d1b962a442238c2b058e34441778885198a071c1d08193129e0eb43598a9709ea387c1c48a330a5a224c06b862101fa06ac24d8083187e1b3421283210eb2034401585471ba6001c52580cb01ce15740748e3301b102ae54880ab015e1c540a4857881fb03f407080ac81a30b1c5478cc5038e0e840c9894f1b96374c1da8d11152211a40688e1f13760c6465841259d5e2a64714804f1c7a1ed426e86ef0c9e015a08ec1030de5042e54c8a33151a035c3b382cb0a3a15544d740f7953a28cc29688910de503b654c89bd0b3a274418f81b5109617a42bb40919bd20242074c5230b72173c405859881cf2a644de8807060103663fe8a8f08262a7454c8a330a5a1f4c043855d1126035c07080830a761e6c70f89bd1cbe3abc0168de1042e37a4159894503b2389c001804f1c7a158a065ce5f1d5e001454e8a910f36387c69e8dcb088e30ac1638d1105de22145478cc5038e0e840c98a99146614b444980d70c4203840418425126a0f741d683890eb211a401585471ba6292c3598e330196148c2dc85cf05661bd410240cb952214ec0028a9d153228cc296889301ae1e6c70f88910d6634447578dcb0ffa37846f489451c4e013c71e87b509ba1bbc02b8e4b11da22fc3668c3f153234f461589bb19621d9c2f882cb059202fc1fd80d90416202202ec20307e5001603d8004804b2a3454c87e7139e0d52002c005019601745058025141e2a4427b80d6805f05f4017839081af2a3454c82af0f4e035a071c17902c60e42069c7ad0c82067a012c083152e2a644de805d0196299c0028177152228145088a0f09ee14ec01280e101ce2a3c2528103033a1bcc42580e2804b2a6c02e84950196284454c8a9701d22a440028a0f09ee26f45028a0b13f2009410a82050aba0acc12385cf0da20d642bb882f15261e9c08380d305690096002805d0196283c54884f701ee15740128a99137a282c42580d315250096076805d092a032c5088a99152e03a40028a910aba283c27b853b004a0bac4de8a0b13f22a4c043802d042e0acc4b440f780ba12540658a1115322a5c0748005141e2a4427b89bd141627e42ae859d0cb206d432f87ad060103b6291854a805b2a642bc81b50f5a00b2074c96b0be5038e3d38223033d037676d8edd0c461c1c4a240cb95362a6402e8495000a07ac1ec8a96818b110c2328312801b02c4006405d80ba2a4a012ca950a520092034c083013d0176002805d00d22a4454b8a990d660a22034ca99000a2a5c0b283d880bb001402e8069152e2a442c5835714961acc08182ed0a122a62034c05d152e0e7c54c805d000a2a5c1ab8a9114961acc49f8a331446224406b8005151e2a541758a9100d2123c14d805d152e0d5c359893f149628cc5118891018a03ec19b820901962a6a06bca8d059202b2065c0fb05360bac24783650cd20f8c1f6849d0626110c2068aa6818b07540f2405d80ba2a52034ca971532032c49f89bd00d221b454d800506ae212c06940699536157400280cb152201a4519893f0ebe224444981cd05922a3454780fd137a034c17680c510960014519893f15221d7c17684d5151e020c29d8a4b0d6605dc4de80d705661f7411385f3020e172438c89330b9a195206bc49312d1034e0dd81ff0eda0d740ab40cb9536124c0f58a94815b0e3c54640959252146a034c021152d017624981eb15350016249800480af13bc151404f8cf60e1a015ce3306fd00a648c87b1137a171c1fe819e800b0fa4002402784fa184a012ca9506de0252002c069153226f4002802501d2237c54d81eb052a2a541ef87b1123200a42e5802700562a5a014cd3d00d200940708005153607ac07488df01de2a5c54a891915321ec414a83df005200ac0134029952a10fc67e8c2b043e34146888d1b058e166c6e5888500e616544a783ad1c3a0e2454c87b1052a0f7c7778a9319862a3c4de84751bc221441e9854100521fbc0418e5f084a15fc29c808d033100ae43e898880532a5448c87b1137a171c4118285030e1c741f3402580d22a640128a9b0052254454b8a9512321ec44b482b3041626f4548853b009e009c43e851f07760f7c4cb834f05e6237c2bd80a1018e00aa027c20b12a22a5c548853b12d20acc02782f311be15ec05080c70b960f7c1c2802a809f265c2e5402992a22a5c54a89190f6225a4159855d041620dc4de80ad00522a54142820b05ee237c43084a70142149a014c997049621f401381a115222a5c54a828512321ec44de820b132e1d5441e818f08ea092c1f3887d00ba14940d781b5030e05d41bb88230fc6137c14f884b06fa00a40bd8306805708340d64027923225044a181b1109600aa012c00502162a6a002ca99137a01a449f800501c2039c547804f00d2001407488df01c22a4c54780ed01ce03bc54d815b153224fc4de80830206009422880ef041600043d383990ec627e402b81a6804b2a44012877f061a17cc54b4025952e2a44081858b07e606c40dc875308ca040c548858b05da14ec525877f08a224fc4de830513620df401282ed152214ec14f87ed1096) (ReplayFast.packedGroup 6 0x5a43018af103ee02241b380230eda076401c827f0c8a018408b835d03661e7402d8921034a011c1874095810600140b5805d0936397c6628d11152234f4719809480bb2a6c002816d152205ac54e8a990512387c6e58d3d18560b1c67e8073151e33140e38595129e34446828d1b01061b342128c3f0836166c44283ad07122a4454e82891d5e292c49f84631d8e387c6e583a508d22a740038e5f1c660172048c37f012213a421f85da814f37847198a9710b6023471380a681bb392c02880031186278401c40d7952a21ec518824a80330d140384005800a008454b4005952e0064002839f1539032e5b4843681730ba414c401980322a42053ce3d1d5e049403488ed063a1bba00cc0830031021654e893f0171017670f80531c4e37845498dcb1ba6029c6f480dc80a738f4017c02b009e151c3da885f0aa210ac286401f952a28c422640199d8e372c06580531a7a32bc6158c3f0932374c00f82c719fa01cc1218595129e0ed42cd8885075a0ee4366811b152e14ec0028a9d1496397c54c8a8d139e137c06b8e1f08d200ac00c85130efe040c2c4861f05da1a24719808514ce268452f805d005e037c3d3819f03f2176c3da82750a9a3b1c72f8d3d185634440a2808d1c4e38f437789571dce08fc152823908423b8c7678eb91d5d037e3bf83f301a61062042ca9d0a260bb430f893f09be115411a8a2504061fb432487ff13b2193200cc0cb1532014c5468005152e34f472f86cd003e125c04280d71c3e33147198ec715362a4c75780191a21025654c8a8d01ae387c04286cd1d8e2a6c54980191d5d023e3f9838c803f2a4c71980cb1532001454e893f00a634f46578c3f09322a5c72f8a8d011e126c00f80b91989007e6f08c2b0d9a372c6e98de9003e3b1c1638cfd00e6090c2ca894f1532035c70f84691dde0ed42cd8885075a0ee4757809505c2029a047cec71c66378406580531a7a32bc6158c3f0932372c1638cfd00e6090c2ca894f000a2a645468a9701ae387c2348a9d1dde374c1da859b110a0eb41dc853b1cbe137c0478cc50a261dfc081858905da058c5338a5f00ba024475740b98a2614c40b1408f9bc237a43668c2b003e2a64042802b1bc23bbc3668cfd18563abc04785470172049206bc9cf09be2a7448c887b14621ec4158834b0add034e09481b080bb131c257805d07fd025654c802b1d8e2a6c77786cd153a372c6158eaf0686151c70f8e27009e13ec3da8edb1dba0c9c311885f078621042a8892911da098c27784cd04b5023e54c802b1d8e2a6c77786cd153a372c6158eaf0686151c70f8e27009e14143da8edb1dba0c9c31185590786210404a4085953a2a54217887b14621b1432e4053800a2a74029839f152d01a60278e3d01ad014e5498a9b0196082c54c80050aba2a5c02980ef092e18d43db82b301a634f46e58c2b058e032c67e859b110a01cc029849700d2218c4a783ad15360a6c07783670cd20fb410587b70d9a30fc0448eaf0c6a101c54b8ec71cbe2a640028a8f198a188446a822901be10945488d110eda128420d826d1ba60ed41dc8029152a387c13f846902ba0cdc0158135077a151c42d854d1146389c02787b510be3b9c11f82a5047210847718ecf1d72015c4b18cb1022e1f1c042808f075d034e4d8836702062a7449f89bd152204cc2c58a4b0a762a5417680d31522292c10580010fda0fdc3b687bd01d6028406380e90f8d034e18681b1046a17cc08689a101a606d2074c0270975027e6e583a51ba600ac2a38165028500a654e887b0f6204743f9802880a7020c75781371c3e34f46e58c2b058e032c67e859b110a01cc04f8863129e0eb41c48eef152e15747638e5f1532001454e8a911a22346c07481030b161dfc1768de1136221441e9802b0a8e058c24d8149153a2a44081858b05da058c24d8eaf1d8e397c69e8e3300562a443bf89b102062a742c582ed1dde014c3f6884b061a17cc086839b02b5014e7198a910a761dfc1ff89b11bc2040c54e858b05da292c4de8eef1b96049c0698a6714be1cbc41d80910c461a9c26381070ce6014a0a4ccc30afe10941d281431ba60592074c0cb19fa027c6888d1b15223abc09b8e1f1a7a372c61582c70b3622140398863129e0eb41c486cd153200147778a971d8e2a6c72f820b151e331407085430c6a0e94114821b08d200ac2a381490936121c6f0808d1c4e013c0748328829304dc70f8dcb1a7a30ac16380cb19fa01cc04f8863129e344468d86cd198a2a3c2a183a508d2374c54b8eaf0b3622141d6838915323bbc7638e5f000a0524719814e82cb05241cd4163937a2a7449f81270fda164a0adc6a709e1053e70f83a508d200ac2a38ec71536378404680911c4e3b6c76e804f1c7a0f0c00187b50ab10526237862310b6118429e41439bc2023471388a10a0a1ed448285690ab2130428d41379532001454e87b1152e21ec01487f3023a2a42099c103153a28c43d8887b08f226f4548858b149614ec178877f0ade160c4d887bd036a17e44f884bb029e1aea08eca9d10f628c43d8856f0fda00a649f8a3108f200fc304802881d31ed476d8edd077a217c38d898105be15444da826310b6096c476823909de10ac27f40a79c3e374c2348de90056029c194409190a2387c6e984690121032e0658005153a0e7c54b40d994d6)))) (q (q (ReplayFast.packedGroup 6 0x30ac61f86cd01520b1c1d08d3d015633f4107852b071216544a78d05151e33142128047095a2a6454b8ec7009a0c243478e270062397c7198e3d005e387c61580ab187e1b340548cfd1a0a2a3c69e8cc5084a011c02683090d1e389c0028a93152a00c47198e3d1bc20b1c1d08595129e12b4027844b041e14ac1c4802b1cbe1ed413a8caf151a344402e8a97153a2a4454d841315323b1c0918eaf015a217c0038551085608fc3e782a5059e08e4210800507c22a7454b8a4b1532015c36386c51c662a4c54d8a8f082624fc14686cd10960aac05f82730c4e15d41be821d061902fe6628a8f153233f40028a93051a112c6f08a971d8e30ac00a80710a6e12fc1a3834509d61c0c41a8502805f3bbc0178eae80632a5c1cf8a9c802f0aa4311850e802b2a4c00a80170062200a026c0ab19fa344402e8a97153a387c6f08d3d18560b1c61f86cd01520e842ca894f1a0a2a3c6628425008e12b45498a9b000a112c107852b07122a640268eef1d5e0e7c056ca931c66397c015828d1c3e34f47638a9b00a6151c713868f10b6349c694846f0daa1f1413081e30956012c0018347068a176c3da839509d102ae5488a97153a292c1508a98815303c410f40a781c2082c224812b126d028e0fd844881230a3c227407f99fa30fc29c849880b734f476d8edd130226d442d8d1100b9013614983ef004500f654782c7198a071c1908d3d0eb100ce3158792805b1ed413a85711d5d00160028a9280532a345478621198a32c469e84d6804b097c29a4005800a05ac548802500521e6c54b4025804a07f40024025804a008454b4025800a05ac54e8029153224fc519802d151a137c3b385f1004a042a016ca9d153200a454b802d02060d5c07b8a90805b0014016829d052e1802016ca8f0c42016c54b80e10aba387c69e8dcb18560b1c5478cc5038e0e8413b88850106109449a8863129e0eb41c480290eb211a40158a9d153228cc019893f000a05b44de8a91149614ec055852d0fa6374c688835705b6299c72f8eef00fe2154073803d03ee0df4048802d016614bc54d804d018e00dc05440919c6614ec54e83571cbe3abc54c8dcb042e1dc46f084af1d8e024203fceaf0a8e00a454e8a9914660d5c49f865901da0e6c3b38cb10d0e228c713804f0f6a157c7198e3c80b700a454c800502da016c54b4033806605ac0024033953200cc54b8029000a05b402dca9d14d60b6a019c033151e2a74002802902da2a5c4de8a910efe28cc1ab82f9048e1b64330809701a100ce0148033096a2a5a019ca9b152e0a6c0518eaf153a125c11e86211c3e34f46e58005005206146938c2b058e34441778885010630fc36680f1074212344a783ad0712059c5488e5f14662a540b682db1496056429d800700b6268c6628425126a346c3ac84690056151c05380fd081e02fc03f814706ba0a4405c8032814f32c420280a6814700a40568a9d146600140b6893f134606ac54b409f84e601c204ac0610ac9023649f80d8805300a454b4061985630fc366839280bb331454786cd0a85011e2508621017500a61f48a99000a05b40b58a9d1522292c014888b008d015e54e80cb08c500a65498083153226f4002816b153a24fc0b381690c0600a45488a4b1a2230ac1638cfd0b36372c69e888500e605b461f86cd0efe040c29d858b1bc217cc21682ed02b2118c518849b14ce2a5470f80571986087c03e8383084a165468d894f074a0eb4428858708d2016c777855d1d8e2a443bf8e5f1a2226c404f8eae80b7126c0818a910b160bb43bf85f30a762a6c52589a10aba19bc20380890eda09fc000826d0172215406982cd0792096202bc53b0efe19cc33a865b0aba16d408380f310d21462014c00502d62a745488a4b153205b4014888b008f2a74535893f08c500a6549800502d62a7454c805b1a7a30ac1638cfd00e62a3c66281c70b2a253c0028d111a0a346c0b58a9d00ba126c04186cd084a30fc20d83a51b96374c1da808d078e015c43d8e1f1c4e013c2cd8885075a0ee40158e5f0f6a09d40148eef008e2a6202dca9510f628c40ac4057800a056469e8c2b058e33f40398a8f198a071c2ca894f000a34446828d1b02d62a7402e849b01061b342128c3f08360e946e58dd3076a02341e38a991462387c713804f0b3622141d683b90056397c3da827500523bbc023ceaf011a389c71980a700d238f4237835e80532a6c61582c719fa166c6e58d3d110a01cc5478cc5038e16544a783ad000a34446828d1b02d62a7402e849b01061b342128c3f08360e946e983b50772023404a86211346268472f8a911532072c0238a9d1126001c1d28dcb1ba60ed404683c7005200ac757854700ae028c719814e80af2a7400388910052387c7578dcb05da0fcc2688e33014e01a471e846f0979011e2ae80951d5e2a6472f800502d62a440148e1f153a34f4688816702d2180c02e849b01062a3c3108dcb0d9a33f46158cc5084a30fc20d82c7038e341468d808d039626840238cb1045a13bc02b80730b2a253c1d28dd3076a0f1c02787b51d7211fc215859b110a0eb41dc802b0a8e153c11f8249047210840ac8a25137a299c52f8ec71d5e2a3c20780fb0a76397c0fb808906ce1db401c827f0c8a12fc1ae83ab033e1f54110404782b20f7c0b58a9100522a3c20780fb02ce) (q (ReplayFast.packedGroup 6 0x253c10780bb03e60e246f084ad06fe151c2ae8cc5151a299c52f849b152e3b1c4d183670afa1be4058805104ce176c3da885f0aa2010454783b30d52033c4918227027101064828ee7047e092411c8421097e38f4713868f061100ee0588872800f331470f8d3d18560b1c01e8cfd00e630fc36680a90b2a253c1078013017607cc1c48caf151a00ac54e8a6b1c66397c5338a5f09362a5c76380071d5e3784256837f0072210466c83270e0612a426440399c3e0e246f084ad06fe151c347858d1c4e3b6c76e86231c7a10f403440139c3e00f467e8c2b058e01cc69e8c3f0d9a02a41078595129e2a5c01c8265071237843bf802b153a004c4fa89f707be001454a8a6b1c66341429d8a4b09363b1c54d855d011226c4020803300763bbc661842500fe12b41bf8a9d093629ac020820b1c6617cc337839b0f92176c13f80a10f8e3abc3b786a7083d01060b3866f04fe1f2201cc02b153a004c4fa89f707be001454a8a6b1c6634f461582c7007a33f40398c3f0d9a02a42ca894f041e341454b853b1c3e292c24d8ec715362a3c6628621084a12840f983891bc212b41bf8041153a126c547804d1dde022475780e108262a54719833b02ce07dc300827f00720764129804500a20d0426440418aba00ee04480e104160a3431a82b30fba19bc3e4827f01421f1c02181e70095004e2ae8a9700ae1dfc4d8803d000a2a540158a9d00ba2a6c029815900662dac525846d0d8e126c19d820b00c614ec14680870112019c20a8411010a00043b184490eda02843e38055032e08bc118804100260df40b980610609004e15d803b0476004a042ca9d020615ba033c0570efe2a5c54e802b16d6292c029846d0d8e1b1401e8159000a126c54a833b0416018c29d828d00ce0df41a382410c4e0c1401b84ed04e627c40eb81b1032e00040af87c7014a1db2033ca9d00562dac54b8a4b00a611b402b80050efe1b1c362828d020606c454e89bd10960fdc3d382730f7a172c0a082c280c3009c2fc82e680bb2a5c02b8005153600f40298159153a00ac5b58a4b08da1b1c362849b152a0cec1058063051a104c07081c5045204bc08181b100021db405087c7032e0aec0eb837d0f7d015e0028a9b007a2a5c02980331dde2a740158b6b149611b41058a6b1c66397c5338a5f1a7a30ac1638cfd00e630fc36680a90b2a253c1078d050a76387c24d8ec7151e33140708621084a07142ae8d111d5e1284159854303e60ffc1c48de1095a0dfc2a38057196200a4347858d024a0aa421d84e080af2a740158b6b152e292c23686c70d8a212c4de80050416126c54780e1038a0acc54d8eaf0aba104c0198eef0a760a3402e8a8f01c22a6c209800500562a745358e331cbe2a5c29d828d1496126c69e8ec7011e139401b813f00c20df43fc81730d4e1cbc02b40618096081c36a890500ad01760d8866107ee17b43de8305020e016e01b818280af216c2c6405380562a745358a97152a001419d828d0fa6210c045837d00a602f427682ed0b15014e0158a9d14d62a54002833b051a1f4c421837d0936022c5068a97000e38cc72f8d3d18560b1c01e8cfd00e630fc36680a90b2a253c1078d050a76387c5258ec715362a3c662841301c2188421280531d5e128406e81f3071214fc2a38de1095a176c3da841f0ab23b6c76e8e3d0782389c02d868e809b0fbc1b38378807b020c54e8a9706ae28cc359802b16d614b4448805d152e2a741ab8005051a00ac54a833b146614b43e9808b14d6210c1be80571c3e2a546f08005089630ac61f86cd015234f416382250a560e241d08193129e00ac54e8a6b06760a3454b8a330a5a1f4c421837d0116126c71980071cbe2dac29d86b314962a6c5478cc508260384212803d095a0dfc02980dd0bb61ed413a85591c7a389c34780290a02038410582cb009a18d415987dd019a175202eca8d0ece17c44eb80fe80af03dc27680bc80a72a3c209813f0a420762026c18b03120c2a015c02b15322a5c54e887b0f422a42019c28d092e0fbc1b3866a805f2a343b380328057020c0028a93009a38cc72f802f1c3e112c6f08c2b187e1b3405482c7074234f40558cfd041e14ac1c48595129e341454c8a971d8e2a44688802b1dde014c0158a91005e2a640428a9680a72a34658885300c201fc2568053015a3aba029c0950d1e389c0298eae805700bc548877f152e2a740028a93152a01347198e5f1c3e112c6f08c2b187e1b3405482c7074234f40558cfd041e14ac1c48595129e2a6449f828d06763b1c54d805d151a02ec30f84ad0056019c70f80051526112c6f08c2b187e1b3405482c7074234f40558cfd041e14ac1c48595129e2a7454d804d152e017405d84ad1a2205145468407005e2a641468eaf015a001c3e782cf153a2a4452580570d8e14ec3bf858b127e0014081884b055608d432480d507ee19e4462831480cf330c184868f1c4e013c71e87b504ea02e41be89231266210c2ae87d3136211547578a251456217c19982670bda25641cd8edd00cd02e654689bf0c3e2a4429d877f153a292c2c5893f062a139c27682ed046a189c0b9847102c20bfc192867104ce04241a9405d892e0d9c048404d953a0e7c54b4049951a187c2ad892b1116292c3bf8049136201d42b981188063094c05c402f9c3e0014549844b1bc2) (ReplayFast.packedGroup 6 0x76a028cee70a2d013e6ea83b4809b3bbc22c40479dde0842022c34910c5005e2398016807300e429c40438072011a020c059151900fe2a1857e806729a401940099266002201ec2c5152500e60548320801b0004285800d0ed900ce4ec8466806333f436686d501b500b62b08a9510ee243454687670a52290401789bf005a1f441eb81d111c206c42d68098805b2a5452086ea80570d9403540298b0a2a52013ca8f0c3e1dfc3a24025952a2904440845280470dbc49f8a3114da1c3a00fca95050a29043e88121062d000e0018021152d005635987150455000e0018a92802712b46f0400790f628c43e889bf12321ec44a484df0c12007c06b820108ba212c4dc88e70eca0882001ca91153215740418d3d18560b1c0018a970f3633f403980151962090c2ca894f041e001454d8007153a28c4525887b0bde05b454680331dde004c36386c51cbe10fc225802b093630fc42986cd1bc2099402c895f1392006c66180231c3a1f4425685411c66176c01686ef1c7a389c34787b108f21a5c420402382da1dfc29d83ff1362082c3638a6714be0014146887b14960cec04480230a76082c5b58a31133e261c0e686190f521ef441e87c7004e0b8c34a82e68047008c421837d0f2e16c418288e70b7a17e4299873f096d008e17d82fd02e209fa00dca8d0efe082c1468413014e0384000826d040a06c409784ed04820b0a00ac55d0106008c0098a970c3e2a740018a31149621ec2f7802b14ce297c54d80150efe26c429d83ff0d8e1b14518887b14961054203874507f20a141c88161036213b4262810705ca0ccc0ba86e707e9005654b8003000a2a745188a4b10f617bc36286c700261dfc4d8828d002a2a74425801a8047020c2ae8a9d15362a5c001887b1462292c2f780130efe104c002828d002a26c40018a97153a28c4525887b0bde1b1436380131096006e4df83bf036219b430c85ed12f1004e61582c700062a5c3cd8cfd00e62a745188a4b10f617bc0b68005000e0a3472f843f089600ac24d8d3d15362a3c66281c71a0a083c2ca894f00262a34658801b0106082c07086210066073c61f8029040a12846888eef0d9a14ec6ea82b30aba07cc1da83b91bc21a3c1db85411c66176c3da82750ab225b4281846f0daa0c141be804a803b33f45478c2b058e33140e38d05187e109402340138aba2a5c0018a9d1462292c43d85ef0d8e1b144258a97000600145478a9d00560a3452f8a670a762a6c2098b6b149626fc518887b000a00fc134819505b2004a00ac0af01661b3c171861703061b940a040138c82035421387650401001e54e8a6b0055000e54c80831c3e34f461582c7007a33f40398c3f0d9a02a42ca894f041e004c05d81f30712001454a802b153a29ac7198a97000e3784256837f151a187c22f85130efe32bc72f8a6714be14ec19d828d1496126c2ae808701120ffc4d8800b00062a7454b8005051a0cec0158a6b151a144c2ae800b0efe26c429d83ff0112021c30f89bf1c662dac5338a5f1496126c7638a9b1d5e0054546861f0efe14ec1be8241060a198c2a940158f92081c174827f020a241407c86010bb6107c77783670afa1be4058804b04ce06f4199862d01c6066a001ccc306c21a3c713804f1c7a1ed413a80150ab23bbc4c88745060a25bc0158a9d093629ac72f8a9714be299c546861f002a156454a82e904fe1804546861f00562a745358e5f14ce297c54b8ec715363bbc3e7899102021be43a280031d5e1bbc42f8eb908563b3c0128589098d00562ab8a8c80171dfc3e982ed108613b41204007800e331469e8c2b058e00f467e8073187e1b340548595129e083c00980bb03e632bc546802b153a29ac7198e5f14ce297c54b853b1496126c7638eaf0016289400e837d0c4e11c40b9827300462a545478a9b1d5e104c0028e33051a387c018801500821db2011ceef0072010c420401d985634f461f86cd01760b1c67e8073015216544a78e1f152a2a3c54d8eaf0112104c662820f03e600140158a9d14d638cc72f828d09362a5c76387c9040e0ba413f80411dde00e4184400b952e2a740158005152a29ac0098a8d151e001c01e8a9b1d5e331469e8c2b058e33f40398c3f0d9a02a42ca894f041e02ec0f98e331cbe2dac525849b1d8e11b40ac800b06fa0d1c1a2832b0c4e09cc00e86cd187e30ac184401d80723bbc00e8a95000a0cec146849b1dde1f3c01889a101f6008c3b6838d11aa0f3c37c80370226200a00ec031061a1db40af803b0af9002e0038a97007a056454e802b16d6292c2368013000a2a545358e33151a2a3c54d8089082633144df8e5f051a112c24d87c905d209fc005809715362a3c54e86c70d8a3abc6628d3d18560b1c67e8073187e1b340548595129e083c05d81f30056126c54b8ec7061200e4777857d01621982005c08701f22a740158b6b152e292c23686c702b22a342b782c9153600141038de11d5e157469e8c2b058e33f40398c3f0d9a02a42ca894f041e02ec0f98a8d137e32bc0158a9d14d6397c5b58e1f09362a5c7638d1106121a3c01c8e271dde1f3c71e89a1004615f437c838d099e02c402580510f9a245425f8577003a0324032800a80870ec4477826e80832a6c54780c1010e03e4044860100562a745358e5f1a7a30ac1638cfd00e630fc36680a90b2a))) (q (ReplayFast.packedGroup 6 0x2a5400b861f01062a5c3bf8003136200b417b8031148207bc3b383730fa218b41ed84d30de60f5c3d480388063010469e80331cbe020c54a8a97005a38cc00b877f1362003c6f0843f1c3a019c0028a93089630ac16386cd187e02a41d08ec719fa1654107894f0a560b440188a95000605ac04182f305ea1dfc29d83ff137e0014549828d153606f42db87f70ff20b8c3288933123a1c9c394871f006e02243b6833315520aec2b389d305ae0b6413d81c3016e1be404e881703e2074c21181ac80631a9c0238a95152e10fc0418003005a38cc70e80171bc20014549844b008234f461582c70d9a30fc05483a119fa083c29582d10b2a253c0b580331cbe0bdc17982f50efe26c4146853b00ce3b1c54d876311be25442bd86f903ea34442e8807d074a013c42d803108de1cbc13d82850fa20f7c261834f07460352023c0bb095a176c3da82750a9a011c124816f00a2217c757404180422a5a01cc491058100ce198802d8106005c3bf8a971362003c4df8a950c3e37840028a93087e3874033844b00062a6c0098e5f004a1a9c0198017152e019c54a800f00062a6c0b5829507be00b2019c16b052a3abc71983df0fa218b439781b50bda142c01c8d3d006607bc3b381c10de500e62f689bf02a61d7441f88130ca500ce61582c701061b3461f80a9074233f42ca8ec7041e253c29582d10a8e1534023824902de014442f87b50bb612b441d85d11a2100b643e89bf02061ec41ea8282804b001414687f70ff20172009c0830efe26c429d83ff137e2a5430f806700062a6c486887700ea0974049803302d616f414a801307be01b43e88861032218b42fc85ed090208641ce807313a6009a007c55d0006003c17b85a508ae33f40418a95152e38cc0128e5f002e1dfc4d88c2b058e1b3461f80a9074232c402282511bc210fc70e8067000a2a4c2258ec7129e01041078265095a0b442ed804f0f6a00b413a854d008e09240b7805110be3aba007c00f0b4a020c00b877f152e26c45498067152a00141468025001e00a43538e5f18560b1c3668c3f01520e84658804504a22a346f0843f1c3a09dc7638cfd00ca095c1328eaf1c660b442a3854d008e09240b7805110be1ed42ed84ad08ae00e2014ca95015e02cc3fc802900bb246c19a4013952a054c1eb829507be218441f81b10e161ea447386e30b95003e0128083002e1dfc54b89b1000a2a4c54a828d0a76019c0018a9b16be21f443c816b052a0f7c00786f3036e13b4120884f010e1ebc2b381070baa0182007c0671536000c0418a95152e3abc5468a93002e00140128e331cbe1dfc4d88c2b058e1b3461f80a9074232c40228251087e387413b8ec719fa017414181bb00c600dc00787f90d4e019412b826505a2151c2a68047049205bc028885f0f6a176c00984570071003e146833505761db4153800e80c72a5454b805d050606ec67e80031536020c5498067002e001414680251c66397c61582c70d9a30fc05483a1196201141288a8d1bc210fc3bf8e1d089609dc76382410ca20cd403284570eda095c132804104da003c16882a7009e3444038809480c317e4087405d8206005a016c005051a020c3668c3f153630ac19386a7120a21043fc82071985009604180170efe2a5c4d88a95121a21dc03a8093010200947198331152a2a5c21f8e1d18560b1c04186cd187e02a41d08cb1008a09dc00b8a8d19fa019412b826505a2000c0b5887704a2378403380051526112c7638a9b052a3abc1ef87d100d21a5c69e8041095a176c12a854d008e09240b7805110be09c471e8925125a21040a8807f1985009654a81ef004a1bca00bca990aba005c72f80851a7a38cc54b8061151a26fc54a8067152600b4520805c805b2a5421f8e1d000a112c016405d86e600bc3b385f103de142c02e402d98560b1c04186cd187e02a41d08caf008a253c13b825704ca0b446f08cc51d8e0074184804e802f000c54d80171626120a00bc0830d9a021469e8a9700c200b400e80631202298c47f855b000605ac6628067000a2a4c2258ec7185637841988eaf152a10fc7198e1d058e30fc05483a1195e011413b894f04ae07cc16884ad0bb6095429d87550612055449688e3124a005c71e854d04e2141a042c021152d01860028a93152e0a3429d8a9b151e104c033800303ea084c03d88a902d60acc114821b12a2078416a855d0eda09b41e580350079013e02789090bb61ed413a892d124a38f4377806080ff29c4039c0e10ab614ec5498a9b0826019c001800503ea084c0b58951115208240f482b304521db416a840b051501664928d1100b101864ab8551008e01841244063953201fc03d8d3d152601cc0028e33152e397c2258de107b230ac16380830d9a30fc05483a1195e011413b894f04ae2a5421f8cc51c3a3b1c00e81f305a212b42ed87b504ea018c3778e3d124a24b4184407f952e00145478a93011203841468a9b0826019c00181f5042605ac1438295088a01ec45488d50aba1db4159822905aa09b4166828b006e0902039ca95121a156c54b87ef06b501a643b892b121a156c1888153055a20fc1e840678926000a032c251023608dc20189dc80c7255c2a8804704b601860b781c900a900e667e8039017501761eb80fe80b304441b08dd503d9015e774838a80ab3ba428b40539dce) (q (ReplayFast.packedGroup 6 0x157403d876d01f207d4060809b151a02c44df801505660454224813b057a1e8c03b83a6802b16c400a8a01142a11f44f88438802b17cc39e83d113fe15da008c08903ea00440d140138a7624ac39e40078002000c54d800515261874003836d0ed9001e007808305e22a6454980150efe000c0b58493127e28c4000845106de0bac00284410e6a2a5c29d8009002625942ae837d048219bc1ff879706c6189c2768a1111ce16f418686e3000d00560018a9902d6124c007893f1462000454d8005151e2a4c30e8a970a76004c4b2808706fa02243b687970ace07d404d88a500762a32003c1610f19000654c8a95001e000c000848f15360d940028083152e001c5498091151a26fc203877f14620dbc3e88a4b0526187c2ae89b100420036546862d018606d2003ca95001e28c4001836f152e00140008a9b06ca0bc4547840901ca03ec546893f137e15ac0098a93001a0acc00a8006801b1574001816b152a2a6c31a800d042a1db446e815706ba279a00ac00305e62a4c54d8409000a0a4c1b280e5003e0cac3b681bd016a012a003ca9b0006123c0028365081203945468a950aba009400f400180062a6c000836b06da1db2000c083000e1dfc54a800f14620dbc00086b3152e14ec52587d106e600542ea81b50bf21c42000c083000e1dfc0078a970aba26c400d89bf0c3e008c0038a97003615740078a95146224fc009800302d6124c3bf8a93041600041718729003a0092000c00f152a001c0008a97003600b4041877f0a7615741ff89b114620dbc3e88009036a17e401389d3073a0b9a011c0d709be1a2200dc0830efe15744d88a95001e000c518893f00260dbc3e8816b09260014549828d151a082c00d82e30e5200a400ec4290296237a00dca950c0e06d2000c083001e2a54518893f000a000c5498a970026001c0118493051a1dfc178836f153605ac2ae8089005626c40fa8287064600a400d89bf000100562ae89b0800f2a3c0028a93001e24fc54a8a3100060dbc54d8a970a76008c52587d10026001c1b986b30a52157400a801d151900563b380150b450076249828d06de07d445488df0eda0acc337815700ba047a003c00f152a0074546802d151e00ac3c18a97127e1574003400d82d606ec07a809b001a18d416481b1042a134c098402d94be05fa015c00515262a540078a970aba292c1468a9b0826020c178836f003e008630b86cf00b6194200fc55d00062a6c54689bf02d62a54518836f152e1f4449f8083000206ec04d800d01620b240d88219029a04f40da40018aba2a54518800306de1f4449f808315361db4000815706ba124443985cb0582179c15b401394d6156c009401d98560b1c04186cd187e02a41d08cfd0b2a2a540078003000a2a4c5478a97004634f44a7820f04ca10fc70e8cc5084a010c6f084ad099605ac518836f0fa2292c29d8a9b0926005c1468413089624fc76380e1042607d410488a911be0acc688855d0eda00fc136824d1d5e26d442d892d124a228412a8e331c7a09c442f8551003a397c377861500aa015c124804d1dc6188c1de830505a60f2a00eca6b00272434386835a801f000c54d80670b1e2a640338a93001e2a6c0018365000a024454689bf152e007400987670be2007c16e40138aba2a540338a9b0026000c0078365152600140488a8d152e10fc70e8e330106007461582c70d9a30fc05483a1195e011413b845f19fa046c128823704ae09941688de10056330c11984ad0bb6397c3da82750efe26c42258ec7005a008454b402d9a7a0d8449689251c7a1bbc4ab855109be24641b486a700a60a940b785111dc61854757401f951a13642698767152a18bc46b8283003d00ae04180671536004c001800f06ca2a54549800501222a3454b801d0efe05ac0f089bf051e01ac07d8489002e00ac46a83eb07c20df419c82d5066a0e0417982f7006e04bc096876d0b9218d424585c1042a01bc1a888eb024100760338a9b0026000c0078365152a2a4c0028091151a2a5c0b581e1137e0a3c547806b01f6122400b88d507d60f8419c8aa7068a0cd42ae8089050e06ec00e81ef148200bc00681b0803b003c0028a93051e019c54d800306ca2a3c24483eb002e2a540488a8d02d6078403580fb11aa0b541f08aa7068a020c54b8381006e15740168ec7000a003c0338a9315362a3c75780131cbe2a54001836501222a3454b843f1c3a38cc61582c701061b3461f80a9074232bc022827700d634f44a78257003a07cc16885471bc212b42ed87b510be154467e828f02d6078424483e1002e03ec46a833907d62a9c1a2833501120a1c05a804b0daa06f410382f705aa331429d8407089616ec2e0890506a2014c47582a501aa05bc1a7851107be12fc3e88e3d04de0162016c5c9056618d410a84df090900ae0018a9b001e0d940b581e1000a019c549828f09120f8400b806b01f623541f58aa7068a157416a8a970a7600d415d40139536000c00980670b1d004e54c806715362a4c007800306ca00140488a8d152e156c0158331002500ae54d80030056019c2c7402b952e24ac29d800f000a019c5498a9b00060d94547828f152a00ac07d848907d60f8400b816b03d2235419882d5154e1d541a2809f0fc5003e54d8003001e019c2c74017845211ac1a381dc801f2a642ae800f137e) (ReplayFast.packedGroup 4 0x1e45488a99010600243bf8005000e0a4c0078003091e2a6c1b2800105d60cec00883350aba0df4321864b152e14ec5258a9301222a3428989bf0c3e002c0b9800c802300240028007001e000c2478a9b06ca020c54b8a9301220122004c005000e0a4c0078003091e2a6c1b2800105d62a3c20480e5091203ec54683eb07c215ac549861d002e2a5c008848f1526005c149836509120f841f580fb05d624ac445862702d6235413980c500120c6a008c33701121db40c080c1018a0f3c0ef820500be04ea004c2d50031001e0018001000a2a6c549861d000e0db43b640079532020c003877f000a000454d80031526187414684930676003c004800f011a001a004c965152e0df42ae876d0a760d8c0dd83ff0b7a002c3bf8a970a76292c18285f90c4e02f42768009127e09ac39e82e702c2284439186e307c9001e54c800f127e00140018a93151e2a5c52580830a76124c0008a9b002e104c30e828d05d611440b5844108ca00540018a9b00020bac249845102d61104232800f127e00145498a971496020c00b861d051a001c2ad888b057209cc0088a8d137e15ac00982b3010e0cb407c80a300e1004e54b892b1116292c29d8a9b08260bac19d84390816004c0df89f1007a280419784b0802b259419b808706fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000600000000000a000000000000010084000000860000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000600000000000a000000000000010084000000860000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000600000000000a000000000000010084000000860000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 54, 59, 86, 91, 100, 157, 159, 205, 206, 230, 235] 0x8400000600000000000a000000000000010084000000860000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
