import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1722dc53897)) (.fork (leaf 0xc21742681d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da344668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1a433863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x10d1a7) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x181efc2a8)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2781f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xea1a432825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61b435863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x420740c815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d857) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e27c4781f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1887092ac)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0x12689c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b232462889)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d638c658ab)) (.fork (leaf 0x17a2744d81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43d86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17aeee2a4)) (leaf 0x1822e45a899)) (.fork (leaf 0xe619c32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x6a054)) (.fork (leaf 0x17a2b45288d) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca1d432825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0xde1a433827) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1857032aa)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224446889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239454869)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1776e75cc)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x5702e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bd)) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1b432845) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220438861) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1722844c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69893)) (.fork (leaf 0xee19c2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1b434865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc31853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e6f52a6)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac32863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2d857) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1bc34867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722a453889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1558fa)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xd619c31843) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023846f8d1)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e851) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x4e01c)) (.fork (leaf 0x17a2b45588d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2b9)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61bc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15787e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1b432863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1538f6)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3446784f)) (.fork (leaf 0x108a0f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x79072)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c52865)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10f1a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xc217c2b81f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da374668c5)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0xee1a433847) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x110197) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15687c)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0xe21a432849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10817b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1528f4)) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10f18d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021e42c839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5b036)) (.fork (leaf 0x17a2c45682d) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x63e)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19422825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(finish h)⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c23827) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22e44c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d639471863)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c668cb)) (.fork (leaf 0x104169) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1548f8)) (leaf 0x1f22e45a839)) (.fork (leaf 0xd619431823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c437831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f45682d) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1101f7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1ac3282d) (leaf 0x121812))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfa1742681d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c31847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15587a)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e31c61847)) (.fork (leaf 0xf21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11620c05803)) (.fork (leaf 0x1622b454831) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f859) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1b235469895)) (.fork (leaf 0x1021e43a869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x87)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b7)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1d434865) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a29451825) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0xde19c31847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1722644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45588b) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x188f0a2ac)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d85d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x153876)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x10716f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x72064)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19422825) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d2394718a5)) (.fork (leaf 0x10f195) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc217c2b84f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x185703604)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17a2844e89b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x104a07) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12222408809)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x152874)) (leaf 0x1722dc54839)) (.fork (leaf 0x10218428821) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x10e18d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e434839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x5a034)) (.fork (leaf 0x17a2c45688d) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2bf)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6989b)) (.fork (leaf 0x12622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc2782f) (leaf 0x123816))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b22844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda1a432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d6394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b633c668cb)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x154878)) (leaf 0x1722d44c839)) (.fork (leaf 0xd619431843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x10d18f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021c437851) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x128820))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b897) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc217c2d84f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d89d)) (.fork (leaf 0x15623445883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b42682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10e1ed)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1161bf)) (.fork (leaf 0xde1a433847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x184f022aa)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14620c11803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1776e72a2)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a839) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45582d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1a432825) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043c861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1ce19c31847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca19431825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x12e25449883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a85d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17def42a6)) (leaf 0x1722d454839)) (.fork (leaf 0x1c619c32863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x10c16f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2944682d) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf616c1d81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2b84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1568fc)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c629c51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744d88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43d875) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459833) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a6ed2a4)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd619c32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba35462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x6604c)) (.fork (leaf 0x1da2c45682d) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120810))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1be17c2b81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x85)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea1a432845) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xe619431843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11518f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x108175) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1181f7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x121892))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f6429ccb45165d14de17c875d0f221d5a28ac281182609ea288c1e71751142641784ee8a0f21944358bc08a07253c639895289e729a453582da89df257c4ac82f289db2ebc310895f123913ae2c9856889cb273427244e9941628145e0438f871e0e4416642b5856a26dc272c9d105e5137e18882cc810b02143f744dd975a164c049823089b719bc5d280f509ab045c267c11905e113365d68595012e08c2263c5950ad113062b484a387160e24166404180820fec5d242b5976226cc15a89b687a725ec1e944a186c60da4178449da0ba41b21cfc39f1d69126e1cf8eb289330e7c7584497873e3aba24ac39f1d5904060808dc8892704046e3449182023712247c1011b8512360808dc0865b0cb46dd4489865a36e2237c32d1b6d11b61968db488d30cb46d943318662367222ac3311b3510ae1988d9888530cc46cb442786623652212c38d1a69108e1c68d3288430e34698440b871a34ba203c33b1a250d5e1ab8d0288070d5c680435b86b633d21c9c35b19e50cce67283930666335a1fcc39319a50fd65cf867087d72e8c31c43e9973e18a202ccba100b10106337804085b30b644598bb287c327e463c89fc87b7026420d810887a728b44fb4041974a010407643a5870a0b321d1c2f70cca261c32d439f9d5200047554395903a207c410882305e625dc4bc8bc086f7078c5d44351821200a4087434f930a2ec219cca6d14de0b6a02fcbaf067e017c1a343319b220be46c9432d9b5e36c40b4c16917510cae6cf8bff1b410c9e6e58dcd0453066c5d441019b7a0bf46df40fb81f6359a005c00b1aee359c114800b06fa0e346bb81011a4a34d46a3800b1af235746a842299a722fd469d41019ace346c5f48d1c80170e54080838d1a6e0df4694837b1a320d5c684822906560cb41988339064e002c83590691931002e0058ca6864f0c9c65a4339869e32fa198c33919990cb61988cdc86570cac676422986a233ea080c38d06fa0cec1ab835b1a96353469c8d3b1a6a34946938d1b1a2a340c67a810106660cb466a8cd719a233141148cc28203339466f8100872b35846a843938726330417a8cc287270cb4662438d9a560bec696437d86760dec68b433b86fa0e3419d8333065a339c6748ce119aa335c6688cc50442330a1c6c35b19ed0df61ab8d0486f70dec1ad835119f10dee1ab8d0686b733bc0018cf086af33f417b8cfe86a30cac19d8cea86570cc41958cda86630ce41988cca86730d3c19c8cbc869f0d3c1a8906920ce325a1a8c00b19490d3e1938cb286770cac1998cd886570cc41958cc886630ce41988cba86730ce419d906720ca325219dc00b19450ce61938cb086670cac1968cc686570cc41958cb886630cc4199906520c6324a199c00b19410cc61938cae865b0cac65b832d0662418482f8c8e8663002c64e432d864e32aa195c32b065a418c8308c90865b002c64f432b995a0c9e5d08ca880172e7464d4009801230f40054305801230ec0054303801230e40054301801230dc00542ff801230bc0054007801230640054005800a2f4400342fd800a2f3c00342fb800a2f340034003800a2f2c003400180022f2400142f980022f1c00142f780022f1400142f580022f0c00142f397462e7c5de42f197422e745dd42db973e2e8c5dc42cd973a2e845db42cb971e002a164cb8500150b1e5c1800a858b2c6c00542c39632002a15fca4700150af6522800a8577290c00542b991ae001a15bc8d5000d0ad646880068567232400342b19136000a153c89900050a8e44a800285331e2c00342958f12001a143c787000d09c63a5800284df1a7400342698d2e001a132c695000d098e32b800284bf1934003425b8c8e001a12bc645000d09563218006849f1904003424d8c16000a117c609000508a630280028443180c0014205800e18040024203800e17fc0024201800e17e400241ff800e17dc00241fd800617d400041fb800617cc00041e1800617c400041db800617bc00041cd800617b400041b9800617ac00041b58012179400541b38bbe00220d8c5dd0011067e2ea800882f7174c00441798b9e00220bbc5ad001105d62d4800882e7169c00441718b4a00220b7c5a3001105b62d0800882d714f400441558a7600220a9c539001105462158008828b109c0044141884a002209fc303000904f6180800482770bfc002413985fa0012099c2fb000904b617c800482570bdc002412985ea0012091c2f300090486178800481ef0b3400040e985960002073c2c70001037e162800081b70b0c00040cb82f60012058c179000902be0bb8004815b05d400240ab82e60012054c1710009029e0b78004814b05ac00240a382820002050c13f0001027e0588004813b02bc002407f815a001203ec0ab000901ee054800480f3029c0024077814a001203ac0a3000901c6050800480df027c002406d80fa0002035c07b000101a603b800080cf01d4000406580e20012031c06f00090186036800480bf01ac002405d80ce001202bc065000900ae031800480530184002402780be0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc039472585f21d5a11ac235175908de11b8bac846708cc5d642c1800e0b0211cc23917590d1e1a38bae868b0d145d7434186822eba391ca8917651c7e5458bb28e3b2a345d9471b92322eba38cc30517191c5e48e8bae8e2b2cc45da470f966a2ed2004c00917311c2e5968bb48e131fbc5d5470595062eca381cb371769178e5998bb48ad72cbc5da44c38ad62ed2215c2f70cb5108600485e286b712f42618bbe817b10ac05e8d851afa35ec5d2811e817b10845d28d511aaa0d6c69c80bd1a751c0615082828dff0c6c19082cc8dfb16640b3833a8df7034406682cc83db2ea40ad81f103d916a6155804d021116962d28bb2887b10f4166405780ca015c2d446f9974a02ec08e80ee8def018c17846f595be31dc56b46a38d46338a2bdc57b20611bce2bd902e884310846b846958d2a343a344c6891a3d1bc65d68099055608c2377cbab0cd61baa307cad715b617f4484860e8ddb246c5d746eb975620843f946e995d22bcc2e546e795ca2bac2e545258a4a145c5df43ff97620fec1ff8baf115e26ea372cf1b06d63c72371ce53104a3952370cf6b13a63db236fc35105e104b65d7833f025a0d0236ece8f05523a3236dce611cc6394c72a8e47182a38fa36ccf1b12c23c7236bc9dd17811b564088bac86870d0c5d746d3974a03b45f680ea8da30bb425746cf82ce12b2366cbaf068e2f541a146cb975a08e411884ad00ea18da364caef0cad1b0e5d7866b143e1b06277867105e51ad606985c5050507ae0f58ba88d67058c5d446b1939e272c5e044eb89d62ed2357cbb305ae12dc23d466f8cde1ab65d280f517aa03c2355cbad01321aa62cc82308d4f148c0c284f48d4b23a4324c61b1231108e3c8879705b5101e10f821d05990e363cc879b05b50df65d9843909f611da19dc5290c910cc617a860e865b2ebc46e8aed12410cae5d587f718ba1fca080cbad0ef6207c40a40fb930e260c16d40f9821a2f9c08940dd93f631fc4fb400b86561a94080832d06ae36b41988423080e002c19d837d071a36346bd8d8f1a72354407c8d391af6342c06e8ba481f3344c69380fb1a7235ec68d80f881f734d46918d331a92357407d8d72880f101c6a18d511ab1108e6a884231aba35d40058d8e8d4b0c9c6eb432b9bd2379c352832b1bb11a961ab8da90912124c22ac3271ba90d5e22a86a5084235d41ab84231abd1a966c584211ade359c6c48d7d17f635ea210c3571ab235421adc3331a7d0d5e19984071a890cce21086a50d4e0d5c1ad86a306651a9e34a8d108d4b1a2469046a399be015467046a19d36001c74e469d9daa001476b469b9dc623ec77246999f42107c7cf46018d3218045d9900315fa400234ccbaf2002144c8014601a002143c801457b8c0240b42bd902a8c0318045da4697a09a0c148274425a0aa002482b4423880e3524212868906fa3492203c4230d2e1a5420346978d12348a34acd0b1756155468646939d920bbc763423184622eb2348cbab16861a3e3b587ee8d1b05740f881ea8d172ea40fa80470a211a2668d809b1a39079e78a8f291e563c6c78e8f0f184e3c1a0f1cba903c602940f3467d85e60bec178467191522482336ca1b142e2f02334c821103e13ba333c001061e1982331caf315b1198616a82ce8cb32eac3b58bab168621b43fa465795be31ec56c46558fea2eaa328c651106216b2329c7ed1755194641a883909dd193e1bf837505e119367b58f6d13ca2ec2321cbb5165a320459a43a587020e9211dc23b175915ee2bd8643176515be2b78bb48c972ed45b48a63165904a61d581290761192617684a48c8f063c27f81be8c8b296452d82da8c872d545d5464189aa00e4077463f90c22e9401e80ee8c7323b447982da80ab01545d44637896e12e41784453817e030c166445188a61144166462b976222bc504898516821892314cbb1136e31bc4dc462789420d02312c9b31761188e5428bb28c3f3f9455e8fe68c3b27844f382f2886f2b5c30e843715ad187652e8bb28a1f143c57b8bae8c332ecc25c814d08f5185e5d984b9029a11f2308c2a503021452306c2e5096e182e2578c03095118265d6815f048a08ca303ca2714622f02302c99d0d8a27da2d0c99d0b41180e47082da8c0340ac8168b47176117fe4718a6d15b117f65338a6505b517ee7028e1a8bf328cc50145f793762ec22e5cb5d0b9517d65d481ed180614422f9c2a5022517c680a8301202d09e660782788b6b0a7c2da45ef8556044a2f6c2f3115226ea2f5cb5d16ce16b22f4cbe50219179e79f8f528bcb3eac17f8fac8bb340dc2ec45e1854a04322efc4430ad1177640d8bac8ba3174482045d98ba240fa2ebcab7156a2f022d5c2b10b5517567f284bb1fcd174e5d7891918ea245a2e8d03b060640f22e7c7e90fce0b6a2e5cb67178116f63f287e305b516d610a827683db07b45d445af975a206c63488128b5b256c4ae8bc08afb15f45d745ab84e20b6a2d4c1670a3e07ba2d3c94d18ea252a2d2c8af16822a1215ac2b51761168e4528918895712ac61084ac8b43266c16d459f91ba2b6a2cbc8e515b5163e18185ae8b130a94140457f8ada2ed22bec8d911462462183c30d060e0b322aac66f1761154e5d9847708fe02b425b82f08a9b2ea40b3851f06f5137e18b84de8a7f02145a28bb08a7b059c252453b976a) (ReplayFast.packedGroup 6 0x21b65298a5505b521ae452874490d3216c3ca88568d831b045d7467b8cf62084433c5dd18be1d22431c8a30cbd10f6529843c90bb031c409484b95722aec1794449889210bc2218bb3108f2d0c2b5423b975a08e45f5823a908b1e545778ae2887b229c32f443b887610f241ec29b055a2efa41dc031018a060c396483985d60b3a41bc14d0385028e05180a10ad120d65da85950ad220c610d8219059920be0b0842c904f113422582cc903706ec60381bc903307c40fa82f0902f034c20983f2902b1e5457a865690270a7c14481810505204601d81f503811b263ca86c8901f2ed45a08a570ad5202e019819d0e59202635b842a8fff0c8c19282cc8ffb297c53082da8ff716b441384ee8fef297c3fac8bf0e891fce5078bb085b30b644588bae8fe33dec7af8f431e951fbe5d88a090c491fb67e38fda89333eec7cb84988fd73dc47c147e99e8e3d823b7cf471eb51d8e7908f368eaf3bdc78546a19dee3c4234dc6a10d351b7672c8e6c8daf396473946a38c02390a34ece2d1c851a5e7168e48891b123470d4327864e37da34acddd1bed1a4e1938df08cfb37746f8449588de1b74791446f88161a74786440b8cfa102c23784951d7d19f63498ef888171904205876f1d09190631e87631cdd18f631e87571cb518f630086d71c89180630086a31c5d180624686971c391236234848d1c0d11a619384691be50c9e21383271bbd013e00e801b174a02ec320402d801e003417a804f060e00b21bfc37f12ce25c41ba867c860b21ac1828a1b16022d445c645f197162df229acb8b0c7914ce5c48b0687f314d4299405b8a6a016a199c3331ad60fe434a8d82884f0ccc21386011ad915ee2f8857a8ee31dc42bd47e79fc63fca3f1cfe31fe11f167f08ff08f873f047e947bf9f823f423ddcf8f0ce11ece7b48f7e8f5f3d9c7bf47ad9ed23df23d5cf671ef91e9679f8f548f433d047a9479f9e2e3cb23cecf191e591e3678b8f2e8f173c647974789892e3c0a1cfce79073d1e1e73d839e8f0b394473247839c9e39923c0ce511ccd1dfe7118e388ef3389471d400b8016384a3bac00b1c210cce3ba83331a811dd669e8d56884b41142124493a0861092244d045209111568219048817b02f46fd4403817a37e2005c0bd001637f21abc4031bc102f63ba84550926122405e83571b551dd62018de48ee7100c6f14425a08e10922e8d0390ba115ee813857a8de7408c37945f19ffe17c23b8cffd0be11a267fd86888d333fe434446719f3a19c224dcf9b093517967cc85e50d323e922f2c5e51f611b76784869d8d263bd224bcec5092d12467618490891f3b04247469b9d7a11ba349c4950d361a7475d86931d951a7634e8ed88d371a6c773439f9d160e7a236ce8908d910a674384288d433a0c20544958ede12543508e810dba3a42350c6a11d3d1dbe73587639cae1d5e72086d79c561a8e70c86979c0612366f78469864e376a213cd8107f10c9e34a8327091a11a46d18d7f084d0c9e1938dce8d2b35a4300cd3d1aa50e4e6688392893b333c1c94425893a109434b9052884b109482d449d893a180434b90508c03109482c45f18be2404c30090088be317c480e46898d12404430090068d1317c480d46718ce21a647d446718bca3ed224dc49b0d323e9a24dc5e51f65126624c86991f4512662f28fae892f125c24c86931da5126634e8ee0892f1a6c77744918922125c3498ed0892f1a7476f44918d363bb2247c48f09221a4c76744918d3a3b72247c69b1dd511be237848f0d263b32247c69d1db511be34d8ee8873f0e7c23786dd1d3111be3508ea688db126c23686dd1d2d11b63508ea48853126421486dd1d2910a63508ea28817125c20586dd1d25102e3508ea08807100c24880bd1b4e11ba201c3271ba50fe61fc848f08da10a46d243f9864e37421c9c40b0d121a54201839307f21a8a336c76f175511de7ca8f93141e2ec219ec0e717660be406f80f708ee12943b181690ead0ace40e8baf1042208c40f82f30cda19c2077cbaf09de0bcc48f82b312a103b65d78ba5007a03bc076833d17c2193a330c00111ba23d43308bae89832ed42c884c082870be40ca8161028519367b58f6d0c9a1b5a32fc00111d6230444e465b85ee197c32d476d95ea167a368c5910da11d9e17c84350292050a040c2f7016a024c040454185ee025c04044bd85f2064c0b1814286db2da45b68b6f0a7a2eb2180c517060212f41b685408ebf0ec461083b287471b143e983a28eb30ed45f383ae8eab27e462b8a008ae72eac3fb8c4b0fe905f617e84b902ba07c40a6817c8adb2ed42b98c130ad917a62f4811081670bec05945718ae22ed22b4c56917691d4e2b98bb48ea320645d6474f902a2eb23a6c7f317551d2e3f88baa8e93205c5d6474790262eb2003c00711211d16000889c8e872a1c5d9474186062e1a2edc3050bb503c60788ba48d3f0bec34f473f93722ec239ec9b517610b3e00082ce8e7726dc5d8473992422eba39bc91f175d1cd623b8bb2885b0be40a142ff85fe10b2399c2f7010103ae0758ba481eb03d45d2473181da2e92397c0ef174903ce0798ba4867f0cfc5d7472d85ea00b20f4c1e917511cae19e8bae88ff11fc5d9447588ea2eca23dc47b176511e623c8bb288fb11f45d9472985fa05f2393c3010a8107960f28ba880e7))) (q (ReplayFast.packedGroup 6 0x179234dca7f0ee5102e4b5869a872729fc4b5839308163c42247c96b091d18f653f83930c7a39ca248c96b09211e264b58788880729fc2014b1b94fe0d5a193c39314fe0c9a05eca7f017911be53f896b072611ba351ca7f07261a8a24ac39314fe25ac24a8f368d270e4c53f86928c8329fc1c98640891b29fc1c9848c88d329fc1c98468884f29fc1c98426866729fc1c983328c0329fc1c986011c911dfe005877e8ef3002c3bc4771922a1dc22bdc9150af51a2648a86888d33245434c47c395021f0a3dfca810f7d126e23b849a8ce311dc7c8867096332a047de4b1795023efa584c2d917612c1e0b2842c96071ae44ce89f696030b341d28afd85d60eaa57bc193032e0b32572c4e3147a2b6a56fc16704712b7613f8bf705012b3e36d8e271c6103c60798bd301e12b2e46089b095931cf4635873a958f262c4c682da958b147c0b1837a958302ec0874abf877604cc17843c39e360dfc78e43bb87760f0c5df4ab98aaa2eaa55bc30f062a0b3244cc8990b321f845d64ab5975a16640b3823295631ff416d88a7151d2abe0cc829f04fd187e7f68fef0c3e3f547ec4aad9fca29c47f34aa7872629fc6f6848c953f28b45014a9d91ce2a6650489f895232ea414f816703d52a363e687d5175a085c14f8280951724547ef8a0d0fce15ec34c8a898ba21bcc2ec8a7c950f1d1c63186d4950b0e3456b4a8391b2237c16d47cf8f9e2eaa321c5c50c8514be291852f11ca1dd65768ae0801729fc3ba800b13ae37aa005c40300152a067db88811f7129fe6cf8a7f1b3e053c6d04a7f976619b46d04915922a2ea21c9c393174925ae4b58bb094fb412c2124a7b8d721a04215496f81720a944b741b3894a12a40d989068a3b0bb428e84a494f306345224a7195922b1c179452b8a56147c56d483783e220da308c0b90c2129ae5b58a6316712976295851f15c122ae6be811f1af51c165d98baf11561ce415c8704949b22943114a4b85da103c1da46bd8d721af416d4a4985b617f43be853691a7234c5d64a4794ae2ce2522c0310e59290e5da8b6d0bc5290601780450e5928fe28f84f490df2eac40f886e8ed32eac40f87690ca928f657e8a388ddb2ebc57b86ec9473143c5d94a379752059c4a9895500aa14ac1bd4a2b975201445d4852902ce065c1bd42878e120a1c3a64a2585d20b3a511c0350e5928860458924943f15dc2ba4a1d97520a9238bcbaf09de1c5c1794a1b894a12b417280b105e1286679d891b9ea23d8c48d47378e6e1ce24bbcbaf12be25da50bc5930ae902260448924923f0a7c48f4a15968a1d32509cfdf0fce243c506c5d51fd9281e18a830f1331227e44f874493ff057425c84aa9057394c4158e5493eb2eac410866b13d121965d58865103a15ca4f9c9070c1527a65d5874b18b21d32199cd510665279631b895a93c7119c256449d807e1cc21c9c49d007e0e4a4eecefb1e1d276e0c089d293b33f945648fe693af37fc0fc8e0093ab3dac1e38f6c93a70bc440c8037111916762ce85930bc5273e2548c1f0959124e04c810888ab115424949cd8b3616442f149cb9c5238c2479c95f11e526fe2098111025213524ddca6d136120b6729882d1ca918767b5861d1ed92406480862493732bd456c49b797561d944328654936b17dc134862493670bac25249b191461d124d4c52b175126862c384b50951267e18f8319059926661088213059902ce04680b2932b253c638895092f318cc4a74977975e188458188f092df0a240c0827a92db3f542ea87c51fba3fb4487496b9d6e0b6475c4907896a241a2d2cbb314ae2bb43b485a492d31354397491b8f661fc43dd8f8b0f7e126c48d4937903a24da39bcc430e6d225e5d6881f112d0cb65d788af0659259633282da92c71554398495b85d6182a4acc519177d25361528108926f208c5e0492b9ec63de2492c0830e6524867bc8f8a923f066413b491d80a220ea0a9c153177d22e645c89548e2f22ac38b491b8f8a3efc48789199f9a3f747f64917918e2c444aa4915a01614ac806490f8ee21a642e886f308aa1764249490789662efa308c2890c2123fe45f88a514b21d1247ec82105e523d618f8319080d23ce5d7862115ea23c63768c6b0e2d235e332842a91ab12cc28c84ac91a7208433f874891a3188c14a871c84fb09dc604827c8c2b185419848cf975e2bb42f6c8af04bf1c6c12f8738856b2ec415a84e50cd617b238fcbb315da293c38f48cd89fa1a9a465cbad0b32059c37848c996ae2ec2425c70904ca195238fcbb310961c7a43cc50310f122f633d8bac916f15a42ca8bac8183030406282cc916b216c443885691670b645d845218a42148c4a548b180fe01ec07948ad96162b9457048a9975e13fc01e833e914308d46008236913b03040628826913720f40f548998b22166c38548978ef61d4244acb130011224e5368339071a0cc22d7c4a5075605a404d85ae9123085442e488f85de271c1d5488d837e2ff40e24829825a20640df47fb89de20a43fd418b83160b32445c8a1116a1d12444c41301760fca443c7930f1e0b6a442c61b0661220e21a843305992206538844f176921e60b385990dfa254c4a782ef0a56129243bc34118360d12439cbb10cca2d4c3f7cbb1115e1fba438c2f309de22ec4aa471f97661c7438f88ab0ed20bca437c7690e95) (q (ReplayFast.packedGroup 6 0x31ae5d58b430e1131a645f863505b5318e1f983fd07ee2efa16fc2df059d31865d784fb05aa0cfa35dc5930a791ade35b86bb05b5317e0fb81f3177d173e52b85cf1671316e5e0882316961d3262cc013001e209c2c981650951315e5708c6115ad31562e381990505314e5d58b450f9a27a2628c41306a130c619d852905da30c42534c4d880e10fc2164c4998422e72623cdd90d2a382470589d71bd619f213dc0c7051209e613c827a96e32ec4507873a80132dc40044287850e0bca621c8a301f61d12607cf751eee1b847ab876e97e326145d84b49958e2b124d3c9a70c452c5e7f48688954326144b546e59e4a1b9459a496b96821efa227c591089e0cea3c2cb490e811e063c287811ca639547258e3f182a38f2425ca09130a280a3fdc8f915b11f0e5d58b4310951efe5da856b18d21c0a3bdc6b70d760ce233dcbad0cf6140c27787fb0ef61d445518aa10b4d1b7e1d2841302521b7a338c6710f85123e33887be885310a424744038806383205ec0bd1c1d1f0e58b87c28bcb2c5c7e744978bca3dc47c44491892225ac24b8f04963312447804acb89223bfa2f2c5e51631126e7c6849a81b3035c06c429385262e92558cb41156103265cb80c904f60a92512c01514492b160fd8bf0916707f4536863911661d12059c021016526ee4bf8c0e85b3229c16c48d991b22b2a4cbc195158923fe47189ba916f238c47f488f8b36223a448c5c511211f5e3ea8bb50fae1f1c45b47f7932e1fda404c7d30cca2022431c98310c5202e18b880a8d4b1a945d746cf8b261b3a524c1fd149129160268a449593259c32789711229297e4cd8a5e94f32b245d848f1818629e2333c8f1175d10ce219838105d6199a3c7c123027a129a33ac7d10eba1e3c392465d8fa619d432e880890ef21dc5d7443d930610f21facab907e91a5634d86949883023408746db8f961b6a543ca87175930fe47c88f705b530f65a285e2987705545df4c39888a111c1664c378faa15aa617c2cf059930b65da85c30985309e22882ce984b22bc5d74c219f16126a29dcbb514de14ea60fc19700a301443964a25904e289260ecbb512fe2d143e68a42982f25fc60b40d981b20b3260cc7610e49190e2e2864314c62ed260bc339181d304e10a8a16981f2d143e68b909817292416d443f887e11041664bc597562f143844bc7978e2eca36dc6650db5302602685f2949307840e687c914912f6e0878bdb02211dce3b987be980b3bcc77d4c0191ca2eba522c0b703062912246c469091a17ec4eb8dea97bb043c5ee811297ff293c588884497f73dd45fccb191f0e17922f0c0530bc122864508bac97eb21ec42b47df8fbe1f7416d461f97663f0c7e48fdf0fce1dc42e88a7d0bb21bcc30f869897e723bc51989f6969b2f941f08a0917611c665a6871892433d8c490849a97e319145f6c8a70e892fa636c8bae8fd73c6c6138f1c89331fac24c4be593122ec25f1c0dd17612f865df851b03ee1442473c8f70719180e473860297bf2ed42618c2b0ae12f5e36386c50bf922e651688b897ab1e645338ad697a3237451e8ae0979f07145ec81c2919323245d54bcd8972057c4e74bcb8542043a5e4c189031a0b32078c0f117492f1e3b58aef0c452f1663186528263241c09881370c6d2f0e09d82f0977b2eb471e86e31777391c72e4427974a35442134919962e2462346c68d17512ee65048bae816713540594bb7894a04ac2564ba79756207c4f4498f931e264c16d46db93261a14215435b823604741ad84d48907398c36d8e3d1c8d09fe13f8bef04ed1206240848307552a664c28a98905b20ac41682f296ab0a240df462789e62d52106cbaf09f6189a104c209041a2efa5d1c0950e652e8605a80b705992e7e7bc8fed1f163f7424d8b9d962e3f3257cc85f15f21c625cdc51f09492e6628f84ac972f1b1c36282da821704245f6810a972b216c3844b938fc22e465b68b3891870bbc3ac474391d61d1445f88c30eb1052e0a4814b0e852e3e3f989f8971b02641d84049809217a25c5c4ff17012e26538800305e12e1e3ea8b4516712e163f08b6b16712e0e00183c105e12e0601e81bc8c4f2ebc185862686fb135407c42d991460b641be8bae96ff058c2524b7d968a1c225bccbb1114e2d042fb48c5918a1d125b7cb431671297e52f8b6483d32ea40f48bdb03d52d96470886a96b72bd45714b57804e03e2526cbb305b61ff45264b3d967a2eaa5aacb69167121865d28861006e1cba5a3c14f03812cfe42d8861037d2cf63ea86908cdb04340388108829f053c3368bb2966f2ccc1a8812905e12cd67838f251e4e1f3e36c8ef30ead0ade39c825f056e0bca10bc7cf042e2eb2599c117011e043a263c73100f21cba107cbb5042a131a103cdff1c02081c10782f0966302641d54b2f837a02a40df4b2d823604745df415982b210b2592c13f05e12c8e4778a18963f3f543e287710ba23f747f686990de6176453e4a81831a06f2213c42711551e4e35d87930c6a221253fc5c5101d286651986bf13ed284e3f9841f0792280248ac2fd05e5243e48789151425243e5d989151fbe1f9c30f890e88ef245423b8a811e563cf47928a1886af29fc6f68ba91bb2275c1ab8df51c11246e48a84771502246a4b6c91512d91eee48a890e8ee711dc3dd4499950211dc24c45e588ee) (ReplayFast.packedGroup 6 0xfec40b474193be1d026aac22f0bf9354e5d783fb067d30de5da8b45186d181e27486068d1f2eac5a9868e89333d0c24c4d4f992a2eb259dcb3b0bc535361c183fb11112d6e46e8b5a82df11fc23d88c902dd352e04d88d69a8f351c5d54d49965a03e26a3cb530ed62f126a2cbb50b2220e46a1c4070ad133de467871e99e300d451181d10381339631c87f498df13bc49147f5914e29643fa4c45914e1fd250fc7c5173a287a124c24905e130ee4ea82f11ed60f047b64b8395da23745714b1789de0cb2303c6071405287e7ee8fc91fda3f6458b8a888c3b3dac7b689d5170618723a2c8a711821d12379c7cd16d6178a2c2c585143d1a264a88c4512a917664b382f28af72ed42bb85810ea511562bd8fe90ba21a2422a83438de617620a0c33f0686050461d4c6d8aee15e45df473591922d4c39a46eb99ee31b42ea8ff50d2e1a7472e86ea884f3394213491998da33dc48c4a7d99ee29f2246ccf119ca123230fccf70c3d2c7e67b8b1e921f33dc4874a8b99ee2a2a23bcc6d19ee11da553ccf119ca2a9a48dccf7123525b667b896c8f7733dc3dd476398da1d8a1c9ccf119ca31bc1c9463d99ca33c431e47a598da1e922f3cc6d0bcd0c9e67283268d47339467886a28d273394349464199ca33c4320433399ca0cca2fdccf10bf518066788ce50c011dfe678877e801733c40058e231c75174667b85d08bb333dc2ec4d4198da3cea69fccf11c4134f66788e1e9a7731b479e4d39871a2b8a69bc639158934d651d8635129534b61958d2c8ca32ed42bb85830ea516b623f84850ea5142632885090b5930465da87531822130a699c035067d23f640f88fc9a6300d40164d2f829210b2696c74d0ae6232464e4d2b806a03420b7c14f0e11054e23d81530e6a05bc23d4495975e0fec454416d97662ed42bb875302da11fa237ccf118da3394237876319f21252544ccf70af62a22694c99910b929c626482fb14e103ae01e80ea9a4f397c714869c9a4b2bbc3ca8ad897032bb45d78cc115de2e02691cbb5130a203a690c5991921347e4d4851f15ad347651988ef13f518be6788ce50d26275c2fd46158c5e185268dc69d1a331b5c2144d179466328268ac03d1a1d344e6608ad89a232ed45a18c369a1f0524686c50d0379342e5768a5715b134266508bae9a0f21ec434c7c710d1341601480610be9340e04e80631785106620c842084772eb40b3823a9a0322bc66a4cff975e14343954cfd976a261461e4cfb85122bb451e8bb3106e276a67cc7eb1e0d33de819859b20691de66788e210ef1120e7268482849320941248bac99eb061c5d44cf3829220ba678ce15042e385a567cbad1c7e392c5674cd9976a33642b44cef80c20bc211fc23f04820bc2381c5c50e052eee5ce8fdc8323389c5dd418b8322062a2a0c7570dba102a229c2cd08a6128c2a044998ede12625f5c3b317d60ed2676c0c703020a245464bbb9c622eea675c2a1031e0a2405c85c305052abe2e38aae88d333946b388ab08d133a62ca86f099cf109c672cd391a760352651ce331c8e328a671ca3312ad325604c8c9499c32b2c78948e991c623a416d4cdf859a337604b83aa99b72ecc576871c99b330cc2b74cd78fa21f4c16d4cd5976228242fb4b7f904e0bb45bf4cd3904e12f2668c7990e49333e0ca819d071d2a060188a8093c32d143e689cc922b0f044f089148b7b16644e685bd17592cc62cc8b30999b053c5e24ccb975e0b54175833f01d20eaa664cf1b0c9e3c72632cac91e39312606a87f307aa0f82375c6d70dba10a42058b191dfa1e740f386ea97e702bc17847a18d7a2fca28ac2a1051214541408bab042e14e2385cc650e151b9635086e48dd73cf43d08f4f0f563d8c3b98f7918922c7a143c6eb050d05960b28766885331bc214440b98de102a236cc6f08d91e1e6378786873f31bc1cf446f98de11ba24acc6f0929331e02a895092d32e94597896898cb31943814cc5842e101c29c8baa9987166404883ae922b24541784cc1947a144c5d742dd85ba0b3a65fca63197b2c44570472d87620ebc20f82ef12a90346068804d0e5932ee17686d1014e129265cc42d094615fa5e5c09917952e464c88b90996f0ed403b83aa996b16442cd870e92333bec78a81e70f163cf43d08f4f0f563d8c3b98f790f8a308448c87ba8a732ed44c28538996728cc35f8a0913f529f67a58f650f661dcc3e287710ba229f42ec86f30d323fb47ee8b9d184232c67bc87f10dc23d5a4e5ce6109061b8c4e54caf94b61b22656cbab0cd215ca655c05301f132a60018636994f2ed43f08b670bc532965d784ef0d82188433344c98992132c1784bef8fe60fec4fc898517612abe5578bef123d25c678d89711e39328e72f8e270d392e262658b888a03140451e8bae9943282446d8a00993f122c7ea4c9d829e1cd264dcbab0cca1f6c3844b8989922e2264cc0a7095d325e1498708992b0a841184c9381361d3a648c1671735323e4d48b110d75066e0cd85b497bb02345ee4c8791ca28243aa4c838fb21f6c16d4c818efa1c9263ec8e515313006287850d18022b6263cc6c5071929ae3e68a6a98ef23bc1e94c758a521aea639cba9053e06642a64c718132104c1d54aa1976a295c5504823975a2d7c411874e98df39fc1498e7c817b02f46f68df498db3ccc79889891761)))) (q (q (ReplayFast.packedGroup 6 0x386c7138e6917562eb46a28de9176a27845d78e1d12362e94063828907f600f439784c715422ecc2868cff0c32018c178860d1751246e5d686e31bb22c6c05e8d3f1c6a38f47258e611cea11b47798acb0ef21e041cf84911bd23f545da87cd203e3d5c7fa8f8115422ecc7e285390a7617545368ba51aa2109c6238d3d1c622ef473884291df6079c78a8d3b0f161e946e5891a9c3b39a45d58e271a8a387c1f38bad0dc6376458d80bd1a7e38d471e8e4b1cc239d42368ef315961de43c0839f092237a47ea8bb50f9a2d1480f8ff51f022a842b58bb31f8a14ec53685d51c39387e5d78e1b1a8a2ed45d58bad0f9a27847348e271c3e29fc5fb8bb30a1a18645d2828907f600f45e1872f098e1cac1ec8d0300c60ed4710c2e505e1360e1768d829c3f2eb43718dd9163602f469f8e351c7a392c7308e7508da3bcc56587790f020e7c2488de91faa2ed43e68b45203e3fd47c08aa10ad62ecc7e2853b14da175470ecba51aa2109c6238d3d1c622ef473884291df6079c78a8d3b0f161e946ca8dcb9a821b943d0840b1ace1b744558dca9c3735145da8bad17562d143e688810ad5041e209810707553866636847e9c2f239470aca570ee9384e7a88f430995364e20d8dae9a8b2e943088ba881af17141c185910ad2087410f80d7156e288c6a2447f88fe2eca698cf570c3a0f0c7bc8f25184235045ce8f4b1b26243a23fc47f17fa11e2067c0cf1a6138465028a271401383e04c8d6100aa381a706c66b13ce29e2312c8c90c49382631a867a9c0f0eac59b82ef05fa13bc4a84e038a1615e47014e05854a0a0a701c3fd0522176a6fec441087e267c41d4cf382fe33ca0a9cbb3023604740a984d49bf704640fa80728d031a044044df989aa043a67bcbb316a633da6fbc6d91e4937ce3cc838d11d226c26f8c8bd112e0bca6f7c5c50ad62d145da4de9976a2d143794b7796ee2dac6f34c5b98b62eaa6f3cbb5070633626f2c6e31c7d378e7298e5504930914124471f82fe1c7a6f0c2ab0211377e5da82150b8a33626eec0990556042a6afcd5f19fd077e42a8ba901ba077c20f894c9bb701a43984dd798422e745454dd591de03626e9c8ef01b13746460838c9b9f2ebc5d2803d11de33d43e58289071a2cbc46080ed0d1135be0f98d6e999b0a2467a8841199a2e021f9c40f06120fca6e6cba5023a046c5d98289036209cc2d98c6d165a25a4268847e87d701541f54c9d8efa1c9460c8c9c9adb35d424d4c338f9235b223ac47b186611d22a0c69d0a8235d26e5c48d0d39176678d8f1d12e21762372cef30dca2eba6e4c61d1ee9054e0a681529b3b37645d48ded13ae3672686c2891a191fae6a087eb1669371e7878dac9b6b22046da4dc5972e31f26e1c9a914ae23743ba4dc19032317c2028cb69b7f2bb46dd88e50d8a1b1c6dec64515c136ee50488e513f136662098d989b7328cc35e884a878b0ef41e28bbe9a1b00f46864135826a04c26dbc2fd05e11216243848509722c926dac4310eea2eca6d9ce7508d936c67f284c91fcd337e407896b042e232c5d44915878e24525e1cbaf007a354a57ec591059a128c57e406580ca2f0a644ce091a790d2e1a5833e81b32b6c6448ad681af035c06c8ab7107128961d28cde92d72ed452b896a93b30c1c51244cb9f863d5c7b187b30ee62ecc7a587f11ebe30847e18a7d173a3f947f389d90c3e132c30e8bfa9b5f0e2c6cc4cdd871633723e5c6650f9528962518a25059936b67928d409b572ed45a287db0ad536a601e8b5487b70aac1ed4da781aa31f21a5c34b0e55196e33b865a9b4b274c26a8d6a9b472cb45ed4da194122e5c1f04b8f9aa62e3c19f4d9f86a60d643664d9d8cfa17ea6cdc41f07be280253dc03f007a1c6a3e5c7cb14f508267b58f6d18760f141de82089b3302541d54d7f91ba35fa632c1610de1135e26b8fe692333c4c3c585e71de63d5c77d89191e1e3dac7b6847713ce3c6c789878b0bce3bcc5d78f571df6246478789d518ca11da3ddcf570786187479487ab1a761dcc7a787c51ec61eea6cbc5fb1c65349e2fd869c8ec73dac7b689d5122915062a08762922b279c48a4cdb915e336a5cfce331a4d1eee5cf87ba9a4f38f45de8e471a4d36567ab8f511b1d364e7e48f5f17f536467388428964b0ed465b8b2485cf0b9c1d54d8f9ec61ecc3f887731b1b30843e28b9d1fba3fb46c5c6991511320e5da8c830a71362604c85a8868f0d1c5d74d8785ce0b3a045c3bb01160eca0bac58302ea0ed26c2ca4f0ee9360e65b84a087ab0f5419f4bd981b20a0a1a3c34717b20d126c0ccc115c11366320840a819b033404a810889af135c26c82f09aff293c58887749afb147c5d44a719fca29c47f34d7b972e31da6bcc7f31ab935de37782f29173259c45c4d759e9a3d7c7a18c0e9ae71afc5198d5a9ae315dc6368c5f1adf0a3c0df4d6d8efa30626b5c08f17b5202e02680b7101535a635b82db0c6a0cc25adca6316b5359653288d896b71e545ad4d63853a0432316c62d17651c7e10c8cf28c5b2d4c38f45358a6a18b2535cb4514d500b6019802c87e70e0c1fd80c707e5358604c810a9abf107c516810f09aa340c09183ac9abb28b44778a009ab728244728a0296a32d445a58bc08d071a0c4044cf799ee2eca6acc7570ec5355e45188c4998f331c07c49df8706) (q (ReplayFast.packedGroup 6 0x10c45d485190302204c44681d11ac217bc5098dcc82e32ebc5d9850d174a00f44778b23176a30dc29d8a6d11022e5c30c817083bf2f243804189883e03720b8c0dd17de357a0a0cb23054202645d288ef017216645d589a91ba6337c42a884110a2077c10a83e1192a08f43f98c1512c60caa01ac1411bb22c6c05e87791a7e389c71a87811c7a392c5d58bad0dc639843c38027084e311c69e8e31177a39dc23684911aa22e943e38f811eae26a47fa80b9051200d45d98fc50baa05c47838b2311de38446b388ab091a1a7436b842916323c4c3c581891b761b64650885510861b143638f2914622b6c56b84370bfa0ce469d8cc115e22b9c30c8fd520421e9449b84771a5a15cc787814f1df611ec77884b7007a136a0c4cdd9163602f43bc8d3f1c4e38d43c08e3d1c962eac5d686e31cc21e1c0138427188e34f47188bbd1cee11b42488d51174a05c459188ab1ace123434e86d708522c647838f130f1623bc01a8bb30baa3f1414480b902823e047ab8ff5175e3bcc2868efb03ce3c3c69d87a5040e2ecc5d7850d174a00f414480b9175214642938181054a22340e881f303ea062407c4207976a407c61b853b1bd229b44408b971faa18645f7847701da3c720c4c11702f3047402c41718a522ea20b5c2890312345201acbab004e2eb45d282890172376458d80bd0ef234fc7138e350f0238f472586e31cc21e1c2138c471a7a38c45de8e7708da12446a887c7135236fc5a98baf1de62b2c0b58f071646374c7898d6710821e2c455848d175237b43b486ef0d3a275c2ec86d70c823ca4214840b1a763bec37287a51a8200d20b5c529175105066ec8b1b017a1de469f8e271c6a1e0471e8e4b17562eb43718e610f0e009c2138c471a7a38c45de8e7708da12446a88ba5135209cc1308275175237b46ce852913ae1a7478386d7164623bc2148d67163222ac78986410f16102c77e81e71e1e34ec59a87a51a8205040138b230a3209d4130827304b206c45d58ba5007a00d45d9850d111a07440fa816b01f216cc2188117023a35c42a9416b976a278411d4141975e36ec5048dbf10aa1b143638d9b176614ac56b843706722ccc67d85fd176a16443064059976610c46368552806b2eac5d2803d11de3e044d48ff516a6374c42a884107c21fcc4b18ccd178a2b8452b8a4f14ea40847ea8e12804f081c5d28059004e09ec0c08ba8804f2e9402c80c7006a0a2410385991a8a2ed45d589a902822ecc5d48181053e2a3456e8def042608444408a630c1a009c0b5899916020e94104416b83022e940638289006222340e8881911e20f3c263405b9bca397202cc0351bb22c6c05e87791a7e389c71a87811cd20e7c2138c471a7a38c42418e7508da12445d282891aa2081c2cc8d45203e2ed44d48f81190e369c50488e51c2e359c5008bb301320a84455841f021212340878b3306a2047408d863700b2220421b8cf50a29016623f82230362016428c81810b1216a40b8899905d60eb202cc055051226a40d881790b92173402d83f900b206c4176851702e20eb202cc0590a620634018816b1119088e70b8fc5176623942cc8e691eae09e413e8cf5031a2b944cc8ad70c320bac5318c3b075a12a47a18d030456088c78d8e3f1ca61baa0b8c17902e22efa01acba50512081c2cc8bab1a8a2ed45a28baf007a2ea40c0823b018e0fec676827b12c629fc01a8bb2847706045d2803d05122ed4477853b01722a3429c880f1102298c5368bb30c1a1e84286883713b6369450984c6844b09bc4de402797520244112881902fa22342fa802705e1082617583d9059d050629d8bb514ae1dd46d588e8806b2fdc5d784330a1a06040a08a0704a2266401a83491445050614f818118062fdc2db81b1175e10cc286859902ca0a041498285041208c411d8097156e0b3401a8cf10282053c125434983a206fa125c24b0ca508265da8bab0f9a178c403874c840f081c5d2896f1751081e10483e71bb22c6c05e87791a7e389c71a87811cd20e7c5d58bad0dc638f47258e611cea11b42488427188e34f47188bbd1ce210a458c891b0db21e7446e8d51174a35145da87cd041229fc5d985d51f8a37bc5378a6d0b6e386c6f489e1203e3d5c7fa82071e0e3c4c7948d3b0f4a0ee45d68ba505121f3453f8bb317ee14341fd803d0c321cbc1fd83ed0692082a1dccef11df63c3c7928d411ea23d8c3d987f11b72123c6b38b1f11562e74246854109350d6614481810c1a274a105cd0306b21352103cdd9163602f43bc8d3f1c6a1e041cf8e4b1cc239d4236849116321b643ce88dd176617547e28f571fea0bb4294840f149632dc6f58b9f0cfa3bc477d81e71a761e9410385fb0d3a1b7420586a11bee35047a88f630f661fc46dc848f1ace2c7c4558b9d08de35b2103cdff1c02081c10583b9077e14925cfcbb30a1a0fec01e83090c3212841a443938d5e0bc21acc2e50eb108260d8891b1c36376458d80bd0ef234fc7138e350f0239a41cf8bab175a1b8c71e8e4b1cc239d423684911a8a37a47ea901f1eae3fd47c08c871542359c5d98fc5066617545d28d51188e22ac69e848d1c621a745cf86dd1ce2102c2148efd1632079c78a8d3b0f161e946ca8d411bee1b6478786a11e0e3bc4294835906a6143401e8deb069218641c9817b1bfe3d0c10486ea9237) (ReplayFast.packedGroup 6 0x5ec243847f1ae602ec2098bb3051206041528da5166618640be8cfb0a1605cc56d8b2d071a21546a58bda833f23741c68d69121214aa0bdcba900ca2ed45d58027186e298c44080611b862ecc3ea8b45139a18345d280350c1608ec030802700ca2ed46e18bb317522eac61b8a630faa2d144e688810c1612e43068ba5006a35cc0d980bb082613540cf817b090a00dc397423b9ae606cc209850b07fa0a4465b84850bb6206401b8461037501960308035004e2eac03287c7175a2ea46018d730475052e06b80d880cb01845d28035070616445d589a9068a02ec2098349168a2ea429488dd00ca0264155875f1c1a383a032c035174a052c5d98bab004e01841c18065068a0d245d4834b18062ecc1c185910b62157c2a486f108fe29ac24381b28697380c46e85270a32104c05d8591175a29ac0d982ef090e23fc23f8577165a2f6c04d808f06960e8c1c6434b8a56330430c83588693376458d80bd0ef234fc7138e350f020d146b38333188e34f471884830f0e00d42098ba50176052c7e28bb3004e01841c180650b222eac7ab8ff520422ea428c85290a4e3c1c36c83510a4e146420980bb17660e0c03285910b620d246388099090e0d2c5ed43498b62149c6018519082602ec5d9838300ca16441ab8bad0b6214a446e85270a32104c05d8bb3070601942c88bab1352122c24f8d6508fe0eac2bb809b165a0d2437a8aab15522a943a78a870cd20aa466343578366121c175847f0aee151c5968bdb012a0fb452282cd02fe1d9a1a8ce030ca22cb47a18bdb0132023c5d68e3d177a1b8c73b846d09221e7c2f38d9d0d3a1b5c2148b191e263ca469d8f4f1ec61ecc1ab83830b222eac05d84131c06146429380650ca22cb45ed8099175a026c3a988dd1352127c6b2834906a20aa443e80f900aa14a446e89a90dea14ac5558aa9154a2bc441189510a121d3a1a8c35115ad0d5e0d9839b1ed63de4247896d173a126c7ba8f5f1e9635047928f0f1df63bc4286861906b10d465558aa5150d0d2e23f8577165906ce30685271806146420980bb0eb226842548dc1165a121401b804700e603e40a2829d03650d262bb8b2d0706104c1d5809b11921d645d5838d0cca10ac53c883f07820ef43a68dc118da2094147829d05810d160138d7300c10b3e4828900850b116423081c183862f4c0e0427d86ae34f2128cc471a79082e7938d408297009c0308bab13522d4c47287ef0cca036406bcaed0f321e6c4748dbc80cb26a4440843117662bb44728ae080c300d40138bab04fa2ebc01a8027175626a40308bb3028214345d28bc311f6082c5d780611766143401a8ba507f600f4395815506962f0c18a88fb1756009c0a0861908660e0c2c889a919ea2ea46018251050a1c7c0608ab705ee025c10d838d14421ccc32786890e5a0bbc460814500ca12a451280d7029607045a3846107b21f1c29f85ac850b009c5d58baf00c22ecc2868ba5007a00d41fd834b175a050430c859113522ea45d7850d178600f41fd83ef1b9e0a24263860d13b5082e56b8bab04162eb44488ba884fb2ed461b8b450faa27345d78a57176614345d283fb007a0d2c440861913522ebc2868ba517860c5447d83fb007a1cac063828902d603b4398872f156e0e9468180670e5909e65d2803d04f9082e5d78bb30a1a2f0c18a88fb07f600f4395834b0c320e0c2c889a9018e09e41058ba904a207640eb80f884fb0a2439742798f8e2ebc21983830b2221ec5d4827910ae1714203877b19b109e65d7850d0e560a4c31f84c701da018c34482f115521832128c03d1766143405d841304a2073c0e08149156e366404a82e50469094620980bb1766143459b8b33012a2adc0a48811072508d626a8bda80c326a40308dd28297025c10d83af099a08d40e78177037e0a4441e40d787060a4c31f8b3f0e62131c5978d0310320ebc09e806718b22ada030c03504f2009c5d480d7180633d45d28baf04a20e0c4d488ef04fa01841ef83dd17863304570888114ae20e441a8a2300990186477827d175208ec3cd8cf5175e00f41fd83830b222eac0308a570c8a0bdc1d1865d01360eac09482ef0d120a242638ac910320d140e283ed01462ada030c8ef04fa2ea43cd8cf5175e00f41fd8bab16a60e0c2c88ae119822f0c39583ed062a0c3c0a582930c7e2cfc597806105260fbc1ee863f098e340c178812317d5052e14288a7158a10f41778cb719ba28944138219105e028c0a58c590fae053c3e18b88850b2ea41c682f707460a7c55b809b043208c213ec383113a0fc406283ef178620e4660883514ae2b8213cc0d7175909be40c81c081af2e945d780271352374c5d48cf511de00f401a83fb17562d4c05c82891082258c5e28ccd029e2b840e2888114ae074406b42518a522ea2125c5c507e508ee2c8838318e20bac209809919d2086410d86fb0b522c02111c79b1a6e0e32104cbb5067230da103cb9d12d9077e55c80f082e3241c70c4141910210c461b4035806a166401389a9028236ec50488e51b7e035435f88550d8a1b1c50086f515b610dc19c8ba5083e02641508cc10c322ed41448b3306a22cdc10a855307160e242a281de828300d42cc802717562ebc5d280b9051200f404c82a1028205c40138b23174a2ebc01a8289007a05045d9850d0542026447780b9042a))) (q (q (ReplayFast.packedGroup 6 0x2ea2034c069050511a65d28d5108d126d65da8c1d130a009a4d1cb2b15ad268659586f4932f006c00c801d13a525467948652923327044aa47cf91ba38520f3cefd03ce3c3c32987cf07e115fe5da84310b2215fa487cbad17562ea448c8059130a2ed43088ba48f9f36b43e7820a8e6b1b64779405989ce016460e802688ef36b47ab87f118422ed42c88bab20422ecc7e285d50862143466c8b9d08ee3d0c30c886d042e243c64f8d311e963f24205881f1ebe2fe40a78f750e6a1d2a48dc50d1f8524665d28ba912dd245e4468b47192d24262e1898517692416612871a92030c646c348ff9e0e1b646ac48f18d3a36b468c89dc91c30c4c6a648df87ee241a39ac9a31ed9190e334874e891338c45de43cd96d6190a1c7cbb308622ebc5d5850d0e6a21b40a483e5079a34cc1c7442589121092459c8e515b505ee35f817a8223023c08845758b2a128c2ba489d880e1cb244ac4f3170921c619183ef080e31523adcbab103e1f243ad874a90df23245a28c1090db23245a285ac907b0e0c41e485188da124241ec4130f750ade4da82b70bed20e6519887b117a20aa2fcc6bf0bf120ae27788710c66140a411cf7509351cb605c872c8fef063c13d47f596323c4a040c21b01011f9e2518ba2801328d400447d39682236c45787f7172629841a347cb989e17723e1c86d16ca0b6a14ac50109fe13f438e8623052a0ada2a3cb410a8d1eee2ca8b8c8f4b1d8431140c99afa03223c9c40705120a0a3c4cbad0b2a086463246978f8e23f42b9405b8d2e016a369c76910de0a4c55c86d288ff02d423f4495975e0c4c24a47878f8e23f43fc4779968e1c223a2cf130f162ebc2f389190f7620ac68c473f977a3642261cc350985149652c85248347068c2fa472d85120604702471f866619f2379cf290c791a161c186f282ab00f41fd87308193016401389a9174a055434289a911ba1dd452d88b705122ea406483f88d0b33d446e80d882ab1cfc3968ba5175e009c02c8155004e26a4396871f0d0a0e8c5d54155975a2eac3a28ba918060aac0aa8d4c8e8b26a46e946b5880e1ad239fc72d1352009c63b86c50e3d1cb65d2861117511c7e3808dd48de716442b4405989ce0162344ce210eb1151e5288b8489bb28b4650447f812a04420a9c15317650fc63208d8e86f33d947bc4377808e18da1a8ca45185d01662e28058868f2e5c1fc42ff81322f6a0c6c3f705fd016602c8027141235720bcc6c507f105c65b9889481e7045c08d811902f103b65048cd500c7312c39f4059974a2ebc0d8802713521bcc0318799175214a428c80ed07f616c46018bab007a02ec02c8ba50362009c4d486f300c61e645d485290a3203b45d783fb18062eac38088ef01e6009c3798bab00c61c0434283a281e72eb41558155068e1f4c34181fb01760f7c5cb83a306a2026c5ed8109022e0154564899480b32ecc218850d19fe2f0c477805907b21cbc079863f051e2ae40b8890706f20ddc4ca863700de2f6c3418c690d1105c623f816f0816151c3e3814909ba2ada0aacbad0b261c0433287d319ea0fc40c68231107e352a076cbaf174a00f46bd8c771aba28b447788bf01aa1fcc3fa8955176603b42188cff051e0a441bc817080c717145d78ba5007a1bcc01389a90362374c63b8d5d176603543f9850d19fe055402c82590e5d016608b806302a2046c02c418d87e20c545a9870105ee1f4c55b8827031a1c22380c79919ca0e3226ecbad05561372379cba51752184230fcfe517123f9a2f2c5e50c3e3f742ea8fed0fce362a375c013001e2dfa372c0170026313236ec21d0026334a36bc1db03fa2d2233cc8e103fa310a248c78709210e7e1cf84908cbb1e1c3c445d1873e1e22244c5d10911194e69d87a48c8334ec7a8463d9a763d3a201c4031a7d02f605e8d3e88db39dc23645fb9c1634f22edc5791ae115565d587330aaa28545d845cd99722ed22e4c8db1b71114e4cc84528b1317144ef454196222d6a29fca530e8914c63798bb48a4b25f4622451799d22eb228ac21519d514260ed8ac489b707ec45940b3803e02ca26bc42f030a13f451f44d3930e1f2a220c4410e3d13462d88e02890f2954619402d816e00b2242c8df0f2511d64cb8ba888df262c47f442b9aea2ec20c6c14f160d033e0c680ce885300dc08c81f5008e01ca213c4d109a61352032c8e517ae1b1c3628bd500c9102e23a8bb287f3282454f43f3965a358c5df415382360474596815318da134423f4375965a2b02024c119009106ee26a810c81db33fc5d783750a1a131c0768819029a06ea1eac31507a90fc610c821b156d0f9e0c1817f05990f560c18d2a879f135c7f243bd8ee63de46c643b991de2b5a1abc39106ad08e6118807504710d5e1c7843f0e3d0d4633c88d68697397468c405b80b6328a1a4c63d08510d165d98aed115e188a11dca2d122d06ce1f783d482f728bc6ad406591d2355c16d4061941223945004035949e2eca013cbab004e00d40308ba500ca2ed461b8dc3168a1f544e6888114c62ecc0bd8c2917521464293860d036601846b98026836702ec0d98619097205f4285847f0c1605cc1d08da2836713545ed808f05e2011c07c81d70512274a0bdc061004e01945da8dc317662eac61b8a6314da22043ea8b45139a2e9401a89a917521464293860d11ba) (ReplayFast.packedGroup 6 0x259c565882d01173974236405991de0162032c17d05e101665d4852900b100d6660850d006a2b8202cc05900ca26a448784e703ba2e940798baf17661434032808b07da2f0a045c0f3175205e45d78bb30a1a26a4487805900ca139c0b689890362022c28c85910c32097c4d4890f00ca139c02c808b01e62ebc5d9850d0c3205e42c88ef3175a2ea45d586e31c7a376458d80bd1c4e38d47258e6113ae31fc6738695191238c45de846d1596002c3c1865d1e0e3c4c3c5897b1eae0b3c7c087c71f8a05b48108ff513122f5c4fd8f43083e179c1aa881f0786187479487ab0ee6367447881b284bf183426a803d0a1a060412c82750ada176c200872e81e72e944d4890f00b2019427380f319822f44158834881e726a4487805900ca139c07981dd176506ce7e286411ec63de46108b9d15163f245fc8f751ebe3d0c7a540f382f201942e28f070db22eb45d586e31c7a376458d80bd1c4e38d47258e6100161e0c5d489d700ca05e402c8ce70d2a32247188bbd08da12443cf89a9121e32cc7c084e713060d245738af103ba3f144c3838d12f63d5c16787c702da40847fa89890362060413082750a3216442ea80f3142a03e47a18ef11b3a015402685e715961a747898d191e523bec7878dad07e23f545eb860f036505e602c8985176901660328bad00b22eaa032c9b500ca0e3c0bc897b01922ecc28689dc82f32ea4294838f12f626a44878d7d00ca33041c789b501922ecc2868baf15c228b46b98a0911662e940bc879b071a22fc151857d0b4e097c53d83e90a6a0faa0a8c82502a10e3e477838e886f0e3424382da871f35f401380651352243c1c78baf0a1a07745d9438f80ca26a44878d7d004e330457082b106910d5624f8aab154a324c1d54349930e0e3445942cf9306261c542429795da23745704287854a03320f3c85515ad022e4c18987071a10da032cba51352243c6be8065011607764c18987037f0e346e9408b8116367c5d989b5086226a44878d7d00ca022c5d788ef02da3d0c5d486190baa40847838e2717563f147fa81bf136a16445d9843100ca022c5d788ef13123d0c30c8f071de62eac24f848b08f605240ee8bc3156e25ec6cc41dd893e26d42c889a9121e35f40b68e3d1bb22c6c05e800b175a1b8c3c18e271c6a392c730865d0f8e3f144c48ff51752275c7c0897b1306261c7ab838d19ce2f5456b8695172e2a9464480dd1c62107c5de83ab08da026c56581011e260f0c30e878b1b3a3ca42f3869d0c7a1eac68c8f630ee63bec7878476837f3f540df83d5086622720dfcef31c7a376458d80bd00162eb437187831c6a392c730865d13ae3e044bd8ce70d2a32247188bbd08da2b2c3a28d9d0d39054e01e83fb0e5d05464338bac811726a448789b51afa01940a98ba917562ecc4c4897b1306261c472838d15b61bd421b8af115ce054405d84130a32149c2c886850c3203cc0ee808b054a087c10e8359011e06fc57e41dd8b2214a420980bb17662eb43e38bdb0136023c1ac8bad15562a9432181b2837f013408a4151936a01944c489a9121e35f40a988e5130e260c1c68adb15ce2bc437a897b204222ac5d68ba917561f1c7e28bb30a5217542c88f070db205440df85fd17ae06cc17a81dd01b906fe5d686e31c7a376458d80bd1c4e38d47258e6100161e0c5d489d71afa01946738695191238c45de846d09221e7c7c0897b1eae3fd47ea81be83bb24bc30741bf963602f471a8e4b1cc211b46b38d511bda0d2426c8b1903cd06ce5d689a9093e2aa45558aa512aa107c5138a31075624dc649416d931a262c1c689a282a32374659408b936a01944c48d7d11ca26a44878bad0f8e054c5d9815109a221ec5d48983130e1afc00489ef071a1bd40638289030210dc45985fd106e05b457882f50c2a382428d852d081e24042038b77050637c40ee8297000a34bc63189db059a0d540454153931a262c1c689a082a32eb443d8983130e31fc35f800911ca0e3437a89fb116617f45148af115ce18545d589370f8e215c42c8bc116962d7c3a88df115261d02032cd7d004e28b44778ba500ca2ebc01e815313522eb45d4890f136a35f401380c90a521464293806502a22e945d7803d17561f1c5a28b9114da29bc6bd83fb03660a2439780f282a32eac5d28baf007a23bc3e38bb308620a1c5d28baf007a23bc21885f91646060414487f309a206cc1f281bf0e5e1cac2bd8150850f03cc167838f07f606cc1ee872b0c7e03c45ed88b9157201bc1438ca902dd0b3e5d2803d11de28b45008c770fe60354144872e82a72f0c19f87f3140105460a88c5e80cb2eb46be89b501922eac3718e3d1bb22c6c05e8e271c6a392c730800b0f062ea44eb89a9121e009c2948d5119ce1a546448e31177a11b42488ba511de28b47838fc517661b847fa86d909ba35cc6ad81790f3e359c03286c71156123460b869d204234647a18b190bce3c4c794863d0f5a25b429484dd11de05e45d58bad145a356c3638c17176610c42938ba50a3213440a980d5141226a41f283d110da16b40788ab90c4a1cec451838d15b60b3c48c496d92da37b426c496d8db23c1c77e8f0f1b5a3d2c7b28f79091e25b45ce849b1eea1fa447f8d4d1de128566d482a50172277e0e880f89073236c5d687c71071277646e8bae936b2eb45d589b50a3e)) (q (ReplayFast.packedGroup 6 0x436385a10d8a1ff45d280d5101613fc16684a30e8636bc09f8bab142602b403e881084d32ebc57688a50fde282468082690b460adc14a87b10ed1204640882f096932d0c5d54b3d8d8a1b1c3fe88988b471b145cb86030b4515a62cd8b6d0ad12cd608e840d021d263626a835b131915362a681eb0056286a4d0c9a105e10b7e16882de8aa72ecc17882d70aa52cc65d2803902321cba573c41f145a0ec252fc85b15cd293655c87088b5b0bc431b85ac914b1b145cb8a4d114a297c54782ef0976182a595cbad0132228258fc7d516dd2b9e5be8baa8d231a445d54ae597420b3402680f895bf2ea440c82f102ba07a2562c167055608f2559c05512952aae36386c50cbf13cc16d85a10cbd24963f980f0906f061441b4087810e2492554cb430ffa2ce2088c117022101f65d28117130a03543628b9701e21ff4453807d0e851a463ea885b0d2102b65d287d5029e02b426a863f01e22ae46354aa5812a1cca51ac1f103ea20641728a34953f2eb404c82ab105a2cda549c8db10952a262cb897399162b62382cbaf11b632921cac70512e60e52075ca0f141203ac5d74a87813a01c41d8405195ee014245ccba9030222e22edc69b175237b46fa85da94ff38c45678e4d139503ae5d2828901d529d651688ef118e252a534c2db0d7a221241bc4fd106d0ede2cc83b68387143c57a81c294c318e46b44a55881e0bb465b4a4b99b62eca414cba5175e00f426388288f63053c149803f0f6206f251acb250c15111617584451a4128a61758b30942b3fb44f7c699151127765da89850ad526d65778ad8934f2ae453c49658ec225924d1c1171ad525d60498de08e2b220421c87149263105c2048c5e8d27359c455869291ff3bc447f490f97ca26142c8875291d722042188344910f110c6da48739762261c439486b918221aa386c4431735042604d870d0211029e06580a7046520b65d6815b0de11c6604c81288c9722345978cee815f2ed44c8864a814b029405782328bcb14342f28bae8d6b220c30545e98b6e16fc5df45e591ba143c27e8cbe824b18dc4838047053a0494086452387c2280428ec8eb172d13767ea85e4893f282c38c432191d2142416d431b97560c6c44084430e890c6e5d584dd0642127c185831d175e23ec504831b13f220b428e88a312621922190cbb5130a1cea18dc49f06360c844c489850a46127c4c38983110e2eac5d2885b06360c843e3851d0332215c2e18407055202e414482828a472eb42e188348a3b106c35f805301aa2e5c4a682f9121d137624f831d06162ebc5d58ba511f617a454c89850faa1afc416841f0d6a014c28e849f0a4625d424f830b175e0c742f4898509b925d61f8896c8a3b33f42cd838f0a3a18340b1897492db16441768d930dfd17a624f831d06162ebc5d28a0911f6148c5da896d105a1d5420f80530bd2175c36883f1096e25d637f84d508fd1c1649b8975072917a65d5849f06360c2c5d7831d141223ec4b689f901aa2e94416841f0eaa17a45d6885b17661dac5a98afb0bda1c1434b496d893e148c4bd83f10b220bb437f8d92921f025437f46b5975e28245d988af126219222f4c0530a46059c2f4804905561b3c2c98bb7022e042c35a82f0893f243c5d5849f11021d1224fc90f176a2eac24f89850e75127e4878bb51756127c2918ba513462eac4b68d070dfa2eb24d1c053054a106c4c286db0b360e3c05c866d021a046426a89a18c6e263617184ae92db2e9406a890f176a2eac3ea849f19fa1afc2cd838f0c1a106c26a85e08d6b024c0ca86b492332ed45a0891892cf236c1fc46a9975a059c35449198ffa15aa487c49f0872170c466478792f6137235ac0b1014e07ba347c7650f0d190e15286b48c470aa4321449f97662bbc5d98bab093e2ed43ea885b167a2d4c3b58a57134e15aa24fc44317662bbc311805317662eac24f82170f8e2eb41558bad0a46293c35d840102ce11dc17180751165127e24f85c303c5127e5d5885b17661a3c3328baf115e282424f462397662bbc5d98bab16a61dac31188af175e170c0f149018d7e341a478c09708ed151e4c28546917f0abc21048b998be07aa459c185103207ba436c6650d1d219e43a86b0905b23ec1858bb9140117b62f68bae8f1b1d9434b47478efa19d23a2cbb50faa14e23a0c40f00a6026415586fb02291cee5da87d5168a097a39bc16717311bae0cc85c709e91b9609c8121094d1b6e5da87d518791a965cb80dc82af051c0ab86e489cb02a423e44a185e212840258360856b1b1436d4063856a13940314195833a065233cc0a7016207a2324c737175d190e0b4837a8c332eb415584768bb7275c64445d78b2232ea1aac05305560d5228dc51b175d16b60ae8b988afb1d1c3a78c671759146e1b088db12c21ce2273cc3f1405127e3528644891b23bc5ff4137826e01ca245c5d7156511ee5d78c7f130e03ec30186488833163420c4477975a164c0b3823088032eb42c98ade83c713fc35341bb83c606ea1f8c5910dd50f0e08b8bdc871f057425c89ce86ab106c6b04195832a0b32167c8dd05632bb45278d3880b7389c718805b17550a9e46e897f068e076c45f8a6d0cf10a8e53488d884bf178c646856a8367045c62041b181760aac04c8413166d05e615882a715c103ce783879f0f1a3c6c78e89711e26) (ReplayFast.packedGroup 6 0x1b1c5d883390e8901ce5d88bab0d8e1b142058bb506721d1202bc1f5008e046401b805700e5102e06a85c310262e9206fc0d509e6170c06f821510262e9206fc685174a2eb442a84f30b862eac5d984870816087c10e80df118e1d1c26f8baf0d8a1b1c37f4747948a22740008b968dff263c3e1468589e6102c10f821d175a037c5ba8853109a170c5d5889711a613f421c86a7118e2c4437f88fb09be1a145d746ff89e6170c26b46a78dfe1a9a342c4ef145a2552205c4f30b861cb45d240df97622eb436286c7174a2eac06f880b175e17f45d288630e8e2e5a06fc18f09e6170c48c86bf174a1cb410e821f175a2eac14482a51762214c06a8855113a11442518001172e1df42438bb3123a037c0738a67149233443428837132e053c2a181c108162c940fb81f3081a1074636491d975a1df427a8a671492334402c8837029e0b4c0e084d513bd24665d88bad10a6210c27f8baf09fa2ecc5d58b530ed21bbc46d84ff175e13bc27e8bb3115e1404504873891cf110c2e18323064a101c31547478512214c42a8c81090e1d1c0a78bb309fa2a0221dc2cd087634ba279cbab0d8a2ed436384f30e8a2ec20e3c1f1029a071a43fcae5059a07b426a4871976a261448c486b92be25e242ecbaf141224120f6cba903060aac02681ec90971cf455c8730906b164c2188bcc8c27184c31883308faf2a0c4d8436b94c62c4456b4043975e252c4ab833106d6010a3e9c1db03721f2e5318b11150915be4d4894a8a4b23b429244c3976a130c2b746d582d2059c36a47c9883e36222d5cbab1312261c2d587d70ae51c5619c85a28dbf28cc54946dd829a07c40e046d7976a2b1c61b46b9830a28fa1aec41f06ba169a201c4031bfe02f458d8dd9181a380234bc59b16f5143e5d9850f16090fa65d2803f07d11a163e48c9c87df239c1f746038c0629a2031c06317610d26192887080a30e345304011802201420bcc17906911a0e34b8baa8617294c435415792f6259a0a9c1531749003e007815683c70c2c0f1403589fe00d20aac1551749002643f80088c571a145da462792fa355a2e7c44d04322c1a2dacbb50e1e32142b54087816a021a05fc38b043e02fc510453d975a1f2c3a8410985520422290c31f12390a8e4c582a2894b26043414447801e1b721fcc59907590fbe3cd838d0f3203ec5f64017802e2ea41f6885d174903de2208bb2813b298c5d98d0b1b0a2d043cd8a4b152a2a5c36b85ce8053039c07b84a4804b256c166401787ba0fb41f788fb002e009418a8baf05ea2ea46c483f9088e2ec200bc3ed07ca266407b820f0052266407380f7061e2ebc1ee83ed07ca0fbc47d8521002e2ea4000801514de02742e48bb08a4326641878baf00522ea407380f7068e000400a83dd07ca0fbc47d8ad714de02742e48bb0888f2ea46c486bf1466212c10a8bb487f32ea451982170b6a2ed45d58bb10a72212c35c8338876f03ec6b9420797663f1410340179752085c00b819b175614e45d8409d87f20bfc04c809c868f26a458885990a79005e5d483b717562ea400b8ba9053e099c68240178002005404c809d088e323c00b8bb115ae26443cc8346888f1d145d843b785fe1afc5198a93176102765318a57176616641db86b5013a18da014cba907da0fbc1918325088e0c9419183ed07ca00a45da84431069111e4cc891e87f30aac5b7402980520c941918998859f2c445c140798b321832014c8fb07de0f941ee8ba906262ebc01480791761050e58882ce80f3261450485f901320aac5ed8b6f175626140b087d516ee08f4118807f088e050c05582f102521f4c6798bb280530c4c5d7832506460c745d483dd07ca0fbc47d87ff05ee025c3998ab916e62f6c4ba82ab00f201540148ba5069e2ec43158bab17661f545a289a716ee0fe436389f10dbe189c4e089c30a4233f438a8b7e8dbf289436f83b105de0bf44f38b7c87f32ea4155884b07f2066457386df0252279c0ad8e07047a26a45ad4b7f8c6e1b3a5bec4ef12a52dde2cd859519f92dce51986bf10962ec252fc75d14bd03b61e280ed1761020e5d28117010603c25b7c09918a12d7e52b8d1096b707ac58a8bf284bf097c5da42d185a20b725a5cb090ba51fde2e387f6919b10e446646b7871a0b6c47486b711091a2e03d806f046501de04f8077046506b63ea8b430e1d010e0218340826b2ea4152868a826304c409a812f0c6d06ae0d681ab0e610a86150899904ed05ee4bd817a877b12dc09f8fc31ed60ef25a4c09f00ee08f214aca6305292c560f5802b06f52bfe26a824316592ac635f8a3301b928e65888bd7077125ce4b98ada9373188c452cc0703c922665768895807a2eba390c11f0e4121b627f8da89023295c69247ef968227723d8cc2705991d0e43d8b1500111c365da83831bbd0b8e1718c748b471e544dc450990da2eaa14acb1111de315a00bc0170022128c2ca83aa84d32bfc51c40ad9932129203ec0ad02ce2eb428f8443172e1b1c2d086c50ffa2ec45a088a70a8e30fc03e850915de0bbc5d584af0ed62f1c25d8ab0815b1b1c5cb86c5015a2ec445385a1187e1424177865f0e1902b636385a10d8a1ff444c407d8d8e168459e8167175a1f840ae81630a3e110c0c286c70b422e5c36287fd174a2d245c888951762142445382ef095e09a45cb88a7030a))))) (q (q (q (ReplayFast.packedGroup 6 0x24140b8445597663f142ea8a0d0fda11524d8ca33160514b620f8a3302151066296841893230e3456b498b9a060d824bcc0b91749100659284ae82572ea436786bb025610023ceca1301e11e2e3c5879d19f23c4a4bace2714fd0b9e16684a305cd19f6673867c854f339c1288d9d054d259e2c88383137d16c62d885b9177d257e02984150215255e22d84650381247e08b808f0229032607d80c8923b048409983b4923337d4644490f81f63282342c68508d915362a68bb2854f2eac713805b042a0a9a0a3c435028d241643e893690972ec42fb8a0f109507ae58a8a1b03d5113e56c8973089d1d564c483830ea91bde397812d0ded237e2188c1287fb0ff446f464b8e5e131c325486190c2293407848f1976225ec2fb43f18a520fc2474ce4b1cc1027e78386d91b8d01d603a809f0761239e09a8ade8c8f21d442b403b83ea00ec32348d397621fcc4c289fc906f2eb42ca8d4e8fb72c444778ae08fb323946c242b191ca0ac214cc29917691f061c1838712d62ec2387c59b0b2a1c3a3bac14f1035197e302865e8e47012c0fa81ee88032eb40b38b15080211dc03a85aa8e071c0c5d4471d84b62552381c52906f519c65d587d50ca9196644084e11a2519261c684dc8bbf01544d4837a8a9b1c7462e87228a131dac3e0450791ca2bb44b944878f32121a138c2711769137658883b8899323bc1b5415995ea20da0a3c14702b1131627d8a3e85a70b4c16e44bf974a02e225dc8ef1561111647c833087ff2eac42d850886b730845fc867109b90d1e1ad84bf098a2cb21a2c8f1175907964728d0a834307940d0837a85070a341414161975a058428b4321974a0a4c01e8730860b23ec1898a1885973f743f18a14832b2ea40b3851f088a02440ca854c859302ec06a89f6858b0bc430682e5176612bc5a08a570992292a15fc43f059a128c16a8d86857b2ea41758346857303ec6d042998b22177a114cbb30862241c23e419b930a2ebc457819b0fb61f6447482b9175e066c3ea87db0fb22d0c3b58985115e295c54782170f9a2eb41148ba505322ea215cc06110ba282430d8649124e0c8214cc7d50fb61f6447487cd175a085c5578d0a84ff025c3544229975e22bc5d288e914ae0d143cb822906422ea4177829f04fe0ae4557870318ae166c54d89a909760a6215ccbaf00c2282449386488533059c253419b975e23940cd4225818e2e920cdcbaf14122d0c4c28baf174a141c0cd88af0ed6295c54788cf120a192415c82bd05320bcc3358224857b22bc5a1876b14ae2a3c4c282c915722e9416282cb057a0afc1ff80608597196424e42c596860c14457876b14ae2a3c15c8985059219ac1798ac3058a2f045a18a570ed622bc54782b9136e0bca0cdca57167215ac5b382cb175a1dd44228ae30b86066c5d44507818e369a164c2c5137a1fe416482bf0a0d22ce0b184aa848b09142b9486393520bbc1ae4853976a2944688462794ca189a41bc8e5103d02c60588cee818719fc4e889c88023030c0198010903f1e544b9480394ca23dc570407180e21f8603f82328efb1f845fa47518b76106237fc8f711f2320a37bc4c70dee21da213c42716591a1610a84899756389c24444eb842e1f54275427194ae09c2333c1811b5116ae5ad815d05e11546516853792f6018219ec02917510a9e5d68e3d0dc6346a138cb430b69063e3228b8281d32c2c5898936805300a45d840df8cea1d74401857280fb199c334875080e710bc28f89ff0ef900a603e86ff031e037c13884d7085e01cc5d6851f10a6210c06a86bf0d8e27ac4c280fb13122e945da82f9054a1cb44ff8591043e243c5d580290d0a183420581690dde13545d780f915ca072c4ad82850a6e2bd4382881f0b5501f637f80df04e2035415388370d7e2e9403e872d054a10bc28f89ff09ae164410e821f0c1a102c26a8baf01f22b94030804701d20bac4ad841f164901f65da8bab0dfe037c13884d709fa20dc5d286bf0e5a0a9436386c5085e147c4ff8073175a214c42a833913c230dc306821d043e154403e84d508162b945d78001067a368241bc6bf0dfe037c13884d70b4201cc5d680d5174a104c152842f0a3e27fc4d18bab13c21df630685ad09aa1c2602380f8854f1bfc13884d700e62eb45d5870906262ebc2d089bb14de0a9a384c073175a1bfc1388bab183a10bc5d2872d043a087c2058787175d09c65d889090b8e2e9435f85c3176a098412c80df0dfe10bc28f8853108603544ff8271176224242e180df0dfe10bc306859b0db62eaa138c4d501f2011c1788b33083e32845d7803d0d5a2eac3978ab9186e2d14507870904e2148a37fc85317662ec437f85c30d8a1b1c43846ff8dfe2ec45d98073175a1df44b547fd864a29123bec44317622ecc0398bad10a6210c5d2872d1756087410f8b5308161da43778baf09de2824196474786261baa37fcba517621bfc2218909176601cc5d6885310861cb45d5821d043e102c5d786c713d603ec3b08cad06591bfe5d8898517691a164648b210ea5130e5da8407098500a628f8bb7005116864738bb48053147c01482cd15ca013408b88b289e705a42ee440b89fe137c35c407d80e62eb4429884310aa1b14363807d0ffa2eac5a18aa918321d84205407d8d8e168459e807c8817200c32a407380e608545d58bb50d8a) (q (ReplayFast.packedGroup 6 0x22ac317404f9bda100c02783db1c7a2eb467385db08a21224428404f809e2ea40c8851f14ae2ecc27d8a6f14da22040cb8ef303b60c5418986ea862b37145d841db832229bc0278ad515a629b40cb8ef318e61e3c3b38055062a26c430141918322076c3ca8e691bda100c67385db099a38dc1cf8db31c4e29fa0edc1db1cd237b42018421073e389c6d98e3514fe339c2ed43158fee013a0edc1971de6013c0c88ce70bb60c5457a88e515c626a40ed87451761076e5d481991bda100c2ed8e37099a17fc14f82150d6e24042a081da8d6f37b45d48d67115618bc6a845ff8a9e122442843159bda100c26685a700b621420c8cded080609f471b84cd032209f402d8d9d19cd06464288e2714fd013e6f6840319ce176c26688c11bda100c67385db099a23143de81971de62bd43ca85ff10b61f546f684031aa2339c2ed84cd175222ac3178d670dca1dec5378d0710ae0c54388871309221adc236828910660fec0278ba90ef6341c5d681671c7e1e5457a88e50a56298c52b8bb31102064425546e58f2a1b92462c5a70922016c23648c19b3a169c248805b08d922a65638dee8efb1dec3be483391ca18123decded0806339c2ed8e37099a39a41cf8db31c4e29fa3c7cded080609f471b84cd1cd20e7c6d98e2714fd1d9e7348ded0806359c2108333073e176c6d98e371c4e29fa394c4131bb9064625b8de3032102ce03b80b28e4b1abc40c46e595ea239456c43159c6e2b3a0cbc1971bda100a0cbc00b1c4e38d43c0865d14fe1b92068c033032e0c5406846e599ce176a366c3330d35169e71b85a68cbf258c3fc45a79c66120a2c2ca570d9115d622186b88ac7059c618454f975a38f437188e88a3b0b5c36644cd801638dc3c041c78a1a071a228ce371c96272a21dcd6711560c9a210c00b0f02389c71a43db9c7a2eb400587830f021b8c7148e34872b1e3c372872a867b072425542d982c61d9a122c59100e5086e47f8bae83db3f143d687731242081a0f0c8ed118907065d482a902d226e20d8cb0f072905b6157858d0b721082043c33d14c6021c5888bb1036223b40b641b1867a298c58886c511de26420b6c16d170e2eaa0c5c6dd09a905863f48c0e82b7062c21d4087810e2e92053c05307b5021e0538b97010e07840e086bf01aa05840ad8bae82c32c9c64681b082b72ec45938b6b175a07b40ad81611751056e2e185a70946056c5d441ed96d62da42cd8a9f1751021e0e080a7164e107c2098b970a3a2aac2918a131612021c2a7838b17620b64504843d175e2ecc0a484df1151021e20980a708362aac5848b270a3a284c20f8523172e23040f081c117562dac5948b1d16c62d642cd80d5010e2dac0b08ba8810f086c0438aa517622ae4504843d175e2ecc27d8ba9165620b40f68baf0c9e00f439541ed92aa2c340f684e884371afc2098b27014e2e5c00081c116d62eb406a82cd1752056c5d841ed90b220cc3a641e196d62eb40e080a70d7e2c9c5cb800110622ea406a8d890826056c5d841c1814e2dac5d686bf164e323406a81e10432086c5cb86c711ee00044188ba91b120d541558ae5083e104c5098b11022e280432f88c10fda136c486895519822ebc0f68031038107865b588cb17510706327872a836323645d84143870606c2053c1c1014e2ecc0a18761175507063cc8a3882872dac5d68b29163a323406a8ba90556050c10d838b154a13345d58169010a20fc392414396d21afc5b58ba901aa029c0c285c317660be40fe81e1164e166c0e08143175e13fc26f8d7d09e907065d68ba90aca158c2288a0d1762056e6c4880b1499029e5298bb101aa166c5b58b69164e1afc3cc82f91652323405384fd0872170c5d880d50b362dac5b486bf05f22eb404c8b29191a003410d838b154a15d42c28ab90af228740ad81851751056e5d482ab0a2e2a7c59a8169083a070466840a797522eb458880a70706128c6c4880b1499029e5d68185055613f404c88ef15c628840f8815b014e1b740a687290f721ef41224a21855602640d88b37083e284c6508baf101600f426f8a2094a71e6451c4a4d883e3422510cc610599070662f814f0381287652f8baa942b1bdc0a6881a941b104c54f46ff95a61bfa4fecc8f175126fe5d4829f042a06644df4495961222bc24a49eb8d7e1b7a4e8cd431769191e3e388590c8d1c7638e894a8d3f19ac41089d10d3d279e5da83390a71266e5d5866b1a8d22f65d687c710f622f23f5c7eb1b59234646882b690572ed41c185c10ea50c2e46d899b06151d5e0478a8717b5017602e8b568e2f29b432b43ff94b22eac3228cd707fd082e6d6820b19f21d5a174c2e918e9004e00a80130b8a2f62281cbaf15f61c5a23ac8fb063a0c4c5d78ba909de140c02a89e7128220ac2098475050e1ffa4f3c8fb063a0c4c5d784ef1622255223ac8fb06262ebc18e84ef0a06015450e847493c30c4c2e084f493bf2ed43a28c8d19f927260af84b9095127064cc8165059926fe5d48bad0a3e04aa087c413021d1f86620808d0fc126f64d4851f01b126ee5da897f0db526de1ea82cc914b22941bd486785ae0bc2165cb9d05951fb64778cbc8c932d7459d45a7802e35320edcbad088604aa0dcc1db037219221afc05506be169a1bbc4b70972135420980f916660dda29ecbad0a7a21f44334171926e) (ReplayFast.packedGroup 6 0x16045df41618fd205847bd849b091e0b2a132cfc5176605843f48bf91ef63f246eb4197810e097a09fc4fd0db904f61668827085a04e60ec84aa82672c4453a41239af6037420f87188243184c17940c988621832011c383176212ec6b38d510b4e2e9421d87671fea30ac06489a905ca2c446f680230d9222045db816309460bd41ff40239faa008400e8db11aa2169c3108ba511563bcc5d781971e860e0c7c08c2b07120e2c7ab802318760f8c6ec83e713ae176c3008483024604845d285590ac21cb2090cbb70d76058c5d68e3d09461a8c016846d1e0e03cc67085e70de61eac7b183bd204215742b3872c81930e0c5d888ef185603246e98133027204843cc8123087a2e5c1c680dd083e0eb404d83a31755048e5d28c2b0c1615642b0872c81932ec40ee8dd317521e643cd879511de03245d2813f052e2b8444c8cc117621e64477813d087a2e5c1c68b8f0c7a0f44395813b0246188c04d83a3175504f61c18ba918560b9409e87f310aa0f8209ec89919821cac09e860b0ab2158439640c99ba61e643ca8bb10f3603245d488ef04ca2ec40ee8dd30f3235fc21e8baf172e0b1c3f983e107f62e92163cdd3176210f41c6879903ba0b945d8843d172e293c3f68d7f174a33044778899171e1cac31e813b0766026c1d18baa84cb164417286db05ca16445d881dd1ba62ea40c3879911de008c00e87f31892284c1da8b2502520f04253860b0136025404c862902d222044138887175a22b4570804d175e2bac51183d507a2384429186c5172e213c4248a31114e2de436a85dd0bee0994163893707ea1a5c2f886728db71bec44386db0c151bee5d488ef0db6182c4408ae119822e945d7803d0e5604ec3ac413f91de220452c8a4f0c8a2e5c2c882e50c1604e409f80c90d762eb43ef86db0706037420f86230136235c5d546db827e1d62329c79915b118f647d841f07ba27da1e8c8fb0fe60f444fc45e192f21782311c3ad18560eca2fdc2a519550a0e2d982828bd72d4c5d845bd90be21642f54235882608d20cec317033a131229fc9850a7d05860b08bb08afb211c5da41c18e9207043a7453191560c9c3b386850e59147627f89e087f33d5c21543e399922fa21e6c951016a194a01cc3fb00710d8e379863d016b33e47874049882a0122049c09300a6135405a85ee86bb2ebc1b1851c854303545998ba484ef2e9427882770e5a2ea213bcacd06220c5c662402b97520664548802b18e507be3a486230af9045608c8708814b24e449a8738805f2ec41c18bb5070e00bc5d98a571682029410b880e814b0e1c1c187bf119500be1c08385022a2bdc06982a50a520bb45d88383176a0e1c029841b06ba1b6c01780a50db617ec5d883871bde2eaa052cbab168a178c052815d0b7902960f78c310a622da45d682a1013208443a083f9063e02944c5402f8db60d741c08385022a2bdc06982a50a520bb45d88383176a014c20d88cb04ee0f8c1e683611862057401746db87062ed410b88cb0f9a2eaa1aec5fb07060e1c2cd835d175517ee2948383176a220453189ff0b7a014c1528381070a2bdc38145bd8a520bb41c280530836058c017899f06c1045608a8bb107060e1c2de8383176a2ec41c3888114c60cec2cd86db175516f661b8baa822b0e140b1899f02c60e94029883b174900be0b183a507021bec4cf8c1f005e0a9417a8383176a0e1c0b38bad0a520bb4029841b022a2ec41c18bb5168a2eaa08ac7bf11020ce45368a630fca16f44d08a43011e0eb468181148b5716ac2fd8ded0cf904de40c813705e11fbe7a18bb11faa29f23eec6170aa51f5e4528ba88f7b149c4ac4779967e1de23ddc50d122d1dd614987748f1f2c24395478b9756149466b82db0ec215ca01cc03910ed1d9e4eb8c888e27275c69340a990da02a45c54711968226145c24619975a20c430c470b8b220bb46c945d38ea62eac464876b17290cde5848337175e186c2e946eb941217b22d1c5911752059c04c87bb047a04a45a485a28dcb22bc50487388d6f28b44c989f687ef0fdc1f9447d88fa306c23c469f9c8e022a34ec98500c101b60368dda86670ccc2fd8ded0e3d1a6e4308baa8d2b21fc5d443278d9a0c9a31ecf2b0c79190679586408ca73cac329467f9e521902324cb190f1518be58c8f148c4f2b2c3c5446d9cbe11b205ec0bd1c69188605e8e36801702f400545ff954e1a722edcaa71c6516ae67386948b4f339c34d433386661a5206fc7dd01bd065604b81948b4716ac5d4459797922702262c42f098907f60fe87d6857f0c1c15f41e194ca07820b6c41d02d9150627e8c00899b26fc5d64013843e004a244c98514d511463248bb488431fbc5da41ad835a2ed2201c3fb11a50f6e5318b84861b2d3c57c42cf949e0b3a008c30d00210d7e5af8bb485b305fc16c435d8e162ed2128c67f0d3d064e4d4835e8323238c313412b93520d72007c193001d016e0958ce70d3602f412884cd1b3a169c02d8850825706445d4804f176a065c77986bf07b6341c472879515ea0a7c10a8181097e204c2e185971512168c4d4888102550f6e0c88901175906466a88ce70d3602f42ed83db0322169a1edcd5119ce1a6c05e85db099a21440c8805a873f236c50480fb0bf10c5631089131222018a189cd67115618020edc5c111c106466f68ba91ace))) (q (q (ReplayFast.packedGroup 6 0x9c45d64297974a2ecc2c880c903161b52138cddd083e23bc4fb426b976a178c224859b176d095e379873506c509565da8bb110e6261454e8870849f2ed43ea827080d701ac1178bb0835b2ed45b581ac845f2ed43ea8a57084104263728bae82031a540848100844f27fc26a86d48417284418640a19c4e1362035c775042a2ec45d6806b0416121c3ba8ba5044e2eb410b80550141089e5d78535044d028658888ef006a00f421e848d16a6293c3a781b909ba06fc21b81870cca0e8c15a8779013602ec0f8896680d7082c2438b11149e1dd410b8ba500aa12ec24688ef045a089c21e8035007a2e5c06e841f127a289c518822f037e0974129818510162e2c050824f00d6042a127cc39081508be33283a307a22014400881d091508ae31089750d0908862cd860a84172ec41108775041608545d64221975e2bb450488e5115e217439c8221044e0edc52d83b712661e645c14227975e2394576885d044222bc5048739126624bc1138a5b14b22e5c34b4227975e2394576885d044222bc504884507d100b60c1802c8417082c5d28d4d04162e941ea830f1139082e25d8ba50416202c27f84430d720c4444e420b8eea089c1058055045508b642f8aeb093d08ae5d28a45043e209c117420b849e095c2848e271f0237b412a87190c6225c40ff86e300aa3fd414b8ef30456296c52b8a59204235ec105422b852e3bcc7fa88ef00aa22b411690211f0237b45d288ef0dc62d4c10b8e27041625ec51686b70a4a35741e08e1105920b6c50587610455082e6a885a71ace2e9421d87670c4225d4342805b054e192477d862f079a376445589d7042a09741358e3d01f2136410581170d42143430f8dad1f860b2a116c8ef130a1e9470886e6844f2e941138d4d174a089c1ea830f1139089e5d282271de60a5c40584ff08861ae4188889c844f1dd45d2822d0ac215942a584430896089c52284c2845b08b43ba8055045d0a5e57688ef052e296c52c8b971b4203744a181dc852f0a5c3a486531286243a117cba5148a097410e826b0302101c07c85f509460b7c0f884d4845b1dd45d2822710160c4444e422791de2e9401e8b53042e0fe41138e3d064225ec51686b707a614946ae83c11c220b241178d7b037e282c1164321974a1c448108ff500b61b8c6a885a708761d9c31089750d0a189c02a8f8111de085c1538efb0c5e0f341908a5b14b22e5c06e892f128e250c78e8f0703ba06fc787865b1b5a2ab46f682cb1236082a190cba500b635442d3843b0ece18844ba86850c4e0a9c77d862f079a3fd4477803d00aa37b41058cc10a1a0ca45708fc31e3637ec2c58a71059508b63b08b0b045705c43c5874b15720c82113c8ef042e01541158227045a377437d852d03ba036406e8a13049a1e643628b97107e1b4c322888b1aed0fe647787951a4a32bc6e98a5912861a92105cba500b635442d38d6708761d9c31089750d0a189c1538efb0c5e0f346ec8f57115600f44eb8e2709b21a8410586411ec61ecc658835b07f2097410f821d04a609ac0c080f9060e2cbc08b8f0707c63562388c8ef16a6085c4c28a57148e2d9c70888ad0f4a2bac373893710b221d438886550e9a1bbc3b4896511160bca3d2ca5711de2b8456c8941128618141f746e78dce2e1a040c0e10101021604287e68eeb2e94396443789a610da044c0891031142657785088ea702e4409474f8a3e110c28e4749849a1fea158cb1105611d0650488f08e3712fc409471990b221d440e80068e23093411788568d6f1b1435b450990b61e54284469b8d360bc2384c665130229e2381cb9702ad14760c2851c8a6b18d41db43e98bda1c6c1f5853507d11a3e10082050d1d1bee02a89a90fad1b6e28f84fb13c1028e051844683632b840d887388dab0a9425f80f88d672ed453184e10fa61b5a34bc0fb1ab50b0612082c083872c2444681c314f51a565d68b75112d19ce4eb8d9680732ebc18483690071162e49989490b15124e20f8a3309250c7618e85c1119918f6123858e8c53237468546238f2a2bd456d461395761532300caed0c8a2b62103cf4b1ef23d7c2478f750936081a0d7c38f134106960d781a50be9162e78e86008ac7162c20b88be86c73bec1b141e192fa0782093c5990ac5049631b8127024910b644182cd0d66052421646019e0e371a2fbc98514d517c62c884310ea50d8e31783628b3f2ed4563873a8a472c2c5748ada89c7164421989d089c32c445ea44b997662d4c4c380fb0c8a1e92137cbaf0a1a04b419f82d5059a052413744af807a2e920d6cbb514a206b2254c4df09e9120e43e887516a1057e25c843102be164c254446d811a045c08943ff97561f1c412857287eb164441384ae8473085c10a8d2281d702345a48239047a2a8403f807b07ea107c5168ae7188220f45f280d501d60f821fac3f5154223bc046802107fe25ec5f2898318fe20f43ac89fb01aa2e5c3998ba505f20bac34a43ff91de0ffc4778ba505922b0450980f087ff037450080d512490fd65d48aa10c222e921e8cbab16a60cac4f487750e950f066118d78803300dc1e08ba9006e007400d801913a6206c0c28187147a195a1e0cbb315da2ea40fa881b038a138c0c38656877b22042708cc10cad0ed62868cc10b3e2eba1d9ca510e210eb64c28b38859719fc3f742c78b16) (ReplayFast.packedGroup 6 0xa2401e8937004621641448cc11702199c0a781f90ff209fc38c40238cae2974570885518fa2fbc06e84c7083e24ec56f83ef0046352c09440bf97660504306829110b61e5429180bf14de29b45cb83e101ba191c42b8a0b083e28c448289a305e227fc2958c5b0ae619943da8892817f1e5442d87d5168a26144e681410c1a2e9405c82a5022a0eb429c86631a3e172c11389ff0c8e013417880bf01be21945cb814f0002111c16641c7851200f40e34291974a3434144803d0a1a05343258a131b4909fe08f866e849b3c1c0798ce10bce3bec6e382ca8343026c173409d863223ec20785f7175a1f545318b450e1e1e643cd8ac70dae0274220899f144a0bdc1778df282ab23bc1b54007800e13245d8800702aa2e9414887990f36001c448859e82ab2eb42fb8bb0800f001c02a87d502aa216c3ca827f02aa1e5400381a1052218d43ea885b049a29bc3bd833910ae1c1c15d8bb084ff2ebc57a88dd15b214ac440877b0efa215c5d682a902ce16641bd89b315ee099c13f43298f2a0ee215dcac7101109363ca829f049a2ecc21987d5174a216c06382bb15ee099c1c2809717621aa42aa8b45100e0eb215dc795053e059c2ef83b88343001c0aa8901175905565d2805505762ecc52b83290512195c6608aed1132206c5d78155034226a41dc41a182ce0a7c0d04155800e18cc5d2829107f61f54144881b029e2d0c5d680c702aa131c55c874b11fa001440c866686532ec43cd87990faa0a4415d8bb300d6295c45442bb85762ec2190cba5175e0fec01e8017142907d60b388d50c1a1aec4e4860b0a4e009c4ab81f503e6206455f8cc285771f540038ba505220a245a28985139a050430686bf03020acc36f8bae856710cc14bcba507f600f42868d150182192a148c291130a2ec2148cb23000d09c63ca84c8849b2bbc52b8656832f10cc4db40ed88660f5428683e7059a220c15781490d5d001e0038985176102de3ea8a6b168a2eb40cb8270800f001c3ea80ed1762298c53585390abe232a003c00701da02dc5d88055174a1ca45d682a50faa1e5413a8413129a16145d9837701f2047408d8b45139a0504306860b09aa0e6c0ae89ff11aa26a43b68baf049a14ec61b8451194e29b4134c79511de2e5c29585230c8e2bcc303424d976615242d8847d0156163a05bc00711de20440768ba500aa2ec45d988ef0faa1e5413a8b4502820aec4e6860d0a92089c29582a504d203e430b84d4800f06045d280b7176603b452b8d110abe232c05c8b1f16ba2d9c02a829117ce23bc6cd88ad000e2e9405c82910826107c477885513ed001e12681f9176213a442c881d10ea001c08f85f285232e9402a80ed016e2ecc52b8d110aba156c3ea8b43139a044451a82a50be9093652b88ef03ca2b645d7851311322d520e9c2b30bb902de05b8bb0839f1b7466086590a5627fa05bcba5016e104c02a80bb0222074c3ea8b45139a0504306824c816f1f545a289cd028218345d2805511de02dc20f8be7059201844fb8605175e1b1c19c81cf030e347c4ff84d50be502de0c088ef0faa2d144e68ba500aa0a440478117022211fc05b80d51b4e27e41448baf141e3454286803d19960b32148c7d5168a27340a0860d0499073e5d2803d0a1a103420e8a1312d2062c6b7829101f21e744838ab90f76073c19e41df83fe08042ec40ed852e2e9402a8729175a03b42fb8bb081db2e9414b80bb00aa104c0358bb301da2534152837703be2ec404a87d5168a05044e6895b15ed077e05d80550e522eb42098bb1054a04543ca80550faa04445d98b450282273430682f102ba27fc47785df0a4614ac62b8af314de29b41908b9708a2329c323860681db06045d88ba5052e02ec02a841302221f540358bb3168a05044e68329174a0a5c05d8055082604440358bb30faa2d144e681410c1a20640ef80ec86530b7c1ac430d935236020e9c0bb0faa2d140a089cd0c1a0c341f3895b06ee075c0e989b2861b104c05d8095019a08d40eb89fe85bf1b744ff89a907690abe40c8ba501760fec01e850d168e1b740c5869a849b206402a82a50be903b65d780550176104c08887d5168a27340a0860d103217d4157829d049a23bc0768baf14120154088881915260a24497888d1b4a00fc37686dc81db1f545a289cd02821b1463c89e708de228c268838305de230c30584b301d9077e5d280bb07f6143401e89170316077a113c4310192089a14bc18116460b7c3ca84c905be01ac5d98297174a01545d882bb91de1f5425f8795168a277467e853b02822734536860d172e089c15289f713f214ac15d8493175a191c37442df85be13245d8806b176623bc5d282970faa2d144ee853b02822734536860d1b8a2e5c5d78289007a14345f780b90c950b7e5d28297176209343ea8055168a27741048ad10c0a0e8c04d82a50a590a5e0358ba5052e2ec43ca84c906410a5e5d8830d0faa01ac5d98ba5168a0a5c16f8c7d0d3a369c5378087083e0eb42a089a30b361b740a08358852f01ac5d98055175e143414b4321976612fc3ca805511de16440a080c9044e1464293852b19820a9407c8115023a045c08d84d50c6e17d463684e4861b01ac02a8799061a0b7c5d8430d97662ebc2868297176102865d68e3d0dc6028216fc69d1b8a24f42374297974a2d1414b808707b6)) (q (ReplayFast.packedGroup 6 0xf9c68a89eb175d030621989b3033e2eba022c0ad00062ec40a08ba5097601140c1828900f22ec415989eb175d011605680df001a29b453780030b322ec40a08079174a01140018bb1015a12ec1c283810b2d01161d582eb008a0bdc31c8051007e0a2414f86a900da283c2fc404597622e9425d83e713d605b45d7400d800616640b38bb10282235403c8ba509762d1400387d5186e0e0c268800d082210140228183006207d408382ef0732202413181750f7622345d7828f0256241c367404589762e940a284d1070611040b38831059a1aa417b829b020e241c0eb84aa801b2ec425d8c370706000c22087d5168a0eb42cc81670282235403c8ba507561d7c44782eb0182040c00681830062011409c828905be04444e98ab9150e03d20bac81903e6317c4838c6d0c79051626883830b3210cc17582bd175e07d40c386f482730e346f984db175e0fec2868ab7067d01165d2803103060e0c3af8bb1028201e42cc81671012098c08882930e9a0a7c304807705e228d402285f4822322341598819175e0f1c53c4103974a11041c1859907560bac060875f09a22ec45a28afd10621aa439988a105360ab455c8177078a1cf45df810314f22dc45848145049200dc67f40df815a037c5d84107822212ec5d284d100f216640fa82ef020e23740b68bae820f16640b388d5020e1b3c25a813882db0a2414b413998be226a088c2eb0cc2000415e8a84820f26a40138ad709b60e32081c5550e660a4c4d38baf0a1a0c8206fc4bb13d6040c06f40e38b32059c46a807909aa2bfc29389fe81c3038c070881b038a0ef409c40cd91de02643ea86c50d8e279c19c861900020af44c840ad976226140a088ef0006060425f859902ce235403c898501320aac5d28291175e02b40878377046a062c255817d0a16149c57f40ad8512060425f8c7d0d3a215420f81cf1b490066155811500f202642cc846d0a5a0bc44e489ff05de15ba001c01904e2000a03ec4351165000e00c8003015a2eb44808ba517622d1417685290faa014c20d82a50216023c4bc81150c6e00bc03e40ad8b0a2eca03ec9dd19fa2204110401980322eb42fb8bb080c306042fd805308360a940c5830d037500be21886d0803300bc5d2800312f2014c20d82a5123e01845d68bb102062ecc06f8019110201f2017cba5000601845d88b45005e1484152841b00a625e43ea8111019a041c5d98a57027632d405641078a420a242948377110612ac4ff816313b6267c16982cc80c32e945d88003020e01845d9413b94ae1f5429c40ad85da366405d8053081e14a41f8816d104e0fd44cf80ad02ea2c941b0811506de0dc414e85b118c50186001841b14ae23bc45687d5168632d41768529175a0184691822d075a26145d783f11b262d9c708802d126e172c41384a310ea16ba00cc02f0a422d1417685290faa32d46188d9914aa05740b1899f0d6a220c4d0835108ca0a2400c4107968a14a43ea84bb11de26140a089cd00a6106c19d860d13fe058c26a847f00c22ebc016850d007a0c1c08382cd0a76000416a8b97171d01864c288ef1b76018436286c7127e251419c846f1321041e01682be80072eb400185f71761000e5d88003175a24045d680030976040c4f580de80fb23740c08b45175a1f5403e81cf06b22fc44e640df9766060406f410394ae040c25d827e82072ebc31487cf0f321e6c56386811be624a4504832c81db1e64111407d8976104c5a287d50f321e6c5638681028208244e6838d06720e0c51a81fd075a0bbc447810700f9037e5d280bb168a1f545d783fb01be045c13c40df975e14345d2803d07f6104c15780ed05ae0e1404a872b02761d7a03ec1030be9000e5d88181168a037c5d788dd174a2eb400387d503aa104c05d89a300062ecc152811506ee074c3ca8af5102a14ac4408a6f13fe12ac16281690b36273456388850c36213403e41d3974a075405d80031766104c4d180df175e23741448b450faa28244c289cd028218341ac88190dba27fc4468cc100b22c2453d4003974a07545a28bad01be2ebc46e87d514ae1f046e186290f9e2bb44568cb5075a1e643cd8b130dae2b1c0f280bb0826268c5d788dd175a05040648a3513fe2b7c0f48235000600dc02381151bf605a404d82a912c2074a0f2c5a5175e2d143ea8a09021217b436085bd0ddd07565a28ba501be2ebc46e87d518fa1a746d389850d8e1b1420f89cd0e2a268c0948bb3028221540e78358825331f436286c706721a740f287cf12760fba06fcba501be104c05d82a504fe2ecc219837702522bdc14381d903aa0d3c5d88141095504a65d880df174a02ec20989a3175a09fc0948bb308660344003819683ef3bf478787ea832f2d143ca80bb054a0ddc08a841313461f54477898502822734306860b05e20bbc0ae89ff11aa26a468f8527129629bc5368a3104d20c0c2288643001e0a34166809506e904a65d98ba501a20fec3ea8bb102d60a2401e850d168a0e940cb888d0df235bc094806d03ee161c2f4872c84ff2e940fc8bb114ae1d120fcc289030203442c4830f0c8504a61ea82af05ca12dc6cc86b481bf2eb40118bb0817f179c0f64023830223bc4c28e110faa2d144e68ba501720a9408a8007017e23bc4c28e110faa2d144e68ba50172161452b88ad045a348c5238b670b96) (ReplayFast.packedGroup 6 0x2ebc57688dd17621e6c3cc80fb10e60424076892901ad00fe5d2801900062ed40fc40239e0e1fd412b4021975e2bb43cd879911de03ec15c890f021229644938b648033376458d827d0c42153c6f680191f0238f45d686e300161e0c4eb8fd51e0e000c8108ff517623d0c25d8d670e3e2e946a88d9711560c4c351808b0696124432487f504ae179c2658dd904fa275c6f684bb1ace1c7c6cb8d51174a0c4c45586a306963c1c0fb8e2709b100666ec8b1b176212ec6b383330c42153c01085d5000638f45d686e300161e0c4eb902108d219cc723808b0922008c6f68f431bb22c6c5d884bb1ace0ccc310854f175a1b8c71e8469174a22ac6a886731c8e022c00587830922275c7138d27069619242f38f070fea095c01f8f810f8e000c8108ff503020062011cbaf1de2008c1a58e271a4d008e36c8f430dc6022c7838ce10de6189c4a88bb111de3e047fa8efb049a3c3c7e28dad045a21cc01186010d8e191a01fcdd916362ec425d8d67066618842a78e3d175a1b8c005878308d22e946a886731c8e022c24880210006408442c885f1bb22ec425d8d67066622ac3398e471e8617544eb8f071c4e349c1a586490fea095c2f3802303ee37b426c40239eae3d8c3d78f4317623e047fa87ef1e961fc47e28f5f06b6374c7ba8b1316161932010cdd9163609f4310854f1bda061c3cd87990baa3e0471e8bad0dc6002c3c189d70f8e3c1c00190211fea2ec47a184bb01f6359c38f8ba51aa2365c18988ab0d46022c1a584910c921fd412b85e7108200645d78ef10db20ae4504824d03f63f1407680d712520cb200ccf571ec61ebc7a18bb10baa275c6ec86e30a1a389c36e84d903ee1fbc7a587f11f8a3d7c1ad8b530ed23722003c03d0a1a0b546a940039762006414a8003000e006401184bb174a148401f8021081e1f545318b450e1e2c4402880190006001c01184bb00422e9453187d5168a1c3c01f8d7f012e026c04e815480a32ecc02f88dd0dea0a8c5ea87d30d6601441c6409d8f321e6c56382bb1ba203b204bcbaf007a0fec2078a6307560d341a08cc10fb5017e5d7803d07f6148420785e510ee2f0c1ae8353069a0b5465b84a1144a05fc36e403f8006001c01184bb063e00fa028c44105ee068415d403f8006001c00c8023097623ec184836b013a2eba011c979014d00665d88ba5000e000c0938bb302ce14a42cc82ed094e1bf43ea83550976103c29080190902025c413813a80330e0c1c3880e800f001c14a801880430e0c1c3873a8033001c00c818709910066477800717622e9400186b31122001c3e98b1117aa2b1c3ea8019176614fc3e58ba51afe2ebc01e8b43006a19943bc85f70006166425d80b7039608e437840199762001c00c8187099100665d28019000e17940118021007e23ec46e8bc3175e0b541448296807f000c0038ba5003222443594033817608d2011c0070bca2e9436e8019004623ec46e8bc3175e0b5c14489d28047001c00188910d65006600187d5000e298c5a2870f0bca12ec26488ef0e8a26140c38087088227dc6dd80b70556026402686dd083e2ebc2518b37075600f45d080db01ce2e3a00bc45713c500360e789d2800f2ec44c2800d0b0a2ecc3ca885b17622d1400181670faa050403c8007053e005c5d78af5102a237431184850efa14ac15e871505ee20241318af701362c540288ab4800f000c006858517662ec40a08079174a1e5404c800715ea205446e871714de14ac6d089ff018e08d2003cba5000600345d88007175e006439485851766050404c80c700f208d44ff81d9009a10cc15581671332065c3554019801a16145d98bb102822e940018007097e23bc00c804d007e008a00bcba50b0a2ecc3ea8017174a12ec2198795097e050403c885b168a1f543be80330136025c4048af706720bd44cc842c802f205425d83fb053e05042cc8167186e14346f78383042a237c19489a9095a117c00b805f12021b2a019c3fb053e1aa455a82531332099c50380331482258c028c24913d1008e00182ab174a16145d984bf022a23bc2cc816701ba008c20f88cb0fc227944cc403f80460332006cbb1130a00345d98bb1000600fc25d8ba511220d7a01fcbb1130a2ec40068bb306be01440c0803e80a3000c04c82ab042a1aa2022c8ef1c2100fe5d9835f000602641558ba50faa2d1452b83ad0b32059c01f87c10e52104c05d8143145201344478ac103e220c456280cb015604f42e782f70fce03b4070403f976604a40118bae801b2ec40568003174a003404d80970122261401f400d97622614006403f800616640b38141101201e440c804514de29b4028838d007e0a2444683e7057a26cc4ad83b5004e119440d4045828212ec0018c370882051416683e700620a24446400d81be2e945d880ad09762d14001859902ce001c0a08079001a01142088c2901820bd40c180c500620ce4404826305120acc088888d175e0ebc40c81f305de131c1fe812b09550306022841f015a037c0068a6d14de000c5d88141174a12ec2cc8167000e03045d880ad09760114614841f000605045d28b450b32059c17b880904c60a2407a843305d60af44d9895b175e0ebc330802714f221ac22d8465122a00dc40d40c18c72014443c803f05120a7c35480c1174a2ec425d80f5079201b207acbb1059a)))) (q (q (ReplayFast.packedGroup 6 0x21040a783ff176103162b6844d08962ec410a859501322b140b38d4f04e617140628215053e210442189bd01ba107c2d140c5807a20943e3827304ea09641ff832b029e2ae44b181bd08a60cbc52240c1976622342bf857718bd01465d780b7017e317c0608003176a02b400488ef0b6616ec0b3829f117201444de40c1976610c446a80e30afe0a146a482ff0c161b3c02a8862817f05dc12182470d1102de04c88ef053e2f941c58b4d1762328442a86c50d8e003430080f6804f2e9401e8009015a09d40018bb511de09cc2ca8be5016e000c5da8bb1015a15642e28be50012059c10a85951a9e026456288250f8e23bc139827504b20a7c2f580eb03d626f4013885510822c243a683e11356212a05bcbb301920a42056cba50012000c5da82150ea502ae52786c880eb165425d80dd083e02643c4882d1bba08dc251804700ea048c178405f81ba1b1c48740139aca3682006c41f0a5a013457e4009801a002405580090f2a003458880ad00be000c5d280d1002502b63b68bae815712345d9408b8f2a2bcc4b94013976a17141c1843109c500260458baf11de2ec40068b11175a1f1c270801310f600245198d73073e05e40dc863515e219ea009cf431e0e38f45d686e31bb22c6c00587831aa216ac310854f01163bc432e8baf0db21e7c2f38181174a0a240068d7f1766017c0018bb51f8a17140638bb116221f1c7fa8f571ace104c15285310e5a004c7138ce1054e08743798efb1ec63c3c3d78dad0fe2123c0558cc1076a200c0bc8855071a235c04d894d009a2bf2055cf571e862ebc36c8f071de22ed439682a71df63c3c6d68f4b1ebe060414489971156359c4eb8dd91c7a408436e8c3b1eea126c5ce8a8b1f92125c3b7821b1bda1362045c05f00062ed45d281f8810b0c3c003405f801a017c3ca8a39175a23bc291881f15e62ec406e885b0f8e215c513890509061ee432a405f9e863c1c71e8bad0dc6376458d800b0f062ec425d8d67066618842a7805f1de219745d786d90f3e179c0068d7f1f8a275c7c0800320423d5c5d28d5108d222ac2ed8e47011633843798f630f5e1dcc71384bb1ace0ccc2ed8e47175e35fc36c8ef11f021b8c7838ff51a4e0d2c77d8f0f1b5a3d2c132821b1bda136202fcbad001a2ec40128bb3097e3f146ec8b1b0976359c19986210a9e0a947a1818113ae3e043718e3d1e0e000c8108ff51eae2e946a8846900b622ac08a81c70bb630ec7138e471a4e022c1a586490046179c7b187ab1ef21dcc6108b9d15163f245fc8f751ebe3d2c0fb8ded09b100964778b11006a1f1c527843d03ba08b445681e7037e01144fb8665146212bc49b83d0801b000c5da80250b8a2ec40428baf001a2eb43e3805f17660e0c2f888c913ea2bd446e85911bce099c129825d097e03240518ba512022ebc08a8a09013a36dc652409790b60804102878c810b2eb40128003176a00345d8805f17660e0c2e2843109c62e94068405f976a17141c1885b0b221f1c3b58aef16a602145a9805e810b2ebc46e88af044a23ac276862b0ba62e94129899b0ed22ae428186c30939017e3b58bb5070616442e280a310b61f1c5d280c70b1203441878ab7080e0212012c00d175a2404152879511de216c0018bb50b222ec401f8bb3019210c425f8ba500be00345d689011ace1b345d28d5108761d9c310854f00b600941398003176200fc5d985d51f8a3d0c7c08fd50dc638f48108ff51c4e38c4723808b1bda359c366843b0ece38c472384bf054a04547ab86930e260d2c32480230bce3d8c3d787730f8a27bc7f68fdd173a30847bc81c71875017e08a8baf15ea282429589ff05e20bec6528201040a1d94341402580062eb40068bb1007e2ecc25f8bb508623d0c71e86e31202359c366800b0f060a943ca88ef1f023c1c8108ff51eae389c05e854f174a354402f800d175a24046b386cd00062ec401f8bb31c4e02f42a784bf176a10c47a182a50dc638f48108ba51aa2016c08a843b0a621d9c7188e47004a0d2c3898ded0d2500965d985d51f8a3e043ca8ff51eae009461d876313fe077c4d4824d0eda3bca02fc1150a622ebc77884910db22bd43138ce10a56179c37989ff187607b201fc79511de148c42d87c70ed6374c11686c9195e2c4c52c8b9701ba289c49b8572804b192401180be80332ed41c1859101460a2421885f11bce11ac2388463043e2a04012400d80062ed402f8bb3086216440648fc51e0e38f45d686e31bb22c6c00587830b5618842a780971de219745d786d90f3e237401f8ba5003240847fa8f571e86179c0c085c5051200344ea87ab0c560a9c1158efb00463c3c7b18dad040d02762c88413054a004c047891f009a2c0202fc097175e2eb446e803f01b22ec45a98aed0cae296c44089bd174a000c5da8019070616443e3841303021714152805f026a28243468843065a24b434b82f5113a256c1758b24812f2e9400c800303f22ed201fcdd9163616ac310854f1c7a2eb4371800b0f06275c6f6867d1b2e391c04584910f361e640018f071fea3d5c5d88f43007e2ebc77886d901e633842f386f31ec61ebc04b803f00a1025e5d98fc5076e17545d786d91de235442d5867d1b2e391c5d28fd51e0e40846b388ab0d460d2c77d8f0f1b5a3d2c0b0821b1c4e136202fcbaf0dde1da45048b1680a3) (q (ReplayFast.packedGroup 6 0x1341d187b100020cdc16d40ab97622ecc47780ab1562000c5da85c309ae168400140ab800600a45d2828903322ecc09f8bb50b8623bc25f872d043a087c05680dd083e36940588bb3000606645d2813f051212fc5da85c311de00a405680dd083e3694396821f043a35445a680b51016137c05540b5976a000c0148ba50b861cb410f8bb309fa08743538f811f8a066409f8289132e30ec7ab8bad0dc6376458d8d67066608ac1538f070fea389c05e854f0efe38f43c184910c9212fc06e841f13460f8c4a887ab0ee60f3c45589d71de23bec04f8051184202d410d8ded014102d67e28b9d0fc640842158bf91f923f7c24c845481632ebc40584df080e128c16940ad8512066409f8383082636942e1872d054a0a243fe834901570b4c2034089885e06140b38831142e056c0448284814f166c2c88cfc814b0bc41728400812b170c0d6408b8706262468b4081975e28243824075812e1f1c42d8ca503fe080c33588210d0634b43db8b4a80c33bec04f405f976a2ebc5d98aed1762106c0298bb305da2ebc22185910a3e2824457851b12da058c1f884b1149e2af42a6403f975e2ecc4398bb1115e2d4c5048aed0c8a12e4468401198da08a2007ccf7175d00365fd8a1e80130dcc3934003974a000c5da8009001e00442c882ed0a5225e40068795120217ec029841b11de04641138bb315de26d406c844f1102296452d815d0da22e5c5928383128a2f8a008c3f1175a1bf414f8215089628ac1a282cc801f00340558003176a2e94004800d001e2eb401f8354801f2ecc0ac8baf049625e43ca87c7149224042fd805308360a94085809b012a00445d8843f057e0e8c0078c3f09aa022c40f800505ae33045748b1115ae29945eb88b501ba21f45138bab0f8e1e545d5893710b634b42b986650cd61d940908c0a801b00345d840519eae0142010c36f026d0036010800d00062ed45d288910975017620f840f01b90086004800d12f2029a006cbb1004212ec0068bb300062ed40048bad00422e94269824b175e23945048aed115e02940a5400d8012000c5da805d0b2210c41c780c90a5200bc17680210d7e06045d88ba5051200344cb89d311ca28243aa8b2514aa0622006cbaf0012000c5da800d00bb2ec402e84bb004101765d280090042000c5da824b0a422ec45d788e5175a134c35f887b0f8e2c4451984e10d2e1e6c0dc86350c1e185467188bb154637c2028c7f1004a3d8a016cf570f5e3d8c7a18362804b19fc05a8640804300240018bb500a6106c4bc85e1054a25343368095004200945d8402180420a9429487510b22106c029866d030200bc064802d0c6e02c4145805080432ecc0018bb50b220024176852907e2060420d805f00062ed400482ed0a520fc420d805300420bb420d80cf13b20c1c19a836080432ec45768a09004222bc02e405f975e033c4ec830707ea128c48e8679094101764cf851a80a30174446402d8a52106c092802e804b2eb40288bb30012014c0018bb5005a00940fc8ba480a3002420d805312f2253404a81810bc2000c5da8ba500c22ebc02f807500a22f946dd8855147101460018009083617840298979129a2ed40c08095174a01845d7805f11ca047408d8bb50302014c152841900a22f842bc85f080eb1cb45da82a50832047420d8053129a02540c083831bfa134447a8651102e0fdc62f80e50a0a2d52030c289019e345415f405f800600245d6841b0bc2014c4bc894d013623945da85b30b8a16ec5d2811d02360a940c087c717c206d42c18577084e01445f283971b76163c426815080a32ed42bb85830ada220403082e1077e1d62016cbb3149e2d4c5d78a4b115e2bb45d684870f8e08b44728a090a0e1f6429781b1119e1e6c0c38a97152a18b407d87c30cee07ba013c369085100865d78aed115e008450480a51ba50036385859105da14a41f8841b00a60c1c0168361104e128c2eb8d828013000c0048027001a00fc5d280b900120264006879510b6009c5888003176a085414f859501562ecc38688ef103e0ee451c808b09c2148c5328bb101ba107c5188a270a5a16a402a80750f8e24dc434880d074617f419887b50ae500fe5da859501562ecc38684bb176100d61c184bb1761003600481670302009c0018bb5042a0a7c2ca8ba501721d4c4488289050616ec47784e1001a00240018bb5174a224410a8027007e20da006cbb302ca265c5d884bb01322b1459a800d042a165404c8ac503022ecc0b28431112223bc3a98b11053e0e241c58545016e2b945d7807f006a071c2a9400d817e317c446803d175e017c20f800d01022f2a01fcd7f175e00945d8402780062ed405685c5004e12ec5d84027974a000c5da80090b2a085405681671a9e02645628825004e01445d9843111aa032413a85b30b760a7c08a8b35018209d442d8bb5042a165404c8ac502ce353c13985b30b8a15642a28bb1007e2ecc0718c0907fe053c2e640c1817e08fc5df405190b61f1c3b585eb0ca9009e0048003176a08542ca8099158a02b413982750b6617142dd8167053e2e9408a8b3500a2002404c80ad04ea0a7c5d28b3504e609640018bb50b6616ec10a803d004e03040048003176a02b42dd85b3042a165404c8ac504ea0a7c5d28115166a009c0b38d4f11de09cc12c80c502e622e462f89bd179e) (ReplayFast.packedGroup 6 0x342218bb50faa220429c8bb0801b2e9405c800f002600340018017007a23bc348802905122fbc4b14017802600345d78afb001e066c5d8400f8032000c5da8591001e00ac5d887c7176a2e94009800d0ed6216c00c800311de005c27f86b906220c5c44e402b975a0a7c10781671a4208541d08230802f2ebc57d8cad0211003e006848d0025003600c801300060664014800f0a3e17ac00687d5002e295c4778cb5174a0a245f7886d007a02e401d8731098e286c0b181c900d2102a00bc017001a2ebc4f58bb0802f2e9400b80190e5a00340098bf10ace0d7a00bc003001e2e9400c800d175e005c00687d50026348c5d84017854a02e4396811511de147c0148199005608742c880b905120a94209809d002d00ae54c8bb0802f1a34052400d8006147c00c8199176a003427f84f506220c5c203872d174900365da8019174a003410a8752801b00345d78bb5002e2eb40098019001e000c006887b0f8e2e940158bb50532087c2c880a3175a23bc5d78aed0b22147c20987fd1762227457e81091366026c33484f2805712ec5d8401781162ec2006cbb50006003428a8ba4801b376458d800b1ace0ccc3108781175e2ed400780030db2006447782a500262bb47789021002e3f0c2a7865d001a2ed415285910a3e16841c180d308261d5c5d28115148a02944e8815d136500367c08ba51aa202e402f872d0a62045478382a70c4e1fd477d8951013e00b4028877318422ebc5d886eb1eae3d0c7a58f5f17623f5453887630019003e007803f005600d201fc00f00262eb42a38bb0806b1f544ef8bb08057006410a871b1749003e00c8bb5001e085438d8ba4801f00ac5da80350032000c14c802b001e00fc3f98013002e006400188ef03322ed403581e309fe2c4403e8bad0e8621ec3e38a33129e082c41c867b1206242c309407d897e094c10e821f09be20a201fcbb5000600a468e8ba503f1003e5da802b00322ebc007820f01162ec2007cbaf001e28245d8400f805622f44778017001e2ec2015c02b00fa01fc0098087005601f410a803f1195021e0d688cb000600641098211081501fe0098003175e2e9428a885306162674158407d8056004c5d68547176100fe0098547176100ae5da82a50032000c0cc8ba501720a24396821d043e00fc27f80a910da202c26f8407094600ac27a403f802e2ebc00988ef059e1e6c01f402b83a20b441be40198026000c2e1826104da2ed45a1807d0b32006442d876b0056000c2e18bb50faa277c5d8402b9a42065428f816705ca08f401582490ce10066001807d0b3209b4130801900fe000c2e18bb50faa277c5d8407f832a1aa200cc019175e0964001803b002601f42cc827504da098404a8d210e6e059c1728099047a032c178807f00f61ab203ec0030b86004c5d68aa11761006600185c70b862ed43ea80130052095200bc013000606645d28bb1017e02c428f8019015a16640b38737002e117452b8a3f11f6021c00180b100262ec403e84cd045d021e5d78277108a343200cc0030162147c05f8bb1097e004c0cc8bad0f8e0064043807d1759021e5d784c5016a295c13b88ef130a029c55888450c1a0a4203ecbb10032004c3e38985101e00645d880030162147c4ff8ba50b2223743068591097e27ac15284d500e6021c047810e8033000c058851f017e004c0cc8bb50b2201f40018013174a2ec405f80b10f8e2d4c00c885b0ed627d404b8cad0006066446e8aed176222bc4398a090e0a1314491879504ee186c0c74019976a23742c8851f13fe12fc00c835900522ac45a680dd083e1d5a03ecbaf033a131418889d1080e01f425140b1817e2e9406080ad0faa02c2060c0bf17622e94009800303322eb40d683b3018a004c5d88873018103165d788ef17fe13ec0b58d0d08e211cc5ef8059043e12a2060c43d056102fe5d880130006170c484835e80fb01f423384bc816f171c26b83251a5102c625f8813042a277c5d840139762004c3ea8bb3097e000c4c280b113be33f42cd80b7174a1bfc50c82a500e6268c20f860501ba1b1c4f340b79766000c28f89ff0c1a004c4c284bf11de02d45d78a09174a17e411a82a5011e01ca05ac4fb0e8d02c60588ba50006170c3964087930a286454c8ca1010e107c4d1824481632e940018bb3002623bc4c284bf04a6087412e821f0aae02c41a484df15622ebc54c8ca1010e107c15080728163000c2e184d71765004e00980ad976a085400185c3097e204c5d24081975e2bd404040ab93ea3292009cbad015624045d882a5174a000c5da85c3176612fc0cc80b50026202c28f8591147e0c4420389d117be13040a38163088e118425882e507420e746fc401397662eb45d280ab015a000c04b82a5176a12fc5d7859115ea004c04082fb00e5004e5d780970f8e2bd45248013010202c44fa40b597662eb45d280ab015a000c04b84bf054a216c5da88ef0f8e13ec2808977175e020417d820313ea1a0c3ae80b100260912058c9a508f502b60018bb50b8606640568a3f00062ed40ed8baf14120e0c04b82a511de1f1c1a48253185a23244fa8af5194902b60018bb503b62ebc50485c3070619442098097054a216c47787c7097e140427c84f712ee1c1410189f50d0623243ae8bdf1056094c10e821f0b1a0d241ba8b2d1a92222404d83a915ca))) (q (q (ReplayFast.packedGroup 6 0xc04032400f80062ec4370805b175e1b646b386cd008a376419986210a9e0304778865d1156354400a800f0c4e3c1c67089511c7a391c5d686e313ae0ad40ab86c71bda1a8c1a58efb1e1e027c32087ad182e00645d985d51faa3fd47e280a104363d341bc848f0f8a02d421280b30d323fb45dd88231e861fa202dc01917662ec4001897b145a23bc164805b004e00ba02dcd670d9a01146ec83330c42153c00c8bb31c4e38c4007805b1c7a391c5d686e31156000c5d88d510bfe0d2c32482b51faa3fd43708f070fea07e47c0855118ee3bcc3638efb182e3c3c1e680611b5a02b41f14061976617547e286410f5a1dcc3e280b5084a02cc34c8fed177630841bc8f431e95002600c8bb3010a0fec1ea84d1000628b45d8897b11de0b2401e814100c204640238577012a029c00c8bb309a2000c5168bb112f623bc16487c70282011c2bb800880c3043408980f107ba019c1f3826e801300645d9863707f600f428687d702ba0bc403082930c7e1be40048b2c80c300f45d9850d0c6e0bc435782d702de2ae44b181ab0345002662f8008808b00645d9804500a614a40654047976614343ee404580322ecc0228003145a23bc5d8897b02820b240254045800628b45d8897b11de1e54291885b00322ecc0a08bad0f8e0a940318baf0a1a011400c8bb300c62ebc1528bb1000623bc516897b059202141ea8088808b01146ae8a0b02e2060403080470ae6053c3dc86af0a562b7a030cbb30a1a069439285f48023000c5168bb112f623bc16482a5175e00645d980d913da134428682b50d8e305c0a08011175e0fec00c8bb309a200f42868003176225ec1ee8409082e2f0c0968061161220642fa81a5034e01a44b186248023069406d810d0a32149c08d811d002102260c085c50f25018e5d68003145a2ec44bd88ef05921e5400c8bb30282282457a85370a560334023863700c62ecc31b87c710b6143401e83fb012e0c540448bb30a1a06dc0d386af15bd02260a98963023e05bc1288b0918dd018e04b808900ea23244bb8bfd08f22c2403140cd9762000c51685370f2a23bc57a852b00322ecc2688bad054a0ad406c86c7182e25ec164814101b6033407083d707be0f2407e857b126214440d381a90e5d0386086811f04a2025c04040cd9762000c066811f04a2025c04040df9762000c51684130a6d036e1528bb301b6037c1eb83df01fa04142bd81531262069c28840db97661434066894d023203fc3eb81a501b5037e5d9850d0fae0694086815d0d5e133a06dc15d072503661e981570b8a2ebc39683d5010a101a06bc8f911ee0ad4605404981760122025c2ab00f20454178815f13fe0bbc1d389a915663772010c2f100960082057cbb50faa02ba069c8ef0591034616389f2805f14a4017841b134618da064c48f0191033e155821910622e84026846c819b12fc2f9404193ae0102065c591044d03263e28c21017e2eec2128fed0d3202da062cf630f5d002e00587828183002c3c040bfa03e1dc205bd01f068502d68108770816740841a1406180c22e92058c25f04d5023e1e1808e815b06040e340ab90b61a3a054c7091761029e2dc8562812f025c5d5406988fa2eca00ac5ab0bb5004e009842f0b8e02dc00a8068814b059c15580bb0e520ddc4e389c50147064c255409d9bda1a4a04ac11b023a1ef2047c1b308da107c559407d976a000c4bf8003137605042cd807c811704bc160403f8b2610c439b84d7064a0c8c25b803e80ff0e442c984310e6e333c22c807e81132ebc46e87c715ea025c05540618262018448340879622315c6aa894a8067026403c803280ff118451f882f0ffd01f629481ae80d72eb45ba810080d313f43ff86b8800f2ebc2208007059901061938c8880570d1c294898d02ba273a00cc003049e0064448802a805b1a2c45880b2805700ac5d88003175a01040168bae80830064001824f0b8a00ac5d88003175a14940208bad000600ac0168bb080830ad40df802b18f6000c5d88bad056a25ec380824f00d600641ea83fb017601043228d250cae33040c08289113a0c3c414404196162c4c15a897b0e0228b411687c716a60734363844509ce191c1448a0509d21ac402080e916c21e143a58a7314ee195a016c5250e060ad452d802c80c30a3c0a9402d91de2bb4329802d0cad017e22582e880af2ebc77880608057000c127802b1122006201fc357011100ee0c282ab00ad00ae0018bad176200ac01acbb516da26ea015c019176212543a78baf11ba2bb45d78b53175a1f1c001897b14120ad410581570e82042415b86c712ba19a429e8777005500b63cd802a803300640018787176100ae4c788b705b5006600c879b00061e644c78a2d11de21544fb401991de00ac5d680030032093c2c9816701b226a45d7803d16221adc01680d50d8e191432b89b519822ec44bd8d5d0fe60e54144818112d100b60018c77176100ae477802b00061e643cd898f145a21544fb402b91de2ec400c80d9045a000c4bd8b53175e00f43e38a2d18ee38442928d5d059203a46bd87f30ec20a24421865e8033000c12785c3175e202c22184ff0d720c442e1889c802f05a440582f9175a164428b84a3022a0264418857304660c4416a82dd0491004e108843519e5003e5d68e3d0dc61a7a006c99512a60bbc4fe40038006) (ReplayFast.packedGroup 6 0x17540148baf1de21b6400183ed004d000e7c0801b0b4e348c6b3800b1f8a22ac2e88d510f3e010404e86211b2e153c39f8db30fea000a014c007175a2ec45da8b4511f61f34144803d015a00a41f680268053006c29c8985110202e44e682a50c1a045417889a31426131a013c00112dd006e5da8539130a006a006ca6d14de003419c401995b200642b54025976a26144b54021968a1f345b583ac803f02e426a85fa803b3fd4001401b94da29bc3d040198f2e1e4456340178826268a009c007176a1f345a28985139a183467e88ef018e2bd42e482a5022a0ddc178800f0c1627d417e89a90a560bbc277842312aa19944f88c53100a235a008c9a903d5003e0038bb5168a27fc0198413175a268c3e689cd0589000e7788f5700ae3bec00183cd00a20314064400d884618d43014009975e2374479400780021842002c9f50101000e33f80250db23012000cbb1000600042528a2f0d7e00144bd80191766002400c8bb3000a00045d886bf000e12ea004cbb50e8a00d44f58881175a1cec4dd8baf0b3613ec182840319220bbc477820915aa2b3431a8042800f10e400380028003004400682ab001200140018bb112f600645d98a2d11de231c58885511aba0b240478baf141e14340098005176200440018551175e202c4bd800918ee2f5c51688ef059200341558019176602bc21c885b001e00043e8875d002e19d2000c003055602bc6bd80011062026423b4013830a00f436e820d0476193c214886719fd0046002800d0006002400c8bb3015e0c7409980550e5100360068003176200140148c76801f000c5ba897b0636035c524823b026635ec51688c71aba096c0f08a65113e030c4d689af01560bca006c00900062eb45ba8bb10f8e02bc002897b00322ecc05d84fd063a04cc51688c700aa030c2e0857507ba01ac23a40098022002400980191766001400684fd030a1b745d8800312f60504008851f183a1b3c25b84d50d7628b4069800e8027001401d8167055600645d9851f1762000c4bd8141145a23bc63b85511aba1adc06986c7175e283c104803d0d9e164c01686368013003400280110076059c155851f176200645d9800312f6050405d80090026170401f4013976a1d1437f89bb168a16741b68acd016216b4177808e802300440018bb1000a00a463b40119762000c5d68c1d000a00645d9897b028200a4003400d800a000c5d8800d005231da007c3a705fd003600c8bb3000a00340028019176613f45d888ef0a3e000c4bd8141183a036428e89ed175e2bd403a400d80262eb2004c2170faa1f1c5da8bad0b82164c275807f0ae1001e0cc81570db62eba002cbb1000e12ec5d88003000e05ec5d780191766021401e850d000a0fec252897b018e0a2444880ad04120bd437b83ed1a5100165d88003000e05ec5d783fb145e1afc4bd801917662eb43e3890110f61a1c0c082890a1a00f468780c702a620a4325872107da0f9455b800505ae0154319806d00b2050447e85690381001e00680031762001c06a8c76800f00244d1841b000d00360048007017610544d140078012000c5d8897b145a23bc164800f11de000c5d8897b145a0b24004811705f600645d98011011a0aac2f78bdb00aa01341ee83d707be0f2404180f1157201ec0a0816710de1664562868b183a003400380cf09de055c000875b172d00464778003176225ec51682c90012045c00f8bad0f8e307400e813309c208ec02a801b01f200445d782a90d2a0dfa00ec01917662ec40018bad183a1344477897b145a0b240048117028200745d88003145a0024477897b0592037c4d1401d975e02141fd850d02a60f5404180f1051e0b34037814902c60b645ed8409082e08a4636854311a9003e2a88d5d175e283c01e8289098d00260018bb112f600645d98009176a30743a2873b0a7629b45d6800f00fa01246bd400f9762000c004897b0e8a2ed4536853b172e28b447781570592280c5d78a0f001e0a24598400f9762000c0048745176a29b44bd853b172e30744778a2d18ee00645d988811376166c39d8bad02ce18dc256860b13520bbc4a580550e5100260018bb10032003c004835512f604cc51688ef118e2c44270805504761c7400d872918ee357435b8d7b0d8e021c505880307d60b0c31d85330a1d00460018bb100362ebc01e8019176602141ea83fb10ee0fb444e40099762000c5d687c7001e25ec00c8bb3028200244bd8bb3145a23bc27082c900362ebc286803d004e011c31b85790aee004463b8d5d1af628e40f0883f161226bc0b74011975e14a4029841507f6029c184887706ca0d9c1f94009801e000c5ba8bb112f600645d98a2d11de231c270823b0186006c5d7850d007a2b2400e8bb10006006c5d7813300aa00441528008803b35746bd8a0f0f1e078200dc1910e05003e0018bb112f600645d98141001e0aac0b38593003614a402f883505c6268404983e70e45006e0018bb100322ecc0078a2d11de25ec0a082c90095003e02d8baf11ca2eb43e38bb100322ecc001897b028228b43c382c909a2003c29480a700560a74017801b003a00dc214837100420d34068402f80b6000c5d88019176625ec5d788e5145a0b24017800e805714a4053841500a613445d6895f021a026c08c811b023a00ac2cd8581058e070462f8505104a)) (q (ReplayFast.packedGroup 5 0x281c1fd80ad0a1a1bda007c1f3011500362cc816711aa02442df85b70776330c1d882ef05d6107c20283d90b2e241c051883a800b001c5da8bb1168a000c2cc816700020a7c144818115ba1fdc0028bb1000600040c0827b000e2ed46768bf11bdd00164408a6d00f2004440c800d000a1db2006c997111a18dc018895b1331002e0008003053e0a240c08add018e002c001859902ce001c5da8ced0002060413d80c7053e23740068091002e28ec5d88b45183a25fc2da85e300ee01c41198881138e090412388d5146e17a44b084050319003646e80030b32059c0038bb519da0a7c0c08bb1168a25fc2da85e3110202944e189c7002234d4054833880172ebc01e8a0707f602b428686f6800b1e9c3d18c9b0845000e5d68007176a000c53180211761000e0038bad1762002c0018007175a2ec460e8bb50f9a0014618815d0a7222045368a6f0c1a007c26986bd13ce30fc02e800f05ea30c40ae88810c1a007c176860b000e2ed40b183a5196e2c941ac800d0071003e51980dc80172a845d94005800e2eb45d88bb50f9a166c67e4003800e2ed45d6800309122ec2001cf07000e2ed45d687cd0dc638f40008e691faa000c6ec8b1b00162ec45a28c1d000a2ecc7e285d500262ebc77886d911ba17443cf8539130a28244408a6d14de09f405c89cd0b9218846b3854f11560a946d98ce1002a001c5d68bb5168a1f344e6860d03020a244cb8017001e0d6440c8059029a070a00acf810d3a107c6a889a3002a01cc39f801c802706041448003000a2ecc0038bad17622ed45a287cd11de14e44c288810172273430682b300360a42002c007175a2a845d84003800e2ed45d687cd0512000c4778bb1168a009400d8539130a33f45d988810172166c15281150012183417882fd015a0012004c9a3022e107c509872f0d3a2252001c003000e2ed45d687cd0302031c5d88b45004a2ecc0138013175e002446e8af5003222045368a6f130a28242e489cd002e183415288e7103204542fa89a90a560bc402a87a90f4e0bf437780ee803300645da40138002000c0038bad176200945d980271fea17547e28c1d1eae2ed45a280c71faa3c1c3e6828913ae39a401e804f015a0fec4b18f43005222045368a6f0b4e389c4fa8ba7017a176430e854f0f3e36cc2f387ab1bda2464718873f004624ac24787c5017e109405b86991fda2eec4118f5f1e9636b47878efb00263bca014cbb50f9a14e2009c5c9002e004a013c5c709ad000e0038bb5175a000c53180211761000e0038bad1762000c5508bb28007001c5d68bb1183a009c2788ff51faa3c1c5da87cd0dc638f44eb80011cd2) (ReplayFast.packedGroup 3 0x17562e945d48bb1000e2ed44c28007176a00045d98a5705120604001857c80030a240c08007176a00045318bb10a72000e05c8a8c8003001447782890302001c5da8bb1130a02e4546801b0012000c0028007176a00041448181151a14e44408079053e04542cc828105e218dc056895b175e26643e4869c800b001c5da8ced000a298c29c8bb0800b000c093800300020a7c144818115ba031c008800b0006000414f828903022b74109821104f6031c002800f0026220400683a5079600c426340138002000c0038bb51762060413d8ced17e237ba008cbaf007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000040001000000000000080009000000810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000040001000000000000080009000000810200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000040001000000000000080009000000810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 84, 87, 103, 156, 174, 207, 219, 235, 250] 0x400080008008000000040001000000000000080009000000810200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j10.mp hpred)
