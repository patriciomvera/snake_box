import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb8569236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1822c457891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x124898)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x102a03) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122894)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x1722644b889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224446889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3746a855)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x121812)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c234467851)) (.fork (leaf 0xf61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5d03a)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc53827) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1622bc568a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123896)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc4d82302)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x11718d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe05b924c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xca58d240)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61dc3a873) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c457831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1181dd)) (.fork (leaf 0x16a2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c336)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f45682d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc357f23c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744680d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c678cb)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xce595242)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7506a)) (.fork (leaf 0x1da2b45582d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbf57723a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x102169) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10415f) (leaf 0xb6565234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee35c69897)) (.fork (leaf 0x18624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd5da4246)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc6d8623e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e27c4888f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12781e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c629451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x420740c815)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x120890)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c428831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb956b236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd85a9248)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611421803) (leaf 0x112a23)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2544681d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2944682d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1422644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12689c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3446684d)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43a839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcd593242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x72064)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x126645274))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d80a)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xb5563234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc56891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11f88e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da394568a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe0dba24c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107145) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12581a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb355f2bc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da39452865)) (.fork (leaf 0x1b22844c889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xdfdb824c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a625449883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xcf597242)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x107147) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13225c4a889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x107151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10f1ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb2362)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1d22a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c6785f)) (.fork (leaf 0x10e195) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10915f) (leaf 0x11b806)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0x108175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee39c5b8a7)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec578ab)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c45788f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120810)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a625c49883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x104a07) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b45288d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11e80c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2744888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a869) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x121892)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234467891)) (.fork (leaf 0xf61dc39833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6a054)) (.fork (leaf 0x1762bc5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbdd742e6)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142854))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4578ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11f80e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x146685286))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba344668c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba354668c5)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2c45782f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1d439853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x103145) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbbd702de)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x140850))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd259d338)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1da2b44682d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1da39462865)) (.fork (leaf 0x1722844c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744680d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x145683286))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12e25449883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xced96242)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x101147) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbfd782ee)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x107169) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x139842))) (.fork (.fork (leaf 0x10815f) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b635c69853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc558a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e891) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12789e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346584d)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235462855)) (.fork (leaf 0xfe1dc39837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb9d6c236)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc48831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd8daa248)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c6584f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1141dd)) (.fork (leaf 0x13a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b45282d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e821) (leaf 0x143856))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xdedb624c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba36c668cb)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcdd94242)) (leaf 0x2023045f8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x73066)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11d88a)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10416f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x14624c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x19222424809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc658523e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3945a8a5)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe0dba372)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23746d89d)) (.fork (leaf 0x14224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234467891)) (.fork (leaf 0xf61d439833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5b036)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11a804)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x123816)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d439855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc4581300)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11318d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xdfdb836e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1be36c6b8d3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3986b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a88d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b44682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x111195) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb7d68236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc54831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4b81f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124818)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea35469855)) (.fork (leaf 0x10c175) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xace3178714855f174457485d2855b15f42d842ab925e230a152c105022605a2150c8411086299a14fc5b115d216ba083c10702d10a763ea883083eb33940fa8ce6851b20cc58a883084af095c529408f811e155c527428788c2296a142c91b0b0616c2141c27504e2054a137c16904be1f3c41c426d94aa0e141c6805d0772059a128c27904a109ae21284270d4904c645d8131118109a60a183aa84cf18ac352426591862c4c46042638e6a097a130c835162220e212fc845107e05a212ec35d04b7122422e4259891a288c52742559196095212bc13f113a0956467816884a309dc0a9424f949e122404681e2849b1abc57d86a8849303ac0768166848f284c232424190d621b40aa413f94a6226409f889c84770b8416f8152838b21a40e24235857a0b0c0b342339dc23bc20d0c1a11a8d08be0d08d44845b06846a1422b83423502114c1a11a7d060e0c18c5c844f060c62d422583063162111c18318ad08860c18c54830b0614627421d830a313210dc185189508660c28c48842f06146234187830e30c210ac187185d084e0c38c2c841f061c615420b830e30a2104c00b1841081e0d68bc883ef06b45e341ef835a2f120f4c1ad1785077e04c8ba6833b06745cb41dd833a2e520cfc19f171106d60cf8b8683232de40da819116d5076e0da8b6683b328fc12441cb848e1f0c52a41c991fe2c6448141c5925e23f20e0c6af15ba1ab20ddc5ef0be2299a0dcc7bd135a1fca0d8c16f0a5a21cc29241a19a76000469e419b8e461c94393872902d2217c4308a6683332e7c5d081938a6e29320c3cc2502e2309a0c2cc43188a05163188633149e051452b418398a205dc62941818b0a2942069cc11181e2f8c54a409b97f2034c5fd400b8016302c5fc8bfb01ae002c0ca81ad1816026c5dc8bc917b6002c0d680991816026c6068bf117e62f8c5eb8bc703722eda06bcbcd15262f3a04dcbfb17f22ebc5468bb0801706ec04d81ad179606545de81a1175a06745ce80d7030606140c381930302002c7778eed1659002e0058b3a830306045a4419383322d4a0c3c19316c106160c38b708307060c5c040d783362e3a04dc1ad032a02640ce819f17be2f845e68bcf17922ee45dd8baf17622ea45cb8b8901ae06440c28b6916d62d945ac809b16ad035e5bc8b7316ea035c0d841bb835a065404c8bf517ee2f8c0db8bdb17922eec0dccba7173e2a245d041b797c62f345488bce836b06d45aa816b16ad06d60c28b588363170c52441ad977e05d45e04195813206845d54099835a06c40ca8191030a2dec5be8b7516d22dac5b28b5901322d5a0d8c19f171506b60ce8b98834306840cf819b171906860ce8b9a833f2e0c0018b84833b2e440b78b928337060c0ca8b7e8307061c0c18b6e830f064c0c38b5e832706640c98b50833306640cd8eed1dd62caa0cdc00b167106660c08b46832b060c0c88b6c8307061c0c18b5c830f064c0c38b4e8327064c0ca8eeb1dd22ca20cac00b166d064e0c08b448323060c0c28b5a8307061c0c18b4c830f061c0c88ee91dce2c9a0c8c00b1669061e0c08b42830b060c5a58185030e3b947718b22830f002c598418583022cfa0c1c183030a3b9c7728b24830b002c5994183968206065218b3c801728fc597400980122b44005417f80122b3c005417d80122b34005417b80122b2c005417980122b04005400780122ab40054005800a29dc0034177800a29d40034175800a29cc0034003800a29c40034001800229bc0014171800229b4001416f800229ac001416b800229a40014169948a29045314167948628fc53041559482291452f4153947e290c52e41519472002a0a7c9f9001505364fb800a8297251c0054149928a002a0a3c7ed000d04fe3f4800682731f9c00341378fca001a098c7e3000d04be3f08006825b1ea4001412b8f4a000a094c7a30005049e32180068243190400341178c7e001a08ac63d000d044e31d8006822318e4003410f8c6e001a086c635000d042e3038002821315bc00341078ada001a082c56b000d040e2b480068203159c00340ff8aca001a07ec563000d03ce2b0800681d3157c00340e58aba001a06ac5230005032e29080028193147c00140c78a36000a062c519000d030e28b80068183145400340bd8a26001a05cc50f000d02de2868006816b142c00340b38a12001a056c507000d02ae269800281431344001409f899e000a04ec4cd0005026e2658002813313240014097800e131c0024095800e13140024093800e130c0024091800e13040024089800e12fc0024087800e12f40024085800612ec0004083800612e40004081800612cc000407f800612c4000407d895a002203dc4a7001101de21f800880e70d0c004407186820022037c26f000901b6133800480d70994002406984c20012033c22f00010196113800080c30894000405f82aa001202ec1510009016e0a7800480a30534002404f822e0002022c111000100fe087800080630434000402f813a0012016c095000900ae0368000805300bc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x278407f448d891212341ba8a56823305c40b1813d02310f8e00087ff0fae1eb21a7ca510f120f8a19fc171069e047c08c407582de02940468074867b26a44d5833f06790b460b782d0837300140dc425d84ba296a1eac3d514b106c62c986dd036112d62d98ae10b71039e52686fd15c61bea071c0e301cd028e0ba80a288cb119452d445d88ba296a233c46714b50eae1d58a5689671c7452744b18e32293a257c6f9149912b637b8a4c89571c6c52744a98e2e293a003c0070f3d0c261848a52894f00043d6417b82f62802252c97514a912864ce8a56893f269452b4499933e295a0bec17d1451125e00287f2892b266c52b44939346295a0bfc17f095112463af8a5089171d6c5284485913e294a240c89b14a508c6000823088ff22745294385870a295223ec17102310c2e1858a5286230c44529447b82ee191223bc16b00650e361c68a5487130e2452a4387870e29521d8c3b114ad062e0c58a4a80c7000c031418d831a292a0c7c18f14950fe61fc8a5887e70fcc52c43f787ee29621fac3f514b111d60b8860a83cf079c52741e583ca293a10fc007043d07ae0f58a4e87f70fec52c447392ee2952231c97914a911864bd8a5488bf05fc51b4009801228ea22ac76114a1114e37a8a4c88a325c452a40e181c2292206fc0df1491113e22f8a5a889b175c524444b82de1492224c5db1491111e2e88a48888b1764524442f8ec62942109c5d5149107be3ae8a50833f1d6452840a9842602a460c80d3181e304460d85e717f62ffc5f4819f179a06045e740d7979a16445e740a9885e07bc5fd8bf901ae07bc5fc842f0152067c5f58bd103d20eec0cc81dd036a0f3c0ed8b6314fa2d9206bcbe317d2035c0cf40a9979a02a45e743239bee0c8c6fc444394a21d6c581875e831306245254441922a160c0e4443f84f609f40a9443d8eda14d42da443b91fa2c5c48143e194b20fe41fb8a2f07c110e6524821100a6037a1aac35502a510ce0b587f90a0213521e7c3cf16ed07be0f78c02871f0e3c75a4431871e3aca217c1ef180906660cc8ba287770eec5d944279b560b146d6441799ca1cac673441394b210141ef834907f110466fb88d11bf11026148806d0525101e36381c702d21006002816687ff34840fb8d1e87e333cc67a8ce519ce33645558cd087d736ac4238dac87d31c5452743e58f121d621f1c58f0eb10f8640188fc87bf27ac2138a5687bb050c1d843db853229ec14a43d984860c221ebc42507ab0fe455c83f087a723344648a6687a321bc12dc25b14b50eb652a824308e20e12104c42d02b60ff20fbc78d14a1077e2a985d0836f18bc35241ad86362344529419594aa0d442018384830f0eb452b406782d61352013ca5907f20fd40138066830b293437e8af70df1060e30986f480cf013c0338152813721cc43881548133240458e88fc80170f441e98183030a0674620818703ee077c0058099032a06b46108c0f18462f340db809b179e30445d0859881372e9c5dd809b179e2f346088c0f175e2ec406685bd1491026e5e48bb7178e2f745f8809b180d077e0ef8bd70412034c5f641f78412034c0fb8bf11812002c61143d382c231aa1e8cc7d18dd08560b08c68833b08541e881ef181206740fb8bf287a3307c0f78c0317f22fec60e8c11152e303a0f7c19d17de2fb40db819f83222f4a0cec19103be2f620c8c1ef07a20f4c0ce819f079e06421e9c19917490f461dd8bb4879f2dcc2828b74879734b40038d2e8793359c0028d68878f35d44018d76878b389c49a8e248787292c74384191d110e3e52d8eb1071e3aba1e0ced102fe3b4a103ced900123b6a0fbc1df17ba081c1dd81951771077e0fb83c10332077a1e0c3bb176d058662f8a4b18c2058452c43bf9ab21f746ad41e383c6293a1deca4f0c5e1e0c38e43bb975e023c5d843b9981e30442ff85f902d10ece6d28db91b7636ac6d68d9f157a365a1d7c16902ea059a1d4c7270e4a097a1d1c84f02d10e861cd873705410e7e44b8a52873b1bcc526410d8d4a0434354439b8e761cfc12f439985b20b3c0b343958f2218a4352439199ca339c3a18a4c83db07b4527438f88e60df452a438b88c6296a1c1ca490b1e0dfe3c485d086fb2844526437b949217541a383798bc205a21bac7db11890dc652c840d02ba0fca1b7c14103c50db61b5836902a50d36529889d161a227a1a3ca490baa03a42e84345846a0a4a1a1c89914a50d064b98a54867f17ec2fe8a66867b26bc4d589a9135a05a42fa85f714cd0cee73589b11cd90cde4828af1120d09fe13f83f6866729641fc8abb07e50cc667281ff19cd0cbe3fd81548647238446d816881cb177c07285b6863f326465740e781ce292218eca5906ba108c18743199142294a18bc7db13d20a3218ac6290e290c4e4cf8b1113450c3e1f88a58861b3a6c0bd8e9c860f18940b440ff93ce1f4c53388d91189039607280ff0bb90c163fb890485f739ac73689bd137e05a217cc1690f762282179c34b14a9038e5248a8b01c5023e047855514910bc66e78de282f338c40bc8e3285bb3aec16e42e9957e1192173c71f149d0b8e1a8845e858f0b1c76242dd858e3b0a16dc9ab1352299a16ac9a114ad0b462b88524859b1b6c30542b3943e0aca165ce6b077a39b2164c83b15ba20e2163cebf02fa3b02157c2af1491)) (q (ReplayFast.packedGroup 6 0x29242a982ae826f04dc24a4605880a0fca2e4c5530e410b6645d85c9118a03f40b441b59cca13e42d68e731cea0b2c72d8e6083230b6414740d38322034c0da45f39b16367a2f8ce6b139239b20d9cc93036632520c3ca57030e2ad41d845ef9c9e398205ac1b70c5e02d22f6cc930d8e32522f5ccbb198517a652786230d5a045c1734109949e188c25981170d5903ce079816882030424080847e82070c6408183428147022c05145db906a2c3c41b45d999261afc64a43b794ae397416584ef1cc639cc2d643b5876e0ed22ebcce50e7a339a05ac0b50d59174639185d08bab140c52445d38f8218644d784508abb293c392855c8ba31ca453345cf9bde38022e6cd49048a352a2e5c42307f517263e788c5028e20ea2e3c59f04aa23022e2c25f02d2170e3e7883a8b3f2b9c2a5859e8b7b394c2d7ce631ce506b60d681668b5b0f1411782c70792085416e8226876b0ed453245a58e4e05a22d1ccc319b10d561aa8a588b4314b422541318a060c5a083ca490aa62304098810708991676524893b0b39167e12a81690f9e23122ceca490aa6140c22345998a56112a26cc4d900cd165e52786230e4a12ca2c8c44915ca084a17cca5304ae095429982f88b0b138c2f085b68ae7296420283328ae329242ef8549089915be52987c1141e0d0a2b6c54f089515ae527862f0aa6287c1f4437d94260df4529456990aa2144533451f94aa145c28f456787be0fd2122c1cb048a294a2b2c90f123a0b6a1d1c3a30e7a1d042b243a38e721d043a1873d0746299a2b2c85302d1158e1ef842d10610f8e3dc83e28ac3103402182908abf055429e80668abb189c259455b87be0fd22acc3570a75155e32a819e8aab151c2ef85dc8a7f1374033453d8ca619440aa453b8caa0fca29cc15d02a514de3d887c9094d149e3c0878f05b514961a382130186145a189c31314ad148e1498ab1052d12fe529852d141e294c3e084be8a4305a412f87d11075147e52a846108c61ef430c81688a3b1864256451b929625340aa451982b6292a28ac94b0a29145e4d689af02d114563db83e286ab0fcc55183fa86a70d4c1aa4513846e08c2288c45d0a1f073c0e681528a1b00ec23c4205840a124209ec13d08f9142e0d581af02cd11e6121841505210df61be847914a9142601c816508ed141e2c3844a8983245c1948a52825b04ac0968494897f294c4888342897b29443298595033d12ee201827307ed128e6c38d9a8797361c6d043c787960f1a21bcceb19fd10c66758d04880f32fc66a43bf997e336a110c221195d08a66398c8a82c30584642421998e632120eec3bf03ba08641148d50877f0efc6c441dd880e07742608d16880f0f3c25f8d00879f0f0c25e8cec87870a0c25d8cd685070a0c1e78cc0850708841e18cb08443085c1108c9a842f058410b8c8682c3082c0b08c748067003c006816b00aa0a0c0194335927a0cd21d7c2d9109a215c16783ae87831afc0df8406859b19444a681710c56184c16643bb9466219a1c7c4a3086d0ce625183388323064421841b583222ffc0da83c1182d082e0c8820b07763002186c30d071d0f161e2838e89f339a473c44f59cce39e2278ce691ced13be7338e7689db391c72c44e99c8e395a273ce15045913966f98e0689c337d470244df9be6381226dcdcf1bc9135e6e88de289ab369c6de44d39b5236f2268cda91b7d133e1128d928343342c0d044cd9a1a0682265cce319ed13266708cf6898f338c67c44c5996e332a005c00b194d130e0058ca488632ffc1054191886206445ea443197a22faa103cec9040d089e7638206843b3b2476642159d8e3b32054c0a9191d076e0548c8c801702a40058c90833b076c63b40a988620854113821d0152067461f443183b631ea1ffc1db18f1081e7658206858f3af4163438f9d560e3a1e4cea708610c36742830c878b3a0c186422f9cfe08ba116ce23045908ae710822a82f3387c0bc83c51c5505e60bc8e36844b355c11242239aaa088a10dcd5304350f1e6a78218877f08a41e383c91a9a0efc6ae43c9879235aa1e3c3c71af1068668e81a0841f346c10741e99a3207a21e5cd1503b908a626082290796344c1ff8d2287970f2c69844c199fa12fe67484bd99a612ee65e83cf995a0f0e64b82219906085e0b08c70841730540da4161878205841108217186e304c105416182c2318a1e0cbfd07772f445f3419996ca0662119cb630331081e119820707823b5a103c2071dbd08ce11983bb07823b521ddc2071db90c361868e9907863a3a186c30d1d4508be1178e9707863a32117c30d1d4108b611683c51c5d08b60bc8e3a845708ac1e28e2c845705e471c4225844a08ac1df8d6484570f246b94225878e3602111c223044a0efc6b14225879235c2111c3c71afd086e10d8223077e3582111c3c91add086e1e38d7c8433086410d83bf1abd086e1e48d6c84330f1c6bd41a1834208641ff8d2a84330f2c69c420f845e083c1ff8d28841f0f2c69b41e9845a07a41ff8d2683d30f2c69a41dd845607741ff8d2483bb0f2c69941db83b608940548c3b0435076e0b08c66836b06d41118219041e30e20dac16118c906660f483bb033207740da81db079d0d8e30f8a4c86af0d8c52b8357129e295225cce9107be3a4a25bce1b1c3212dc70c83291c3512de48b8a5281ff) (q (ReplayFast.packedGroup 6 0x2a62e680a90a7e3222054c0a9194114fe6498c95154e3202228c57f0a7d0d062288b2106811c6e29d8a508e3314d42d8876d14a11c5e2018239052109a652b848904d11c564f1885310651c4e3fe84d88b970d742e5471188aa23e4217470f82be142236fc6df1499161e2c3858b02a91c3645d8b1b11791c166f78e631c021b9433741b398de08a45258c9d193e06cc381cc8104311966529891708fd19360c985b88a4f011c03342338f7e08ca265c25502d21f4c46242af949224ec157417d940a05f2263c4cb098e33946738cdd19a22aac66745258d1607ba06bca4917f2035c0694445818602dc22244ed9492149c292422d845a13b210dc22d0cb107a60f4821a8b9b02a465144ed8c9a13b2112c64d1ca9088e11185cd044a3652380c2231b211bd61118d8e8caf384c32b448f9446123c527467f949a1dea309c0890c25028e01080a28c2f247c37a4135823604d21dbca510f120eda1bdc08906f51426053861687c7252c1f145078dba14b428344bb897629621eec2790a1109ee52b848907b9094e13d825286cb0d9433f41c790f2071a320c64114a5150e36c85290a86112a2a0c6dd0a8214a4283451590e214520ecc24503b108a61e382288dfb24542bb89028da31b6436844a98952293a37dc07714c90d7e1af836102a51be63c1853d0ec91bde52d836d089d1bd629a87c1141e228a379ca5904a21ba620183f284a70d7c12946e59c22195a309c61314a91b4e02b84768c27145c30c84a488eb184c23a435986b20d6c0a946d18a5a1a021ffc3ff0cb11b3e6c18d8a8d9b0cec52b46cb842e088418f81b319011b0620686330ce90c86190841114a51ae63ff88010d69193e6fe81798c9e38340bc46b7938239b235ac6e30dc20552190cdf7064237e207acc11181e03d42f38a488d6707bc584848a8d630b2c17d8a5685af36ac16b8dac85a736b41698daa8d5f36ac55e8dac8d5721ec47e46a794b21034353432f8ffa0cba353c65507ed1a7649b85031069170e49785c28d1728bc5284687949224dc223460d922a2422258ca51033e2bac22a44ab89562be4258437d86fa29322bec57d0a561b6434045bd949e333c20b83b199b233ba1d5c64d0b790cc64838aed11f909263068a5283eb0cc40fa8a6481470924051406b875601ac1d846858c4a27a43538b030d550ace1598a4e8d0721dc43c81548d0321e42a8844a8cff0b7c138c23704e2094a01cc03905210fc667a83f1199e336233cc237053519de672864519cd19d614a8aaf05250f66260891507b2294a092c1251495029605280a702a519ce1928a648ce338047398e111cc6195c337c64d1ca519b6525815d0cc1117e3b789d108bd19ae29881688cd316542c9815481c3037c54780e08ccf24bc45d44b78ffe12da185ca5306222a1c185449994ae127c57d84988ccb08d414a46638eda14d42d8466194961034330460b8c162942330c04303110d1613983448cbf01340b3465d8fb2129a18bc92f062d079e52781eb1516079a31dc583123623fa318c3270ac10dd649783748c171e0c25e4589949604940c643638ee2062a09ac13502ba11f2092c12506c629522b6cd971b6a36dc1f58d830945071e2c4856c837f324c64a81bf038e059a1bcc5df06f101460c48051031516b63fb891b120115e607780f114c901be037816685c7296c23882e289d315e42da44e7851e2ae414b44b7926e163c47e423394a6182c24041b5896e08cc0da44b794aa08cc73284f90c7616b21dbc575085d08ae11984b70c62369426882f109be139c27483b71ca639141158e111c0237bc6ef83b31b9912e611985ac87ff12dc2734179896e05e21e3c4b907fd07762e683c6833312e42e6819903ba368210dc5cd04350f3e25c8199079e3412111c5cd0445133e2e684ce833b12e40ce40a9897202a21e1c4b903320f0a0b0c1990972058232dc19909720f3c67f42218972066411042178972066410b420b8972066410540d3897206640694283897206641418cda898b002c26243c584660f12186c233061908be119822e89db18c427646598c6213a232bc4b7045508b625b8e170459193e3188e428c9b18c4722457b8af615fc0aa464b828211f21f2c3e514a119260a181ea8c8f0fc465c8cc286f7292404884f706f519163a0873d02d1190e52b81690a2e1f4416a464189022c2c23f463f9b560ebc6d6416594b210b40b2830e8c1b2454306463d8a0627a441845e79822179c607463b9ce639d419d8e5d1cc118e648a858111fd18de1f98ac707e918d626089048c670afc1608a648c572964206815b07ed187e16383c905ba18aa254c4a9160a0fa2261c9b1079a295a0edc7b70681002e25c84c303b63204319861f0015076e0ed800a8c6706cc636463194b238f41ab8e3e897330cc25c8c33186a049452544b994aa0d8c61a4233897229620ccca4b0466011c0cc462b9d9e081a30fc19d0151187621183fc8c37188c35f86ac826f04dc249458d8b1216340aa461780aa185601b84768c23113405984468b0b178427185850c1f2b7c2d945e38bc6179453341cb94a6072c306c5350685182e5708318828f051c09c84808a8f29242ef85470899153621283fc85a31534168451d949a1c9428e46098fb6269a089c453022612ba129c25304610ca6194892114a5181e01d8476855f) (ReplayFast.packedGroup 6 0x89473148398522209e3cc85b08daf205421b43dd8dae0f72365cbe318de209c18f80050d951abe6d58dad0e861c1a2b6c5ed063d02e605c85b08a131f8c357856c81af035c105850917c506960d28c80906b05dc0b3482f9a0e083a416c6d50eda1242415cc9d0fbd209e5f18c6f14960c7c2bf85d9077120861e08c94903f36d43f141bb8376145a158c2a905620f6a1d5c6f503d20eaa3f8cdb909be1e3c1ff8ddf09de37bc3f84817863e331240ac31f080d20366c68d9e901337ac403cdb50fc6376a3fac51705a91fce6498c95037e05d422447f18ce212e230fc66f1d4a187a316cd0303d1187e7318e73045e187a2d7c0fb14c90a5e14c8a7f052d11d6277866f0b5e12e21eec62d08e90e6e02980a707b904f60e6813c84c70e6c131471389e61c4a3f7ca0d140e299a3f6c1550a0f153c28343e58f120f9458381ee81c3038452445698ad220ea395cce50e56339a3f5c78b00110e766d585691b590e261c6838906fa0e723f4c7d1109a20ca3f3ca510ec21d7217eca1514cd0bae17582fd08cd0c4e2c18a5080e72bf41894047808e01ca05cc0b90b69060e29a8a0f03051f9648a85b08f9f1404033456f8a6a15ba3e2c72b02cd1b1e637857e8d7f24fc004431381220254189413382661f12335c2330cd5112635f86c702d10dee1bc837b09ee2b94224431394ae145c24f83130fa2189c0b447af99ca33ba060c0b301821aa225ac4b50f3212be3d784af0b6900d601a87ce8f7726d44dd8a668f73160426e85b085a31b6416847098f6e0922383c84d02d11bee434892f12090a9e01d8477054e0a52293c7270e4a17444258168892b1c2438384948793140429340b18162158216ec3c905b901ce148829500e61bea3bcc91510d21de23d5c7db106511a6214863288cb296c234848308c911b6234846d14c91de62bb893312091bf643489330df91dce3ea82c88d971eac3bc43ab8f721eec1d544f98f7613e22bfc7ab0ee61b2a0dac7bb036908ae3dc87bb045512e63dd84b883331eac3b9857f03310f3e3b987ab079d136e3dc84da85e31ee417843c38ee61eac1e141618ee6058232dc7730f56196a110c7730f56088210bc773042d034e3b980d2863f1eac18f42838f561dcc14144c58f561312005c7ab001632dc66642c78f760b1a16ec7bb05b91f8e3dc8dca8fc31eac65a47df8f5632ca3c7c7b91b991c7e38f878f05311c7e48f84eb0b6115be48f856e89ff14d43b684ff017216c227fc76d087a1c7c25a43a189fe20c2073c18501cd098e1d0826305411f3e024847688cf296c2338aa9089d038e15380e2854b04fc152478f86521e3a3e6ca570c4a26bc24947c98dbe110a38ac4fb0e29169639285a48e3f1e64257c329052111f608f847c81cf12bc073837d0e3d0e760928452824f04cc23e411594ae189408782d5022a0e72087c10f024e0b5230fc7bb061a187a218c43103d11f1e02f81668f8b046c23e428f882a0a3a3e1c6af1b2d1eee3dd8a571d6e288475c47bb9d6e123c75c47b99b8221ec6e147b399be0fc23d7c5b515aa16e2395c72b03fa293a152c453054a12ba09ec11f02791eb65298869122a11fa3d5cca90dbe32aa3d4ca59081a0d52323ca4f19a2337432347a786ae1c6a3d2c041058619d23d1c04106891e863378e628f3f1ffc40081548ef702540488517137a2954201877a8f3b1e641484039864e00e229cc15f0a711e6e21b81dc8f2b295412187948f33011c5254797920a02742d8479588e20e323c7c0470b611e3612182988f0f27a43e888010a0220da3bdc47104860d441c647798ee6292c0df80f50d951dde67281f919cd129e0fe8cb919ce330c1d840d982aa1a0c25340cd8ee603640668bfb181e085a3bac77314922fe42f382168417082c3b9cbcd03022f3a3b8ccc519b21cfa36fc6df14a11dae281893b10791da637a8da2873f294c48f8535073d1d8e238835105c62aa423347618db61b740aa420b8416034c2f38bfa8633294c48883188ebf10341fa449385aa2c4c249456b949e1e442b5475d94a21db4221475b9b560e646d643b39b720ecc6d58dad0e86362c42686770eb307a46778d028eaf05e4727475185620aa414a433f922a0cfa188c11f070900be184802f06210cfe29a88a28283050419f41e98afe07a20eec57f03b9083e2bf820e899b15fc26641a18afe06823a7c40314b113e672d8a57044a398c0da84f91c9e12e4725833b1ce505fe237817e869f2944328834e89af29641a4840507ed0eae6c58da5076613446e684d71bbe137c6f783ff1c0213bc37283ab09711d2e2ba876d0ec917ae67983f1082e17aa1abc35714b11d2627e845084b3096424484a08c8b1914526470d943e154438645e98c4a1aec3564109949e17a457381088e8f293c3c186b502aa18a417347458a061e2408647439b56215c6d6473f99e232e4203467394b219cc29d459d8b3a1e44524473d90021404418473394ae125459084a08e6324443fb83368e5f13ec42b88328e5b396c1cb8e5c8e531e443178720863b29642e58aa106391c7e1c281248e3b130448885608cd719ac52945338a66095a132c2550996152c132419594aa0654201805d80ba0e32223c54f088d19ae33582568467294c46582328ce7103452545fb925e0c122fac32d0ce517362fa85fb05f515fe688867f1a1d)))) (q (q (ReplayFast.packedGroup 6 0xf6c7048917064a0cb46e9892f066e09b40fa82f10402137c1ff86a90ffe29541a88a4d0912108420d83df0f0609ac1ca861b01d6083410f81d708b91aa66688ea50ead1a965258657016229541a88405149a293c3c783ed0e36294436a87830eda12c457887ae8caf292c0588a5506a210143c783f310060c4e48a83130df512d652889150a6a1db42c184b509fe213c2334623912629422e2c88f14a116ee36f845c828307340a0458786fa119a1eeca4f0f061b541ee43959492140c49d84470b3a0e542c3459f90a63042098c93b026110c63ed893b0c7907a621887c503d1111e3c486510a7a161c22344518a0211422cbc53907e50dee044837a8a6337f432b44498f121a921f3c25f0f0e05a2101c7011b4501d60e7807482ff080c0bf43dd949e188c392859686f30a8416442e784be171427d85da854f05bc1b6425d859a0552119c2db14ce272c239422795ce0b9a10ac531111102c6528888f016229444978337122904de3ed892f059a04da0c1c3bf10c1042e29e810b02a904fe0e6825c826f1cf40aa410f839e0972085c5010f0606da028c05102cd0406317813681c7085411340bb94ae18bc41040b18216294452c8183158e0f9c1ab8a4d141e200c525840d07be14d43b68583122a08cc02185610c620f6c05880bb017e092409f8661031601443db812502022b1c52b83e7100610341ef842d054e038c11a836d0f1205d4166816f0892055429e83788203200458c87610dfe04040874233922a29442c18a4d0eda14d452c8183158e0d5c4018a4b081a0f7c33184ff0e3e02743ff87610b0608ca087ca570fb6043c38383af106602cc05685ba86f302ac354423394ae0b343e6879f11221c1a085ca5114b2060c5638a4d07be042c527407394ae01cc425410b94ae15b4410810b07b9060e3c78a4b14b2293438a859f100629443d48a57059a103429d8a0f07be14d43b68583122a060c17587ad049208cc3db88390eda14d4401840d07be027405587190b7615841ed80b10176038c3c4810d06f120e63b0815508a606c44ac8963116222cc24f48298c4a12823d7ca510daa1e0c21747158b3e29643c78a4d0846292c401840d14a214ec0c1c7ff14a220043b08b19141e200c29a876d0306160c48a87e702261e7c2178a2d145606c43bf82eb0f5a095c1e988b10e290bae206863105d620e22cfc78f149629644018a510f52293c3c18a4d0daa103429d83df021209ac3d742ab8fa61cca135c783163215b4314826b09f620a42cf8255055515b63ff856d0f3d1ebe52b862f10411af65248a570f9a24cc1b0837b0ae2145a253c4a70f5d165e1738ae70b2d1aee35d86bd14cd060e52686db0eda060a449c0d317f621363b683b68eaf365c6d18d830fbe330c66c8cef076618b43f08d8b1bde367c7008757059f207c167884d1b5921f606982188e8736e43f042cf9b2e360c40f87431b5636b420382cf10f91d0e40f83b50e86128c33b879a855f29242818791055d038e15180e283870b340e1488f925e1cc2410ca57143e1f6c399412d94ae287c368812d02a909b61368a548f1f1a2c52884408387145433440f19be23802077cc9303863252075c0eb01de03b4078431992220c6439fcae3090915b633486d0837b06f410f44a799a2293c2b684a70e7d133e4108c92899b324c2248c9488f7186423d4223899a088a0d0c1a104450b1e0d084ce843b0b1c10e4215858e085226dc78f09b522363c78de08fc31e3c6ef40a981521f823efcc9f0fbd219e4338a5490d7223452d482d911e29423b1c82d14a10f961f28a508e931d8c52d46138ca61d222e5c5cb14b115be04986128147007c051413d86b604f21eec94d07b90b4629582d0892715bc52943618926295a09ac36102691d5e6ed86e51bd619bc6fe875683bb21ac0ee4771949224ec281876b0e8a0d1c12f435986b222321d5ca4f0dc615443c182b2841f334432387711a0e340c10783aa8bd31dfc2f444f389ee084a26cc4f309b11eee3dd8e6c89bb247c33184dd0ec1188652b89af0c42124a2d0c5510b41064602081908cb7196c0ee476599f618b2254ca4f143e1e0c25441eb8f061b543b2402d83c600b40f547eb94321faa448c5450b411c1e38383ce911f1e0c36a819e8e3f1c7c14a475185521c7c3a8486190c21dc23dfcde71bd50f3e12a85170f7e05a21bdca4901220dea119ca0f046507a61e781e8911b11c411d846691170484250461784aa185a433ca5b08e2119c43383849113233c2424885863e0efa43fc40710fb1fcc18f486f925e1cf219fca0f067d21ae65c865a90cf047c11d46a589fa1a923dfc7d30f7e125a431ca4f143e154c3c884a98c5e12a20c7c18f14f206320d9c1b30fbd1f8e1e5881e876b36dc3f143878eda1152136c3b5070d03c60788a55069611b413648618f8a33ba42fc25f0d390e1e2368386894f0c7c00284a7037d03de60880f7181d0e1e52a838d15320e1a3abc75703692176485892d120d215e507845290a7303c2d7c0f90b5d213e1be847105491f1620b8cd08daf1b5c0ee41f999ca339c0fc87c482af2f8c6378a4b14922fe42f3857e827b055c09e40df8422037a425c09701220254321456d99a233bc39f856d0ced21166688c6f149633bc39f85d7077215fa21bc1dd086e20fe6728ce70cee07f40fc8400844b) (ReplayFast.packedGroup 6 0x56c2a646598afe292a247c48f1442295a20cc659048a0a4217cc2730f390a0e054819d18dd08ce525841913b508861198a5483d307a452641e785f2294a0c3c2210505017e52b8a4f0276079c02f81868e3b088438e4447888e2922090c12114a11b463688a588ea3252c3a841df83be2922175c2eb14a1114632984508fd7213452843df87be2962104c27304110cae2068a5882ff0cac0bf45a190da1682087c10f14b504fe09f8a5a842b0854529464b93ce1faa21ac26508690d9e1b381cd0c950ba652d82e908b912ae2558a4e833f067c52847b585c21ed2315c62b14b1089e527822709651ace3598a508e1f09f4387450790da141a0d6c1ad1bed007600e8019037d007e011801f037d0c6618c8a528fdb145c0b487d309310a9605c82a48f8b29641878aa107f51e1e52687610f0e114a0bbc17706451b1e3638a4a8c2318440b4474f90061d3c1aa458b90061ea21bfc2370a710dde3ed8562835b37e419081ac86e7292427e858b06fd0c2e3cc829280df0ddc0918373061600bc0374253846e094a0f7c40d0ce9067e0f78b07033d058e52c816306d60f523ddca5908060d441aa47b580f201d23c6c4030f191e8e1fd8793945e29423c3c37d08cd1df652885750eb91d7e32a8a508eaf1fdc42f47518f6a197239fc91b0b091c7e52b89e90e651c76141862c853b24bc14e47198ade05a238ac3db0e3d1c1e206801900361e8a2b6c43f0ad918ae21682730c551bce32a83f68623295420281fb86222952051c0a303e607ec53246d1884a18aa2ddc5bb14b519c63458466833719c442c819a8bd7330c3238cdf0bd502ee52b89e901751b1629a89150b690a0e10583c7191220ac662828310c22932225c6dd08951ade2f185b283d30f0c0f4465b99a2196a354c7bb1cd5037e524808d01bd063e0c78a4a897f294c43984be837f06fc52541c183822962352c7ff0cd10ff629c840d07f919c62e8885b033516ee2448286890f1b54527849d090e16ea02ec05d0709195e434888e8c93029c23b41079266041a30dc2f109bd17564348440820f184408345c782b6171628581a88adb1c3c0a9453390d224cc1ca421384260d1c0dd41f183e218ca293c5930da113fe3cf81c489f324cc2c7843a89731fec3b042f985f2095439f424184821fb225ac6d50f0a10ba0f1ca4f0422078a227c77d08a9108673d822e88371adc73543f1941e072a1f6c54f11750a9e153879e837726a44d581ba87bf056c3af43b386020bbc22741e3949e12240a181e2873f293c2448648872b2444196c32f12090c9666183b10c590826206820883bf1e140ef431386a20fea0c1ccb91986060c52642eb8eda160c24542cf893e2bf416a426b84d62962136c19706c509ae52d886901cd09961ef8a5884572c6c1cf421d9b72136a107c79b082e2932103c3eb1b05075e1a8857283830d4437941b79092149a0daccc30b7904a612a86c507a500264988a1d0f260022090c57b0eb903be2ea868681d7087410340e7816229543c78a4b06a21014073835510060c4a073ca4b0cae05740af80eb0476374c6f38e090b8a360c637819d0152002c0588a5506a2101465c8cc7098e33ec1638a510f1e0fb438d84111cf632046448a4d1c9624bc0738a4b0cae05740af80eb125e04a411d8dd31bce38242e28d8318de0674054800b016229541a884051972331c2638cfb058e29443c783ed0e36104473d8c81191229341ef8e4b07b61c7415883371b2e1ffc40087610c4608643ef8cc319be0fc441786f51b46134417884df07fe0484725815d02be38242088de70476374c52a84050562365c6d184d105e2137c1ff835119721f7c6618a51125e0fb438e833707b601dc2b0832d064a33ec38d8e7b1b0629341ef842104da07d4077831f077e21841d9862d0fc2362c6f78d9f1c021b943378ea504561d5c0da8cd11c9e1e0c0db8179104a37f46d688088243295c3ed872f03ae295c3ed8783143e18bc2e384a1024207020ebccd119b2129c1d9862d0fc2362c6f78d9f1c020b3c3728ddb1bd637f40bc8ea509f1039e5f185350eda24542c1811504160cdc752843d09fe1e5c10c87ff0ec21f7c1db80e707122fec082872d0d961ac410741299496195c0588a5506a210143c783ed0e362934527811594a21db42c187ae81d71e3c0588a5506a2292c2028a4d0d4a161c2e2865714a20fb41ef80eb14ae1f6c08a80eb14ae1f6c72d878f016229541a88a4b080a293435285870b8a360c637819d0152002c65c8cc7098e195c67d82c714a20fb438d84111cf6320464483df1c96158431883db0562382448b8dd31b2e24bc19b873d0e5e1ffc3b0862304323a943ef8cc319be0fc441786f51b46134417881d702521e0c2b68629143e070444582648253365c6d18cb91986360c5268cd119b2129c1d9862d0fc2362c2708d9f07fe0b3c13541158a6a1db44978915096a160c175834309fe1d4412b873d022a04a43b0426b89de376c25c8df10ce1075e7358e6d0d6226fc29940eb8d4a292c32b878f07da02c452a8351080a171452684890b7612d4525878f016229541a884050b8a195c1f6871b0d4a379c6c18cfb18de06740548cb9198e32046448a4d14a212242dd862304321f7c6618cdf07e220bc37a800b098e0b1c2118d971b461344210841b082239ec72585610c62)) (q (ReplayFast.packedGroup 6 0x23dc2a38cd080db143c02a81b301a615ac5fd40699492292c18f874119de1d7466c88fb05a2334202dca570c5e17b42ec82cd0d4a1e7c32180730a861fcc04d84f280af2964525815f06a229541ae8a57100631bc36f81570b0601a40d98a591496057c4018459081a0fd402d8a4b081a00942c1815717c606cc0af835114aa0d7452b824508ae0d5c63786df149a32e4166876d0eba330c47d8a2b145a07840258bfb0d96196410c8c1101ea03dc64081a5067a065c0d1818d0b121e7c252852b0b32283c0c28a530e1608f402b81e480b7016c5264069949a0b343b6875d11de23ec303805319021e7c10c852b0b321b2c2da85bf17f5016e2de8cb91985015e02d816680971b7c2c18a4d0eba23ec477876d06a229541ae8a57059a055c3cf852b0b3216fc274404980920d7452c404980ca01245fc80d3036601540c18c6f149201c41228a4b14a233ec316807d1492295c025806900da10c406e8057057610b452c404b94ae29245fc80d30366074c65c8cc3149a292c0ac83570dbe012c5268a4b02b229440ab80371492295c1ab86df0862154c50f80dd0da61ca40c087251266077c08286a30201012e668807719b233bc672872b0eee217c0e8850b02ce012c0d487eb04ca1a4452c8351109629520e9c6df0ad501f66408219063e324c64a807d149215d43c48021078224cc2b8407d8fe629440b58a5706ae29641a88a550dbe1f4c52682cd038e036202ac07d0ec9013e434860c8093295c03880651496012452c835101762952024ca4f0a1e01245278cfb0c5a32e452680650a1e3344038804f18de292c36f800503b206cc0c18cc319b2129c677821919ca339c2eb8c8100aa29446378a4b014a06045f1875d077215fc5168a2b13d21f6c5fd83a30ed501560ac8cd1149e31bc5258cc319b2078425381d30862037402a8606809301240ec81b28093293c67d862d197229342878cd114ae013c52581831986336403b81e1094e33bc672872b0eee07440b3804901ee31bc52581d9043232040ac81af035209f40528be30afe29645fd842d086109f60e980350497037421841d981a6082c5fd8be308621c3c52c41d397f610e40698702836b03d407b88350771037613e8a5881b716f465c8cc280fb143c0da407180ca1b7c03880d317f6074c03880d317f62fe406d80dd00fa29620e9c50f14b20d742b58a5681a33224415407d90c2292a03bca4f19a2074c1d840718366060c0278a4d1972330c44e80d1036632e40278065149a330c44e8a5108b20d5c52582b514b20d741a88a5714aa0b34529815302d6091404d8071097e19740aa40718a72294c0a9893d04a210341fa8071122e0cda038c07d081a00dc204829303b201dc03882a304960ce41c7843507360cd2068ca5900ca054c4508be318de055c0688861149522860ab8c6f00a603746408bfb04321b2a15ac8a111462964525845900ca29440d9832b149a013c65c8cc3113a054c29c82510569228e52a835114b1228652b835d14b1227e67d882e856b0b34525803702d60fd415a8649149224f4218868305460cdc33a891a83c307840ea8cd1076333941d842b584ca24f428282b50fb620c2230c46114a922760e785bd0ec9060e0c18cfb0c59226e0698bfb0aed08c613b823089330d5c1ae8498807309e401c4341868229520edca551296076a44cccd103b91f2e3e587b101b121d648a86fa8d93337467946c39926325436186c914cd1e1611b85608e632964216827307bd151e2a38517059d084e1098a4889e708f452941bb9492145c0dd84f28e430ba422e8a5310ea1cc2077ca4912661e2421880ef0a0620043ff854f088e099c0aa4611923617ea082ca490aa61e1408240b7816e20ea083ca490f0a154c083444d82d216942a58720820b113449981050c2111263128448912f295c312871e87db21e41f645c98f0a172244aca5b09120ba2159c155065e0aca068c0db01a22fec607865888e722dc24c446188c22bdc239482992022c7c47f45918b222922404c777080219da1c6ca571052189438f838c87b709941fc4329864e010c23c429985320ca41ed44af901212ba1edc2950f320f6c2d941c78a56071a374ca0f0549049e3748a58823b0474093489384ca1f12448c2730ce518761ae861c8dff29243c4858f01dd020603f80810a231e7c4978830822f123c2888a5a8223044408b86fe8e8332546498ce519ce1cac3a083c0911f1f14525488b881a09cc3d241018202295a444c79b10e71cac42f486d8ffe0a72430c15f04f2181a189ca5908060c4a42fc4170cee293c001877702cd216e3e988d3118920a64df8828887f141402a8316861f296421f830e8943295c50f87db09411136524855312661e142c7844c859f0b3c52b41b5949a32e40da485982aa1f5406c48538dbe096a427ca4f0c521e0c2d28226909b0c8c00181ac8c3b103430e4333881e0cca159c6830ea1042652782b30a96287c3178109016a05a428b87d3134d1876139861c9093097c164441f883e10ac5324409881a010c204483994b611c41a585ba84130824525430b906220f403382c5061520962e686a882cb296413e816490432964212835d07f10a965298583122a1db429a82a50879099e28189e904cd20263cc85b8835709e4286418f9496048c0d5818e8f3b07340e7843e8a9b) (q (ReplayFast.packedGroup 6 0x38403187d100a500164f4806919ca293c67381fd149a1ddc0b38065000a13ec1d185da80a724f42b4404b94b2012c029406d80fa2fec06981b30306294464080af14b2160c526806d0eda292c00680cf14aa012c06640d194ae287c155844c819f01f45fd80d30366060c0198c81017602ba066ca59080a1c6c3d74065949e2024034405582b61e242c78251006a103402187a9032e0d8c0324015802e0594066801500a901f60198a570dbe01f40198a570dbe073c2b5407d80fa07342b540bf926e1f5c3cf883080fb01f43c8800d14961b7c5268a510fd615d432a8a5904a2014a03ec03314ae003452586df149e073c0e68a4d14a2033c5278a510aea29343b681cd039e00cc52b800d14961b7c3c487eb00ca195452c807d0f3a0c3c2168c81015e035c05f815280fb1b7c5288a4d0eda15d43c487eb00ca24dc3ed807c819f060c0d9820b0c462f8c52c80cf017e15b2067ca51149a1db42ba878900ca033a03bc07714b1033e3ed893b00f9033652c842d061d02fe00081c70a7902be5268c6f149606cc10c80690e820c7a03ec63d100619ca03bc25100ed00ce03e8a51149a00cc6378a4b0dbe195431181b3030601a43a0831f043232040ad8a58814f31bc32c884501ee100203ec03314a2195408a8a4c80f7082c10c403380662932024c93b0bb900ce02480d317f629443b685750dbe00cc345844280670124019800d0dbe01de52880d317f619cc3f540338066293c0e681cf04a22962039c245090900ce0198a5080e329642068820806701240698bfb0f22226c019800d18de0674525806d14b201c420680531042012c64080d080e31e4449b85030aaa133452c87910c3a014c401869d025e20c2036c7830d16011a032c6df0d161242029ca59081a0fcc3458762809306cc528818318de01246408219063e292c526874100d2003452c804b14b2292c0298a2f081a0fca029c783008d012e13b827900a9005e007801700a901260068a4b14b2109401a8a5904f206cc52c827700a9011e2c187628077160c3ae4033806600ec52c8277008d00de637819d006d011e637819d0dbe01545268037836600dc311403b84ca0034525803594b210341fb403384ca00345258a5904f2296420683f68053160c49785ac804f1bd426a8da305e21fc2006c00d14ae0d7452c400d809205ac013845906ae292c36f8047001a2fe406981b3030629443c4858f149a29641ae835102be29541668033006a055c5fc80d318de292c132802914a618c4098842d1902086418f8c950d7a19ec3f54035881a0fd2019c803049500a604d80b0804b29543de89ad08c100365268025009200345288a5906a22954023818102d61b7c48d8a4d059a24cc34181c706590096024800d004a00a40138a4b14a2029c5f1820b0366060c52c840d052213041a88a55008e05ac1668a51030224cc341804b120900365288049008e003421f806d02d6292c52c835102be295423b8615123613ac4998033149a0b343b6829f0a561f640aa4033808e163c024806d149600341ab8a5902be00d422c843f0c2a246c23b84eb00761e241a880e5006609944f089e707ea103c02985851499014e52a8a4d0a3e1db45028a0b0d6d00ee2e085b30eda2932019c04714b20d4452a8be3041606cc48d835d0b1e1e2407280330b0a2932019c357149a145c1678a4f00d201940fc400d809200440068a4b0076014c019853914b1014e024804700da292c01d8a51004e31bc4f48503126e2964430840d00a60a546408071149600ec206829106a229540af86df17c602fc01c8661149a294c092876d0a6a215a038c20b036608640c1831f003e17641d787aa80db011c024880304ea10c2023c04714aa0d4452c404794b231bc5fd80d30366060c525835d008e320410c831f149a1d0405d806999a232e467d832480af129c3164047808e29241cd8048808f012452c827917f6034c0d98a4918de292c0c18be30afe303c60885ff149a01240b58a51059a0d5c22c86cb043232042fc876d14b20d741a8804700ae0554295805302b203e407d86030c02009c22b86df00d20cac525406987ea06940cb81a30076181c0c58589019a33ec090818508a618b45158a2d140a036c034828510360882034c29100f6107c0ff857d03c9019600287cd02d1016e341861080af145c39886df13d21f5c16a869b0d321a443888830808f2fec06981b3149231bc525818317c615fc6078c11149a012436580f914a2009c22b8459008e020c3cf404782d605542bd876d0a56200c5248bfb01a631bc10c8c8100a6292c0ac8be303661b7c01d8607081a0f7c06680cf032e10ac0d18cfb0eba062c3fb862d11f623bc0c2829101b616642d8807b0e16011c0ff81e4809301240698bfb0dbe29641ae836914ae143c2b54049836601541b48a58806f1a5433e8c81192a0342013c6df00ca29641ae8a5700da29641a88a5506ba295c02486df004e034c5fd8a51149a0b340e3879e804f01240d9818314a233ec3168a4b00ae00dc0d98a5902be05ac1a88a5506ba295c401845906ae31bc36f8a4d19720b34661806914b2292c0af816b001a31bc206802704ca069c6408219063e1d046778cd900b63342034c6150c9206045248789081a0fd413280af0316065c6408219063e01a42f6874102aa33bc3ae812b19b2) (ReplayFast.packedGroup 6 0x1bec0e280fd1106220426580991226023c36f850f0a3a293a047ca591572296c04781591495023e4c4800d05ce0dd407e8a59130e262c0d7892f09962334464827704f2023c52d898d10de146c0b7870d14a2054c52780d7145a07dc35d86ad0caa031c0658367024a2934229876c8103032428d809f01010b9e1738a4b01ba296a19ac501086620440d042e785ce146c4a5894d1316261c52c868b14a20cb413986690ca61e7c49785011052292c260840d06150cb6197820e862b00d41b2853885cf0034065894b129a2944334868b05ce122c526876c8253233435d812885cf003406a894b129a2944334868b05ce200c49788fc85cf2964528842306ae1a9c52542339316262452482e70466146a173ca4905ce252c4a6858d0d16019c52642e7949200345728987131629645248315129a0d5c1738273111d0cae287889485cf01fc3cf83a0830724bc52687f705ce0b2430c8182862b108c49b873c826f0a94323406794a2194c1f2400d94a226244a6894b026e003419288690d061e7c29e8a53149a24bc28081a1129625343348067130e262c39e8a5906ae12a444a868b1202130440882730616103452540998d1602620dbc1b70b4904de52d8989131a29344a5894d130e0d5c006887b10d221e43418a53026e05ac1388314864b21e4006431f925e21e447e418d925e063218ac6df0a1e0c520e0c1c114b10c56528827d949e1e0c1f441c1881a165a0d7c80304e624bc05b41a193d21f6c41e40a7884a171a03bca5514b2296c1a8841508e2090c3a481fb10ce0b840af81c0806f09f45178a5b19f601dc18a8c810016292c637819d19120c7c125882b17f617642f687410342029c3c48a5904e60c7452b86d50c5e00dc0d781d701a229520d0ccd10992068441786c9197202a218fccfb055632e403e431580ee09f451787311495034e069882b0fbe14fc43e424b849632243ef8c6f10f908ae52987c1141e08ac249407d898a01f2130c2a3054a131c3238260861f36ec3f043059b76223216ccdbb09b50b566dc888c800b1c0400242d18e023692167c6f500090aee37a8da4856b33c431642838506331a155c2831991002e141800a815302a466342a581523322151c0a900150a7e32c83be8517196420342298cb23312105c20b04510a2610583c681a7034c11441f98f960552057c0af14b105de14481f882631b6c0bb405380a6296a05fc13114b1021604280be850b0a9452642818f3e21620f4c6db109d061e0c381e883af075c52c4047808e294212dca0b08bd018e0318a5a846724cc1f641b38ff211420abc6d90b41039604480e480ef01dc67d8c6f033a02a41198cc9034220bc65c85ea80ef09f4517825b1b062bc43fb81b301a6055c5fd887b11ea0a040d980d317f6140c3c48c6f033a2964525840d14b605646408c89105617641428a5b06ba043c09f885300ed0a1652786d50aaa00dc3ab42818862295a0abc0d317f6246c0ab427d8b06096c6c1892f0b5909d634184f884cf1fec43b875080fb131c03e4261905e068203ec07d0341096e12d8cfb058d096e637819d0152002c2638cb9198d092e06983c6847b0d742a642338016332426342218f060c5210cc6510f12099a0ecc3c303b1083e48d8583105107fe1cc828e815f103405741fd8542299c4ef883a83f308d4145805c83cb100c0ca866483c319542b98a4a83bf201440c833683b702dc16c41d9841e196a0eac0f501ee10041dc410b93d2042a0e9c24501cd0746528853d0fd506be3af83b68353200c48241a786aa0fec29d826501690696499833680a3292c11e840d00a1036e06d8a5a83471154578842e832f0994211883a82e3292427e87890b2101160ae8171008a047c0cb81250346103c4018a4d141e1f6c32b8869125e14543348273066e0264489890b07c228bc132883b016e05340738281076608cc4ee83bb10ca051c29681368347293450781db068209142068869125e19a41f080e6832f10340ae886907e61a2c22040b7816e20c20c6c7f705cd062e284881e8307293425684530ede098a0c0c81f076a1f0c25141778ca21d2a0b2c25f04c227a427d852082b329640ad882082af24dc182413186a615ca097c5830cc504ae30785b682431b7c3f58a4c820b22e423941018f6a0db2076c48f05d1039604b864481bb2964139831c81b70d7444a40d98f1228b450c89e70d7d035e527848906dd033e52980cf01cd01262818048819f09141a140cd8ffa184a057c53907e9029e528876d149901f62f5882e80db160c3f240658d16240a031c38b15920a1a02aca590e622b2431540538a1e096a025c6c7080d00f63ec80d8806705dc0d64017864e1ed41bf8560802b1f6c4f4873c801b1f6c333400589a2134c3e18da28007293452c800500062fe406981b3149229443c4800d00d21cac032857506f500360018a4914a2163c2ce400580062fe406981b318de292c0068a490306055c00e831f043232041578a51002e293c0e780548007003452586df0066295c03e8bfb01a606cc0c18a5100da160c0018a4d00da292c03e8bfb01a606cc528878314b2056c2c1800d0095000e5278cd100d208446728ce70eee0e445268cb919f61d7439c81d503fa330c3168a2f145628b466c8a59014e056c2c58be3002a27a40028003009a06bc076803d0cee))))) (q (q (q (ReplayFast.packedGroup 6 0x2341df81190cbd067629e86930d2a0a72022c00d14ae292c0ad840d04b61b54175402794b629242c78933001a295c1ae8a4b00ee056c206825b11fa21dc18f853d0025003652d800d00aa292a006ca5b1496056c206802714a60114006835d04b601dc1e0819d059a09b450f86d50fb624bc3c1862f0c1627a44d381f9016e26bc226426d87360d7403b832700861f6c4978a4f028612241088407039a00b409a801505921a0c0aa839907c6139a0ceca5b149601141ae80770fb624bc31e8a4880ef200c368404581760b340138a53149624bc52d8a4f008a0e6c03b819d02b61f6c4978a5b145e0ecc153856307a906760ce8a4b081a010c0ad880310021ffc35283f70ec209b20cec19d125e00520cec68306610116525815b081a1f6c4978a5b149206740228ac90c7a163c021880310021ffc1fb876104d9011652482cd004e294c52587db125e296c1d9863d1492163c206804302b61f6c497880310021e7c0228631065207bc2b3835b0d0615042a78a0b048a1fa441984450e31067652482cd004e294c52580430fb624bc52d8a2f14560ecc31e80459492163c206815b0fb624bc401879f03de159c1ad854f10661a1c42a8851081d009e525840d02b624bc52d88690a2a009c212835d059a19a41f04027817621a42208a4b14b62bc4517819d14920e6c1ef8a5b1496293c0ce8a49008a33ec6378bfb01a628bc5788a0f1b2e3a94013887487bf21d4153c2a70b1501161cd8077008a101a0cec515125e0b3400a8240804f253473d8e5b082221a4637819d149610340ad833b1b06382440188ef0f760f7c2b38e4901ce18841228de7004d01160e68044881f29243c084ed02a2127a080c5830052195c3088a2f0202294a1bbca57000e0dda0fdc1fb14a904be48a812e86c720942fb83628817090c01c40a790662c6441b404d809a029a204c00b098e32e4141425b945e20820bfca2b04b5040e205817e804f374c08186af004d09b61368442880f1ed419382510f0a054a200c2510651046e1f6883e8233054c1b6811b023107c60f8823482b30b540ac830487db30442ff8c0e8417106c1058a6687d3365c10183d6831f292c193818e831736346cf818a81cb1d9c227402399ce03946724021804600843ad4089810e022435743d9812a025c357401b8032006c3ad43d78e86081c0bc425b9232096a0ffc5450a52112a0c7c043031e090c0ff43cb8dca3a9423a41af8fb606ba1e3c043064e090c1948ab7051d0c9650f855106490ebe34183ae878721a40d243c18b260c7a1dfc02d0b890eee00383b0876b21a430b43b3800e0ec652c837f8a320dfa1d7c54302a9031e44280c6874706046ed43a1949e287c2ae43398ba2089a17ec265085a20ea12ec7b50ad9040643d87488157334419c4045808a0462013c13704c220bc01340a18a020972003c0070b0621d405587ff0ec21a4c34f876d0345001e349876d0d3e001c52786d5034501de1cd8100800f160c34f876d125e001c51785250922028436d868305f9001e525892f14a6160c52b869f0eda1a6c34485010d2627a427d819f085e28b451586db0dba01dc341879f0a361f3448283610c860cf4003856485fb1b743cf8262800f1cdc003415182a20bf21c8c8230cc50e3e40f8304861319341ec402f848611c4017407994a60c9c03c830886a7080c1a941799b1605e219cc81706710e2e18d81be81670f2c0c040ad816602b20bcc2d102f10dfe52c835d07ad06ae52c83510c0901b6021879900d9035e52a82430356035a1adc3570f5107ee1ad81fa815b02b42dc430994a6090c238830886eb03dc41f436f86a20d743fa8a5486cf057c525436584aa0dd2040c0811c9d0d8e2e686b10bfa1aa21aac87b0bf50d4e213874286733364063430f8fba0b2214dc243053502fe3eb80b6802729442c783e4801f2964009800f02ba02fa173ca59085a1f1215dcd8b05750af634588fc852b29544a584a484c71d543a988fc849736341e542338982241210ec28b102a03d4267420b9cd6271473641e3843a056416c4197819631ba0c1cc81049505e63a1830f02b31f0c6cf40fd88061e3433a84c1104d035e0a983530621035620182bd047e0a52065c20b10561f7c29f807a8193130c04040c7997229343ac82b5082e334440a409f925e076a04cc48f0912127a040c179109a37f203fca4917f2179c0b04017949a00360068099018e032c04082e714b2262c4c3835714a201fc00b809f145628b452587c501921fdc131892f107503260c287670fee031c065892f0a8a060c06b8196813f005c3fb800d0132032418f40179496027c528835700fe020452d8a4f001a026406a80cb02de08cc52c87c506e2070420683a700220fcc07e8a5b002e294c0588a53141e091412440fd81fa08ec28940fd8dd2294a03fc00d013203244a5807f0d161f9a04fc00d0aa20266173898b130e21bc28d408194b202045298099149e296c04f868b01b607340e7825081af2814150409f93160b9c4c38803129625345288669063e21bc28d409985ce00344c589870aa221bc28d408f949e143c0f140818102296413b8279100625344a5892f013e023c04c409f93160b9c4c3800d06ae014c527855110de146a047c66914a102064c3898b001a0b9c52c827904ee020443d880314b626241ba892f035e) (ReplayFast.packedGroup 6 0xce4220891510061e8c06740b38166292a08dc7b70fcd02ce52d8a5701ba1a2c52988690881006e6c580b317f633445278be300f6087400d879b02360eca1c8c91f0721069652c840d0a7206921afca59076e19541af8a4a873f16043cb4375883212021afc40d034900761af80348037006c00e87e2850f1ddc3ac405997f601646408c6f14962f8c14383ed07650ab63af8114850f31bc5fd8be31902016400e8436842f294408a857d0a7902060bc835b1bb60202069c0070ac502466688be318de032c6618cd9149e292c3ac805701a6085c0488374803b2fec524801d050d031e5f180c6833b1d0c0bc802107b21fcc05540c7833a0ab4063427f99a22f8c0658bf90eea028413f4211814233620adc0ab0be5050e36a87250c4e1722035ca4f005b07843d74019891208440a18425005a0e7c035801902b50dbe52983d306dd0ece3cd874103b90676063874118de0672047cdd5011d022604483228763293c2a5872709550e6e50f862f0f0611321cac9e90fb61f34312835701da1c7a1bbcde705cd0dbe3f7847e855b304460780f50bf2133a13fccd900ad08be14686e4845b11ac2418062808f29443c18046844b14ac15640818b9e37ac372822d0c9e089427a826901d6084c1178e73010209fc724428d8f7e0a321adcde704f90d4e28a810a809b09943e640198032013216aca4f02aa1ad4314822681a7034c6618be319b21d6415a802305a90b0e1a98a5884db02a41364041858601021a9c42309ad01666408be3149631bc03d83468083010402c407f97c601fa1a4c02110fd0d1e637821c8673160c43a431b945e1752188cd97105e1da41eb87430eb2008c31f42fd8316376a143c0f703b1026604c8286851728bc49785830f060a2c49785830d721b8c3708901066221dc341853d0f9e16ac359428b897a12c422186510d060af4032879f0b4e1a02024cbfb0aea1e24024421d97c6087440a40498a92177c024421d8bb20a2c10e80950771030e06185b8810339cc19d808085bb0a7c27a833b1cb90b561dc828a84ff0b2c366427b80861b0212dc2ab0c8d06fe6fb8df906420c6c46d81bf10e61b5a0cec19d0eb1079e43481e683bf21ec41c418f836e170a047cddb011d056e52b8143091209ec03587c682b321a404f415385aa05641f586ce811f379c72e8deb051a1b943d084f505ba020672e8a571ce639d47358e6d0be239841e68080801b296c0478869001a28bc220400d94b2003452a83511496056c0a9892f0e9e0f541bb4153811e21a42208a2f0761023e0068a55011e077c52c408f811e292c0068a5514b2056c202842d04fe04f40068a551496294c1e3820e827b28bc2b9408f801a29545298a4b02a6023c2188a49001a29545298a4b02a6296452d818f027a1ed42008100831f063c0478a4f143e1b540068a55149629640ad84050fb624bc5158a2d145e1d3c1ed83f905fa02dc0db83bc831f023c52c87db125e0b2452d800d14aa292c202815b125e294c2c1820f10521aac0c784c1005d054e40187f70651023e52b800d14aa023c1a48a58811f003452a8a5314b611c45258a59080a023c52d8a57149629640ad800d14aa101412d8028811f0ca4205824304ee0c4404781528667084c07542dd84d20b7218fc21301c50c366f3827d1bd60ffc14684ef0dca187a173c4df0b9e0ffc1e542dd81c608bc10942a789ea0a7c1658e5a8537393c14d42a39b2e135410382ce853f19bc278429b8cde3992146cdf11c0509f66f784e484db0a8c263400b8016131a134cea5078908a6752830c84273a9416e420986ae0dba01ec03d02a904a6464812881cb1b54072402f805e294a0efc35114b504c63c48130810b020c04241038936040a0d1c1a314a1069631b8a58833b028414f41058ebe156a06fc35307d10286065822880e30bc42704059882a0a6a013c2ff0b75003652c800d00e2009c02c8a4b00aa296a046ca4f0daa0ce203bc06704e9016613383170fee0f040504027801a01c413382cd0cd2296c525815b02fe28b45178027062e075c03b805912661e2404683830426153c197855f033a0d5c08280df03490676525807114b60674046800d04ce0b34334802700b224cc1c1854f145e14cc529832f0f120d1c18b807705ce1e7407687db0342225c12f40df83be2074230408d80b200340388027062e067413382cd0cd2296c525808d0e1e0da41b5836d04ba05bc2998a5280b300340388027062e067413382cd0cd2296c5258a490e1e0164046836906d60db412e80a502de294c06f8869127a0e52046c00d00e2009c18b8a2f011901de1ae8076833b00340388267059a19a452d8a4b02b6293c1ee83ab09521b543c18a1f0a7a05542a583bd0e260f9c0b485170f7a1f4c24c819f085e28bc37886ed0666075c1a0407180e2292c02a8a5a80e3160c00687f7125e01c41e0819d14b6082452b835d084a09a40cf87dd0d3e1a841464209801a01c43fb83c1033a20b4527407194ae292c0ad8a2f00e2296a08cc8b5116e09f2047c23b00f1023652c820880ef29645178208808b24441e1402794b628bc1dd400d94b2296c5258055001a295c525835d004e0e6c212808d001a295c525815b081a096c1ae807707820674022408d949e050c244806b011a09dc368408d949e0844244814302b61094047850f0116)) (q (ReplayFast.packedGroup 6 0x292a029c7db0e92295452d89e904ee09e41b6850f00a6045c06381da851f010c31882370a720704324836c823b296416c8a53064e296c01780790e9203243ed892f1496100c121803906a20c9c1948043051e200c13b825107de0b24287811c85b329440648a55059a0b6436e879f125e0054341833085bb028c100805085b3294c0648a5514a20b3449780150d06292c16b863110060cc216bca51002a0b3434183e30cd2110c3b642d3802a146c14040c994b2294c064879314ae043c09f825105a2292a064ca5914b6295c52980c9107201e40e682510652292a064ca5714b60d7472e80c883eb294400986510ca6163c3c482d28193294406487890026163c329865105a50326528892f0192194c32886830b060cc43ff87e68193365c6c18cfb14a200346408cb905062fec0c185eb105e1da402f8a5314b6382452581031bce39246ea8c6f10fa04541758153033a121c1ff81f501910b4e00d86dd0eda12420f1c6db0dba006a064cde71c9229541468deb0dca03243d08e6b05ba078a168c631046e0692083ca490b1e041a116c22d14b5049e0938a588113173c044821681df29242c780ee856b24cc28189e90fb61e7c41e42af8b52166c482418f831e169200ec01d14b1042600b8108817f24bc52b89e9149e0f741d584a90c5e12843cf810b0a961dec05f40d194ae18bc06842ab8de202a2013c2ed004d0a2e40383d90515079e0f38a528423084463742a58a0e14ca11ec2cd06a5034605a80d0846b1a0c0ff82b2837f1b942e7828d037e08a2010c807004208a2078c41101e1047608e839881fb296413981750a5e08d407e409f86a211c4171823d10f60e3404f40ad925e000c3ed80b7015a14ac3cf412786a2049a151ca53091a091c240401d84e6108c00e42978eda1be20faccb919a2168c6cb8a4f149a015c2f981f484fb20bc13e41f5900e0b4c16b83d903ea0a2e098880706921e6a143c70503bd087e2d7821e80d32f8c0cb80690046012a13ec3e9050e0c42103c3ff0dca081a005c00b04db065c15542078f420a7c10342178b9e0a34208821683ab24c4325417d94a6143411d8a5304860a5c0178234826f1cec0be40c3997209b205ecbe30512065c09b882f04c2001400f8c6e80972f8c0cb8cd1149e168c3ac82b50eee075402540ad815a20cc05e80c284d30864120425794a6283c3e68256802b24bc00a40e59b2e2034072412b861204aa11ec34b1129007e6408be300f6065c05585d919022f8c03d819719a2015c055801f0421054e0a9861b02f237dc6fc8321071602aa114c24b0745056e0ad8806817f02fc0b441998d86239c26641319b2e0bf2065ca0f05e6091a064c7a109ea062c075821303be082c73685f1019217ba001ca4d0196000c5248a510aea1a2c3be80670dba29242ba8131003500d6139803481972934528822914b2066452780031492296c52b876d01b61b7c0e681cf04a2032a010c02107b22222114c0031492294c114868b0df908a652b8a51149a1db4529800314921de440188010ffe1d8406541e383be078c199420783be078c18f40e5871e081c07242179baa201a0c0cde70301066600182ae830f061c0ec8d8d0331082e73a842083c739cc11441df9ce610820dbcd8d05a1062e73d826883030b6413e415385e209f2050c0a10f65050e40b87b281cb060418240cb86be2942063c39514ad02ce36a839a815319041ba409186b2296a047ca1f02850136211804c81030394528407d84460a8a02fc82f00fa0a8a00cc30101cd000e52b8a5b0032000c06e8a4a8023296452a812706ce21aa001cd9714ae02cc52c8a5b06ba06dc5278a510032225436f81cd039e0944526876d06be2f8c1448cb9015233ec6688e7b1cba292c6378003081a08f43e281a50196016400882df046e144c32382611b1a062c43588671bce0e4c417800505a2078c0a98e491cd60d6c70482e707fe1044047401b8d060ef200cca570166296452d835d036e293c5288a4d0d16160c3ae86db0dba1db43e48e0919f6122473d8e5d17c60a245258c6f0032032c64082a50c8e098403d882f012209cc211805f0d4e0cb418d83bd0026360c4458dd503be2fec16781ad05e232e452a8de7018e006c040409194ae02cc52c8a5b06ba06dc5278cfb17c60a2463780cb054a191c417868b14a2160c526876d0f92292c00c8c8100f609843ae86db0dba1e7c7048e7b1cba365c151832d06360ef44148d831baa21dc34181df123a243c3b4819d05e214f40338cb914aa39242928bfb0f161dfc048820b0036376c18641b794a2292c52d8a570516037452686d50f0602cc52c835d008e04545158a2d0caa19cc1ea880304f209dc132892f042e1f5414e82c9016e1a340db832b044d0a2e1458a50877f14e401a43bd925e1e7c47e43bb8a7218721dbca53122a21a42c180b90cd50dde3458046816729440598a5306721ffc10b8a4c843b294c50788710e11031e65c8be318de032c6618a4b018e293200fc01f03a902ce0598a5081bf02c429c83d48167292c52b8a5b14b202cc529831b1cf629343b68be3032e096c2048d970822293c6e98e5d043a1b7c0e681cf113e33ec65c825104460a8c1af82f117f6024406f8e0910d20a145078a551c960b2c1bb421d94b2103452b8a5b06ba294c18d8a4d0a6a293c24483d1048e) (q (ReplayFast.packedGroup 6 0x294452786d513d21e0c05a81a30ede293c31787830daa0494401813e81c7038c04d413f874221a411382550dde0aaa092c9e9149e18bc3c186d5044e063c075ca2d03a902fe52a8a5906a2294452784030f061b54121826b0eda068c32a837707f101e652580430162295452c8a53064e11e413b807914b502c6528800d004e293c05280b1064a08f2058ca53014a29440068a59004e293c52d82cd13d218bc3c186d5074202fc00a892f07561f6c50f80170d0605543cf80b70a6e1132052c12514ae02c452a8a51004e02945258803027e195407587930826038a09fc027149e045209ac3ff0dca13bc03ac7a1031601d2075ca510137194c328809b038a03ac33441258162029452c8a4b04ee296c03cca53064e295403c847101ad038e5168a2b15e2293c3c186d5125e055c29e87d510da02dc34680e28163009c5288a5914ae02940588a5b06ba28b45158793149e200c36a892f024a195432986510e9a0f543418265055e15f40c2853d031e13ec4364125804e293c08a411d925e21a419b40eb90ba293c3c1892f01d60cdc4f689e30d1e244c04640eb949e1e0c36a892f10da002419b84fb0d1a244c071c18f044d02c60138a4f008d029652b8027149e29640238793014a0d7452d40a594a219cc08a4027804e296203ac1df042600c6071879301d5009e0138a5106360294013886900ea09cc0188a5b06a20c4c2c380e7048a0922052c0a5004e2954058879310d229440e181c9122902c6052802700ea047403a8a4b014a009c5288a5514b60b3438780b106da05bc3cf8338816301d40138a5514b6292c1398a0f10d200c43e280b1048a092208ec27314aa292c20681031491045e29a82550f59040e52885070a2a14f452885071266163c00682cd10d227a43ed85150f3e140c1348635061502a6167882f0176096a03ac0a514a20034077802714a202a452d8103006201d4401833880eb292c43483510f26100c3d180e7047201d2087c29b054e062c071821303be082c735872d0bdd040e528802710d2110203ac8690b0e1f140e080750326245406740d98a2a29441668869002a039c0aa83fb07f205bc13b85388073010c28a8a5103860b344348015007205540b780d906a21c5c3c781c08153292c0818793004e029452a851514a2070c1668a0f14b627a40188869002a1f6c497815502de14b40d881ff0152200c13b8279035e0b24287836d0a2e051c22e830704b102a62068a55141e02a448b80cf07f60da40574103804e02940188a4b01e7295428a8a5103860b344348015125e00e40aa852d036202a406cc803078102a63ed840d0086295450789e90ac20a4c05482450e5e22cc12a86250ade005c38f40c986362942052ca591496103452b8a5b06ba009c43480a50f2604fc0878251034a1e8c064823901cd03260528a5714b60d74525840d0f2604fc08782510f46009c2c3886900622954058824504910296013886914a21102029c86914a2163c0098067096e1944120405190021ffc3b04039922e0722018ca5900722944139803114960f1c02181ef14aa0b1416680531492014436e82b480a3014c52487eb0072292c1398631004e00c41e383270e0e010c0f7805300a21e4c528840d0caa0aa41fa405194a229242c7878914aa0b345078245081a010c0338491040a155c3b7818900a204940ba80d9126609040dd829480a700e41398a4b008607bc16082bf004e18c418182f7060208dc193870f14b61ed4081850f0dee08b424e827b0af2028c1068201022d00c601c8273004e295c52d835d149618c401883010f2616ec36f80c880732964528800d023a03bc013811d026a1e4c3a48a550a2a29441668a0f14b6292c20680430f6a014c1ab836906d60db412880a502d6218401c81ef02aa1414122852d036215bc3b6876113d224bc3ed81850fd21cbc0794053826a1e4c525811d004e19c41808631100621a44978052826b009c528813514a2160a09ac76d08861b6c36e84fe823b296452b8a4b004e00c43c9811c8063043c018411d804e294406486db0dba1e7c2c181c4819329443b684430b0500c652d835d08ce04fc18082510c61009e52c80311492009c3c981f4804f29440188a490192292c1398a53008607bc1628027078e2954166811d0dba0ad208eca5114a603241398a4b008607bc206811d0caa0aa41fa411d806229243f5408b8e86201c0c0828d040d00c652980c904e6292c3188237008607bc1938a5b02061c1c3da870f04ba14e4287822d023a1e4c24e827b041a0804028866d011607cc018804703d9047611b8a5b14961c3c287822d0f6a0db429c82c1057e040c021827307fa1bdc214846905ea0bfc16e4117881a0d140f881bc80c737540bc8cd114a6054c1ff84ef0316038c10981df037e1e82013c0c914ae108c529825304e60c9c5288a5b09120d7408b8793093a126c5258043081a18c435381ef00260afc1608a490f6a1c3c2b6850f026a018c013834505ea028a08bca5714b6294c0648253021e0eec52540c994b22944064800d023a1e4c529874914aa0b3452d8af113d21f6c49780ef002a1a0c3da811710061e7c0ff8a4b00860a3c31881ef0a0a08dc39787e903820c1c104411794a2047452d8a53001a032407787b5002a1e4c3a48a55059a1a0c49787db13d220c42828053051e) (ReplayFast.packedGroup 6 0xae33c8513108e0c3a013ca4909ee03042c8402199a2365c2d180570be60082009ca5b00260ddc016802714b20d44528801303c20452013ca55004e294c0098a510a4e003411e8039002600b45258a59159229443c187930daa09cc2068a5708461bcc1c34027804e00e422d8a591592127424d8793005a292c43d801304e6294417082df077e108c52b802b006e029201cca55005a292c00980dd017500ae50f8a49011e041a009c02b005a292c00983c714a600e43c98052807300b45258a510056004c1e38a530a0e003406e8a5704321e7c48a811c802700ac52c8a4b081a010c0168273004e294401c8793159221ec2c789330026019437984c105520a4a01cca5500562964525840d005a09cc06e8a570206009c0168a4b14b209cc0218a5305c20b7c0f782a9015d00ae0138a59005a293c5258a490056126c24e8ac908b600dc52980c8806f1c3c206804304e60b8419382df0c6208ec0f7853905da0b9415f82c1014604cc1a2402b804e00b452c8a4b149e09cc01b8a5503ae00ac189403794b2292c016802704e6293c01b8e4903ae00ac189403794b2292c0168a490e1e009c139803d01ba295c528833b0476294c50784111b0600dc67d800d19022fec0c1825b105e0b3c6e98de70c36382472d83ff09de062c018821303be1e8437285cf02f231bc43e80ab0bb217b408b402b885210741a88a490e1e1034021827305620aa401580610a46083428784650be900ae20682b9056e0ac40708061005614e2016c03906ee00b44978a510072149c0068a59004e21ec05a823d14aa0d4403c40b5805a24bc01c802710f6296452b835d00f329442c18078810b292c52c82ef05c20b7c06f4079922a04540d48672807300b4528800d016a27a401c85030432021405f4039805a009c01c8a5110f61e4c22040399bce00e472580271496295470480791ba6360c528803719f600346408bfb0306096c41782cf005a10446cb876918de21f40ce807107fe02d40758015125e29641a8840d149e21ec2e786e501962bc451585350eda245443a81a90ffe1f141f986730ec2039c067810f02be068c1228061140e193c287877f05460e746f588cb119206640ad40cb802a013a01cca51016a00b41668515007202fe00a8240807329440068bfb030602d45258079005a296405f8793007203ca05fc02d016a009c52784110676292c03c8dd319f602fc28a8a51059a00540aa852d036205bc3ed8a0f13d22964206887b06ba005c06c824500c2120429c81a51166200c1288159028215ba05fce5b017e00b405a851514a20b3400a81550a5a06c40b787610fb6283c4f48a591496103403c802710f60d4401c80d9048a01841c08481068614e433088b311de19fc0898158817f39247048cb91bce017a05ac02d14a202d4283877910021ffc06540b59b06294401b8cfb001a2fec0c1825b105e0b3c52b80bf14aa0b2c725802d0822397403c8dd319a2293c7048de70c360ffc277818b197200c42d1821304fa0a1a02fc28319a2293c6c1825b0b46017c13e80b481971d840e8402180420a2c3a08814817f00b4507892f14b2295c1ae8a4b00f2009c43d8a51017e1e4c5788535122a033c0d487c4817f2944016802710f6110205bc53509120e5c1c480610396143c065404f925e29442c187e70ffe013a05ac0710b9e04d2058c21b1bd601d6277853100e901e6013802d05de296452586311006294419c402d94b200b4528802714a60b8455f832705be292c06b80bb06ba14e420686d5125e21ec03c8793145628b41f983d5100609943b6857d022a0abc29e81850faa02dc0c74079808e00b60138a53157e0b7c19382e114b202c4527802714a624bc16f82e110f62964528802d13d21f6c03c879315e2292c04f80b5100609e4287836d018e03b40ed40b58086009c3ed8a51001a005407789e9059a24bc16f832705c221ec52c856103de070414782450e5e0d5c28282810f9a1fa40ff81688163035c525409f94b2036c0d282790a1d026e28780ed013d01e6013802d14a20b3443d80790dba0ef42c14079804e294c52c8a4b005a24bc43d82d70c62200c198405182a21822016ca4f004e294c1708a5914ae0d740168793112a073412882d1149500b6013892f10f629442c1875d00a20cc2013ca5b0136009c0168863149100f652c836b06e100b60138a4f14a2026c317807914b209cc525840d00861e0c36a80b501c61e4c578802d00f229440138a4f1496038c3c980dd15e22964139809b016a1c3c317840d059a02c432a86530ce6156408283f506da09ac0b78245025a00f2016ca55017e0d4401681a7027d038e0138a4f008d02d603c8027149e292c52983c714aa02d43c980dd017502d652880270136293c1d5807914b209cc5298a4b078e295416686310daa182c34183e302a902c65288027149e1e0c36a81a30ed9029652780468137296c03c8a57004e293c52580dd06ed01e652c80b114aa100c0528a51004e0034525804300f2296c05f80b50f26026c0a340b5804e02c452880a500f2296c52a8a5906a227a405a86731006038a05ac02714a2003452780a50daa27a43c180b503461dbc0ab88030249055e0138a4f14a200343c180a50daa01e452d8a4b016202fc0d189e9016a295452c8043080618bc09f409b8ca20eac3cf809a828f)))) (q (q (ReplayFast.packedGroup 6 0x1fac36e8cd10006218c0908a590f26003c724827300220cec3c4837b00fe037472d842706ae146c44980ed019a11246c183231bce32e415d8153068e0ecc009400f86a2003a014ca5914aa0d445298be314922fec0ee8c0f01ea03dc0da80f901f6059c465846d00e6065200bca5b14b209cc2e58e5b1b06294c2088dd3045203c402d8de71bd5004e6f38d830006092c1c7821700b637ac4038dd510d20d92008ca5914aa0d442018127048611c41c2803f002100363f6800280132964528800d002e00a45278009006a004c0158a5506a207841bb4035802e293c08a402b949e1e0c36a862f044e1c8c1d584a9143e03ac1ee817f059a099c030819b065e14f433484d901661f4c0dc88a9115e00ac42d80fe80570424068402994b2294452580090052295c211835d0caa00d2014c017149e0452013c1b70e86092c1148181051a04d2004c01700261fdc52883dd149e1e0c00480290ca61944013868303fe0f042fd818d145628b448689e30d1e0232014c009125e1fdc52883dd149e1e0c36a81a3105a1d9c3b78a2d00522b744f180450052278c56e892f0fee0f7452786d50056136413783b1142e22d41bc402b90f224bc3fb8a4f0daa00ac34188410c5200da022c5fb121a17445338a17076212ac13785510e2600aa01bc1190591002649787f714a2293c3c186d515e2164c2ca80270102068c3b7800913da278c015890d1082241c1648683116e22d4110402b87ba293c3c186d50ba2299c16a8a170faa0ec44244029925e1fdc1ee8a4f0daa06340438095076207a450b82a10bb60b2428087d5075d009e49787f7149e1e0c36a853d0faa0b241d482270d1e1a3414e40098b2a164c578892f0fee0f7452786d5031a00241d8854b0e4e285c3a382a10ee5005e52c80270052294400986db002e29242c782a4805300a41a88a51004e1b6c01580171492163c0098a53006e1e4c03b4037801e292a014ca510026005c01380290db629242c782a48053294401386db002e29242c7801300521e4c03b4029802e29244998a5314a2004c52a80270db61b7436f858f001a036c52b82b30ca605c41b984fd01d227a43a28036804f00ac528800d002e004c0148045149229443c4858f149610141a88911126621a4139806503560c743e2853b001e155c52b826501ce068c0138a2b145a09143b381e70c4a01ba022c013005229545288911002e29242c78a4b005624cc434806504e60c7452b82cd054900a652880171492163c525802b0026294c0148351001e1e4c033834f04e9003e2b9815f001d00a6528801314aa294c00680170056294452487890b1e292c3fb86ff0a9e01143c9802914ae27a403087db0ca61dc2022ca510b1e019c1a7801a8057004c5288017149200ac3fb80448057294c00b8a4914a20034281893700261fdc2c7878901de295c244835d00561b7c58382e90a4a098c43b84468057004c528800d002e29240778a5714a6292c37f854f126e1fdc03a879301b6073c015407594a2163c033834f003500ee01d8a5080df294c43488930f8a1ab403780e6802f005c52980130cae2942037c24502520c62021c5d90083320467d81d918dd005e4978a510026005c32886530caa010c3da8a4b0e1e0db40378a55027a1a0c21d8593065e0cdc488804080df24bc52880170026194432986830f6a292c021870f06da01bc133866908761e4c448406f9496010c52880170ca2194c3418a5700521e4c4978a51002610ec2c1404394a2005c32886530d06004c3fb892f066e010c3ed88130591010e52880170026194432986830fee24bc19b8043057a19a43ea88130591010e00987f714ae24bc3da802b1495005e00b8a4b00de1e4c38787b506da010a00bc06f14961c3c5288013002e067c2c9859500ea018432b804080eb292c037870f14ae1ed41b6803880df004c528800d0fee24bc03787db059202143c98af1145601d43a4881306a90216009802c80eb1fdc49787db059221044f4801501d6295416682350d0605942fd85e90c32203c40581fd140a0d02037c013125e1fdc3da8a4b14ae01bc3c9802b80560b7c04f406f802600b2030c2cd0565005e00b8a5314a2195c009405b843601d200bca510026195c00b401d884e0e3a00bc01714960074387804194aa10142388351064e09cc12183ad0f2a01040fd823b00dd007600e8793002e1ed4525870f06da010a029ca15026d00663c9840d04e602141fd80190ce101460d9805a801f003c435404380861034193827303820fec1548678806f1fdc497825f034100765288b03006e007201cc42304e60c5201bca51059a004c13386690fee24bc48083c1066a0aca00bca51002600743bf89e90fb60c5c34b87f7125e0b244208843002e00dc52a8100806f05fc0a88732802f2944009801d0efe1e2c4f483170d2e1fdc49787db05922104421801714aa040200bc01702fe0b6c028402d94a2083c17587fd097100a6211835d01b61e743e2401d94a2004c52b8029125e1fdc32b8a530f6a00b43c98a4b0e1e007443d8330803b295c1ae82710a720072016c92f08460d7424487210f3a1f14525402994a2004c32b8a571496294c3da80290f2600b416f809e805b00a45298a570f261ed40098a4b0fee24bc015c0db039a0d740098043081a0c9c04f8251005500a652880130051) (q (ReplayFast.packedGroup 6 0x3c7248bfb14923344637801f005632e402c401380aa296a006ce0907fe0a7c0c580310426077c14d864f1bce37aa002ca510eda0014297817514b2292c2068a5b04e62bc400688cf122a21a4097806d002600140018af10eda003448a886903fe14bc4678025059a0cfc3db8155125e0e7a009c0130f5a121452a837d048a206c1a8829102ee1c52006cbe31496296c0cb8005010e025400180930166096c527879315e233ec417828904c2334406e8e5b14b20ee433b832314a6375400780251c920cec1668e09001a360c0548de70c360ffc277818b0062084c0ef87a10dca173c0bc875900920842006c76d0a5e000c48d87b9046900160068a530a6a29443b6800515e2245405c400580060bec0068a4b14b6015467d8be3032e3204528879314b209cc00c8a5503560ab412d882f19a20c4c214841d06a2224c0f08e4b0eda037472d8a530a6a10446e9842715e2245443486c5000a00f42ec8e091bce00743c485c1021900765fd80bd0c360ffc277818b0062084c0ef87a10dca173c3a18c6f01ce007c11f8029036d00160068a4b14b601545288a2d14561db45788a530d8a21a448a853519f62f8c0cb8c810f262964139801914aa06ac156825b105e0a241308cd106a207841898e4b0822374c2068a4917f201fc2f387eb0bca084436d8c6f019e015c50386e71bce00143618ce71972186c0ee82a5030e06dc00e8016807f296452a835114a614d43c98587019d00f65298869122a14d452c8255090a074a00cc00d0027294c507822b1496296c528876d0f26037429a8a59081a09cc0018af1122a21a436287ad145628b41db83f10172092419e8149119a189438a86bb058a11ec39a836f13c2095c4a9817a801b29445788025002614d43b689150172292c52d879301ba296420682730006003457880250026292c3c98a5b14b2003c01b8a4b14b62bc4012801314b21e4c29a876d122a02e4434806d0006037413981ef058a0f3c00c835713d21f32006ca4f07ba287c08a87a7001900de29a876d122a02e450780030722174c1da40358f6e15ba012caf10eda296c3c98a5904e62954008835100d5004e6ea876d1496296c3c9800319f6004c0018a4b14b601541668af10eda1e4c52c8273081a24cc3c4802509ee1cfc2f085dd0a9e00d43af86530a7a0fd434182a907c60a6201ac4f70006093406282b4804b296452d87931496000c16680dd04e6103401287550ca61e9c08281c70f9a05a43cf81f8804b33ec578876d096a1fac0018a4b14b601544318a59081a09cc36e80350f4a20fc5f1819705120984640826d0c8e20bc6c182cf0f26003c724833b01ba396c7048c6f00f632e466885a30eb2379c031401397f6004c2f683ed18de00943af865303ae392401f891b006d00965f18a4b14b60154640826d0bda065c1f681610286002c67d882f04461c74002800306762bc43b6879314b204545278cd1001e0774724802b12361c4c01b401399f6000c19d876d0026292c52d879301ba296420682730a2e00f43af86530f4e04140eb87cd06c239240b4862f0086246c012806110460892021cbe31496296c02a8197051209841368647105e2fec637801f000a33445278793005632e402c403d80062fec67d833b00262f8c5258a5b00aa3204136879301ba396c0cb8a5904e600f42068427051204545278cd10c8e0984007882f1c92011401185d918de007c002804b06ae1f141f9841d0852057c11d867108d611bc65c859f0086061c0db8e090115012e5258a5b0f26000c06e89e90f99011652c8a5b0f26292c02a8115149e003c7248cfb17c609b40cb8647105e0a241308cd100062fec166833b15e2004c65c804b000a0164028802a807f2f8c02a8c8104da065c0b08143001620bc111871d000a000c19d80dd005602ec44c403789c60894030402b81ba396c2138d831c12009a009ca511496296c0018a4910c624cc2bb879301ba2964139876d145628b43c4801106f606ec0078013149215dc0018a4b14b624cc5158a2d0f1206ec1bd879301ba296420682730ebe1d543d3810507ea071c0e8804d0d7a1f640b4800d0d1a1ec450a83830b22118445980370bc5004e009853500da21a436280190a0e283c1ab803503de0b141e787cd0ade278444380530bc5004e5258a5b00062924431812114b21e4c139801101ba031c525876d149215dc25a8a5b00aa31bc2f38cfb04fe2fe45f1826d014220bc52c82730f26000c43180110fd63754009803f001e03745f181970512098400286dd00062924724833b0aee28ac516878906f6320403f8e5b001a285401580611b061e4c65c8de71c12018a01fca4b14b601540018a4910c6179c5fc8be3190209b463780a114b21e4c007827300220b342bb8933145628b43c481bb06f61db403f8197051233ec25a87eb04c220bc13f8cd10dba00140098461007e18640b48139056900fe2f38be31496296c02a8c8104da02844178a590f26000c431800f1c920cec06e8e5b081a09cc213846308c2281437586e7048a32e467384af1bce0d1c2f285e307661b0c4f081b7030e1f343a18181100e022419180b0806f053424b403580060334030402b94921e24001817109fa178c0a7824c80272f8c5258a5b00aa065c144876d149215dc25a8cfb04c2179c5fc8c8104da0284417827f000a) (ReplayFast.packedGroup 5 0x36c0698162800b2944002800f0a5e05d452d8a5904e6294c467891510d204bc3d68215069a1e641be8245103629541a881e4800b160c00780170eda001452d8a5900262b2401d86db065a00740068583003100363b68583001e296452d80131592001400b8a4b00761b6c196801d001a194c00d401d94b6296452a8403048611c402e80fc8027003c04a80870126160c0028a5b14b209cc00180b3149e004400c8a4b001e021c0498003012a02cc5278583000a00ec36d80170026194c00d4019919e2454434812f067e20a404e811a802f21e40ff400f801e294c4348583000a00ec00b84dd0ff618ea00bc00f14a60c6c5f18a4b14b601540cb8289000a003c0238cfb04c2096c4178d83059e1db4529853500da2964139801914aa03541a88e4b19a2000c2c1891501720bec2088dd3081a1f1429d803d07ca025c01185d914922fec6f381b50c3608443ac8179002e32e40204019800a003c2c18a53025e245410e87e7013a20a2007c00f0636296c52c800f000a00ec36e86db065a292c564840d0b0609cc00c800f000a00ec36e86db1496160c00686530035006652a83ad0246047c0be84c10f3e20a2006c00500761b7436d832d0006160c00680190a3500360028a5b14b2160c1f28a490eda14940fb8dd506ee00ec36e86db065a1b7c527849d0936003400e815d02be08ec116801f09821e7c414401f94b629640ae815f047611c4121840d04e611e43c682f9005e05b40b982c103e218cc10f812a803b296c52c8377149e001401d86df0b061b6c36e832d0eda14940068ac904e612ec16182650f3e11c4121877f065a000c0758a59081a160c13988290982159428682f906c2051434b847d0abe08ec3ec8098803329641398003125e1e7c1e4850103420b140f7400d800a0f940fb8a5b14b239245fd8a4900060cec5f1828906ee030c67d8d83058e01540cb825b105e0b3c445800500761b7c6688a4f1c122b24637801f02f2006472d8039049e32e409d8059035a08a4038822f001900666c18cfb17c6065c1bb825b105e392414480c3058e0b3c6688a4f1c12109c0138cb900b1003e0028047149e296c2c1876d000a006448a85350172292c036812f10d2296413980030076003c00886dd006e07bc16283cf003a027431c401d941e000c28d80350fcd006652c8a4b081a160c3b6800514b609cc00180dd0032007432886530b06001401d86dd003500760098a4a8033293c25483ab0c5e287c0f586d50f060a5c25987a7020a1f6424a4013800a1db42c181eb19f60f940168a5914b609cc00980111baa29645f181970512098412d882f1b060b3c001833b14b6))) (q (ReplayFast.packedGroup 4 0x334412d882f00fa004c0b780830a5607fc36e85170036082412c82e9039a094465c83f30f8a0704034815f05be08dc11880910f0e03641d38e4900b218646ea82031cb62034072813106460604146800f00b5004e0028007001a140c528876d000627a416680ad002a1a0c67d8a591496103449787db0f3e018428d82d302aa0b241198d8303f209143db81911baa00cc65c8be31902002c0cb825b000a20bc03e8cd10b4609f4038800117f6000c4f48a4b14b2006472d87cd07720584010828d003e39241a8874900260b840e0401f80060cec007805a802329540098010803b293c1d587af008e194451580ad0f3e049200dc68d0d2e068a00cca5901b6073c04f400d94a21db4002800313d20b3405680150d0603ac525892f0fb6296418b8831014e21b428888030fce1d8429581ff145623bc11285b50f32052c0f787e902d21a1435d8a050221001e528876d000a000c4f487db003229443b68005000627a400a8a4b125e1f6c52c800d14aa0b3434180ad000e20c443685110b161d840ff82090d221a640d14019949e0eac3d786510d26144200bc1e30075004e52c874905be090c2018351000627a43ed880304f2026a006ca5906a224bc3a7800c801f379c6f5400794b20dfc003400d94b21eec13b82790a1e0d4400187db10d6) (q (ReplayFast.packedGroup 3 0xd440028003002a24bc0008a5310d2245403281a90a6a1db4093831306ce013c03c8a4f00160e9401f80cf016e1b7c123400b800e295400180eb0002294c48a843d000a0054434892f14b201940278a2b06c60d4403c8cfb17c6065c72584111ba6396c70486111bce32e402f400794a200045298869141e08740028003002a1d8414240018002160c528400180021e4c002800314a2005400b400194b6001400189e914a21db400e80050022001c5288a4b00060b34005857d0176042c000801880170014003800d0a062fec528876d000627a416680ad002a1a0c19d8be3001603bc0cb8cfb14b2292c20687db1b2e) (ReplayFast.packedGroup 0 0x14b6293400480010b062942000ca5b14a229640038a550806))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008808000000090002000000000000000044020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008808000000090002000000000000000044020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008808000000090002000000000000000044020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 90, 157, 172, 175, 207, 215, 219, 234, 242] 0x4040008808000000090002000000000000000044020000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
