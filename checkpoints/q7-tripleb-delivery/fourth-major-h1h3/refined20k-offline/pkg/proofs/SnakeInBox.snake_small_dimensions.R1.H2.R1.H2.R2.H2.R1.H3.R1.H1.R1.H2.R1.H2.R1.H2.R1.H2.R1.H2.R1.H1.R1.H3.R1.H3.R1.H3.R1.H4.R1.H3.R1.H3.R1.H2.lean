import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16625c49883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf25dd256)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b875) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1338b6)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1d439853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xca58d240)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19623445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1bc35867) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc357f23c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12e8ac)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148689288))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdf5b736c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17e2bc4f88f)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x110e1a432)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce38c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04262)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x19e27c4788b) (leaf 0x149862))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xeadce252)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb255d2b8)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x102169) (leaf 0x11de34270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1da1b43584d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbf57723a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5)) (.fork (leaf 0x117195) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x108153) (leaf 0x12d82a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x145683286))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdc5b1360)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10e615266)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xce595242)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x102dfe3fa)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x11218d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1378be)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22644b889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13224444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da394568a5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844f891) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb6565234)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121e3c272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbd5732e4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf45e1258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10d613266)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x121812)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x101dfc260)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe65c5388)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394668c5)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x117e2826c)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc4d82302)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfbdf025c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3345686d)) (.fork (leaf 0x18622c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe0dba24c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c4f897)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x111e1c436)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0x123896)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x107607262)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4561234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11fe38270)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc157b2f4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf85e925a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d239464869)) (.fork (leaf 0x104a07) (leaf 0x146685286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdd5b3364)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e440879)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10fe18268)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d439835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x122894)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11be3026e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021c437831) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc8589310)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfedf63ea)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19226444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe3dc024e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e22442)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf05d9256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13a844)) (leaf 0x1f637c6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac3284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbc5712e0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2644a893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12c8a8)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43b839) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12581a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10ce12266)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcb58f240)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d88b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x130830)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc3d802fe)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfb5ef25c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x12622c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de33c5788f)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11161b434)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d439865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd2d9e33a)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12a824)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11ee36270)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b85f)) (.fork (leaf 0xda1942682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc05792f0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf75e725a)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x101147) (leaf 0xdcdb2362)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61cc35863)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x134838)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21d439865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff3fc)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c678cb)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394718c5)) (.fork (leaf 0x108a0f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644a889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfe5f525e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c678af)) (.fork (leaf 0x19224444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xe35bf24e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x17e2dc578a7)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1722d41c835)) (.fork (leaf 0x14e29451883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12b826)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11b806)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122e3e272)) (leaf 0x1f63746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x128649276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11d80a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xf55e3258)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3983b) (leaf 0x143856))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10de14266)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcd593242)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1025fd3f8)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c678c7)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11f88e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644b889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12789e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec4f89b)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11361f26a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd4da2246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4c821) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x14a864))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeddd4254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb5563234)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x1398c2)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846e8d1)) (.fork (leaf 0xe21bc3584f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11e88c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf95eb25a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x144858))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdedb624c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023fc4087f)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x110619430)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd159b244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1318b2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb155b2b4)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x138840)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c434851) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x120890)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xff5f73ec)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x11e23445883) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x17a2ec568ab)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x115623444)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xda19426845)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf15db256)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12c828)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43b869) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10c611266)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc31853) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202384688a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc357f2fc)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfadee25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da394668ad)) (.fork (leaf 0x20220430841) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb824c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be33c4f88f)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x11161b268)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd259d338)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181f5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xeb5cf252)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb2d5e2ba)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x107169) (leaf 0x11e635270)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbfd782ee)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12d8aa)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x145683504))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xdcdb224a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee1cc33863)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615428)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3a473867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xced96242)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1035ff260)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2444788b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11a62d26e)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xde19c2782f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc758723e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12f82e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15224444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11462126a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c48821) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeedd63aa)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12263d272)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xbdd742e6)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf4de2258)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10d613424)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121892)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3946a8c5)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11f80e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x13225c4a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12781e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee35c5b897)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13583a)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1942a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd45a1246)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4d62234)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x139842)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xe21bc35867) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11e80c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf8dea25a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12689c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f44087d)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x110619268)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x131832)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe95cb252)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11c63126e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea39471865)) (.fork (leaf 0x1021c436869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x120810)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14620c11803)) (.fork (leaf 0x1b22844c889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xff5f725e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1922a444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe3dc037e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x142854))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xba15426845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ae0e264)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x112a23)) (.fork (leaf 0x1a22c448889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf0dda256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13a8c4)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbcd722e2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf3de0258)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e43a869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x102145) (leaf 0x12589a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ce12422)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcbd9031e)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1308b0)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15a2444688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe65c5250)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ba354668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc35867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc4581300)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1da3945686d)) (.fork (leaf 0x14622c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe05b9370)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3545a895)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x111e1c268)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611421803) (leaf 0x123816)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12a8a4)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11a804)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11f637270)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc0d7a2f2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf7de825a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23a472869)) (.fork (leaf 0x102a03) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104147) (leaf 0xdd5b324a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c440871)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1348b8)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122814)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x129822)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11b62f26e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da39471865)) (.fork (leaf 0x1021c437851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644a889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfedf625e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c6786f)) (.fork (leaf 0x15226444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba13425845) (leaf 0xe35bf37c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de39c578a7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca13422843) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c629c51883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16228448889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12b8a6)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12363f272)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11d88a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023fc60881)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14c868))) (.fork (.fork (leaf 0x101153) (leaf 0xf5de4258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdc5b124a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14426)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcdd94242)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x102dfe260)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13783e)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644b889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfcdf225c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe25bd24e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f636c5d89b)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd55a3246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee5d5254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb5d64234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12163b272)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846c8d1)) (.fork (leaf 0xe21bc3582f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc2d7e23c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e82c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdf5b724c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3345688d)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x110e1a268)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd1d9c244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105603262)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea5cd252)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb1d5c2b6)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1388c0)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da39462865)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc9d8c240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xffdf825e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4688b1)) (.fork (leaf 0x13623445883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x17e2ec578ab)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x133836)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13625c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf1ddc256)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643274)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f0413287c689e704741d844f18b3217da277c70f0f8113b63e489d10f8d13ae3ba89cf0ef113a6464892889af1e143bf82a289a30dbc267c479088d130e40688111269130648284be89771f4425d44bf90061ff449a44bd84d61ec425dc7d5054512e62fd84b3124a0dbc21383fa896312bc25884b7855a0a72256c50b095a2482259c601136e17ea23dc47908f619e21bfc36f124a0d8c1bf892311ba12ca25ac0dd01be0a82259c6f910fe2112135c9210f5a09ac3d844b1923212bc1a3829d04ea0b4a257c919068e019c05944ad92320d1c03a80b289570c2c184829c89530bb417982a0894f36046c8438b87162fda252c38b17e9128e1c58bf2893f0e2c5f8449d87162fba19ac335161d123619a8b0c89130cd45854487866a2c22242c335160d0d561aa8b0089070d5457f448186aa2bf223fc35515f511161aa8af886af0d5c571444386ae2b8221ec35715bd10ee1ab8adc88730d5c56d443787562a02217c3ab14fd10761d58a7c882f0eac53d4413870a297a1c6c38d149d100e1c68a4c873b0e7452043b7873a28fa1c0ca31076e0e0451143ff876e287a1f5c9130a1d0a4648a8290850b2444142428385061bf449143e785520fea1f0c601134a17fa1eec423085e24941e8c5930bfd0f2e30285850bad0eee2b7857112690eb637b887f0e550e8e15d85090a05035606a891a87172fac0008bec87131a0434186850d0e0a8c3ce879f12690e0e033805e82bb05742ec435795ae0b3456c435595ea2bdc2cf435395ca2574573433596060b7c58240c995560304556400b80162af45558aad066a002c1d383ab157a03245388a811526002c55f8a9b15490cd65428957150d03265568aab14ce254c534400b877603241d58a83074e29d41d18a65071a29541aa835306ae0e0c1c483350016363c6c689e48017002c4f94335866a28021c4c38914150e0e1c18a1886af0d5c514435386a628e21aac38b148d03261d583a7070a0e341ce8a9715322a145438a8114e229cc5338a6914c2293c52080c907020d545108a23143a28440dc8a0e819328c45158a2d01920eb21ddca9b15510ede1db8a0d054a283a1dbc35514210eb62a9891a875729dc1678a78874f0e141d18a62870b0e9c1d5838507020d545198a35145a28845118a1d1422066450743ab873a290a1d3c38d14a10e8e1d1839d071629121d1c38d14a50e7651d800314790e3652482bb14950e2e1a98385146d0d4e1ab8353144d0d5e1c18357142d0e0e1c4838314110e261c4838b1b1a362c4f1438b801627c21c4c33513fd0e161a9838114490d4e1ab835314290d5e1c18357140d0e0e1c183851b1636244f04385801627ba1c1c33513f90e061a9835514250d4e1ab835314090d5e1ab83811b12361c4ef4381801627b21abc33513f50d561a98a0306aa0d5c6c28d8313b50d5e00589e886ab0cd44fb435386a60d546c38d8513b90d5600589ea86a727e419ac91513e9002e48889e6801300244ce800a866300244cd800a864700244cc800a862f00244cb800a85ef00244c6800a800f00244bc800a800b00144a2800685bf00144a18006859f00144a080068007001449f80068003000449e8002859b000449d80028577000449c8002854b000449b80028547245c489893085432454488892e853f244c48b892c853b244448a892a853723fc0054299917e002a14ac82300150a4e410800a85172074005426f8e52001a136c725000d09ae390800684d31c7c00342678e3a001a132c71b000d098638c800684bf1ba4001425d8dce000a12dc6e3001509562d88006849b16bc00342438b5a001a11fc5a9000d087e2d380068437169400342198aee000a108c53d000d083629d8006841314e400342078a6e001a102c535000d080e299800683ff14c400341fd8a5e001a0f5c52d000d07a6295800683cf13f400141e589f6001a0f1c4f9000d078627b800683b313cc00341d789e2001a0e2c4ef000d07062768006837f13ac00341bd89d2001a0ddc4c1000506e625f8002833312f4001418d800e12ec0024181800e12e4002417f800e12dc002417d800e12d4002417b800e12cc0024173800e12c4002416b800612bc0004169800612b40004157800612ac00041518006129c000414b8006129400041438012128c005413b893e002209bc49d001104be2448008825b1214004412b89060022094c4810011049e21e8008824b10e40044123886e0022090c3570011047e1aa8008822b0d4c0044113854a0012088c2a3000903f6150800481f30a7c00240f7853a001206dc299000903661378000819b09b400040cb84d60002050c2690001023e1338000811b0994000408b84c20022044c12f0009021e0958004810b04a40024083824e0012040c125000901fe07c800080f303dc000406f811e001202ec08d0009016e045800480b302240024057810e001202ac0850009014e041800480a30204002404f80b60002026c0590001012e02a8000809301440024041809e001201fc04d000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17562ea891c8b9f173c48e45d18bae24722b2c5d11239158642589228abf210449140d381a6246a068c0d11235112622489288abb158448d455b8576140a250c565123510f62ad891a883b157448d43cd8abe246a004c00909410f1e1e383cd12650e7621e841d15962b345618ac115362464072891b15562ac454f839d0fb72a142a58a86883b107455587db12322a6c54f839d150a026454348118322202e12582248c9b32743268c9e82c3058448e480985620acc14e48078c5612ea3f8cb450c1a2d1a398c36705391316152873109c613121e8c60507a11fbe25987150c120a8a3f4c7e90fde24d23f6c04105411d563aa8a2e883b107455a446588ca35623eec4651aad1f6e20e8ab68e8b1d1452d47298e5229aa024c03900920b523dec1d112be07523dac1090112074a3d6cc5b05ea3172344cb950d122e5a3d0c927080e109c1ad83f88f3f32743eb8c9e8d1f2e543478b968f3b0b4c07b82d48f27186c0c782a3000a0a8236dcbd10db62f3a3c7cba3172a2e5c4bb478398b61e1c62e477f923202cc4aa80b08ecb201440082a905a5109e45b842712491d7616d894905ad163649383730aa310941f8c3f9130a0fc2286c92304fe11ac1c744cf8fa61f3c49a442f899e24a2209c92304f60f041c943b38a1a0eae48c80bb129202da1d3c92304fe11841c74385885a04d41fe4357835a06ac14e43558a4a156a1a9c58d12510cfe2ce85f6866b2474051823702c1043e19f87d7124104364918363080a0e3a064c3b3124902fe15284c481470434087891c80170d4c3ae833506aa0e345798357085e104c0058385074e0eac5698ac115aa2a1454d80bf150a2b0452b80a3123102fe52f8a7301922a1c5428ac31582299c53480bf0aa2246a064ca8114de29fc54a8aa501922ae2209c413151e2a6c551442f953610bc5528abb00162b523aec14116390d4e5988b2f0eba2c7c1a98b208ebb0e345778483091a110e0a08b1a871b110c3ae841d15760e342178aa68ebb2b4420e8ab515562ab45678ac312b22b0220ec38d15362a8a1cec38115150e361c0841315210e0620e875d0eca0e341ce875507011d963a28a5c8ebb1ca453647559456139c516475197ba001c5ef474b982e001460c446d984a1cec6134469999620546644419883211a44918d2b114e34b220cc91d1a56106469644699a561024696446588ca35542348d5288cb248c2368d5508ca354a236c46d12511d266b883311ae510de6bc80091af510be2098a95086e1ca41d38a70882710bc3a4874508251d263948a6e8e8b295c48c807314b105065888141162216fc5894141923a2c4c0a089268e8330243898c0a8e7b248c1ad84fa8e5b1674369867a842b2e5410a8b968e53299c2948a688e4f31546338c6918b631746278989188d1c961518723859e0a82390c5930bf91c7e23288c308a11c76342868309ad1c6e3c4871a87af343c1eb8d108e371e3c15141e58bf61c540f282a28e33248c42389cb10911c5e48d81ff041a157238ac5f7043617ea380c30705fa0a8237fc6df0b2e17da1f3c92708460f9a232c4650dfb11a4491444d889a24a237ac91b0a921ba636b855a8dcf247409e840f02c5174e2e9891c88d3233c2348928832b064c0ca829c8dc7100420589328dbb1b043628919123a00ec05a46d98e221f2a367c927081e04e41f946c9847602da358c19500bd1abe1e083c30541027604d809d05391aa61be837b05391a9649087b113961eca351c91b0abe07ac2ad46a189520b5234fc7ad12411a7642189228a031f2c28087c08d3707cc15046958d9224641a3869180e202ca346cd0f11063442345c7ed0fe20a8a334c9af0ff5096e12d82931269073e0e7894b03a5102620489268c5b249c1fc898707e5041e49183c3020e0e52314cc7b0f4e31f2312c6290c4a24d2313c6270c5a24d2333c733053d11b66a98d5508da234c490464d8fce1f84151464b96962d820fbcb9503ee2e5a321c5b509e1187e3e589a90f89035e06b891a8beb16dc35d45f3924e0dbc21185da8be31ed449045ef8a4213b22f3c92706de10942ed45e58f9626ac3e445e18b0215e22eec92707e2263c1fa43dd885a0f722edc3f1124d173669f83171a81172e2c982a28b9322cc38489350fbe1f2a2e3c1e90406159a280c1ff0a0116ce39787fa8b63343c688888b111a0a8a2d7c2a30dea1ed22d6c81309d916ae4e288c88a5f14bc49345a998ee32222d3ccd505ee335a2d0cd5f0b4116964c5844e8b470d8c22445378a6e35a22d0c5371acd163e43e887b126915661ae85588b1b11444b884468af721cc49245638ac226842b145778b0e0a8a2bac467032e11322b8c7050f9115be31b85788ab324a423c84fe8a6b23d429a45558b6e1b3430385fe8aa7181c30589348a7b343c1e28d1088db354c2368d548a7722ec1f845398ef626943bc45379ac60c8c6b245358b3a19ca299c597053d14c640787c88a5f228c454892306c60fca296c5f7137617e2295c7810f0624d2148c2910e2a2492293c20d0545143e385877089ff24a40cb84fe8a0309bc15144bd897a248227fc463089d043e087858d1245112e225892885570aac153829c89fb0a8c26b87050ef101d603a850d124113ee491838f072e021c1e082a0896f0abc25b44f9884a109c2fb44f7923a133430485d889eb) (ReplayFast.packedGroup 6 0x9863b8877504c207922ddc5bd0b760a7a1b0c4cb017d0d7e1b0835f053924b607f811906b124ae16a897d05b1247e2dd85e09093248437d8848922f0a8c26b87070ef52456414882b053d244e0a38135123a1b042df86ba92231464342867d137219e2485c8291215065614e819501f5243e43f88810545243648e81830072058a485c6f10a0d24061f9896907f51cc61b287308d23246411b869091ff09d413848fd9252119c0d1844c8aeb15d449448fb888e237e0d481a70539236648c823700ca02ca019c033119d23561bc83770539234e48e84150216057c4b2816091a301c419748cf84fe105416948c9923a08dc07f816090af00c40a4881e90a315042ad484b8e1621021a4c8050692248212fc80510022464207803b05a9097612e825f1045212649088010d3d211e202892706b60f9a422c9190176253405a482d99e2340a251cce51982128a3c9cca119611d5663f8c928ea331fc647474b98be31c23a4cc3718951d0661b8c508db71b6c3a0472597362eba370cb9b176917362228b848b072dbc5c2456f96de2e2a1c1c38316c105060a08b3c8a232c9459e449d82822cda240cb25166d11b620b875118c1105e20b874b1899105e236841709021274600446d88da30e220bc499082e212c5e34499892e21245d84497890a211c5ce4485888a21145c34445888a20b45b8444587061d545b14383860e12145a643078282111459c42ab8576004c2558382828310e40a08b26805b003c00682a5008a0aac01642fd860e1e343cb82fd0e4910d6309818b0f250b362e0882b059a16642c1856e87ff1b8428843e3886a0f8a14bc499052d0a1e24b828687030e0455883ff0e922b2221cc38108721734559446590a2119220cc41910ad231e4288856918b343468e48c39a163472460cd0d1a3522fe6858d1a917b33ac67e48b999d633ea45bccb90b4d22ce64d8cac91533264656489f993632aa44acc991955224663b8c8a911f31e4644488598ae31aa43bcc5918d521d662b8c6c90e731646364871893e310a1c5cbbb071521be5de838a90db2e4c5d3486797222e9a431cb93175112365b48b7a8017002c5ac448380162d5a1c0c48307022a32241ca89154110de6b58436888735ac6b7438d871a2d02201c38d167d002e1c6800b16850e762018b28871b218c221848d09060e741c68af090c7100c596485b88062caa21bcd6d086d14de6b0853688cb354423248579a9e11923eecd4d0fb921566a587dc883334a420c48519a4e10623a2cd250e891ca669187448dd7348439445a7998e1baa252ccc5094911a666185a708d2333a2d3c5a719b51d46624874b88da30d224fcc07093d12266028488890f300c243474197fe1202236c49d08da1d2c5fe874118191d2e3a58c1a88db11b4614438b979a0e2a23fcbcb08fd10ee5e4843a8db72f1420b449d909612743a88bc30db62f4a3a8c75117c1212e5d688499732211e5c1884596da20b65af87559692121659a844582822c8a21ccac707fd05063a48141090a11145748ac5087105060a08b148e932abc2e6ca8915390ede50e83b6894f286c1db4437894e10dc3a48d76886f10dc6bf44a7894e17343a48d748b9b10dc6be44198b9a34f420c8d328b9b17346a347458e8a34ec20c8d308e8b17346a247298e5234e420c8d2e8e5317346a146eb8dd611a466946eb8b4e337a252c4a508d23342252c5a719b9128e25184691999128e2d38cd8893f127c25187411829128e3a58c22893f11b461844898912127c3a08c12893f1d2c610448988da30ba243c48709121d0460844898e96307a243c46d1859120624084870e82303a243c74b183912062368c2a87170e2c24086db17b512063a88be888ff129423f86db17b111fe3a88be68877128c21d86db17ad10ee3a88be4882f127c20b86db17a9105e3a88be28807100c244839d15da1202201c14116310ffe1ff848708fe10ec57543ff82822c5a1dbc4170e521d1420183b707fe1d521bac03d12310da61ba892506d220b449146b19a6a109c69b45c9997e32f42e48cbd069232fa2e4c805124111f645685c8822f11e423e86d9124901f615d807d0d6103ee1668145022e03ea283c0010e6e1c3437545038576141c28147218c0a1c8202fc2bb00ca017a421c2bb012601f402f45e1859a17821e5c3cb12390eb600283ac89a3134449443f18c26062c5618ac10ada1e4c075891887470fc449341658a9a18e41d14163923a058c4ad816481230b3c048444f889e24a2223c44712511146228892887630ec449246e5800e1b922ecc5d912390cbe197892090830004375483f862e230241ec845124520ee4378924906b21dc492482590e22492191c32312011cae002872a904721b4492449b90ea2492198c331093502de05b89188a7f0b3c29f47b38f6624823d7c7af124109c600082708f631ec4490438f871e248a1acc2cd01f50cb6196892086670ccc49042f785ee0d62410c2bb00bd02c60588918817702ec48c40b38166246205ac0b5123102e605c8918903f0a940164397872e248a1c9c39312450e461c88922872b0e5449143b9877224921dac3b5124910fe18b843e903b058c48e415f82be24721fcc3f9124d0fce1f9892687ef0fdc49343f587ea249a2bcc2cd0af1098e003826287f70fec4934815908e248a2ebc8491245))) (q (ReplayFast.packedGroup 6 0x26c42b04a6d80760582350c2a90d4129ae01b8a2894d3000c1514a678e1e2102532c0ff14c708dc0e64a61868e253a52fc103071d297648c8037068e02e251cc34714411b6640786d88d8b00dc150454b8d821b1440e40998132152c48d49f9988e318c632878318661d224acc54312b11b4605980570169063e36889f883172d145a3818b031e0a82510c27f080a0b4a4f9c16101062072042c1cd010a07424c7c4e50799260607080e3126523f608982a0918b229c15483f48b4724a423085a2916f248c202850c8d6324a445b837d0d621aa245bc92908ce113c22881a109551ac625588fc88730e0421c8a1115550b66168898505b1129e233832e85bf0b7c151449d93020a8a20ec49d094e107224ec923094e34244628a39131d0e0e3588b33123227cc54d849d0c96286c1c143bf894e0efa42dc4a7131d119625384648b93172445b44a39442172425146eb894e1baa234c5c908d11b6e358885a892f270c36d44879386121a1dbc6b1076e125c5da448993861222438c9c310e1100e3588402873b1ac41ce4141876e1ac40a0438d8d620e3220bc6b113860edc20b45cd8d620edc2e644858d620edc242446d876e1ac44e1846d18e1296e1db86b10939126635883b7093129661db86b1092e2eba52bc6b1076e0e0a183c6b1076e0c1a21cc6b1076e10e21c0c6b1076e0e02222c6b1076e11145c5448d80161232463c4a7118d106625384188e8b129c3a24729894e1ca245eca21117922e651088b8894b172425245a78b9232ec2d34a559442339a529ca2119d1046e08d835894a30d6c4924a4f8b7e247409e8926949b05340a7829c92d70fdc4b583fa94972494151890f0e0e15ea524c91d045e04f40b049478172251c05b49c78f5e271c3d84a47923a17644d885d291a7247401d823711a5291662d82fd18b9290e493842d0292176a520c4e5116a1dc251fcb9504262e5a51ec2f3006e0b6251dc51d0f8928e668b8d190d1a34046824a379a1e226c6884a35876e1ac418387f10c9528ce207813d14630fcc4c883f4945f0d243fd4a2d85aa28ae17782f1126528a648c80b5129602e2269c4d3098e02fa513c927081e04d41fb49c182162702512c91900760d1c34849c1807610540b346758cea27043394a1f91060f54492448380e22462005c6b1090628945998a23143e002a512c4030015288e0c28b1e9443249c670836919c51ac657280a315cd129e3588926876f0edc1ba84a6943f0e741c64a1d8a86147c2ad4547827a108c1fe43618a8e137c1b04a1b8fe22c8250cc4230761285e48e802f080e285608581609427164430985fe9137226c44c82a294232b0c0728ac084cf099c24d4a0f8a86151c14f4a0d808a00bc40f41b98372066421e4a0b8aba06fc21e49698a3225a2134c26d04d21eba504c42507f9281e3888878914b2294204c4091245281614682708e2f18142c985f884cf099c41145698ad615a449a41e983d21c5a501c927027a101c1f94a018c0a16441f049ff8a4a19fa4fec91d0c0a16141e5899f0bb127ee30282a283ff1f044dc87cb03fe0a8a4fcc6070bf527de29287c0883b3424462898f1a2e346429e8cff1a0907a610181e9083927d65ca8693172d0e0654d838093e7129c01e83b693e330ec6274623968a188c5a349ef9a1e226c6884185968a06145a349ed8976187c27687090a360a8a4f5c593093609342ff49e98faa146c3e349e799e634120e0c33f0b3a07024f2cb450c362d1a4f1cb6b16e5090e2c885ff048619f24f0c5910cf6090c2ff468b972a1a5c5cb421f993a1a2c64f42078cf2087c339419d8be2081c34f419b8336067414e407b80f602424efc775139a1dda4eecb450c262d1a1dfc9251a0214f445f8d071a2e263a108c51d0f8e084433c43bd877e0ef2118c7cb03fe1f02114c231045224ca0e0c1c10bfd272e34089ca93b7139448d47178e2e1ec24a6c683129901d603a80b281e32b0c56080eb01e20a824ecc579053d274e15184bb0e0a1f324e7c5bf1239272e3438934938b3254653406180c220824e1cbf905022fea4ddc42307f50a3e147827093731c143e5826d0ef526b64cd84bb0f8d26a626b82a3133b1c143bd499b935614744b241d98aca07642e8499999ee265e6838d16931f231c394853710aa110c2d08436877b0ef4499498d8d0a0a8a4c3c59f07612606342853e8b6b16d42dc829e92ff2dcc5c449799202249a4bac5090ab5149e48d85250f8e13d4293855c92d31a1433c45af923620642d7496589760a8c38287ca8b5f246c29284e50879132626480be84ab1644341867a847f095411f867a894312844d483cc897b248425e84bb0a1616ba4b1c927027a258649384070c592576494819f12b7119c22449598a42156a4abc927028e176a4a9c4d90bf607841e646fd8b3a149447a867288df11bc37e49519246103c48e858b114e175a379c6c10be90a0e21383f485030a0c14089208a0f1bcc283494f881e00ec169494d8b2a19ea4a4c42707e9251621384230ee1250e37c855e92830da449c40f381ea03cc49945c78a32171c2b3820d0d4924fe45a833e927b2474207810b127a04fc0b0493d923a103c0858277126e058249dc5c30b820a7a49cc5c507e524de09c829c9263248c49a858f113a2052381c6ed0e062102497c8af0c1617ea2dec2490449) (q (ReplayFast.packedGroup 6 0x105a236c9c308d92cc6491846106ba0e5a597c405124d223e1a3892088bb205c130433188ba0cc22eec42d0bb9060e61d8c550e4e21cc63a888f190a225464a8aa9194e22fc563818310b52cb6491810907860e524f1cba30f1e1a244f14129825604a41ca446b88d60732595c3d3143e0a821b4c369124d2ace26e8ab2965323e423c883a964f23d429187c0964b164c30785fe9647249c207813d07e5090e12189ab13c12aee39c8aba8c572d143158b46963b1c143e885e48e2b139436b87148f2f316c3cb8c5c963733b46794af3924e16dc57989388773287c1dc4a9f83b22a7c2e845af8b5e1b7c48d4b1988be0cc258bc73909c61dc2411c9251046275c41d4b1590021cbc3344b138c5e1b4c4d786f2962313743cb8772961f1b7c2ce867e878b343c688888d078926ee49389bb12ce17ca4cfc5d9133e1742586c80103e92c2e4f489648d8f1afc36389349613137430485fa960f1d4c0f24b05869220044a74b038c0e182c2614a71800a0a8a1dcc3d314e102be48e8609098e291a040c9251432108c04083b8815b02b405782d2960312ec528851d09d92bfe491810d080a2bf6043839695f7148421e4a9d80d62a7257cc84719d92bde384883495eb249c207813d0c59286650c892495e7103c48e4883924a047444141f5901e16ca0f7c1f503de24ca578c59f11052bbe28b850295db24641168aeb923203745524433924a10cc27949c3978208ec5df438d93860e344b78b3a871b0e345a9496f968a2d1c4b78b32878b343c1e28d1095d3248c2c586fb1287157c4eb869c8ae7248c46e86850d06243c4a182a28adb15b42b982a2940b28142ed411b83260dcc08d4ae78a4a2a2a572c40504ee0b4a571c713051a1dc2279c92508f213ca570c7350991256e49484ab12b526ee1b789ba92a304fc4a849c992320d1c01d877e8a831e74155405b924620f44e485d680af15042a2829e80a3015c02d805101212b7e6428d17192a341c6538ac714f12b765908511123a2d3c5a88185166612023d8c921100a1ec24bbc4e512ed16f60c885bc95b71e7c6514ab7923a18142c385d094a701c40e64a5189760a8c38487ca92ef1b7c19f486d972a083c5cb486390da218c5ca8b97171a25dc5bf4a2d845a067c1124643916a190a3edc91b15561f6c1c04901924e24041f383fb084e098245ec6e3145922e6491858f126a235c41e45c98b9222f22d3c5a71179121e2d388b8887710ec243440388062d4a4e1c38d16a922f652988bc893f294c67c44898912270c24f8c44946712246204a0d891230fa252ccb7094905761ba815c940b109c493423b847624624f5c17b156d235600a88d480f7008403d48d193d624922dcc92108d623421b0c5b906c1270611b89c092a3025450648bb924e22ec45a8a5107f524b651989268a0f20a428348e1880a254242bc6390a122142098c1311259132e157885685570034155437788de2382158c2b114090a9e1bb82a685bf1e34380879705bd131626584c4878b0f6c1e249c7938e24824b5c96b124d2b6631985050a2a156a423c847124d0fae03983ea850b0a0414245118db61442558c63315612b5e091893295ab27ec5234ad392521aa42244ad18d5209c2567c71112492b361b789249597249c25b8ac9880a0fca502c37114092b1e65a84a4958b13942fb4ab7956e248a05cc919006202e246ac8d514092afe1ba80b8957b1b4c1304abb89c6098255cc8ef0f8d2ade487858910792ad613382a2956718242fe436b86d60db414e4ab18a122a22557c03b1231026604c89189553172445c43058d1a2492180c301060a24ca553c30714ae192c0c28b328687103c515897a80a70d0c3cf892080a3014402981d0954b246403583aa95471cdc39c8aa094ab328c234ca55196611a2313c8931a2101765a28627168d016e02d806f03a1015e02b805d03a127ee30489fa900f2d145a38623100d2a8631f863d053d2a7e12682a2953b008400f80190d3601ea1a1cc9d0686327a54cc021003e03c448c49898a7a16c4492430598b60c1462e430198ba0c0462d479398b6262462e44a38f26128a54bc6231489199e39a86668eeb205c2728774933b203c4ce4a959236205c21e467981ca246233bc679136a19da4a3c94712312a4e1de80e901de1aba02cc1cd00b2074a548cb7f0d1226665c48b9e8873246454d84388307294c4cc4167806a060c0b3407b896a01ea34dc1f10d3529d65158a74951f246401d8237016126fe2c988b50bf226fc2fe4a8d8c0a16442ff4a8b9416081c2934a898a46156a541cb95172e1a3c34c8934854f0c2413a82a714092a0648c8097018a211253ec14f001a0abc0188a7c8e7b00c4169427d924611ac13e873c878f038407183c709691e3e5d2878f16fe2e222b1c563123529fe13a82dc94fb0a7404e881e94f727d434582a2898b16e42624a6981fe059a40ec91d045e20724bdc2d712f60b52020c4050d4100fe01f804101611e76049809505390f161e283d9124a0a844458a6880931e7402482a094f3294c67b4a77923a04e45364a7588021b8c4c08345069e0bda441c925084a0ec21e9c3d3110624924aac54f0a9a0a7a069c0d112aa034a539c80f0f8129be36a8672936f29bc4914825924a20d44db882480e701cc48c4a6d923a103c5364a719136000c1504a6f907a) (ReplayFast.packedGroup 6 0x2e7c37042f985f21a6a612cc8d1921308e29484ec983312ec4878c19054510ee0cc85f6876f0edc21d4c2188c212ac4b947858f0a13743be424d849a20ea42dccff124a248c676868d10b5307e325856e983b203c58b4c1b900a0d1c3524bd382fe2f4a60cc7090df21caa60bc8f50a4a1b7c33ac59d0ce92b7656e8b64977b31945de4c158d122e7a41fcaad07011c96449883e8b63135c3ba43f18c962d1c59083f112390f6e392849687b3343c68885b107b60f643914c13800a15b2608c92510fe1c1c41a4c0f893e341a3c8cc5b0f223172392cb7b0e4927e662d8c5d0f2e2c6a3c9c70d148109065de879313f103d656180f51581066e120819b044930365d381f7173d03b60768a9287e3192c55383f11689302e4c08a28877f329c6408ac71922169c52a83be8fef2edc59b41e98fee07a2595cd0f165634423dbc6f90f6d2d3e5a78b649813279453d43a5874a0e6c1c94c07886a2d1a50ec509143920766318bbc8a2b00ec40e45038a2a140a602c3bb121d0b9617182e50eb92fee5cf8bfa980701c419b42f985f207ba600c4810c952ffe0d081a305392ff6506843b030528763198a1c97f7313c5fccbb3087630ea5fbcc7b0305226e44d8d1097eb192c5ba4b7b8c96160a3eecba7173e192c51f818a8b431f742d0474b96f61d2a5f9c74905be1d2a5f8cc3d189d2fbe2c18b7097db32445f5cc63177a32025f4c4d90bf12ad60e08ab48af7243c2bd4be796ba2f960028a7a97c72d145a3818b059e2df25d3cb75174d2f8621d8b7517662e9e5bf8a9117122e9a5efcc9114a92f765d9843a9043192c5ba8b8880c7018c410436b9246118c085841506d60e3a24cc499092d2ad64688ab4932f248c20a846c90b722fc53c899710b5226e1ec83db054118163698a0089c3343c44d8d10899718142c385d48087010c04a84ca817f015c14f84e1017d035612380d4805b00c40164b1984720d3458c4811812e08b44084ae189aa2b8252fc92308c6297a5edc29f10af148442b446d88da248a5ecc47317af11642274bd58e921d2a318c6310c660a7a5e9c1730976146c2d64bd191ca154a5e7c9190eba0eac08884b481a7034c48d488b924a1c24445464389ca190a1acc10306b12f362cb857887270e4c4914b0b90322c2a5e5c5290f811fbe1e882a309b21fba445c88b10752f26383878d0ee52f1e384861e94771f5451d4bc396662f0a5e2c4bb0f91127658e899b097612725e1ca5b17052f0627180be90971bc44254b838c96286c55349bf92461be45c146138c2626fa5dfc4d905452df6309861b0545046e07f811a96bb2e541078b9683c303fc1ac41bf837e07842fd49a3859e0a8a3bbc77713461dea5adc88b05452c6e3c682a295af203c3fd44558e222b5a228c92908aa11c4228478b8d0a1a0c4e5878b05452b5e40c852511ea1f0242ac8550b41045616982d7022a2b5a542c4291455116e494845508e6113a21cc45508b624ca20eca850871060e6378b5d03050efe5ae849f083a0efc58d4aa796b62a14553438b98de2d741c54b6996ba10721c1ca8516b60e0a51acb5b150a28d242dcb5d10b51d2e637874a876f2a145ad83b6912331bc44845a998de16a20a0ca85028117365428b5b0b9912165428b5b0909296e5428a5a89332a145ad849894b32a145ad8a5894af2a145ad8a56860f2a141834381950a0e02325cb5b0c9511165ad8a85088912365ad848c80172d6c0058b6916f914de5ae85368b432d742d04bbd98de31ca5b3cb5b16cd2d965ad8b64977731bc63a4bb5903213843b84bb1872e0e6c2284baf897617924b9c92908a225cc22448f791ee1f024e8c9250b2622044e8498d8d062632236c10b08c60e3a20bcb5b18de2a1420b874b172211b25d6c1f716fd226e59582cf11352ea65a586f2974f2e845b58582974b13943518260973b082c49946e18dc210ea235c10308d50e1e23783870df61582089c11301120a825cdc51f170d2e66351845c972710541684b918f26311a5aecd5b11f23572109cb8f0f1d083e109820f05412d6e5ad864116b9257e493840f12f10e4e1cb895f072511fe6828ca308fd00e601c86a0971729e46834b878e6e1ce414f4b59830205f4487888b124610145ac4b8586ea0b4a39ec3470e792e0e491887f0ac12db61a38b6c9703248c13f810c926f04fc49b4b7b8e922dc6392849680830a8401b804096df248c13f8461072d2db601b82dc96c71cc452683f296c31d442514b5f924621fc4db4b5988c209fc1b1839696af092c09e822f012e124c112426f924a1c24412826f0c3d2d56542891b155a2844183484190820a7a07dc10301f52a1e21c8a85950a02645434b5389ca20643be4b4d941a314a2d1c46106c6168c4b98450969718dc31c829e9693249c2498b4092c7249c1b1849312c51cd649088010be10d8639a83609687249c202836312d52d0609e8b3f881e0fd259ec98101e60f3259cc1470b791ee625d87b90f7e282a4e8c57b13a2126a56fc5870e311bf636f86fc8827248c13d841312be0e5a380cc5b0e0231724e1c43b173e2eca16fcc5b05be317223fc46919e50406080838e8877270c21d438b9386218c5c7838b174621c45db888508fe16a4506889518a62aa463388bf18ea2b7c42d44979386125a59bc9c308fd21be4e1886e966b270c1c544179386)))) (q (q (ReplayFast.packedGroup 6 0x466249809718e103de0a281a102320d6206dc0db01ee0baa63fc8a707f531ce0f88c7298f316fc2ed4c77885a290c63a85da8abf248c0bf818d0b0e2a7c2af4c75828a0a72639c109039d31c60a3824f145921d61b183fa8f1b311c442887518b631743cb8c530f1a283453d820f973e2cda0e4c69314e2083a0d9c1c90366112a637c17b0b122642630ca8718c106e648d86d503712e0e397862f1705109e213892698db246454d8b5498d72b1c2e44c6798ce2242631c4970b9a318a632c7831865318e3448b7098c314445a745158a2a247262fc36312c1316648e823714d92fde1b18aca847f24942ce81c10ce619ec0fe823e8f171a2c51f8bf68f131e243c5457d8da6246c2a484e50dfe15f458d43e9923226bc1f44c57923a101c0858a4898a305cc10f45798af2329a3a9c9e30ea627945a74be5924e12dc59147dd96d62dfc5a8897f0fb91d4e5d18be50ea52e6629287c68c3312ec30c84ce952b13745cc84ce942b249c62589071251126e39d892c84cf08dc50a423f8936099c11f82a293b7276c54a47539746278c51f87528cfb29ec0018b5c8a33146433e43f192362aac1f84bb3974e2eca4e6c7c7139a1f12626c52901a5312e48e808b12460d8c203846c9893186c2fc42558da618bc12a4c198e2220645204bf98dc21a225dacb3709112e7627286a295f71b5c2e0893b00ae2bea5cdc93707e52e6630c85fa9707205c36a891109ae245c26d84ea9637246c36b881717312c1e2c984ba955f28cc6294263848a098a198c1a9108508f611e833084ab164434182549353135c4d484dd13bd276636985c309be0cfa22fc93b13b1116622f8458951f26ac33e408b986e022a4eac13903c1046e09c811a906b0d5c117822482bf24ec0af829e87d308ec117841c85fb069c26842d1835213420afc4e30da60cfa092c9f3054104863788a668117247448c82371212249c207803b02be109c4ea83e905520fbc464816313e612dc03282fd00ca04942078b19007610840d1880f0cd20d2454782d101160484499890717ad0bf649282bb101e1c44334877b06920b443bf82fd123623d4440883493ab247448c815f124e2c144078668906b2ed448a8834932318bc4c68654888711bc4658448886f110c21b43bf924a167461a415f924e057c1df873b123a103c48c875d05ca26441b48427124a1c4439c8737169627546108b11124a0b344e88b8718322c6a0afc90702bd14c62c9883a883b18bc36986ba82bf249c213841d1212249c48e873b081e2c1c0cb895f12720efc23c844f0392070c48e840f084e1b4c2988a13155e057a583c909123a249c39d895f0da60efc317840f1272109c121853108391d8638488228a631b4c4ea87c90b2e13e426e8761133612ec29847c98e6e1f245c3475383162d3a2bec91b17362a522bccc3f19290efe49383bf084e1076492859d18690efe484873b123a249c49684271a3e2644212840f1272108c623890717561074590839d071a002c5b58b7710c630cc29b8b3316761cec48e8d4912322a6c5308a8718f612045a88b73171e1e3c3fb8a0d18a621cc65789d5163a323436987370e722a843cf83bf105608642fb84e50ea6246c5568c5d14222e0c5fc43bf970e255428183be883b241c65786d30e6e1ce4550879f13aa2c841ce838d00162dac5bb8863186614dc5998b3b0e7624746a48c8d163a15e45c38955083a140c48c848114c22d4463d8b73171e1e3c3fb8a0d18a621cc1dfcb0718ba2eec3258c3117ba30ec5ce83be8af3165c2fb857909ba15f2622c1bf0545095633e89ab04a91846561856d1581183e3078611126906e648d8525103206e405f4c43939a28ea4c9c993089131061c084808afb15f43b08bae987f319c5b24c0d991a1d423eecc0d0fba2e7c325800518112fe61df8c3117f10efe6298c67112222541df4c3988ce01c40e8445988b226025ebc47117ad0efe6278b65103a32541df4c21859a308261bc80f162930d649288f50e22208a12ec92511ea2ac412e829e98632dac5b9856f181930be48e8237039229b2610c90b12a9301e64b8ca6892f2dac2428b71175a125a39ac8010e6a2ff64d387b2973b1c4459347c992aa2ac217fc7d50f9106260c4826285f307bc17f82f8842b2e545cb821517392fde6038b4497b3343c1dc8d1097772d145be8b46977312ac5fb4a7d813a24622a0c013002a1502437c011001e29f2244c86f09112cd659a848890e321bc4384537966a21c2221c537088522465dd889096cf2eec6434b6597763212201c40316cd0e361c68b66966f2ee459b4b5196a22d9253ac40b14e912e620884b896c72d8c4934b57984224a2265c4cb12392d065ec8928914b06945ab45a38b4624a21c3c8a5070d27ae5a0892691ab05fc4f5407b8022235200fc01f00f509f6010801d04f900b604a802c82bb028c0ae491f8c7a20ac2cd891e822701bc0894b53923620642728b530e2a1a8c26b40d59236260406a8932976f18fc29186d30a692ece5db8bb3166e2ff2592c6cd164930b626c83cc899313542644c2b80ca210a609cac31582304c0784a6f8a4a29ba614c463089129666538c8d192901f6034807c92eb148c4ba406380ee018a24bca59092d226e44d8d0e97ef32345fb4bcb91f22f2a33ac8f50da619d260cc51712e92c6e58d8c18984f) (q (ReplayFast.packedGroup 6 0x2f7463d86731466096410c880f0576340467689230f3e32346a48caf042231c4688830e84b334044918d4904b2203c108425999da248c3cf8c8d1a220e1c18742119252324c29486730b3e08441c283b904b10c3e61981828187030c4928454837706ec33440c3923202344848907125210b440982a90bb601ec292835311f21f0449182b114862ffc63c82c3061e31dc15d89af0126019402f855f018618f45c3870b017e28bc55f455f811a0ac44098907125226bc484842d18f20b0c4ab85db00f631dc18786d501261aec64980650476030c1d5413b8fa6248c37d813a897b3444270883103b104ee2af813a887f18242ea425b92361b54292855d0b5a1f4c3e7825b0d8e17621c2c3531796324a1a7cbff18510c3e48d8135135e2414481890712121b54292855d14160d4c47c87c71516149c3e986ab0597161c2e8862104b50b1e47a8a3a858710441fd40db8f82036c54542c189762f1c151419391ba064a14bcaa114dd01ee03d82d101a50a46491890f0bae26fc2bb4289920e24a20c9c92311462ba2028c69b00a20a8207dc19301f50a1e38987c081df03a407782a082771f3c25d84cd02750a162348bed1945074649981ef04660742046c08d120e24a212cc713076907e60fc8a2a848f26bc48941b3924631fc46e858b1285061e2a68ab081b71c4c21940d58a92035206bc4bd09762ff206ac62f0daa244a069c14918e9023615489090119033e16282cb145102360468363085a25f41fd408d85521e7c0468319011e33b449180cf1236011c483842d0586036c1428289050e0a5c1878909085a246c02380db155a0e0436d838d001624645088a9b028206cc5bc886302322eac0218c8d18f6023c6a4829112322c6448d8047085a0c340d1804f009a06d406980d704b2091c07184b501aa28ac37181868523249467f82910d1a0bac16082bf1a3e136c61983fb163e14dc3548a35009a32bc5ba80d3171e1e3c1298bb2830f0f240c342c39212033c48d8caf10362ab41c086db071a002c48c8a11153605040d98b7910c604645d580430f3e3234046831918f633b449189071a920a0421682c7019e246c1a8808d120e0dbc0478c77009e0dbc48c8b1907ce31dc1618c0b034606d2163c92519fe1a343888c37121630cc68f82c709b614dc1b486a9163e0aec51a8b75171e1e3c2f2891f0fee1f3c5c38955141a19a40c188030f4624145ee89b70b1e30c4365876c858f347c48c8b19195e0d441c086db071a002c5088a9b028206cc5bc886302322eac0478d49085a0e1458f8a3516ea2e3c3c787f7091231dc1fd8a0d0306068c02782c318162f745a08ba6836b0dbc5eb4131834204c20c3c187087d06ce1ac8a23169d0236484808c832b347c39440a1974e30c40cb8c2b08f206cc0ca408d819e246c04680a106fa0dbc492891900861e7435481a300be14a447a880f0e221f0209dc6250ba502361548919019e246c08c8bab14222a6c4838aad07021b6c1c6800b085a0e1458f8359146a2de45ba8863171e1e3c3fb84890b0220046198a0d07f61eb443b8919100230cc1a4804316321e7c6468caf02322eac1a98ced1246011c6a4842d057e0b1c200880f1a3e176c0a28c890f3a023413a82eb18f604ec1a785a9042a225455481b5032e10bc4b98473086633fc45e868d0466060c3bf8bdd039630c20dac91906a633b46a48b7f174e2f7461d872716ca32546538ac714f2216c5b48c8b19e608cc234877f19463244640881d0e822dc42c18b6b036a2942644c2c7057e24644008c33069223e43cf8c8d19da248c64c8a2905d6038c07080dd01be04ec64586e31656249467f84730e222e9c49887ca94a3072c224493197ba18a40c14581819e2ab41c086db071a0e1458f835916f22a6c48d8919142228d45ba8b8f0f1e002c431811917561fdc24489af120e0d4c47c8c8d085a248c63f8caf008e3524140880f162a2b5c39b8903120a30cc68f85db07f61d8c39c8a0d028a16fc15f87cb0faa1f4c3e78c8f0f3a023413a82eb18f60d3c64d8b2712460a7c2c08915191224c452886bf03b1323e483835311f2203c4d78ad70ec61f04647852299371e7c6768923124a34042198c8b174e001c5ee84cf0306189e3138d0e99331c4c04687c1053a14a4649c1a300bd302e48c82c70802302a647c0cf123624642168923120e0d4c1fd82c3058e28a407180e1170e322c492891e991711d423886e2819f033c48c4c899246161c4408814980b149425d870911ea1f325d7caf10b7e176a578c641033e1aea56fc7c114de1c4c578406b8a4a282c47a892313d22b7a028c06b00a12b7e4878adf0a4d2cfe269829e90fb14843e0487b92120fea067c0cf06de249422a44ef89de0a7a3b6c923085a18bc46e858b1226231434e456d90f621f460244db826a2cfa067c2a90b6e033a0bbc1a103462022067c1770a9210b440986d512120fec2928b1905860afc4be82c70802115449284db11f211d423887c10e261db4175843d167a033a26dcb1d0a4a10b41fd84110bb604d436a8549120e0a041a9808f18ee068c032804f089e321c237855f145215b42b3876d09b62eba643c23b0165033e0678a28990b08cc05e4c719002199c3fd499996e626645ee4177885a24240bb85da870b103c1c24b1988162c621acc5110fe22d3a1aac6d506a9) (ReplayFast.packedGroup 6 0x36e5ee8c3b0e4e2d9464a8ca7158e29e45b48cf308d2328c6488c81103a1c443a08a9b0f8228d4331865901b5050e36986ba82770e741c6800b07020d645bc88630a6e33fc491868d19da1e7c6468caf16d62dcc5c7878f0fee28340c18bdd18622a6c51a40db96fe2e5c5f740c79246247c638863f1512148c27687a90275030e4918047123e1a9c35f8909085a31e44828903101e248c4858711163a0b1c59385e5053e133c455859d09c601ee4fd8602808f0aa448c807b1212290c02e842d0bb605144ab8ced1246023440780470da626ac47489071252242449289bb163e0e741c6800b175631e4680879f1a3e35244d78905120632bc35d863f0cca18bc31e865b16fe2dac6388b9710ce2ddc6198537171a2e8c3fb8a0d018618fc31e8c7118662c7c1ce838d0016219c29b862f16d62ddc5c68ba30fee28340638bdd173e2e245b98a8706b1031e31f863d18e230cc68089250f3e32bc5dc8d0f1a220f541e98aa30cd228bc3fe8a3d0e46031a061caad07020d645b98b89173e2f745dc8627154619a451787fd098228f42708625148e075c372404780f624244838929124a26ec58f839d071a002c521805d085a176c0a2895717560b0c63c8ced1246347c6a489af120a240c0508a11008e2ab41c0835916f2218c5868c330a6e050c2c5862f0ba21aec30380db16fe2e344f187f7141a030c5ee8ba7153628d20a1c6d319da2424521805d120e24a421685db028a255c5d5892513762c7c1ce838d0016011c556838106b22de44318903120a26bc63c82c300f6248c0508d491a3e28445868c330a6e2dac5b98b8f0f1e1fdc50686bb02862f746188a9b1469050e680879f195e2ee46878d1113de225c55189ad0cd2000c3fe84bd0c4a212c52384c71541036e219866b050d030e680879f195e2ee46878d110c4e225c25f84cf018619a2023c903120a26bc491842d121231e41618907125224944dd807b0142011c58f839d071a002c2ed814512ae2eac52183fb1a020174676879f1a3e3524657852513d2035436a87c10f8e2dac35d8baf0e261f4c3eb87cf16ee18fc31e8bd70866218c6388b7f18662e3429b80c701b62e545cb886d147e082c2548a7506a20baa06dcba30fee28345dc8bdd173e2e245b98a8706b1031e3138a370c4a0eec52381bd0acd028648d852513d21b543e384f51416157415187d3059501ee03d8909195e240c48389291a921e7c4918ced00ba1b0435f880f124a26ec58f839d071a2dac5bb8a9b150e0d645b98b8f0f1e002c431842d12ae2eac3fb84891486176c0a28d011a3e241447480db1422028448489071252017411d807b01b623e42168a430bb605141fd840102ea05c41d880cd18ee2ffc3ce804b089e0eac063845881432ab451a8c3117ba28cc05081431866189c5dc40c7818e00220a1c4bf099e19a43b185e481b726bc2d740a1935e2c3203dc80f1212241c494892513762c7c1ce838d0d822dac5bb8a9b150e0d645b98b8f0f1e002c431842d12ae2eac3fb84890d561a9c35f8a4300ba176c0a28d0119da248c3cf8d1f1a9226bc4828903195e01ec50880db135e241c49486a70d5601ec484892513762c7c1ce838d0d822dac5bb8a8706b22dcc5c7878f0016218c216895717561fdc24486bf0bb6051452183fb1a02017467689230f3e347c6a48905120632bc29287c10f8e1c4c3eb84cf08660c5c5bf867315be2e242cf847108ea0ed44498d11161a30cc2058a75141a050c0508bb881b72ab451a8c3117ba28cc5868c331772343c6888897112612fc2678ad701871d8c3e540a1842a270a03dc91b0a4a036a02ec2a91232203c491805d123e084467f807b121210b42ed8135058631e434680c3155a246c67689af120e0234050858b11ba06cc317818703b215942b986f10caa0a7c3d581ba814324a41a988f9142210b42ed8135028a255c5d58d1f1a9209641c086db071a2c7c1ac8b7916d62dcc5c7878f0016218c3fb8489051e2c9c6388c33141a02845ee8c31153628d212ccc770f3a1c441c24219989a1f12108c907125224241a988f9085a176c0a2805d0186246c04682b118ee1e746498529101e1c443e0407b811a242448380c31236017435386ab12321b0403d8cff085a255c5d58aad07021b6c1c685db026a2c7c1ac8b7916d62dcc5c7878f0fee2a6c5088a3518622f74519800b10c61224494835311f2248c3468ced1a9226bc48f880f1232347c38880a18f3e323465787cb164e1f5c6388c33030631ec1a38467180501ee494835311f210b42ed8145056201ec63b879d192614a4339886b101e0e1202ec2a9120e242410c89190142023449282b10186242421685db028a2ab41c08907125226ec58f835900f62dfc36d838d16f22e344f1800b10c6255c5d587f7091231dc52183fb058631e468f8905120632bc108891b0f3a2ab41c08b1f06b2248c4948bff0886256c63d880f00b9086647c835284232c7c54d8b5480bb24a46498529124a0d4c23a8471191a35241c287c70e261f4c3eb87cf02760174619864b14ea28340a18c9a8143023449282b10186246c484842d0bb605143ce8a11155a0e04483892913762c7c1ac807b16fe1b6c1c68b79171a278c005886312ae2eac3fb848918ee290c1fd8d1f135e32bc35386ab153628d45ff8c9301421124031895b0a52))) (q (q (ReplayFast.packedGroup 6 0x96612c892282770aa409d41b5836a24a21aac3551235136e1b7892681ef0de407b434b89b6249a11ec34b04790b46168892885fb0bf4494481f97ae24a22d2c9290b4a111a2d5c5ab12510cc6185833080c3024c030407780ee249a34bca8f0cf503ee1b380fa83931a5c0e442b3856625421acc35915b9203600e8019031506e60dc829e8ff300ec46447c7807a02ca3d0c8b50f42249239ac73512411f1649385db12ce0fea38fc8f90e3d1eae202896a81db03b449045e781a6179a3d4c8ad099d1e6e47a89f68f332f0c372478f93f60f82374ca0b05451abe52685da8b731cec37d45458e762cbc4bc41ef923a103c01d83470d420aa44f98a6104ea24da0f6c91b09be1514374415b924209fc2dc40ed84ea0cba073ca9301da039c357415982b6056405941d3881e25ea037c19703de074a02ac06f00aa07b23b6c099144910f621e80e50acd145648e840f0a291d9648e85b7156d1d8e48389288e53249c0a2837d07451c9e493840506c625e2391cad105390cc6033833084cb099413687728e3324241fd4409914e102237dc92708220fca377cb4f0fe22b722d8c72f0b611b96599891d163e1fc460046e3883610844c046e1845a119c0cf8a52810b067c23380848d7f1bbc5334635884e2d0a274c9290c6a23b427446a78692188234ec79f18f9197649288b51045195649182a104f613ea310c919006e037c05a45d7982a30c22e8c49717b916fe40785e48b0f248c13b810c8b0b0a043d7458180e22462287c80f0a1d120e6528468839b08ec24181cc8607109456742fb924609fc57f42f992320d1c018877e83e307c40f982f905f60c0c1504039881e006400d80388aef08dc529408d9012023203bc42d0552289a030c07700c1080649184070203040449141fb803e07ec10089328ae72c4425d455f884a289a22fc59908bd151e484890712e5150611d86c1139224721c4c92709262c8a12dc25b0f320e22293c919068e1b42269cb73171e278a1dfc925116a0efa263c9190452211225ec27f066d125e54386db16762d3c5ba8445182a0b1a242cd17076f1ca41db44598c72156a224c4671212241c2274443890a2fe2219c7f7166e2eac4088ba6842b019410a43b992362ab45088a5a876f106442a8909086d0e1e4098b988317062c3f8891c84cf099c48e4385923a08dc50b43758e2223da18bcbf7124d0c3e494849312b90bae48c8071046e2722165ca9b1232246c5568a11092d0b1e54386db16762d3c240864b18622dac24283b7175a1b82158c40f0a8d0a465268810851f13345234287926e103c1fe41938326248a12dc9cb0f360e2212cc10907860e4205dc065017501466398050842b042c531421195fa0e3a031c29d17fe1e74031420b8b0a26420ddc095103d06ce40980c28307248c37c8b5e82eb065c5bf41438b52225209dc40105e21d72090c48b1631031e5ff895a8187282c293408d92a20a72035c6c10b16174202fc9230b0e220438c40478552241c494804706c6248c484842d00be23141bd80d305760dbc492891f170e241c494804706c6248c484842d00be231444e836f124a23d44828903011a237431782470d96133c061880d0986272c03540c3920a240c36584cf11ea19a427687fd09821974035408d80be203c4838929008e0d8c4918909085a231409a8b1f06f605245ff88a301a616fc61989b1113a10441b7892506fa347c6a489af120a240c04686690eca24641ba825b018e1154556406b8b1e0c8a02fc42d1212136c4838929008e0dbc49288f506c6248c1b489af00be1fe406186a9057601ac360858b11ba1c6434e88810de20484580406b935e011c1b4890712520d8c1b78925085a242426d805f0ff2030c35482bb1232248c48f866718660dec5ff806b163e0df468f8d49011a04ec023890712520dbc22a892482772ab406341218b760762063c925023228440328bab027631ec25584670a820d1c29483370fae13b2061c0c700d5017e216890909b6241c494804706c6248c1b7892506d2048402f86c10b1623740c3837f0e3216ec0ec814280bf241c494804706c6248c1b78925123e030c6198369024210b448484db163e0dec68f8d49135e017c0ba87f3123201ac016811914221aa45ff8bab057616ec14f81830a4a2f4c26984ed0f460a420c1caad027631ec3148c230a8105d64d78ad682872a7c06dc50b1321031e021891880bf10b448484db163e0e741c6800b16d62ddc43189071252011c1b1892306de24940618c330f3e1a346768cff06fa0dec1b48d1f1a9226bc657808d0292051c1f280d317fe2eac29b80db06921fcc48c8a3d05b62a1c176835916ba2dcc5c7878f0fee28340358a110f3a017c2558c7b018e04ea02fc065191a210c02f8b7f0a522e242768b9f1261036e4d78ad6818f1154556406b92361b5403540c39002203c33440a1902631c2023c2a9008e2424216840507f5011e15480471231017623b83510011011e407804701862424521805d120e24a421685db028a12ac63d813512ae0b0c63c8903120a26bc49188f5014228445d58455155a050c4818905135e031c6198b1f073a0e34005838106b22de443185370f5a23d4676879f191a347c4838d49195e24243178b6b16e62e3c3c787f7141a21dc2d488951552036c58f838106b218bc6188a9b1469) (ReplayFast.packedGroup 6 0x2ef45c8874886730ce4150400986a210c4004436786ce248248bc80d0c562f9a0adc921068e056a447c92106ce2ffa076c88f01d9234648d88d112a60a8a2a1c91b0a86147c4ed436b924600541b5483f9246068c5ff836b84ee0daa2eac83f06b1173e2e785d489d7135c27588b509ba245a561c927026a156a2d9c8170b6507861be81e0936b1cc44b0409f961226d4559407d813e01f2539c8f911d6169224ac495086d19e65618679158113ee491827f080a0d6c10884fb09522db24c7c927055226ea4b3c9291212065c2b0836f124d25161b7856090ef09ec150448594f21212439c929032e092c09e8a5304491a7e490869f18950d9e1a38366806b00d405e484189ca1b7c568456789ca159a34fc2810d3d20463ce80bc8fbb24dc1fa47c996661fc4562479989a61fda3b0c9e3171a20445bf46fd88120f9a225c44d132a112a217c8df085d192e20d84211265149e3cc858287df1c3c42043ed8e2222d458b43798e2229ca098c37902610ec6231835d089d0a5e43988771722314a138c98f123507762cb829680ff01fc48d85490b5d01fe03f8aad07022b745908527123a07740c28c6d0c9505d65d181751719077603f8aad07022b74293891914220e0a0bcc92511ea1d844ff407f80fe249432081970df905de27288b50b8224ec07ec8170e1a2e1c3b840cb916a25da03fc91900fe0ec4567891d1422249c09f813d026a2ccc2e286d312121f1407e8aad09ca24fc590839d16761b4c5d58bdd159e24743208bff01960364483854903ba1aec1a9852508f6192406487dc81fb0e0456e83830a4d0326543848080ff0ec403f8aad07022b742938179123228441c1407f82ee0ec448e8927026a2b3c1f783ed12ce24e4599813f00fe2c843208919150e2b74240852717fe192c40689e51592205c27284270dfe1b5c064872f0f9203f449040c9819212ac0478669160a2482064c525102e109c4bb84e509f2167c4a2845d15c61c14342827117c611ec06440fd84ea2982064c0fd019105de48e8927121205dc4dd4ad18a4a159e40c85668def249c207855a87632b3c49383b1124e2474484840f07e50ec615682af17fd077623c81dd07610d9649186f710fe0d92567cacf12460d8c4934acf924e0dbc1df4ac996d6067c0cb8b7317562dfc5c48bdd17ce2e7a562cb3b169d2afe54d889295731fdc0cf8baa86cb0d944914527833e065c5d58be08093246401d83470a4e0122412c36906de209239ec2af0e79254649085f1100a254205bc919087a02da558c427084a16dc2fd49439286248a553c42713d52a7e2138ac495271b5c2fa4a8f901e1c2c3e04a8b971a2e8a544c929034a158253ec099161901ee2db807a925718ac4954a418e760aa45204a75900629be3fe855294c7298c4934a67921e21e2216c42d124d298e1548b48885b10b4154834a8adb246c487856d1859295e29481ec9063169458a89208e6f246c40986d71832276c27287390e6e148441884f1053d294e52980971231294e04c85ae8dd3246c29286d50dd107160e2877a8367246c36a852503652946292881309e9285e409879a93ff0a8c4c6851d0cfd1ba62ae881304121ba2103c6d50a4a081a4d9c6d513fd158649484790b491286376829e872f0a7c33386be867b327419e8c9e86cf2484038846701d90d962b089b31029088e250891a8137026c493836506ce29f204dc09b1236025c48c4221924a14c42c9865d072d026e50b873b0446088404c8919012e026c5288a170552249a528c81707462b2c21386b71486163449287110f35290e2728b1a947b109c1fc4a09880a282251dc109073103ae075806d016128d61a3803b119d285e111822113ed282e47c88ef089d27de5648926879f109c3e243c985522bca1e3c3c707920f3c4c049f38e2a31124e7c91b0dae15244ed49bf970e203c3b849bd91f223ac47d89288bb71f144e785da879b1a8c1e681e3054516d62da8bcc90eb1a245b845dd85521772242cd07118212122e7c9bd0b9d1fe639b850e8fb306742f887eb054519ee3fc891c83fb19ec0fe86728bfb249c202887489ab182426a85fc8f971c243ec87ca911b136430484b28a63223429849b18a3a1f543e649ab97061b544a64809924e20242ed49a3924a23d4388883a8abb246c29288130daa15242ae492b8c46268c0c547ed8da21fb44954993853e1c2c42049918b2e1b4c4c6869692f7104421383f892db12ec38285be8a6b23e447785a4848714d428e88f50b3a090c0e082a3121e1c2443c423f91ea08fa042c0710109255e26b8538913b103c25b889c92a31ebc03980b285d3246411680b681a30ba417380d088d311a4498cc0d194923de28e87d511de310c55c48ed9252264c22648bd896e1c9a456c91d0b761592453c6d30be9156e493842506de0fe21b9c92706e6176a278c4e5116a13c2019c2af0065144e28285130ab5069e0d381a91011227609a8a088f332a1c3cc4893946a2a9c48e485b92321e74575425992462cb44be8258908b30a449447b18f620a041694611830205fc50886111235117e1548b848807100c5a2838d073a2c8458f896d168d110e22182c6844f054422f40d781ae24820cdc2270335125e52b84968ba3295c2e8434f869e24a2421c18d18dd20c657d891a8abf157c49346bf90521afa0e6c6c10399)) (q (ReplayFast.packedGroup 6 0xe7c49344fb855213ea11fc23f1249136e3ee8926885f10bc49444ad8c6215fa24bc9b5124d03f60b580fc88b70d6c504415f8c7e18f40af444b917a249a222c7d91241110e5c38992886718dc4c8442b892e110a113c16b044d078609c81e0883f317c49343b1884a2a7a1c1c3b112510dae0c6896c86cb14c449243598a3a14fa15ec44b12510926008836a8453147c31f885083bf204c43e41758c6625d20b6c16d02662c4a0b6c91d07e230cc4d7816d101e00ec3978a2f162a1a44490416d8266077c1f88c330e5e02640998909120e24a440b8359012602540ba8a8702d905d649389290d52205c5d58249124a0af41c68adb16f22cd434487f702ea08a45744359902e249c1f88c330e5e02640998909120e24a4555838102da2aac1c086db071a205c5d5892915b62de459a86890fee05d45748b15124225144928711142d077e556838106b2203c0ef43598db60e345d58b7f10ce2cd43fb8afb13c5077e55683810db60e3449389071252246c04a80930d5228440998bab12120fc4619835915b62de459a86890fee2c8c0ba883103be29f4490895b13aa2c7c55f4359955a0e0436d86ef15362b3a15eca870db509263888a1682db1b6c4938add06b21f2436b84c5163e04d45d486f70f262492099ca5302662c7c1ce838d123a05b43e48adb0d720d940998b1f073a0e3448e816d0f922b6c49386b71212241c49483f118662ab440b8a870dca2c8c5ba8489176a2ae45488249057a25dc492436587021b945918bb50bae2a6c48e8b1f073a1f241c086e516ea1fc45998445142216ba15ec92909b611e44184249925222d4492836f045311e4418416d924e04cc58f839d071a1ad4484890712520fc4619814702da246c555838106b20d94393840506c6177415782ad0ab60e8c1ab8925084e107c2158817057a20c447c89ab0492116c112822901ea2afa1b2c13302da246c48e86ad0d6e1ae41f88c331246162c2b285b2857b2b6c5918b75176a16f4548416d924e241c08c892882b31a8c4f94133826608bc01d86b50d6e1acc484890712520fc46198927027a05641b28159124e04f40998b3308061adc35c8909120e24a41f88c330e760abc15482bd055a20d40b68193142222941c1822f0076031405a438390ce2ab41c086db0f922de43b08489070610ca1b2c92d071227ac297892506d20d8c213836512460b343a688a512360d843f784ad0e651d3612189248e6725641cb41939486246a0b6c927084e22d456683a282b300ec4938c57124604f41178a6d038e242448383f11866056415e80b282b324a44f58a25058a022c49041339212241c49481590266249c3938363055e0ab41d1883502da27020acc15907e230cc483892902661bdc4928193144a24820acc927026608bc01d890712520fc461986e714da28b40e3816d02b20af45a445658e9e1d342b245378e661afa274c82709d11206431848089f31fdc59a44818f322cd21f8c4f916420e741c6875310e221cc27c87530a6e21c449383f1150e2b721f8c91d175604f411787db16420e741c68b7916462ba43b08a8715360fc42408b3314a62ce2439cb6b16ee134c5438adc8fb7249c5d58493120e24a23a9c4f916420e741c68adb150e2b7227cc4f9071a2a1c36d44f980161d4c57e8b1710e21f6c57e8b17124e21c427c85bd120e24a23edcb7f13c621cc493475396ee218c29b887109a627d45d589270fb62aac3a98a870db527d648389288fb7249c3ed8b7f171a2e8c43689f507021b6c37787531236304c54d81408fb716f43ed4b0f87021b6a439c873161e04644838928961f1ae42d748738f922a1c36d45bd828e08b42498a530b7913e62db890712522c3c58c80cb124a24a4249836f09ca1b4c27c8929092608b44398a870dc913e655589cf070219bc37284f916352c663ed8b22961f246c5568b0f114a0e045bc86e516311f6e3e48b0f0fb61b6a591cb7916312c6e09e840f07f12c665ba8212962f2bf456d8867045a241c494892709262c3c555838114a61b6c59c87c8961f046445287c9163e0e7257ecb1316d52bee5898adc95d32dfc3448a8a81bb037403680bc8ea7046459987c9167624743a988a516fe2e32571c52511ea2c3a56fc27b0eb92b6e0058b7910c5278e5bc8b8d13c52b3e48d8aad14220502433cb7f0016219c431868916d62dda2e7c5cf123913c62e086d709e1267e4cf891c873f248c1ad8719073e0e4a3eec40f0fb92ace45a8ab28ef714ac49a88ab0ef506f652381bd09652b262db85c512c224720ffc1c503fd299645a8b0907a20a8a2bbc07108ce0db60d08a64842b0db452f4105802a00345ff8214806b15dc11b8105054212d401a40898112073a549c75515b527f645a815e92bb24a4255895c8ba71cec3fd44f792f20fec49c842703810e3e409866884f324744fd85b70d8227f415184cd09ee174c0518411071d01ee0be81730da6167403d4125923a09e4207812493b7152454949a9807a00ec2b24945928a24a24a9c52510261f02498c9af0d751d2663e875512610b1648c803b058a02ca36ac91b09be1b5c11141c5838a1dc2357c72f135114fe28586850faa14fa2dac62f0daa2442270cb45168e203430d84e08483090440e457f853e15fc2da4453924e124c357443188ce24241b784528523124c1484351903a) (ReplayFast.packedGroup 6 0x33bc3f88641032e2bc45bf823b153603241db8b7b18761b6c138892304fe0a042ce891d16261b4c1a488f509762edc0fe844511ce0a6c39641fd83fa25443d9837707fe0faa138c51f003621b459683d916e233fc3a086f70482227c6408c9704e2139433c891a8363113c47c84bb0db106be491840506c61b4c48484f70e32109c546859d0bfe26bc481890708c60b4c57f810d07260b5c1cf8127022206bc34a831515e221120d7c30d035e06c45e780cb12350c36231844f108a23e4095830d16020c4458183e311120f7a33ccaad0cf10ffe1ff88e28e1f248c1d380250056248451c891880a3118c02843a7935e1c3c48c814f027e05242e282a5004a00a424283a707151c3e5868920874f0d1c3698923074d18162698b1316d513ee3d68c3e876f1fc45fa87dc874f241c4d7890906c624742c08c8715e21aec2d28aa111f21c3c2ce89af120a240c407860503ea2acc1f086d904621ffc15187df0aa50e2e6578d1f071631f40a78bab027e2c7c1ce891d02921f242d987f1166603245fa82130fee002c43184890fba0a5c2d4802b004a24844838d491a02249424280290b8a32344078919124628e43c1846117562c7c1ce891d0f9216cc3f88b3301922fd410987f70a7a0d8c67783a71232248c51c872f155e1b6c6238c3d0f36101427d86d709ca24241678900874f30fc64a88b3155222fc1db8d171a0e29e45638ca71232248c51c8363123a327464f87e10fce27ec20286950fb20e9a3eec7f11756129458947db83ee270a3ecc0a3133d0e2e484813f0292053c4838485004a00ac2e28c37163e24744918925108e2eac1ce87c90b661fc459980c917ea30cc623880f1246101445d8c8d0f3e002c48c8a3918f63524492853d1a020d8c6778caf0c0a027c58e8a7b08c609645228d1f071512965b584d4890f11d42388932890b241c494428f923a228c55b89fb051e0a8a138c75504e232a4252848709091c3638681c48f87223416044a780e2129a24bc9270026003c09c84968f572ba45b584d28c6730ec3194167846e042c203813502cd1e6e5d5891d0fe22c7c1658b12844f055c0a88915044d1e662db86048f2706b452646798cf2105a3c4c8190f351d2661e874088b70abc0a4845a88db101c236427195261d220acc91b09ca05641384761923a04d4207890c8ea7343c44b8d108a1b14443e48b2086bf248c14e835f020614323a6cb330e991cc661f86f71722313a100c29d0e620802394c2ed15bd1afe213896a844b04f411582248d5f0d6c21182a90f5502ee48c822d01751966491858b11b622844a146538146162c49184611701193e38287c28c33248c1ad839286cb249441d836516b514462888b4f16a225bc06441cb8a4a193a0e1c1c3039602ca083c1070ca9183e23788cd089917d640781fe8bb727a43f7451b88e611dc51544d5983e270c2eb84c383ee0e5221dcb4f14460e021b8cb7b144615fa146c371051a2862041c515010629b217fc51b05fd06660cc885f10b210ec60e89148877194c29143af924223743d74323924e1094394419983320aa449341998332248448489270846194c415882906d21f1448e80470a4627f20ccc60f104e24241b485a5075e194c4948523122a0a94493842310c22164414846712b627540cc88331072247449382a907461ca42ed8079039a1b4c21d88ac8333209c484892908ce0da42d283af0ca6148c48a82a512b6249c4ea891d002e004c28e842310c2217441588591052275c15483a30e521bf42ed845300f213540cc81cd0da60a8c4aa85550bea17fc48289030cb2182c19184c30f96154a307c653104e24a42918915054a0a9c5ff44cb8fa6183c30c4199923a132c0cc872080d701ac48e41df83be2452339c92909262a22191c3230fc61f7c151443188f2065c218465390ba0de2327c8190f8118460648b7a89f31e244c6442d901e1aba1cacb7f16f50b16162892687231b4c33942c5881e2e6a108c73b0552203c0e24193916a1c443be416d872a25f41c8413396de084447e408d923615240c9405b885a2ccc3b08b21073a2cec02d80c916a1016e3b08b21073a2424483892902da249c1548133085a2ccc3a989bb124a103c00589af07e230cc5d584f90b7a18bc369859d10c62cd43fb8213058a0b343c9836906f60d8c1be805b0b8a252435f808d155631045fa89dd13ca05e202dc41d0c9e194c3248a9b00b6032443f8bf5177618442b28ae315591e4e4948197124e103c49c83f30d9e107409f86530ca2256c42442c582661d4c5d582370ec22c841ce84f9120e24a40cb892702da0fc461989091246092420f8363126e21144cb8065009e0b1235fc2bb0cce1afc49d476182662c4a3a9c91d162510b60b68909026610b448e8b1287030e045a78b5112de31023a6cb0f16762d443e48b2118811cce48e8b1f0fe23182246c56517ea1fc45904481891a120227cc5830b66218c57484f882832c3c0a046f798d22d92377cc6916cd1b966348890852f28cc14b46db94663152348ca0d052d18ce5068c548bbb2e8459b45d797422f72201c40316ed16f62018b788017100c005438d871a2dda2d9c38d16f1160e1c6800a8adf224c2b7457f9126160a2b2c89316e9144654385108a7f2a1c36d438187021442298c411084e0fea297cab51249147e3f680b4873f))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5a433c7f709021e5a431c927124627dc0058b5690bb2e1c42e4631901e26e42fa82a30e1618c4342482f88ce23b203ec30b00f906766888bd9105e06722e8c5d1053d0ac61b782b08aa7154c2fd4861811624dc1d1485f924e103c49b872c90bb143c14f4859829a27da3d8c7b10f5d186e5f18c62804b343c68889ef004905060a0850c8a33146430d82a28c0722bc30142b185520ac2419c91b0dae1adc46844a5894a061418345d18b2e17822d5c92911d6209c46585aa8b6714fc28885b30aca084c3fb82d7187e20cc2e8469d8aca2e22274c929119a13a2234ca550d3a11a2341c62f0d0616544d9485592c62b2420e46858a3a1a1433b485191ea167436989fe909f22d438889d10b260da4539865c88af115c23982bc90170c1467644698eaa11a23accc250eb11ed65298b388adf242c4fe422b8456294c405418b947e062a176c67d082d0166491810b08c60164176899689ab0a7c55085970d2d0c1e5b58b1f0a222dcc48e856f060e270c51f8b6b09aa270c0c5c68b0315107e484841e85db21dc49181090f6a05b216dc405055209ec17682da9093132c2fd461b8c362fa22acc55912511e2e5b58bd5004600643808b5d0f15184659986108f172a6420b457d96d614345b98b33123a2c84064878a8a87246c2be854302ed20e61df86d30332242c0af82429067008c00d8be29063027c4d645a1988e1fdc5a685a1187e270c3028a448987083c26185dc905320640ac4611923a2c7c3f88610848309046404717916a1c5a1b9c14d06e51de667a877887d71e2c41483eb143615ba416cba5123520ae3bb88c30d1a3402182c53d060920a63ed878a89072954241805317e61d423f6cb870be91f962ce88b509ca1b7c29647df951e0a7a3d2c4dd18911e2e5bf8b8913861e2c26a450d8a7e14321a1c03b06850bce1798b6c8e0b246c5568a110add1bae38286ea8c47188c62747a390263012123c8f5048d1b165148aa50d891b2e1dd82a2899f1f7c2884387926a133c474838689f313e44ce466d941e2cfa276c76b0f81051e0a3820087ff118425588ec848f1c4440789b081ab0354483892881ab035427688d31245082e63d8bea81ab249c2768923080a03541ff880f06c624242a286691212011c47a862f0e22203c2f287d30f4a1e8c10585f5115628f426086cb048d19ae335866d0f810ffe3f2862f124a26bc48486d307fd1f964838928882b118425e41079246105408347e39212258206ac9070fc6249c49480d512121e2410089248f131c443c447e3923624a42768923124e0d8c49087e3080a09fc0218a5f09551f8e276815b12451f7e5118ac48fbb32440bd8bea82830e0451181408fb3230c3bb853d19fd1d6e679875a8f2f311c4428c650d211e1e4168d14893f127c4604779893e34223bbca7911811d6e53c8d088eb3325c6544753992a22a23a5cc951951160e2c188628e83352446344199a921062398cd4910a9179e483892880570da401543ef87de0a7a06dc17301b50c36427830c818f031c4944283884e0a0a265c7cf0995129e2f3892684171b04105446d88da248a245c4a7124103f60b480fc847b122c11e4215842a248a0b6c16d12450a3614689248e5b28c449346af8d5e249a2b7c5650add07860d081e086d705f41b5470f8b8a25221a0c3410d25159628885648c3f21a4435861e8c4b327464f864d0fca18920a0c141169d1bde2d4889e804b287c01246eb90321de206dc18101b50936317824c871f20041c74695807a0b4a276c90909d90d5648d854906a918ae13f873c8c4f0d2405946238ba230ea2a8c6270ea60eec2a840d381a608022adca9b07711036484855a847b103411e44a98f0e1dda1edcb7f07b507e60fc84a88317188c315818a8cf3189c3a989348cab248c23186790ca91a4e6238aaf0b41090661e8c4f0481096623182588cf3248c2318b2c8c0b2e5c3498b948047008c010870082f705cc0bd89f8803706040c689f88033006400d87008b4330fc63282d689db13b448389288af70ab463f418b94e2062a28bc921034212ac447450589be2f6a22cc5170a0a11622a8cd0f1a22189c51b88970ad11466342851881d703ac48c451f86de2272280c17f02e6193227dc4bb0df22542276c3bf124e080409a891d028e2c4a108c7110421121601d834704fe28d44c18b92888b23d42918378841705ec0c6820a887731743cb87590eb62f121ffc927122608021fbcad9053d0fae60f87da87c70d4464043df967610ea1ecc8f5129909364e586968437086c12643a789da19ba1cfc92311ba1bc44db438b8d12083a1c2cc7d187d0dde40e86ee804b2914012427192420d1c033827086832abc27d432f993a0d0464f42d798760b5a188cbf5183d0c36426850085af1b6c3984201924e0dbc2a84033924609fc01982008537168468f86ea85070a0c4ca83f684e3248413f8461065d07f648e89191192236414e405580aa2a720d8c4b7058906be48e829d126e0e12015c36306de15ec49140258d121d2a005c70f029e04fc0a483a70716121401480250056004400685c5123a2c7c1ce87c90da6248c231840506c62ccc4848907120626bc38c8d1f09ee109c546833f035e06c448e8b1f073a16cc302800b10c62eac3fb848918661a44491827f18f616a413d821f1a922c4c5b586d308c6) (q (ReplayFast.packedGroup 6 0x27ec0de40af80ea24a40c1892709260dbc04d858b0d8203542db892111ba1b4c06d8799030e086421383a3027a0dac15189fb015e0f842cb866f0ce21f7a10cc7990b6e248404f836b0545060e04d80d5124a060a04dc9231252249c1b1849300ea035436982191252249c2498075013615644924219923a22945018963027a246c39d854909ca205c3d088c10d6e2af204dc0d50b6e1b4c03a8921116a2a3419f81c109ce176c25d88f50456246c58087090496206c10c407580ea24743608921013623742c580db0b6e24a4493849306b20dbc5298255075e0aa437e85f300d607644d4821708fd0ebe529892712520d641b7849300ea247404d858b0d8203542db880f075e027c0ec8609084e14c44bd857b148e1cec10b8a4d007a19a40328626875f248403a809b06b2035412a83af030e24a44938493123a1b0446e858b01b603542db86d306d60a8c4fd84dd03b202bc25c8837095a1cec42543af99da30dc619891d0d8223742c580db13f2016c6238885101e24a4493849306de0ebc493892111ba16dc369862f0332060c12183e710a623821d7cd010f3e294c3448b7f16662c7c1ce87c90b7a2a2c3f886d318f632bc25d8a3705461be454d85f1075e03241a4807310420e2c5a68c3f0dee12546038beb13e2309c2e6854909ca149411680b688ff13ec4fd435980ea247404d80d5124a060c2ce86c1124223742c580db0b6e1b4c2b7893f116a1d2c53283e102ca079c3b485550cd21be430583af0fd613020c1c6c10b6e1c1a04dc82d1252249c249892306c610140c18921101e01d448e809b06b2109c45d83a30e76085c33483490c4211fa1acc80f030e03543cc85b70da62c2425d8b1d135a16fc21988e911e61c2c5c3829f0cd2138c40187fd0aa5060e06a8075123a16dc3698921124a22d40e08a8d06d608aa03ac075124d039632383fe80eb127409e840f1252124c49080d50306127409e840f1252124c01d822f1242035404b8255077e0dbc158872d07f21cec213880f0cd20d2405a807501ca0d6435b8abd09ba12ec15186f9075d060e0c1892506de0ac439683f90e76109c046c6b70119060e48d8a1d11ba24a424980d50da618bc2a1859d059a2444154896315ea2a9c1b489d9053e1bc446a85190b6e060c3f74519881e00ec11780d514921b9c051837f0a311c1e4d7892111ba1b4c45a856f0382059456c81e710860a8c383826904d61fcc3fa8538893b20b44908923013600ec117892906c6124c501873b15ea203c334834900ea02d409e840f07f2109c06a825501ca0d6435b8abd09ba1272416c91b0a9216ba2b5c80f135909862b5838683d320b40f4826088ff2bb432a4025804a11fa42cc9290926248c42c886290bb24a42498405044218ac2d1873b06120c2c5b145018e6221ac6078a550a02120a172c2a91252101413f82e51685173648d8aad142217323d1c73110d606543468d0113cd176e47a86df10261e8c2ed47dd813e2c023c9c2a510de139c296859710b90f3648d84e5102e1cec52087750e0e0f32110c673124a22d449481a5092610141b1827f0b4a23e438882208edf0d5c3c9802c8c1b18342ff474b8ede24fa10fcc7b05ae27c463d8921138a1d2c3ee821e887f10fc48e467392520dbc339469d8d3a286c41048579236204c15d82ab14ae0e5a050c8570141230648d8817173922f64948467033e23b22b7c2cd0add1ba652886e882f307040bc47578eae14b2266c459072d077e1b081de887f133421f4809835a06ac10e8808916705cc0c0822a915b1b7c50040e981d20242448c691112121d643a88328beb1d34599891d163e1fc4620882086bb1e7c603422186c611841ae82210be922460a182d7112122a61bf8a7291430d8c4fb46e5988e2abc372489f97d622245b8489d90d6065440589e682ff31ec1208c9102fd225e689880b0f0d22564e189170729140e5508503053d15e65a681430af1224e3b787690ff522464e284948af315e424a488f971621aa0bbca1d02ee032a2a1c6d3116a150a405c80b19dd133e26785bc87bf0f7c2de47db942224622ebc0c907290a165228284872b0c443ed83950bad2226011801916b905fe63d817e82b3246c40c815881a314a406843ed901e0fb2372cc470dca213c63289f08eab311c5f8875486bb0d742b048338e920f8a2b2c79f0ac91c3638682a282ff20cc0bf84828483311c120483398f6248452a8c510907311c24147c78a7a33fc4f347218e4226841e846158c2a132a3aac37718ca0d4233fc7c718ca207223fc75508fd16464c682a30b2219fa24acac70b4e22fc3a08833092921f64f3819490ef344c3a248738622130a2e8caa10ba120ce5c5886b0e610fae5b583eb060d1ae635c88328f4705f40c687a2899f14fc267850c87bf1d3458783de8833346420c41959a3206523a2cd190e8921c668b841890d7345c0ca485199ea341236dcc3d0db51d0668f874088cb347c232475398ce1d4a2d4c5a90ea5213e63388948dcb1b9444a45658dca227a109c56504251bbe5fa821286a30d44377481d86a2320a3e3c81d190512363e3891887d712341f547b1909e2492115c62f10a106460c8822a894b123425243ff938e1ec216dc3ff1251010616d80408563124c158468391ea1a0a1b9c373124d0dc61b88526891b050424648698912) (ReplayFast.packedGroup 6 0x1c6c3758590810724a41b78493043a05a429d81568093169429a847b0d0a1a1c4e583bb0526193c2c84045923a08bc01d892d027a0abc1568835150216ba013c929124e023403a892500920aa404182cd017a036c49480bd034a249403a808d124e01241548083059a294c24983470b6e1b0432980451026032c013836906c6037407e830b0556215c068852911f2213437a860f107a178c470828108be291a07ec42712520dec1b18369011a204c06a85b70dae223403a86530d820b3424985490d522934152886f118a139c1e5830d0dea1a8c40a852109420a8a06ec929124e009c1b18369008a01d4046892500920aa404180bd034a294c06e808d01aa16dc49287211026241436b888d125201d432982cd0a920a9443784e70966088c37a86a3031e182c290890f05460a7c384826f0dda1efc32c88b9052a1caa06ec6a9055614a44e740db923a22940654027925201d404689250092249c1548083059a02f40d280450196152436b85b71026194c3608a5309260d1c2d2847708e6009c35f8a050a62102c2008217135201ac2f18b3d0169009e04680d5124a249c4948493009201d41548083008a02f40d28a7301b6204c2db89250dae22341548549054a21bc01384e7140a1bd435187210a42243c151891515ed036e06d814d12b9036e04680d50b6e2494022892900ea012449382a9010602f40d2849314e6169423984770ca61b041a3862d07461bec20584011352204c2db8a53124a1b5c2a484e50e22056417182e7167a304417484c703be0bdc18f82d881a30aec155852903da13ba065ca53124e124c117803b15ea298c068803b10260aa4152886f09ce0b8437a80cb03a5034625786a8819714841cb4045817a01d44938049008a03b205ec08d182e2492041c0db182d0126492892701aa023436b854900ea24a4272881714a622d405e80490b6e249406a88b5011a139407e84f1102e1b5c2a48c1907da1c445c38b4b0ee6144c2f7826d03c9012648e822f00762294207813d01061b9c35186130b620f3402440bd81aa22d40468a5309ca1b5c03a83470b6a150c06587e50b3a293c48e85f90a2a08bc01d80dd0869023603a891b011a0344057c929054e025c1a38927015e124c1b782b10552108c3b783c907ce24742f9845318fe169420584010d82194c10b8067135211d423880bc81a3023448d809700ea0d1c49480d5124e124c339836f0c5e1b4c06882bb00ce06b415585a50a5223e44078391151e1a142cb893b170e0a7c4aa8abb1782109c01e83a3042e02ca068c075011a249c494836f0926058406884270a760dcc0a7821d095620ba068c0d5011a01d449386730c5e1b4c057892909260dbc0b08af3037a340464681ab1252249c1b7849301a227da0d5cced00b62ab4496891d16660f7c5748b7f0bea0e2c3cb8a01188e32bc04f864d02ae05a429a86850ad610b44fc8a3718fa30cc2bc41699252249c249836f035608741ab84ab074623fc1d4835282af203c06a86d3054a21bc3c984e702ae05a42a685230bf60fdc4fd82650ae106f645a81838332090a05ec981017905860468075124e19cc06a892906de124c39d8985055e0ab425b8a4d06ae0e8c29a84270cf618bc342880f04aa1b4c2db8b09157618c2057c929124e0dbc249892304fe11842028b3101a227dc1d180af06162ec2068c9290926053c0a6821d05b502be494892706de124c15782ad149a0d5c1d1839b0b49023649489270926249405781a500ea246c198808d008a1aa453982a90496025c0b0830906f203442294161861e249a076c92906621aa40d284930522005c4ad4045808a21ba06dc9271252248c1b18858815f023403a83bf124a19d428e88f50b3a249c1548929124609fc230896305ca0d8c202863504f2222c5b7408d924a02342e082cd0b3201d4494892301aa249445a8927015e0d8c202825511662dbc47a87110da607041b2408d81aa246c03a8929124e023404d833100e2119c148830901d902be493885d0e5e088204dc80f124a22d412a8bb70cea16744d18b8713fa14745ac870c811b24a449380d5124a22d403a880f186e023449280750f4e23d436c408d8cd21ab44d786b30d6a1adc5c38bb702ca079c57788a510ba24744918b0907a2036c46e84bb0f6d01d6494807501aa249c24980af123a2294207813d01360dbc1f3892d07461cec213808c8137249445a892501aa249c03a8929015e2474452891b0dae1524207803b027a08bc0b080a30dce248404d88dd03060da41bd837d06fe02740de8a6310262744625828112a21f543dc86b883872df42fd83dd177d06f648d85490e6d060e48d86d70a92249c2498af507120f342728612815f248404d8929124e124c03a81a50b6e1b042c580af0552294c0de842714c60cfc1b784790dfa17cc22783cb03b226a410b84bb0306142c0e1433f837a22d449242198b6e1b5c44682cd121e27ec1cf8505096506f649080af14a6249c154809b0b161b042db8929092601d40d281bd06de11e415886fd0be6113c1e581d91352085c25d81830a16070e60d81c2837b249404d80af01aa248403a82cd12162554359880f0b6e0f4458484bb074e1b642aa852d0bfe239447888930c1612fa0c1ca530b161b042db892111ba2bd437e806b03b226a423f4179924a16740bc40db8546))) (q (ReplayFast.packedGroup 6 0x103c08389211212241c48189050e5a24a42e2813906de24c41f487190d7a109c50a8281011a20141a680d1004e249c4928b13123a103c484872d0b8a18bc36989310ca2055a068c92304ee11443ce86e3024a0ecc3d9408d924a249c0138b13123a103c483892906de1c64210890901a218bc39685c507d21b4c49881390076246c3bf807302ae248c572879d0dba1b4431080e101c602320abc02b004e035448d8927124a2c4c48e840f12121cb42e281071242241c494836f0e32285414084270da618bc49886bd120a240c46e87af024b1b4c12a8a950975041e493802716262474207803b1212241c396818f027e024c083836f1251041e4938b13123a103c57986cf07d212c207ec29b007100ae0158926805b002c01640f3971603ae435806b8e6200e648484368057241c484802b12520d8c23189728057242401c806b0056248c2d580eb123a0aa44dd83be81d7009c58940398072241c494836308c6151a058c5c3157500e60758909005601ac491890b004e308416688dd120e24a445a803907da1c444078b13053e0aec284816508b202c439d82ad055e084429c88df0d52243c13484470b962ca2058c40f1246237405888050d3e0fec1bd84da81d7009c48e8b1281631c44207803b1246237445a894f05aa0ffc1408b110f7e12ec2c988d503321972035c06b124d023621c810680d72494483892908f20dbc48483528073249c01c82a900d60494242803b03a6248c17a82cd02ae246c0588639011902c6092803b02ae246c0138189068e00ac01c82a914c20ca436b8931047602c4193806b120e24a42a38905120624242a486f3047a204c07581a901fa113423b80f2831300e409282a90076074c484840f0b8a0b8c1fa415780720aa4092803b03a60bc4177802b14c20ca4190832704ea0d1c159890712520cc411e88df15a603f42478343130207ec1228235031104960358039055200ac01380d5123a1b044838929024a246c4ed89090c82168c4098156824b241c4848929066200e41548347024a0dec1be86a90f3a00c401683e5033a0b52092c9071252119c2a3406b920e24a421889248073249c06a806b017a00ac03589071212168c49188dd125200e4207803b066204941b4837d0d5212dc39e81d305020c9c46a8197116a0af447c86d9101e1c442b941259212241c01c806b0056151c1938a610e76203c0d9406b924e249401c802b120e2424168892906de25cc17e8327096e298201cc027123a2c4a015c9271212069401c891b0056247415489210076074c17a806b090a248c16681250c720232092c92100560aa40d2891d0076074c20781250b8a0b8c1fa4125924200ac0d2891d055200ec0e980270072246c36b806b120e24a40928903120a204c2a482f5090a248c166893101d60aec04640f3923a0aa401d81d305e203cc2ae40eb8476035448d86d7123a0aa401d81d305ea298413a8281090a248c2078347126e136c0f7854b084e0b3c07581c30ada158c384872b0f7e2092092c02b0552248401d81d305c61f1201cc92100560aa40d2891d14c209d401d81d3068e241c494823d00720cc4159893711be03f40d5848f068608d4092806d139106ae13a8929123a0acc46f80fd06621aa449b82f105de08f401d82a9050e2b4c2148a85063a0c940d54189881e1a840fc8188834b009c589419d85e224a41a38575024201c423b84730a362604642406b9242241c4948431124900ae493819d01aa242449089070b46248c1668929135e22d4388880f017a0cc4035873b170e11640158027162500ae48e803b035a29840e984e704ea2c445e482c50b9600aa035c9071252248406a819d017a0cc41f689090b46248c4078711116a0d1c3b884e7036606b448e806b1696141c245406b901e009c06a819d0e2214e44848921120e168c49189af0ff60a2c45a8771125202f4198890512061bcc36685ed0b1e2ca403582ad055e1aa447d406b901e1c4401388b50ee21bcc2ef858b0d8216dc490834700d6203c3888027116a1dc437985ed059a07144948281034a1164015835280d7298403541b38e22168c4918929116a0ab415786a911be10bc4de87b103fd06b601d8a6104ea24dc16281bb0d5101ae03585d908121a520d5c1fb046a04920d2c3ed122a110a0cec921124a241c4b3418f94c209d442f418d97e21eb45f5416985720e4a0b0c91b0a9206ca0acc4e508b9012627280491615032e4b189230196246a0abc91d0b6e1b5c44689230b161b045e9815713da22a41514157831a1d94390821906d214c20a7c5b70dae1f0a080c91b0dae20a207ec45712510376450892681b700c416e40d1924e100420d83fa817b246c2a48736804f241c01340af8ad21b2a046c81309ca22d43888b870ef9020e27c898c807b00f456a4075924609fc20780670656040425b40498dbe19c4296404596561a9c0ce4027811a1b5c2a480751252249c24980270ce60dbc3178045015e108c40482550a4a169429a86e908f501164938075004e24a4249808d0a92294c022808d01aa15244938075004e19cc31789051206139436b85b7125e205c494836f09261494568804901aa01d404686d7124e009c31785b7115a139449785491206241456880830ce61494272892906de124c39d82af055a0d5c2d2853508f61a1434389cb0776) (q (ReplayFast.packedGroup 6 0x27145638d0101062e2c68780ea8037242400d4033924a340429e8156803700ac4938075004e0354589891d013600cc63d801b02ee2494491853d19de016a04dc02b00ea009c06a8b13124e006c0bb892506de049463d88170c5e241448184e50a921b4c29288410b5e10f42a8805b19da205c0138549124e2474207803b0056035413380d10b8a04e439d80d912621e7451786dc80b7006c01380d50a92210403a879f16262c84599892702ee249406484cf0a1a18bc4828903120e24746578d01188e016c6198bab191a0dac0128143155222fc3a080390e6221ac5c58ac7138a026c37787f7169a03cc61f88f908f205ec1038b0a81e7009c06a8b1302ee24941b789051206241c2a48c4718662d343498c3f00fe316c62e8791089e1e541c386bd083a1714617409b968a2d1c5dd86170c3a0982012cc470f2e22143fb802317c61bba00dc0750f3e203c013818701aa2ccc5898b21155a31041ef874d12362844493891d081e1b4c317802b188e016c6198bab191a0dac00d856f116a23d4123892319de00cc1bc8bbb120e0d8c63d86ef195e1fdc54d8691169a16cc0a189c515522b1c0128927042213da012c99b13120f643bb855901e5006e64680750f3e009c06a8b33155a0f7c48d8a1116262c8448e802b188e249c02d8c33175624946808caf1536084c3fb8691169a026c6238c33004e2eac06a8b1316422ab448d8a1116660f7c493802b00ea24941b78a9b04261fdc5a6805b0d2224746578d010f3e31043a68689120e049463d81430b66271456385a7004a0c1445f874100721cc44358c0f14aa32442ac8b7f00361a745fd4025805601d401380d51626249c492836f024a241c5d58b21155a246c5088b3307be2a6c10987f7195e1e7c3448ced004a01d4491890719da1e7c54d802b004e0354589891d195e34045998aad07be246c5088b21188e249c02d8c331756084c3fb8691169a056409f8139095631ec0a185b31552041a0acc0271626249423c802b123a249c1b7840f07e6036415788df185e113a012cb7f04aa31ec619802700b61a4406a8b33155a31043a6891b1422311c5d5869d13861b94554821f158e009204dc92319de14f4483803318f6050c2d9809a81e71d0467f80f280670c54185831b061200ca092c91d124e0c64185830910c1041e4e28ac7171620ac3a080390e6221ac68784e10c46020a075c82b01d5039649383a307ea0abc35440259866340401380d516662eac5c5882b0e8200e4398886b09c2173443a802481c329540b2409b938a0562046cab1130d00966808c4718662e2c461874100721cc443580250329020e6808925138a2b1c5c588c30e8200e4398886b032a34444f789e707aa0a1203ac927004e00ac490830b13160d1c1848b13123a00cc1df836f126e103c01d8909120e0fcc157810680cf30cc1f1875919222b1c2d388bf0e82140401c402b851202340158067182e246a036c92706fa1b3a033c02b004e02342ce8083124e0aa4589891d081e00ec369862f00da24244d780750106009c589891d1212263c4d789270552023403682b30b3a103c16680670b8a170c57989410e1e0fd43548a1505760a0412e83ee80cf0234041802701aa00ac589891d0da6249c154806d081e00ec317893100ce1af404d4075924601d41b1885509ee039204dc6c30b3a1b4c31789050d2e0394323864503821ea41ff406d8106009c589891d124212144918909131e0efa033c0271626247404186d30c5e24c41f4854100da019c0f7408d811a241c494408d810624940138b13123a24244c74083921200ac04d808d024a0a24491892706c622d40418af30e760382041c02b004e0354046862f116a1b4c0e089310d8605d439d808282eb009c01580d50da60234317812505122c4c48e809b0a8601d449888b50382248c493803b080a1674072401b96fe2fac1f180230036186a072c3d90d2e12ec32280e4810722d42ce86d30c5e1a5c482808280eb248c4938363004e2c4c48e803b080a0d1c467827f08c201d45b782ad05b20bec0198111096a024c4a34125804e2c4c48e803b0136248c4938921068e233c1568125120e24a204dc0d5011a026c222856e8137248404680d5124e00ac04d41658b4e303c24f80ea813713a416688b50b3a1b4c31783d901360fb44078bb70e2223d40cc829f170e071438189fe82b32aa45638157917e2e2c075c74101d504964908347124609c42308032811b023448d8525139d0236046873b135e04941a48ad6824b249c492808d120e24a41b7890900561cec09281570b8a0e8c21380e082af023449380271626247401d83e90efe0ab40ab8139126e1e7446c4157804e2c4c49381c714d903864828903135e1b4c317880f02ea24ec38587f9038a17a407041259242009c58982eb1239041e46480c681fb203c33440e388ca03f2070c0830d2d0236492808d0a92038408385ae81c3249c01380d500562c4c48e840f09ca1b4c3178921143a0344491835b1212241c48189050e3222ec49c8929142a17ec37f893105022e1c35e877502b20a6428589690fd21c7c3d740d19242287458984e5124e1b4c31788dd1212241c48189050e5a24a42e2836f12621c6435e84270bf61bfc5c3877502b20a6450a850b0fd21612046c91b124e249401380d500561b4c3178b13123a) (ReplayFast.packedGroup 6 0x224407e842b0ebe0124556412d8b6e255448189050a061ce427180fd14de1802084c9270312009c08c802f010a24842db8493012e1b4c1b580e51a020efc1b78799186e30cc1f8879f191a31ec3f88b6b1666100c1168c47195e04b44938189004e04641df836f005e021449085b709261b4c1b580e50f3230dc61983f10f3e323463d8b6b1666100c0cf8a11195e05cc34588f70a1a15ac545897f15360424107878d19da050c5548075184e1844293813d081e2f9455683f903c2167c1d8412d93f20a8c4fd888509ba050c55883a3027a053458f84b7073a2bac5a187c9020a18445ec8ced09a617745a68c3f138a241c24a408d8b6e0a8c4fd84dd011a0f82072c24714c9021648389270312009c08c802f0b6e1b840a5819f045a30e4042807108ce025c24980e50062052a072c6a912ba1ac41a38017029a23e4096819b077e1e6409080e50d921b8c1d140e5806e0efc40780a313520574208897b0df616e430480e513720ae42b5864b05460cb41678338829701c40c48097045a0d1c059402f924e24740c48027029615dc0cf849302be00bc354890712b5057e1168071068e1dfa0a5c9270312046448e86d3027a124c490851518b205d4051814b124e247409e8175096e124c496414b924a242c45a859d02be089c4fe89550f4a052c28186b717ca284c1b48a4a831708b43da41478926051a0c4c91b09ca205c1aa418785ae30fc4448c2682d705ac0ee41838e16072a0b6c311027d042647c88f511de0e0c49240879246021c084816c830309644914179870623e43698a01106105de269886682eb2474207867a81ab035448c41658cfa26620abc7f7188e2d342d08c3f152e0c4209fcb6b041e062c261412596d62c3c1c6874d09a62ccc48e8b1f0fe2310443941078cf612da082c51112fe20845b580c901aa2cca071c8c317aa2d84071408988c60412043c0870111038e4288195112e038a070c363108901ae5c5806a81b333b44918c470d26271456389f117d6324452a875b10561d043d1803881af247411b803b1279028643587c70329006e01380d501420364589891d01ae041c00d80e11246171420f4107804e028406c862f0da6167434b864912610386369862f0b3a1a5c3408bb70cea23d4482825512060b3429b817704b6199c49d8955099208ac38483ad0f7603843e5847c81c3060c0bc40d9804e2c4c49280d7123a24244c740d7804e028400d82550da626bc06c80d708b207d42168903120a1ffc45785eb049903664d7880f0e5e0954369862f12621af4361890501b2269445781f50ffe272c49a88e90d0a19dc27e852315c20954369862f139624d426a88e90e161a144ab40d9901e1cbc12a862f085a05cc0c08685086623a429589df0a72138c38583f681af203c39786d30c5e24ec38585390e3a1a5c2f585e90a1d028649380d701b2006c31b81251236152405040d981b20d8c06b863b030e2484484813f02e9036600d812501ae036431b891b0a92028206cc909024a246c40989210036248c06b86370c7218ec320854901aa251449283970b861b540f684df03d622d438a810681af061c01380d5024a006c07081571236241c36b85490de62474203836310020aa448489bb0f8a24e409f8925084e312c49880d91206241414086bd01ae164c0b24157803603844918027024a246c36b85490de624740c38909055226ec49282cd01410386013812512361b5c2a486f3123a061c49080e106c6241c484813f92c204fc0ab40e1804e006c491892101aa04940c3891b0dae1524379891d0e5e273c29089071212038449288b502ee1c442e18b52830f006c092891b030e1cbc1c7418781aa049405e89251242241c4b3416592420f3c3e285ff02ca312a092c125124230dc00d41658502132c39a4125824a17140c3833102ca0acc35481890fc6248a0c4c80f00361cbc092801b0b82170c1988165030e0acc35481890a6e2554484890701c20e5c22c88b50e221e1448781970e2222d42d287b1165217a4083418982ca061c4928907121203820c3c01b0e5e203c33481870e221d1c29c41879212241c4928197128904960b2818712120acc19886a90249061e369801b004e0354397880f030e22d43888909120e26bc481818906c6063c320894514e607fc2c9821b0bfd063e397880f0e2214e43c088b5120a24c435e877b11ca07fc2c988870ab220ea0c4c72f101e1c4429c8781116a0fb44828923059a133427581f5164a16243a1873f0ef6235c4a14187924a241c4b34177859a0e5a0bac027123a2c4a0b2c027123a2c4a0acc341172230fa0abc49716ad049601d840f068e0aa416283fb05c629fa083c72f101e135c0c9405d891e10a402e40f38a9e1312075c3bd16dd0386211836f128a069c3e2406b90e2279c03540d9923613640df822280db21c4035c87700d500ae49382c5011e253a00dc01b120e24a200dc9090036036407584851242249c1b1802701aa00ac589803b0da618bc154898f00da2b242fe892512620fa42138c4b0b3a241407086bd0d8617fc140808f0f3a132c16289510096269c3bf83490f6503ae4848923003603644c783be81c323d448d868302c103660138b131239034627882e3170e097c07e409b85ae27c44e28beb158e32440704083963e2ccc0644075988e30cc4f8869300b7)))) (q (q (ReplayFast.packedGroup 6 0x50c5548075153606ea00fc01b032e24644928711008a2494388879f123203ec646801b032e203c58a8121186606fc657818b175602142318c730896061407088f50112019423b811706160134118814703a61f5c63d8a9b01d21fdc0a18cff124a323400d8c470f12076c48d8aad003e284418387010135021649287111232203c0c58923121619ac2f2844501be02143e787d30b7624c44588100808b24743b0823700b204d4022808481f703ec0a289230b1a0e8c2138303010b0214492418b8926062a102c7130e22220a0ffcb330f3506b6676875b10d606b20eeccff124a248c676868d03b907f627286d7096506f65638beb117e06f20fdc9f117d6324452a85c9181e026c461880b10fa06ca00dc01b0bcd07e642787530f3e0e120f9ccef12462494680853d03b907c663e8c8d0b51076658f891d0a2203240ec41ef96d62d7434d83da83db1b4c26a4035924215dc2558035053907ae2ce852e83cf270c6138bab005e2dea028c19700a107963e988e91399078648d8aad14220b1a07fc91d046e03fc53b40e987ae0f140e881f301d1077e58f851083a703545b58b1f073a0e3405584d2828f03545b58b1f073a0e34055817681030c8c22581a3034d00164908819124a249c0a389190dae26942a48005087a1492002c493022a04f448e85c5124a067c0d389231032294c48c86d7031208b42a483ab00ca293401380cd051a1d9c3b580810b3e28bc17f81d3000a1e3a084c92501a6249c1b78919081e08dc01d885f126e12dc08a810881a7034c493406d8d5201b206bc03b046e24840468071068e15dc40840ab963e1442036c007058901a648e80d708d901862c98711110219740cc8a06806b068c030809300d2119c055803480732144036803910161e1c3a241dd917e223c0d941d992fe22520dac49f10d606ca046c011002e023200dc01b123100e60da8038835b06b401c41b3836600e20eac90907f104e649389071121042609c810883a71b1448c416b8b6e1742083c985020d057e098851e810f021c48c415182a205aa065c0cb123102c6058815e805b00b448c41cb894a06ea0e3c40d0bcd017612b805c838b241c45e41c392120b0a0dfc197120e2d020c6c18d048105b625b800680f7137403d414196d605b2035c14100d506ee5998a5b07d500e60dd8038837b04fc03541bb920e1cc2070c90701c101ae483806a82f3241c0bc406d920e01b202dc90700b500ce483803281b3241c06c409b920e026a03ac90700e9019e483806681db241c07641b5920e10620d9c9070e8106b648388708357241c2ac40c7920e031a0d4c90712cd069e4838382834b241c2b0419d920e23b20cdc907069d065648381b48327241c40f418f920e256a0c4c90706a5061648384fe82eb241c227415f904e24a20aac90709a10386070892882a731740bd84bb135a266c2f2867108761d5a01ecd0f1a220f4c1ea80cb007a08ec362414d916a23d43ee414b873a0e3426987890ba905065f5813f991a1e7c5ef413792362b9a055c0ab066504b600d891881c731ec623817f181e038a091c36f1246101432a4115884e0e8a084c1e114d2167c306410191561b1a07cc3210fae1c8c38985be810b30d447a808481bf198c33287c0807b247415084b5059e00f451440d18782039c36240cb81be29aa05ec4270f89027648d8aad14220502017c02f124d023649084ab06cd00be48c87f1123a103c09e803b04ce248c04680bd001a241c494802e811b247409e8919081e19ec046809c817b1fc405e880f1232247409e840f055a1cec4d7803b145e07f205ec7f10d66241c49486b7123a246435a813d0076103c1338923066a0614484838913d624b41b486a9084e249411f82bb044e229448d80bd0196034449040b186d20e22055c0f9091501be45a892506de025c1168923080a000c5758654805719040cf88a6800f24644848907135e24144818011002a24a435487c50492001c21183be800f004400a89290d52257c207893907e6006c124803b046e1f1421380170002203c00384ab011e24840458b05186e054c0aa80fd00561ce4058875d02460d1449c89290242065c5a080ab088204dc03740ab889e11bc0558421077d02ae0cb875d084e04540f881d500e602ac1358263020102c63698b1d013e1e6455182a309762bbc352820509a9001e4078011002a24a4354895f081e24e4124803b0f8a109c000835311f20d9c61b8109016224a41a988f9101e04842138345145e001c0968353125211e41df412d8da62a8c4f040078e7223e44078427000e259426e812c800f23e4407842713a613744e68379124a106c24380070da62122058c2d5016211e408b89250e22208c5888b068163203c36980b1154227844b284dd025a17ec30a89cc825b1b4c29185330bed042647c87d50a3a2732072cbb7127502360088015120e24a43548017002a24245f24027804e2462042c4450b2a166c3f64045884e0e8a013c085124230dc61983f10f3e203c64689270312009c08c802f0b6e31ec3f88b6b1666100c116819f012e28442498caf0da61e641b583bf01ca0dbc680810916fe22941488479163e00041ce87c909a6241c2688559089e0334676846f011a05cc16787d50ad6179454d88e90ce2032409688f30cca0f84188813f0bc2182c3038045097e) (q (ReplayFast.packedGroup 6 0x17f2010c9231232249c1b18463080a252c119823900d600dc0318919025a00dc67f8923124e0d8c23180871236008425a802280d724840ad8347116e09fc5b7830b02060cb414e84b7025e002c01882dd023e049c499848f01b9018e4928454805b249c202836308c6011c15485b70dae242438c888d02ea109c5e988f90e420b02011ca9b1232246c508812d046e08b45d58aad060e2c7c67f8923124e0d8c5b5802300d6010c016836b0cfa2dc42bf8b7f1212007a016c919045a30dc6198cef195e32343cf8bab025a2dac11b8b1f073a0e3428884d30fee120414b86e51552311c5578923124e10141b1894b0eaa03ec563802d00c605fc02c406b923208b467f8023186e30cc6778caf191a1e7c54d891b142204b411b8bab155a0c1c5b58b1f073a0e3428884d30fee120414b86e51552311c5578923124e10141b1894b03fe1d5407d8ac7005a01ac63d862b00c501ae48c822d025a08dc5d58307195e063409f8058805b32bc00c8a5d01c5008e48c822d175604b45b58237163e0e741c68a9b0a22134c3fb8481123628445568307052e248c493840506c624746778caf008e0aa43d6802d03fe1b6c0708aa9004631ec0ac80fb158e30dc6198833027e0162011c919124609fc1798062804324641168bab025a2dac11b8b1f073a0e3454d851109a61fdc240891b14222ab418382971246249c01082a9186e0332010c923124e10141b1827b0726044448c8021186e1d72010cc47155e248c49384050042007444d802306c624646778caf055e018c63d80e10d2630dc55480fb186622fc03540379246249c06d80371212065206dc48f08ea069a01bc0f1006e033e48c83451246249c20283631296118c490815b116e09fc1858103065a0d7c25b811f01b500de48c80f1025a08cc11c83011246249c1b18463010e00dc073827b01de248c13f8c7b025a2dac48c8237163e0e741c6891d045a249c21287c909a62eac2118177188e2ccc1b18463010e33bc65780cf019230cc1db815713e202145f58aa906ba2b1c09f8058806f24640788345025a248c493836308c6021c202894b006e31ec13e88b701de040c05c8a5d0956048c19d84bc81cf249c491840506c6118c1d2890902e900de48c8923047208cc18080f101ea039c11b891d006e248c484815e806f16dc48c89271246118c086823304720c0407880f501ce0d1411b891d047628a401b815d02460b3c0b241679a02026a0b2c80f123208dc48e8b1d13f503d648c80f5025a248c493836308c6021c2028619082603bc0b2816681e3246411982390602248c493864b077a248c49384050c320d8c2098b6f124231ec09689231232249c1b18463010e059448d84b501e2059e48c822d175604b45b58237163e0e741c68aad0702134c3fb8481124e24746778caf1536033c1838c33052e0b5c0428aa902ce011c0ff8833027e03ec563805882cf33bc6578919045a2eac0968b6b046e2c7c1ce838d155a0e0426987f709020c1c14b8c3305ae02145548c4713e22fac1ae8ac7027e01620afc927080a0d8c0af83fa82cb04b44918919045a249c1b18463010e101411d86d702ca17140ea4165921205941fd84b502bd05962a4892706c61aec48481a707f623e439d81830c7a18fc0dc415f856e0ae45144151963e144448e80c902a21a244e187f1104105465b581d8828f2dac1b881cb13e2227c0c64039918600e20a2cac703f5015e48d85af02a2060c02b406b93e22b1c03540d596fe2ccc3d58a8b18122b12066c4050e5102862db8a650da5023e563813f00b333bc491875b0fb202840d9404d9232019402680fc808b248c1b18045107e0162045c90b122a05aa03dc8b500f501de1bd89250022005c066842509e614945bf8bab0a92204c6468919025a2dac65780150f3e057c047807701162c7c3918b15073a12ac1b580ab03ca074c482890303860e8c2fe838d18f605dc4bf87f7124633b40a18aa900ea270c302868b14f605c442089fb015e078c1da88af0e49033638980cd031223e44a9408b811e0dec156891d08da24740458a2680ef0dec02380771239023e0478047011e0dec03b891c811f2424156837b12f20afc62d8c47059230cc1f8888512be023c0c48277124600540138bab04ea31ec67682730f3e32bc0e987f7169a30fc37b8aa9028a2eac0e987f7195e1e7c06a8b6b08f232340ef8b7f01b20dac0b2414583ba2b1c64689c4826701c41a381a3034212dc4b8804317fe12ac13a80f9066d045e0cf85170062248403883470c8202cc080c23b046e229c48e40fb8f3e2962074c2d70ded038664681f8810b1e7c37b400984a2124423a800880c7248c13f834700e2119c10a84ab00c604cc20a404d86921dfa022c91902ce248a012cc4717aa19fc1ae8ac70eee06cc435813f0eb5006e00d8b6b16420e741c6891d032e069463d81ab19da248c3cf8c8d1232249c6578c3718660fc42078ac31666009448e8927081e2b0c599880f1642065c23c817508de06ac6768923034a246427286d70a220114452849b000a1adc0f4404580362dac590839d071a134c36b84e50a9230dc657880f18f61e7c6468bab02ee1fdc0a18aa900ea0dac29281e501920e545a28b4713ca27745dd861d0c2e2c2c2e388f3097d009648d8aad142222941c08c4106d62eac26980250fee) (ReplayFast.packedGroup 6 0xefc1b786df16fe00cc272812d012e024c484805700d20164599857d127e054408482ad000d01a600583bf025a023406b80d31666054202cc92700160efc19180d3096e1e2403b4015806616bc48c80970126242448c800b077e0164493836f025a2dac15684b7002a034c08d87f11666143458f85d680b30164018892680b31ccc02c800b077e065c493836f034a248423c8205094e285c03b4059923a020c1db40578b6e17140838af28067294c5d5402b8056002c1df402b986e248401582eb186e2484015876d0b5d00c6484800710bd00ae61b8921123a1604035802b0c82065c3698919011a018c48d88130a92149410380c2805701a423c812d16d62c7c1ce838d0b0600cc556838109a6242461b892108ce0674185830901a604942448b33120a240c4d786d316fe00c4646800b123a228c2db87f118fa32bc3c180f3140207d4015891915361d3c3ff8d010fb6078402b82970c16181c3128a830cf2050c24c86db187e271456385a7005222fc52a81b3192221ac1208af9171500ce3698c37124201ac48e85b708ce002c409854906c21494484891909ea0674046830b01a600cc5008059054500c6005891d1146249c1b78c371242112423c803080d701ac47c8c37124224742c0806900c6023448c406b923615242d74069986e2484493836f0891015e48e85cf00ae291a031c5b70c82067c5ff86d3126208ec17c4059923a228c2db817d087e0a3c02bc0a3039901160428caf19da0112027c00b077d011655481dd01f62b1a01fc00b1212263c1df4037975604b454d81ba80572edc01540338a4a1b5c2b382090406083411485bf0e1607b2018c92712120dbc48d86d7102626bc005853502c204dc3558764805700ac005402d97562c7c5568381123a1fc40968b6b18da0e52015c91f072d0046148801101d900a660788c3113a06ca010c13d0321007e16b8c37186500765b5897f03ce0e545ca8b97101a27940e4401785522424159806c802b249c48e80ff0361003613d83c10731002e096800b123a248c493836312320224034400b803a1e240058921123200744938029004230dc6198047188e2eac3cf8c8d18f6005c677812d16d632bc48d8aad1422010c5878045071a2c7c0a583810fee05dc5a681431552003400589210052249c023892306c60052006cb7f12fe2a6c636857f028e061c00640159212005400f4029803a1c44407800b124223d436c82310fa20282010c11912361e2200ec01d124a242400ac80f1246249c07b8405123204841b781810016248400b845b08961c9c2a28081002a019433484750336201402780d102d202ca00ec909025a2dac599840312462494493836f0302002c490879f191a31ec48c8cef195e06ac5bf802118660fc40148bab108e311c1b58799148a22140a18aa903e62b1c4e28c3f169a1fdc5458a3f0cfa00740914029924a248c0d5892706de118c0cf8a0b0b6e002c4908919101e015c3cc817900de26b2010c00b186e2482006c0fb011d002e01089091246249c1b188b7020624641a380710052248c493800d00160c5a014c4ab0336105400a82ad01f1008e5b5892b05d90086491891902b6242418583091246249c1b1802103422ffc0058aca8043248c48c812d00e2005c23587bd124e0d8c231840502b60d1c5b7827f061612ac19684b70062044c01f82dc802f246411d8237123a005c4d7802a802f248c4938363080a00840118909002d008e492890907cd005e48c892700420aa400b80a70152248c2028363046608e423181750052248c48c892706c600842318175046e005c48e802d123629f401140299242023445b827f16de040c16e812b018e2a1401483fc8047246449382a9014e02a4491840506c608cc11c8ae505aa1e740818129150a21ea010c919045a2eac0968b6b046e2c7c1ce838d002e2a6c28884d30fee029456080a70152248c493836308c6101448e8cef195e311c0bb8021124a33fc0118033006e246400b89230042249c019809506c622dc0818909031d00de63d8037124e1014156827714fa0b4a01bc79d020608540e7827b121205d40318c8d11f22ab4636879f186e1b6418381431866201c1a08aa901f62b1c02c81fb02fe00640f740339236018a011c923080a0d8c48c8921011a056c45b827f0616040c388829d096e1e74014873d05ba246c141872f095100864918919124e10141b182330472036c0108921011a033c07540219212311c48c822d175604b45b58237163e0e741c680171536144426987f7186e30cc5a68099101e248c49380db02ee029456080a7015210141b182330472118c6778caf02ea064c18080e1155200842928aad060e27c41bb80fb158e00cc02c83a1027e2dbc105402191f2248c1ba89cd03e62b1c07d8c3f18f618a42e98a20802f248c493840506c6118c01082ad04ee24240ba8017074a17f200bc919045a249c01082ad124609dc2028363025a24240468023186e02b45608c33188e1e7c00b8011031e31ec231817511f232342c381b7010e08dc58f839d16d60e342c1891d1756252c6778caf124a33fc031814b0db20de454d8aad18da1fdc43487d50fae14a4288830702ae050c04889f101f62aa438083c50379008e48c8923124e0d8c2318021011a24242028277072605d409582ad046608e461b875d150a))) (q (q (ReplayFast.packedGroup 6 0x30cc00087490fe22a6c5088b3316fe04b45b58caf06d604fc53d8010803300ac61980010e9204b45b58b3308061d3426987f70c660d441f88691000e32bc63e88330eb22b1c2d3892100e2023458f891d153628444938063191a0064000802b186620cc6488a11025a32bc52a8469193a327c19e832f0fc2043c3f38483004204b40388467124e00ac090800b00ba074409d83bf062610c2010cb7f0045006600c802506de24240d24019995e00ac61980010e9204b45b58b3308061d3426987f70c660d444198759158e0fc434880070b4e00841a3800b16fe0efc3cc80190fe2249c0158c33001604b45b584170d1628fc4368bd90f16127c0d68041188d00663a884a3193a327c029864d0fce2f6400c807b1a02019a012ccff0051008600587790072340434681b48033249c1b7802b068e119c0058bd9093e06b4202827f00820f0c51d4011882e2072006c00b077d000e0158c3307e204b45b58b3308062ab43a684d30fee1a44000800b195e0bac4908c7b0f3e0b5c37b800d00320044346803f188e00841758921001a0044005800303320072010ccff191a026a00ec711116a002c47a859d048e299a008c00d003204b401582eb124231ec0008c3316d62ccc2018aad0e9a134c3fb82d707e21a443cf86f7195e24946808011124e0aa448489ba8023311c4f88beb0eb22b1c2d3813f00510036096802b05d6248463d800118662dac5998403155a1d3426987f705ae0fc4348879f0dee249c005800d147e07dc4448b2b00420efc0088c47055224244dd40119a0200040158c33025a2dac5998403155a1d3426987f70f3e32bc646809a801b04b401582eb124231ec0008c3316d62ccc2018aad0e9a134c3fb82d707e21a443cf86f7153628446578035025a00ac493801105d6248463d800118662dac5998403155a1d3426987f705ae0fc4348879f0dee103c0058caf007e00741b78025025a08dc231810b001a0142012cced155200dc096802b05d631ec0008c3316d62ccc2018aad0e9a134c3fb82d707e21a44490879f0dee32bc554803f003a2c8400581990e2222d4005868d000200ac6198c4713e204b465788f50b3a091c030887913f221fc0128bbb059500de6468074806b2dfc2938b7110661d6456385a70042340409f80288043002c48580e5004100b645a800b0da623d40e080610ad50076096802b124e03fc0008c3305ae0fc43488045011205b40d74011802204b401582eb18f600046198b6b1666100c556874d09a61fdc16b83f10d2224843cf86f7195e20cc3ac8ac70b4e00b4096802b05d631ec0008c3316d62ccc2018aad0e9a134c3fb82d707e21a44490879f0dee32bc4198759158e169c2db801d0042340409f8028805b33fc09f80288043002c45a8838803b04b401582eb18f600046198b6b1666100c556874d09a61fdc16b83f10d2224843cf86f7195e20cc3ac8ac70b4e065c2db880f001632bc09f80291a021a3445a849f121205e40d64011825a16dc3f8802b05d631ec0008c3316d62ccc2018aad0e9a134c3fb82d707e21a44490879f0dee203c0088b7116f61b4c3cc8b7f007e311c0a68d01000200ac61982d70f3e203c6578c8d01f6054c0a24017807604b411b8927011224f2003c56503e100160968921011a0d1c01a4001825a2dac00080051642001c0fb80171756270c48c8a9b0e09001e0008aad000a2c841c0812d16fe00740008005164204b45d58007005e2ccc48c8a9b03c10076636801c802f249c000891b000a24742498020800f001403f891d0002246c4938bab0066124c1278224800b0014000800700590056493836f04020c8c0a4818e800f249c005840f000e04d40e383be8023156c48c400780022ab4002891b1232284401b4005924e124c3f880011236002c0968b6b12322a6c11681190da602742db8b33077207841888b1f114a00ec5bf81e70d16001401383bf09360132002c9270926002c15482b1124a23d40588aa703d500062a485af0096001c48c8015002e2c7c1ce822d124e24742db812d0dae204c0058b6b02322ccc3e4800516fe14944bf801106de13945688b1d087a0eac0398065019208a401381e70552108c3458a7b08a61e3c4f981d70002165c3b380be80230efc0054005923200540258007124e004408c8017123a16dc00583bf0fca22b41b78479000a027c024404b800e246400a86d7045a248403883470095004603e8010809713944098525016d005e4938493033e089401d800b0b5e031405d8017004d005636b8919000e204c493800b00ae005448c80070095015e48e80ff046e149427283bf087a015a025c6d71026249c00584e5009608dc29283bf087a046c02b404b80160efc0348813025a2dac5d58733124e065c00583bf08f22c7c3f8839501922ccc1b782050dae1394292843d1212055402c804b01be04041d540698352248202bc3ab00ca12dc01840158dae2eac48c800710262dfc2928015123a2c7c3f88151020a2ccc4e184e5087a015c0808909075601c403280591241015e36b85251026139421e8b97172a1a6434785b70c7e18f432b865b1546015c07e8905097e29d430140578a4a24840388a8f14ba19b45f34015923200ec11b85250dae001c4098927001613941df843d075602d403283490ba600c2003c919002a16bc06089270016) (ReplayFast.packedGroup 5 0x249c0018919000e011c39d880f0cd20d2404980cb00ca0aec156800918f6311c3cf85b7191a0004619800b195e013442d848d056a2cac5e08c5b0116059a006c003046e00ec09880108013249c48c8007000604cc00583bf12120052003c919124e000c02189210a2e002c1df89090029000e0018918800b248463d82d701f5000e0048005000e000c2a484e512420d1c038808d0dae204c493800b0a4a0efc21e836f121202e40634009800e000c2a48009124204b403884670026003c1b6890900190016003808d0f3a025400280930006152400489211212003649380ff0f32152442085250b6e1aa423386d71026002c29a84f5139a08344f982a313f604540eb8079039a291a004c08d03421e7408b400780061b5c00385b709ca24bc2a4852510821e641b581e5120624140574007924e001c1b7891d00120aa421189090f89002648e803b046e249c07f8011121224740068003188e2c841ce802b124e04b4004800706de1e7c61983f116d62ccc2018001001632bc57987c5017a1c546258017191a006c676836b01aa0bac3fb8c7b043e1a440748c6b00e90046493873b009a12da004c0070006249c48480111212002c0038199124e0dbc00186d70b6e002437e888d108e017c25d8bd30b5a187c0a7855710ca14b2008c91d131e30642788b870e760aec01840098dae16dc44689050a92204c27286430e2e22d438881fd137e12ec3b985211206159c3e6829517a1001e00583be8007000c006891d163e000c00389210b6e1e7c63d880f124e2eac249819f005e04b45b58b3308062ab43a684d3005630cc1f88001195e31040a0869105ae1bdc0278c8d01f62b1c0048003000e24842db802c801334040048ced0d5e069c62388f903f61e640bd89ac8013340463d8001005630cc16b83f10d2224843cf86f7195e00cc5d580fb158e169c646822d124e0484005813900ea343c68882b100120f1c44c8aa5075600f45ec80730faa306a006cbab045a249c249800b00760efc24d82b1009a009a003cbab124e124c00583bf038a0c241858027149a0aa42f94003955a2ccc0968003123a2c7c3f882cb003200ac6198001000624743f8812d16662c7c165874916d6100c556874d09a61fdc319835107e21a440038caf0022002c001891d001a06642db88b5013e0072008c9251a0203ec56385a7005200440158c33000232bc09f8833035231ea008ccaf153634040158c3300021d240968b6b1666100c3a684d30fee18cc1a880fb158e0fc434880070b4e00a42db87f1101e28445bf86d3002205cc0be817b16121e3c09f881d082e2f545cb8c470cbe198427640118056)) (q (ReplayFast.packedGroup 3 0x464023802b00160efc1b7800d0abe02ac0968b6b17562c7c1ce838d02ee050c6578c330002134c3fb8005158e169c0cb8253023a11e402a82050b7e1f5416f80d912121c9a007c00f00b633b420287188023247407f840f046e00ec09a801102c605bc1a58995144d003e00583ed176e022a006c91900160efc00689270006246408c8007008e002c1df812d16d614fc1c6802b00860ab45ff800918f6311c3cf8bab024232340008c33195e1ccc26981770fee050c002801f158e169c48489af032a034c19182bb001e08cc00983ed0115004e000802b186627c4493800b195e340402d81fb19da036c180400f8056) (ReplayFast.packedGroup 2 0x1d8c000891b0a9216bc000c003124e246400889270006246408c8bab191a00040158c33001604b45b58caf000e1e7c0238c4713e2002463d800d077e0dbc212855f163e02ac1ce838d09a605dc3fb8143000a007c56385a7001e3234003879f001231ec49380031232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008848000088080001000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008848000088080001000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008848000088080001000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 156, 175, 183, 187, 207, 210, 215, 219, 234, 251] 0x800040008848000088080001000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
