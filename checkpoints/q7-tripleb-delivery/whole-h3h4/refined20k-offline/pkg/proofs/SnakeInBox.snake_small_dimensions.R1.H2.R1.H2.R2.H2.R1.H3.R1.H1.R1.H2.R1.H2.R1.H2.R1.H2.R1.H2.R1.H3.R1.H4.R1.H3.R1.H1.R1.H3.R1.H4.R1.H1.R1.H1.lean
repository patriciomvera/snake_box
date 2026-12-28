import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d2394718c5)) (.fork (leaf 0x115195) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469893)) (.fork (leaf 0xe618c29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646a859)) (.fork (leaf 0x14624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x6604c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c718c7)) (.fork (leaf 0x17626c4581b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d459893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43282d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc48831) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x10f1ed)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f636c698cb)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4c821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452895) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda19426845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b7)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da344668c5)) (.fork (leaf 0xde1b43584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1131a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x1762bc5582b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d42a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac3284d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d22a453889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1541a815)) (.fork (leaf 0x1101b9) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a473869)) (.fork (leaf 0x16629451883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238460881)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c48851)) (.fork (leaf 0xee1d439833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c4578ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a859)) (.fork (leaf 0x15224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca19431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59833) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762b45588b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba35469895)) (.fork (leaf 0xea1cc2a835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b454831) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437869) (leaf 0x123816))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625c49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bf)) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc54831) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3446684d)) (.fork (leaf 0xd618c2582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b839) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x122814))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x10a163) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d81b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1942a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be33c658c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x114a27)) (.fork (leaf 0x1722c454889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62cc51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220430841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x87)) (.fork (leaf 0x1722dc53897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61d439833) (leaf 0x124818))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1141bd) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 29 1 3 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x16e2644b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21e434867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4b88f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e2b45588b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619431823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235469895)) (.fork (leaf 0xea1cc32835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3646b857)) (.fork (leaf 0x104a07) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc78881)) (.fork (leaf 0x1ea2e45a895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678c9)) (.fork (leaf 0x10a16f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2c45688d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023846f8d9)) (.fork (leaf 0x16625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bb)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4578a9) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea19422825) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a2cc52895) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc35867) (leaf 0xced96242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1161ab) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc35863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e26c4581b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629c51883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc31833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba16c2a853)) (.fork (leaf 0x10e1bd) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635469893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a432829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2cc51833) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x121892))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21d432855) (leaf 0x12789e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43582d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622a453889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2344580d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c72869)) (.fork (leaf 0x14e29451883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e478881)) (.fork (leaf 0x17a2d452835) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619431843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c457831) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6585b)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219431825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22e454889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4888f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c32849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5702e)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x20238440861)) (.fork (leaf 0x1171bd) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 29 1 5 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15787e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x6a054)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca31461845)) (.fork (leaf 0xea19431845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14227c4d897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762cc5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202304588a1)) (.fork (leaf 0xe619431843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1181ed)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f891) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722d452835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622b45282d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x116a2b)) (.fork (leaf 0x13625449883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b9)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c32863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc56831) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3184b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x1161a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11e23445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee19c2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62ec59893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11518d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15629c51883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5)) (.fork (leaf 0x16a2944a835) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc5582f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb215c2a853)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3a472865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a432849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x19224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762b45582b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d439835) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43584d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15229c52889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f460881)) (.fork (leaf 0x17a2d452895) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437851) (leaf 0x123896))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b45288d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x202384688a1)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x63e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac32863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c457891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2e45a895) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x122894))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2b45588d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(finish h)⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x10c163) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22c454889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xda19416825)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c54869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x4f01e)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1161bd) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 29 1 4 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12581a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101e9)) (.fork (leaf 0x1ca29451825) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xca18c22825) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x109147) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1762b4558a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10e1dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762cc5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235469855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c48821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d44a835) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c43786d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2582b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622b45582d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d42a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x109145) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a452889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11b806))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a473869)) (.fork (leaf 0x1662ac51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x17e2e45b897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61d439863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x10f1bd) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 29 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b5)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f821) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc56891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1b435863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be3746d85b)) (.fork (leaf 0x19226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca33462845)) (.fork (leaf 0xd219422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762bc5588b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d432835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x109151) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de39c678af)) (.fork (leaf 0x1722a453889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba1540e815)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15629451883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467851)) (.fork (leaf 0xee1d439863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2f45682d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8b1)) (.fork (leaf 0xd619431823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10d1d3)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c457891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e434839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2e45a835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc3582f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2b45582d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba15426845)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a31461845)) (.fork (leaf 0xda19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21dc39857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b42682d) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xea1941a825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32829) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e4c2408f94867f235460a88d2867b2e044508c4b113d0cee7f482331fd50ce6353877e866f2fe41e94187830e2df219ac1c104750cce5498a9b170a106c24e4331828a05ec105432f8dfa30b437f432d91b623745ca432186422e02192cb8903760c9210ece0d043a383a193c8cd1896232a11ec23d16fd076e0ed8b82864b1494288432395262e12190c87b1076228218fc5fd17050bfe17482fe862f093403280c0862b1a94102431396fe09340e0823e86232df435186fc861f233c62388d2861b237c46c820a86172e042d788df11490c164b9830486130fa41e9830786aa0d5c10141db83b6254c182c97704150bfe170820285af2df43838c290e010b5620d8435170a2c7416842d38a9a1422168c84914d2286a167c8fd12020812166c50905970d441a7820283b72e0c4a781db12a50b26805901a84db09b473842c784da39ba162c26d1cd90b061368e6a81b7036c6c342bd81b6361215dc0db1b050ade06d8d80856b036c6bf4241848235e2159c2411aed0ac61208d74855f09046b942ad848235c2121c2431ab50aae1218d588553090c6ab42a784863552152c2431aa50a8e13f8d02854309fc680429f84fe33fa14dc27f19f90a5e1318ce084ef09dc668429584ee333a13cc27919850a1613c8cc084af32cc142825719490a461428ca0851f2dd42ff428d96ea16c2145c2ad10a22e12144c34b04050a1e331866517290a065c2884714d2287213dc84714d221e213ace8310c63a12136ce650002399a12ec78d0f1e1e443c9820b04ab23dc47c8b948487353c10c8d50848335b43548d6e847335745de8d5e81b735ec1118d7c8017002c6958d3a80170a1c06d827f1a0a09f467b827b19ce09dc66b82430482095412e826d0472002c80c901718cd002e0058c74847308e4641426d84da323212ec25d1935095612a8caa8483090465d424384ea332206dc27f04fa098c13b82791a2e34646848d0319e633d46758ce319a2330c14082570486328c6528c9f1926036c648428199660a0465742879a3634a2142c285191e083c64842858486324a140c64916f509fe67c822119f509f6131827b19c9098e13e827f04c6095c1218cb5196e32bc6518ca5193e324c06c8c9084ff09e4662427d84ee334a13dc27b04f209d4663427b84ee335213cccbd000632fa13bcccb0426333213ac24104c632e2120c255048232a212ac25d04aa326212ec26d04ba322a136c26d04ea405c80a8c6484eb002c639426d84723202131c24104ae329a120c2550482325a12ac25d04aa322212ec25d04c640548098c6284c7002c638425d847231fa12bc24104863252120c2550482321a12ac25504ae404c8088c6084af002c6374255847231f2121c241190a090c12a900f201a317212ac00b18d5090e11c8c78848309041219011201e317a121c00b18d9090663d823996ee31da005cb7318d100260048c0d001508d60048c0b001508ce0048c09001508ae0048c070015089e0048bfd0015001e0048bdd001500160028ba5000d088e0028ba3000d08860028ba1000d000e0028b9f000d00060008b9d000508660008b9b0005084e0008b990005083e0008b970005082e5bc8b75172108265bb8b73171d08165ba8b791719080e5b98b77171508060058b6b001107fe0058b69001107ce55f800a83db27ac00541e993d2002a0f3c9e70015078e43a800683bb21cc00341db90de001a0e5c86b000d072643480068367219c00341b190ca001a0d7c833000506b64188002835720bc001419f905a000a0cec82b00050666411800a832f207400541959032002a0c9c6bd000d060e35d800683031ae4003417d8d6e001a0bdc6b5000d05de359800682eb1ac400341738d5e001a0b8c6ad000d05b6355800682d319e400141518cee000a0a7c671000505363378002829718a400341478c4e001a0a2c625000d050e31180068283187c003413f8c3a001a09ec61b000d048e30c80068243185c00341178be2000a08ac5ef0005044e2f58002822317a4001410f8bce000a086c5e50005042e2f080028213177400341078bb6001a082c5d9000d040e2eb80068203175400340ff8ba6001a07dc5d1000d03e62e7800681e3173400340ef8b96001a074c59d000503962cd800281bf166400140dd8b2e000a06dc595000503662c9800281af001c2c88004819f001c2c780048173001c2c68004816f001c2c580048167001c2c480048163001c2c38004815f000c2c28000815b000c2c080008153000c2bf8000814b000c2be80008123000c2bd8000811f00242bc800a811b00242bb800a811700242ba800a811315ac00440878ace0022042c55d0011020e2ac8008810313b4004407f881a002203dc2d3000901d6168800480e30b3c002406f85960012036c2c9000901a6145800080cf0a240004063850e0002030c2850001016e13e800880b309e400440578226001202ac10d0009014e085800480a30244002404f811e0012026c08d0009012e0458004809302240024047810e0012022c0830009010e0408004808301fc002403180960012011c045000900860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x120e5c4854d0599038610c813301fa03821a3cf231e4a0d1c24145618002221c42e88348abf2dfc094838e8abb084c2fb85f280bb084c032805c8ab72dfc406847a87eb0fd44c783d6888b0004222437f84320dfa0dcc21303710d9e4f0836684f7001413d45598e32068469f8d3d0cc2033424c423f96fe0e345e3823e8aaf055c5dc815886ef0ddc5bd40938442024a2aac70116f9154e3838b7c8a2314445c445098a122e22289c5131711154600388248a9f1c0c5be454b8e0a2df22a1c001106914f650d8b848a7708cc59f4235846a15a229cc7db16fd14de4aa8b828a6725445c1429380020a4a298c953170514be4548b808a5b229c5c0445f88be2e12208c21901c1089e11384108a57088c35f452984260172180c30117010096107802488cb11945c2417f82fe2df2251c4a3170d127624e8b86893f127c5c34527843219ea141c00705050c0e1818b80894b12945c34523943a2e1228fca1f1709146644f8b808a1f28845c2450d91422e02285c23516b9141e4528b80801300245b045058fba2dfa281ca17170913fe2858b8889fb19545bd44f9842617ca27bc65916f513d63278b7a89e7195c5bd44f18ca22dea276c7df16fd13ae3298b7a85531f645bf429f8faa2dfa13cc2a9053e351c68d8d2b1a62347c13c809f9a0e027c684429f9a560a7a274cb7f0fae30c43ed42ed85da0bcc10144e787de26d41ea44e59b7a1c4c6df44e393ae21f4469441f883e080a270c0090ae5137e107887f0b8a169226ec97f130e2e5226ac4a3170d11b62368cb0853f0a7c69a445d88ba3f7a22cc45d1fb9114e22c8cdc8067114c6764031970200cc0188302899f2e0c42589c3129d132637f8b7c898f228c5c044c597060fa41f78b811096255a25fce0d0f2a383a25acf2312f23c92250ce0d0f36383a24dc037114d01c65c0830100e20c0a24cc7210352082c00282088913392c2378e48890f386c7068bd91c1d121676b88e11db1120e4c08b9489030dbc03e877e88ff0f445db83da88fb20343ea447b8c6e1f5223cc5c916f5110e1868443041506160c28b7c88ef25d44b88b9488eb03145d480c088e7136c08f84a688e316ac450446f90262dea1c7cb7f049e0e3211dcb7f049e08ec1aec1d503a6080a150c6130c9d0a5e1ae8b8884ff2df435383c884fb04a41c6426381ea09640aa42438d061a1c12c802902a909065c080ff020e227a11cc20f0b49036e1c78f12814f24244828204801708e423780db048209dc6b5824305420a5c005826304fa09fc6a58d4d1a3611c46838d3d014e3362238cce119ea11c46848d3f19d6190c5bd44719a0633c46808d151a4a34ac69b4297852e344468d8d228543346c1508d251a72002c6a6446f825e365211ccda71b4a11bc11c8d9688df09dc6b382b3057a0aae0978d9284ef0aac237829f1a7209dc1508d2688df352414f8d2b1a690a7e13b8d1b1a4509e612b8d0c84ef095c14b8d1284af0a7c237847104ee09e4236825688e3116466f446f88a633ba236cb7b195a1724657446b9cae001c72c44699d22001474944679d3e119c74f82e71d41119e5c088811d41118e5bd8f4f13c23d42230c46308c22e147d88a951f5d118e5c08faf098e3ec2230cfaf079a3ec222ecfdb081a3f6222dcffb046a3ff2151d00300124012150c2971a2a0a8c229827d19e50a5e150845b08b20a5a22dc45319e1116666c807319b504be6c48d8b025e2e1a22ac6a7100e1e1a117ce0d045e383a229cce906de33aa227ced11dca3b9c76b8ed91d962fc4761444d8416112e1108208888b0afc1768292888721144544441881a144a21fc7910f1e0c3221ecf93090e3e5221dcb7b0c0e19440a2878488732df438081710212082a21bcb85143a310c50f443596f604fc0a38650885f25345c1417196fa0f240b8870088570cac194820888532df440886a107910d1e7918f2513122e0a144c347051110662878b88882f2034327406f872201bc1cb4415825212ec0ab412b82561b2c5bf4413968a2e52207cb7d02da05dc37f440d8a562e22205c4ab096e2e4a204cb870976049424e4407823e0ffe076818902b506e60dc805c812b025404c820287f310cc218820287ef12b425c8b9287eb27845bd43f39706254c621895482472dec32981230c9d0fc64a78b8287cf28645c243e5842e08221f1c24d04c21f5a1f0cf9314da3e521ecc9851316082a0f4c19903d22e521e6c4b5170d0f2637e8b7c878b2e1c2518bef09390f0e4e489d51729087e706821f1c1d0efe3a287430773220c10243b38f3a1e5c5ca43af8f422e521d5cdc31bb1086e706821b1c1d0ea64eb89ae874f181c3c243a5982619621d1cb87084e13441bc43a192ae2e0a1cfc861155e0c9a1cecb87084e134c1bc439386fa2e121c6c23b16fd0e0e2448b928703296c6238a5e86ff1a0c33d437d970e126c5ff849e86f3126c5c343778242050432a422b9f8608ac7e2437597aa08ea1b9cf931f2a29e453d820a86e3082c422895686670ccc5c3436f8c2a2dea1b6cefb1e1d0dae7ad82271eb90d867f2836086d3212c5c2436793ae0d961a483d086c7109c284433b86763fba1b0c33b1fd90d7e5338a6517290d762898bd30a110d6e5c081b10366227a1aac84b17050d4e3c78788869f1a2410543458376143a1a1c7390cf50ce659a83388683)) (q (ReplayFast.packedGroup 6 0x34410446d98a4e081236bc79317291b5678d8f2c80bf017c2944677970e0bbc33b46d38426080a365c4d109491b1e01f811c8d8b0c34105885511a91b06423850686172a4c18546bf8b223dbc35c86bd9efa1aee7c58f9a8d731224231833b08b20aac1b082b28d6f03ec08384f08d6b1e4410546b384e62e4a358cded1c0117a62f48b86898f131c61f8506873f171c1cf46af8f221e12356c5fb12b11aae2d582048d331e4430587848d2f0f9c0be850e8b5316a411c46958d361e3c3c34693832605d43c3469189ee306c27543719096040e28681030a5d076e5c181db060a17ec1b8468f970e04a4343cb8709660f12340c4b308e519f65c1884b163a0fc233bc677170d19ee26584a68cf32e1c09b83788cef04dc26d83788ceb2e0c2fd86168ce7224c44c850e8ce32e142f886028cdf2e0c58e84ce8cdb025c04d82028cd71f9c31187e08ccb2ac424f466385162e0a22bcab109b6232a224c44908ae144a32dc8430ac10c065c084bb006a0c0232cc2050c7608e232bc1d1039e173232ac69f0f0d175e0e685d686530dbc27a418983120ca2329cab1093d19460ab8bbb02b9193e03885d902ad19361b784f48c972e242a682968b970c343ce85ca8c9303540698b928c8f1b44094829e8c8b0a7c61785388c87071c0e285cc8c832df4557827e8c771b3c36682048c6717a45be86d1093918ae09282028c53200c407835e8c4f048c27581070be1189613782448873232c46781b30871188e36486c7040917862d582388697025c2f041b98696025c0dc462181ce0464208461f970617e458e86168c3b04f40a284fc8c372e1458e884b0a791866363837e8c2f2e0c42585b286a71a7c1a9461584160c3442b88d48c072e14287851f108e1a2c1054601936626ec1af45ff93e227cc10245fd907a150a221c443170117de25885e88beb181c3c885f38f1230ac3c245eb93e217aa2ebc09d0bad17c65348a6b041517be41e85608bdb0b8c04d802a8bd721042b045e9893a2f24252441f883a107a08ec0290136047401245e79712153428485e583a2073c10145e3971214940e284fe8bc3096403280bc8bbf200c3f1853884cf093c13385388bbb054c5e181548bb705742ecc189031a08222ebc26f049e046c12241b980fa01940dc45d584b2039c0aa402b8056174e09c80248ba318b427c45cf93862e0a2e6c2f505ee080a2e5c32d0f2e0c322e4c85b0a8506b64dc8b82833b06740d68a56835f06bc0cf8a5685170a2c4268b808b733cbc78b8eff1e0d16ce5c189b507e116c65bf86cf0c7e0a7a2d6cf771f0d0aee7b58f47057516967938f368b473c0c78c45a19e063c522cfcedd1de516767598ec6855f3acc7664295852a0aba2cdce131c5116667098e2e89330ad46fe446d9bd237f2235cde91c050ab61568dd8825f04bc6da44699b3636d2233c12f1b5d11866cd8dae88bb11342368e2a889b0cac2358e1486570ad42348dfe856b0ad42338dea856b0ab42308dda855b0a9415a8dc4854b04bc1568db0825f0a940978d9c86530cac47388f10652113222dc719034212621a1c6cd13e6086435186850685114e4f185b2850b278c300425784ae34c4142845b1a890a9612b82a508a634ca115c22b08b91226244845c8b2f3e447d045959f1e3e822c9cf911f3d16467c78f9e8b1f3dc47c1458d9ee23e022c5cf3f058916267908f328b0f3c7c79945859e423cc22c1cf1f1e61160677d8f108aff3bf4787457d9da63ba22bdced51dd115e676a8eea8aef09d475f426d9c6a09b22bace3704d915ce7058e1e8ae3382470f456f9c1638822b6cde11be915ae6f18df68017002c6e842bd8016373a12bc2bd04ae343a15ecd0b1a410a8e7f982a285673fc415142ab9fe23fda13bc2771b710a4613b8db6801709dc0058dba84f30a446cf42778ad60aac15e82b304f209dc6b4456b8522368a2b4c2911b410a8e7fa82a286773f9c19d445d9faa117222ccfd108b108ae7d6822a89133eac11542c79f520b1a231cfa7058d0b167a682c485833d2c160436b9e920dac2318f5486d70dac7b042759d0209d215bce7f056d0ac673e82b0855f39e4157426d9c8e09b2153ce45054d0a6e721829a852b38fc14a446d9c2211ae6fd84699bce119e6eb84619b820ad66d682ad825e3662152cd43050904be22d812f056a0ab46b08d41054904be0978d8c88b734bc229cd0b1a3900ce64f80328593327401942a385920a8c22d900085470a8c80442c98592114c22d8ffe88a70a8c803422b84563f042308fb6845708ac7e542c7858e3efc2308fb4858f08ac7e442c5858a118c7ac42c586d63d92160c2c108c63d5a160c36b1ec50aee15d84631ea50aee1b58f5e84eb0aec16082751d1d0b062348e9c8577119c75542b7856e0aec13a8e8c857711a474d42b788ce3aa2158c2b1056e09d474542b788d23a62158c4671d4d0abe15782b104ea3a22158c4691d2d0abe2338ea484db09b415784891ca90abe2358e62854f0b1c15384891ca50a9e2358e6085370b1414d84891ca10a6e2358e5e852b0b0414a84891c9d0a562358e5c85230a4415d82791aca0ac2148c12f1b210a1614282b7055e0a9c6b14285825e363a019c29b0066114c14a8285052211b2210c42113ea2e122b3cfb915623eea2b2cf4507d63d0a2b1c9e116f50b365c485490599) (q (ReplayFast.packedGroup 6 0x2e0a093c17f16f9026604c8126898f131c5c046458c8a2dfa2f5c9050bd520a62068418851f01cc1474469889a11a2413cb8907f213fa412c3f90525208e4258b1d12b120864258b80903f3cec160481d8b8e0f2240dcb1d0ce1205640a8b84903300fc01248178d421ccc40940a38146080a40ac5f10d1614f2409c6850a4d202e0e5820a8aa7041407885528847108c2128202900b15a42c642ad854a0ab41d587291b510106020804503f1200644388890ff91ec6794836b8f623ce41b5419b8ffa0a7a026cdbd033636fa025c04b00a207e2023c047009a07e2385c70f0e151ff63a2874304091fe600f801d01991fde2428b808b4b3b5c5f88ed88577169415d43b9910a0ee2288cb8909fe2fec28847f593ae171c46742e796f6275c27a41fb85ce22045c0404983ea01240fd46bd9bf212fc1f2ce011c2d087e09a86bc831b00bc0c6815e843b087c10e8b92842b08541f2454f96fa1a7455784c91862153a3f8c90f12260812243ce1d090e37e470047ef8be2297a21ec72f0dfe082a1c1cf931f2a10f41c141a7849e055a0d1c1a3034e2e4a3ebc48b041229e43eb403180e200c22b0c561040900c601882088fdb04d47be450b8fd22a3c285463d8c7e18f410247eb80e616ca3f2c39717ca0e523f0caa714bd1c1642f87048fbf20243bf47dd8fba2e123ecc4bb0fb11f7629e8c230a1d1f6e00183b104111f6601a81548faf000c10547d590be150a3e6c25903e91f2e44185fc8f871f9c3f581568f833b0c7708ee3090a3abc2ce41dd8a5e040c0ee820a8f7b02f402380be8f772dfc04e87528cf712a433d41a99712073416941a19b7a36fc0d081a904111ee60aa805302ad1ea65bd84eb183213ca02ac1f500aa07e23cac5c709d51b9e43e8b808d7f34ac12b46b98c621b242e185e082e72df4557831102e60c9a2b3c22304150d0635c856706811ae65c285671f1a165c3d486b88acb159c2b287951dce3be477086be84f31b9c6d58b7d1b2e1ca413c8db31b8d162e2b386b88ad315942c542bb8f2a159415d436b8aca0daa226c6e70ad10a56372829485631b9415840338dce00cc2268e2e856f1b9415b45778dca15da148c6e705211ece3738278825f00cc373812e84ef1b9c13b44998dce00cc24c432b8dce00cc195446780661b9c233445d8dce00cc22e42ad8dce00cc15642a58dce00cc15242578dce00cc12b42b58dce00cc15a8e028adb002c2b6456b801615aa244c567091108ae2b3822a858f159c16344638ace118a2c7c7950b1d16363ca858c8583159416042c58aca3d0416247b18f2a3db209ac7951edd008e0aa802302b504c60988135040511f623e8b7e8f5f04a45c342c385860e420cec20b0be2215c52e40e98e861d145be88070d4e0674102863b01d209fa298cab106f1030e0618ba701810a2e42e828a830f14cc61f853082ff05fc5e481868f5b2e1c26d813906f11eae2e38aaf11950b96706822d1c1d0b7e16f82e504050d165c4854d06891ea61f08f9a8f4f1274601849e8f4727444d747a180e60fc22dac0bf175a030a2d3c5b50b4e08e210bc06b042e07f2151c33b08b20d84151479d8f0230cc3bf472d90121d14396479b90f621fc102474d8e861d345bf823f813a093411f433785c60fa415ec33707a9002e37382bd00161ca46d4400b8522002a3cacb871ece10847b446e79aba03d46af46e58dca2e0a2b2c5650dce2e02151cff9054513e6317860d09f11e362728d968f1700a4259877d81e60552093c1270ec900ee5c185fb131610ba013c03b004e00923bdc3fd07b910ee5bd860708761dfc2e183148eef0dbc30983948ee320dc42985428397072c52f476993ae2dea0dfcb81136a06fa3b2c029004903e607c810509e1180e27e80f109e9078e5c28b810416180c42381e30a5d1abe30386ae8073009c01c80248ec310042b1830d0dc218521e6ca95079a2e123aec02d00490cbe1978b7c82e72174102407982e6132202fc07900bd072e0e58a568a2b14fc28b85148eb3197c32e8b948ea72dfc127812904791d465c381290e9f12cc24e474b85de1d1e200847e8e8316f45bd46c197020c34360820a80af015c10446df97020c3436f46bf9dee3c3478d86be8e7f2e04186820b108e14ba36ec6dd0a5d01de03b805e8e171c2c10543419f1a165c35c8f9b1f3a0d047c28f888e7b20e42a1473782820484278472f9c1a1e7c70743a7861a10fc1d3472d8c1a1dfa12bcd1b04ad0b2601b80bc80670b2401b80328e573adc76547299b7a06446df47239e460edc792471d96fa1a7452f81830a951c6e7bc8f888e271e8c10546e396fa09fc35386e28e2336f43908dbe8e1b37946f6470796fa1a6c2a581810f111c16431839a8e072df434d87870302152a380c5250a291bfe70687a31c1d0f6679183d91e491bf607984648df71e140b9877e8def2df434d87890302132237ac3a102860fc2145c83b0a8506fe1458102837b06f40df82028de72e042598b8510962a5408146f1919e311446846ef8b7a233a376cdbd0e3236fa373cf430b9e3d12372ce73051639d2124c25104922e4a371c0f90a951b862b1830f0b7a2dea35fc5890b72162c79d858d05821afa36bc78d0dad1b7e1058443108a1b76607852c8db7171c5bd46558d1629ac281431f8f1e1952068c31f0179033669f8d3d019a) (ReplayFast.packedGroup 6 0x239c46642d386920b4a4b4c84b085d25961a7843692b330ac4ac4963970a082c2f88177086d1e366d48b7d08ce1e322e4c8410b9125860b5855692bf1c8c104895d9e460ec4792495b838a25323c6c3ab0f1a027a004c9dd0011256605b80cf12a11f6e7918f250e461f6c1ec4903816602e44a84719970a21244814543908221742a1454f96fa1c642a7495790820fc24aac7190e42082a48dce0d1236383a4a9c9d3135d25462f88a610702215c34f820a929f383470b494d81ce10424a5c349052d155607881050aa9252634f8380830308841054079830201e249dc93b0415251e79183ad1e49228618688a0928b18341a948d191a2304c46a491f8e42055a48bca79041521de473820a88b31b8c1054445859611121b0c45906c10d061a4874a843f21dc48f821e855b247c1a0409f922e027c156426d90ee247c136456590ee247c2b2458b923e162a2cfc8770b3d00ce04f89170065160643b858086db21dc1b6412f813e04ba24cc09f122e1262195c09f122e0caa233c09f08cd117604f891708b90a9604f82a484af027c12b43ab922e0eaa15ac917013e0ad22b6c9170ad9002e48b800b1bc237da19dc91f06750d8648f8360928721dc77b4941922e377a49fc9171bb924f643b8ef884a7094c0c5815a9277215c30a8c1311a10e961d284fc8a2f2e2428b853f0a2524e65c4851317ae13fa35ac78f0d6924de079852508bd0c065c083e906010a8e48f822b054505a610d8df8829f2e0c5c2884b029e0814053810d0c2d053e0a7816907cd24d65c48297038a0b2a499c007172524c670c8de508d924be48b809f08ce1ca41d54225844a2e4a495c46d0b33166414d4451881a1144425850e92532dec4eb8794924f18344444439824610e2492c84b118d24862d28ec2923f3f8459b8fe28ad7245c6ef856a923b381c243491b845a08a41044919838215ca48bcdd3038637523a4cb87097617a20e1c1c30e922dfa48ac09d07d20f4a489cb890692153447248d79712235c2b948e59712239428449118b9e2e02486c54d0e01242e4d089930741241e3f68f8a9113221c444820492072e14534850e8c5704b431548ff8b360a523eecb8514d21f7247cc85711a123be07988ee91ef106c29286fc91df096410b48ed897a127a475cb87083617da35fc09f0d7d225e6f78e01112d23a61608ece8dfb2e1425986fc8e03106c1a4870091cb300420c48e3883615ca46bc1c10e922dfa469cb83085e313c29948c391862e1a347cb8708361a3a463cb83136a0e82461c129117f12ec24f48bd8c9213aa459ca5d1892297a458c0f501e60f9a455c13302720c1a1eac3df07a909f65bf824b16fe070413e4567876226142b348a9806e00d4296442b9dae10ac76c48658536385c71647978f2e14aa2c7c5b5018a06b43d042a78e32132214dc58f053509b62c7856f1c0e09b470d85771c6215f4153836d0582160c76788051dca164477c88650b150a562c78294914f163c15345758b1e15d2452c58f04d9165e22d84c88acf159c10442b985720a4a1a0cf85056e3e2c1a085971ef2162c7ba83e11f3510e64eb84389147204435386070f390efe44283be8c4b092c31248a1861e1d0430a457f85de136c1be421f9d6e3b4422785791df215fc78585831e3620147968591103e087c2c5489f896a3c4a386ce1b090e12fc386489d97020c3422185af098d10862108b8691372e1c25d81290939222e4468c5711151c1e3838c1d0e0505c65be85c7101a05c244cced711e23b6244bc21b1c2d224e5c384bb0c6512c625e84b10a0522462908234911b24f449d8502911724f449d83e6897b12f41e68b808d97295c62b8a58830f3e4c7ca8a7b030d0e8e5c386cb178a0e8a440c6e508c1210e2e088428a4f1a94293458f9c76098471c42778b1e09dc43c8db284ef09dc6e548799b7a36fc6d58bcd1b5121de777834d1dd9061e7c981871f2921d65c2868d109621ce2818c5707cd21c63308667041521be01b825902b921b655884d114bd1ef612687bc90d70f741f683df17251b2e21386ca90d32e1429e8c410a3d012e31686310409011e0c7818b17250106023804b0082024a433c137048921967858f9b1e363e2c796881f0fd9216e6cb84691b8e37243948da908c10dd65bf837504790fae1f58b8090ab2ccc00448519076029c2a1484f96fa171c4214625836a1892426c36b106b3ca479584b51e2616821c6cb7f049a02741c6463596fe18d441a484396fa204413f483f813a0cda41cc24b080d20de70682291c1d20d6126838c8ae72e2429285108adf15cc2b78e0d1c1e38145ec8df890670fe42844831849a20be0e082448513004400b8289057e10041c846e59a56027c12b46298bea0c3c18685cb0d3e1e1c5208a3b064d062634680f50d1606240ac458d96f618a43134569970a0d7c5ca8b170a7904d62b48134858b0b1409a42b1858a163214dc29b05610a461488dca8b1f09dc6e64135826a163a15bc1351efd09d615b86e504ea3b02416c2b71d790b0615b8eba81473cf416040a18142028a31cc63916f5205605988149057093404e81370c490a2e43d828a8dc31004370465b93e2196a319c633170d177e2ef8b7e8faf1cec2fc85d08bdf27c42f7402b85d200aa2fbcb8705c617da168c2d11709126e24d8b80830f12343eb417f830e)))) (q (q (ReplayFast.packedGroup 6 0x79c27a4a398c1a18ea51bcb7f02520e3251acb7d100e1b3c2e0827e8db318ec36c48559696276442a40c3818a030c01b83c106d21272519cb7f013a09f23e5c5ff0f9608124e6c2b1139928c625e84bb0966143c1f3817d03b928b60038b94945717c4514c5ff14bd289e5be86a70dc6152c38a820a944b12f4297493386da25044994a2386de0e62510c2050bfe1a141f34a1f881a14422cfc16f0c76287c0ab42ad9b2e1ecc13b800b1be215bc7028e1b0aee15f445382c11d9e3b942c0809f08da166475b8ecb13c625f478d85890b72207c16282ad06d620d42cf859d11fe117471189ed06ba093c12245c58c7617141024a1f84c2093c50b484186022e1a2e2c5c5100e09fa3bac8410fa90c065c082e306011ad639886b50ee9287614b8b370d4e1b2a50dc40d09fd0ace35381ca85570aac15949598d4e283a06bc95901ad286634e8a58942f2dfc398880709d92736051858a924f2dec49382e68d6f2dec4ed8613101225bc18286b7139924d62a48935059915562aa820a942b060c28147179a7e21c469e47158e2a1c5c5ca4a1384ae1182508cecf13ef3b944a043ad86920eb24d6c9f7135a385c1d5800513c9213601a83e901790ede69f86491a790eb62a4850883470edc1d681a28b47168c426466f818a02fc039866e941f2cd443086ca941b37946f6846b13ed282e12c81f10fb1282678e8f2c834b36f40d28dbe855f0abc24289e2845f26d44638c170a6d08967068e0f045e089222dc45b1b7924f67c98a6d1f29214620083648aeb220c0578850871b2dfc0e0838c84eb15d413a48a5914a09d22bbc5750aed0cee452857685570cec1554581927a16024bec93d1e19250649e8f0a85230a444a0427784ee2502453ce33114d24fe6e4893e906720cc5c4447b88f62dfa405c80b171124364be8b7e8a8727c42a145c991fa1722228c3cd08a1222e0dd890c9057222c5c2436989762e0425e84b306d20cf22bfc57f170d205605c88148c6b18c431a41b5836a20aa3f9c2610fe513e648484f88e6727cc39948f791ee2e1235cc87f0d7118663a189f30d4a186241ac8351705225e44b8992940f048c18647a3800e0cb2308c9b50f450ce63a28611100e0ce2502c5bb09d5280635287de93fb071c03281f48b6f16dc2d440cd9a7e34f44fe80cc899f103429284cf17090a8e78d82a28fbf184c3ef49b18a4a13fa4a3c8090c05046608c85d48c4b046c31242a3900a3cb4151429b9c2e1662019c0330535108e292842309fd250e305896e9267160c78d88051e5a207c2c5cf85170a3dcc1f0858a91cb0eac235485b8b820f223cecb350c262044353879c908b251c499834682b3056c5d3815884f309e449f46e590b624fa2b5cee31285147618687f488970eac2258dbe844734fc69e82230199068e0d182088983365c3d982770ad625046f8856f1c0a386c2ba8577013a1b94711885b127e26c2132c4c10a3a0fb413282348faf18343eb459b908a236429645598bea0c7c105448b966e122a246c4851355122e5c4834911c903c608280f10991112e6cb8558852b166c14a43739f263e541b9848d0916112a4ffc30d11f127f600288708ca319440ae80f507cd27ee5c481cd11c9035e06b80b7019e067223dc80908f5226615b8f8a9027100416d898c848f091c122459b9372166a399c733102521de76b8ed9113221da4e4c85d0f551f066cb8b7d1b561ca44e4438f96fe02541c745a5928616943e049f996fe02741c740d59a7e035469e49f79326086c70b49f59e463c944f7c3ad076a2e4a4cccec3090a266248cc9191711252e5c48549129527b66d581791b5115661d5809f0ab236f24f5ce2304d927a671888a68acf0edc2b349e79b8e24fa4f2c7110879116e22d8dbe89f317e427c49e39dc2250a4f0c035034d261669f8d3d019a2614111c22310e12776302855c93ab0a1c2f849cd8b7a23324e4c461075501460e281c70405011602280510fc9271e2f88436938b0d243a349bf806e00d428644f98e6a13e23c7c69f14d61a2c3c7852a843f166410f41eb83b207ac20c41f783ee2ee40fc49bd875637ba40ec80d103926e61d5846c936f213c5bd49b19bda26aa4d6c9931c2e0eac17281a093173c8c79287230acf262c2b3491d9e2e246e77089431e0d1aee2dd84c88acb1b8c35d42b59236001421e426d9b2e1ecc13b89410d7e216c49f8df3123a38c445382c11d9e15ac2b788a50aee15f41b68f1304da1594391895d1d96068475b82b510c926ae7898e050e1a38c445382c11c02385c2bd8ecf1c5a3b9414d893d1d6e16044cccecb0ac9264e6f786bc92630a6c6f78e2d0d7b37e435e8e0112612646716829a857f0eac6f78e008547207c2c887ed1f163e6c23182a285270afc149480b8a7e146c20c425b84b6224238ec0a10489130e5c2852501e6130c211845e88bb117414a46bb8e3a202a2c5c5910fda1aec2c5498f9f2629b47ca48359e123c5c41a8efe84671f8c3f487c3172a08cc02348138d4a204a11cc04b040a170c11c4445888a080a4c6c34907d202741ee43fb84be0fec4484987840a25fe30787d692fb203423e8c35055125ee0258122926f24dc5c2497987da08d24b9c59d0b3d25b641d87d4836307240d883a087ab0ff41ea496b90b225aa429c47900491cf6429873c92d729e452c48e790ae) (q (ReplayFast.packedGroup 6 0x18ec05381ab033e06bc59b8509092a1d2c519419d970e2dfc0948115038627e208ac11516fa2acc4278b7a822b281c5c386ed11362e2442286f716fa2e241ac880715661a9c5228113022a1dfc59b829708420672522cb8716fa2e241ac8ab30c7606ac0cf8a1d092a1d2c51946f7970a12cc20d8936833b2dec5be86a70f12171c27b86f701e205140ce4a3988361a1a519cb7b0f56158c23f4a2584b21f62503c89b0dda2df45598909120a18ec4db49ff934e269414f499396fa1a9c37181cb8efe072c3c342eb85d60a4a376c993170d17be37687110bdd26b610c80a6915f2e0443e88af0a5d264e51b8b8892e73b0c242897292f3290440a41cb827a072a4a1c0f302b521164a58c03170d10e65be880716f618dc2e38429124e10e23becf25076a211235bc6b7170d1c7e6f28df9127e1ac44d64477860a1c7c23b469384b21df20e5ca5f03961a4c105489b970e01fc5c4441d85ea107424e48418db60b9a378cecb12351af624c85988d6f0b8c44d459f85c6224a29ac53512f1137e303878888972dec695844a899f0bd426f407f80fe2e1420d84b3126d125e1ef877a82f32dec406887d16f618dc4eb87f50b8e281a061c1fb093901fe5c388410186125c7d1807f02f2167a13ec26b10cd01fe13e848f092a10cc21884db1d86136426684d3023e19b44b083f9060e071c02e81b91bf219b44b0830707a611fc03f83ed044a0dbc1848ead090a1ca479a8d9707160e1c5bd8d2b1e26202412b846913ce3f3c4058419076e133c35b8de51a3637b4156809f0d791ade39887670be5167e2a68349052d087e46f821e89832cd44818951061a087e37880ef0a5905e65c384970186210426984db156228dc0bc8861166a283c34f86b682f328dc6fc8a4b1d5a3e8c26983e109b612147c28ec309b213343948f351562365c1a484c104b2136426684d3023e136c24882f505ee190c3dd85cd0b3e2dec6958ead097e37e46cb87b304ee1ca468d86bf08d2279c6f98e051c3605e43e08993114e0b046d58a371012002c2b885771dfe1cc412c8491080e190c1a48f1309a60f847c284d9099a3cd47e7829709fe202c2b98b370a420edc7b9831f043d167e6f28df90e52365c695825708d2279c6f68e01069209643dd866d00ca14a47898ead090a3b0c79a8fcf052e13fc40583870a420edc1eb83df044a385c68d82ac898317a423f84bd097212cc1fe859f1a5608946f2825708d2279c6cb87b304ee002c2b88df11c0a386c2bb8ded09663dcc1a4811f1f9e0a5c26089ab0a7e388c1fb88c184d620c23ddca4f0c41087e24c87db043d167e5bd884b163a195439887d7101217d43b0887b10fe288226fcb7f06ba27e20bcc1fb0a86124408f81790f761f5c1a182050c76012c26f80370b3d125e5c380c3092e210424a842115622df45bd8811069211fc51b8563136e1b342e3828b0c76012c414427d886610c413e48298c1a13d21cfc9db073d19062e381228c0b20541864497892e0d242a682968bdf0c3449d427d96fe028413e454f81e217c224bc0c310822e1c4a58349156228dc2f7854316fa125c2a7884f16f5125e1a4874b156228dc2f7854316fa125c32085c716f5153e40386a70d9e18ec3fe86050a9e1dfa320cb7d100e190446786cf061a1ff403c84550a9f2cdc14b449795621d2c2f7825916fa158c23f84970922153c4608a1c8a9f2df440386a70c82132431d82130b9a039c0ad854f13fe25522f7cb7d100e07ec23f856316f6171c2f7860d0c5a13d22f7cb7d0b8e21ec2f746af8dea07741d041a38762068a2f7c79b0c7610a2061c841170e28e406185ef086210cc336848f092a047c4b081b907f117be21984310cda0d2455884d30842035c247841b092a17bc08f8a3316f618dc4eb880912c20fe410981c700ba0dbc194860309fa170c3fe82050d4a1dfc3c48b370c3a0cc44148a54818721045c38a3901861abc4da887d163a212c0dd8a45037219d42e68a248d5f2e1c51c8ab11082212c26d80c3163a250c398834910fa0a5c59b8b7b13ae2024357831f0c2a0e9c5284a5793ae20242fa8a5294ab17c44344961805225843b243a98c6e0ea2529c30d14a21852512c11f093a289425e84b30caa0c32528c5bd061d250e43e811f16fe1eec4fc81d303aa11bc5bd81c30b9a17d44eb849d0ea2228425e86548187030c2a68349052d030e5c38841136a28e426d887d1466096426985ef1d861364266811f10962ac46fc8a4b1d5a346c4a18f1306920a5c59b853f16f634ac31b89d7101226bc42a8b4514a212441e083cf0c86096c50f87eb018602f445e88a9115a170c36587fd148d028e79480a294a312146cb87b304ee002c6f28df10ade381439486bf08d2279c38685770afa37b47008fcf1f46047c24e8a25097212cc46f88dd11b20edc4228f73087a027c70b846d114e16641608eb7089e3b2c2c089e30b0625f478d85b90562162c0518f291e2e3c1c77f494390fa27444308b35141e235434f88df061a0c144a14a4f81ce058c0ad4a4d951229942874a4b85c61d22523c69f0d4a0c344ee8204948b039c0704a25823e12743a48a2488732df45bd880d13ae10e242dcb7d101a216a521c82d1d9d28fe01785568b8b17145be46ad92ee1ab251ccb7d170e28dc403884115622dec31b85ef0b8e213c51c82e683cf) (ReplayFast.packedGroup 6 0x2e241a482eb08362e14219843105de064c5498b81080212c20c9c2eb086610c420d8b850842147c4d28997133e26a461082ef080212c45c083711096118c5c286191702212c2388b7b1012064c45b84f486e30dc45c042eb85de136c1bc88ab0f5a00f42228b8505d615ce02889b0888b2dec28f82ef09b60de445581330f5a174c4d28997135200f420082eb088a179c33684b117022024425829700a2098459b8573143e0dbc03086ae8ba712f42524215963a08522d3c7fd0fbd147e1a4874a84930924122434f970a17c428f8719069d08565c28a9310e900f601e8b8880830854020820885130dbc14444f189e6307c278453786d62474794447197022214238450391f61ab2022c045041112c633683e907b907761dc81dc825704ac2bf44a7859e261a248c1390dc1118e36e8b8087f70fe425343998e52279a18ec07311a50bee7d1846285f31864102403d807a2dea154c78118721e0a130c1c700b901a65c2868914d6148a030c061170900f601e82ef1389018634480610a0501060358040807f01a42198490807b202401f803d083601a4219866d05de198c2108961170a2e0454989b50c6e18644eb8175135206fc286852f0b5600dc0c98845115e1f2c10985d307f1064e5c28a930c1a181c3e585f1036625920bacb81136a18dc43e89ae807f00f421980690cda0bbc1f4803f060e10041ee406182ea064c3c0403d8c6e198c01e89a511822e1430c89ab007a18dc1a489a511822e144cd82ef0cc6136c40984b714360aa201ec3490c96202414b8b3705de18dc33184db007a235c48c88c1168a2d2c4d4899f132e129447584bd170212c429786a50f0e18742e5403d85de2e1430c862313ae0d24177840107d20f7404b881307f62e1430c8809052e151429f86370cc6136c37589a9132e0de425286ed02560be417d84ab0002018418e8479007a211415088bd06de18341cc82050b4e159c1d08537143601cc0e1826101751bae5c286370cc6136c25b8a1b0551188e5c08a930cee12c631b84b1133a267c25b882a89632e044da83490c96202414b8b370c6e198c25889a91056143429787ad038607140e385ab040600041028a470e5912c632283bf135d098613084ec8553202431b86450e8a18642f588010ffa188c2d385c3055208e425281230dd617c425849ab97022a4c46349998a8a2e4a4b0cb8517022a4c30c88c79702313c48480a7077211c2460c573123212da45fca6514ce2752422c47909e920c608f88be90572e044da86630a2215cc2068b85118e185c357868910551bc658e8a20896f070c404864487cb37b41f2899088e712ec23943fb896e0fea150c80905411bb626d87ad06f21b860998202807f00fc2f6449588020f72248c66d0611121e46f86e08903385c45342a38b062504151445d94c230ac52e407f80fe2e1a227cb3514010d661608a1086633b3c157cf130dd90ab601a83e9017d0a0e1b785f283d71ffc3c341159e2e3ae4378407f9712045403f81eb050637e46cb87b304ee002c08a84db03d612ec5c084bd09662e144258b8900fe2ac442289a3189e14bc46c8103087a15c447d8359091e0a5c29f8f131f9e24242428fa31d5a12e476184d309b213345e48729076e346c35f8b7b1a5611a44cc809f13ce379444b8def1be611b470384870b3215dc453882d1d6e15f42278581055e23fc22e8e2313da0274418428389763ab46cb87b304ee002c39484d309b60d64247849108fe346c35f846913ce37cc2b78df91c0a1c342bb8f35170212142598b8507c23e8c7b984b91d863e1426c84cd179234ac1fe82251f9e0a5c29f8389076e0fdc04f8def1356388c04e88c083d70c045198b8900fe04540f5884484a7103420c41eb855a10cc218849506b22f24336896107f2071c02e81eb11f60e2c23f41eb86b20ab421984310cda2f2424a896107f2071c02e8259170a2ac426984db0842035c7b98fcf1f46212c24283e11d863e1426c84cd0e52365c4058b7b1a560d9c12b846913ce07ac5bd880906de071c5c28359120a269c240832909fa180c6158b370b8610643fe840d0f1205141988a4483d73cd444d847f07a60f5475683871dfe0fb45c98047044a10641db82530aae07c40f580b51bca0a0c68d8ded13da09ac4f54a458be214f2156cfcf1f4612141ac8bc91bf20a5c24e8a4b0c863ab427f82f705ea190c59b8359179209643dd85cd0cda01742408f3501b6148428d84cd09b20edc26d8ec31792134c3948d97070e34ac1eb825707be11a45c9822513ce094c0f88de51a36027c44b82ac890324144cd89a716f6202419485c30ffa029c35284809333275c43e8b8510962c744cc4a339712045403f8bc9083614941ac849d0c8613fa503c3df07fa0f5a4e6c9f30d4a297a4cccb850e62202442a85f514a6195440a8a8f0bfe170c314494390fa1cc452b489b94960cdc21884330cd9211608a8b8916fe046c1c648439a3634f404f44cf85ee133a41acee50b0120862428eae8def212c49b46ed97023ab42428eb71dca16044cc45b989661bb2157cf7317023ab4157897312fa20d478d85890b722732376c24b128512367618df917023ab424641af90862df208ac11516fa2acc4278b7a833b12f425d81179042143208acb7d022a067444d8b8906b21d0c5c381170386211455986a70d9e))) (q (ReplayFast.packedGroup 6 0x1b941ff804b102a37cc066885d061a381404f88d11c36225c5578577114e36ac2be86bd066100ce6f2834b04ae113413b800b1bca37c42b78fa3170a0f847b98851066e2e042428ead1d860d2479a8df915622abc2518dab10560fe43868ded04c201942bb8e0106de15f42f9803301da08a40fe403380662e14535879f02f6291c0fb4033905e033401988a7125e1bfc495833080670cdc5c084851d86095c2268277001637946f8856f1d5a20ac38685770afa37e46f68e011b560f840fd8f351e2620bc06687db114e24bc151833100660eec2438a9305921b021a5c0d7069629ac481869f166e297420c885d081a26ac102434b84ae113413b800b1be215bc5c08b8510963dcc2428ead1d860d246fc8717025e0d2c3868ded0aee38042be836d0b12095c2268717025e0d2c6fc88971c2e20bc04f86ff087a36ac6cb87411495162645382c11d9e3b944a08f1b0b1220142c5881f1e5a0f643ed86ef11be20e41fa846294971a9c2224a47881a21a2417c8971c2e145449745278692281c1e983d107da100c09481c1105e202c13587cd1725090e316863117121f2431c87cf02520bdc08e866506ce11e4193885d040a28fc293824312322e1251fc4210bd128ce31b8b7a945b12e42568b890c722dec31b8349049e281c516849305ea0bdc1ae88670a1209ac4cc485185de2142516c34907a2100c09481c1105e202c13583f69443109c17a82f706ba0eb22c5cfa309a6162a377c8df0ddd28465c089b5022d0e8e5c382ef074514ce29980730179178636485e092332e2420d891887032cdc2a486a50701283603f84a294032cdc2a486ca905f092c41747ad970e0bcc3d644d3970e134c21384a28def198c37b48ab91560e72188cb7d0b8e2abc18849fb9712109c4a549ed85c620c24ccc53f133126c64d88b888297052c09f8780819f033c05c871716f527ae186830e93c3051c09f84f08cb308142e086588633158c18c832685230a446de82770f66365c5e58dbe851b00dc14644c189822e020bec10302f9147e28f8b828c93029432446eb85b61baa44dc89b170d25fe5108b848263004409845738ae62e22211c4231711087e10f8b80926b24d45c4463d90fa07ec1e841ff83fe18f22fec9f10bf91f564f887d484bf097c5c345d38ba62e1a257c8fb095d0a861508b7a906320c45c3447385ba11ca42ac80f10a925b65268b848cab19545c243ad875a2e22492ca4b170d240647e896c8d8f24945c1447188e22e0a278c4f116f50bc617886c690eb24044bf4575815215d21fac3ef07e90d2e43a882a8043008400e81a0823304641a5820288cb00dc05e422f845e2e0a0adcb8705ee0bd41e58b890bce06e41fc402388ca008c0ad43c3865a0f0c18749d5970e0de45e284a48c8b2e14535864514bd270e0e1840d09fd26ae33f886888832cdc220498783862cdc2844973962a2c645ca49658c06082a340c1fb10fa1d245c0441788361a0202bcb7b0b8218c420b40238046015a4b0cb870c56221a4acc0351701254e25d89e0904b2094101491d90122aac42a48eb97120d244fd48c18dae1cc42f948af823e127a44ecb7b00961ea2443cb87097a127243ac9e709ca1b92435c1290da22dfa28ec87d0a39213620d861917091f5641e87d4872b218c430839490932abc365484585ca06821b5cf2b06d50ed651f820883470ed40d1481986e2082a36cc0f50d1a056a323c11f0c8e2df2351cb7f0c76156a324c6a30db1138632487a884bb2e0443e889c809f1384479825c8087013c0218396826304c440c482b889a2df46d58db307311c366f68e070e191666557895887d7270c1f542a39e6a0f5c1f48eff17023ab424282c10afa3b3c1b68ee5054510765c3811f09661072019cb7d0e52365c3d98dab1b66279c5068b7d0e5236ac6cb8de508da16645bd8d2b0e5e20dc066803282ff048409f817e90032dec2f888bf0b7a13aa3eec98113de2624516477d8efa3c8a3e6cb87023e13343ccc4ad093d1e2e266849e88871e6c2e4417d87ce143c0be844286633b0c41683308cf707ec296464582da14f2095c065025518f63cc85ca8c3f3ab44b941858d520612308cb831212187a2fec85d0bf9151e1cb856311950eae12c878a8657221c31e41698d7e11346d989e708c20eac5068de5065600cc0b485988a6b070c0e086448a2b20dc066403d85de00f210ac2151709138636b88f504b912de5c08a93022d12be43e861084bf04dc24f403d807a2e220c9c4af04be14d2095c0f30f9900f601e857f026604e4165803d032604aa1f1c8fb12a5064e29281c3083613fa095cb7b0692064c4e28637096e00f409583e30836145409b809d10ce19ec13582730802138228ac03d03262714095847a89c314544354405880a151c2704783970a21243ee403d807a2e223bac25910991c2e0dd8df88ddb0db42c1417587f2192a01ec175007a10c421986ea807b05d401e840106920fa41ee8293012e1bb2375c401069212c2341cb850d0627cc1f345d38026005c2e946e1966200222e9c4330dd905d65bd81930dc2174c375899d02e91bae0c98637170226d44eb89ae896f070425b46e1938a2e2236ec66d07a51ace5c2868914d610da311c26b0d65174e5c28b811096258228fc8c70d5d11c647d8b1512ea2492222c70b0e110bae4f887748327) (q (ReplayFast.packedGroup 6 0x167635388488af7005c007801317120fe4500456b93c615ac490859c8af32dec317860d108114ee00a80130e39130e0328774853b2e1400a829d098514ce186830f155e16fc30a41eb83fe07ac19645138ac6275c1ed44cb88662532230c41f0d0d112e5c286850c3510fe555880f16961b82004c80d16962cc400442ed89961e62004caad001104c610182ed005204c21c0c5f10bfe0e0211fc23f16fd06f60de805c80e32e0401a84bb07d20b8c038442d82520dd21e1cb7d1b52139451243b18e1a27a2040c3f71726128c0408158873720745be431b88f20c6c19342e18f1a11b2166c8ed170d088e00b8011171210b416641df8af215ec4908ece81571e545bd40759b2e2dec69582570dca14cc0558075170d02ae6f281c1037637b47118df91c02264470b872f106e033468d809e80eb34ac12b86e50a661f046cb839b023e34ac12b86e50a661f046cb87b304ee002c6f9856f16f601d425f870b126209d41118f3503be27141a4847f0806346c04f8d3f1a7a1fe406980ab1f46226c2f487cd073a12e425989f5073e3c4c7e782e08157047c5c0833707d212ec01a80ab0c9d0e6e6d484611a36112a170ceff10bd088e08f80750e3e2dec69582570dca0b9431b85330f822034494884100ea365c68d809f1a7a199c33482e11702088c55885da84470d2411142e185c21d22111c6070c1a0dbc4eb85c70d020b9440681c30fea147419388d9087e237434d82230b9624741cd87090fd2060c1e18b250d7a2f5c1ca85130762103429d439b85ca18dc2e5839a8e17386c3858e048b97171c55786cd0b9618ea38fc71f0f5a162c00a80508b97275c42e88891195166e557884e83b3158c4eb834903b1162e5c384db0b1510a635f8460875f166c5c042e98d9a10a2170c2e105d201420ffc8dd11b607fc1d785ca8e3f003c00b80508bb72e1c4ea81df85ea0bdc028407580ea09e429986bf0f8101d603a85db1a56095c3728533170e106c5c2812d005210846cb81df097612f45c08a210a1e212c5c141d7970a211c534850e80eb176c69582570dca00a45bd8d9708d237940e081bb1bda388c5c38df9132204b470080750e3e385c002872f0e2e346c15240758dca37940dd8ded1bf201d470081d7129d210e0c887088bb701442188b868737070450b41e59bca07040dd8ded1c4637e47008991056a385a03acdf91b2e11a43728de50e3e37b42308e011b5201d470b40ab9b2e02ac42141df83be07940aa42e583822dfa0ecc5cd08fd01d670682e503b2176a036c06d00ea0e6a516c1e503be1772512cdb313cd20a65bd804b10520812510cd2b16f629ac53487171a36027a50cc3e90db924c64f481c11c45143e2878b848a6707040dd8e2312610e8655889d484e32e0c1d083eb0a6509a613482711725281621081a890e721cc5c24a019712179416949ab970623ec1d049879c0a386a4c1c7fd027925ae5c2861112fd15962ff8564888b1b0c222485f97023ab4160885e92cb200c27e48bb9176240a499c933170d217e7b98ec3090a3b3c2be885e9267136c16e8830925f17c422e42018402197445f436386c62e22495cb890a121a9c500491596f617c445f8a0484232cdc35482110e59240e5bd8809124d24061698b8883ef16f40fb48d596f602dc2de87f11199116655884db14b22df442c863b08b105165bd861310120512459c0fb11a9051612889d3028a2592457c8090c261bea450cb7d0d3a216a44bc5ff10d103f607e8620859308141dc82c88a1f143c6128522912712f425d867117011a463488b7a90bf3b9449942b99562128a14cc96b0415012614c82b8804701240114839956227522aac2dd112505b60b688b282e305c42aa482f96f6203431b8840905708242ec802f034d1fc609184eb020e082a2adcb7f1126156a39bc56313ae0f5a075c0eb002e01442928048886b10d439b842e8fbf2dec4ed82a08fa722a429784bd0bb90a4e14e82928337201c0cd43638a920d8a3e4c05108620a5a3aec12d05d21d7209ec787027a1dfa3dfcb7b0c6e275c091478996f6171c21a45ab8f12261c3c044b78b5612da2f0c091077217823c9cb7d0b761c3c16b440584e2135c202474194f62862360c60b12ee25ba35ec5f5063e0e9c49d46999286202418f458b970e0bb41bc425196f6184c4e988090c6e13f211fc1c1047d08d612882348b132c743c98983150214ea293c50f097a22ba28bc11f144908f6237880704790ffe25e8ab109450eee1fb84a2869712f41e242c98fe21f52151c6990d8909f6171891484cb07ec1ce4243800a1762019c6390c4a00ca0fec4cd09b22e4a019cb890f9218e40198b3516f618dc318862d0fbe113c309820510a2276c0fe885f0d3e2cd40fd82e317022e0c167890112de28f44bb88a0845310842ff8751170907f65bd8639171218dc29341f791be0c3a0bdc433060d00ce5c48a33069218e44288a2d0252093c19b8a0717022dec318862d048600cc21085ff147e13545c282f5099a1364132851706ba09f45c94033945a28cc31c8b8910a20cdc5c08b7b0486346c695862d0c620d241278f351dfe2e0c7e78f130e521f243df87cf0fa604a429381fb05ea28841ae8f8512322e147d1803317022e1442583e11ee6095c22682770016346c2428ead1d8637e425f85f5042a1ccc58e85711b2e) (ReplayFast.packedGroup 6 0x3dcc10a8075055d17b65c386430e9d0df65c3811f170e00fc321839c83af0de4166837d0842075a28cc6db1701142e27c85eb040911265c18b7b0b8616f45c3811f007e13e432785eb040a18641c08449170e00d425d8a2c88932e042258991083612cc2248a0c89bf187c2d043539376142a07dc7d30e1624c2077c0fb01de1462151c8af05450b563c884de807f11e41a98b8105aa2e1c2f68b81170e0b8c492803f06010b5616a85bd16f50b565c18353170217ac5c38b7b0c6e170c08f84f9040a1a143998619006a12ec46282d5116e1ed43db8b81097600d440487310a721f0c0c8878f0416088403885d8918b2e1c08f8a0b0a2122de58e86b50aae17ec0c8878f0415008601080cc86a72e1c1a9467b89b6047c1a0884b136a19ea1a9c3530933153423c834913da14240dc83f886a70d4c2de8b7a86a72dec5108b8312520d4c08f8729068212143988df9089a171c4048dab1b66279c3e987e90932106c259848b0dca030c35e4499889a1ca46d989e71dfe0d047618f3508d612fc2b883e1042a365c7d1889b08523ab44de85771c0215f42408fcf1a56346c2268db313ce10a44de8e011ee63c4c7c2833110be0a6c7918f2512ba261424c48978c7a14b21a9cb831442225c4238b7b06a6112c20d86e4889717ac32785c309f217c410285ff0895225e43e89b51096232445b88c50c2224cc29680d90bfe225c4974929970606ac5bd84a78e62113c25348978c9e2dea33dc0fb01de19ec49985188cf724cc33d82cc8d3326d44d543538b861cc42de864f1012250c34c85f10d160d4c59b848b0c1a24a444b44d3879a134a510cb87084e0eb2500cb1d10961a5c4da88fb06e21ab40f149ed85ee04723acc75909f91cf6053873c93c72e144f9844a84df09bc127809d039a09124e2c0d703ae12f433249b3827a082a440c8811379243e10585591366205237ccdb3121d049e23c86a90df2049a070c0e701c126ce59b8928882f0bbc20b46f1879a12cc37881ab170924fe1778968905b278c41646f1970a212c37848a79d6e229a253c5c3094d24de4de88e4914f229c49f406389662e2420d875500c624da3a7cb8708361d3a4c8c349171125f6210874891ab1a2c43447bb85fe1d223abc2030c560eaa3aac8d5171102ae40680aa88eb1d543ab85b28437086c4324461896a3c4c78b4125970e004c007812508c1031623a80c50f7600dc08b49758fd237943864969970e136c4ea45d3970e0bbc2e948a59d6e2292057c0ad014a17fc057494f970a27c429e4947801e1794070486b896624da3fcc88710e51d465c3841b0ea1116e23689b90ff2116a09dc13b10d62df23fbc79b0ec110ae21587f6878711a41e18d968c5f36a4317493f93ee22cc4908eca922f04a412582448e7b0ee439e820491d715341a4839690f32e242a688ea8ea32e1c2e687508eff2e240dd88408d2313dc3488a228e832e0c05383f2821b29643a0891682170434085877e88d311a44f3893f10f210a24a0c66109f924a6206841891ff23fc0d089b89223086c3cb490f8e52279a486c9cb136626ba38ac7291371014e4a980530fb115263448872896f12dc5c042c38a920b0a23bc9750e2a11da42dcb7d0d9e216a481c9fb170d23f606c8a1091db2dfc367890c91c710a44dc46db909626d429743198db60c623cbcdf913711dfe403877e8e4b29ac39287968887110c10248d580a2210212bc25713ce24fc43c8a128c5f1fd46d9893f0786365c50944e58d7e26f46cb84e50c5d0ec62b683b088b3134422c4381815a0e02097c7f5025d22ce7738940905b3b9c4be45819dce16020efc82d03bd229e4168ed085830b040ef48a585823b42444ce19114d213e70c899085230a446f8482b852237ca005c291001509de13b8df08fa709dc6f9446b84ee002a04fc09f08d511b604f846c8d7f027c6f744698d7e11a2226c6bf0899095e12b84688eeb1b0c3ba47c9823620aa230c461170d1d1605988d48e870cac48145c58e8a1d0c2e2419b83362dfa32cc7c9171119260258658815f02bc32446638fa62dfa099c6631705038e09980e28a77075429d42ed85da2e1a265c12509950b6651c8b8685a70b4c5c4429385b20a4a285cb1b0a15211e1a48b889083238c5c4481d93da2e1a2f0c0a50bc10e961d28b7a86372ac418d480f88f211bc27545d188de0dbc27b429d80220a720dbc60d0e8a174207ec1b701f903ae00780ea86332ac418c45fd90f617f2175c8fd05d50ea643e89b5014e0ea23eac883121e1f521d8c56f076110b6127842c87630ec445247f584ae11323f4cdf9097e261a3e0cb7d0d9a1f023e9c6cd08f91f065be880d06210cd65bf824b0669187e30f8b808f7711d448880c08f5b1b4434346e595622abc3728b7c8f3314c4557849116f90c26171830882570054006805102551e56437836902b11e3623187d289ab1eec26a4775955e201c525472f96fa2abc2e243bb83fa0eea22fc07b08bd166e2cd8b7c894b17a4252863315621b8a38fcb7b0096251a100c20106bd198e58e896881ef198c425830081c7038c07b843308211c7605b80b1100e1a9c22245058a0a308427646e58966047c26a46e196f617044068690835727c42e481ab051519a645988ca8c9f1cc440485f48c5f1ca45be45a58b4a278a30ac6970d5d176e5c483490831))))) (q (q (q (ReplayFast.packedGroup 6 0x3cd419283e106623dcc09b8b811d5a121404381fb0186099433c87cd09723e8c7c28d2b09b2095c3e987e90aee15f403a85090a7e02745038248810f2e045c3803b05722e241a9834903522dec4048731026e0c941578331046e14442848b370a7e151418f83a7061e093c04e8a07048a1cdc1358087077508de1a988090c9e0d24398823703a607542e683d10a620d9c243876111961af42f8868b088229044344353813a214215cc03b013a18945c4834916f62e1c1a9847310121cc434089d7007604dc19282af09760ae44658857119e00cc1ac835300762e240e981d506f90d662848b37063e1fc21a9cb8900760d4c1a481a886a72dec40487310c9e0c945c08081170e00ec5c482af0d0200cc198835313ae24744238629061e2004186868b063e110443443538cee00ea198cb8700762462195c4a9099a128a192c03b170a24645c342498c46092213dc92d118d09b642b88d904f5099e219894684bb18ec23e421d9d5a2e04761848506b107c65c089b504b900ee5c1803b043a2e145bd81f11712226c30c88090e621f9c28286c90a1508760f88b871712106c2fb41f1970200ec10e81f1171215345c3841b0649087610a8b8283e32dec5c18809170e047c3988b8100762e2401e8215083612cc06182b9069221040e381c5052e076459b86ef0d7903565c48657122500ee5c389fb0075034e44788950a1d00ee01d8b8281032d141a9403b971200ec44d867b170e2e1407b8b1d00760b8c4be88150102047c25d866517120fa41a482af006a2dec4eb80d313ae18dc5c28b1d102a25b443e88cf14a619cc46d807d06a61632069c30311ce17b44eb8637023e12ec17186650c9e20243d4820b0fe221c43a2830f01a61a044d482190862099c33682ac81a70cac45d4081926600ee33d8b85163a0f847b98b7b1f0a365c5c3811f1f9e2e247118b811d5a212c01d8f3506820d247618485010215342bd82af01a607ec43f887b08fe3e8c3e6856308060ff46958257052e108421888150dba0fb477f821d101220a44e283430e2e346c6d5826c81a715ec5c4854d06820d245c28b8110962c74069857b03721732069c47f0ac60c3c14b84210862205436e830d0b9e17ec4f0813281032e1c5c4803b06820d2479a8ead170219ec5c283e11ee62dec7c28d970f6611ac3948fcf1c4637e425f88090ae20cec04081fb10fe21ec23f8fa30ac634ac12b87d3091a26f45098dab0b8e0d0c41440819c463ab46cb87b308d612fc6fc857106762dec40487310c9e2e1c5c4803b06820d2479a867b170a2e044258b1d07c23dcc7c287291f9e0cc47118ead1b2e1ecc23584bf1bf215c419d8b7b0c9e2e1c5c4803b06820d2479a867b170a2e044258b1d07c23dcc7c2811f0e523f3c7d18d1b055e34ac23487d3091a26f435f8643085234fc69e80d51b56199c0698aaf0a8e07c4040433188fe158c2438d2b04ae3e8c3e9848d137a284c6d58aaf0f5614cc4bc86bc80eb365c3d98fcf171201d407d833083e3108440a408190162e2414b85110a8a14840f88080807719ec5c28b8110962c745bd8b87023e26d422584f913ae21f401d839502b6112a1cac395084225b440a807d0b110e564c88b890a9a0a5a03ec5fb168a2d2c4da8637134a208c26e8147027e259201dcb81136a13e443e8b7b13ae264433d8b850896212c58e8b87023e2e240ad8605084220542c4870b1562123c01d811d005205ac2ab403b970e10c443e854d136a2e144258b1d07f2179403e849900760e52385cb8708422e142f58b81136a275c31b887d135e24240ad835310962c7416685270a32045c4bf88db01b21632302cb850bd626d44eb863710fa26bc484815b10962c745c3811f0bd2221c29883690caa25fc52980d90bf6278409945899702075c5588a5289f32e0433d8b8510962c745c3811f09b613e40fd8883110a0b344b544f99712112c5c089b50cf610045c384db170a2e044258b1d023e0bc4177893f03ae0fe401d807d11d5112e33d8b851702212c58e8b7b170e047c327880909f2112c5bd84f90cf62e145c0884b163a2e1c08f84db0b1207ec4418885059a25fa2c4cb8709b62dec3278b81136a19ec08f82ef03ad112e4eb887d123a18145a2858908960ae42108815061a0abc1874605923a21f44eb88090e62193c5c28353055e0c3c31486048897247443e89d710121cc45c2884b163a250c3778815089618a22c4c731170226d45c2884b163a12f40ce85190caa0dc40f1820b0bfe23d447980dd0a0a1f8c5ca8b250b11075e5c28b8110962c7416681d70caa2062133c7311012099a33dcb8709662e2420d841d0bd20bdc3aa45ed94160d122e9c69f0e4916963948d97090222047004547861a23e410543999d86290c1cc4395872a151a280c8091051079e46081e709ed129e75c8ecb0b491126707879f1c1910ae05880b310ed006e00c801b08550e664fb8821114d0abe01f8b8884db1afc136403f807e06ec157437d8f762e1a157cb7b170e00fc22482af09b60bbc2e9811f0afe0de416684210a0210c43278a1917022e0c33d881a855f2e1c08f8b7b06fa12fc22685c71b5636cc1cc87d3007e11ac6fc857101f611241578b83094e226c36d42af897e1c2c13a8b8307c23e147618f351f463f3c44d8ead058223a42f682ae8db706ac5c042af9702) (ReplayFast.packedGroup 6 0x3c22194c32916f5116622d845884ab09545c4432b86562e1a23ec71505c1099e00b826688e700ec6d5846709ca11cc5be430384ea0c0a23bc9e907620c0a239c72911c911ae5c18b1d12ad0dfe1bf8204807700ec1a841d5966a0a520e9c1d503a61d4222ccb7d1b5611621aecb7d100e2dec2bc835c88b31ca44714457966a04f455884db0dc61c1c2f8845886ff1a841bf441388262e1a227c6a7155e1c22134c68f0f5a285a050c1030141091e13482471725112e5bf87fd046110be4b9842e888314045bd417782ee285221ccaad10a910563cf8712852b29ac4a441a59bca2e4c11281a50529072e40386a7155e072a1e8c1fb10fa0f4212ac41b1271006e78b801b1235092e7068e0f094210f43d2825480472e1420d81cf11ee01ec25980f30a4a0704094824b0045104e315868687d72df439086ba87cb0f945c143e79bca1c8c4ae88ff07cb112441b87da87872dec21c85790b950eee38189b2874f029c4ee4395970e2e2442086430e9d0e062cf8b8686fb20345bd436189022444444435d8f821cba1acc4a71e0d0cbe5be8aaf0d4e0cba153cb7d0d3a0a9a19fc1ff067d0d4e5be86a7155e171c408832e86a311341e143359dfe087204ac431086602545bf423b8c02040a08dc02b16fe02740158b7f02360cd204ac09504750cc65c384ab0f150ca63038758864b28941f242df881a209a070c3e905be0f7206ac7291449034e78b842b123500ee39480d280572e1c08f803b170a00ac5c480d50e9d00ae5c3803b170a00ac08f857e80572e1c01d8b85023e0c940158b350e622dec5c3803b170a276c40481fb05c62e0407086e508362e22192c74f17110c7e1f583d286073b0c2be882105810bfe2d68f98856f0adc2c942b98fda164a157cf1d1e5d0a8e78d858685433c6c797428388d615c2137c56d0ae10996235856e8017002c2b7425d8ada15ba124cfcf091108ae7e7822a84873f3c1b0406380c62e12119c0a5070108c612e8b7e83cf25c423b41e3927e2e1a0e7c86b170902ae0558b7a831322ac5c3417d8a0a2dfa0b3c6890ba504be3d38b8681c70714071409f825e027a0b2c1c5099504ce31f85e0826304ec329412f88d21afa070c6ef054500ee01d8b8681a704bc4f340a18d2e078a03ec36d0b0901d61f783e9096d00ee5c4802b00762e0c03e842100ea03dc58e82ef09b6047c05082cd07ce1a145bd887512660d041dc8a00814300ec03e807512662e0203ec41b171101d65c4802b16f62e0c43a803b014210c421982af10c2047c069803b08422e0c58e80f7102a00ac1578b7b13b6028431b815b01c225b403a807d095d038647d80f7023e218458e8b8107d200d425d881d0606199422b88cd132a062447886ad1489034e0708421163a03dc40a886116f6276c0fd82e311960c3c5c08aab11be236c18683050bf6182409984f11382080406940e181c204c433286f1041e06e41fc40e18cda0cdc5c0403f91be0a0a01dcb7b0142038449f802b10c2047c5c4803b007e04c429882f705ea0c1c2f3413193b60c9a070c925170102860158b8317121cc45bd89db007e113c0168b7b0fbe18e402583370db5021e23c802c80eb274443e89ea8077073c070402d96f618dc150402b970e021c0158427171100ae5c3803b010e2e2420d8431086600ac01680a1066e2e0410a8b82805b2e1c5c480870056213420d8b8500760abc2188433084200b45bd86371012025449989d7124e0b9c275830f06de041c5c18b850d1a1f9c58e87830a161ad410781c100e6080c1658528805b021c5c38b89083600ac5c08215170500ae5c3803b005620fc5c3803b010e2e2401583531d8610cc21880a106923cd46cb87b308d600cc25f813708362e1415783e11ee63f3c7c284211e262e0475684850bae281c6fc857116f634ac404864f04ae1f4c3f485770afa00b401d85d7170e021c2188b7b0c9e202421980a10692281c1278b810e62106c5c28421026e158c0ec873713be273c1b383f50c7a075402f853b07da124c5c18273163a212c121896d02fa237c54788a90f1a14b436b823301ea03fc08085510ad100b627a860d005a07ec31e879b0f9a1b747d1840306863bfc1f680751b5609242d2808d13ea217a016cb85061e07dc1418b1d170500ae01d8b87006604dc0438b8908362e14157843108662dec404813109760254127895300a606443c7893313ae00b4122816702ca230c01581fb05fe0b2c187805f0fe200143e4402d897604dc11881d506ba0bfc3ae802d093e05ac20a4131971204c40438b8708362e1458e8b8282632e045bd8809170e021c5c4841b170a0abc21082b90076021c5c38b89086210cc04a841b170a2dec0198137055e1084137813103aa2e041a888090e6209940f342b993ae21f40fb830f0f7e0a0e5c285f111aa0c320f3cb85010221a40328a650a520dbc19489d903cd09961a8876305060982121cb850be219c4434889318821b64121890e846f2dec4eb8828810f0c94043868d170e00ec09b8b89069206a4398809d046e204c1718337131a2dec2b186371012247415786190a621d0c3d484f51196233c306885710ba07b408385590fe219ac592878f0e4e174c2094237810e2e0419882151705030e25e84a2810f00ec35b8b8700760ae45c483531d86365c3d9846b069206a46fc84bf0ae2)) (q (ReplayFast.packedGroup 6 0x18dc40688ed0bbe14e435180a708d624344d7876b13b215a2004c09517062e14425803116fe02040158b7d16f6203443a88fb00121f54078863b0b8205f416b87e303ce08ba08bc76f0ed621a201fc77f00622dfc0158b7d16f6203431b85590b8e275c04a887d170a2e0c58e8117084200fc18741178692192a089c2af103e241c2ca82490556090c49e82fa81e30d0c164408585620212069cbc502a5013e250871b009d0346250804f889a013a04ac0951711014e453872b0daa246c40f8f1700a502561a4809480a71ec402940a385623c5c042c5910146021204acb8101a2025416d874681a32e245c08095170e0b7406880d300622dfc015850b1705034e5c2841b05261baa068cb870866102204cc2fb120e207c0214095970e00c45bf802b170202540188b7f00560f0a04ac3e905c60f4c5bd8097013612ec2cd863307f22e22029c2c511320adc0294085920e014e12482fb009f090c15540438e563c4c0694031970e00c45c1812900862e243478b85163a03dc0ee4043970e00c45c4834110262e043478b850c222e0c07b8b1d013a0bbc1a4849507de0fb4094811b16fa093c11e82ed08021a9c5bd80430e620d0c04084390c6e1e6c027842112da014c0188b8717062e243478b8501ee02741778349092a0f7c1f68813068204a4176824f0802046c2a681cd080a091c12281db0bb6083404288ea80a7193c0eb8ab109ae28d405387cb0e7a1b1c431820b0fba16ec0788690809f2e145c08081110e06a4027404380622e1c5c18b890d1e2e1407b809d05de0d2424a83ef10262e041a0812902362df4127823d0d4e10b42af87530f3a12240298421012a13ec10780290eca11e404c80431346266c4d380a703ae203c4f18ab10a9d010e0188b8717062e243478813170208545c28341069204a408d8b7d013a093c11e84010d4e0bbc16c866f097a010c0988597034d02665c3803117120d044098b810d1e2e143088b8301ee2c7410a812902362df404e824f047a205c04c405397062e1458e8b87025220e4443887305b21a144d180a7022e03740d7403196f600c45c3812902362df404e824f047a166c0688b8900a621e40e9848b0d29014e018811b16fa2e1c094859b17120d241a9809d049e08f455785c7054e254c5c086a70992060c2078b851706186c58e884b084227c450288730952221c31d84ce806300c408d8b7d155e1a9c5c3812916f60d4c2cd8053171221e43a781d3099e129c0fd848b0d9a1cb418684e511a1014e5c38129049e2e0418086b7088e1f62018c11b16fa2e144818b8906922abc3538b8702520274127823d16f60d4c2e384c900622e0c58e884b00a606045c3812902362dec2cd80d116fa1a9c5578b8512060d4c0188b8310962c745c48349013a093c11e82d506ea07340d4857b0226091421885cd05ee08340de4181861a060408981fb071e14ca0c0cb87013a0b92068c1c30f8e27e2029cb7b049e027408d8b7d07d20b8c01a883f0a26034428e878911a500c65c3812916fa0274127823d17020fa417186b7006a12ec0298953084200c41f580d703010e3e49d83f5020214b2185c30b170108a60fd887d0579076e5c18875170a2c745c08b7d06861f5431b88fb136a140c11483b90c76075c2db8ab11142076a0bccb7b0b8e2abc52989c912f5044e08d8b7d02f22e0c5bd87c10b8e2abc04e8367057a0d9419385cf10ba10d402587f709ea17e4089867c81a7034c059801a86bb01cc23242f38c1e0b22150c85d06b901be14d847c80373c4c77f8b830daa0a8400d898a808b01bc02242e585ca2e22069ceff114e1cac77f8b830daa0a8406983d882f32abc0bc42e19b52284c17080cf08b108a63ea897f073e0b241a58219068610c41c7409997020ee45c189b50252093c5be820f00520bcc114873d014e026430a820b08f212f448f82d68ab32dec4eb864085b32e045c1884b136a2c7443e86ae83bb2e1c16c86550696108440a40a19f0a0f841a8404f96fa204416a8b811706212c4da8b1d0c220d0c1dc81dd0a320284053804f10b628ec3c34551970226d442580a08a77272c48a4529806e214a0eecb811706184436389b510960772172c2e50abd140e58e89b51096140a282cb81136a220c41d86ae8913046c5be8129049e157c11e81c30bea2dea23ec2c10a511186244882d0a09046e08d8b88855f282423082ae8043119c6958b7b1372008423e45298dda229c28241159dfe04545c1448d9d86290c246450f83fa20c21a3cb7d100e1a9c5578849132621742e24167970a0f640b382950d662ccc5488a8b068d0e9e3fe83a70409142e2f5835c8a0b1b541a84501903e13e648382fa89cb217439743c396fa201c55783c2822b1b5415083e7022913761f08f7480170a4400544d99056002a266c4a31055086e49b821b0f2e213a075c0eb041112367618489091a124e410872a890f121c44f8492899725c451343599d860d62255c843079112a639a8944894f20442fa88a30386122a1a8c81f058a16441248351055511367cb82c686ff1ff41bf4351920e0bec12140d5889a03541a844a38c5e1fd437c422b9f3a08aa163cf9d058d12867cd822a85f73e6c17d44999ef63e22124cfa304910a8e41a82a289271604151436d86da0a8a246c8350b0512262c08582890f16042c2445b8ad6) (q (ReplayFast.packedGroup 6 0xfe450f85ab11a61aa41e981650b9902de7568d2b0fea00c46f2827704ca365c12b870d0aee1ca468d81b51bf204ac011802f056a1204160898f005200dc1ec8b81109607041a4880b049a0274433827304d604dc5bd852d0a0e26d425e84d31e6a0d0450383d703ae101c7c28ec303fa011c06688e9018616e423683f91ee60a6c130872b07163c4c23040b3817e1ef4058820b061a00142ec8557097a0fdc28c8a0681632dec303894080470834018824d013a2dec05980b701f208fc09b834917060404011803301ee041c2de80ff02022e0c018802301ee0d24126809d038203e4433827304d604dc05880b307d20fbc1ef83ed170208bc186880b03f60fdc02388a90aad03fe39b87f10c0613ac1b780ff10e2098415685b5170200a411483f90a0e0ffc467410782022e0c018802301ee03e411f8033069204dc106809d05de1d2c409849509b60fbc166837101de09044ce84ea82032e0c07c824d013a0704433827304d604dc080810706920b8c04141079702210419141018692027407c8101016609340e0886704e609ac09b80b103e20b8c04141018692093404e81c101f2219c1358137016202cc41f8a0717020c342d7880b0202093404e81c110ce09cc1358137097a2a4c0eb8b851726106c1954101898e07ec11483ef07da0cf40fe884b072503e65be80f903a600c40118b7b016602dc0808871170603dc126809d055a2e0408380ff0f5e0e3436687cf0b7608341a4810909ea043c17784010e96139c296860d0771043e5bd8b7d01f200c43d7838d03a6008c08080ff020e093404e80b3016e21c41568b8301ee04243888d1b0e2e36a46958d9702d237943fa827700761c34233893706c23ab44528eff114e2e04132827503be1b3c3e886cd08563b0c1d4872b1e6a121c48d82af03ee2e0c04e81fb04521d3c1f78f73025e0282084c349170202742b183f5112d040607c803116fa1ebc1c687cf03a6008c11a8b7b0b7602c4059820d013a13ac2e8834907ea098408081fb05c617345c0830d17061bcc07b849b0ba904065bd8b7d0b76083407c87af071a1f3c275809d06cd03e65bd8b7d0b76083416b80f9146e04045bd8b7d0b76083408284eb0c6e0d0207cca37025204045bd8b7d0b7608340e081090e1e1c8408280f912a602ac5c08635021e05ca084cb7b16fa16ec10682d6820302741a483f50252158c5bd8b7d0b76083401882d70f26040439081090046254c5c083d1170603dc29642358382027448b420d8382093404e8b7b08de08344338b7c81070fa424b880b0662020a117c09d092e070440587cd03b7093404e81c110ce09cc13581db172504be1b4812e842b1c6416884bd04c50836237880d0625079e213894a83bb2e045c28a9310e61a0c344851e83b70fdc0ebc52107da08d20e9c7af0d860e32044c4210a45020e5c9840b1121016602c808301122e4a0e8c9f71166248424941cd8e1a11da0dec86507ca1b520dbc2770e1a261c4228a2483070fbc0c18b82835f2e0c4da8182835334ac5bd8de50436219423384490a29069e22486ff0dbd060e5c28b811096185201cc2f7027200e20c0c1b7040904ae23486b1057e3794095842882fb0a0c13284bf1bca09da0a9c30d0f19034e01b825901a621ba098c4b30d2504ae0158da8824b093403280bc8237149409541179e261ec41b583e709bd01ee47b807b039d00ae018802b16fd03c620d89b0814703f418340818a4a0952027c907009d015e48d80a280132e1c0188b7f00562dec0048b8500ae106c5be87ad0b35015e0188b7f00560f0a004c057006200245bf802b012a2dec08b8b7d100e1cc435382d50c6e12cc20d83c5024a1eb4134812d0c8e0b2c5a580f116fa0d0c5c1884b0c2202044da88070e6217fc10280a70e7a15d433e822f10c61d6c22a85f3166e2c9452487771302289a08bc03116fe00ac1e140f1946a0bbc41c4057801200c45bf802b16fa1a9c5c18b1d012a212c30889b5100e1cc45bd82d506860ee402b8205014e1f2c33e87730ece253c517845480af2dfc31b8b7d100e1cc436785b7146a05f42f8876d0ebe21a451d8454807f2dec29d835e80132e1c01f841b0012070c480403f80622dfc015809516fa00fc0048b8300ae15345c28b1d10962dfc040873b0e72070c5bd8637101a0d2420082d3084225b440a80f11696267c4d2867508ea245430d40f1963a212c4da8b7f01020ee45bd8637101a23b405389af0cea08bc4ec813080af2e1458e884b136a020439c873b07722dec31b8b7d101a23ec1f18b4b0f8a11c44d58475059221cc37085c1151207a416b40098efe02540188b7f170a00ac5be8b7b007e2e0c00483430c220ee42a68b1d109602044da880d0c6e0bbc200857b0692015c210843112da1bac336849507da03c45a5899f134a08bc2d986f5122a045c0be86d10d9e18ec17681d70f96135c08d405786920bbc5bf8b8516f60d0c30883b90a9a2c744258081136a18dc406850903a2054c5a5899f134a08bc2d986f5122a06045c2876b022e22342ff89610512015a0c0c17d0da21b3c2aa834b0bfe15420a9c611163a212c5bf880d0c6e23b432386a30ab6029c1a581dd0a0904c65bd873d040a1f2c10588630e0a16ec1c8898906de0a1c27b411b8fba1c12078cb85163a212c4b68b7f068618441dc8081136a) (ReplayFast.packedGroup 6 0x36429640b595622df440386a70dc60eec3fe8a3516f502ce5be88070dc61a9c1e480b5016e0eea050cb8511ee235c09e83bb10ae043202bcb89002200541fc801705960a5c59b864b013e2dfc4ea8c2116962d1471180010e9e221c24e8b8500ae2c544e180b280af005c5c48009002200541fc8935170a0f845c0884b095a12e47b98eff136a0b2c14b85450c9637e47c28f131d5a09646f28ab116962d14000887301ea02842c586810f1a3b0c0ee88d90496121446e87951b2e09bc3be816f0f660cec13c82770afa1c3435886ed13d2219410e872b0086015a05bc0e911fa1ff205ac6a7170226d453481b306b607244e6851901be1d0408583b881672e044da8b7f06d221f428c837111b207ac19681ff0d3e1a943ff85f3041604fc1d3812101ba27fc1f940a197022e1442589b5052e2cdc3258b7d0d4e201c50e80a116fa201c3538b81170a212c43980f5136a2684484819d0a32077431d80d3036609fc2a580d913062552050c6f507e206c4085863b0dc6152c0bb820a813f008c5c4409d844e02ec4f7831c81072ac45074079966e2dec4eb86a50466052c1bb88d280df00dc01a8a10804334ac25186b10fea09dc3868b7b0902222441b80cd1a560082026c6ab0c91008e5c380231705012e28d8541083100ce5c28a93136a212c1a781dd13461bd2017cb35062a169a011c3490382008c20d89b080472e140e08349009a00bc5be8aaf0046215c49540239dfe2dec017803100de28dc5c28d9700660d24011804b07b23c4c7b98de51a561fd413b862f0e1a2df42e3820d1a36099410587170dfe1efc04f8f3504fa0d04240821d06060db436a80a080df00bc1a98b7a809b00c40e08023005e2e1401983490842109c51b804d02522df455783e11f0a012c1ec8f131ee6379469587f504ee18bc3868b7b0b8e083468d8265013a3bfc03c84c304c206e4756836f1bf215dc417832f01ae10f43588f351b2e1204170806e80f32e1407b8a37086610845bd83f90b9a0764014806104161e0c10a40618f7e0c7c21a404d96fa103420c8345166e072c3e3834680970d245c28b7b005e2df42e38023041a070405c804b0842109c557869d14d6103c3f78b3701ee14f4206841880970d245c28b7b005e2df42e3820d0382286c025869b146e03dc5578a6b00f2103c51a85ab0a7a18342ff404b83820d2450d8b7b005e2df42e3820d170a2df45578a0514d6103c07b853c80672e141a481c1005e2df42cc8362805f093404e81c110ce09cc1358137069200cc1ef83ed10162e4c059824d013a0704433826b04e600cc1ef83ed0692202c5c98137005e106c195402f80660fa45c0884b0062093404e81c110ce09ac13983df07da0d244058b93009a121477f8ead07de06d46fc81370046346c69587f51bca09dc1328f73010607ec17783c11d863cd4017803301060f0479a82ef1d8607ec7b983e91702212c2428eff1d5a0fbc1a48031036a37e411f80231a3634ac3fa8de504ee09940e08b7b0d722a4c23181a711b2261c2bb857d06c63e141f0861900960b3c789803b0d621204474821d05460d4436a8f2507b2248c2a4404b80660fa41f7808303f60704106823f036a0d2430c8b811096118c46c8a9316f61ae417b80230a86012c3fe8205042618342ae83f91066082c50f8b3700c100be6cb804707ee095c09585570e1a02d401789bf0aee34f44c782b51316134c2be846d09023e1414d821d0e5601f448d82af06a102ce5c2841b065500ee251803b1b56033c2e387748107020c126809d0382219c135827300660f7c1f68349101612b45c94083813a00cc1ef83ed049a0704433826b0692202c0fe825e80670d24126809d0382219c139826b026e00cc1718082806707040618b8101662a4c5bd8031047e1ae401e884b013a08a40e0834910163ab439b824d10ce09cc135820d1a3634ac3fa8de504ee09941f08619016e3cd450383d307ae0bdc072809d16f6093411f8b81045202cc35c8a930c3202dc04e834907a60f5c1c3809d03820834011823f06922dec39b80b317022a4c17b870100660a5c20c88330842103418b80b1069d039613083f90b9a287c07180e50a421442072cb93009a27ec48c82971f0a3dcc439837b07123bfc3448f231e2605e40668dab0076119c239870d06c215dc160821d0dda1b541a840c3970a210205bca110bd6029c1ae8180814327ec05040b383820d245c0880b16f6027439b824d10ce09cc1358137047e008c1068033016602e407c8b81016e00dc05980b9047e00cc425809d045207041a4880b16f61cdc0da8137004608344da8a11045e126c1b481f3151e236c0eb85eb123a17c434f83b3018608fc019824d013a0704433827316f605840c8818f02ca14ac2e6867f04260c5c11c820501ca1382061c79501ce1734130836f0c9a030c2f940f9940e0f4c1eb83f703b6063c2dc815901ea039c2e6821304c219341c385c30be217fc12988688187170c3fe40b783820d24405824d013a219c139826b026e049405b89b5045e0bdc2e680e707f218840b08794816f281c1e983f705ee0bd408c40b3847e00cc04e8b81045207041a4880b16f61cdc126886704e609ac09b8023041a02cc11f80331702212c242809d04522dec1a48737036a08340e08029016e0c3430e83770c0e13f43308147062e)))) (q (q (ReplayFast.packedGroup 6 0x1f3405180231c460964014809b00721dec1ee895f08061b540428f1706b222f40d280c71bf207bc1a24077813a27ec5c180410bd618dc5c48019023e11e42de85c3023a0e9c10183f9002e0a5c29883a9166e01da04ec237124e083c41383f9081a0a5c2988b3701662e2400c820f07f20a5c2a28827081a2dec4eb880b1082028c31b8041170603dc12c811f12fa1f3405681e3110e2e0445e80f5061e01bc09980bf02ba23841e3818b013a011a059c64501ae1fc40f1830e815b2e2441383f9081a1fe2051c4b904b502265c48b7b00822e0c07b802304b2047c0e18073041e00a404d82f1023a11e43b485eb046e1efc30c89f30756020c04381e10179021e3ec85dd170212f443e81f7138d020e07a867f029a1f6423d8b81132e26a40a94073971206ec0e18b7b0c6e2e0c02089fb0046006408f865904060fe400e8b3700021a0429a847b0742275c03980ad012224244ee860d0e3e0ea403bc95112fa2e02039cb7b13ae202421d8379110e1d2403f8a11037e03742ff895080e3026c01c4041823e0e545c2402d84b2047c20383b480330d245c440038056096408f8b8900062e1407984b30a4a106c0c680b513a2010400c830701c603aa00ccb8900062e144e88041083610742b9400384a22e2400c899f008200740388b351352265c4d28259023e2e0c07b800305c60f041e78b81003e030405e846500de126c1d78b7b005a134c45688b500e621c2001c019170603dc0018b89133e010400e8071166a26a44cb89a5023e0e7400b82eb00ee108421983f90cda084c26180831562136c43086c10981020e166850d16f600b406c802e80ef2e2408f839d166a249450d888706f21abc558886100e71a7c3654071823e0f2c183817b0312256c1bc86a90105010617b80870239007e03282df0fd50076321801700a1006600c88fb170500664fd8019003a12bc5c1401d8006006408f8b8106020b8c25d897d16f6274c016861310122cd432d866501ae07542e187fd028a1e1200cc63716f5000e00181bb1711000e0ad811f17120e7400f80f301da03d44308019003a274408f8b83171203dc001840d1632028c04d811d05e200e423c8b7b041218dc038831b09c60de416688db0b1a022200fc041003200745c48267023e007c43089d1170623ec0398019003a2e0c07b88fb008209645c48267023e007c43089d1084210c433680d312ee01dc08f811d017621f44da831b1462127a03bc0a316f6033405d887d136a07dc51885f1060a19940b6886880e71a040f18531110e249433488cb14222e040d7847901b202dc2ff811d0da5000e5c180f711f603cc07380ed01ea21844e88259023e21cc25e82cd110e199426d8421086214f43368a6b01a60c140018669041221f403840418056047c00c801d003e21844e88259081a07d405180731706083c08e82f111f603dc58a8b1908f22dec31b843f017621f44da831b09c607dc1f98379059a236c2c6832d060a108429188030cfe0b9c30787ca803f1d3c5c4401d84b2047c5c280b901e612cc2ec815f0bd200a405940198056096408f8019003a007c10b88ef008203d40738b85081a030c5c485210a362e0c07b8873097a032c17b80770b99032e3328887170a03dc5c488610442274421084310a7a19b42f880df00d6096417183e9006a031c06580c90a1d037e373866881a71b1c4ac8270819b2e24206863713a6136c17882ef023e105c5c188fb01ee00f406680bb0a2e099c16689b5013e0c1c24f89d508420fe4228809704c217c41b780ef048213ca066c4db05de047c07a82cd10e5030e20684db05e20bbc0158259023e085c47780f501ce01dc06184bd097621cc1aa8b8081870fec5c44077812e01dc1838b88814700ac12c8b890186209c1fc80a281872e240328357012e09840fc8207083102ee5c0803500e2025412c84bb023e057c2ec821703762e2205cc0b9170a106c5c440b980f62e2205acb85096603cc22f86fc81672e140dc841e81432e042428ec31d5a3c4c47482a3066901360268649006e04c204fc40d0c2e050c36340678d4e2044303878080af00ac6f28d2b09461ac439481a8802f027c5bf8057002200545c483f90e922df425d8633053a27545588017000224d4165864b143a0a5c42b86a70b8a2cdc40386e30775015e5c48011002a0fe404f8b7f13aa2ac45a58b45002e2e0402b8b83136a02d402b8b89002200541fc809f16fe2754558896909a22df40338011002a2e241fc809f16fe27544b4805716962d1400b80a10376120a033cb8511ee073c29287ad166a019c4d889390386201c35380b2816b274443e80b51096087c49a80b6816b004400a8b8907f2005c1838297166e2e14292841d136209545be81c3016a115205bc011002a2e241fc8017060e0a5c59b887d13a223ec4ea8ab110c21b2c34f8b370d8a0c14305896e816b218419f40b38dc61c0c09e829881432e0c5c0884b08e213445be88fb136a2ac4008801507f2000419c8b35100e1a9c31d84570d9603a43fe8859096e01fc03389c30d321bd4265405797062e24008801507f2005c1658297166e192c49a8b81013e2dfc4ea8ab10002015c09d8bc9178a2df437b86a7100e1b8c0508b7d1562192c40386a707922e044da8297166e287405980b514d20acc0d981c9139a280c363890b014e) (q (ReplayFast.packedGroup 6 0x8c0018b7d16f6203431b8039003e083c09680290eca009c2ff847905da00b400a800316fa0d2401a836f08020b0c17683ed1706017c0e18b7b101a18dc4ce89cb13b2010458c8419166e181c4cc86a7000e25cc01f87e0808300545c08349006a0dbc20082ed170603dc1f681ad00be070c0048259007205fc26287a103ba28c40fc80550aae011402d8998805b048c27580410bfe070c5be880d0c6e2c6420c8b370ffa1a9c21c83bf005a1dc445f87c510da0b5c2a982cd12c5010603284c48033017c0e18b810692100400a8b83101603dc24a83ed035a00d41b78261022209640018b7d16f6203431b8039081a027c262804112ce083c008812d00521d9401384790bfe0bb4032899d003228c40ee8961059a155c3dc84ef09ae068c3f2406596f613ac2c78667117a159c2a28396804f04b4013405f80be000c5be803500722dec02e860d0c7610c421984210dd62e0c1458b8080bf2dec01a860d00062df45bd880d004618dc14f89a916962d144cf899709da017421884330cda002401c803506de00541a486eb04c22e0c5c0862b07f203dc107876508f213ac09182d7032e1ba408287f30ff60a14229828f051a185c1f9850d162a2a240f4405d80062df45bd83a3007200d400a883900b22dec011813b0d9a1b3c1c0888708020d2402e8b7b0d9e0d244068637133e2d145a58297166e181c30686a7122a28a202ec60d0c6e13a45c082f306de08c42ff83b90f9620f44318391166e181c2a684550ef2065421c8a2b0476297a02cc60d16fa20341a48297166e181c3538a350ac9005e20d89b10f5a070c14f8017082501065c48b7b006a0dbc00a8261008200d41b7826107f200540018b7d13aa0a8418c404187ba184c00fc3e9003b00541fc800316fa00d41b78b8307860b0c41c8023136a2dec40686370c1a181c3538a35052e007c59b805907f2008c5bd863700062df421185730f5a00740204059970a03dc5158103097a1292020c001033500e601c800316fa2dec40689a5134e2e2401185b10cc6029c5c1403980062df45bd880d0072054418840398072000c5be803506de2e245bd880d069a005410786cf0b8209fc41c843108660fe433682608073029c5c14035800620bc5be4033837205d2016c44b120a26ba00fc9a91106112a00cc99b133a060a00ac00316fa20bc5bd82ef000618344eb81fb16fa1f044e4872e8007047c12c8019171201045c180f7000607ec17182f705ea0f041e7864317021d54051880b136a17ac5bd86371012275c00a836f0c1a01742e683f90432039c14b8a1f040a15140ee85c30f2a063c26a88bd029216d200ac00302b624744048637170601042f582e317022e2432183cf07820bdc0fd80f70032096417385c30ffa17cc00a80bd00ca007c4d685cc802b2e044da806f09362a3c0ff400384b200e4032809700060fa401a80bc800700e45c48b7b101218dc00c809704c20dbc00189d70c05000e5c0887d17062e044da8015084200e45c48b7b101218dc00c809704c20dbc032804101ee27ec12c8073170200542108b89005600e45bd8019012e09841b781b9092e071c405811b00ca084c0208b8301ee09641f68003081a2c6458a841913fa07e42a280f5008e00b430c8075152609ec2b0402d970226d408f802d097a0b342ab8ab103fa126c42a87a2805b2cdc210806f0aae10dc14084ad091e17c420a805900ce0614154400387da0ef45c18b81136a0054210802b000600e40dc8b8916f6202431b8019012e125c0e3880b00be046c032804101ee096408f8033005a2e0400a8421170600ac5c48039023600cc4da81b916f6202431b8019012e09841b78497038e202c032804101ee096408f8b3709de15144fe81f9008e03d445882d10a7a12f420a8a6b0be21f342ab82a90dea016424d812713361fc2016c02d031607f416685270c2a17c44cd80b1018900b62108259023e01dc08f84bd059a00b4036807e80ef01bc3284073817a247417383a500de126c45688b503da2a3c100845c802b00645c48039012e125c0e3880b04c20054009829709fe287c2a283870a42011c1ee84b1035a01e201ccb89007210cc4928b89007210cc0e2811f12b62e0c50f8b81136a01e40b1837880732e2400c803900ee0fe414b853f07be0fb42a2804707d206b403c8a1b007201dc5bd880900e501e60208b8301ee1a0408f83950bd2221c0ee887306d203d4437407787d22e041de8bb700822e0c07b89fb1712006412c811f041e004401482f1023a2dec23c87690bd618f431b830f03ee01dc46e88d911b62dec31b85eb1712008c58c8b150b1a202448e87fd0f52110419487f112e607fc30c86a501060664295407780ee17ac1f48b8101ee008c08f8421083601e425e818310e6053c4d280a7029a11ea03ccb8104b200cc2ab815502d60b344584077852e1e6459b88090882189c4e6403996f620244fd8b83008217ac5c4801916f6275c04488410c6e03dc08f8077171200645bd863700822e0c07b803908f216f408e882707f210343258079052d00e65c480231c4600ac6f28003003234ac3fa8277008227ec30c8d9704ae1c344f483b10e9a27cc5c18b7b13ae21047b9880b0c6e3bfc07b83e11f0a3c4c12c811f0e521efc04180af1b56284c10d81df015a00a4178839906da021c01580ed1712) (ReplayFast.packedGroup 6 0x18640068205107a0c2c54985ff00d221741f08df90c860d0476189fb1f0a3ab42428f350046388c6f2801301c610cc4138b831dfe1f6c14b840d0b922cdc38c8f130b3a10f46d58041130e03544f481cd001d004633683d717063bfc5bd8d2b0b9e17241ec87f50a5e069c68d8f1304ee05f446c8987067600ec4f4857d001f1ac4050886500a5003603380070692000423f82f705ea1d545c28a930c8608fc10985cd07f212444138297081a2e0c425887301ea10441088b7a80030d24026823f00020a5c219841b170a003400785cd04260be2007c00d00ce0d240158001052e106c5c28a9307c23dcc21884330cda10846958b7b0ac627ec7c280070682005c0268f350046388c11f82bd0b9e2e0c77f86b31096007419e83d9006e003c5bd85c7155e203419388570416048c316805a801f36ac0078f1310c20e2c182826104da0fe4248820b004a182423c84f1064e197432f814115562a94217400f890a3b0c7568de50fea09dc12e833b0afa1bb4402859109461c344f4821d0daa207c48382fb00c1003603383490056000414b841b170a2a4c1f08f73086210cc3368421090a001c1a08ec3002e3ab40118e231bca34ac3fa827704ba0cec2be8b7b0ac627ec7c28f3510f6272441e81f71b5601a4251870d13d200340118e230056379469587f504ee2dec033887b000e0d042b189c91b56128c38689e903ee0d24000829708362e141f08431086619b421084851d86005c756825d067615f44fd8f851e6a0bdc2e6803304c237e45c18eff0716059c78980a11a36015c029400d857a173c5c18eff034e1cfc2e483d9043a033c68d8f1301421b542398805103e21942c8872b0a6e013a000c001032601ba000c02b06f62e0c11f8b7b0a9a202479183891e260e1c59b8067090a001c1a08ec3002e3ab40118e231bca34ac3fa827704ba0cec2be83fd0806158c4fd8f850692013479a8001001a003c008813900e2026c17b86dd06663bfc2e786ed00de106c4d888d70f3201cc016801b1a561fd45bd8ead090a171c2de8dab056a0dcc25181e501f6014a00dc3270882215c30c86a5088a3dd43c38dab100a128c38689e9043a1b5440f89070b2a006c0c3838300d608b4064809280370bec030400180560dec79183891e2615346fc8b3700ce121400383411d86005c75680231c46379469587f504ee097419d857d16f6158c4fd8f850692013479a823f0036014403380070682158c11f8b370a9a070c000838913f6005c242804d1e6a008c711841d0079006e01c8b851ee60f8468d806d10f627244f881f71b560a5402b80210e561234474882d0036201440f8591120e0bec0304075812e0982039c85d064214a4193406f80ce121400383411d86005c75680231c4600ac6f28d2b0fea09dc12e833b0afa0e24789837b1e463bfc376854d1bf22cdc5bd856313f63e140268f35047e2e1403683e110f627244f88d1b1b560a5402b802100a501b63fe803c805b2dec404802d0c5a10ea01ecb7b101237e47618ead0056379469587f504ee097419d857d1f0a2e147b983e10c3208142208d1b0c1a171c2de86fb1b56008402b88e901421cac01e8805003601962c88064806b13e402f401780ce001c17183e9002e0d2423f83d301360fe414b8035038a0e1441282fd0bd1019e0018b80809b2dec107834900e6083c015823f00ce1ae46f28d970f6609dc08f887f090a18c42e180a9012202940038f350046388c1f0806d155e20343678649009a16a401b8f7308d21c344f4803313f60d046fc8f850b323b0c0e686a70d6212ac2ab84bb1d5a028447488050b2201bc432872b105a006c40f890705f60182036c3e1005608fc03386b9023e1ca46cb84850c62170c0038f350046388c6f28dab04f227ec1a08f85072a226c7b9806c80e72e1420d841d0ae501be22486ff0a8d006677f8b831d5a3b0c6f2821b022a1cac40f891b009e3c5c00c406d8f6609dc38689e91d5a3b0c47481cd1a561f7c50980a1043620143958591105a026402f406780062e0201ec82d03a21cac780803d1d850196280805e808b01141154061808a128202fc045049101760308b8280b71b0c1bf4059884a178a019c349006501562df871c808b090c15540419b562df40158de5052100fe21980fc80072e240118b7f0006005c25d82e3066e2dec04d83f90e9218cc2cd403981e22e2201acb89006a2df4003889a806b00d45c4802316fe0e0417183e906920eb42848b7b166e20342e3859b155e113c00383d307b6210431c8563170a02ac091810512fa254201acb8905c60fa40118b7f086210cc3368003057900b65bd86070c3a1e1200ecb8115260072013cb7b16fa171c00f8807088222743678170803f0ba45be401d8b5e0cf200cc7b1096a045a00bc00d0026025c1844015873604ec3a7400780062dfc0118b8880072e2400183c30012008c0018b7d16f6203431b8015000e2e1408d8349002d001e0038525083601740e18510800f2dec01a8613000e10cc007801300be070c5bd8035002a000c1a48401075a20e402c8381003a2e02003c05f000e025c04d866d006a04440018b7d000218ec1fc81c316f60054111883900b1001e5bd803506de0d24200826101c2184c00c805f03862e041a48401002a2e0c40580f7092a0fb40d6803506de098424b811104b2))) (q (ReplayFast.packedGroup 5 0x2e1c00680091711003600c8095001a07ec0158b7d16f6171c5c1803116fe005c193856308fe0d3400f87d70f35005e45c802b012a21fc5bd8b7d0b8e21ec00b401980562abc5be400d971200ac5be8aaf001a2dec04a802b16fa0e7c55783491e6a36a4695862f09b2133477f8b830062388c5bf84851d86158c23f82f705c63ab419d857d003204ec3618d971426006c17b8032803737e44ba864f097e27a42f7821d01420afc43280430e56207c48d813513f6018c1ca8f851ee6044a00cc02b0b35005e0188b7f0056007c2204013800e3cd2006c03116fe00ac5bd8a350f822df42e38095064e217422040018002047c3948d97002e019c242804d000e3cd40118e23005608fc5bd8d2b001a0bdc32182ef069200e45c28f7307c22e0c0f38f850036190c0f38f850046388c1778039170a0f847b982f7090a00cc6fc801d1bf22e0c1f0848507f2084c00c80131e25007614b80db0031006e03a83f90b9a0a5c10c803f129a37e410885ff08863c4c00c400d8f9a001c000800d069211fc00b8ead0046388c0158de51b2e1ecc13b825d067634ac12b870d13d20b0400d811f00ce121479a80250116023c046818b076e08944fd834100663e147618df911d21ac4432872b105a00842428ead0046388c6f28d970f6609dc12b870d13d23b0c474801b044a1ac4432872b105a0edc12e833b0582173c5c18eff0f2a346c243891b01e60a941578b851ee6069440f82b107c2187c15c801c80430f4c04b83f91a360a5c152838906f6069478980a100863c8c30f881f08b604d478b87b11132165401082bb0b423bfa012c007001a0d2423f801b08060ff44cc8b930cb2202a00cc2571bca1ac43d982770e1a27a477f821d1d5a097419d82c106da20142c8801900be284c17d8dab120e0e7c40f81bd0021008624c80d1008a137417f82c6803b168c027401b87da028a009c1ab005d00467618ead0142010c4028064801f164401a400d802e3ab40118e23005637940008d970f6609dc12e833b1a56095c38689e90582047c0338485000e3cd4178809b075604740148ec3170a3dcc4748b831dfe0f8442589f7069227ec1b283d5057a3e1420183ed001a37e4358800f095a0894432872b090e246c40282af0b22207c48382fb00c1003e12c811f0052055c0b5849e801b047c12c81bb068a192c025840d0842011c2ab83cd0ca1000600b8ead00ce121402680071e6a008c711802b047e37941a489fb06823e14761800108fe07ec17a82f70eaa00cc5c28df907c22a4c30c800d040a17fc41e80690616004400b80070692000423f82f700560bd43aa8b8503f6019c026823f0066) (q (ReplayFast.packedGroup 4 0x10c42bd8b7f06ca1b742b18b7b07de20342e38435064e215c42e8026800b00140008b7c800b008c5bf83490d4e000c5c0800d00022abc0038013001a2e0c7618003170212140118e231d5a00246f289fb000236a4005833b0afa3bfc0028df9000e00846cb87b3036e27a4474821d002e3cd47c282f505ee018c3aa83e10b323dcc78988050022003c40f86d50e460f940d08324802711fc2b189b70d9e1b345bd80150b8e2e142208327033e17f2006c007068100260068009068100160028007068100161a4800500462dfc5c1800116fa2abc0098081068a00cc5c28003081a0bdc04d837d17022dec42585c706ce0174193885d004d004e0068de5003a27ec0008da905222df45578eff12ba3c4c00280231c462dfc403801f0e2200643718d970276004c3d98395003628947b989e9039a1bb44028024803f37e40068de5003a27ec0008da90522002c77f895d1e2600140118e23087a261c4f483030dda007c7b98013100a0096007881f0daa000c10e402180020d4c5bd401f80022df4353802316fe201c5578349000a106c46b884100b20a5c32181c7166e01241dd86c30ead007600e8b85083601ea00ec00116fa27ec2cc401b9bf236a45be8975130e27945124019955e015200bc07d113e0a8a007cf85170a3dcc1f0800e801b) (ReplayFast.packedGroup 1 0xb89170e0d2400080070e950006003800500062e04011800106922e0c4458b8510962df4557803301360bdc1a2840d0c96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4048000008000008000001000000004000000089000000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4048000008000008000001000000004000000089000000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4048000008000008000001000000004000000089000000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 84, 87, 91, 122, 156, 183, 207, 231, 234, 242] 0x4048000008000008000001000000004000000089000000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
