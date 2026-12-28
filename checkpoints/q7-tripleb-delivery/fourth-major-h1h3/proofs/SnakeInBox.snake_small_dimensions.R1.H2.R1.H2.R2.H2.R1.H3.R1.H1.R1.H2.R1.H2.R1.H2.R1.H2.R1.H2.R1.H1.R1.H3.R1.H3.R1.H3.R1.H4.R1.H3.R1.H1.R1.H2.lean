import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c63867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc758723e)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x102a03) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb6d66234)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c436869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c678cb)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f45688d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21e434867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x10e615266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1be17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c63867)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de344678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbbd702de)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10813f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10e195) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a895)) (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x140850))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd259d338)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f2fc)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120810)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce39471863)) (.fork (leaf 0x1021f43d83d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb0d5a2b2)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3384f) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xd0d9a244)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de33c6384f)) (.fork (leaf 0x102169) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x4f01e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11e80c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc31853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10e1dd)) (.fork (leaf 0xf21dc39837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x107147) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121892)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e478881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c861) (leaf 0x126645274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb024a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1a433827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x108153) (leaf 0xd45a1246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x13623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f80e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x12781e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2ec568ab)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11620c05803)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc7d8830e)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce394718c3)) (.fork (leaf 0x10817b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb7d68236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c428831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x129822))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x87)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0x10815f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d42a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45288d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12589a)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11a804)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101153) (leaf 0x123816)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b435863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7506a)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc4581300)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2781f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba15426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de37c6784f)) (.fork (leaf 0x107169) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x10d197) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0x1021842e859) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1a233c668cb)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcdd94242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb5d64234)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd55a3246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc658523e)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x102145) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622b454831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x146685286))) (.fork (.fork (leaf 0x109159) (leaf 0xe25bd24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11462126a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc568ab)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x104a07) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11b806)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842c821) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a433849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x18622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ba354668c5)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10a13f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12581a)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644b889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de344678cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2644a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb155b2b4)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x109151) (leaf 0xd159b244)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x104169) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5602c)) (.fork (leaf 0x16e2bc53827) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33837) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2c45688d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcd593242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438861) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xee1a433847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb5563234)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239454869)) (.fork (leaf 0x16625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109153) (leaf 0xd4da2246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11f88e)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104159) (leaf 0x12789e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17e2ec578ab)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc8589310)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021f43d86d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa25449815) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x124898)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738e3)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0x10aa13) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21dc39867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x104147) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394718c5)) (.fork (leaf 0x2022043f871) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdb5af24a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1c61cc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4561234)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23a472869)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103153) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc4d82302)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe0dba24c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc5582b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6584f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d877) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61d439853) (leaf 0x133836))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434839) (leaf 0x138840))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb255d2b8)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x15a29416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c4784f)) (.fork (leaf 0x10a169) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc357f23c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xce595242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433829) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1bc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x202384688a1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6565234)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd5da4246)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc6d8623e)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x103145) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c456891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d54045852704790c6e53788b7063622ea2a4ca670a8e100c1af82f506c5151e533840300ea031a2a2c3af075a0d7a208c411120514fe1c68393070d14e61d583d5078a01b2298ceef1dfd0ffe1ff8d488a5f0ffc6a3452d87fe3512295c3ff1a8514a61ff8d40846b08d462e451b846a316a274c23518b1137611a8c5689af08d462a43e787ce313a265c3e7189913161f38c4a89870f9c62444c187ce311a1f4c3e9186112fe1f48c2e897b0fa461644bb87d230aa25cc3e9185111de20c8bce88e710645e6446f88322f2a236c419179111ae1198bac8827104c5ce446988262e6a20ac415171d107620a8b8c87df2dfc20e83ef16e1119e20e8b6c85f7297c17d44558ff229c2223c8ff1642240a220ca73146220344cb443f924223f221dc6dd15de1b6a211c65f0db5108631886331505107e3f889a91045106e1d585c50b7d105e07a8a6887ff34f40008d3e87fb1d943b387690ed60e2c44d889d15050fde03a806c87d70d8c013836a87d330941d88c2687cf310c62281458cd619b4536814514e50f966198aaf186908d662883b918a5039e5fc80d517f5002e0058c0b17f22fec11a800b07f2106460580e7177e2f3c5f0800b181a2fa45f9423597a62aa45ea40e797f62fe45da8aa5176d002e20f80e708322f441fc8bc3082e2ecc2098ba3046a0f9c1f483eb07ee0f940058efd1df62cca005c00b16810f961f28b4e87ef0ff45ac43eb87ee2d9a1f4c3eb16ed0f9e1f38b86846b0ffc5ca40e788320fe41198413082a2f945f38bd317aa2f3c5df8bc1176a2edc5d78b9d171e039c1f783e916de2dc45b58b5f046a2d72073cb7f16f22dec073841a883f2fa45fb441d883a2d6c1d48b5c883b0fa45af441b8c2e29a220ccbc5076e2f1a1fcc233082e2ec2119c41908360fe41f783e917022e0c5bd8b6f16e22dac5af823316b9106e20a8b908833104c5cf4417882e10541ff8b92882f104c5d044159712000c5c54413972e0eac5cc43ff87ce0fe45c243e787d60f9c5ba43eb87ee0fac5b243f787fa0fdc5ab43fd87fa0ffc77d8ef916610ffe0058b3e87fb0f945a643f987ce0fbc5b943e787d60f9c5b143eb87ee0fac5aa43f787ee0fe477c8ef7165d0fe60058b3c87ef0f945a543ef87ce0fa45b043e787d60f9c5a943eb87d60fbc77b8ef516590fbe0058b3a87d70f945a443e987ce2d441f483eb1de63bc459443eb80162cda1f4c3e516890f9e1f383e91dea3bcc59543e980162ce21f3cb4707cb298c5a1400b94be2cd2004c00915ce002a1e6c00915ca002a1e4c00915c6002a1dfc00915c2002a1ddc00915b2002a003c0091596002a002c0051526001a1dcc0051522001a1dbc005151e001a001c005151a001a000c0011516000a1d8c0011512000a1d5c001150e000a1d4c001150a000a1c5ca6514c229fa1c3ca6314be29f21c1ca6114ca29ea1afca5f14c629e21aec00b14b200221adc00b14ae00221aaca5300150d4e528800a869b293400543499496002a1a3c9e300150d164f0800a8687277c005432f93ba002a196c9db00150cae49f800a865324f400543279276002a192c93900150c8e49b800a86432084003431f903e001a18ec81d000d0c6e40d8006863320640034317902e001a18ac815000d0c4e3ef800286231f6c001430f8fae002a186c7d500150c063e9800a85e719ec00342ed8cf2001a175c677000d0ba633a800685cf19cc00342e58ce2001a171c63f00050b8631e800285bb18ec00142db8c6e000a16cc5ff000d0b5e2fe800685a717ec00342d18bf2001a167c5f7000d0b162fa8006857717cc00342b58be2001a158c5ef000d0abe2de8002853716ec00142938b72000a148c5b700050a2e2d98006850f16c400342858b5e001a141c5ab000d09f62d380068477169400342398b46001a11bc57d000508d62bc8002846715dc0014211800e15d40024209800e15cc0024205800e15c400241d3800e15bc00241d1800e15b400241cf800e15ac00241bd800615a400041b98006159c00041b78006159400041b18006158c00041ad8006158400041ab8006157c00041a98012156c00541878012156400541858012155c00541838aa200220c0c531001105ee296800882eb13140044171898600220aec4bf0011056e210800882b3107c0044157865a00120aac32b0009054e194800482a30c9c002414f864a00120a6c3230009052e190800482930c7c0024147863a0012097c31b000904b61768000823b0bac000411b85d2000208cc2e70001045e172800081df0b8c00040e585c20002052c2db0011028e0ae80048143056c002409f82b2001204ec1570009026e0aa80048133054c002409782a2001204ac14f0009024e0a680048123052c002408f823a0002038c11b000101ae08c800080d3045c0004067814a0012032c0a30009018e050800480c3027c002405f813a001202dc09b0009016604c800480af025c0024055812a0012029c0930009013e034800080930194000404580c20002016c05f000100ae02d800480530164002402780ae0012012c0550009008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5341b248ad8dee077c1c58005070d22a669187cb1a4122766798cf519ca339c66c8ac919a1221e6d888871b651d5e3ab8a6c9137299c0638aa70189223e3e3879a910b182c3cd4881906623f2258c9d5096229ca43fc14308a121ae1b58a9706cd21a6257848488131024223463182821f0453646159416281c5414485891a2b4424245cd8ad6240a2b8c8db11ae2a0a239c57114ed11ae2e6844d94ce033c54b80ca883329b412582448403080c100835e87f3179431043e98c6229da1f3c6690da50f9609586ba846b04ac150819c84670fb446f8a6e81a7113453940bd87521602005c3e510d208d41f3841318820fa4239846b001608cc1fc84191842303c6118bd317d2034c5e98c0f174a02f453340d3975a2f044358bd517a630446078bb5176e034c30a8a6890d72f3c5de8bcd17c62fcc0738c0688d711ac5ee8be917e111ce5f4847317e630240058c2290d305bc63543e598fe31f443483e518dd21a62098c3d0996146c25fc16f18d1104e25f886908de3024209847317e921a660f846f18062fe45fd8c1d18222aac607446f88262fa45f8441587de2f62209c3ef08d62f7a1f7c46f10d221ac209841510ce0fba435c837175521a640d8bba90cf2de42cf8b7a90bf34bc0038d3090af35b40028d6e909335ec4198d7c908f38cc4938e3089433a4c2508e94907b29c475f85111d7920ee76f83cd1dc111de77380091dd111ce2358be308ee206c1fc8bbe88d711cc41d883708d520ee40d8bbc906f2e945338081174d05be62f8c6102de29d241acd5f101e3582410c07914cd08f611e8a6c903f0e0c41788fc903b29b433487c10ebd09ce672827319cd206e5da808d176d20666d58dbf1b8236c46d98da515aa367240bc38b076e0e1a40ac78f14ed204e3f988be9023197c36c47fd8ed21d9c2bb47f99112223c1c547f7828a02343a9823c88b739e422d8e7a85171b5c172828b07151fc6538896d162a25ba3f1c1e115010b9636982e50dad1f7e1d3839d070d1f763e786630da51f6e25083ea8fb329b409d86fa8faf27d453b4247848e29b23eac51114e113fe27f8a768fa729a430587c58f8e18823dfc16b0936067a288ca110a2229da3a5c24b049a09441c383990e962a023d2c1e503ce0d7a3c7ca0d128627fa3c6ca0d14e11e26249849715011e1e3d88a67007e03223c1ca810572092c1214781901a234a3bfca750936059c243477b954208ba3bac24d025208c23b7c559070e00ec06847618a260944116474d828208f23a5c49307360daa194c1e700d90c3e194830f069a2a0a3a4c0b101660d7a3a1c43508660d7a39fc49509322a02396ca6f0fea243c50687008e5729bc45d8b1511791ca65348625056a1882393ca73012a028c22747158a7e0d92380c8b714dd1bfe4b48a708b77234c2dd88ca8df7093412246f1847a090c04a86d1849e0e1a367c07f018d1b2e14b82a90f391afe73c89ad1cf51af647888f507151aee1158a9d045d1ae653a848d15a6121a35bc91d12522a0a35ac60f11f9098e672826319cd1ace6eb88a51bb11ac604983868d5f1c6438b86ad90560e0a355c82b11fd1aa653984ad09151a9e47588e707151a9664c8cae8d4333941298ce68d3f19fc2c5469792562422349c8d315e2233207cc0f914d11a0e34087a48cf729d421384ad0cb119e645f8a6e8cef17842c34675895e1962339c8d315e62342338c99b1632267a337c6850cdb1924320466b8cca265a32cc48514e9195675383bf1d5119364e888031506239446942cf85620b3c31645bb858a16ea323c80d1462232a07dca69058e03ea321c0fb14d1179e492858681eb29a455180f4811b02342f38a688c7f374c6f4463d9c7a0eec71f46379d9218da31dcad70a0118e63b08a6c87930f24769463787923b42319c9a7134a2a0a2d5c67f0cca16aa318c503158613e2315c99d14e5187e3138aeb0c5118763fb8a708c3729cc4cc8b27133917e651885f88c331c3432045f3947a17ca30bc6810f761b8c36d45ff8dc61b9c54145fd93b212122fdc87b15de21e22fcc80d11950f2676683c91d9d17de2568a728beb1c9439183828be719a43ab45f18e421c7c1c145ef904e16da2f6c92111a117ae3698b030da917a644088831505174616b838a8b9f288c5168a828b7b201443845bb86420e2a12ccce504b2339a2dcc7f5141a25a218dc31b14dd16de49089068b6b1f1c3cf45b38e3629da299c3c90a65023604685e914d913f627e8a76866b0cd4198835e8107020c2e68a6e8acb0ce42b245b1895e12c436945af91960c5c46745ad94da28d43ab45ab87621c4c32386408b53050c22445a794ee1c4c2d2ca1313ed168e5368137048d1686533829700e6032a2c7c6fb0dfe15a22c5c6650da5162640488ca8b0f234458d88ce8b0707fc536457f90ea2c6443c457d93f229da2bdca6700fe0a5c0654579929e25441c14577910a21fc1c54575946229da2b9c4270ae3148427c456f9236248c541456d8a462904536456991b215a22b5c91112162a0a18dc31b117615a646e838a8acf151c2a48565866e0d7a2b1ca6d0a421586045823c8abf19944a886408abb1b7457f86d6886f109c539843714e228742a9455b8b9a299c067855981fa03fc1c34557958e1ce22a9c7f3135225aa2a8ca6d048e2ad4121454f811628d4536454b828a)) (q (ReplayFast.packedGroup 6 0x12e40b78c748c330e9c4468895073a205a2a1c6ef03ae22b22a0c68d0f8e181c3cd44678d16251c1d886650c96186216ac3b1129a1c8c33740bb85aa02ea1fdc54307f50bf62a082fc87df0fbc5ff84671076305a25cc3ef0972195460044a1894220f2433c867107925f6250897c93fb219c4be49fb9cee3a1a4fcce751d0d27d673b8e8493db39d474249eb9ca639924f3ce531cc52796710881a93c737fc70949e19bfa384a4efcdff1c2127766fe8e1093b7374c6f549d99baa37a24eacdad1b8526866d78dc2933f36b46e2499d9b5e37124cdc52b1b310ffe68583fe933334341ff499799c633da4cacce119ed26366718cf8930b32dc665400b8016329a4c0c00b19490fbe4c083ef17b526065eb8bee88ef3b5c23b451b9daa11da265ced71db512fe76a8eda8827104c647446988263232005c4130016324220ac46918ed104e4c084bf0a36132c20a8413187d26062348c7a92ff11a463c44779db211da1e4cecb079120f675d883c92fb3ae441e48e59d6e23924bdceb511c9128674884a090cf3a3c25048479d1a219a41bce8b106d206e717881a8a5f38b4297463d9c5618f44238e368c7b18f472149799b9225de6da89759b3e25ce41a8d8a8a57356c29544e99ab213a226ecd5709b9215e6aa84dc9093354426248358a52212442b8d4f106a358a42bc8571ae121264248d7e87ff347c1ff44c39a3a130a25dcd1b097522a668c84ba90bf3454236452992e214a442f8d131152349242fc85f1a6525c667e896f99d225b6669896b997a25a66568967992e135e64184c182de31c225ccc1508cd05be41d816f09ae130461b8c13097105be0b78c6290772ff432acbd717d510765b5841c8a632da420e44778a6211dc41d8ee488ef11dc77645318a62195441d8ee28cab11dc77544a18caa3a942508e9a8cab1954757486790ce3a8c2508e9890cf19547564837906e3a842508e96906f1954755481b9036211c71d481b8c7a391a297c52f108e38e2297c63d1c8914b629688471c6914b631e8e408a5714ac29688351ad514b642b8d788a5721246c344e989d214ac41a8d688a57215c6bb44e99092361226ec4dd09d220d46b344e990ae35d226ec8491b05131626284dd106a359226ec8571ae513164248d8087ff0ffc26288a91a59131642f8d3a898714bc26188a91a55130e42f8d38897714b425d88a91a5112ee42f8d3688db14ac23688a91a4d11b642f8d3488d311a4274841518761312234c16f18cd119e23384dd098612ec61c446782de319220ec46d103620dc234841d08ce219a4a4c04114cd10b62168a73129229c245cce9d09623a7a389c94d0c961c4c32047e19c4e38943f08e25080a389a3f0c91314dd1d2e127874a8c9b272c32645238a42148c3c08a728de31bc453643298756022c194411f876205cc09e811e8b87000441788070fc116fe1d585c30b7d171e1d585c70b7d2046370881080db0eac039806c8f1f1f1c442478d875602a4045806c8ef70934094877b0ee91bee17a8a6f08aa1e3445c466d876219b22d4c78f14ed160e53681370df515ce5188a73146a28dc2d48a6c8013002452a433b867610fa27cca3114ee28fc51e858309f1107e002841e8abf29dc507894b13ed131e1d8855e895315cc53b44858dde075c6088c0f0c5e22b40858a6688af121453a439789520efc22b8397098d106e307870f0835254647f8af7120d03e60cf8aad034103d607a80f88b5725442d540a7876e029a280c50114ed259627c8a768a07140c53b4449889229ca3afc75f14d91d6e3ad8a6c8ebb1d7453647598eb229b21edc3db14dd258e00087e092c30efc4f2495f92d629c24aec99914e5256e4d08a7292b3266c5394823800a208a4abc99714e525564cf8a728a9b0f342a640cb8196299a300c3b70c0122f645e8a6e928322e453742ef80020bba45dc8bb14dd10961d8811e87b30f6453743dd87ba29ba1efc3df14dd0f861f08a6e87770eec212467d877219f249fc3ab00d903160628a66819f033c53340c7818e299a064c0c914cd03360668a66805f0ea4017493d889629ca229c45314e511462288a72889f113c539493b877e131a02ec00300b912362468a74890f121c53a448b891629d2244c48914e919061d88640848309045364243848629b211fc23f14d90b7e00382de848b0914536448f891e29d249cc96d14e124de4b78a70926725c4538492f879a293a496c9f914ed24a60048a54924f27d453b491f92ce29c248dc9ff14ed24664fd8a76922f27dc53b40f381e629a2078c0f114d113ee27d8a768c4f189c5344629875616fa310c62114d118963148a688c47188c53445558c4a29a225ec0090aa9117622b845d150111be3318a6c882b12f42378c19183630446078be914ce04145348bf917fe2fb420a88e397a618345ea446f88de2fe44718a6717d22fb420a8bd3015e2f5247dc1e311ef0afc14746a79c021a9c70148eb8f3a2c1c3d048e9867a0cfc1af488191fa2c7c481482994ea220424546e999261ba464a45b98b7229c207bc0f714d116061d488290b361602211c6e10845239e2ae82e50dca0e2a433c86716f911be2378c02907b20f476148e5907a3b02471c46f180920de41b8ba89037206c5dc48bf807a00ac1b248b79b620e546d948b599ca1db467348b39c02237c70148b186c6) (ReplayFast.packedGroup 6 0x12dc0bc8658977300d40634bb78b3a274c4384bb58f961f0453681e90aa12ece672827119cd2ec61c9803b06d12ebe53b871b146a249a5d6c71b14d92eae2ee88cc8dbb1f1c36e4981944a26041c142b591ba0ad44674ba99d023a0c35f8e691cd92e9e24d816b174b121c56d8488974710144824ba18542031a5cfc38f07222a025cec831173724844844b9980fe02043804b97905a2e5648788fe953b299c0648a9d01992e4e53a849b02c6122a5c8ca67007e100c3674b8f879225ec31b8b8896131d6458487568ce329cc338880d0c66273c4ab4b8d935a1194539498194e228343f586fe801722e44c0800b19020732005c46900152e2e53a8e49085a392a45ccc33025630d2298c8b914e9107620e89490a612e2676e8476970f18142ef8628970b05ac5c1c4ad09212e0653380b3053200cc0634b7f8dd231ba5bec4ad08912dee32e86ef0db526ee4dd89b907152de66088105181d0c6618c895496ef1fa437f46098c0a18241c14b75809a2dce019802e96e3189c11c862096df20344d14b6d86160bba5b5c037005d2da6370865f0da90c6618c895696cf1b8432e843a96cb12c443a4b638bca1d8a5b0c0750f192d7e370838a96bb232c58e88d3058a0e2a5adc5e511952d661d3836096af33943b88ce687df2fa41f74b558a62010420e4b539b22369237ecc930dfa32525a8ce79137639ea012c0cb004a031a0e6cc93039a32525a7c5e107050bb632f895505da1b6a567ca7301a62b3c2284b4d91ba176c4674b4b9cb639b211dc3e70cd208ea5a4cc930dee32525a3ccbb19850bae536865d0db60bac31c4b4594da19743af82eb0db52d0e07f8a68968333943b98ce68d7b380435e8e0285cf0b6416888ba85a704341c341f98eba0b9c3ab41f78cf20b4c38041ef83ee07e41af41ed83da07bc1af4b3f8112029a59ec875162e21da59dcc930dde325259cca310a4e29ca59bc8d3058a232a59ac559019108ee11d86da8ed71d943b54b338b3a29a2557ca6d0ece2aba041c083018d2cc66088c0f0223042c0888386965f19041c1476b8ed62a0a596cdf91c1901be037893e9657074c0e7827d05152ca66a582f91a992c7e256848e963b1ffc469831f10f52c665818569119d2c562bb838b161b1ffc43d4b0395e617745734b019cbe2bee7388e8095ef08cc1c34aef93fa211c1e4897b097e18dc28d4aed8ed20e2a575c14508912ba66618cd894a7294c53a45d18b8a18a22d7ca690bca233c2d785d10c4d23062e488c095cb29a44988ae495cf15a41c587ff11a52b9653485e50b3a18822c2c58501790bce536865d0ece1d7a174c2f305d21d7a571ca7703e22b8628784fa95bb17843144ad994ea05dc32c4ad794da19a42f28a3d0ead2b4e44988911505298e5318a6c95971eb43414ac78962122217cc45505f229ba55dc4b1096e21c23f6c06300be03322e1c7ed0b852ae624d803f06c52ac61208ab104852ace1c18a9101792abe330875e95571eb4554c6810f4d2a962588488954322c40e2819e952f1fcc48f4113822a044c5404a938d1e05ac3cd42d78f362c143d042cf8bb20b3c31682d70e552a46346868b07052a3e34784869273059c1af47fb94e22a0c31989bf12711f963f287fb12c52a364e686e70dad2a2e3de87cd0c652a263948555050e297a338c67114e52a1e15e828e862b21c443a831505151a1e343868507052a163e5808d0c4129fe092813f827e109253ec12502be109253dca6f0b8a287449b4a798d0a19b249bca6f0fea284218ec937063a1bfa535c945128e0e0a532c7e912c5298e2ec87690c722c043ae4a55928a2952530c35f0f4a047a52fc9a913560e2a52ec5d30b7d296e216842714e22966507891694af1f2c15e87a08393072401e80f88a23143c288891694ab1fac2e14a53890e2ae424746cf94ce0a8436742c9856e0b245404a5194ee143c0fa84fe949f07fc0fe835e949b299c1508073018d292e3de87a90f410ab614c82ad0f4107160e281c9070d292642188450dfd291e15e829902c20a3a288c51114e1291615081250339290e4a18a70946f00d40bc802e945f180c3144a2b80fe29ba512c94b129a0e0a510c94b143f20144b14405922610145374a179226243c533849b007e0d92189c3110626255a508ca6f121e1c02505c6810f5a1e8a503c68d0c221e6a502ca67019e2a7c06444dd8666122a25dc967132a33c44b683ff1a0612ec424899b19ba13746c9896f13aa33cc42f8dbd12e218fc6838dcf1bc6130c2748d951b5236fc6e88de513be37ec4f28e0d13ce38744f6852f13fa39441e48e5f099639c423b8e810c6e211c4bd49799cb239aa296ce4d1c5214b24bbce051c2d14a62948df692eb37746fb49739bba37c24b8cdb71b9525be6c68da090bf36346d344dd90be1372424c85f109125b66758cfe92d733ac68249698cde33524b3ccbf19a922b665f8cda89af135c657416f82de322a41ecc73191520ee0b78c84906b31cc64245298a5225e46ef4529898a25dc6e644c588da25d46dc446d88da25cc6d1446d906a11b426285291aa520d641a8d8e88db20ec23689711a2d20ee40b896f1a01205e3c1896d19d91e0e337896b19ad19be3378969198119be26b896719611956561850d14da14243c144d78982135c64d44c182de130464343f78756004c2a283f682df))) (q (q (ReplayFast.packedGroup 6 0x1024537807f07bd056e1d8815a817706c40d580ba87f72be453843f594e6256c57f895882b706ac617400787622f8c0038725185d001e533853d17c613c42758125000e0fd429e8be309e2137c26985ad024a056c16b87cb14de0ec404786890f3a1f046118c21047a02342e38c2e87eb056c2128bad028a29cc4e9880d0c350c0e02380f485ff3014536415b82ce00fc24d8a44800f14f42d68be3000e27cc27884eb09a627a40928a6f02b60bfc344879d18461ed4114808111be25044a98a7085ff056c5d68a73164629c20adc16702b60a94475415b855e299a003c20b17c60cec5f1853d09d613c40038069011e2eb40a2815a8103020453342af893630a2105c16714ce00fc24d8a44830326ec001838682f701a404a8c150d75056e53989d30881001e105853d17c613ac2788125084a308c0038a3108f216b453785350a6e134c202890f14ce1aec5a1818102f61c6c5368c3504960e1c01d836502b60e8c540420b97c6111a0bdca01141a29c205dc7ad0d0e1e7205cc71114262802003ca7114e6305c5f185ad14de14f426984eb09be13c405c84550fea001c212847908fe1124228814908ca0e1c1f58405088d02e65378a0d055e0fec0918a6f11be29bc4878a67080a283400b800f0026250404080b90256055c0bd83870dfe00ec24d87db06ca0bec0ad83f505fd02e622880d308e205241c3868100760fac1b282fb00520c0c54e80c50176082c05c42af94de283453983b1084a11fc344844908a2308c0a48465136626dc1c38003137623d433c894114ce172c610879f0d6e1f243cf87a3055e18441c146b78f7615aa003cbe30b5a29bc29e85350a6e13ac26f8123186e1124228814902f626cc4db8387088e101448883eb14ce00ec5778171000e15ac35b89d70f9200244f882d6986f11c4223840514ce0fac5a1838687f729bc46f867887eb0fec1fa4c3594da134c2788c0514cd2be64af8af9126530c638d8a3314012eb62128bc70c622eb2614c03f0339305e5f181b9076230ba38ac3330e293016091824d0d752fd601d8a9c97c716b430883b10c1e0e0c53788df14e2283453787eb0cf223e45104b43829e054c43545ad8762134c2778bf50b5a18443078a670706100c6148a71105e28822d6cb4308fa11fc24d8bf50a7a134c27584df09e216b45a1847d08fe126c5fa853d09a613c45f1803b14cd2f8e5338403185a30d449088808b5b30dc533840318622f8c6028a710b5a048c2124c05870e305c0a4815714e230140694c3198620e1c0a98bdf12422202619c80912c5082e10582a5186530de1d88725185d30d638888bf17ee23aa617c43f12423096418881e821b299c086829d01892d0e24d8bf50a7a134c27584f1184a120c61746138c262d0c6134a6592962992405c809101530ce5aa87a30e362a8e536824515460902618c123084a02541154c2f985e049421285ad14e130be5338c2d824a0a841144c2b88062ae2614ca7105f21fac1ed4a6590562992613ca670076100c066480b90161122612c1670915308e38887ad11d530861548228983f20c42fa4c1d8f6a031401d8a6682e3056c0b88a80975b2eb416b478192421e0260dc6810b69306601d838696ef29c41c18a2516ed305e2d68a70982b04cc6018a6c9827184c5a180ce8b5b01a40a28a0f0e223004500894314e618c40a085ad14da178c5038a2497ff184c5a18bfe981b182c5344c0b8f82281a600ca3514623002604c943180f28c45004c0592862fca5a1c60b1686299a601c7c1141530065398bc714d92ffe53387b1007203225fec12b03412fde3d687b1033d2fd603f8a668c1b04d40b38424815f02bc3068a6897e728c45004bf19b3a36ec6de88871b1225ba5f7c60515b92fb653b8b3912312fae519892697cf031c02d80c897cb324c64a81d703be0e1a5f1ca0f14e12f860ce8099033d026e114809b04592f7e17b836a97bb16742aa4bdb8202040c5404bd98f8e2aaa5c5c9c706661222528ca77171610d45288742971729dc28785010a0607cc2a24a518a8a294225cc3ef09722de45fc4b558f961f041224aef86c22b441b449e58a1e0f6a45cc92b0c1623f22dac60b0b69220e1dc838a907727344418b3c8a6329c42988e7313f62ea457744d7917232045338b5517d220ec3528b7f09ad25fe2988aee90cf14c443347e18fc22792296cb8b0fc214b241bc531106d18f63f0863c90af22e44bf48499652212240bcb2910ad107645c841d102e3412274cb2909d1266e594899a88d322e42344415917210520b7c41d117205ba209c8b9082511b645c8b29083a11b24b4c8b9083a25a23c1c8b9083a1e0a262c41d11722ca42628dca97af107445c883a97a3107445c881719fd2f3e45c841d09ad130645c841d098112e645c841d09710fbe45c841d07dd12ee5c58b290a621f8425d466f917210743378cda930b002c4c2452991722ca420e852893fb14c44fe44a18a6212824bec53112f9211e298884693d72e2c4f549e79716279a297c7e10a5d206e3f08e2310352f365c58e4e97972e2c7284bc994ce03fc01c80ce978f05042124bc594e62f0e0a18244978305ac53a47e794de0e0c3f3870082fb05f40bf835e977f1a8467947778ef21ddc1c54bbd853205ac0ce4a95819a2a540654b1392822c4c45d46199b6218646d94bbb94ea) (ReplayFast.packedGroup 6 0xbb45394ba78a422fb2306c1210c192dd651a8a6d14622ce45e24b6d81562dd253fcba714e9170e4a285c2945f1c3c2e28a2e82bf057c53f49f794ee28344a189f6946f0ce451b487f94e6148443f45538aa629c21fbc00d07ed10be19e8b6c866310bc1984883911a1f7c44a888292a739e473d845b12a504fe215813e96272c4c537444b94e6051c0aa844a99071c3c2e985c1145d0bee17c82fa907b215c41e40f794d2022407b4c518e123142584cb0914d931fe0a28669048e0afc5364c7d9462246a63dca13123131e651a891898ef05745404c75885231ce215835e98e31c4448b4c6d85de0d7a635ca770e8613ea634ca0d14ed2db62148b6c98cf38742974c658b3a1b4a328c65114e1318e2f08586893f127c2a640cd94ce00d40664c618f820c5262fc59b0629317651a88ce8ca3297c328895e98b7192c3204c5986320e2a62bc6e50db131560f88c5498a7284c6294c55852e08b2629c70b041531462e28af8989f00fc5334c4d816a02dc1af40af815e299a625c7e113cd31261d083a5150130d62608bcf0d4a07346404c1d89362e7c2754a9b89da133c60e8aad00b6111c20288211759190e61a88b314dd023e047836280af29a407b8a9b0c85014e02980570459311e53380790899311641788311871310e7048c41979a386431e4c3f98721e6a61ec9b31cf52ac65588a6c98770184033822c80b7016c031822c96bf1b945af4c398e321c5c1c14c378042007c00c86d1167d30d670083f31c0530a6010801f1662299a5d4c5e10bd92e265388e551cb639cc4fd89fd07922e2431b897b1752211a612c92111012b5650c892e874b36c41d28db2874336cc1d08db092ef36c456a8db28a5b25dc2964c218d021f043d14c1d899e13b460e805f04520a845334c1d8d76299a60aca750936305260bc79f0f3a1f2c58782428d5b20b43564c158d1e122a43ac92b0b3a21d2586c92116190696534892b0c41068e0d28a990345301e53685dd0ee61d763ae8afd0eb505a60b2816906bd2a5654a8a6697fb054c1c34bf394da333c45a8be399b233ba25cca6717d212e2580cbcb1601098e5388a0f12650966131825915012cfe2ac8b3e8da309343684689973e1a225d6ca67007e0a84062414b8892052c2284aff8cbe274c36a8b070db117ce2f98a6c95f3178c3144331875a0bd41988b6c953f299c05680e3140905fe0bf800d067200d44d64a2b806a0d8a508c3830bea183c3cd445d8202040c22e855893e7182c4f4489d99ea22746678cd893e3297c4aa49e9924a220230fc61f14d116a651885a893830bd41b649ad86be1d24017495996ae2d041c5495388c22a0247ac125034d210e15482970b691dde672877719cd1ed614c819e8b9b309447e44eb86ce2b341b243eb8af2301a1eec8df0a65009e013802901890c8e0ec81dd15010a9605480ab06bd001e0038a7082f710045404007800e04920adc8b1117e0e1a047c405120501ae5e58e5e800f13bc2698007076201ac308860f02b628940bd838280d7299c035853d09a613ac26f84f10f6a23ac3d88c21054a01fc0408a6f0f120b5c3d587b30f920c8c3d88c2100fe1f043e58a6f0762023c11e808d07d630ba191c3dd14e626944d386330b9a15ac191872a8fb7101438a47b58e4a0ec461747b18f5a1ec43c4c167055d1d2e3d789c1125d1cb64878a2b08311ade03f872c8d13124c3c48bdb080210341dd463194e612bc224461d94e612bc228461b88c626b4539406b80d6299a2e5c6110c1e0e0a2d6c07f0102284222ac0f1154e03ca09fc173027d1066202890f07bd02ee30880ba812b04ac48f406b812a27cc4f789e9000e14f429a853709a613ac26f84f109de115403585ad11d629c44a1812b0832048424d803f054a067c2e5847d088e1014318802b117e0db430e861a8c630e1c45888430c3511561d8845503561844617461b908a247a2e5c33b0915106653988eb00d201ac1d8868105ae048c3c787cb0f822d54534841914da08f41078251011a0cec2e584a31502111c6178921080218a446788a307bd172e22884490916052c3c483870ab2100460e45ad8c22183c5128a7088ab059c04a853d09d613c422a89f30c1e0f74539894314e111565128a708883248446543eb8c1e106c2e38c2087bb10943188bad0f420a94157409589de001c1d880950c22183c1c184d302b605ea17fc71b041728d4500417b905e20144b1415b8c220ec4307838314ce0be417f87eb14e10256533809512421152093c82f11710256220815b000e14f429a853709a613ac26f84f109de025427784d3000e0bfc220812714e2257c3fa8447080a0cec55c40958416308c35d83dd012a05ec2128bad028a29cc6008bf312b220242fa417b811e120c0bd8405088d0f7617f820b1846243c35585f5140230043448a710f3a1fd45cc8c2085ff29bc1f08a9f07b905ee212847908fe0dac1f5874b070e29b40a38c310891025629e84d309d6137c27882ff02f6280404a87ad02461e74344842488ab110427584f10b5a11546188a6d0266048421281668b5b220417c8903080a23f441984410b5a110417c83fa8b5b059c01f849b11620e1c45f8bfd12bd115653981230c190256602812314da1aec51980950146114423f842485ff1c4438d82fe8883134c277800708822834538444194de)) (q (ReplayFast.packedGroup 6 0x366e04f822e9377186c1db89ba950b29b409d8a6d049a1f645428240990b1db472a89751c1e319c0358c85171136666a78aca9b2f0be44354d9599e232ec4b34d1d9a3a363e506807f14dd36363258b1084d309a4540496b92d6205a6c5c1450da5361e4958d0098e329dc5078c709b0b29a44958bdc9b07055c6c0c0a3070d35fe032802917f935f62ef8d6c9af71ca418a4d798fea352209ac135024304842124d7798f629da655c9771b391db63b68a731d8a28fc763476d9d8a149c763427199be2272130c76d04c229b2136c27104da0e1a654cca903d632aa5dfca750936294a38eca6d19a233745df41eb8e3a07ac5364d75807a0d926b9ce6d1c1234c26b8c03d0e2935be0358e709adb20bc418838287eb082453981d307ea297c53843f594e6200c1fa4d6b8412074c52f8a709ad315ac33c4a2b880628aa499ca71135224ca49cc16d1271359e4b78d6592da21226b1ca7113520fea12ecce504ba339a6b0ccbb0d42330c5f14d5f94ce01ec2018a949abb0afc0b58299015a14f41474317862e0c841fa4d5b97a629a45fd8b790981258e4b183829ab31b441234bd589722f4e5e980af17a9355e6628cd91a25355648789509aa729046d44d51992e0d7a6a7c70d0e1e0e0a6a6c53f04ce2e7a6a5ca750a7a351a6a4ca6f121e19e26a3c16b1a8b126c2444d4382ee2a1a6a0c08100fe250258dc62b1636255269fc12b0dfd2b5e53687cf15ad34f653380ff140934ee38888ea9a7336c43ef8db29a6f36fc40c8db11b6634546c8888d0eee34d640b8cef1a05220e6d888831b6534ce0578405088d34c66208e5a9a5f018c1c34d2d94ce2a740678405173134ae1c0837b06cd01861ed806107c1205e594881690932ca442444c39652130a4cccb2913310ffe59483fe88db2ca423644c59652131225dcb2909752cd65338be1166934a65378a130e0107be0f78a6c96cb12b45b24d27880629ba692ce6714e618f4738853113f6396c4bf8e570d7e3a0218ac92b06291536285854c940b299c01c8a049a47198c3894d218d161e3a416ca75084e122a357c82d0d5d2c0614a8a8693b336446d58819133a37444ec8de513ba37e46258e0d13da319c580897e8b4b169453b4d1f807e2ef25a3ccf3113a22d45a34d1d8faa283c114461b8c362e341c3442d885a29d262bc59518ad15b62b6852112b92d1651e85e311952c8e53a849b02d6121a453c8a71646342a175ca6d05d62bcc5a24c5f9062317a68dca6d0f8230e41c186630c711c0e6498703192934663ff88d90ce5345e2ce87c705c934566d888951b65344e3508cee9a23395472d4d0f94ea126c5474c8d893a247a0c0cb8d03012b9657287cf14d122ae286854c88df1f2c646846f0875229e45588a7123d3436418859b10e1342e45588a70dfd3416539895716462572680c90f104e241a67ec70518052d362ca889510e52c7e5068c088f6729d458f8ab70cf51eae5a68ae6825b1eac3d98a82811f0eb4096811d0002045c0474c1f8b2a1b9436b408f924229d427b84e509b213bc537849b090e123c547816b14ce00fc67b85f50f1e29a404785cb0c1e33e42f78363081610045388cf70bea299c5068c1f14e612ac251894d140228d45368cfd028a33045514cfd8e2633f46574cff909a0a2a67eccc107c933e6202890f1571023e612808e99ef06b40d58611185d307e60f861119ad33d6002838a99db1c445ec41818c360602675c05b188d33a603c80d0972f18445cb4ce394e62df425680c3812e114a060c0c101860d8a670c569179a17742c34cdb8bc2188266bc5f51811335638d8ca2986f01e461b46b994ea126c0b586b896fb2df4539467f835a06dc33f86490cc632ba336c94d0cd90b560a282d499a703f403c80c4983f10fc60f8c08999729cc0a18630998309441258a80997f022402b4cbd828a32ba65cca6d049a04ec5514cb18f521eec3d14ca194ce03f4623417b881605ea594cd110552343a209cb2908262afc64444138826328255fcc93192a2afc6404caf944a2cba656c91f0c6b2c8c37f462f8c5e18d41c54ca783ca10ac5e34ca580fe0a841148ac1044d328e3e0868f0f35326e48784050832053c1ed4307860e0bba570ca770a8a2b8258fc427163d2db60b68b6c9933299c201803f1135325e15283f68397180c3038382838f072c0e38a8098770e1c368807d00a7016c61d8053014d32466fc8e711c1a319c0354c8f98de20f464e8c9f039a320441a4c8d8f960afc59986d6991729bc48988ba990f02bc47e4bcb8b3a2f2a543c1e3150d321662088b31c112fb603f8228979b15a41c5880311a52f2e3e783e69593249447e49eb99ca09b46734997941a27aa4c6c997131a33946738cdd19a22b246674b1194e2283c37f4909921e242254bc297151707c4147469f93a61a7a4f5ca77122e2c4448d48e3815e1e72371ca6917f2238c1f746e1850e09f4312469594e21b9c37186950dc215ac1c589b5152d279e5348a8b151122be17c88af185620cc47f47e18fc227aa40dc81b13d522a640d89e6902f22a440b446988d23282594c413194527ae5e589ea8c7b2f2c730452b8c7a381470d44e989d22ca42958d9a978b13a46cb4a4189d2365231ec63d179914be70f852e8a4f29042938a6c85530aa4533465183a2194259fc021167d26064c08a7085db) (ReplayFast.packedGroup 6 0x3394673827304d1325e7188c9282cb059471149999cf2060473d496d992636dc64a469b8e92299a34acdf912d90a0e34d82830d291c7e0098015192d19fe0de871f0cfd05fe008800f02fd13a64cc84e887ff0ffc274499b9332266a265c3ff13350f261e484ca897f0f2425f49db9b5a276a65acdad1bcd32ce6d68de488d311a465a4413882632d2261cd090985327e64f8cb28977261425d4d039a0629b2344c4970d11388e0f28e328fdf1fbc5374df79bee29ba6eecddd14ed35760fd8d5c9a8f351c53a48a7914e29c2676c60b19d919461028650932f265c53b4b3f803e2cfa169c94705a52c6e58d8a728c1b10ac3064a798e2e251c3338a789b07390c6ca4d5780ce360a5ebcd571b2925b67068de118ce37d40358e0917ad21264b688489737243c5cd4d0794da1c642f187c10be5340e668871d1aae341c68184c31c450c0e53480ff06053a1e2c885549d0b143c652458d83ea01cc11445858b1a161273bc0730f1918be6088c0f0c5e2cc273aca731356196c58d4e6f9c1a37b46fc4305860a0bba735c2a905321e725acc03d16b139962b48522979f29cc58d895b147e1fda580c16116012c265e788488f4f29b451e87c116110d463e087050f4d0d3e1a783509b9f28e46e74e638bae174265bccb71c9539863e087050f35397e677896a9c87390c6ab4e279c4e1b4272ccded1be9392e2b48a5f1c960e2a40bc5f5163d107620e88169caf297c4ad4c3b8ef6143c61d497f9cce29cc5388e550d7e25fa729c6a5115939464b38e050d49393e4908d0c8e57244c201872a9ba308146e8496d92d21a844b64e4d8b2e1b4a30fc5e10c3d392e40187f3104536f65368a3d0bca1f3c584c6691611323e6478cb29b5f36f46d74e4994ce00fc3c380c905321e8a721ce4319dd35265fd83ee9a630e7c1c348f18aee21d2242c6a5090a32523f7c7ef11e235225ebcd3117ad2476485891d120d391e5f287069c8b0b0c1474a2f8bbe28ba721c8b519a1121663784848e0f1c1c424462f800a18ba689cd1314d939063e188849c7f18f4738470791ca25b2169c70705a538f66d88db31a2a32da5f8c807176d25de6d7897717e138ee6ca86a119dd38e6057828d0f3512163528c35090a324a298ce0d1bc2319c6fa881b188614c271bcd07098538d673c861b1cf52a1665c8a8497fb00ac5fe4c9d993a32ca5efc38d17bd38ce0928bc69c63150c64a47098b8a1c226ddcdbb1b5d38be01f87b48bab17542df4e2d921e172c2234e2b934e269453487c70b3a155439484218842297a1c0c37b070221aa714c027070d389e1cc8cc09c4b07cc0fa835e856f0adc16f4951921e2542711ca41102e1db2384c709170d0dae200836a9c43340c40b8d90955b2b0411f422b84562ab41164e1f8d4a331270ec08d1561386e3e38c6491cb1a944b3463791ca18da6b3cd6712e138666c98da49b17362c1204e179bea384e6dd8daf1bc138462c886d485db08ec176462b94be18aa705cccd1c0f00144ac4e05992632545f283b71b6d36566628d949bff205c6628d031b2b333c5f98cd91b2937f66fa8c4298b328345004afb9a06205a54cc6a5198a3362455c03d07260d9a151c2a311550dae1b58a9906d10bb61768c5892ff27b40358afb12fd2d9e3e08b669bef1fd450681f69be739e44dd8e7a94bb14b472e4a37864219e2169c66718b5012e02580ab146d041e08382d28c07180c52e40f58002172a060c0af0c1603d4534855901822f826f8c0890a7d0a9e153840b115523ee056829711f537be0e58dde9bd70e0c6f4c5e1145d377e3e3888f16161e7a6eec5191bb714242804dd592de25c26e9c7070e120e0a6e8c1cf0ad2176c2f3445588aa29a2130cce504c2339a6e7c7c91251373604483868d3f167434f4dcb9b622b4e5698db28f5724c43d548e788460e2c2c888e69b93200444688728d27200c3494bab91ba2eaa6e3ca271505370e6408dc29b8b15a4468435186a203e26e1cbd115fd36e62cd80bc943f1fac50f4aff8d4a2dfc61a4935926a24a2099c133024124ce53887f312651bbe3778afe9b6f1bbc37b838a9b6b04946534d258fd62882688cb390a42246a666cce504da339a142c125084908e611c82850dad010e1db838a806300c402140f386f203ca65bc88d071531de490890492af203463b47418ed21d9c3b5888b07151cf63a0873d12ad31de49885e5147a232a4bdc97b0c6d05661b1836702b231da5e9c4b3173d276640285fa89732f4c25c476d9b8e1db44ec4ca98eda3492298c76d0c7a34442984c3599522f4c61a4b898eda2e225ebc76d0a61135e5e98ca909ad25fe3b6897e92e3371c4b8441d97a632a420e49db9b8e276a31fcdc70c7d05be5e9816e92d32f4c65489688f072f4c654878297a32f4c5eb4bcf97a632a45e84b2997a632a45e744c197a613021f7cbd307dd12ee3b68dc709751a9665486a48cdf32a45e9866e930b32a44c2400b9952002c65b8ccc8a53371c6548bd3165214a21e4c76d079118de3b686369b5f371c6e74cb5995232d2659cca9196536b66e38dd09b4f24c46d1c59910e12b162b486728a0720344ad4043808600ba27dca770a062b1427d4da194e6197c4d58b1a95db07ac0fd88ea898b1d9c576446d9952371c5e9846d12e232ac2624b8f8eda25f45c74d9f8d42333a0d1c1290346)))) (q (q (q (ReplayFast.packedGroup 6 0x3224209800b1976331c4c68d89164633ec265849b090e05b43bf81831d1212c4459836b14da33440f486a119ba2b846f68cf31bae38dc520818b1b3a36a45398dd71bda22cc75986bf1b1238544ce863f13ba399c72a876d18962bec4bf8d6118ce32747068c93192a2cec6fc81d7196618646df418b9b121a846378415082632ec6638cdd19e638dc5208eb31912002c4c684cb093622dc69589a1031618fc5ea8c9313ba20d464e86a51ac2259c57d8d651b22217c40c8dbb196637846fc8df51c1a3824297881b19523854620436b94e619a4747418394ea12b441788311066030424d8adb1b3a12bc5478a7f1d1212c40c184b909362b6c54785f514fe1e3c5348a6d03d21484243816d0efe12ac2518a6719f20a8424f836b1c46111c0a284430c1e32bc09583e5046213640398c6c89733624060883314ea29fc67d84b11d122b6c257849b151e12b46ce848702da060c53686a118de10542098cbb198e334466e8cf31c6e2904005898d099636a44ce81e90a4222cc6408c8909563acc528850103b637b472a8dd70a1a385431f89dd1896299c01f8bd502b220d47198c9f0d4a35844b38afb1aca364442f896f103236bc6598694830720bc4188cfb0f8212e45628cfb097231bc20a8413001632ec663898d1b12132c6408c8910663acc5338be918562f546eb8835193e330c66f889d1c6e29046d4899d1c2a2c8468c8ded0f8220bc4188c391166060c17086d30b3a21345348bfb1b662de457f84ba830735b42e585d503052b164a68a10897320bc4188c3919fe38543e0882f106230e44598b2118de1054209800b1976331c4c68d890996320464488331d6637b468c8ac51ada172c25c85d514ce20d46158c9f1bae330c66f889d1c6e29046d4899d030533fe506820a830733fc6d9896d0d4a25c457d8d9103052b1633186d30c821654562423984720e2a179c63915e60bca376cbf315f51bae37586ed150534de58b8baa98230a640b08e44981f0fbc41a4ac58c8a216c56249fb9b7e32ca298ca411cf239a43b644f5828a1c4a25dc18312e2388224fc50d0816127a0c1cda91b7e276c4ee818288e329b42908bdb0ab2117c09d825b01a613d4551434f8a1e01fc11642598a122f6a089cc110226303a0edc5171bb5060e6d28cb31b7637e429840c194e229d423e8a6719f217bc53a81db01821c44533847d19f2111c305834f14d2060c29a847110d60574308860f09be16dc4178d6d0c962a4465781451c45076e53a847d14ce33e42f78a67054229d423e8cf90182283427884d309be0d3c536853508e211fc0c1886b007e05746a68235045a2e6422387eb0c1618443078a690bea388c0a28a91195d030606089211a0103060ed8a730d7e399c7598a7508fa299c67c80c11c4e111a060c18314ea14d423e847110d605741a78a6d1572100412c8c2b1bae00fc67c8d8919a214f467d8e891c2a11fc6378415082632ec150836b01f2331c5f08e5517d22f5441e80c11b3a111c699860b14d22fec6ad8b79194230d464f8bfd0fbe33144568e011b6612ea060c86b007e0a845f08a6d03d205740c1837506f20e3429f80c100f2240c11684c9124a29a4044865483b73acc0ed89211a01076e53a84ad0a7a33ec6ce8c6f082a104c2578c8119122f5441a8c9f19920d3c38e8e3719a2299c23e8cf9088e182c5348b7917f6135c5eb8afb178a36a46628cd9030611fc23885351c2a3a2405781db1b1234dc6158dd7196636446d284a314da2ae420082591d1635944b78daf1bc237ec005898d09d226744ed886b0c1e22cc49089df120e35b42338e691c1a319c3f08ded13f5389e2338e269d17299c01f886b095e2de45f48c8119a231bc4b48c93192a0a840eb819d14ce00fc536852109463a341b58e231942088421c8bfd1d16033a1a7ca71069e29d429e871b08fa28346058a6719f2111c3078a250415348e30785cb1522348a749c94318610d3e1a78a709d232484680434f869e29cc53a84b108fa299c67c8a55088e172c3338e8f94e628f44068d049c77011c02e49719976330c4568e3a869f29c41a78971124234024b8ca7514ce11f467c84470c1e25c4548882f1242241a4b8ca750a7a299c23e8c2b19f2111c01f87050c1e1f04238847f0f4625c45fb4e8d8542088c1574e8b8a662f6a713ca550b9525c625787c109622dec50e8921120e35b433185b10db616542b4831b0cf217243f98db6869f29d429e8a6708fa33e4223860b14d22fec67d80af1d663a2470a853508e211fc0c181db124234020edcc6f082a104c2578c8119122fa45ea8835193e33245338b79186a331466f889d1c6e32ec4568e3b15f62f14005898d09d212b46ce8da9133a0a842518d89157221ac615803f19423644200834f1bae2f8440c8da504d200ac5fe863f19661f7c72a83871c02277c6d98155189636ec6f08dfb190a25c44b78b091aca32544b381db199e05642908e270a1214ca721cdfb1c1938ce64981db19292c2665d87831aca367c58449fb9caa36bc65a8df91c1a319c0358e71171227ec62089fd1c120f246fa84771bc625ec4b888471b66345474083a71be538c604484549c4729b40f4836b1545379e2e58c5086d735341b58cc09bcb23744684dad857207560ea82de9a9b33041cf8e269a1335341328b9e84e7008404486f084d3) (ReplayFast.packedGroup 6 0x3ee53b8a71141a29a4163805114e6050c05786110c1e32fc18c8a2507f6245c68885f5159e03ec4058921030202346f24e979bb629dc3058a71141a3a5c21689170e461c947224e97896e2e4a74aca7714e22834072857312321c8c3928d6c98e704646394e9394ee07ac3d2891901ca15ca745c12f127931ee53b871118f5385e6208e171c1116a62d48a769cc705440978e4d94e6050c2274e479bb629dc5368a350e3624645068a70991b0e3c1b249a794e20fec4d387fa8c6b18d4646425584aa2e7a722c92b1ada23f2718c711163d388e3078c509ab735b421f426f924a182c440417982f2356a135c26f04d60e1a09bc1370491076e21381da81f729a45368ab101f603fc3684e2194da0b1c6df4e0783e6057a1b7ca6906de38c429f47b98f721e8a1ddc10307752c3e74488468eb71d643ad8b0f14d930f661e8e7880a701e402947fb94e21fec4e18a710ff6286437f4de78bc2232a6edc3331bb62b7c25b8d44884326944d384209a8b058c6a24ddb8666376a1dac7a10536069217ec2fd0769376e25b8b929b7f29b429081430479247e53888a10ad2193c48f4bc394da14845e14be38f5a353c3ce449799862f8c57d42a7892e0a9a6dac359153935f641e86e9193935ee3e183f89a5714f40568d2a997f29a407e8cbe9ac31c6c5128cfe805b299c152835f00da00b404d85590899356e0b9835e925f270c4974d2b82ee0b0c54b4d198e221eb44ac499f92322c9c48b40f794d203f407b49598f3a2bd43d148e3851a238a446cd9d13aa267c6d88db31a2a36a44468a4112b209b667784c284471dc467a826c840f088c10384fc85b70b6c37f4d03835e2fda258c4b114e9335e5338be91ab532a66df89da98db2c244b48c6c910f221c6c44c6d916a3592627c2a1055d0ba63ab875f05760ba2599cb411766325a3a0c8890e811f763e08a690c1616743ee81d715e52c5e3e082a90f4511ee5a3847b169232724cbca750aca2c8a494c5e311a911ee6798e0708f51bd62b486f50ae11f464918a3b0fa224a2467ca6d189a233c53b4955906629fa467c71b146a24645068a708c732834538431994ee28944cb42e992aa0c64174838a8bb32ccc0d2447b99e62d1c5d9847a890b176431c447794d22fe424243c9879211da466c8cf162e2332626c0a514e1304637b86d485e729b43e0870505e52dee4068931176d2cf626184e8965f16743944b158f8e1a2c54881cb19b52c0649c84868d2f182c34b452f9c1214ba57fc0ad18212bce53487c7125635ea56dc7c71c992b165e28da8951f0ae416f454d83fe1e32155c2ab0a990bce536865d0ece0bca460c8dd118129462bb8b150b2a2cf250fc46707050f9e3e0868d0b2e0f9a4bfca91165d0966286825890b72bcc31c40a59d2202923b6ca0d1d251a6e0b38db4862f0c5c1c5469584020a6414745d599ee335a281ca910a060e0a298c92119ee1ad45128a1f0705146e0fe84a88a07166c3e083e689b32f841c344bf8c22183c2e58a6b09031fac61940a594ce29d424d803f014a12fc2408a450aca00fc4908907080a2934057843e897f299c0528a7519f2248448344bb815e182c6508a68893f1c14262873888731914320438194e628c4281436b897e146a0c1ca730cd23a3a052ca75014a060c419849b14ce21ac1c08adb085a12c4539880d106220bc6a78b211c4e2d3453984671b4235b47318cb6814b030453a88331646060c052871109362a3c58f878f14e629a425184ab105e0564536852114ce2ae467c840b088e172c38981451c4505666918e60814b030453a8833164633ec6c484bb0d4231bc20a8413001612c43bf849b090e05b40f48bbf014a0dac66889950996060c53984670d7e399c4598ded15c2375c7598c8119123a246b68de914d22fec1f78835193e33245338b791c2a135c72a8d02814b030453a88330efe126c243816d097607a44598ded15c2375c6ee86a11d6631bc20a8bbf190232245918a8f19f6060c7448d890826002c25585210a02395428682190446087470a80a5093612c43e0849f16f6313c0cd40a599a226542658a67007e2f540cd8159106a02947198c9f0d4a0914664871d17ae10e42228e3715f614c225dc0c114ea20cc5df8a6d0f82060c382849b151e12c4175849f06d512e64018d04893f1f04590818b0cc616c42ca885b160615a42f6418b905e379c6b641838306062c2218a7288f72f9464e41d794d235f40d2418b94ea062c23d849b018212c47448183093e29b466884bb03ae06bc07c803f14cd075e6c48c6f082a104c65d8cc719ba1a84679842d086610d475981d719f638dc520800b131a266c6ce8da9133a22cc6408da119122f5441a8e150d423acc72a8cbb193e358457d8d91103236944ed8ded13ba312c4bf8c671c1a37e465a8dbb1b5e36c46d98e3d12de0e741db8e4683af075c34d8b0083af07a414a84b917f20fbc6ce8d8918de1054209800b1976331c4c68cdd0d4233cc4cd8a7311661afc4198c811b42322441a8c9f1ac2130c5208da903ae30ac53341d79bae37b470a899d1caa399c3b6863f12d627744b38c4b0d4a25fc6498c9518ce075c706861913f637e225dca7509360e0453344b9989a23da24fc18314e629d425886691d1d062e0c18a730316110e418882f102d062e6378415018229d44198bbf1902)) (q (ReplayFast.packedGroup 6 0x1c4467f8a6d199628345008a730a6a14dc46188c71192106c548878f14d211c43c380af11fa08bc31c89b1065e2eaa117c95f04c604ac325832d068e06741c1847f046e2ec4224420f97761bea04aca6d0e2229c45068d3b0c22182c2e5860f171e29a4325868b12fe1bfc06987a3028a0d143e587bb047a15ac0448b96805300a43808081012a00fc53340958936299c1508727088e12ec04a41a3815e2e84533409598260e1a014ca7109360be4489890f1222285c533834b0542009c03c8727070e00a406480af18e6299c150802700f20e1c01480c9015e126c1d1839f02b629c45068d41034623ac1078c5b045e0f9404a868f15261f2c5aa8243028a02342e38cf7195d02560cf82d70d461f2c04a82df13660f7454041a394ce009c03c808105420e1c01480c9015e250461082a109360b5c3cd8a9301f22a440d188bf0c52178c0298a6c98e71c943918c2e8e4f1494094847f045e0934393876d14d9316e3e08cd505ae067a107c20f1982069c6518a6c804f299c150809b04562eb40138d2e98431eec3e4857097d712c460a4ad395a636ea5ddc0810b8a226c548878f14d12ec60a286d897572d342b4472f8e0219e43978d0b068a257a5cdc5711ad12e5e0fb8180971f29c430885cb0c1e2894325895e934b1c444758c2305522f8231cc9a5136629cc256845281a7034c0a2897e86370c6c00086390baa29c218dc4ef14e624845338017002a3a442b28cf90d962b7c34584470c1629a43078307093621ac0008cf70bea134c26f84f10a6a14dc18d8a67002e00542b28cf9088e183c67b8d6114e10c6e5368b8f14ce182c3458a69002e00542b2803f09360d8c6998cf9185618e45398a71054212ec65c894d18b6156c1c3865706352e3e53882a1097632e41c383a31a9a0f9465e8aa28637000c18d4b85895e2e4a584c66512fd2bd615086d100a604a435d4ae38e36302c6b04909904e2422171c2e314ed225e1548c9887fb29d429e8b2286130c2444b83fc95b3299c2018be695ab330c38e8cdf168d060e53989d3030519be5ea885719123274662866f1b061072567ce81108e2e3a4e2c70f0c51125624a8488934f38dc2618cfb11f636524b8ca6917f62de45e8496b801a151403b893e91a329dc38d8bea913329dc51889268fe329dc29e8ae28f07299c03f82a119311b2e22389070d1320bc2e545bf97d2299c5348bfb16f22c22292c1291b36069a248c91115a910ae0f48a6d03d607c4610441d97aa215c6448c9d106a1a944b88cbb0f0610746cf896a8853126c5c2441783d607c416b435982fa23ea188c93909361242184c76b11320ff2028c33300a10b8e29084fc812f05e404b40a194ee283405041c3904e2e6a050ca25122d025e0508097038500be055802e8233249420b40fb94ee245c48d81eb16e9021e53887f31ac50146533808714d2012c53885bf14ee28342d4831914e629b40a182c700a210b42158429123634443d2847506bd014653885bf14ee283418c8a6d0b5229cc0a18a67010e29a40258119096e269c0288a7114ee283418c8a6d0b52007449082e3124200745388a77141a0c6453685a90fea03ec44042e39762244c481861101f6183c3f5831080a30b8c53b8a71138a0d645cb805085c70b8c125824f04a20934368853f02960c2443585251c9a355c34442e394e229dc506831914da0b1c5ba891b12320b8c4a587250b9630ba23ac54f04790c4651285f5122d021e5338a710b7e29dc50681190b520c645398a6d02861b2c137860b124a2b24481840517621fc42168475085610a448b8d1106c621ac0f58035071a0d7c3688ab11546091404680870f9614fc5b88621077208dc2b483110be91fc625b8b9286230c4446846cb94e216fc53b8a0d0c162494365842d122e1c8c39285cc8d9709bc53885bf14ee283418c8a6d0232299c3058925120610145d885a914e612dc56c8bbb08ae269c0b986cb06120c2c368835f0fe20eac39185cc8d9712dc67b86ca934f29dc0f587a512320c2c2b9480b8c7e27723fdc493072221aa153c535054d16fe25b85bf15be2e4a2dfc4b71a89147e1c683930a3d12f616684bc8b5f28e449a441796e216ba208c53d0f3d01465388a77141a0c645368a69058e014448785a914e6050c3fa84b70d96203c185830914ca172c2fa838308222e9c1d584550c3a05e40468089038616fc0c080a1012a156465384168fe329dc48c82d70f962dd2365c31914da29cc53b8ccb0ae6344448c872514491a4e5b6835e8c4b29c432789ab0fe1188e53887fb142a269a2dcc5c90e71147e1358d08893f172424f4417854a105a207c51f081e12f22d2cb5f0dbd12064a284808ac328f45d545398ad21a4c1c54119866604621fdca770e221692029c6d100a60e1a1d9c62515ea188a1acca71138a19244a685b882331a0408c431994ee1c6c63c41198232299a17ec1511d150bee16385608233376c08c85a914e104667238ddb14ee29cc0a18e9714d20b1c02582fb085a04646398baf14e2022c50687a51a2208f217dc921096e0be46ed8e471d2e398c53b8a69009629c45068e9301f623f474a82fb14ee240c2028a71096e29a40258a0d1d260d6417e87230e4a173217ec2c714ee24643658b75113601cc18c42fb891605cc0bc82a5011639dc29c83b305fa0bea18cc20f14c1) (ReplayFast.packedGroup 6 0x6400d8d7081bb02143c740d7906620bc41885f5182a1e3a05fc07f185a0d1a014c827017e299c27784d301ae037402b8a6700fe0a843058a6909e2134c1a784ef00ce00a464d85ee81bb01fc20c85ee81af13c4269805714ce0a8403f809b069e13bc47f872d1936019c0c089f314d102fe537890f0bdd02e61508bec8147050c163824880cb01ec54a4057924214f438880bf124214f405c86cb01461c4402b8a0b00ca035c490853d01721b2c2028a67007e1c4402b8a0b0012137c27880af154e0a9415685cd018a001c3c4808100be01a457c8aa281af1014533803f09361c4406b82f90b9623e45108a7081af0ab419d8a9311622cd205fca690f1e049c2ce8b148173028c02b853d14ce33dc03282f90e22002427784df09e214d429b8adf036e06f4690868b14d21e6c71c87a30552083c06b8405159a29bc694846b14e2289417c8405159a34a40408a6f06820ec401f80b918a6085c05f893906be037401740d794e61c443458e39037a299c01f849b1c9229c418d8d231971028e02b853d19ee248403282f90e2217bc4138881122a243435a80a30d161e8c3d48a71019e289432585cf137a2c42051c82705f2172c5108a7080af015c490806505f2028c2f7882711022454486822f104e1f243dd8b070e22035c3898a70845f172c5108a7081471f2c58387c10f8e29a40518a6719ee019400484ef09be13c411781b706b602fc1a58a73146220344e985790cd50d6e533803f0f8e29a415282f9153a10145668a6f1a520a84235422f94ce00fc00487c714d21f2c58387c101460a9449086cb080a2a743e38a690f821f2c49086cb080a299c388834b14e6097c53840d78d8e0b8441d85cf045d02fe01f8a6d017e0d042a6893906be00bc06b8a7109ea08f21a5c03f0936019438884df09e214d429b8adf14e21f6412f831b8ab2117409788b108fa114a051ca6d14ce248438884df09e20ec400386cb01fa02242028243047a017c0348a950f62238a02bc05714de2b7c29e834b14d2299c388800909de13c40518347000e01ec18d80af112e23aa18dcadf0a7a002427884ef14ce0d2c534805714de028c1a3800701fa357a0c0c5590012001c1c382a51409028e38883ab00ea0c6c2a68a6d1816033c538405795be14f4032834b14d2299c00484ef09be13c41ad8a73095a015c051853d00ae183c30884f1001201945338adf06960d6c5398a6905f21c4427781810c1e02bc509806f073e04ec2a6808100ea1c04199835c873f29b45718a70830324e41a380691802033c53840a388a2112440780af05f212b4308860f073e01bc50980a3121e23040c040a3807e126c538806f14261c440678d610636085c551808101461f6c380418194e229940c08b8e873f24e424d84dc86bb14fc50b40578a7a13c45338adf06960d6c53984ad14d21c4427788eb18460ccc1548e91093600fc60a879b1cc21f2c536835d015201bc2a68563011604ec02b80bf0e290d76536800909be13c449c8347055e001c034808904790d6e388825f14e10d2e388860b0f1e2b244198c15095a29cc12f8a70868f23a4349432f896e0ccc5c940858d1e122a037c08500dd033e5078a2514010196067883300ca29bc004832f076214c4538432f94ce20cc45c8a690aca0a9419784050b6d0cbe533803f14990196067883314ce13bc2698403065e01ec03283e2865f001c2b283ab00ea0f6c45c8a6914e21534536832d99ee358218dc54f0e3d033e53380cf063630aa067ca71019e29bc5338cf9088e182c534860f015e18445098711001213bc2788a2514020cb41af854f00d90cb6223860f076235b42db42178a9e24fa067c53d14de299c67c84470c1629a430780af0c2200fc24d871109be13c456f816d16e6033c5338a6f19f220bc2db40cf952229c40778d231c4e05145518217065a299c15487ad019e31345f0814b0ab10cb63d187cb047a035c15080ce8637299c27784d31d22100c03f83da84c710142db425f941e3022117c6151401083e38883830af20fac3988b0882b32cfc12b825f150103be3888383144a192c4bf406580ca10fc0578a948013002453780ef00fe299a077c00914de13bc26980ef05ea29ba077c3db0806299a04aca910f1d00a60578a670542026c5e483868013000426984df09e214f429a853715be0c6c17c80e501de0bd41788a71141a00a418d8a71141a0bc417a80ef05f2000429e8e1515be1c44533803f1bda38c45398095129a27bc2e58e89170a23ac15487af0f52111c489800917d22f5400085cb1846323c637871111d61ea43d782a9190229c47188e691166299c01f8a0d1caa375c24d8913121e285c6c48bbb1282237c46c8e0502b21a34548868f1bd631444d28bf714d229b461b815a82b333ec5ea88570826332441a86a5198a337c44e8e371482002c4c684cb187a0d741ad87110f1e05645348bfb14da33445bc8bd710922bec6c9885f103236ac659899d1bf218fc4f18e0d1896319c4f6806b1ce23a0442384a1079218dc41b8e7d1cda396c6208e091bea2b4c6f040099776250446d85710ade1f240048beb0f35025618d8a710a7a38c417c82f514ce00fc3888a0d05e2126c07780e50002137c2788adf140233fc5168a23012a0aa43d787a917361cbc4898a17041e0efc29e87ad055229c471884df15be))) (q (q (ReplayFast.packedGroup 6 0x2bde52d8a728eef09843bb4acf906622e24a7cd0f0f1d208673889f5159d0d0e438834310f11aa620286ca805f07ac0f281e70d521e3c340868f0c1623ac154849b0aca00bc492860b0f8e000404a8bef0bc202045338bad0b3a15f2017c7a5006e1e3c30588eb0d1e1f1c5338821005e2eb40858d848d53182c20289251205038621689430d5100de01b894f02b6067a017c2a9006e299c152802f01c21132571c53d0c160b5a569c02100c92b3605788fc957b20bc1314ab78f8230fa55ac16d06722daa15dc75f05761d5a470ca690c1624ac394463588fe18d23bbc8b50eee29b4001825d070d1b9640188e111a516462c886e50ab92ab62ee88dd11a925765398a3d101a2572553c1e90d7500b62f28a3d0059189e53485e5124a1f0c305862680871bf40218be4951702043144a65870620144b14a5794da198c3e084c50ee51a9e35380030c7128fe0b18c4e8fff1274258848c869715a43ff834a93ff27fc53b4a33944a31c2505c49b141517ce16c8a350c750bae53685f30bba28f433482eb04760e2c52f88031345282e1998b82940b182c3c18a6887c701fc1f149ff944a283c48b45778aee17ea16dc2e105b5171e2e3860b14d234ac53345c794e227bc2e38a6c93df078c53886110c1e27bc3cb80a10b1229ba4f7c0af0a7a291c53349e3894e12d454049cb9066209c4e3c49b007e22c2119c23307b126f64a08081018d26ce04685e5048110be5ba88ca871318440d681ab185d015602a8ab0870b2ab411e40bd90e221f405e8395085d03c61c4838501e108a603f82291a3a143c48d49a58bba237451a8d3718b9267e47e8907015e1014032497f852a2a2a484ca75095e109c246458b8b3a274c2c547599256242237fc5210dfd0196533855900ca0e1a2e9c1bd036e04ac6578a708a4f17042e9862883ff07f40ff88e885b3149c51f8a72858b0b64162875892d7322c17c8362929f00dc5f049498d422d04536431b811a0c6a49fc2a514cd11a62348c93082610546378abd1929247e5cd8a6e8dff1bfc53b4371835a2c221b7c37106dd227e44f891e86b72ca41ad492d962a29a2478cb8514e900f6010803c91c707d44b543dd928a0f723fdc3330ff5076e0ed8a7691a335ec53444079a8a29d2155c4070555146e28d8a76918727446e748c19af229ba44ec43103fa2f1a31dca770c7625923aec75d14d9216e4ff8a7689a70ebc269406f815201ba197c32f14e91dce536885b0ebd0ece1d98a6884471dcc111484783ce39da41dc33f16d918e631c8e00903335f464747db98fa29da3ecc01d00322f923e2c023003e2f923ddc03f14891e1e1638c0d14ad1cc64a78a728cb329d432c8ab7091d19d653b8a75133e245c539842d0ce9064e0c98a6e8e5f272c2b8472d947a2d6a393c3b90d4d1c8650a8a1915051c4e5af843a8dff2ce45d38b25124d131e71287a5098d1bee5b8838a8d6305f432c46a38cca1b62349c99f14ed19be51888d288e320cc238466b90662efa32bc68717c5191617a89388c87195c322897e88a729cc2298ab5089d18e6701864315ed188653485970c0e1f12217c94906c9064e17a83da8323064c0c880c684930bd42174067893613aa02cc06700b2092212dc55904b62f6a30ac60b0bf324ac47e45ef8f3e2c2c3cd45c78a4a29da2dec1eb0e361c443ba8a6c8b1302bc5c8457d8c42041431643e1893638ba030c06117fa0f822a7cd5914d914c653b852586322c945d744f5944a29da278c711141e24b226fca0d122d137653a8173086a115a269c0750a99131e4688a6c894301f4115447f938e29c2238ca75093a121a235c7d5141e13ea221cc9d0dd2323a20cc82711e1030e061844887d7128c2558bda87cb0a5c28781f117d90f8e0f8850f01350f763f48c32877f1c845c343a394ee1c2c519857c873f29cc4e98d04873735b4298430785e20c1a1aec71114150d6e3378afa86972484339431b924217e2131c9210b7908be6b688b8842f299c17a82f7054a0e1c2ac8c26841f0bdc1b64137849a04da06bc405088d015e328838a807b006402c86f0805b24942c4402b94ce100c01a889a800f001c538402990d6299a013c02b0d610026126824f1a9a0e6c1d18386800f009c00484ef09e214f4533878314de00a402b84d309e2001c03c8c2c80530a940148a67007e20cc2b28263149900a60148939075639dc5718a6c805313c402b802914ce00fc269849b0542149401680270f0629bc00484ef054a33ac1c388b1080a00f4533803f093613c402b84d30542149456f83a90916009c02b80290f0629bc533803f093600b415084f109a633ac1c388b1080a111c3078a250802283426f85350a6e2b7c06b8b9905f21fac1b380c10bea2a442e5814702aa192426380d281af111c307822b0b6e35842218a6d14e6128c660403d86be0eac73b8a6d1ac218445ce402d80ae299c1508027001213bc26984f100320074003802d054a05b419c8030804f00a402b800909a613c429e8a690c16035c23f847d041e0064003844714ce00f400e801b0032182c24d840506ca056c01380f900e624ac1af88fd075220bc2fa87c705ad083e1078a690c16111a107ca6901ae11f423f80290936015c26984f1080a083c458836514ce009c15080790a4a0e1a107c03f14cd035e3058ac90a7a2b7c06b41818936) (ReplayFast.packedGroup 6 0x19ba29ccdd10a7135160e3819e84cb36c46d983a1073a09922c5c68b0b15223e345888e8b171f1c2c54c739b3a36944bb4c57893631ca471c9d318ad004e00988e296bb09f45ae4b1f93a6307c211838a873729c46a28b1f0e4a1c8c1cd4d4594de1622656cb4106bd30b603f850f03e630b205cc0b9054204a41c38559195935064e985028c3f143c53787eb14e10af63e582bd05ad042e08580fd0c3d1d661f983d8884b182c3ac4131824604c421a842489b30bdc24d84d88d07182c34149d193a229da528ca67054a156403d80cc84fb09f44384601904e29422e4c5c90ed223743004d3794da1c143e18a629a5f324c64a87d90dee37ca4bbc9771b7527c64f88a728d6329d429e86b09a4f143c282c4fd000e109c28243598a7a0d624b7cdbb1b5e32ac4b74ccb999629ba689ca6f19963892688cd270325181653486050bbe1762685c2950f7d20666a4881889e328c4278490994ea058c4844bb994ce01fc201829717710a1621a82849a130a843ba461f8c3e29a2593ca7707f62c9c6bb476180fe1d8257ecc1f15fa315a67fc4d30e8533be16c8a310c751dc605780b30f35094e3b8825314d933a653a83330f652746213865a8f9b045c49c45af939e1f342d7482180d6208249ac7c7147224d224ac4a5092924d64e8893499bf29dc0f482bf02d602cc147474d94da14843a64c9b94de326c6264aa782522a9a665c403168132f60f48e20995f03fc656c03901a1329e0f6806c867b167419e4c9b85f21c0223ac2d9146a11d2645c0fd19d131f62fa809498f30a940684c7392721222632cc810dd2309a62dcad51c6d2dae38e8b4719ba23ec66744ff8936037227ec4ff15be13f2197ca7516d62b7c19745ed811a17b2629c4a309562a02628ca0d14e130ce0a282d91a09259e6e1896689c710b416c84e310b530266c68a7096b735b44e9880d12422d6c53247279012258a31cc7270c71135e5fd8a6914ce2de426b46458806134c3228ab897bb20344e98d0c8883203422049a18862381a4cec99d134232ac6d446a597ba29a2144c28918a1075e534860b03ae22e2144c28914d2182c572428985122fec1f78c8f18de302461981cd19ae1a92619c28917f60fbc6478c0914ce2de426b44b994e628f425c876285130a2453981eb03d22b5a5f6c59d13a61a2c5488bcb9256201c6b688708c5b274c5e54289851207a4536428994ce0a245bc8a7502d6058c347862d17f61f040f588848c5b0fbc64784d718110cfe5ea883485132f54144433d926218b2144cc8f181231941448bfb14ce2de426b4289991e30246378c65190220d43528b490fb230cc6288c7318b6314c144833d18f10a2653a833f14ea2fb41448a7e97db182c3e081eb140e34845338bed054a00046f5826f1a662e1c5374bed8f420aa4690859d0f8a324c5f688271ada1c2424d8ad914dd2fb61318bed01290cfe19b83391c490cf653a833d067e389263cca75095a3172639c00f002e3892632cc5314ea12bc62e8a75067229d419b8e2498b7316c6298a751c4a12c419b8c5d94ea126c2454c5b8962314c62d833914e9316e53a849b0915314e5388a75084e060c628c1e914d930fe6898afa986732ec0f881e9198633ec5368ccf19b22bec7058cee984f322464e4c0d9c6e07c467d4c0983e207a467d8dfe8c8706b40db81bd0e46190a56cca67007e100c56c815a85df0cdc177489992862262554c7c1155128ae19c8a2a937b29bc33c89131379300630786110d1229920a6cd7f0ab205341ec4bfd9562362a5f6cadd01020a4449282a914ce15f42264beb94ce15f406546b781021ada5efca3114012f2625884af0d021b5a5e3c2b305822a025ddccad14e12ec62588d46847f1f2c3e0823e975f12c463246838f8e1a0a3c8c79111f92eae2e5843e9743248440288ca973b33746794b9b94ee07ec32d43f994d21f3c1fc4b979926325437986f91505169634085a480871c0c0214b8f81621d242b28b8785ea2ae25c2c83306662eda5c1c911121617fa5b9c40512052db65b68a7496e3297c4d14b6b96d629d25b6c3331a952dae25b8333080d10f621684b1087a256a210ca6914be108474341d794d21f0c0eb4b638c7634045374b2394d2074c2c9855510e50a3653489250f8e2dec2ec859d106220bc2f0892d0b160e0a059c28d016629d4057833b16451dee3bd849b03022f7c1c34b5b8b3602f243dc87b015a299a43dc0af15c909f613e887a823329a43e185e502311d8e1c584c50bba1d8a0fcca6d0f8617940fc4b39928e24844068de714d635b46d34a7d8f862d8a32dca770a4218ea21cc13d14f902de32d8438816729d40598433086a1d2453340b587061ab41ee40b394ee02d45348a75085a299c05980b118ea33dc0938a730bea226205aca75085a02bc05b80b50e8631d453b8a73167222643928c2e968329bc03f850f03252ce653b872311312bde2168a7711322bda2d1c24d0b452ca63ef8aee95e716745794b1589621232505c10b00f603124f1c4b10cb11de61998d0e88bf1f2c15e82c7110a29a222ec4271415116622e845908be2f6a11ccd17047109ae53487c70c161762133cd6d124221c2130cc951926339467382610ef2150a132c26b04ce09ac13289e284cf278c13383868aab1ca42aa828707152c4653382a9007e031a584c7771ac9)) (q (ReplayFast.packedGroup 6 0x260c4c48a7514d22cf44a3842d168e0ccc32c4b47835635b46d14b3d895a24ac6864b2381660a3a580c54513b52bce340879f0d321b6a532ca75105a058c3e380850da5295e34b871c94830ae412b8089048528be53b853d173527be3468dde93b714840f48d26934f261c22047418e8213124cec92111f9180649086008cfb094c33e48ad999e239244cc89914e91d5e53687c10ead226624d8b0090f729b42f1844090af274c406887c908b29b466886a1107b336413648358e22001c4ff41d794d2182c0eb43ef87de327464f8abf181d20ae66f8c89193e31946378c0e8fcf18bc70f86e918dd0d464c283508ba7190c34b898d0e3a174a0b7ccdf02dd1d4e6e08cb28e97370465a47359b82276a399cbc513391cc65e28daa8e3329044ce4717948236aa261ccf109851b8e6788afa88d311a466346ab88d23322005c4690015104e2098cc68d2f104c66446438826002a31acc35115918be61a8cc48bbf2f5441e45c997aa215a1f7c3ef10790bb61768a728b8f18d453845b198ae29d22d5c1bd1795168e0e88b228a071c6438b85028a4b35b453243718e1a295a0b9c1bd06e104c60b98130892b125453a428582ce0a1227ec4af175d137e44c8a7689af137c53b44cb8b4629b223bca1b0e950d2e108834a888706e405044398bba17221ffc4fd14ed0f764a68642816f251c05b41e583ca10e218cc9251bcd08e6046844083df1ca411c41d795e629a20b0c16103ae11ec6c480b306322e44537416183ae2fa45ea8857082607bc53b8a691a92110c66481611abe357453a416183de29dc1ee81d714d22fa45ea8857082635242218d4d058602b40b0829909d23034147853d14e90c66413890f0d2d075e5f483ff17aa075c64787ad0d0216d20ebcbd510ae104c67d831907ba11ec6c487051c821a2c36281d70f0629bc265861487ff33ec5ea8857082629a45fd8d4916f2110c6a6831907fe1c1471b8d79186a300c63743dd97d22f5442b841308f636246408c89088635341ee8cfb06320ffc3828e37180635e463784d7106a11dc3c18a6f0a4a1a2c2658d548a4b1c1472044cb8e121ab21eec0b307ba29bc5c843dd88f63a446c443bf90560f7218ccd4d06310e8e4a183a283df07bc38883bf0d022f5442b841319f62fa468c8c031a92355c2218318877f0efc5ea8c8e877f29d46378415082607bc67d847b1b1235341ff8e370a4a35e42d580af09961f0424d803f0e22150454987a1111e08d439a8733077e31f45bb88450d5516ae26587c1172229bc51787110a8229bc509860b1a42243c3d087330fcd132e6378a6917f62de45f48c3486a326342d841ef83de29a423d89f31b110c661ff85251c6d07be53a85df03de0cec308860f144a29c20f7c1ef0bbe132c23d8d89085a23c439888f114e616ac4138baa83df320423481ef099633b45fd83ef10ae31946a684d71af22cf46768bfb07de215c63287ad0d0214f45eb8cd106a216245378a13063107be26585df0c5e10b457f87110f5a29d45df804b0b8e0cdc55481ee8c5f29d46408469099605ac6768bfb07de215c6328d4d19922dac27484d7134d177e5388a0f0e22082c53a8a6d02d623ec53a8a710a7a31c22e9ce3707fd16c662d83fe8a4b332438e44cb899631bc20a841316f211ec6c48a6d199e351c4138bd5191e2d1c27484c31b2a2fa461a861517f5132e53a847b1b12209c6ae87110996281453786110c1e028453844cb88f636245ca8a6f0f0511ee23d8c6f082a104c2e9847b18de105420985b11336177c23d85b10996266c53a852517aa323a292ccfb02d60a642928c6f082a104c6648d791abe2dac5ea8be908ee20d4640887b1a85177e65d8cc715aa2f5464745d39aae266c38e8c6f082a104c6648bd5191d149653a8cfb14e214f42928a768b6311ec6378415082635345ea8c8e88f711ec2098bd510ad11ee005847b197635c42e98d71197635dc4cd85df197635c46bb8a75133616c43a9831914ee283c53845df999e2d1c4f78a748ba729b46ab899b1ad233245ec8a770dc629d223dccc7131a132c4cd8ad519f635a42e98d6919f629d43178bf908f62f5442b45d394ea29dc38d82970ba629dc38d8bfb17f21f0c305892b015a2dcc5c8803f14de2a7430a859d0afa20c42ef80a114e1174e1f78857088631943e0868102ee00fc24d85c717d235240b7892b18522de45b986050c2a391441889cb0cc6174c0e281a68c5f29d43718ccf19ba33cc4f58d6916ae0fbc42b844308f629a43178be902dd1b8e3a986e299bf0fbc42b4bd997aa215c2218c6517b22fa46a44bd98e222f642e38a7493df27bc6328bd510ad27be3d686810b8e0d423a9c177052e14f40598a868b631a042d889ef19da33246bd45b194ee35fc3168a7314ee14f4213859d0f8216c453b853d052e337a2d8c26b0ea616c46be4d7f94d23572371cc651aba1b8c42b4d79999235e26bec16b093612326bdc4d71af333141384d779ae232ec6a68d4714ea27be38287ad1aee27bc5544d7798ca2f5442b4d7199f6132c6ab8cfd197535a65368cd10d422e726afca6d199e22d45ce4d5981fa01ec068447b9a563204644847b1aba333c66e4d5799a229b400586a1132935360058cc913192d1e6648cdd168d35265348bfb16f205ba6a3cccf14da002c4ca898d116a32ec663466f901a) (ReplayFast.packedGroup 6 0x2b3c21e8a52948f29d4539886902c526760598a4690ab28f42f1844090a7183c4ce42df9b66345442988551b89095e12b82de978b394c5324baf92de378211fcc89047d2abe5368a3d155d2e6e3b58772972b134c1a34b898e2229da53dccd114f629b25bbc5870a461fda50fc125023d10f621e84888b37166c50f44b7896e29d25bac04b19fd2dae059828e96cf1c4412f48459c3e21121aac3551b8d2d8e6dd874a96bb02bc059879c8eef18643bb46f59b221bd25abc5991bd529ee70f8a7a968f387c729483d94e62cdc72b4731998620f225bc4b7080d1bd639886f4967b29d463a88f090d329d42138868967312bc4164837885a2efa31bc6371d1220da2dccac715be122a173ca6f05ce16e257dca67148a29341af4af3880a241a02cc059186d209653686d116e909ce536801904e51fa641287e88d4b1f1c3524af194ce00fc24d89c71c520d92315c4270c5629c23bbc7771acd1c1e5368cd10d421c1a564c71d15aa33f465d44978d42125a376c6e91c3e1ba467d8a5919fa1bb46688a7b99b229963508d34904337e44ef8e0d1896319c4104a5999760e82519c51d0a2e2a024f2c37708a9201e403827c936f182c6ef49af80fe279217dc2fb14d9269e3e587c10485262e5198a7680ab018c02a47179b221c5a0b9c1b7035a29ac0b9494594e225144af47938f2623f24c4c8a913d9261e3408b668e5b24c4396485f9b26217a4c1c39b037206f461741a1812602440d048e98a2e1424282487b94b229da3f4c7e91441215e5368dcd0a9d20fe4d7838a83df29a42ce81ef0d4907260b1849b039120ae73c89b71cf51d6e1f48c6518dd128612784a08e9b320441546f593f61d4c6558da48d4f182c564465588020c8a322c16b052a0a3a1b3cb9f06cd177e3e3868111cd111653886531436270c5dd42d18ca629c2158c2b105a21d6a1f4c5df193a327c55f833e843b087411280c685272e3414943a792422d721d2c39b1a750e867298d350dc60d3635088ac852731043538e08847f32740e6423791ca073210cca73095a114a04cc3e101320aba103c5cb088e10147168a670936313c01f819f0252226c03c815a83ff29d44a18a77040e25144a385cb107e07fc11b89a7011a26244c589871306248410c894314ee25144a385cb046e269c046823f124220c447e423f94ca29aa10cce4f0dea29ac536829b0f021aa429081e9197208644908881093614f447582a9088e14dc29a88df142e299c0048c37007e2ed40ad8af31526067a10cc78314dd081e0ff89891306081c7278a6a840f08dc4d3894314ee081c10c81e91a0d086610c8cfb00be32ec4c281ff1b3a08dc70a89a7011a3a244a18eb314ee10b46408469131a24842f18d070bc233446b485210cb61a845fd8e370a022d8c5378dd71caa20ac2748d891166330c6a9871919b218fc69a8d911b4a1d4c4ef8c4b1bda37e47068c6700d62e246208e091bea37846dd8db11b660e841d283a7073a195416586f0843307fc53a894314ee26244c181f11c9e261c535887b14ee110429e83ab084e02342f085e314d20afc3a6899680bf017c4d38857046e250c103c08d14ee178c53681e91c41017e42b894314ee10b44748a6d0a42017c1038a7b03d218ea103c21911d210b402f883f128629dc5368521134e215c148829305360eac11b8a750cb2226424d8445090e299c0468a770c8a29bc50e8207022e0fa2103c0a51596194c3d68557047d017e4a18a7711d229b42908219134e215c149829b075620fc11b8a75085a111c4758a67080a0aa43d6820709da309455c849b007e045c44d893918ba2fdc5f0844502b6017c5514207843233ec47489a710ae0a4c4a18a7717d217246408c89053623ac3d68c6f067e327c52b8e370ba608dc5338b790f5207fc223834d080a3344536883f1b3a38547448a751d6626244c389831bda2ce43c089210bae230c4ce8bfb0d6622044e58d89093600fc38c8d5306ca18fc5a682070c8a29bc4598cb711be236c72a89dd16762bc45bc8c35198a2bec1ad8bf3186e2f92578cdcb189621246c889fb1baa31cc6fc8af0840f269c42b829304320a6c47582a90f5a299c53a894314ee23a45368521085a081c1574af19bc6321256dca6f143a2502474c9a70bc6215a10cc219134e178c42b4219928629dc53a853d134e08dc046842d14da148415f81fb04860864280485783fe26244c18e4f14d520fe4198921128a251c2e588fc8deb178c7278a6a8b0329d425784dc83ff07fc53a84ad085a19641998a748663166c2c0883f10ad07fe0ff8945128e172c6ad430198ba0cc449c41ff934e1bd44a18a7703d2250c53b8a75134e023411b83ab0a7a0a6c4a289470b962b6c3cd874f03fe1e74180898b130e260c2168e210f9223a46128a670f02111c4ce8865064a0d3436c86eb14de191237ac5e314d91bae46d86eb0de923a653a8a77011a0eac29e829b0b961e6c0ff84ad0916126a0ffc7cb11d21f0453681ff0e992b6e4a289470b962b6c419892111f92b6e53a84ad085a3052532c5e3197a29b211bc989130e29a411b831914d508de5348989128e260c5328983131629a453a894316ae262459e8945128e269c216823694cb24ac5a344798d1a2b6a11bca770c122bc453a833316d611e447e823714c92dae53a833318b92d5e53489a715e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c01e8a6f02c610f445c8a690c16126c01f8163101a24844198d6d00be30ac0338ac7106e320c2f08a1b05f2372443986e100ad017e534860b0936058c4068921106635b40338ac7106e178443981a5112622444ad403d8936058c4908b6714ee295401e84af084e04c44908163093600f42578b6714ee109c02f8a69009600fc1d8810d05a6305441488330aca241c0398405034504c62e58828821b12bc5368143058e20b419b8565149e158a02fc60b105100f6014849b007e058c4908b6714ee00f4711810d00be012c3338e8f096216e44198337120e2b342028afa807b399c459802918de10540e68b671d6629dc35f8d8908f6385453683e90d2e1c7401e8dd7021a357467d8e3708ce017c7448de919ae29ec72a8820821b287424d816312422d9c53b8a690c1616bc6f48acf1c8a240c67c870d128e192c485891105f2043429e8a4b0c66257a086ca690c162034490843d158e257c4f38872807b28744908b6714ee00f4534860b0b5e37a45678e45120622bc67c870d128e192c4858911114a257c1e283d30a4618cc1ff81fb149500f60258b7503161cea014c92117ba2d9c53b8029007a1c34387805f14de1c14536810d09a60b1c02584031a9e170c0b8410d9ada22e4534405f9ada12fc6ad403d821a2d9c53b80290a7a054c58a8921017629e401e8a6f0806084c53488530706017c406896305f22b3451e86731196023411c804b00020d7c17c8a6f0806131c30f807f026204fc1ec821b07e60fb43b7423994de01d438f83af09a20f6a109ca3d1ada178c2204153821a00f45b38a770052084c56f8a6f0f5a29b43c3804b09a6054a109cb6714ee1eb429e868314d1054e5368521064e276a086c03d16ce29dc014853d0176295439c8a6d0a4204345368a1d0ca61eb437e410d870600f402f86530d0a1994320403d83062d9c53b80290a7a02ec08688b914d2012c0a98a6f0806214c3d68a6d0f0e134c109815314de2d9c53b8a6d021a22e453484d3037a0ec42b2803c84270e0c2e1817194de2b7c4d784db064d054e08689211c4e23f2086c10d10662d9c53b80290a7a194c4908a1d02a61a1434886a905ce2ae20a9c7ad1c4e1e72086c10d147a29e46b685e308810436419882f007b29bc5b38a77007a29b426987ad00521e1c0258adf03d2043409e811f04262a8c12382d90471043653784030a8a32b201ecb6714ee00a429e80bb15be14d429b87ad124229a43058b1512b22b8c52586570d0a2b74365808107561f2c5368a6f0806194c406892114ee07a439b850f0cee0c6419282d907fe160c1938035065629bc2e382f907b20da40a983f1007a05c4086838686570d8c17c8445177626fc1aa4327875a29b40f4854514c204f4109824485cf0be45dd418b83fa287a014c02916ce29dc434816280532034490886100521c343878d6d13a621c2014c8611242062c430880d124213ac01f816310c21eb4406892116ce29dc52a83270936058c4308653101a24845b38a77106620c43358ac7106e10dc439802900960b1c338402994aa287424d86530f5a2484534860b0b5e37ac73a855506561ef431182f9185600a467c889505ce32da193cabb10f221c41a1890709ba101c22b89cf080a0c9c48883370672159452783ab133a1a1c3d183b3054a29321d9c7cb085a24845b38a7714d21ef41d9857116ed13ae53784eb13a621c20c5ca6d031629bc3c187f994d2182c468418b94f2062c71184bf1ab513ae24d803f02c62184406892116ce29dc419866b158e20dc2758c2b16ea21cc4488dc911260be453484450c16256c0d285550bc239d46b6418b94f2062a338c82f085a1d0c1d58d6d0d0e1904333814508661d0c527808b00e608f4270878c87670d54338432b94d20cac3fc85db0765256e53487bd13ce0d544ad48219bda208243bc873164221da5e5c35b1b212e1e046826a827f389409f835e96af2fa44b847398ca61c1405d87ad143a295453c85cb0cae0b5c2e2873908352c5638287c315c5291e0408896855712641554a0b9a0623aa39dc4d3080615945c3835e8e07197c2d246fd83d21cea12ac2550a7d175e37e87030bad20ae61e882b1505208639989c50c7e2082218c431026927166ce8ac50ce925de6c98da512ed1ee63d487b89363339c1298ce48047008c0108d3892c3073c0e88e3c922b08241088e3c8ae7006400d8d388237046c2b94861887a29d40b144f194ee250c278467593f6221c37a443d887a29dc5078711122e19d42af894d10662eaa41fc961136220fa2ebccf517c910f621e81e90bad1b3653781f30a8a344a2ebca7502c629b4434818288ef245423b45c18bae17044e244858ed212122cdca0b14cd10f62ca843d14ea291c52a859b0c161b34216842716ae37443258437071639d4430843e8d9b166c366473b8b8a106c2ab8e1c8d9b2b3c5df459b948e10f45338a6914ea012c52a86cd0e860eac2cd46cd8d9a24845368a75177e19ac4838405143e0cdc533803f14d215941528a4c8d9b1b340c144b794ea0ccc25b47398e761ce2523ca7514e621a40b146cd94ea21a40b1443d887a29bc2c9878314d110f65378a6714ea126c0b18869148e10f42ce8a6909a6012c3a18b15101a33bc3668d04887b29bc5e58a7502c6126c5238d3714be10f25e5c78314d110f6536880d147a) (ReplayFast.packedGroup 6 0x1ce212ece3704b91f764308e130fba3592482ca1b1caa2d2a2f1ce550bc513ae6fa84eb18ce206c62185c71c7e110a355c86f10ca2412261cd6f141509764e2825d098518b63848bed0c5918163e089d30c09002e234800a8c6718cc3554a5d847e1aaa315c81b1ade01ac31548ad8c32385a371cb4714ca22b43714923804615cc66648c39246230a2ddc5bb134529662c58dea94a302340784a4b92422f72443cd9d140627744438b5293ff367470c89fe87f30fe45344a4590be2eba520c8b304e1201e403838a856b0ad45e648f3972e23cc4b648619b3a2182149cd6f13f211141e4843d1416286c73d8b5105262d2a519c33318b9288e34d8b008c5f008c48a8b088887282c221862e8c57282c221862a93ff2d8c443874a8fcf1f9c44389fe943f25d46b949b58da200246ba46719416110c33848239696286a26ecded09b90fc63f989b510450b4e65d82d2801f007c00783f08c671724319874e847f1d3466f823e94373a0c58744859d021212221ce810885282e7408b0e90cf397473644459d12111224fce89093d1cd6744886689bb1cd426e463f8c7e13724eecca913b9280e39a89dc93bf32a44ef42718e6a277a109c21304e125be70f82708e9725bc3a549ff92de378a3f3cdbb1bc509863f382608e7f1cfc53a42d38fce0b4a4b1c70512c522be0f188ae8c7b006431e49858fce26124c6c427131925ae589896a885314f42144727947a1c9a449c4ad1125190e00c8642846f08dc4b347e782de1f9a274c4e90c3d27f671b83510c3d27d61e98c4c93cf280c5118a0093c324e462e49b9924235b447e43a792422c7453683a7071620146e985169363062449d4429884e10a24d7c0a51272115a3f1cc93192a38cc3f1499d934e2ff24adca75093624e4173485b90661a9a3a0ca771296216a236c95b08d90fe62cb83f88e1729dc509870b0e8125ae4b58940932b20bc69246f79c0a31b2104ce791cf62d44104416f82de1d3a1b1c3630dee0e2a214c333085121e643c8848931b296c53b425d84ba34d24c2ca59039925e653b8979124d1b16362892c92fb29dc5188943141a216a4bdc08d0aae15424bccb251231256e4ad8dd492ef27ec37a8023122a381453d46978b920fa434b821304e238dc37a89fb10f20d6a3b3c21319b10e8e53b8a0f07451c9e38287670cc229f2130cbc50dd2098463787268ebb314c32c451794da17743b4875c8a0f141c28b850492c728f433487c10ec5256e0118e048a33141c28c83fe92b3396427549478166350a174ca6d14e61f0433489d305d123de52a8d4091a3014463748af852a02cc47b4893896236822ebcbb30bad163e2c78570912329b41c18c390cc61dca2ebc9490bad1bde37b8e10874332ec3a78cc3190231bc19f83a08fbb008c728460594d21f743028bec90ff060c3e081ff14aa140c17548798046245470246758b163912261cd9d1c6e354c33a89fb1a6a26c430c434d84da0d3426148718cc610ea430c9771bc120864e98b688f9f289450045b994ba16e239fc73f18a612323e1c43302f91dde5198d2685a70e843bb8bc516fe0b4a3dcc06b13f21afc734477794ca0e823b7cd6d074d1d6e33489d30b3a1f3c2f547518b2a30421d0cccf19b229b469a8b3307411d3e2e4875a8e8329dc51a89188e7700fc60e471d8d561c7239cc47f07911cde5348bfb16f20b4a396cbcb1b491a1651e86848e4f0b4c69a471f953a311c60c46fd871e10041b646eb8e822c32352c17710d11a4653981430a4221fc0a58d808d0b20344908aac8ce310f41e446578e9e1d44465464794ee288c63d4029805229c2321c01f15a518f600f8021133d18d6406872c8c670734613462f887a0f22315c43d06d518a66fa89611c2505be0e6816e8c4724c45a786468b57396c2d5461f9b3a275444387188a57382429545e392f239fa2e3c63d13e916e631e8e7280d701ac4fa45ab80d639ca275cdfb1c1d13766fc89e089a337e470744c7930a265225fc6431319002e005898c893f3ac44fe44859d6225f223fceb112f5111675989fc88873acc4be443d9d6625ea1f9c0810c510fc60088a50876710b431541cf8e4e0e0a0c5c1cf03150e1646b86ea84cb15cc13243698e0a1ee21b1c48514d90d2e59c8a7486871a94534432b935e29ba193c1b90b550aae29a82aa864b0e145364319948229b2173cba514e90b4e1098634850b07cc14241d383a60d2a11cc1b10885086e3478aa484270fa4317416f82de3272107c63f13bd082623189b9171a1dda0d2ca77146a31ea0c5c209093d05c653687051735054e1c6820e8053054c534826f0051054e01487831d2229ba09fc60b015e32fa098c60b0f860b5a086c6111cd5015e2e58aaa807b29a44928cda805329d40148a73007a29dc3888a0f15ee245c2af894d0b960cec478403d805229cc01e84af084e2e4c19b804b021a00a4539842700ae24844838405159a00fc526410d93420d7a02fc47f091500f6534803d14d2182c492802914e6109c02b88fc807b29dc3888cf713fe1784135402980522d9c53b832e80532d9c01e802914de162453b842700ae248447e4057906623c2014c183007a29bc014849b007e058c5b38a7714da015c0258a450e75015e0b1849b16ce29dc534805715be14f445c860b007e20cc418882f0916353c505405794d2)) (q (ReplayFast.packedGroup 6 0x281410080ad0e221f0455587bf17c2100c6ac827a84032814572804d94ea01043888a73009a29b414c803f02d6126c13c8be10f7e08040568d5d07f629c42af894d0b96111c2028be704f5080653a849b007e29a4135860b00ae24ac0598615159e02345b989550402056a026ca6f053200fc53a816b093609e45f087bf009a29d45028403007e0a640568d5904f7126c490833b1102056a026ca05007e05ac24d8a69016627cc19d804c84f329d4536804119da29a46ae827b14e229b40208a7319da29a415f8cf704f109ee0208a6f19da29a414c807f193109e65368a130f5a1c4432980a1083617140f1897a84eb1eb43888d231551080e492859d13a620346b6887c84032f9c3f6827904ea15420fdc6eb098905f6495859d17e22edc400860902f907be73c8e7b08b6254c230817b191905fe43582f903ed05f62bf88210aa9020e41984710bfa0c745af846e80eb25342d34057904e2542026c29917c22b643da404194ea015c0268add14da29dc29e80410c1602cc14c803f14fe05ac19c83370d2a2a7c572404d94ee29cc02b804100ea29c4233804d016629d429e8299007e1ae45b6817d007e249419983a902fe167c1bc87d30106019a0bec5470e85020e2f080b4809b020c02b8a7500ea01340f74083808236f4539407594e629d401480410f8e182c02b8a770b3a24ac05989d300ea020c3408a730052274c020859d064e162c49587c70c162dec525880d1ada353c43985270cee0c7c1454083853200fc6ae849b02d602643df87290dde106443a8ad880eb00a44e98041016616743e38057080629b469b86050eb619a45e086d507c20a6401f8d590a850106041804114ee29d42144041810629a40568057080629dc0148a750a7a2b742138a6d0e0a1f040be83ab00ea080c1fb863b011a0b6449087571742145c3318a911ada0e0c2e58c5f1b7212c4020845704f6031a0bec08314ea29dc29e817d14fd075e0ff82ea82fb020c02b8a7515ba29b40148a77084e14f44198ad106720cdc2b2817d0402115c2f984b10f7629b4382851712420bcc3e08681183e317c1d3408394ee29d429e8a7303ae07ec02b8a6909a6020c026874319de0ccc15f80ad05060eb42208a510d610a0e3f88a7483df29dc269874303f614f41ac801715c10136026817e83af29b40c18a70810729cc041846714e1020e0148a6900ae29dc53a8083020a134c03f850f06b20eb46884105924229cc4e98a6d05e6341c3d3866912ba35b46a085dd1ad6201a041c9210d96248453b8a750a7a02b402b88a514e2060c53681fb057e134c2918297051e1f0c31d405794ee020c53a853d1aba29a402b8acf14fd015e53989d314e600a453a808314ee015c6ae8a690f8e182c24d803f02d60a640ce812b0f7e29bc5388a1d020a10b421984350e92075c5b68925126a313417c8bbb12be26f446e84210692240a0ebca690c160a32082ca690f8e182c53a853d0d720ff443a859d0ddd015e53b8057020a12c45b6410580ae29d453b842914e629c402b802908ce29bc3408a1d010629dc52a89210b96041453487c70b3a37a46e889350aba35b45598283120d04162338a550b96248432987ad0d0228740fd82bf020a1e2c3c88d5b109e219420d85c10522204404685571c9631fc471410592421a042118c1f0ad22ddc3c086170bd61b6c5138a390d561b9c2b5408794e619a425c405794ea29dc02b84270a7a021c258845702d5021e490808314ee015c2908a710ca600a43408a6f143a29d429e81fb010e020c53b8a751ab9021e534808703ae182c3e38de91c3612740f78d6d05c20c7202bca710ca61eb45378a1d14ee020c0fd802914e6119c02b8a550b96292c406828d0706353c15f841b052202342ab8c7f04860b641cf408794d2075c1358e1b10661fdc13f82e680af119c3e0870514de295402b408394ea29c40b5849b14ee14f4537808714e205ac24d8a770a7a00fc14c8a6d14de00a405682f31c462c8c213842905ce123441984b11242241c20280c90106041421c83630d161e644dc436398c216542b4838b0fe62b6a043ca69010e29cc17388330c29021e5368a690e12287453b853d00521f0438286050cd2119c53183330d722ec421683e707061fac32883630d02021c4734363893600fc14c8029177a1efc095843706c52c8e0c18a6c964301d41fb80d901a12c764908b188fbb384c48a87dc943f03fc58e42098412287a58ec03b072638ea58aca6917f62de44b44b13887a282c50d86bf1cd22d2a57ecafd19c12c3e2b2815a90eb29a42ce892b10662e1443a88010aa918a62cf8b6489a3375c37a8b531bae29bc59684d10c521af24f4c0af13d229a2586cd3d133d2c263a78c8117a22a6257bc921104e243c4834add94ee109c5174ad397f61d34640897115331d9c5bf8a98958f157c69148f794d224ac597485188ce23da25cc23b09711d2e42885ea8c5f2d8c317874a8fff1ffc57e456f8ade338255dce130c5e29122ddc59d104115e63348a3512420e244e9880d10aa238c2bc85ba890b312c24245f9815a02bc2fc8a68955b215453e4aa59166390a53ec3890af1299641988fc94c31824722430b86160d1a422c29502d62c8a021c9d50e32008c48a8043108919c62e38670890b35bc035848490c3367456288868e73171c242ca0b090a) (ReplayFast.packedGroup 6 0x296c00381a112e21bb44e28b2d1caa22a44598dd7008233ec0148be90e9e32043198ac91c6e1c445398a5b000e06844b886ed138a2cb472a80bb1846183c51289e7132a172c1ee835d0d021eb45ae8cb119fa29a424d803f142639a4173818f033a1f2473c8e7b187a118c232856b0ab6013461088ba833b06740908618833b27b47098df50a5e35bc5058735079218dc73e8b4b1c2a310a0aec3370672159452780730f1904862158cb8821b14bc6b78a0b0e6a0f2431b8e7d169614ac6f68972806329d40188333021a00fc0338a71072a119c0908a6902ba1c3c101415d8242100c03d8031066630ac0868181008229a430587c7159629c42338a1d05f2126c01f89ef0f420ab454987af033a136409583b7126a24946f58421128904860188333007e019c1c8838f00f630ac1ea83cf07a60bd40868403008220ec44b83a514ee134c1558a4f18d6080429b873b17b6056415c829f053104360868a7713b629ca086c03114e612b4124833300f601043888a5b093629c406e8a6904be183c30888350142134c188403194ea126c020803113a600fc201810d006201ec02081211c4e29c2090c12107aa30ac419843e8243225c475870d0e1e356a086ca690f8e182c4db859d052627bc1938d851b321a3c38783b517ee0ab4567859b050500c653a849b007e100c020803114d21f1c30589b712563614347868b0d0223f472288330e1e30ac07c82ad117e166c26c403194e6043453b84270a42100c03d84d3024200c40f5870d0e1e0b8c6b683d707a630ac2b2847d09060504218814b0ab20b4421f403180f629cc53b84d30242109c2908403008200c419b83390aca11f42418a4f028210c4171814b0ab20f5c44b82d111d500c653b807b14e6134c0908537084e1484155803f080630ac4e3806705ea0f4c1e783d512720ffc0fe8a4f054a00c40638a9500ca0a7c0818459027611440ae8c5304b614ca168c0af1529048653b842709f6146c1e9856518550436538807b00821c4424d803f0806043416880410e22296c00381a114d20434388807b14b6284c5d384d302410b4611c80750b9634ec154825f14d21f1c5678d85152630ac2cd8be107aa2bc212fc0411a7601ec44b83d5067630aa0d0cacf129d0486003849b05160cdc19c8a4f127214144fa848c821b01ec020871119da308c05d807f14d2183c0508c990a9a001c0c78197051622742b2407b80f629d2085c4eb0d7e29c203dca6f008201ec1488a6881e71c14393808680f729bc085833301e630ac17a803f00ce100c086812114ee0aac0c084d3107624e45278201034214dc39d829f09b201ec64c41a185ea29dc41d8a4f0402134c3a1893907220e3c155803f06660c4463584b317a60f2c1e881a081e70104537840302160ccc086812114ee1eb412f85370a6a2b7c60d8a6909a600fc24d8c2b1076019c17a8391149e24e4100873b17b60ae414f82990112122c1ba80f28533126c38a825503a9097e0208a6f0806042c199810d024229dc16887ad0d0229c4233849b18560be417a825f085a10d45ca8a690c161a0c3878b5a84bf01040148a710d0229dc4f1846b17761ecc44c869d0756134c27c8a690f8e182c49285910dae165c5358d99101220f2090cb6714e10436537810d14ee276c539410d821629cc2568a6f04920ccc020871114b60484003849b182a29c406e887b14d2038424d803f0e22059c0b68939127e159c1d5810d1449048608583330e2229cc52d84ad0cb1042e53a810b14e2119c090870f14de097c53b840305320be4195429397da26da0d0c159053e1362090ca6f0216097c538802914ee100c406892100ae134c090804114de042c12f8a7114ee119c20186810f5a1e742e585c30655048601f849b052630ac1b08a2b10660cdc2b28743149e17ec49c8b59073a267c0d081208527126c01f80410052119c02b840305f20bd42e182991272172c42988eb10660aa41494299949629ac292425f8e22042c12f8a708217042c53a4293912e04d65fb8be10269042e5398a6f0216276c53b4291936e1a2c305892b0f8e16744dc81b90e1e2fbc4968a470f410a3e1498d6f1cf21ee4221413580f6056a085ca7114e629bc0858a7314ea33dc53789db008226dc534871114e229bc4c5860f0f3a01fc44b410b8806010453a892119ee1c443478b070d0200fc24d810b007e1a2c3478a750e2233dc4c684031242001c6878833066e0ce442d88531756321c5278a69144a1494402864316c20be42fd856515de04d43ef410b9316183c3d082ad17ee2f8413d807b02160312145c28b18550a3648b894b12590a2e17a895a85072f840ad41df94d2182c08c405d83be017213aca2518120e0a100c51914ed062e53a84930946123a026c7b7125d010602680410e22097c538405794d2182c146404d809a29d40b5849b007e29cc02087110402296c02b8a69015a062c68f8a7104ea0ff429e8339066e115c626834115f509d60568041007e0a64388855f1a46111c2028221018d062e53a80410e2229cc1008a5b142600a402687c102d61a043d68aab130e18443078a710ca609d433f898b144a062c4c0882f0fca14f43ff838a80af29d4020820102d6126c01f82990c1633b402b892b01662b3c3df8be116e609e65f3815a8403010414c803f14ea126c0b5804d14de))) (q (q (ReplayFast.packedGroup 6 0x1040188a6d19fa00fc0578be717fe29cc3828a6f0a8e159c49c8c7507621ec40348bf7166a2f8426c85cb00e22bbc030855f0a0e05540a3850b07d6113a07ac0f5006229b4305821d033a2b9210ec03114de29b438480410c161c144478e4481eb00c407a8a6d14d206745378a75008233f401f87c10e0a0ab465182af021a088444d419d94ea126c09ac403008233f401f87c10e0a0ab43d08ca3026a326207ac03101e9057631b83c881eb03d45368a7503a624840ce8b491c0a0dc40ae89c6833b29b407a8041005238546c48d9d116a33ec5348b79199e2fec5f48b091a6a2d4c6408a5d1abe38dc6a981610e3222cc6f68a0319fa31bc73489690c5e2cb4633881b116618443078a711caa35840fe85891bad03d62c48a6e806300c453a407b95da03d45274043941610f41e44031808601ec538849b033a0ccc147804300f629c44be803115be0674079c3331c4e111c0798a1706f63052079c04108ce389c4dc84470bde106c50b87cb011a0df44f24031808601ec0ce8293033a010c03d8a7112fa20ec01888470e8500c60ce804300f60104538897d1c2a08745bc83330f6639540188dd702c236240148cfb13c61de45f48c810e9e097c637833f1cce25f45b386bf116637b41238bfb0f8e24946e8880b189627b4222836b087a282c6b78c67165a03cc1414293866629c424d8a69051f37a452a8a911bd22494305802908ce274c4068a551ada167452c8ba301790a0e38e8e370dea0a2453d896516762d2416c8ae684bf1c6471b81830e39091e3198c6f1166084c1238c6f0c66084c71b86f505120d6c4b28b3b1692248473242479c6e2cb438c8c67101618aa10ec04300f6010453886811242389c52a88fd10622f8a0f7c65319fa1eb452a8e2708ce28744e98a4b101a0e0c6a78d990b8a106c2ab87cb03d202345da82431866091a0cec07b008600c409fca7114aa389c2338a4b124204341c185c5083604fc4198852827f203424d803f14e228744e98ab906ca25ac17c8b4d119215a432f865103fe0e7a021ca7514e6010c25683330082097c53b8427050637b409f804100523204021833314e6097c53b8427095a126c60a89b717f629743a686590a6a14dc62e803f00f629c472a8e1516f222cc73480311bae05846c48cfb031a063c5648e370e32095c13a820f189627b422283c9087a282c6b78c671bda2cb209fcc6f008200a46408043066629cc12f8a77084e12b424d8c15136e2fec52e86590a6a14dc01f8e5514e238545bc852100f622cc73480311bae05846c48cfb17d208741098e370e321bd44058b2d1896319c6b789f9088a0f2421e8a0b03de0ae414f819d04ae04fc0ec8e34850729a460a89b684eb33ec52e8ac91c6e1bd43768be917a1095e50f8e7903de38d422c82b904ad097e5398043095a0ccc020871114b6096c534807b0086092212dc71109fd0926538804114e61c4452d8a13174e12b4199803f0936196460a80dd000e157c03a85cb0bde1f2c0cec333021a0d941bb837d06e611546718df0808729d403d8041008608945344043833a31bc03d8b79008629cc0188dd7008200a46408cfb17d218cc1128bfb0426087412480410052320403d8be90c6638545388e55033a31bc4598b7914e6010c6ce8e690062375c0b08d8919f6084c71b8719041e312c10e8b531bda07f2124ce371389089630589b713de049c3458dea843b31bc020802919022fa45bc8a770a4233ec144835b07fe12a46498c951c660894284853703c205ec12c8bac833b01ec45980431b3a00c46eb804102c236240148c8119f633f40ce8bfb0e9a29745648e370e32354c70a8be912e21bb44bb8b53041e01ec4598e6914e239546258ded03f908063d6868112422b345ae8831105e353a0fecb2d18ce35bc14789f91bea111470983c90ae6258421e8df3141506763d686810f8e182c3cf4043808629c20aec9130d95010e02087110086157c0ae807b008600c4026415d94d209ac2a085e118f904364898446809b0104388855f00ea172c69d87af0f520aa45098919093600fc4908647145a0cec5b98ab911360be4040891f12d6273446388c91c9e17440504043809a00c403d871114e6296c0218921007e284c5d38e6901a620cc19b8339159a293c2db850512260872069ce5500821ebc3d482a918de2654388800703422fec534803f1426196468780a505f2034c02087af0f520aa46eb8d8902c233ec5bc802917d2320431982131c6e1c644598d9d1aa61a5c1078921007e284c3e087c90efa33445b98767113630fc0408b531a52250448588db11b223cc4158dcb1092384c6ea8e4312ea262408640d38f36281c057860f0b9609d44de8a25019e192c46d8a2d12be0d1448f404d808601ec020871114e6296c00381a114d2265469d85cb0c960ec40ae8659014a0be4255818b0c1e2a443d1861101de1b1c3648cb1019e28b451289e707ba248424d803f14262e9c0188c0912be0d142b5891f193619e41e6808111be231c2b4854d10e6000c44a889906ca039420080d302b2186a021c07b132a01040148c8117d21c445398a5b000e06844b88a690c661d3c5098ba71b3a00c46eb81611b1233ec67e8c2315921bb402185cb1c6e1c5c5a989c5076229040ae8ded1166375c0208cfb00522fa43a78c810c662b2471b871114e6) (ReplayFast.packedGroup 6 0x29c472a8a75008629a441d8031066604d46748a7300822d9c35f854514de22cc6c4816119f600a46408bfb0e9a1c7471b87191bae37b44058e151cce2de46688c4b13da11141e4843d141635bc6338b2d0dea30fc5f48ad280c31bd45a98b2d1c26319c6fa80d2808b36746c48b53138a2cb46338e6900ca35bc73c8060808729c402281751bda36746c4804119f600a467e8c6f01822fa41128a6916f232043198bfb042638dc6a981610e3222cc71180311c2a13bc4288e690f06375c4058697165a319c40d8e55165a319c6b781fd0f722d4c222804306b503060608041005201140ba8a750c5a29cc21387050341033e6ce861f13aa38dc0118e0512dd03060ba80451c4600a4060885114e103066f68a71006205d40208029008a33f453a8a73084e03bc711832d19f631bc5fd8a6916f2320452e8be9042638dc70a88b3116a39540608175008a388c538832d1caa22cc5f48031008200a40228cfd1c2a39a46408bfb14ba29a45bc8c6f1b3a29d40b08d8919f6084c71b87191aa604840b681670a8a375c40586971896033a090c041008a33f45398521006229d4213849b090e047419c8a4f1d1a1402060cccf05e6375c6c4804102c21c640148c8117f6303c3a68a6916f2367467d8a991a6a218462584d118ce0302077ca75078a0ebc1d689ae819f2cb46338d6f0f7211141e4843d141639e4697872d00c901c669780618f7201c2022c04500c205d409f8a74808b29c40208175044a011205dce1310f22eba022c0611bae3624020816119f600a46408bfb0e9a1c7471b871902ea22cc6ce8d53017631bc6078977041e29a40228b7919a22fa45698c3f1caa033a060cd891b3a2d4c73480410052320467d8d6f0f7211141e4843d141634bc58a8abb0181034e6218170819f36246ce8b531c2a39a46eb8c4b1bda07f205dca69040201043d680451b3a362467d802919022fec3a6871d1c6e354c0b0871916f205d44598a6d14e6148473480611bae334470a8be912e22b4c61f897716a6083c6f681fb1c2636c46d982a1024232843ef4045924229b45398a75084e39a4030817500620104277808f09ee2654022871114ea308c1ae80bb0c1e172c3e580cf01de0ec42a5819c808b33dc0d280d3006220cc0348bab159a244c1d88b11008a15920d2c71114ea34ec30785cb019e2a4407783b10f4605143e58475033b15944ad40f593da14bc07a419797922baa060ce6914e636746c48d6f13f211141e4843d1416082450d40659cd229cc5968c671ade27e422283c9087a282c50d8e7b16a22d2c23288ac80c329c40188921075a0ebc0ba83c514da29d402080611c4e07bc052849b127228ac3a1882880c300c41d683af02ea0f145368a75008229cc01f849b127230ac51588330aca293c0a0860d113a29cc2908a75084e24841d683c7075e0f141e0822500c223f4534819d015e184c032819719310196060814b00c9067653a89d112b60ce4527417594de01041488a6f0f0629a2030c29114d224841d683af14ea13bc27b895b1066159419d863d076218342e58a21100a0be459485fa806300c45368175033a05d401880611b7a29a20cec3a314e104d653a84350efd01865388135008200c4014806102ea067401f846714da1c14605866914ea0ccc3e087a71a0e28f43b9838314d6120440481a50d1e086c56f8c5d096212b439e421b94ea0ccc24d8ce904360c4a0d2ca6d0e0a302c2338d0707061fac3e086690ee61d9453588c3143a1dc43d18b1705d626f43d7872e826b00c45368a7500c20ccc0ba819d093629c47138134833b0104018817514da341c0308a75066629bc538846718561c1460585c3070505d60308a75066601040188a6d0e0a29cc256817514ee08740ba803114da06940ba8a7700c229d4199803114da1c140ce8ac714e106960d28a6e843b29a452d825a82eb29c40208a7300c200a40188a6d19fa33a438287c114ea0ccc2568427182a1dc424d882d02da00fc58b81670a92375c6c4816119f632045f486331abe38dc38c88b5199e03745fd8a6916f22c2469a86f514de22cc1078e15000e39a463788b31b1237b45968c67103639540ba41fb9c86319c40d8e5503f905d65968c67199e29b40fe8d6f10be1ee46368445008734bc021406180c229c2082cccf14da384c5d78023122a1bda030c061005200c40824171903638fc2e38070820b29b423389d30cd21f043828aaf020a292c4908d07101a28f40ff83831ada09f43f2876282bb312c0aacc6713da03d66b78071888a010a030ca71006229b40308a690bca09aa030c06101ea20cc20280699242241a030c0f5106622e401880f500c201a4419843f0d1620cc2e5891d14da1f044908071120e275c4e686c3122205c20a3c73502b901c653687c10e0a248455e87d1120e1654360891103f61dca034c78314dd01866c48d9d006229b445a804119f600a407a8a7517d2333c5bc8ad31a6a2d4c5fd8c810c66357c71b8d5302c21c643828c0b19fa31bc5688339066e29cc3e087a3162e17bc057860f1c920184050806914ea109c01f889b00620f542a3856705562bbc46789390f6212345fb80710a6e05d42838bda80d3375c34b8a4118de2fa46c48d9d0c66357c71b8d531bae1a5c3078a6d1c2a39546258dd71b1236745a98e691ac222cc6f681fc80c3)) (q (ReplayFast.packedGroup 6 0x95e3428b1e84a7010410383e5033201fc11280ad052e100c063420780820a5c0f88225015a29d4103850f00fe30b41298207140a209c21f4253807e126c20185651162322c05c420794ea08946958d5d14da05ac14b8a6f189e06940958565040e29d40b581a50aca14f453f420794e629544e9850302e6081a123c297128d0896533822514ea14f453480b3048e0a5c6a1895714d9091e1128a7514e614f4352422594ea14f41128247084e1a6c4cb424993a629a42ce87c711c2177a123c05714e508965368a690b3a24ac3fc42218c6a29b210ec921120d086e538862511262e2a109c9330aa6127411a420994be2d7c1c5865f0cf90806536865d04a61d7a0aecb4702b907ee5368521197105c653686a119a232ec66f84131ad205c20f7c041197629b447d8bf919be104c6b486a119a20a5c1368ae901662a1c3a641ed95aa27f20ebc5e10bb105f66b6817c834b126c3dd419d885a290c2fb8456832b172c0008e25124d00a60148a66813f027c35d409b899a139c04d418f85520a5c3d04175994631720b8c3ef0e6100965dc802503da33ac1c3416d95e6031a0b3c9cd137e20fa0b0ca4d0ac9057665d826d0bae0d320acc16301e905563dd8564828f0144640413f8d021a3c6274133893600fc0cd412191da23bc4b640f5854200fc24d87bb17c22c3c07c40f39a1e2ada077c8671436178c0a340b592c2186441e82d90b05021e4fd8e1301dd01ee72a8a711b3a27145968c6716a6384c6fa8c430b561ee42228b13079101d66ea891508d90136014804d00ea00c45388a6d0f821c1433487730eca341c3d38a3d11860bcc23b8467077e02d418486ad1522172c2c289631006107c462807b0dca193203dc1d7010d01d653a807b00ea29cc25684270d1e28ca03ac03101e6013453680410e0a1f04539807b0ee22c5c03a40f39d2229ba077c4dd12b2057203ac427007e151c03a407b80820134018882700f6214c077407b80f63984536407b9242209c53687c10e0a183c30880ef06d21e8c3d7807b13ae2734079890d120d03ce1798a6d0f821c143b58a83112228a440285170aed03be490882714da1f043828a91100a17ec3fe87730d861b04131407b8c22183c490882705e629b438286010fa2145c2ee87691452346c2f489d8809b29d40268a69008224ac01888270c161f1c03d8b0b0f261e7a03dc041009a29a413585e10c1634844dc404d809a29bc7488030809b29c4490804d00621a2c03d83bf0b96220203dc0ef009a00c4137892114e612b429084d310761d0c345868f00622204057860f0f0a172c356807b00022e540a0860d113a2df40a5899f161a0c0c0ca837f010903be02680310d16209c490890711fa172c40288410bf5034e3f48baa809b0104018804d0bde183c30880d3016a29c2069c0d31076288c53940d38062034c4138a4b10a602d453840d3808201342f78031104e02bc4908403120e21042fd88050b960ec4069854500661b3a069c9db14e502d623380b4818322a407a404d809a29c2032c8b713b9013658380650099025629b84b3081d01d62568333060101962338031077e172c41389211202214c19880b4809b00c4539804d1d2229bc41d8a22809b00c47488a6f006201944908827120e134c5398c25159a0132032ca6f13b629ca026c3ad104e248421388410bf620142e583b10aca15144f086291569010e53a8899022e2ae2018c03114ea0134199804314ee01043888a7109e229cc256870b00ea157c52d8a6d182a37bc1248a68806329bc5388a75009a0ccc0218a77008213c453984ad0e22157c43d8a5b129a30546f7803114d101360218a77008229c4388804d0b3a24c403280410f8e010c53b8a0f0e222214018828c80cb29bc6f48541014101365348a75008629dc5388031009a29ba018c04314ee283c01880410e2229d42af8917129a172c19d88eb18560f0c44b4043808629d424d804100ca1c1419980d315be03045378e2301de037404a84ad01e503be53880c114de0194711802910a200c40698065008629d453484db15be03ba079c02d14e503be01487c10e0a0ccc24d8a73095a02143b8803f01de24843e084050d5201a4331886310ca1b4a077c9c706ca39242ac837319c5030601880d314ea2b7c021806506660ebc1d689e1095a29cc060878281a729c4021806519d2060a060ca3d14d21c9c0ef406580ca29d424d803f00860ccc02080c115be182c49289b712060214202837b06c90306538806514ea126c021833319d229cc1478031008629d4199803f14de0ebc1d6806706f616c2038c3c5185501960188a75008629b453480650a6a14dc56f84ed018229c40388a6f01e629d2038c041005232045fd80d318de3954538803114ea010c5368a6900ca14d429b8adf09da03046eb8a6f1c2a13bc6c4816119f61d3438e8e370e322de46688e691bda22cc4058be918962b4c61f86f5165a07f4633885f1ade01c442440d3806229d40218a6d14d2019429a853715be13b40608dd714de38542778d890082058467d802919022fec3a6871d1c6e1c645bc827501a629c40798a7481a739545388a6914ea126c01f833314e639a42568ded18ba22cc31f818d031e2cb4625825702a9030641d849b007e0ccc1d78403075a30ac2a2806712720f0c1de838f07220564099871480cb) (ReplayFast.packedGroup 6 0x67433d84b714e229cc5068275073629b415f8a69124a09bc5338bdf14622dcc3ca83f5013228c45348a710b22086c2b4838b0bb6188413d409987c2026424d803f04f109ee46a8809102d09d65068a350e360674500419394e603ec16384af0c62052c40786d1085d00de0508d6103d207ea013c69b000e15942908cf7007e126c15081e9006204ec013869b0aca126c1508427000e0944125824f0326023c188835f127212ac251817b006d064e127824b04a20a8429081e9084e0a9c0038505042a2bc4200875c804f0d3c5378a71141a097c013808f1131009e2828899060e19641fe8c4d03420be453485591a5a34cc44d836500f2087c01381328237023c5a040fb83d607a456081e714ee137c5398a6712f212bc13a82c704f6183c3088a25014203ec53787d51b1e100c02587a518ea046c0c9427b84ea07a40f584df14e6299c0f3843f1066012c59e427583c629a43058925110200ba119c74111a61f5411941f9939204b208cca6d14d207e408c42579d1e28f412b425f932a17d211ac7450e8e232a109ca6f11b2204a0f0cc75029507360268b88834b03fc5fa417f941a1f3a0b9c2a1025216f42888ca480a71b441508aa700a50586250877a82b707ac38d8cb882b3252c62c415389320a8a090ca550712205a070c019003e008402940d182b200fc66940b194d22fec5bc816e814f29bc2a28cca80b7299c53a828d039a1ba402d80a714e2018c11240a780b636740e68abf008232ec2348b4916760a3435e8c9519261bcc37c87c514ee38546f6856915ee24846c4866f007e1864628847b1cd229c472a89d51a5e26540538831016224843e28c931226242c48888f904f6173c1db8ae68163111c3a7825f14da33446b486a115d209b46a989dd090a319c59689fb140a375a053c6e902d60a3457b81a5007e126c14a87c5192617e42db891302c209e2031c16b00e60eac538849b007e08d4031853d106625544178d6d1a9629cc258858b02e6140c5348d5d14d9018e21f821d1226068a02dc05b04ea29c202dc05b051a2d243e28c9300c614f453888450f9602c405380630a7a05ac199867b14e60a3403186e902d60ccc0588b3b169200fc14782131ba20e2a053ca691aba29b42148a730cd203446ae8a6d14e619a40208a71051a0a5459d8b490fb2243c3fa85ad014e29b453986690f2e28143078611057623045358316814f23fc357881d05761d5c1118c97071602341a780fd0fde029a068c49b007e0ccc1478bb113e20edc16282b10e56056a058c06314e214f402d816b051a325464986f30df22cec5a4845d14e602c429c8a688163285450c8d5d0ade29b2031ca71051a016c53b816b141a246c216881514e612b4519405b8dd205ac020828d052a2d243e287d9093600fc0d28333046a29c405886e902d60a54199803f00820a343e287d901a2016c374849b02d606941998a7100c60a347198c9519260784010838d0a8603843ea8c5114ee04841ab8c4d16d904864358b4302a204842598d4a8243102c20082d902f614cc6608a3d14d903861c6891314e2126c19980e10fea07da070c86b05f207da068ce0501a229dc0f8828f04261f540298a3d14d902c65398429095a29dc0708a0d146a09f453682910242292455c89c70e2a0be4702805300f2257c1e989bb064226f45c080b10e9231d41494121851a0ccc374816b052a29c4506849b01c200fc11a80410f8a1f640bf829114e20a345068333007e126c64a8c9300420e340a981210a8505fe702805302fe0f4c28a85130dfa0a12149c0e508a50a4614683330dd205ac5388a0d0936038401f823516762d24489840302fe0e2c702838d024105fe53887f3146e257a090cdf702fd016e374849b02d606941998a7100c600fc11a828d192a324c02d8021138e150c14886e902d60694199805b093600fc1c6836d05e21d241468a71138e1fd464a8c930042150c00280630a7a25fc3e58a1703ee1ba40b581a50e920a3453887f50666313c01f8a190526020403988bd068e26b40908a690b3e0d4c305872885270644649429194ee250c5068a491bed048609088f280b71ba40b58295007e01041468be51c0a01e40688a77051e084c0f887d500b60312068ca71128628341094063807e0a3414a8b3b1692100c0a98be5076e32dc201807f00820db44e083d30e9203440318c550b510a3e21683fc84eb07c413a8a76851b29bc533840314de299c03f86e9192629d40b5828f14de299c14a807f051a031c533803e851f06946278b8f03210a3605689e8850b0a5464a8c9303c21f8c5e3853b16d509d60f581e304ea25e2141c14f065509f653b81eb03c61f5c13aca3514d9097e51a85f11231029625982a7094a2f6c15080a504be06345408cc1151d098e6838a9084bf126c01f86fc844b0894533425790aa1984333876e84a712c422b422594ea089412f8a75044a094c6678d5c84a729d41128d2b040e094c537853d0f82074c0c18427130e098c53a8225008234ac0c18427040e094c53786810a7a1f040e982571d22362423d88b31bda375c65d8c8108d22de470a8949134a1d3c5ce8ae917d209b44468e551016312c0228e5f12ce05ac24d899717f61234142814509f9098e1c58b5f0b2a2f2422b816a84bf29b46ae425b842a11320cbc68107162d7c2ca81970875)))) (q (q (q (ReplayFast.packedGroup 6 0x1d2a069cc49063234e2066c9d3147a2bf2061c415082635a456a8635103102fe70980148137172452b8d690e9e104c0148cba812f29dc3928692811f014451f4083800e25f45384059840a08443814007800e29d2015cdf51166310a00acded116637f2009c33502d226b2003c015000e29b438d8a350025003614183de800f003402c802b14e6109c003892111fa12bc419865880b3299c041807f00b1020e00a860f14da29bc1968a7080b300340158a73000e016404783af02f221a202cc05914ce025c1538082812f1014168408394ce00ac53980590c1e003407e8083020604042578427000e026c0c2851d059a1ddc25e81f503e6037c10b8a73095e04e4061861d01ca025a04dca67005629cc02c860f001a00a42878083080a109c00a8a6d08b229c419683df029e156409c861d0542026a041c405002a29b4195832d14e1016667b802b14e6109c4908a67001a00545368007120e1b2c2238833036e0ec40578a5314e228946b0804b054e062c17f8a6f0d9a1f546c784030a8a141447483db0a3a2f6c6da402b94ce00545368a350736260c556838910aa30c42208781070602341d8800d088e1014450811b14de012c7128d50801b0034538401394d2182c08c400d94ce004c006802b084e0054536871b0f82281c51a80070936016424d801514da001c2c48cd506760b9a02cca6f02b205fc1d5860f19aa0554079402b802600545368a73073633543e0871b146a250c3348a670542003401f849b033e0ba44e987508027299c0b58012801b299c0068a6f002a29b433f8a35009a01fc015801514da1f040068a6f009a299c1f2850f00fe315400a8a6d146a1c6c10081df0806020a015c71b0d0204c402c82a114d2172c4a5802b14de01fc201889b033100ae114802b0329020e14b807f11360662006c01514da020c539800d0e3602fc3e082d6817f0054536867f146a1c6c0ac85ca810700543b68a6c80a701340f481c91396014a00ac01514e6260c538839b0105028e24d803f02661e24587409d85ae2a4c07a409994d21f1c6c2408394e6274c4a1812112421754461838114de2824715878280e3100c150816080db07a41c9838d00a5004e00380b300262a5a02cc71b0f821e6a00ac015000e33a2026c04d14cd00de0e58cdb070500ce0a28712804f01cc1948b8700d90056213800719ee009c419882f0bea343c00a8027000e20cc4138a670066009c4138a67106600dc4ed8070806f009c4138d891b3a33dc41785f5084e02640038a71010606845fd8be914ce2de40268cfb19022f441698b53102e39a44598cbb08d21d3456a8e371aa627f435081e91c2a14846eb89c504e200dc3e587c119a209cc0fd82371a7235947098dd51c8625d46338c43103638fc4fc80ef0a5a37b44b9403781323204533804d197611a40138cf7105e17d4538808319f6209c213800703422fec3a68ad513fa22cc6c48d9d17d22de45e882d316a638dc6a98dd7138a09c440b8e691066343c3508e150f36284430783dd065a00dc30c8cd11c2608dc7218d6518ce375440d8975188638fc4fc80ef0a5a37b44b9403394de276c1d7828a802b29a43c7800d01660052013ca710d4e29a402c82cb057e1f2c21f8921120e101435a8cf7144a009c49086a714d2016415f87cb087e02bc5338e910d6e034c53783b10e461a2c58087a3055205b40194027804e02fc53382a7073602bc0f48521084e0ec4391868b0f460aa4051845908a2128c04e40a3953a028c22680350a0a01cc047835e817f14945d587eb14de162202cc921120e10143538a69087e299c53880590956128c04e40a38faa0bfc551820d04b50276057804d034a07a434d82a1007e29340d180c90aca1adc12c89c700a5016621f839b015e248448384050d4e29a435a8cf714ce07a42908427144a027449086b519ee289421f839b015e241c20286a714d201340f48e910d6e034c53787230d16143c02c81450c8204ac742405980b2052c05c409d834a009c02c845102961b441c3824502b6027410582a11a39009e21f80af1242241c20286a714d21ad467b8a67084e0514051899504be2eac548866d004e00fc52640a3828204ec537850f00fe2c0401a80cd029a03f410b8aee813307a45338a711242050c2578521084e026400384270cd502663538907087e29a420280af07360b1c02c81a50d22064c04680a2801b001c00689548107001c4aa400d885229c411283ab132a299c04186a714d207c4006832d1756158c16a80628107001c0bb8868808329a434f817c804b29a46e889250bc21bea009c1f1050209dc0068a6f010602645338403032e020c15f82c314da1c6c51a87cb04ee07c45338041001a29bc1a782010806046c03f83e30a1e0a043408bb90af6009406c800505ee004c1ec832b0af21d0c0a484e5180e02fa0cbca71040e00fc59040bf832e29ca04cc083001a29bc2878277050207c453380410806046c201803f164202fa041ca6914ce00341378acf14de100c020829707c6143c03f81f1050233ac578401594de09ac0468013044a29c2006c27704fe0a043e580070132299c0ce8d43057e29a4135859d1172049c04688e1106229c45068225001a00541d58063194e29845128a9109e61924041419d813229b4538822507560cb204cc33304ee09fc14087cb000e) (ReplayFast.packedGroup 6 0x185c72587f31ac622243738720821f36745a98e5514e227fc0878a4118ce312c6b789f902d2282c50d8e35169615cc6ea81bc83cb2b7c03381cb895e1a6c0b181a6810f295453c85cb010d03067488be914ce29a409386150c162b3c06b8a690c162fe46c488b31242073465d85c908263954538852103d21a8467d8d9d0542272c24d803f11e226d4640874f00ae0d3c572826b01321f1c2ce81ed15aa39a46eb8cd103622a1404685db136624b471b8b53138a2cc40a08145182e10ec6a98a4117a201e434c87dd17ca26644418c6f154a14a406041bd8fce0052087cded1659042e4188a690c16248413587c70b3a1a042ed82d7006e2a3416e8e1b0dba1c4c4eb8859109617fc2c783f0820f049c05ac61510620452033c06714e1021e49086cb101a021a033c18300cd021e47e89b9188a2be4451810e80df195c11a879a80cf299c037806714de162461240779b3a354c6ec89c516a606f40438c4b0ae6258431c817680cf0734537807f1242143c0f485350a6e00fc2c4822b0012019c41988fc80df29cc0378a5514e101be0f4806f1bae143c0ed406f80de14f47488d891b3a33ec0e68be9013638dc6a98cbb0d42334426384e914ce29cc40689211166399c0f48adf1c2a00fc0858a7102c6037c03b86bf034e12c4083860b0c1e18442e58a6917f629ac73a8b79058e05bc05a8ded036227ec4ef8060820f0734253847d0936395401f81e91c2a035c45881e5054207a429a85370992142454081c70592072c2c1810683cb2bd42b989fb13be312c4f68169141637b464841db94ce100c0e6807f1d220a842c484a10eea10fc4198af0830b399c5398a711caa1afc0c241a78936299c01f8921091604144198565015e08744898a4c821714f47488d891b3a33ec0e68be9013638dc6a98cbb0d42334426384e90b92299c4598e6714e638546408c6513a606c45a989c5148237b45968c67021607443ee8915034e25c20b9c59d0f8e1572037c53d19f6073465d8a6714e6076c0d8806f1bae073465d86a119a2131c04d8e3709d236747488d8916a6354c53382a103be29044598e671c2a29c472a8c4b1bda05da037c1cd054207a429a853700fe16243c18761080601bc0b9805683bf07a43a98b631bae008c2b98c3a83b731bc1f441d196a6384c6fa8c430fc238fc4fc8e55104605a201bc03714d107360188af70062209c4908acd172229ba0decdd91bda18fa0d9c827087d06c65368cd1092d00365378c2d0a8a00341af41ab8cd20bb20d4cd351cbe33ec02d88e4834f37442ef41a3924223f20c3c8db145223320b3ca6917f62de420e415f807e126c38a8655070d053615081250f11050608880c4827b0134305813107e604345d64131807e0a84537801100fe100c6168c78825b06c40dc81bd103d045661c813080bf017c538410983a2274c084405f8c1e06e40d5880d00be29b461c810f15f2228c481405f822a183c02f411594d21784135410f947a24a202fc9ab03a220344e9865f0ada04240f482c7075629d4533804b0e86193c4d58211040a203405c8209147a2a8c12181b3027a06ec2f6856500be227c481410987720844102880d0cbe050468388c314ea29c44d580b912fa15b40f480a30c9e2d7c30b8681163e204410489a70bda235c08489bf02ce227c42680688213289c1aa812d13861242051c60f14ce3a44084810d007e0a841d5889b054201e410f80a282130a840f4860f075606dc0a680e10d5223f448180f510661f3467c40b98cbe20344d5839f03fe2dba03bc0770802299a03bc49b12422b7c03b8a67054201cc03f807914de2bdc05c839914e222c44e583610aca214c47e82f9076207cc0af8611180229ac53940b98936058c0e288f5034e15940948d3106c901de01481a300df061c0d489210a6a14dc5338bad021204545ed810f0c4e29b40f48d09070e272c47e400d83ea01bc05480770a1e003405c41cb84960ada043cdd9010d06164f684c302d105ce1508163007e126c6a240a7941605a200bc07f02e629da003c739000e19c2008c011002e029a0a0c141009a2c9a0b4c18502d2127a082ca65091502ee05d81048217001c085419d84c20672009c03f002506b638f8a66834b278453a415982f205620d0c1a514cd067e14780f280cb0194443419d930a064a007c021001d00be0f1802e82a714d40a94095859602520ccc427000e28ba0cbc1e9000e37720a0c1cd14cd02f653a81970282274c2cc86070f8e1a3423c8993093602f41998314817b02f44898c76817b166449880bc832f06b40d58d6c828316644e9868d0f8e0b940d581ad04062cac3d54123939215c208fc0290246047c60287d50281065653782f70465057665d815c832732045e882d2830b06141e440318062299a0c2c47f000e10f20bfca770e4a180a041c08314ed05f612f8a7682b7056c53b4179946a29da0bbc00703f9030600380c080f7001c03d4061800e0182022c0070089021e003808682db29f453b4169800e11120b0c62314ed05664128a7682ab001c4e8414f88ea29da0a6c00707fd05062718a768273001c32d4133863629da090c00705c5046e00381da8233363c53b4103800e11ca080c0070a0103f63928a7681e7250c53b40ef929a29da072c72314ed037e21a81e481b336cc4b0856916322c0c339875505be)) (q (ReplayFast.packedGroup 6 0x10e459820e804b375c05f400f880a226a005ca7114ea002c52a805f0086162c00784270395003e0058a5500be29e453a802515ee010c2c582c70c16035c567868703d2299c03381030152022c00781a109960e1c4e3404395ee36246ce8a7514e2018c67d81cd19762fec66f8413004a299c5bc8be902de2b5471b81ed101a2484459800b14aa1a1c35f8e151bda003c02181b110c2016416c8521166e399c44180611bae1e0a02cc8b3039a32ec5fd8cdf082629d4538806319f600945338b7917d205bc0f68ad51c6e37b452a800b0d0e24844068043036221846ce8af71b122d4c0078d530d7e385402c824d1a722d8c5968c670fc201ec6eb878280b322cc0e68cbb19be104c5338b7902de07b456a8e371bda06c44308d9d16a633446a981e90d42385402c89671aca27fc5968c670fc2061465c8d391caa033a02fc5cb1ab501660f48aa314ce2ac40a1808b00ce040a021c06f14f2172a007c80d124207a4533801900420edc1278089186e237c3c085230ce6289c51c86f1156209043e58145163e274c4ce88e3087608445c18e4b109a01a2005ca7500be073465d81b717d21724209802514ce2de402c8bfb02de2b5425f81b91c5a3624307844701ae0eac70a8d9d01061a8442a8cd115d209b42748d53012e02d467d8a710016215402f808303d2016430780d7075600942138521001e0b1c0f289211c422f0c08085810086085410680db01d2032a021c04314ce06f467d8427086610d41528087058e299c07b8e5514e238540e68cbb17f6337c20981e91b3a134c42380491bae13846f681371a0222cc69c8d8908f627544058c4b030a319c59689fb1aa638dc0c18d68810f012c3a140438aca2efa007c855039a009402f808303d2148465c842714e21afc72a83ab036e06e471680b519f636746c48a6717d22de402c8bfb19a2025c5a986a119761724209816f15aa2ba41368d53097e13a470a89670086359404389ff1a72290462580ce8017399c03381031902259c4b88d65016e002c6eb86b30e86380c007810e8207012c3a1809a819f36746ea87e7154a319c0358169141600542d540b5844a29c204bc1cd197605bc57486a11a6a397c67d81bd12cd020e42a8a6c80bf025c6348a7080b3020c30a883314ea06e453383ab004a0164536805f016a033c0258743177d033e1d5805f0d0216d40b98698816b29d40f286810b6a1a640b9405f844a29c202cc0b51a561d6a012ca69125601640db86cb1222033c534860b1256318c40685af00be178446c8569004a164c37087bd024621da073ca690d0209ac14d878e819f29a430a883100b206dc417816080b329a430a882f14c2182c343844714d216bc406860b1256274c3e3859d013219942d186df00b20ad45138b8280c7033c5368225075629540738a79020614f40f88a6715fe018a081c22114d1039e5338d4114c234ac53440cf94ce06f402b8d5c801707345fd874d197632042348ad50dd2057400584e91c2a29a40218af71b1202dc6eb8782816f271472a8d9d158a399c5a988b31482312c6f681768087299c53880b70085013e383810e80873a440f48103009e29a434d80cf054a02a4699811d0085033e01f869b03d21484080850d032e033c4198565149a101403440cf807e126c15086590316121c25583eb031a113454e8215151e05ea05bc1e90206299c02781cd197632042348c6f03d229d45f483e915aa0cfc70a81391bae3954350800b14ce29a45fd873716f235741368cfb09d206744e28ded019e22cc4908e910c7e203452a80c31b12312c5a282350ac2350403d8a91016d013e3058d870c2a035c419803f0086013c52640b7816e38f2067c1cd197631bc20a841303d204e46eb8e5514e222cc6f68a6714ea38547488d8908f6126c4848c81019e29d424d8909190231bc0f48e5514e204e453383e901ce018c11240e7839a32ec637841508262b543e3859d0c163a4470a89211bae22cc6f68cfb03da38dc4058c4b008a06c40e985e5030e0cfc3718c93192a2d2459d896d0df21bcc3d582cf147615aa067ca6917f6039c5bc8d5d07de303c0e98cfb15aa033c71b880b189601145f4819281cf29d470a81cd197631bc20a841314d22fec6ae83ef02e233ec0f681b1018b202c62580448187073465d8c6f082a104c6b48921097e07a429081010a1a04e46eb8e5514e222cc6f6819714ce295453a8e151d22362424d890900ae292c6ae8cb919f6028c71b838309d2162c4058bfb18960fbc0d8807b01a634e41658272813722cc6f681cd14ce24846808d891c2a06f467d8cbb1b3a29cc40680c314e620345338921037a29c452a809b0cae19cc42a823503ea235c46d86870f46273c0fc409b94ce22cc06f8ded124234041538d89032e385404d82a1093600fc0b1866b177e12340348565096a129c0fe891317d201cc08980c5149a039c0b740c398de0a845388163082a030c72a8253082638dc0fa84bf09d2354c1f481b116a621840ef8c4b165a319c0c241fd896a36740de8cfb1c6e354c0e68cbb0d42334426384e91caa0a9c0f481b115d22d4c4308c4b030a319c5968b6304ba31241328dd7053a0d3a0fac25714e506f629e8246810f29c40ff8521084e093c1db81e90a6e14d429e81e50182021c0448aa31186274c34089a7028a307c2118b1f0db6) (ReplayFast.packedGroup 6 0x4c5348a7514e2013465d806d02c6299c5f48783016229bc0d88183084e12bc4d081a6810f2d5c533406d80262fec0248a6914ce2de4043404994ea14f4374801314d229c40268cbb0092299c5f482971a561f040588681190225c45a38d5d007e333c0d4894900da08940c18955012501b653a853d14e20ccc2148a73147a067c5d881aa809329b453a801314d2299c6ae40138c1601b45338049052e00fc04a8a750a7a07c4322803f124a004c0718a9d080a240a009c09f14ea14f40f8864505820acc0b5803f054e004c213816502361cfc4cb84011499004e53a853d048e00fc539805706661ae45b68135086602942028a17149a0de400940a5924a240a04fcae514d90256537807f0806031a013ca75093607a41978a53080e040c0dd802709c20bea024c09514ce01b43e38cfb124a013465d859d007e2e44537809f172229bc53a849b03d22494538832f02c6012453a842703950126539818300ce2dec4068b850cd612240df81bb03822ad43a180270092138411e409f8e9e06c42f2857d021a2a7204aca67007e0a8453685e50f8e01b44928b9114de16742be810d019101b6533806d14da2b9404780ad015229d45368ae5124a016402688fd024e035c4188115054203441d0406d924a01b42f28ae501aa299c05688fd024e20c46228129027901b60268cbb011e06c44928a75012a299c3e3804d1976023c0d8859d124a29d44e9880d170a07a453a8a710e9e01b40b180df093621cc1a58067090e20dc2038433037e0a943e98a89179d02565398427012a07a40758e210e9d02565fc874d02c612bc24d8104811f02cc67d406d8e9e0cba02eca7500b20ccc026850f00e101667488a6f0f06048a021c0431c2a3954625818500f6319a00eca7500ba3954534832f007e126c199804d19762fec66f841301962b546ae8cfb1c6e0d4405f88b3054202540f48b791c2a016403984d31bda375c4058c4b003a1634116825104963a441b2817b094a021c07f807b18ce06144168189143e0e5c57a405994ea29a401f849b066601646eb8403138204e202cce5514ea29a40268cbb17f6337c20980cb15aa357467d8e3706a202fc4598a711c2a37b4047880b189601640c28c6700f603fc0c181b0803b29a426987d51d22007202eca6901e2013415081e914e20e341c9806d18761f5400e81471182342402e4059809a07a46848a7510761d0c078803f09360ccc15084ad034a111c05b84bb18260162047c8b3009a01fc6eb8cbb17f6337c2098a7514d2032c56a8d5d19f638dc1a880bf1bda202c70a8e55189620ec039874303d22de4199849b065e03c40a387d500da021c07f807b18ce06142568121034a045c05b408799f601345f48192803b362453a8a6901e200745388213009a32ec5fd8cdf0826032c0528cfb06a22b5471b80bf012a375c72a849b066622cc0f48e1514ce2fa4153803f05422de40a381131136067420080ff00de312c043838d10d60be409781510cf21c040fb811d027e08c40478cc1094a24ec490806910ca36dc43186d905b61b2a043ca7514d203c407b8e150da2021c674809e823b04ac69f88a7085a0862078c09506660134489890f142e054c0c08a67071a0e44036851f007e0a842848259001e2e7c03c82b903aa0e1a00ec01d14cd027e04f8184814b07a429e82bf10890076538821314ea29a404a849b06660a9c01f801d15be03dc0a280870a3e092c3688e9110d60d9417c812f02a210040bd81f70432129460a84471276087434489d310ca071c6db86a2803b29d4534883b012a01340f480a5003a14240cb82510e8601cc11540a5809a29d4534803f012a126c19981e914e201a441c81350282065c238848f094a029417c8b990cf2342446f8c37070e1c54178817b054a226415c808b01e1021e02681e914d2051c68483330936051407b8adf054200fc153809514e208ac04384cf024a211c1a3811d05f20bc433c838711be2cfa08ec30502ba04741c3415d94d20ccc435836705de0ae41b741478666126c0a282a1007e0a9c04a8a71010201e45cc893705f21fec435836717b614fc12a8dac828b01340f48a710a120944036822b01022e6449b8d9681ef025424d8333009a07a4538801d0a1209441158081173224dc07b401d943e07740ec8393003a006c00c82a714e20c8c0af817b081a230446f83ba828320ec02682a1007e025424d833303d21d0c039884709aa01b457a858d045a0d944358251049605ec0a884a51362125209cc04d185a2e5209bc427030904a65488ab6824709bc534411d967e237c460411394d22de45fd84c112e2051c63740a79cd216ac35f87b9014d043e71f89f9120a05a2080c16b115d03fe37a8e911b1103de17c88aa81d332ec57481a90dc6339467387d91692088a06dc04d0d4232ec71b826d19f62ba43a68bf91ab9011e06d80e10da500e6023803881c3218c43688fc81b7219443788fc81971d3446883ee817f1c647488d88805b00b461c40b79d2221aa05ac991131e232a04fc07b18cd025e63381d08127299c039800f00d10246366803514de01fc20180c7054102261508129013e066a043c227158608c2041c1e901c101ee4598e6e80df1bd410740638122024c0cd405f80f2050202ec8df186e14fa01cc03901fe017202cc2f1070d008e011857315e9))) (q (q (ReplayFast.packedGroup 6 0x3c4308c67103604dc0118a670021008e033809a8033299c53881830023000c150803f134200aa006ca750006299c025800c8007000c533400f94de375c37a807a80170094537400780b222dc4598e15002636245a98e130dea2564633881b1bda0054003400380b2002c5378403009a01fc2878a75001e004400c80230016000c305859d009a1f1c49285e50afa04c2011ca6d09a6159415089c7195e2bd200cc00b14de00440018a75029a1a041d8859d080601fc30587c7124a068c4218d6d0bc22faa008c00b01560032007c01103e60a94048400b9bda00e400187c70016003c2ce8023003222cc3058925009a32ec640846914e21d3c56a80430bca15f408380ad044a04342d0404380b2362423d801314ea29c470a8a6d19a207a40aa80db1bae395438c80c48073000c00586810032182c3e3892514ea0a9c29e85371206105c5678843021a041c53681fb0072016453a89c6807315640d680ed01d615440048a16801f002c3408a750006182c3e38925001e2b8c47e860b008e038442e82dd183e345c11785691751003e00c8a75095a0ccc21386588017008c53a8019084e000c0058333095a196453a8059085212b4199803f009a0a8424d814d084e182c492890300f20374202800f0e2a07ac039806301120c2c26484488017016401f804d054229d40a68c6f004639a400c84271166000c30587c7124a32ec64084690026362470a800b00560ff448188fd07d201e4086800f15aa07b44e3833f00e638dc5f2809d0e2e3114027402b94ea20cc04985648047000c30580230bc219d2011c0030c1624944818911080a016453a88c30046000c00c89251ba202d42f388d90bbd008e150803f001e01e403980f50d1e05ac2da8173061a0e142c3401d83d607a456b4019803229cc001860b124a29d404780f11205006653980030c161f1c492859d0b16274c406826710e61784084833d050e15a42f3400780b222dc0098d8914e238540e88e551cd216ac35f80068007000c005ccfb052e29d429e8a71007e3574536818312aa10a40498224800701646c4847b009a32ec640846917f61d3456a8e370e32004c5388e150f0629bc6eb88b30dea083c011857300321afc047801d1b3a010c02680590f06375c0098d89197632042348bfb0e9a2b5471b86f508f61c6453788b3041e008c53a8019011e00746ce86a114e229543ec801b000624840438be916f207fc29080390e0e002c0518a9114e21afc00980591b122d4c637804d19763204234874d15aa38dc37a88b31c2a37b403d8c671036025c66880bb12ce00ac6b285c700ea027a021ce671bda018201cc80d13a629c451e86690d0a2dc200cc0230ae6013402c878314de375c0098d89197632042348bfb0e9a2b5471b86f508f61c64459820f1c2a29cc734804314ea109c00d801900b200fc24d8921066612b400e853f0e2a021453680390d521f0443840439b3a2d4c709895918ce206c00a810e8047013402c878314de375c0098d89197632042348bfb0e9a2b5471b86f508f61c64459820f007e29d424d8921054e29c40118bb313d61a844918ccd1c6a29b404781830f82382c0218d9d06661ecc29f87150a6e285c20086a904d201a4331839710c61d42021ce69002601646c4804d197632042348bfb0e9a2b5471b88b31c2a37b40304023809a01643c18a6f1bae004c6c48cbb190211a45fd874d15aa38dc37a847b0e3222cc1078be916f23854052804d00b201b43c18a6f1bae004c6c48cbb190211a45fd874d15aa38dc37a847b0e3222cc1078a711c2a007472a8c4b014e013402c87831bae004c6c48cbb190211a45fd874d15aa38dc37a847b0e3229bc459820f1c2a312c00e80430a4229d46ce8b5303d231bc4908be916f20a9c53886bf14aa07fc0118509010620344e98a710d7e004c02c8d891b3a2d4c0268e15147a19a434280b9134638f44d480cf12da16fa041ccd103f6259c0518d651522033c041853701a5020e4e98a75084e29c404a80c2804729c435f801300b2362400e8d9d16a601340f482a1010e2fa45fd8cbb1c2a020c01180cf1aca16fc11b8c970d0a3342053cded0089029666789671aca29144ac8c671036023c7348015021d023e5388a5504c6023a03cc0790976003c481409f82d225cc2dc8a0a812f274c53880958f8228f411d80b91639010e02c80131b121bd423d8719008501b6036804d00b21e0c6eb80131b1232ec640846917f61d3456a8e370dea11ec38c8a6f1166083c70a8a4512b2319c40d86810016023c7348015021d023e5368a7113a621fa005c04d00b21e0c6eb80131b1232ec640846917f61d3456a8e370dea11ec38c8a6f1166083c70a8a4512b2319c40d801d1c2a0054087800b1cd101b602686810dd201643c18dd70026362465d8c8108d22fec3a68ad51c6e1bd423d871914de22cc1078921010e359438388e50f82261c667801d1b3a0334734801300b2362437a88b3124238546f6807b01b2025a024c0a703a100360268a6f0022100c0064013809a32ec009804918de01b4350808f19f634d45338be90e6d01b60098bfb009231bc1f7804d14da333c04a8013009231bc0268cfb00da016c6408a6717d2059a04accd701d1023e53a801314d214f4080406d80920a240098a6914ea33ec047853d05861912024c04919f6) (ReplayFast.packedGroup 6 0x3624405800f115227b40b48a0b1ade38546334015803a29a465c81e303ce035c716809c8023299c5388007008e013c53686110c1e006400b400394ce29c40038047009e29b416c801f14ea00540088a73003a29a465c81e303ce000c3cd868f081206cc07a401d94e2001c023804f14da0b6453a892b0b3a2a14440802e802b299c00b401394ce23840008a75000a09245af8a7317920bf4225814b15de00d463a40098012299a003c015000e004c117401594d229c43c18a6f19ee014a004c1110359000e0f581e305ad00060008a6d007229c2000c0090026001c0008a690c1630ba000ca6700120054539814314ea12bc0108a6f080601fc02582c7000e004c0f58d6d1242008c5d58001100a0074538805705b20784001814e802b299c0108a6f080601fc1638009000e004c00a81eb1ada016c1c48049004e073c01287d505f2132c1ec878100c20fb41c3802394ce0084537807f0012001c009861312421732010c009000e004c5388d6d009a2eaa00eca6702860b1c00a81eb10ae153c028808b00b20d7a004ca75001203ec538400994ce00743058a69058e183c30880af001229c40238023008629bc20181a0803b299c00e82a9052e23aa00eca7514e203ec5388039004229c40238a6700ce29bc201807f008200740a18009064a010c046803b113609aa010c01d14ea018c5338a75058e117c3c38a690d1e0aa43c28b05093600fc4928b73005200845678881154100a6533845f0f0e1e141638a6914ea2c1424d80290d1e00fc07c892516e629c451f8af5038a1f5410f8ba7008e013c02a8bac80cf29d400e8a71007a10b419d88f08083007437f8a70803b29cc0208a708013007453a84af028629c40208a670dfe052c004842d080600f4537401d94e60104538400994ce052c17e842d007a00243ea801d07b2055c0a4893c80cb299c53a88fd110220cc4e34063857a0722030ca6f00fa1d6202ec00302fd016e001857480b3000c08f405780060652029c00302f90146001815a802f000c00b404f800605e2026c003132a29da024c00302d9011e0018978808b000c4c5404380060562020c00309bd00f600184d68073000c2984037800608e2016c003014100ae00189f6804f000c3ed4025800604ca011c0030141007600181188033000c27a4015800616ca009c00301f9004600180f2801b000c077400b800631a2004c003122d001e0728003800e002c011800315ca29b40f48a75003a299c1538d9d066629a42ce8925003209ac539808d084e12b429086591206305429b8a1701c200244ce400b9b3a0cba003c023003a000c53a800714ce002c003832e80172b941358a6d011a07a40de800b1b7e06d4006400b800629a400e826b0bc2176c3e3802315ca29b44928a7514e6019c04d8b7b13a620346b685a30cca0eca003ca670006008c00e8a75000e143c5728a6d03d2076a003c0071caa00744598ded009a32ec0018bf919be104c25f80591b121d3456a899b19f638dc38c80130e2e019470a800f18ce206c6eb8b5314e2004445b800b009100460268cbb00062fe466f84130e9a2b5467d8e37003a22cc6f6801300b229c470a80570089001e02c8011007e013453a814d1902000c5fc8c6f181e126c65d8cdf082612fc6c4874d15aa266c00e88b31bda004c5388e1500b6342c68f8b471caa0d3438c871700ca312c0038a7500b201fc2018b8f0321001e6eb800700ae0112008c00314d21f1c53380110046000c5724011804e00546eb801114da07a402e40118006008c00e8a75004a2b945398a6d03320042013c04d1976000c5fc8cdf08261d3456a802314ea38dc67d816b14ce14f457281ee802b3954009801d116601646c4804d1976000c5fc8cdf082612fc3a68ad513361c640378e150dea01ec633881b16a637b453880270026007445980591b12013465d800317f2337c20984bf0e9a2b544cd871900de385437a807b18ce206c5348a710d7e37440358169141616ac00a8e130b7638f2013ce69008a22dc0e8402594d2075c02040238006182c534401d800629a43058a6f0a1e000c534892514ea29c45338403004a00743e388c3004e000c5348025003a008c533804d14de143c4928a7500b201c45368ad707f200b2013cb7b00ae292c2ce8ae513a620341a188f7105e1b1401e803714da21cc2d18a5f14d619940298b6f1636169451381551116240c1878410804b008c53a8a73084e0094256802703d607c40f4817514d9009e001802715ca29b2013c02514ce29bc02e4025800629a45338a6f009a29d453987c71cd201646c4847b1bda32ec5fc8cdf082624940098a711c2a36742ce8ae511ee29b46b481e90a42276c0cc8155150a2a6c67d8d391caa266471b89d500ed008e0018a69124a20cc47e4019800629a430587c700b229c42ce88f714aa162c05e803d070500460018a690c16249453888fd1206049c48589110215003653a849b084e0a9c0018a69124a041425580c08007000c53a8a67003229d40018a71002200340c1842711e100660a6849b054200fc0b1802b01f206bc2038adf172500360088a750006003421388f0801b000c536801114ea299c006805100ce040c054802680231e0c53a800314ce34ac0068051116633ec02c8d8908f637b4009804d197638542e48413003229b46b48e370e32)) (q (ReplayFast.packedGroup 3 0x1a6c01f849b0aca226c0408a8b119225aa000ca6901321f1c495842500ba063c008800114d216743e383ab00061a0407380b3001200140198012802300fc549806500be03d2007c00d0f06001c534800f0f1e02cc5c8400f94d224ac096859d125900360038a710c1e00b453785888007000c01881b3000629c4308860f0089000e5338a71003e006c71a800714ea011c16c804f14da0934006801100061f1c5348782801b29bc015803d006e29cc006813b0b9600540038a7114de00dc01e800d0b9600ac7348dd70002320465d84691ad229b472a87c716aa2fec0f18cdf047e33ec6f68e370ba606c445981c30e66) (q (ReplayFast.packedGroup 1 0x29b2000ccf714ce000c0038a7114ea00340078a6f005a011c1d582d9021a0004533800d001e001c5388a6f005a0eac0158a73008e002c53a810d0542) (ReplayFast.packedGroup 0 0x53880010072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000080080001000000000000010044020000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000080080001000000000000010044020000020200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000080080001000000000000010044020000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 77, 86, 90, 100, 156, 175, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000080080001000000000000010044020000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
