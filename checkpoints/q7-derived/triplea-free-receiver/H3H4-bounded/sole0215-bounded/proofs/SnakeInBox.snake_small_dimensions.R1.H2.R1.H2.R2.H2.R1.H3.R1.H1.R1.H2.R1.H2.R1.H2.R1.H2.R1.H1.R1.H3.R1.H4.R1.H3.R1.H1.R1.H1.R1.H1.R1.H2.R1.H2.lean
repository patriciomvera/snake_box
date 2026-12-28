import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469895)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1322240c809)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21bc34851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13623c4688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x119802)) (.fork (leaf 0x16e2d459833) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19a32462885)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f636c6989b)) (.fork (leaf 0x3043085109211421842083) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x19231c24847)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x42004)) (.fork (leaf 0x1141a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbb56f238)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1822fc58841)) (.fork (leaf 0xe21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1b22844c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3346588d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x20238450861)) (.fork (leaf 0x13a2344280d) (leaf 0x133836))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d642c6)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1ce32463847)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3746685d)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x16a2944a885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xfe1f43d86b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e25c49887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1b235c69897)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x3a06c0a813)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1762cc51893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1181c5)) (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a26c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2944682d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x43)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1da3346284d)) (.fork (leaf 0x108175) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1822844c891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1da394718c5)) (.fork (leaf 0x15e23c4380f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb85692d0)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15222442809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ae35469853)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x10a20c02803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13783e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e21c436869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1c237c68861)) (.fork (leaf 0x15626c4788b) (leaf 0x132834))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x16a2cc51893) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3105209411822042804) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe21b42884d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6388f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5a034)) (.fork (leaf 0x1c62cc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc4d893) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xbc571238)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22844c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc21741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1d639c71863)) (.fork (leaf 0x11318d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11b886)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15226444885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1422744c895)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1e234464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15229442825) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1101bf)) (.fork (leaf 0xee19c31847) (leaf 0x121892))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1131ef)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ba344668cb)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846c861)) (.fork (leaf 0x15a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb4561234)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1942682d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x15229444885)) (.fork (leaf 0x1622bc5588f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1a233464891)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x73)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xbed7623a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x10b133) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1c230450821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10615d) (leaf 0xba56d2d8)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d234464849)) (.fork (leaf 0x10716f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1822c454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae34c49853)) (.fork (leaf 0x10617b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x16e2a453887) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1ae2644b887) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12c828))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c51827) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc28831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb0559232)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa32462885)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x113183) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbbd70238)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644b819) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17626c1d81b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1e43a865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6d662ca)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744d88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444887) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c234464891)) (.fork (leaf 0xfe1f43d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11e80c)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e21c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237450861)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11a884)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746689d)) (.fork (leaf 0x18e23c44887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b44682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c2344668c9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x64048)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11d88a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 1 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x820f41882d)) (.fork (leaf 0x1762ac5182b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1e43b867) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1822844c821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422444788d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xb956b2d4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47687d)) (.fork (leaf 0x1422744a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19226448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1822c454891) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1aa34c49853)) (.fork (leaf 0x10117b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x9211404805)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13e2644b893) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc458123c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2644b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x19e23c2780f)) (.fork (leaf 0x1622a4538a5) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c436851) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x14227c4d88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c50861)) (.fork (leaf 0x13a23445885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a31442845)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3105209411021441004) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x18210418821) (leaf 0x5d03a)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0x1d21e438869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13225444819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c228430821)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ba3346284d)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1822844e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d638c51863)) (.fork (leaf 0x15e2444780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ba2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13222442809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1201c02803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc76871)) (.fork (leaf 0x13225c4a889) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x16e25c1b817)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da334658c5)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x20238468861)) (.fork (leaf 0x15a27446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb4d622c2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae32463847)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x13a25446885)) (.fork (leaf 0x17e2c45788f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e2384688cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbfd7823a)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x12621441803) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023f4708c1)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11c888)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc36869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc788ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x9a11406805)) (.fork (leaf 0x16e2a453827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc6585308)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x16e2644b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x116a2b)) (.fork (leaf 0x19623c4688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x119882)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19a32462845)) (.fork (leaf 0xe21b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x110a1f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe21a428849)) (.fork (leaf 0x1622b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x4c018)) (.fork (leaf 0x1c629c528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbb56f2dc)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1422644b819) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x19a32c4684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb65652c8)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x19231c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f47d87d)) (.fork (leaf 0x1422744d895) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3744e85d)) (.fork (leaf 0x13222443885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2bc5588f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2a452885) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225442815) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e25c49817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1e21c434851) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237468861)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12e23c44887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2b45282d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a25449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11d80a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762ac5188b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a3144684d)) (.fork (leaf 0x10a175) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1c230450899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1da394718a5)) (.fork (leaf 0x19e23c4380f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb8d6a2d2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1d2344648c5)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x15226448889) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1e2304588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x3205404805)) (.fork (leaf 0x15229c51827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x1378be))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2644b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1131a7) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b428831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x2023846f861)) (.fork (leaf 0x1962ac4788b) (leaf 0x108609264))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc49833) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21b43284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3105209411821441004) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1da2c45688d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x105177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x5b036)) (.fork (leaf 0x1c629c51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [90, 73, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1822c450841)) (.fork (leaf 0xf21c434849) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644a819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c236464899)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c23045089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ce38c51863)) (.fork (leaf 0x11718d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb7567236)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2324638c5)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x19226444885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1622b4548a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e238468851)) (.fork (leaf 0xfe1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2b452885) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc257d23c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31827) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x1422644b895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13225c0c817)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da344668cb)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c236450861)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb45612c0)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b42682d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1141fb)) (.fork (leaf 0x17626c4981b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231444885)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf3)) (.fork (leaf 0x16a29451885) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1101f7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c6989b)) (.fork (leaf 0x11621441803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x820fc1e83b)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023f4788c1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10915d) (leaf 0x11c808)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f4788ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b634c49853)) (.fork (leaf 0x10c17b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5a09406805)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13225c49817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc5d84306)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c43817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ea35469895)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x12223c0880f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b434851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c688a1)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762d459833) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca32462885)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13a26c4988b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x115183) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc21742884d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1be33c6588f)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x54028)) (.fork (leaf 0x1c62ac538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422644a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x820f41081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1e43a855) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ca38c51863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce31c43847)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1922a444887) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1c234464851)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2a452825) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744a885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11e88c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x16e25c43817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c236468861)) (.fork (leaf 0x13a24446885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb3d60234)) (leaf 0x1141b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x19e32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x10f1fb)) (.fork (leaf 0x1b62744d81b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12e23c43883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf21d434865)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x6604c)) (.fork (leaf 0x15229451885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23a454869)) (.fork (leaf 0x16a25449885) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xbe57523a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xde1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1c230450891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1622844888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10215d) (leaf 0xb9d6c2d6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2364688c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f46e87d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1922a448889) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1e2304588a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1b635c69853)) (.fork (leaf 0x102a03) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x107145) (leaf 0x11221404805)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13225c49887) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x3205c0a813)) (.fork (leaf 0x15229c52889) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19a23445885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1da2c45682d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108177) (leaf 0x1298a2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x60040)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c648a9)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbd5732e4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xde1b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1111d9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1c628c31823)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da3346288d)) (.fork (leaf 0x105175) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19e23c4580f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b2344648c7)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1922a444885) (leaf 0x131832))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622b454891) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1131d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15422805) (leaf 0x2a04c02803)) (.fork (leaf 0x16a29442825) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x13225c4a819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14226410819)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c23045089f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234450861)) (.fork (leaf 0x19a27446885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb55632c4)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463887)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17626c4581b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3746689d)) (.fork (leaf 0x18e29c47887) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a31446885)) (.fork (leaf 0x1de2c45788f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466851)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x7f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2644a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xc057923a)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13e2744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x3043085109211421841802) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xa213424845)) (.fork (leaf 0x1622b45588d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4708c1)) (.fork (leaf 0x1121a1) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xbad6e238)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc36851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1922a444809) (leaf 0x106605408))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x16e2d459893) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1ce2a453887) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc6d8630a)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99c09fcc89027f049409fcc69027f321c09fcc73027f31c409fcbef027f300409fcc11027f308409fcc37027f314409fcc31027f30cc09fcc27027f30a409fcc1f027f303c09fcbff027f2fb409fcbe5027f2f9c09fc13f052f19ac562412580720496132812585120496134812584e20496133812584de04960148125824a0a5e12b8297986a0a5e5e28297989e0a5e5ed829798d60a5e5f7829798960a5e600829798620a5e6088c20807300e414bc26f184500e601c829784ce304a01cc271007300e4601427184d209c61388bf284d309a414bc28917b909a6132826984d22f2a132c29504cb09945d74295974e0a561108ba884af095c62b402380460a56137829584ce0a5601c829584e20a56144829584d20a56636829598de0a5662b829580520a566278295824a0a5661a829598460a56609829598060a565f9829597ba0a565e482579776095e5808bbc824b315c092cc27024b2c5c614402998ae00a661e8029963630fa011c023005309c4014c039005309bc014c26700530a24014c2650053314c014cc55005330f4014cc3f00530494014cbdd00532fcc014cc030053304c014cc23005330d4014cc37005330a4014cc2100533044014cc0100532fbc014cbdb005300a412bcbaf04af2f1412bcbbd0c3900a65d3802980522ea2092c269024b0994092cbc9024b2f2c092cbbd024b2ebc092c1251751008e12b802384de008e13380238072008e13880238512008e134802384ca008e12a80239872008e61d8023984e008e61180239826008e601802397e2008e5f9802397ca008e5ee80239792008e5e580239776008e5d8802380460a565c98b9884e30a24138c27117bd0a265e9828984522f5212bc26f04af095c612426f982e09be0018c1884af099c12bc2571829099e60382678456302212bc03904af095c6024039852a00e6138803997ea00e65fb803997ca00e65ef803997a600e601c8bd484af095c133c29517f1095e133825784ae2f8a133c26f04cf099c5e8426f851209be1378bb885130a5c144c28917490a5e7c882979f1e2e4214ac257052b09c45f0425784ce095e12b8bce84cf09bc133c267176d09be144826f84de2e8a144cf8f05133e345c7427184ae09c61348bcc84af099c12bc2571769099e137826784ce2e82137cf8d04df3e2c5c6426984ae09a61328bb284af099c12bc257173d099e7c582679f122e2a132c25704cb09545ce42579f12095e7c38b8884ab3e1c12acf85170d09367a6824d95b23d22005c00b1c4d091e0058e24848b002c711424380163882120ce1f00172b4470d40098012002e5aa800a847f002411fcb530015001e004800796a2002a002c005000f2d3c003423d800a08f65a680068477001411dcb4b000d08e60048239965e002a001c00500072c4c00340018002000e5868002846f000411bcb0b000508ce00082339612000a115c00104572c1c0014229800208a6581800284430004110caff0005087656d821d95a62baa10ccad904332b44574421795a6085e56d8ae6842b2b4410acad915c9084e4f3800a8423278c005420f93b6002a106c9d9001507f64e0800a83db250400341e7927e001a0f2c93d000d078e49d800683b324e400341d7926a001a0e9c933000d070e49880068373247400341b19236001a0d2c917000d068e489800683432444003419f921a001a0cec907000d066e47f8006833323f40034197800e065e47d8004832b001c0cac8f90009064e003819391ee00120c7c007031f23d4002418d800e06364798004830f001c0c3c8f1000905f6465800282ef1d9400141738eba000a0b7c6cb001505ae364800a82d31b1400541678d26000a0b2c68d0005058e2e5800682c31724003415f8b8e001a0a7c5c5000d052e2e08006829316f400341478006051e2d88000828b000c0a2c5ad0001050e2c0800282831574001413d8ab6000a097c559000504ae2ab8002824b154c001411f887e002208bc43d0011044e21d8008822310e4004410f886e0022086c4350011042e20c80088213105c0044105882a0022080c413001103fe208800881fb103c00440fb88160022078c409001103be201800881d30ffc00440e38012038e1fe800a81bb002406ec3fb0015034600480d187f2002a066c009019b0fdc00540c1801203061fa800a817f0e3c00240bd871a001205dc38b000902e61c38004816f0e1400240b587060012059c381000902c61bd8004815f0de400240ab86e60012054c3710009029e1b78004814b0db400240a386d60012050c00501430da4003409f800a027e1b08006813b001404ec35f000d026e19e80008133085400040978342002204ac19f0011024e0ce80088123066c00440818332002203fc197001101e60ca800880e3064c004406f82ce0002036c163000101ae0af800080d302fc0024067817a0012032c0b70009018e058800480c302bc002405f814a000202ec0a30001016e000805b8142000a028c00100a3027c001404f8002013e04e800280930004024c09b0005011e00080478132000a022c001008b025400140438002010e049800280830004020c091000500fe0378000807b01ac000403b80d2000201cc067000100de0328000805701240004029808e0002013c0410001009601f8000804300f4000401f8076000200dc0390001) (q (ReplayFast.packedGroup 6 0x10ee2b4871a88732b5c21cc34b086f0b7c1954435924e10d6490821688672b14219c68508672d74341443182a22b12217c45303fd032e56b80cb93de032e10888c08187032c061c0c304290c2e1858ad488532b14214c68508532d9c344441d84fe107614c82d8883712a43d14419941e1066509821c882f09fc20bc29905ad0e0e3788382882b03543d644139582104e2cf841190821522207c34d093110363738ac68817179c3d1440987ce127a1b4cacb06d30da43e644078bce101e37187ac880b0a34202c223080b11440ff424b84962b2a201c3e7094100c6560803195fa00c60188ac087ff0ffc768440187fe3b4a1fec3fd1e390ffe76583ff847a3b321fecf1707fb08fc78c439b8e5a0e6a1fdc3bd07f70e541f743d187a23b8a1fcc3d11dc90fde77883f787963bca0cecf37033b11c479c40e9893203a624e80e981d20f9a0a4cac5029319fc0a4c683029306740a4c149042d0fd611182d687e7001c20643e788ca0f9e22e821887cb1ffc41b43e38baa0f8e2f6821684a7094c565437f896e0dfe11e837e87c32b7c1f0c52f07c30edc1f0c46504310f7e56783df8d4620c21bfc3c106fd0f6e403883683671bf40d9c1b315950f660e683d9889208021e9c94507a7253c10b43d19dba0f460028ede879f1acc41843cd945a2b221e3c42908190ee656783b983160b3a1dbc52f076f043429943b394022a021d8c973042d0ebe4a583af92b6085a1d6c779158d06960dc81a58c1206960d283ad95960eb615083a7954e2b7a1cdc72904390e663bd87aa872303541c8c5e10723176c1c8c15101670214560406180c202ce0598391814e0fa2084c1090431015e02b83918ae22b02059c3eb01670fa4059c0b1016702cc10a438588560e121c7ca03071f115456b418383060e3e3538ac4871b0fbc1c6cb4707d50e2e24f838b9692126a1c4c1a5042d0e1e4b38216870b0d5c24d436986d20e0e37d821c87030a4c1c0c2af05a50df6168837d96760b3a1bdc42d06f72b1c1bcc5790e350dde37683778db208720d6c1ad03fd0dce1038371838a0dc60e6821886df14d456f436d8bc218ca1b5c53315bd0da656583698de20da63be87cc86cf2b241b3c6e306cf17843d14365959e0d9635a8830830b06040c2c18506c720c4567436183022b3a189c31315a90d7e7c18f92853b0a747544359853a3a9a1aac29d1d4904960928d5c86a704946ad4347824a35621a2c1251aad0d0e0928d54867f04946a94023804633b209cc13919b10cf609c8cd6867704e466a43398272334a19bc13919a109c61388cb0866309c4657432d84e232b2194c27119550c9e1388ca8807300e464f432380723272134c26919010c7e1348c7e84cb0994624431d84ca311a153c2a718590c6e1538c2a84df09bc60e431784de306a133c26718190c461338c0a827f04fc5fe408f811e2faa187c08f17d10a261448bd886130a245eb4295852a2eb2183c2951755095612a8b9a860b09545cc43039f0a2e1217dcadb0f250bde569854085eb2b4c29f42f395b212b2178cac105e300b4178caed005d0b6e23f82db8a3e0fc2169c837159d0b2e3dc8250858b15a4162c57b006b00d4560423589ca08d60e28235846a09ea161c25115950b0656482bf8dba1e8a15ec357057b114415dc22309310ade0c582b783020ade56282b78af20ade2ed8632856b1bcc15ac70304390aae23182ab88d6086214ece9f053b000475041259a9e049611b8d50807309a401ccc85007300e4092426984ca09a6134829c807309a401cc03918a10996153826584ca30ba134c26504d309a461942a7984e0a9e61480d581aa0a9e56285de81ab0354153cac10bc50a76626829d98ca0a76633829d8052311a132c265053b09bc60f426584ca0a761338c0e84cb04fc132c26517fd04fe047813f827e2fb2047cbe5011f2f9c045c08f01172b14045c5a10117022c56040238272008e0118cda8273333409cc239199d008e0118139807204e61348139999204e665b8139854a04e609c829d98d20a76627829d98a20a7661f829d98620a76614861a827309c409cc023027304fc09cc2650273099c09cc269027309bc09cccc902730a9409ccccb027332c409cc29f0273327409ccc8302730a7409ccbed02732ffc09cc139054f303c153cc1f18650a9665b82a5996a0a9662b8b1e853f32dc14fccb5053f322c14fcb2b191904e609f813984ca04e6133813984de04e665b8139996a04e66418139990a04e6638813998e604e66328139989a04e614e813997da04e65ff8139981e04e660f8139985e04e66138139985204e609c829f8cc62b1214ecc73053b31c414eccb7053b32d414ecbe5053b2f9c14ec13b053b1994562402384e2008e0118cb284e33294138c233194d008e011827184d209c601c8271994209c66518271991609c6646827184e20a76618829d98a20a76092829d99060a5e6388297964631ca092c12518d109c66468271991609c66138271963230a201cc269007300e461b426984d209c61378c2084d309a4138c267182109a6132826984e23002011c13f0045099609f826584d22fba09fc13f04cb0a245ed413f84ca04fe14a813f84aa04fe5e2813f978e04fe5dd813f977a04fe5d6813f973204fe5c9813f95ee2e52011c023027f09a409fc271027f00e409fc26f027f) (ReplayFast.packedGroup 6 0x22f456b465f91822b5a32ec88515a908ae00389b6815b08ac05642d185a22b3a16bc2d7159d196e3908ac689bb137456e44db89b62b72167c2cf159d0b5616a8ace8cb31c7456346518e462b1a326c71b158d191e38f8ac68c8b1a0c562463f8cfe2b122a8c5511581153e2a78ac082ab055456243758f462b220abc157158905660ac8ac4865f0cbc56b423b84760dd2199c33315ad054e0a98ac4805b00b456045b9845616e2318c88315a918be43e8ad48c5b220456a462b90f62b52314c2030c5307fc314c1cd0c530714314c0ef0431189e56786278d5620d2310c34f0931187645b8ad68c37274c30dc9cf0439186606d861981d6085230bc23b1211185656e8613897213622b8cac70ae30e0c39044bb897615c22cbc67f0b2f11c42cbc1990b2f075c2cb4237959208de2ed82c0843708dc10d46118746183e1a783e884ab09545e0458b8b16358a303c58b1ac917de2c58d668be736ec6df45f19b7637022f7cdbb1b7917ae6f18de68bd3378c6f4429b853637da2f1c29b1bf1177e2c58d688ba7162c6b545cd9b76370a2e5cdbb1b8917266dd8dc68b8f378c6f545c59bc637b22e1cde31bdd170614d8dfa8b7f0a6c6fe45898b123b1a2dec5891d91161e2c38eec8b77161c77745858b0a3c522c1c5831e4916062c08f2c8b6f162c6b645b5853637fa2bfc57f1ed900e601c8cea8aeb15d47aa453b8a763d72011c0231a050de61bc8ac6897712ec56e4077839601de03b84ea8b67131413c45b18dc616c636e85b1958216c604281ac89b3136456e45af8dce16be37185af816610122d6c4d515b916ae3bb871a8b47253427845a18ae616862b28ae28b332b1c2ccc71d0b331efc31d459592be16520fec08b03fb023433f416f83fa05be0b7821c8b2f058410b459593ee2a322c8c9f715ad16360c583e88aa71b8c2a9c6dd0aa71b9c2a9cac10aa70214100454d94521e8a28ccac90a331eb428cc4070a331b7428cc1ad1581118e3be87ac86c32b7c27242bf857e2b22191cac906471dfc2a9430589fe0c1656e830588561352152c463054b146455542a38ef61eb214fc649053f194c10b42958a9a2b02144c2a3051320545654271958209c6016827195de00ca12bcabb06c104e631981398c6a04e62ee84f0811f095c6304023804600e609c8039958e00e601c808f84ca023e153808f84de023e133808f827e023e0478271851209c612a8271978209c65de8271977615ea01cc271007309a401cc039052b331414ac2a518c109c601c8271998e09c61988271998a09c614f8c9884af095c138c02904e30c74631425784ae09c612a8271978209c61448271811e09c609f827184ce09c61378271854e09c60148c4284ab0a5412ac25504e30c0c138cb8304e32e04138c30504e32e4c138caf1172900e6138803980720c8e18f832398e60c8e638832386461636645858d964632322c5cd5f0b1708946b0429b8b160a6e567829b9be60a6e14d8df08b1737cc2c5c4931be11626760858984763b0a2c3c5870b132b142c4cee90b130eac77345879dd2161e4b18ee68b0b3c3c2c2c0071e21160e7908583885a3c7a2c0cf270b030024794457f9ed215fe2348f668aeb3d3c2bac3cd1ea114ee7ab853b9eb214ee29d857188c62b7a29dc53b15b9159e1d4856787562a122b0c3e706dd157e2b7855f8dc61c6a2aece290abb210c715455b9c86156e722855b90c6156e42b8ae28ab3037c2acc0e515c1155e36e871a8aab03142aac0cf099902c656580b18162155605782488aa717443d4444188820dea2a5c7cb159515262b78ac08a87121c2a1c4910405150600282168a7f06c410b453d8f0214f61178aca8a773d5c29dc4bb1eb114d60d4853583560f9a299c6dd0f5914b63d68ac88a533de47bd452792be2a12260c77b0981149617f8ae08a3b30f428ec60b187d145e24e851781fa1262286ccef0a1b1bf467844cf899e081a216c42d15b9142e57c81548a072b5c281c8bb0a072dd445c44fd872e13f61d0821489f7152456044f9861a13e657a831289ef0a2404744f595522b7a279ce2909e7213471544f18bf213c6304821689d70804275cb3704110eb65558ade844b08941d6c3ad159d124e157849289cf1a8c56244e3893a138e24c84e3821a138e07e821889a32b5c268c32f09a32bf419944cf95f6080a266c3bd099b0f0410a440b8dc6102a265c085099706a40ff437b88560dee1bd8ad489931ad4264c3a902ad131608e84c5824e0852260cacb09831fe43e644bd8972135a258cacf09631ad441a44af845e1eb2256c889095b224c57144a9959e12a6351883485731a8c15cc3a908610aa615482b9857212a6567849390122b2a247cacf091f0a84168448b924a122e494821688f70e4c23dc3bd07e111e60998479826e085223bc7ff1069118e2318477946a2b2a23acac508eb021c0a9425195960946117825086570cac56b4473857e2b220ddc1bb043111c63448ac482a31a8c0a8cac502a302140a8c3a902a111ae062846b819e0852234ca4508d313c456f44678d560fba230c46108cf2bd401a4463898a2b72230cac108c3018c230c067005d056e0ad8ac488bf2b2c22fc22f049f093c5654457900e115e5658457845e093a22ac4d908ab2d5c26b444789ae2b72220c6dd158d10fe3bb8ac6887b2b5c21ec2e90655))) (q (q (ReplayFast.packedGroup 6 0x109410c46b79de21ade3528ef28d633ce4358c4191e6d1abe35186af958a1abe1d486af95ba1abe05786af8d6a1abe1c886af88361abe1bd867a8d5b022c356c08d0d5b0214356441188222b02356c4fb0d5b210456b46a7958a1a9e1c88374882315ac20846a592fa1a9228ac2150a2b0f0c1f740af88a202be35180af8d6a02be35980af958e02be56280af875202be37180af958202be0a880af80de02be05f80af8b7a02be1f780af815e14562d88515958a14561d4851587d2145624884468a170fbc285c51509b90ade17283f280df1a8c037cac500df0ea4037c6b500df142c15b406980de0fba032c06900cb019412446a592f2085a350c03b0d43003c570469f9cee1a7e4488e748d23395c348ce530d231a3c348ce6d0d2339a4348ce830d2339fc348c5f30d2317c4348ceb30d233ac4348c6910d3f181c34fcf03068d0d864038360837b06f410c469b81161a6e3a882008d2f0d3c1f446958ea207fa2e5c35707d1070e30e81c38cc2070e0cc81c38386085a2dec0c70b7b034c10a45b7898613622dac4cd07dd162e2cd8ae28b0338bc72442679c5e393a121c267048515d62e582428483172c120453b9b1a16f218dcd8d06350c1e1838d7489ef342c69143399a1634a2194cce319e90a9e6718cfa84df09bc153426784ce0c262db83098b6a0c262c5830986120ca62c083298aea095629d825589ee095612a8338856f1a8c15b425584ca0ca209fc255027d15fe12a857e811f0954047469384aa1a52133c25504cd16de12a85b68b6b09542da458b84aa162a184c2550611160612a85808aeb09542ba453b84aa14ea27bc25509ed0ce612a83388653095419443fd84aa0ff21ffc25507fd099612a82648b530954349431d84aa0c722a3c9830a8d151650d85a887ab286c2a243bb94b21e52134c3d50775023e04782688d2b023c63d4693811e1a5218ec31d0d2515fe18e857e87fb0ff463b43ff87fe31da09fc13f18ed1a561fe8c7c8d270ffc63e457f827e31f2132c13f04c90d4e2bf8f72849b3cf4126434786a63cd21a2c34706891a461a38efa853b3a2414e45f79d1217da347ce870bed1a3672d8e708d13396473846879cb639ca005c00b1c8117be0058e3e8b9317bc71f43438b920d0a2efc5c90bbd171e2e385de8b1336146ce44c99b0a367a092cd3302490cc669a85888047008c68d431f863e0cc2134c26909910ff61fe8c5c827f04fc62e43ff827e0ffa342cf771ef50c0e5c983028d072e5418143d1972a0f421a2c3451df9181e1a28ef6827f04fc621408f827e023a1fec13f07f915fe7b1857e849b3d1412643539e0e0d4a1a3ceb9068d0a7674e829c8bef3a6c14e43599d320d622f9ce9706b10d5674a83548be33a4c1aa400b9c32002a2f7ce170015091e70a82468bd7384c12342459c2209122f4ce0f0489090e70682428bc7382c12142419c0e09021a1cde10685177e6ef8342867f377419f45d39bb60cfa19bcdd9066d17366eb8336864f3754193429b9ba60c9a133c2670535172e6e7829a84cf099c6e845c99b7217222e3cdb70b9117166da85ca8b8736cc2e545c19b6217322dfcdaf0b9916f66d685f08b7736ac2f845b78b6e17ca18dcda70be5099e133831a8b6f36a4133c2671b1516d66c7826784ce35ca2c5c2671aed04966a581248b13353409243179a920c5a2c3cd47062d0c466a283108b0b350c188430f9a820c3a2c1cd3f061d0c262c18308860f34ec184426784ce0c1a2c1cd3d04cf099c69045819a4a099e1338d088aeb3434133c26719e514ee67b826784ce338227bc26719c90cf6660833c867732fc19d433989ee0ce2153ccbb0671099e13382a689ef099c65e433199360cc2264cc9906610cb664b832c88033254196432988020ca2137cc910651099e133826e8803324c133c26718e909961338c78811f0994047431d863a023a133c26718b50ffe62f826784ce31021fec2671889095612a84f686bf3dfc1af43f99f020d7a181cb8106050f465c18302849b14ec126c24d0ae90d4e2c083538b060d4e1fe83539e1a16121a3c3470b750d161a28586868f0d1c1fc4345868a0f421a3c3471db50d161a28ed8868f0d1c2004345868a0ffa1a3cebf0b790d1675e85888687170c2da433f8b8a16fa19bc5c70b810c9e2f485e2853717ac14d431b9b4a17ba092c1250b6d0c5e1a985d286230d1c2ef430f868a17da184c3430c0d0c1e2c583079a720cfa153ccb9066d09be6478326827f04fc153426784ce0c6a09fc13f04dd099e1838316827f04fc133430786220c1e5fd8307861e0c1e5df830886070c1c181c303172d054635a815085731ad415c42b789922b120c8c191056d16be36e85ae8963176c564447788ee2b3a205c40b1591115e0c084b0882f124c22b4407880e2b221e3c417159d001e00383c6879f0f3c56745a78116169a26ac4d515b90a9652282a488ab115456e4031806200d21dbc3b715bd01ce1148072834f08e40d3424984922b2a297c52f15bd1a0641a8ace8cff20e4567430d861a2b5233dc4d515b919e65508ade8cef1a14562403380662b02017c02f158119d63d38ac88ce71f3c56546718f9a2b2a337c7c9159519ae3d58ac88cd31ea456446658d022b12002c0051285198e45c8ad6846721fc56a416d846605b2298c53115bd14de29b8ade8cc3) (ReplayFast.packedGroup 6 0x1d9e4c983e88ecb1fe43b2c7ff0ecb2b2c3b2c4b915bd112e2258765884a12623b1c5d915891d26492874992521d260a5874983ae1d26245874983da2a12348c63f0d23075c238457f885e15fe101857f80f21caa084c38f093102460488108889f113c310457b8eda2b1a190c3bd07dd0c263a483099daa1a4212ac57b04ab0c8418441258af6049619082548047008c092433180460cc209fc321027d0ffe190857e87fb0c841fe433d86420ffa132c32104c90c76190831c854f15ec153408f811e0cf2349c3210d25090e2bd82438642090a1a2ced506890ca62bd8328868f1d241a346079daa181a3b0c57b19cd16462bd8ce8807300e46804495874a12562c883aa89131254244c48903591d7e1c1875f85262b2a1d5c3ab0ebf0ea454041d78296075e0eb82168ebb2b243aec77b080d1cae395849880af015c563438185520e0656f8381900e0e0656583808eb710ac2d6472f95aa1cbe420872e8eb3176c3344753958a1d4e14f86768e9f235c3a7c8db09311d3656b874d869e0caa3a5c88f0e97221c571410982220422361c6dd03591a9e108866285cf1764173c5690c65070617381c190862b520dec1c10379185e73b8617912a39d21b6cadf06db14bc1b6c53106db03fc1b6c4e1043100f6017803d85e200f601e8ae0856f109c15b431f8ad20db204dc83d0c2d0086010809b81362b8214bc6c30d4d008e01c80239a0a008a047c321011f023c14bcc8d052f322c14bc297063d1c1e74587078e0e3a323a4cf310e930e3c7974039807215ee66e857b881a337a190cbbd06432eec190c57b158d0c7e349831e85c30b84190c32115a91d162bc86328e8730f43a1c0f3187d1d06714874185ce38aa2d4c10f043115ae56a856b8af615ae2b4856b8ad616a616f8ac08ac3158456f431d863a16a601485a88e03145c380c70109391cfe1d2860e8e7b10ac39dc35709311ce624e87399686127a39bc42b0e411cd62158ad48e6713c431b473182020b0a144c2a905111cbe2b7862a8e5b1e1433446e989361ba624e86e9883e1ba2381cac70e071c0c32d472b8a2e1cae24e872b884a1c02394cac50e531674394c5e70c7d1c9e0cd872783420a7a1b4c77b06d11c8e25a844687eb0fd456746c5845a1b12390c34d0e43114c24c440f8856103a38fc71f158d036606c82148e3f1b742b844199d5a10661ae8eaa85571064155471d945215c2385c95f0e171c2c56b471b839a09ea38cc1df1a6d1c5672287159682390a389ce290e270bb47154711959e1c4615082d48e1f3994387ceb10e1f3a042f8465598e6195632a8c7087b333c41ecc6ef19dd080610083d987b21c3e0e282188e170d2c384c6f30e13255c1f447079cee1c1e5a28e74864338a4190c8491c550c6673b83199cea0c66190831986322b82261c4c3049d1c166788705856a33ba17ece4505fb0bf4721467d811619f6379867c8ae32b1c2b8c5710e0b0e0c381cb650ca119f633e84308e03044410c46ff8ca21bfe5b686468dfb28fc36546fb8dca1bee36a821c8def022c31f46ed8cae1bb2379c9630de72584379cac50de70e9456b46ef856a1bbe00481ba8dd71bac56046ed88f21bb63258083847a085a03dc07b0107020c57046e988860862373c47904f11b864af86df869e2b5a144c28915bd1b4e38386d28db3053c36cc1a1042d0a560f182948daf3bc436bcef30daf0efc36bc3c304291b4e382821c8da3257c56b46cf959e1b3e0c586c88d9b179c56046cb95be0a62364cacf0d93088c16746c78cae1b1e32582168d8b071413d46c388a62b5a360c6c1159d193e321864f8c9e2b8a170ce2905c30b8471541cf9a3e073e0e78d1c8d83088c16b46bf85be1afe044802c8d7b2b2435ec77d0d7b1b54335439187221af62ed8ac48d77088c16c440d881a2b22357c5690d5f15e4357cac10d5f1a9c56a44f989f22b52353cad70d4f0d341c44695958a1a562ce868b8bb218fa2ffcad70bff252c2ffc5a50bff1a2c2ffc1e70a0517d656f85f5855214ba20bc45f082f105c2dac2a915bd0a9608082a5854a16d620c82188ad72b542b5c34d06150b3616683628ac7176c2b1c5e10ac702cc56245519ade154629e8d708a4b39dc292ce750a4b0e1c292c8910a4b17d4292c5ff042d145679c851585563cda1c3ce77070f39d41c3c437070f222c571412b958204ae2b1812b8c7604ae095815085f30be429240f992de0e1a079c0f901e703cc10a41bb836606ea20cc23908310e2656b838981120e22094cc73025304a463844379cee10de44b8e7486033914180c3011c850e2621b8ad680df01bc564429582960e220a8cac102a30a540a8cb5f0aa1024e0498108817f022c34a40af95aa02be2b580af908218aa037c45100df1abc037c81d00df20a4037c6b300df2b74037c0af00df1a8c037cac500df0ea4037c6b500df11a4037c39100df106c037c6a700df2b04037c06f017f054405fc0d3017f031c05fc0bf0a2b14542dac5b50d770e9c35dc4bb09b11a9e35786a795ba1a9e05786a78d6a1a9e35986a78d461a9e56286a787521a9e1c886a788361a9e11286a78b961a9e56a86a78ad61a9e35686a787d21a9e1ae86a7869e1a9e56b86a790821a9e35d86a78e9a1a9e3a786a78c3a1a9e53e86a68d7707fc35dc2030d7701e435dc1170d77135435cc41f0d73)) (q (ReplayFast.packedGroup 6 0x33f419dcad50677397419dc24d0677344c19dc55d0677106419dc5790677156c19dcd2b067738ec19dc6890677395419dc585067739b419dcd7d067717dc19dcd95067716fc19dc5cd067717a419dc62d067738dc19dc7610677394419dc33b0a4b39a4292c4010a4b3a14292c6930a4b17cc292cc710a4b0d14292c6570a4b3ac4292c2170a4b122c292c5f10a4b18f4292ce7f0a4b1814292462d9e8218b67b7862d8d6e18b62a8862d9d1618b656b862d8aba18b6115862d883218b671b862d87b218b672b862d99f218b6343862d9a1e18b6693862d8b0618b66bc862d9b2218b62dd862d853618b62f1862d9c6618b6729862d9cde18b62fb862d8e1e18b610b862d95ba18b67af862d8e7a18b61a9862d9cba18b6316824c8e1f1064387c7930e1f3934387ce6b0e1f3a14387c5f30e1f3d04387cadd0e1f3d7c387c73d0e1f0d4c387ce5d0e1f1c3c126447784fe11de315847788ee2b7a316c69f061118ae13f862b8fe218ae3f0828683732b2c0dcc7f90371067e316819f833e18aa1b4c36915951f8656787e195921f860f487e183e61f8620687e195ae1f864af87e18fde1f8656a87e18fc61f863f087fb958e1fee20987fb84561fee0d587fb83521fee29a87fb84321fee56e87fb80121fee27687fb8ff61ff625c87fd8b021ff63fa87fd95661ff654387fd953a1a023fdcac70ff72b2c3fdc3830ff7191c2bc47f5879a13623f9c5db0fe7122c3a247f1959e1fc655d87f187622b1a3f7c1e90fdf07cc3f7c73d15b91606156858088ef2b3c23bcab308ed104e56084138bce104e2b784128fc311943f0c49f0fc3107c56e46278a62189e59c85368347068c313cabd0c4f2b3c13f41b98ef606e20d1cac70347068c313c3b104fd068e0d1862795ae189a3d6c4ed0431189e31387ad95aa1eb64aa87ad91aa1eb64d1892a8c4f07a4313c1f30c4f1cf456e443591aa10d621a89a283472b5c0d1c0f90347068c313cad50c4f2b1c313cadf0c4f189c3d6c9550f5b07a43d6c1f30f5b1eb43f0cac10fc314d439c47ad95921eb63f682848c4f2ae4313c27f07631fbc56741a38762068e07c81a395be068e56b81a392aa068e56481a383d2068e0f981a38346189e14686278522189e3f88627959e189e3f686279582189e0d586278352189e29a8627893e189e1b686278552189e55e868083472b5c0d1cac9034710340d1c1a30c4f2b04313c5e70c4f104c313c56f158d068e07c81a395be068e3f081a395ae068e0f481a383e6068e20681a38356068e0d481a38a6a068e4c581a2845727f4115c83f0455076672881d99c9a076673481d99cca0766742835483472b1c0d1c627034723540d1c3b1034703e40d1c7390347127c0d1c1d90347085c0d1c4350347068c3d6c62f0af1076656381d995be07664aa81d983b21eb654287ad93de1eb64fe87ad95ba1eb620f87ad84321eb63d687f389721fce56587f387061fce32385788f5b2b7c3d6c53709d90ec64b583b08c4f03e4313cadf0c4f27dc313cab90c4f1eb4313c4690c4f0764313c2170c4f25cc313c5310c4f0aa4313c2990c4d1fc614687f1959e1fc655f87f1958e1fbe3bb83628fdb179c3f5c59f0c7d1f8656b87e18fc21f8e21687e395921f8e0f487e383e61f8e20687e3893e1f8e29a87e3958e1f8e56087e396ca1f8e2f384128fc3275456347df95921f7e2ea87df8a5a1f7e0b087df850a10a22aec2e10abb157456b47dd8d461f762ed863e8fb701ec10242bb871e0aea3e9cadf0fa70aa41b547d1959e1f4640386808f9f022410246eb95921bae06a86eb81921bae37583748b0312e41b74417882e19a20acc15915890d6672e83598e2a16021aace8106ab0d641aac3550f891f361e28ae08f971e243e5c4fd07d11f261e4816c8f8f08cc3e3cb750c5d1f163ca87c588321f1675883448f5f28043adc94915091a961ac86a5868a1a9675883558be20d561aa86a58e0e39ea26fc4b909bd0f0e1ab83ea82b305641e1cb2108610dde5248376877f2ccc3ab40038786000e1df80038d4a000e00182148d2b2b1434ac6a30d2919ce1ab83e8868f0d1c56e46718eb62b720dcc671037306e433947ad92ae2a123d5c3cd09b51ea61a687a9885612823d3cc730f4f31c423c47a598e61e9609b8c708f470cec3b04723883e1c8a387c70f06890bb61768ac08c0f372c3f341af835e08621a3c42b088d0d167598345868a0d1e30383468e271c4c722479b8af21e6e56a879b885615aa3c7c5dd042d1e0e0268783801e00ca1f6c3ed0f071e2437c42d187d60b4629582d08e27218472143ed87260fb61de83ec8df3085437cc39d07d10b8638982e185c22b021a3cf03068d1b4e67886d38da633ba31bc2810f1d0dde5648377843a0dde1bb86378f0619aa199c4d106670cbc199c3330c6f022c31bc4fb0c6f212456045fd8c6a17f65b4863682cb17f40b2c1650c751bd637a86f98df21e6e25683828f2b3d043cac19d049908ae4e9822b945208aa3c9ce450f272174721479195961e463bd86728bf706a42fdc1c5041503ce2fd80f28f1f0a4c16c478d810a1e36560878d8dc61ab23c5c0d50f17176c3c5c3910f17158c2a0c54102b51e261e083ea8f0318245654779899a0faa324c6490ef3194c245476f8706191a3b4c3a5086115061d084c481e71834079c54101e5) (ReplayFast.packedGroup 6 0x2a14404c08510132b74404c4311013056c404c3a11013020c3f845f3868a17ce4fb85f3957617ce2f98809830620261d88ac68be717cc404c6f3072117ce55d85f38bc217ce56085f38bb617ce2f285f38ba217ce06a85f3950a17ce04285f395ba17ce2f9880983062026218880982b620261d0880981061fc656f87f1823a20223f0c4cd100117ce55d85f387622b1a041ca410107020c26245418a8210c22abc4a709890d16567834583020b5209dc557158d01fe03c807f80fe09ea05ec13b017b02f41a2c82500690c263f883099cae0c2672983099cde0c2674183098be60c2614e8309868a0c2618487e19d621f8632b87e0858712e416145ab8b562b1a418ce4d104f3994352c7f10d491d9e1ae87678de61d9a352ce810d49157628e855d8e862b2a198c0390663073c1984039811e00e668280388aa3143468344f38aa22b22170c55d05c32b54170c2e109e713cc56b43319a5e0cc23e4c4530f9306043e4cacf0f931f243e7cabb0f9f1ddc0c247c9869e1f2656e87c9850a1f2604687c9874a1f263a587c9844a1f263e487cf883e1f3e21287cf86f61f3e20682008f9312843e4c3f10f93147c223435183020d4656783518eda06121a0c34106a30d44570474183fe1d06101874180f21c02347c40d0d1f1f3c347c0890d1f2cc40d6408f811e17c665b85f1830632d2180c7f10603397c180ce57060339b4180cad506032b24180c55106033624180c68f06030c24180ce3306033a0c180c5e3060317cc180c29b06030d14180c5bb06033ac4180cd91060317c4180cd79060339fc180c583060339a4180cd2706033944180cd1f06033474180c3010f9113ce27987418e822b02412c0670429208e56488238ef617b235fc6bf158110be044842e903b207456443559cd20d5672683559d0a0d567328355853a0d5240ec5db06e91c263ca83528dbf257c36fc6df0e11206e25a85608e67061c399c1930e651f16044874a88c72b24231c6d508c51d2e229874b869e15fa209cac108271b8c20940058e960012147c28f0f8b06043e2c3a907210076341801d803a0f4238ac7f10e2b203438ace830e2b17cc38ac5f70e2b394c38ac19d0e2b3d0438ac24d0e2b1f1438ac3090e2b17c438ace5d0e2b39fc38ac715103739347354815851620560c08815874a0e423b7c76f158d204e2628811896e13723b7c61b0edd203e0e78d26901b395c406ce6d101b39bc406ce5d101b1c54728480b9b2a16fa399c48b0e651a5e1d286969013049c404c4cd10130854400c4b706d51b2e52086ca8ffb0f3426e4771958e1dc64ea87718ee21ff636e83788bf317e424547fb9082070a08fc32f023f047c10242ed90920bb235dcac50d77257c35d47f19d5a1fc61ae8eaa8fdf2b3c3f7c7650cfd1fb639e8ad4841f2a04107c20f150d1f8e54387e396ee2a223f0ce4d0fc317c43f0ce6b1cfd1f7e216867a8fbb2af454047d3959e1f4e11182ce8f93072410c44e195be138607184e189c215823e3cacb0f8f0b0c3e3c1bb0cb51e0e01a878395ea00ba3b1c51f09411d861ab876187520fa2166c183059b0894166475990761d663408759844a0b62157c3c107dd0aa615782a985521d665658759902a2b7a1c0c6f307030e941c0c3a907030ecc56b42c7858e0e06112838187020b4a2dac2c70b6b08942dac3630b6b19fc2dacb730b690b260c182c9859219fa398c1830e630b2434041b581221cc20d7c1b5035d1c3e045870f811a1c3e3b1863e8dff1f1c56a409b8bca026a374c1190dd305c43e446bb8b4a18fa2c9c6a31075162e2c9858a885f088c217465d879a0dd2318c6310cbb2d9432e46b5929a1d4a305c60b15950536045814c8d372af41b1414d92c605360a6863e8caf397c32bc7151cb916de2db8adc8c5b213456042138426140a02bc0570c991646562859192c61d4a01cc0391a2d023e047859083071ad40c1c183159d0a9622586e8821b0434152406980d601a22cbc597158916062c08ade8c571fb456246138fba2b1215dcb7b057518163c18ac08bdb1d64564456b8af215aa292c28d0d75069614481a484571b9411544fb881a1a6a05fc40d017d12b629e827a88ef12b432f44198dfe2b1a1fccac107f3167c27d435993ee2a02005c00b06b32b241acc5ed06b310341acca2b06e9002e206800b95ae002e00583598fbe0d6613f8359959e1a8a19dce650677399c19dc3591cbd07d625d81f5885a13720f9c535093907a629a849e83c31ffc3e941a38c262b72005c27f0017002c0d1cacf0d45008e25c87f480172b24005c55100173624005c1f5001734dc005c1e100173474005c02300171624005c1e9001707cc005c40d00173a2c005cad7001732dc005c08f00171644005c0390017068c005ceff001718ac005cadf00171adc005c27f00172b3c005ce01001711dc005cdcb00170a1c005c28500173dbc005cc8b0017257c005cab300171fb4005c3f900172b04005c685001706ac005c1a900172b1c005cd0500170ec4005cd1700171a04005c36300173d04005cd2f0017201c005c80b00172034005c77500171454005c58700172b2c005cda300173604005c5c700173664005c5c30017174c005c5eb0017002c19dc5db06771f7419dc42906770dd419dc593067728a419dcadd06773d7c19dc3d906771cf419dc3530677)))) (q (q (q (ReplayFast.packedGroup 6 0x211629a8845830a211635c88458936206e25a880787ba14ba2f8c5f1100f098c403c203100f13ac403c445100f1134403c1a9100f14d4403c185100f1ae4403c49b100f12d4403c3dd0a6d1fb606a87ed8bb61fb62f087ed95821fb604287ed82a61fb608e87ed8f161fb61c887ed8f961fb625b87ed87821fb637987ed95061fb623487ed8be21fb629b87ed84c61fb623f82028d8b0214362c38f0d8b1b2c362c41f0c51006e124801b803600d221ac49b086b0f7429843ab886a0eae3f183ab88d20eae56783ab8bc20eae56083ab8bb60eae06a83ab810a0eae0a983ab823a0eae1d586c5858e1b1616686c58be60e421d5c5e107572b041d5c08507570eac362c41f0d8b1094362cac70d8b0614362c3810f890eae2f083ab95820eae04283ab886a0eae3f183ab88d20eae07c83ab84ae0eae56783ab8d960eae1d586c587221b1622b86c589261b162f886c58f8a2b1a2f8c6c50be311342f846c5830a1b1606e881a8a2b12e428ac4d50a2b1b1428ac4ab0ac110d63f1843581f210d62e884358bca10d654e8435948210d622b8435842e10d611e878a81f32b7407cc0f9086b0f3421ac7a1086b10d428ac2250a2b0dec26a443581f2056e3d0815b879a10d20a9c15302b510d656784358bc210d65608435810a10d626a8435883e10d6212843586f610d62bd818586e206163448185835213aa0a9cb2902a504061e6810184ae04062f08101958204061c7810194020406267810189960406042810183fe04060d58101839a04061b881018d72040624f81018202137207ccacf01f32b7c07ccab301f3179407cc5d101f31f8c07cca4101f3085c07cc23d01f303e40c2c2cd0f1503e62ed80f9991a03e656f80f9959e03e655980f98fc603e652180f9825203e634980f9880203e627980f98bca03e62e880f9948203e610b80f99b9603e651f80f988d203e635b80f984ae03e61af80f98d0a03e670080f99ede03e62f080f9958203e607c81859dfe061621a81858756061628a81858fda06160c28807883e201e2128807958e201e2b188078f8a201e36286888fdb2b3c3f6cab30fdb2b2c3f6c8070fdb115c1c847c58bb61f1606a87c58ac61f161a88430830b095c0c2c5d1030b17940c2cacf030b2b7c0c2cab3030b1f8c0c2c0f9030b17840c2cac1030b3dbc0c2ce01030b0d7c0c2c685030b1adc0c2ca3f030b290c0c2cdcb030b29040c2c217030b176c0c2cc8d030b04a40c2c693030b10040c2c4f3030b3bfc0c2c435030b0eac0c2c515030b08f40c2c469030b03540c2c085030b1b140c2c391030b054c0c2c1850f8b13143e2c7c50fdb1db456347c5810a1f1626a87c589561f1634487c5897e111a344c3710d130864344c4450405145656f8515959e145655985158926145622b8390886b023c21acf41086b0e3c21ac9fd086b280421ac73d086b133c21ac4cb086b34dc21ac7c5086b2b5421ace5d086b073421ac085086b073c21ace8b086b1e4c21ac6b9086b07fc21ac039086b127c21ac1ab086b161c21ac091086b2b1c21acd05086b362421ac515086b0dc421ac833086b33bc21acd13086b0cc421ac23f086b366421accf9086b34ac21ac21d086b177c21acd0f086b161421ac6bd086b162421acd27086b20d421acda3086b1a2421ac583086b365421ac5c3086b20f421ac5bf086b174c21acf5f086b364421ac5cd086b17ac21ac353086b16ec21ac5e9086b209421ac24d086b0a6c21ac827086b178c21ac80d086b394421ac839086b17dc40440f9956603e63f180f9948203e64a980f98d6603e607c84358fba10d621a87ed871e1fb241fc83906111e8e19c87a38b061e8e41e87a39b221e8e2dd87a3866e1e8e2f487a3904e1e8e18487a390721e8e2f1879f864e1e7e18d879f839e1e0e27b83068e4b1e0c56046cb871e1b2e50086cb893e1b2e29a86cb810a07fa2f8c1ab03fd17be24f85ef883e2b722a5ca4b0a9725245414257850a095a180c3830e49095e2a5825784ae0c0618085ef95be0a62180c54b060327dc180c1810603095c180c29306030e44180cacb06032abc180c28906031794180c5d106031254180c56706031e7c180c6cb0603085c180c4f10601152e12b854b959e152e249854b9576152e21f82d2860328cc2a542e185c20c0219dc2e1067513ce2f887a284ab13cc12ac5f104a904962f8812484df17c413745c985c217ba121c4f3048717c4121426785c2099a2c4c2e10b910c1e279830686630cc42c4c4f30b11132627984c98662132241ec4f31af120e61708e32807300e4697408f811e33fa41bc0391a6120d62798d7c906713cc6c0482785c238da412c2e11c750d160478cfc84af0d1412bcabb04af095c16a43458ac60d161a28825958e209606a88258bb620961d48825886220960c0882583060ec23f0c1810fc32b3c3f0c77303090d161a287e18bb61f8606a87e18fc220963798825886220960c18825830220961d88ac6901339a4404ce4d10133a1441347e188d21f864fb8a848be72b7c2f9c3a10be71f8427e4461958211860338460868b0d142f9cabb0be7158c2f9c5f310130ea4404c3451013176c404c0d5101310c4404c43f030917ce1a285f393ee17ce2f988098302202640488258de60e42404cabb10131784404cac11013176c404c5e510131744404c0d51013) (ReplayFast.packedGroup 6 0x2f400dc2250037008400dcacf00370eac00dcab300372af400dc0f90037095c00dc5e100372b0400dc5db0037035400dc0850037089c00dc21f00372cdc00dc15300372b1c00dc1230037060c00dc171003716d400dc67f00371fbc00dc7f900372b2c00dc379003710b400dc425003710ac00dc48300370dec00dcad500370dbc00dc52f0037103400dc553003715e400dc11700370f1400dc03f0037196400dc6b9003706ec00dcae100371a8400dc09700350de659b837995820de6042837987360de629a837986f213aa1cdc80709410de65608379810a0de60a98379807e0de60b8837996520de610f8379844e0de6242837988da0de601e837995c20de61f883798782007a091c0bd02472b3c091c3ab02472acc091cabd024703e421a40bd804202f656780bd875602f655980bd957a02f607c80bd8ba202f62f280bd84ae02f62f080bd8bb602f606a80bd8be202f650080bd8a9602f610b80bd8f0202f62b180bd82a602f656380bd830602f656780bd888202f656080bd8eda02f633f80bd8fde02f624980bd8ff202f62fa80bd8a6a02f62fa80bd88de02f62f980bd82e202f60bf80bd847a02f608d80bd817a2b8208dc1230237046c1bcc03b06f308541bcc515005d02f636e80bd82f602f659480bd830602f611e80bd940202f62a580bd85e202f600f80bd86d602f623480bd8af602f654180bd95aa02f624580bd8af202f611580bd86f202f642180bd8c6a02f64e780bd836202f61cd80bd8c6202f64528756803f137400fc0a9003f133400fc0bd003f007c03247818bca1e062e8878180421e062f8878194021e062a58781842e1e0611e878a8d8b1584362c4b5043117d6403849a8b43132c204457b870a15ee0fc873c83cb0a6c08cc5e3107103ee26780fb899603ee08b86b88043158c010c1e500432b3c010c1190043095c010c3ab0043008407dc0f901f7174407dc5e501f72acc07dc5e101f7176c07dc0d501f703ec0a945158152137207dc12101f72b3c07dc18301f716d407dc17101f705fc07dc17b01f7110407dca0101f72cdc07dc1eb01f7077c07dcac701f7154c07dc51501f711a407dca8301f7252407dc21701f708f407dc4c501f703ec2bdc4a10af70d5c2bdc3dd0af72b542bdc48b0af5145613d85158a7a19aa08ccacf02330eac08cc1e5023303e408ccab302332af421a4021844a008612b802181f200867b780218ba200862f28021959e00861af80219566008629480219ebe00861a980218f2a008655e80219dfe008670080218bb6008664680218bc20086560802181aa00860428021844e008610f8021966e00860a98021958e00866828021886a00860c180218f9200862da80218cfe008674580218042046620f8119884a04661bd811986e2154a010c17b0043060c010c085004334dc010c021023313b408cc26d023313ac08cc535023306a408cc1ab0233128408cc81b0431008662b80219b9600860e78021807200862c38021906600862648021825200863498021880200862798021811e008668980219a5600862c28021906a00866cd80218bbe00862c4802182320086090802187ee00863f880218a2a008656580219b42008628e80218a1a00864028021900600862e18021827e008667c80218ba6008613780219a1e00862f58021865200866938021904a008627b80218b0600861838021907a00866cb80219b2600862df80218b7600862e68021853600862f480218bc6008641380219072008672b80218d0e008618480219cee008673a8021886e008634f8021911600862d0802189e2008631a80218916008656a802186ae008617180218942008627c802180420c2a21ac0d5086b176c21ac5e1086b2b0421ac085086b054c21ac11d086b1e2c21ac7cb086b12dc21ac3c1086b121421ac52f04172cf429b41e58bb6079612b81e581f207962e881e58bca079656781e58756079655981e5957a07962f081e581aa07962f881e58ac607920f4c35d0c39079656781e5888207960a981e583d2079207dc46d01f711bc07dc51301f72b84078c4dd01e302a4178407f80fe03c61f380f181e203ee07d823a83d305ec0f4cb2903d3060c0f4ca0103d32b040f4c6c503d310d40f4c46903d309b40f4ca8303d325240f4c21703d307a4105c20b0beb07e42fac3850beb126c2facad50beb0f742fac48b0beb2b1c2bdcacf0af71db42bdc67f0af715e42bdc5f50af718d42bdc4b90f0107e628d81f988fe0fc20f4c1f903d110d60bf8435965210d608c8435824210d621a87f0888315ec2204435958210d621a87ed88da1fb623787ed88ca1fb629a87ed95c21fb617887ed85de1fb605487ed86e21fb626e87ed85b6082a362cacf0d8b124c362c67f0d8b1db456345f388da17ce1a4849a83cb054c0f2c11d03cb04640f2c12103cb28040f2cac103cb10c40f2c7cb03cb1cfc0f2c6f303cb13f40f2c35d03cb0d5c0f2c35b03cb0d240f2c3d703cb2a0c0f2c23d03cb12dc0f2cad503cb11a40f2c21703cb17cc0f2c53703cb0794362c2b10d8b197c362cae10d8b210c362c53505e117c656785f1875617c655985f1957a17c607c85f184ae17c62f085f1958217c62ed85f181aa17c604285f182a617c636285f18fda17c62f88845967a2116276884584da2116101884589d6211622688458352)) (q (ReplayFast.packedGroup 6 0x2b54090c1fb087103c600d80f181e22b5a08ecab307c903c656780f1888203c6229862080ff2b3c03fc5e100ff2b0403fc01b00ff2b5c03fc08700ff176c03fc0d500ff0e9403fc15900ff01fc078cab301e30d94078c2cd01e303c408ec285023b10fc3a540f186a22b1a03fc5e100ff2b0403fc01b00ff2b5c03fc08700ff035403fc5db00ff0e9403fc15900ff2b3c03fcadf00ff0a1403fc47500ff047403fc07f01e30b34078cabd01e30d3c078c3f101e31334078cb37087901fe560807f874a01fe56f807f810e01fe0ac807f830601fe567807f80fe03c63a580f1957603c61d88ac680ff2b0403fc3a500ff11d403fc11d00ff048403fc08700ff056403fc17100ff05fc03fcacf00ff132c03fc44100ff0d3c03fc62100ff126c03fc5f300ff11bc03fcac700ff2b8403fc76d00ff0ddc03fc3f100ff07e403fc2db00ff133403fc07f01e1132e55d87e0851f1c9456a40ef8b76079200dc01b01df0a3c07744c7844a0d8a1c8c0090d710db60d4836d838a13aa19dc5e3067720e419dce530339025e04b8248861f20f4187c30f0677073c27b426d8bd209b62f1826d904e09b641c826d9cae09b6729826d8d0e09b6737819c84cf05ec3b0401788da005e1a484a080232b04008c3d100231a0c008c011002f005c570419d84ce0676735819d86760676742826c803b007456040fd95aa03f640680fd9e8203f60ce80fd849a03f672980fd861203f61aa80fc84db0a74352425796e619fa07ec69f042d03d62158adc81df03d4077cacf01df03bc07ecadf01fb2acc07ec01b01fb095c07ec5e101fb2b0407ec3a901fb158c07ec08501fb0a4407ec45101fb0e4407ec2cd01fb18a407ec0fd0bdd03d656780f581de03d656f80f5956603d600d80f584ae03d62f080f5958203d62ed80f581aa03d61d480f586da03d626580f5810a03d622880f5872203d615c80f582a603d60bf80f582e203d616680f588ae03d63e880f5899e03d60ff80f5893e03d624c80f5892603d656580f5807e03d604c80f584d603d613680f5835603d61a480f5830a03d628880f5812203d656e80f595c203d62ab80f5898e03d607a824889972b3c265c01b09970ea4265c0ef09972b7c265cab309970db4265c7c5158d0db6148801a81df152c077c01b01df095c077cacf01df1784077cac101df176c077c0d501df0ea4077c08501df0a44077c45101df0e44077c2b901df054c077cac701df03bc1b6c22506db2b741b6c41f06db10941b6c37b06db154c1b840ef959e03be2b180ef852203be04280ef88a203be1d480ef83fe03be26780ef899603be077836d8a6a0db6380836d87ba0db61b684d395ba134e34084d381f6134e24984d38a22134e269853886db11441b6c29106db02141b6c1ff06db14d41b6c0ef06db132c1b6c4cf06db2acc1b6c36d04c5158e2208adc8a97006c2a5c2570a9717842a5c5db0a9703542a5c3a90a97152c2b1c2910ac70e442b1cadd0ac72b3c2b1cac10ac70a442b1c0850ac70ae42b1c1530ac711442b1c2910ac70ea42b1c4e50ac714442b1c4a50ac7129c2b1c5a10ac70b342b1c5b50ac72acc3f8454b8a96158e00d85638752158e56785638bb6158e06a8563958e158e3e285638eda158e2b1857b956615ee15c857b82a615ee33f857b892615ee56e857b875215ee272857b8fe215ee253857b88a214422a5c291003514563848528886b114c31043ab8b9a0e6e2f48826858b2b54162ce5d058b156c16243798d661a6a1aacad506ab39741aac79306a9006e00d828486ef2b3c1bbcabd079d0b16734883082b70f243e64123890a14c208dc9530fb904063f4866a81f30d3c22540bd8b0620f2041c5e90107178c041c827107d0086559802194861f8a00dcadd0037006c010c18100431784010cac100430084041c41f01071094041c22301070b3c041c441010702140c24021803600861118021803600860c08021859e008600d8021817a0086041802195be00861e68021830200862ed802181aa00862b18020810702f4041c01b01070604041c10101072acc041c5e101072b04041c5db01071794041c5d101070354041c08501070e44041c15301070e84041c0830acd02f605e80f995be03e600d80f9830203e614c82d8817b006c05ec181017b179405ec5d1017b2acc05ec7e3017b290405ec217017b08f43c5401b95ba006a033c46f043500860a98021886200861d088128037006c010c7a100430f34010c02100cf0894033c37b09a900860ad801a803f12d426e401b81f2006e2e8801b8bca006e12b801b959e006e2ed801b8bc2006e06a801b8756006e55e801b9566006e010801b817a006e112801b8036007e500801f8882007e2a5801f842e007e033801f8306007e2da801f8cfe007e3f7801f8ff2007e2b1801f847a007e0a9801f82e2007e0bf801f9652007e10f801f966e007e0f5801f8736007e08d801f890a007e236801f95c2007e178801f803e0fc2033c5e500cf1744033c02100cf006c033c0bd00cf176c033c5e100cf0354033c12300cf158c033ca0100cf152c033c21700cf08f4033c43100cf1bcc033c4fd00cf2a0c033c067058b0894162cb37058b07ac162c1df058b2b1c162c553058b1184162c2c506ef19341bbcad506ef273c1bbc9d306ed048e2ed812381aa048e2b181528037) (ReplayFast.packedGroup 6 0x13042f7cacb0bdf1c3429c43cf958e0f3e3e783ce892b1df424ac6db0a5912360ff848d889a13ca244c1a9091306ac10c43cf95760f3e56383cf8eee0f3e24483cf8d660f3e41d83cf89260f3e1e7848d850a123611182d8891317bc244c49509132b24244cac709131b8c244cac109130214244c28509131224246c61b0919125e245863c892b2b1c24ac777092b123424acadd092b0f3424ac37b09a91236564848d957612362f7848d850a123624a848d958e12363e7848d803612361ba848d86ce1236560848d810a12362468497835a125e24b83e8891b2b1c246cabb091b1254246c7cf091b12341f445b385a616ce21c85b3892616ce07585b28bdf17bc56e40eb81d62b2a2f7c5ef0d0b2b24342cac70d0b1b74342c01b06e90eee1dd88188a83049c2a0c0c30a8117be1e685ef8bde1a1656a8685885613522f7cac90bdf2b1c2f7c6dd0bdf15e42f743978d06049e1cb8127824e0552341c0850d0716f42a044c189822b2a31aca3f15bd158e2b383e8847b08f42b14631887218c6169863189261fc2313c6390c4f2d8c31d461b879a19ea2fbc6e30cb913f627e8aca83c31d940f045f592b2026a2a4c77b0cd10c8604283218a920c86564832181160c8604283218f1a0c861908ac08be31fe433f443b88762b1a00fc01f04310f6e55983da8bdf2b1c2f7c9d50b5517ae33d85eb81fe13622f4c84307e5179622286b883872b540e1cad7038721040e1c56f03871cbc0e1c19f038510de4f7843793fa1dba162cad5058b2034162c29d058b3974162ce53058b0c24162ce69058b10dc162ce850589178606885e088630ff4218451580de14421afc51506bd14a6294835e8bc71a141af45878936161e2c3849880cf087c033c1bf00cd178622283728ba3290c2e8c7ff074d168625085a1966e126a2c3c44d07cd000e1d0800287af1bcc1ebc3d70b0f2a2c2c3c4690a6d161669583168b0733e404745158a2a2b7a2bdc81115b915d6216867a84eb2cf413a420b95be082e1f3820b84160f822b1ca47042d02361a7808d811a158e229874089e70dc427544db879a136e21684da862f20dc18b4039807213ca2abc83709e5023e0478d14868b023c68942a7868a344a137c26f054d090e12188388a9715d441c4247848e2092122c245104d0c5e18b883289e7161c4194311862220d2196c58510690b5619684f283f31d6416a40e181c207e229cc2a3159114ae1e684d888c30654399409b9252026a0dac0c103690ed637983b4856f113415b406380c6118227ec62715bd13d615986e889d30f343ef44e189261cc2269c72315b90bce1e682f286b3257c1ac42fd95aa0bf672f82fd85fa2022265c4f10c7910fe6c8843f9a1e10fa261ce6d0987203472f416f94ca05be4f7816f82de13d223aca410eb50ff62f58824867b021c27b402987fa00a6014833c81d703ac261429d8bee0a7614e84758e0e3a0a1edc3db159d0b8e171830a887f349c05e443987b62b3a218c68d0f4507de1c781f783ee10c62b38430865f0cbc14d44018c2e0c220edc13f03b50f964f783e593fa08721bbcacf06ef1db416942b783560ada05ace8b016b02d41bb415384de054a1d2cad7074b3a341d2c31906110de620084f286ef39d4184435185360d46687832f8b760cae693832b817a3642194c4e90e3505e60c1817982f21a02190cad70643175c3fd41db84de076a180c0cd09c10b6e1cb83208427084c3ab4231810a0db20fdc61b060107e60bd81f9879207e606b81f989fa0fba090c1210481076e1208153865204863c1831a823b195409f408784de0ca200dc01b15b9019656b8065810e01961d284388037019400dc5e100372b0400dc01b023b2b5c08ec087023b176c08ec0d5023b0474090c28b00cb054c032c12100cb01940edcacf03b7124c0edc2d303b71ddc56341538242054e55d8ace824304840a9c06502a72b3c0a9c49302a7006c0a9cad702a71a040a9c73102a71acc0a9c3a502a70d3c1f441218036048656b8121959e048655e81219566048656f812180ca0486090815383061cfa090c45302430d3c090c3a502432b3c090c5b502431274090c52b07e104760c0876880cb019408ec01b023b205456b411395be044e272880081e3147c26e407f94822a1a032cacf00cb006c032cad700cb01fc032c0f100cb0894032c17f00cb0194089c7f9022719fc089c1830e7d019603f806581e201961128065823a019656f80659596019625c806581aa01962f080658bb6019600d8065958e019656b8065874a01965608065810e01961a7806588a601960908065865e019621e80658d5e01960fc8065885a019620f8065890601961bd80658cb20196297806586de019620680658dca01963778065899a0196089806580ca054e10c815382a6076e11881db8032076e0ed81a683f32b7c0fccacb03f312e4223417f86f22b3a08ec11d159d05c668f817183923472090cad702431164090c2eb065503c600d80f195ae03c656780f18bc203c60788121824205c655d8171958e05c63bb817186ee05c61b28171869e05c61d283e8823f2b5c08fc449023d048656b81219582048604381218e960a12078cacf01e31784078cac101e3006c078cad701e3021c078c5db01e30354078c0f102432aec090c77302430d94090c3a5024310c4090c7710243))) (q (q (ReplayFast.packedGroup 6 0x90404ec6d302a5019656480658036019662b80659a6e019601080659566019656f806587ee01967b780659ebe01961e7806586be01966c480658662019677f80658c3601961ba80658cd201961b38065881a01965608065810a019604e80659b9601960948065850a01960e780658d2601962758065807201960e680659b3201962ef80658196019611280658446019659b80659a0a019670080658b12019606980658a3a01962868065827e0196153806585aa0196695806599f2019619680659a1e01966ca80659a4e01962e28065817a01962e980659b2201961fe80658b8201962e680658736019672b80658d0e01960758065991a019635180658cfe01964018065900a01963d980658f6a019631380658c7601966d0806595aa01962b280658ae601962b5806580b201961ab806580ca06fe1c381bf9d1606fe18581bf85ca0b82075c03901d73664075c2a701d734ac075c32d01d73654075c5c501d7174c075c3fd01d70cc4075c5df01d71624075c12901d71a4c075c13f01d70b54075ccf901d7343c075cd2701d702f4075cd9101d71704075c5cd01d70e6c075ce5701d71a1c075c3f701d73bfc075c08701d713dc075c30701d714ec075c29b01d70464075ce5301d739bc075c19d01d70904075c31b01d73684075c4b9088d034e56f80d39596034e25c844681970d9c065cac101970214065cac90197006c065c37501971034065c285019713ac065c1bf019708c4065c07701972b7c065c435019717cc065c24d01971234065c58701972b5c065c9ef01970304065c4b501970d74065c35701970d6c065c20b01972b54065c3dd01970f24065c3bd01970f04065cae101971a0c065c5bd01970bc4065c95f0197210c065c0cb15050276564809d9566027656f809d8ef60276565809d8972111a010c09d004305ec010c73f00432b5c010c02101a70a04069c61b01a71f8c069c0d301d70e04075c67301d72b54075c22301d718dc075c2d901d72b2c075c6fd01d72b1c075cac901d71b74075c76d01d71af4075c22b01d715e40fd40d38502034e0bd80d38446034e16c80d38dfa034e56380d38446034e30d824c80430274010c17b00431cfc010cad700430084069c61b01a71f8c069c46901a7034c075ca0101d70ecc075cac701d72b24075c6dd01d70ddc075c76d01d71bac075c66b01d70a14075c49301d719f4075c3bf0959034e0698ac681c3038427a40d3813a034e0bd80d38e7e034e56b80d38042034e30d80d38fc6034e23480d381a603ae56f80eb84c603ae11280eb858e03ae1ed80eb81d60bbe560836681d72b24075c0eb05df19a400d40eb850a03ae0bd80eb959203ae29e80eb8b6603ae07582ef87be0bbe04f868284c70274131c17b04c71cfc131cad704c7186c131c7e304c7034c131cadf04c728fc126423b850a08ee564823b8daa08ee371823a84232b5c108c7e304232104108c56f04231dbc108c4370423083c108c21104c71d9c131c67d0cc1034e01080d3813a034e30d80d382f6034e39f80d395ae034a126c285049b2b24126c01b049b0dd4126c669049b05a4126c36704771b9411dc5b104772b0411dc21d0477113411dc085047708fc0c241279ebe0d7a069cac901a7006c069c37501a719a4069c16901a714f4069c40d01a70d9c069c6e501a708ec560409d80420276142809d9592027600d809d8c3602761ba809d8cd202760b4809d8a7a0276206809d98ae02766c4809d958e0276239809d86ce0276372809d95820276042809d84620276275809d839a0276131809d95ae02763f1809d88d2027604e80d38446034e24680d3847e034e10e80d3947e034e37e80d381a62b7a04ec263013b2b5c04ec7e3013b372c04ec331013b073c04ecd37013b00e404ecd99013b177c04ec085013b341404ecac7013b0a1404ec129013b1a4c04ecf6f013b3bfc04ec3cf013b3d0404ece01013b162404ec23b013b2b7c04ec5e3013b1ac404eca3f013b1c1404ec21d013b0a9c04ec23f013b34ac04ec48d013b0cb404ec225013b0b3404ecd95013b0b4c04ec3df013b10e404ec127013b171404eca9b013b323404ec365013b368c04ec5d3013b3bcc04ec379013b0274126c5bf049b0ff4126ccf9049b1574126c5cd049b343c126c13f049b0e6c126cd27049b021c126ce57049b02f4126c4f7049b1a1c126cd91049b0c1c126c5bb049b0c6c126c29b049b152c126c241049b394c126ce6f049b0674126c24d05df3d7c1a94263879e098e21a8263859a1cfa11dc3cf04770a1411dc085047713ac11dc1cd047708c411dc7e3047711a411dc23b04c7034c131c49304c71384131c2c704c7098c177c4a905df1234177c58705df1b2c177c15505df12d4177c46507ad034e0698278847728fc11dca9d0477087411dc2d3047708fc11dc2250919034e36280d38fe2034e17780d38742034e25580d381a608ea1a8c11906a333e41a84365850a0d96042839680432b1c010c3cf00430d94010c223004310d4010cad70043135c010cadf0043186c01044d78302135e111841c86cb2b241b2c01b06cb0f3c1b2c36509af089426bc43509af2b5c26bc4d70bdf12ec2f7c5ef0d0b12e4342cadf0d0b186c010436595920d9600d836586ca1a1616986858d2e1a163b2868595ae1a163d586858cd21a163eb87e28bdf) (ReplayFast.packedGroup 6 0xe1158003885a000e001808581960216565808581c202163f1808586ea021633580858d7a0216234808581aa021629e808584f602161088085858e02165608085810a0612070c41f01c31094070c07101c32b24070c42b01c32b54070c17b01c31cfc070cad701c308ac070c42d01c328ac070c0eb01c32b04070c41301c315bc070c84101c31934070c64701c30894070c38301c31bc4070c9ef01c30384080c0d50203175c080c1010257022c095c1c302571d9c095c6a7150904061b88101850a04060bd810189d6040610181018166040611e81f681d70a14075c42b01d72b54075c42501d7107c075cac901d70214075c23101d70614075c6b901d70894075c0090e39038620f80e1884a038603880e186e2038614280e19592038621580e195aa03860bd80e18e7e038656b80e18456038621680e18c9a03863c680e1886e03863b780e1844a03862a180e1816603861f480e18f12038631a8566819701c4065cac9019715e4065c64d01970894065c0cb01c30dd400d40cb82f6032e2bc80cb9592032e39f80cb95ae032e1e680cb8b6e032e05980cb8f1a006a059c285016705ec059cac901671504059c1850825000e0108003883e000e212800380e2000e5648003800a000e0bd80038e7e000e56b80038166000e00180cb9596032e15180cb9592006a059c1010fc501c61428071959201c620680718dc601c605984f280072b24001ca2b0007107c001c42500070dc4001c285000710ac001cad5000705ec001c73f00072b5c001c22b000710b4001c023000715e4001c7f500072b7c001c4bb00071d94001c5d10007000c038c35d00e31244038c54300e3121c038c08b00e31e34038c08500e316c4038cac100e3191c038c84100e3175c038c1c300e305bc2a7400387d2000e00183ea800b0084002c00500e32b5c038c45300e310ac038cad500e32b24038c57900e3006c038c78d00e31094038c41f00e30a14038c37100e318a4038c55300e308941bd400580420016215800595aa001656480058af2001600d80058f1a00162128005883e0016216800580e2001600280cb850a032e27980cb881a032e1bd80cb8a5a032e32380cb844a032e41480cb82d6032e29e80cb8d12032e0c280cb8c4e032e04080cb9582032e20880cb82a2032e09580cb829e032e3db80cb8b1e032e17a80cb85f6032e2a38798800b01c4002cac9000b0084002c42b000b2b54002c579000b006c002c78d000b1094002c41f000b0014065c3750197103406540059566001656f800595920016215800595aa001611580058af2001600d80058f1a00162128005883e0016216800594e2001652e8005850a00162798005881a00161bd80058a5a001632380058a72001611280058ed600163ba8005905200163c380058f0a00163f38005959600160c280058c52001631380058c6600162458005897200163778005855a0016095800588fa001612480058a5e0016300800587960012069c11900c901c60108071885601c656a8071959201c62bc8071803601c63c68071884a01c620f807180e2034e1ba80d3881a032e14284f280e33624038cd3700e30f3c038c02100e31094038cac900e310ac038cad500e3073c038c03900e33664038c33100e315e4038c01b00e31e34038cc5700e33414038ce5d00e3107c038c42d00e33dbc038ca2b00e33d7c038c0cb00e3372c038c12900e30a14038c5df00e31a4c038c4f300e31034038c37b00e314b4038c64700e30894038c76b00e31dd4038c16b00e314f4038c68900e30614038c74b00e318a4038c07101a70204069cac101a7104c069c41101a70544069ce8b01a70e3c069ccef01a70c0c069cc8d01a7163c069c16301a704bc069c2a701a700a4069c37901a70bd4069cd2b01a709bc069c08701a7151c069c32d01a7343c069c33901a713dc069c79901a73654069c0bd01a70c1c069c2fb01a71714069cd9101a714ec069c51d01a71184069c7b701a71ee4069c5d301a71704069c33701a70a6c069c21701a7189c069cda101a71724069c24701a70914069c24301a711d4069c69d01a71a3403240cb8042032e21580cb95aa032e56480cb8af2032e00d80cb8f1a032e21280cb883e032e14280cb86e2032e27980cb8a86032e20680cb86f6032e29680cb844a032e3f480cb8fb2032e31480cb88ae032e1c7856280ef16ec03bc53b00ef368c03bc30700ef143419e40659dfe019656f806586be01961fb82c4807b2b2401ec15d007b055c01ec085082500963b183ea80432b74010c021004b186c012cac7004b2b24012c4730035006600c840280432b1c010c021004b0194012c17b004b2acc012cadf004b0b6c012c3cf004b186c012c285004b2b24012c01b004b0dd4012c40d004b01dc012c0e1004b1b8c012c0cb004b2b04012c227004b087c012cb37004b0214012c0c9004b005c012c553004b2b84012c03d004b012c012c035004b0034012c027004b0094069c37f01a70854069c0a909a901960328ac6813b00e404ecd99013b170c04ec5d3013b0d1404ecd2b013b0cb404ecd95013b16fc04ec5cd013b091c04ec331013b171c04ec5c9013b0e6c04ece57013b1a1c04ec26f013b343c04ecd27013b02f404ecd91013b16ec04ec29b013b046404ece53013b0c2404ece6f013b067404ec617013b)) (q (ReplayFast.packedGroup 6 0x23614c867e80e3046438a400395ba000e0018ac680df1ed46d0406980a602b201fc1d1007f071c35c403d83560612002c6f50ca1000e0018005800a00f6112803d844605fa002c03d000b000c002c005007f24ac01fcad5007f01a401f403d800600f6002803d925600f656a803d8856186a010c79d00431c343374005959200160018005800a00860378021804200f600d803d888200f601e837480df0894037c22302fd008656480219452008600180218d66008600d8021800a0086215802195aa00862bc80218c7a00862208021884a008620f8021885a0086010806f957a01be037807182f201c600180718d6601c65648071957a01c63408071851601c65148071803601c656a80718af201c631e80718f1a01c61e7807183f201c6038808d8c8e02363af808d8012023637e808d834a0236048808d811a025e56b809793de025e46a8097815e025e54280979582025e244840481230f4c048c14f0a5901be564806f884a01be216806f804201be249806f807a01be323806f8f7e01be565806f81da01be377806f84a612ba01ec425007b107c038400580060016002803d844a00f6111817e800b00f4002cac9000b006c002c473000b0084002c17b000b00f4002c003000b1acc002cac9000b006c002cabd000b01bc002c00506e901be01e806f807e01be56a806f959201be00d806f86ea01be001806f957a01be564806f804201be371806f958201be064806f80de0246107823a80df000c037cac900df006c037c57900df1e34037c6f300df255c0ac403d879a19ea010c0030043008401ec225007b088c0bf4021958e0086010803d800600f6359803d959200f600d803d807a01be56a8069879e01a622880698e7a2b72010cac700430084034c00300d31acc034cac900d3006c034c03d00d32b5401fc003007f0f3c01fcadd007f10ac01fc721007f2b5c01fc11b007f0e3c39e403d92561d12010cac900432b74010c3cd0043000c010c6b30043006c010c021007b18cc01ecac7007b15e401ecad5007b10ac26a402195ba008649580198e6a1352001cadd0007000c00cc01900432b24010c01b0043008401eca73007b11cc563401980d2006601080199566006656f80198006006653a80198752006600c803d84ce00f60bd803d8e7e00f6157803d95aa00f61fd803d95ae00f6061803d807e00f6253803d958e00f601e84c4807f05ec01fc3a9007f0fa401fc35d007f1cfc01fc267007f114401fc511007f142c01fcac7007f124401f4019800600661e7801988a20066034801980420066559801995be0066539801987520066564801980360066563801980de006620d8019894e006627f8019894a0066334801986ce006620680198b6200662d780198aa600665608019844a00660ee8019816200660c180198b6a006633f80198122006656a801986ae00661f88019878200661de8019899a00662de80198e4a0066215801881232b7c048c5790123189c048c63301231ecc048c92901232b2c048c4b9012303cc048c36f01231584048c091012d02c603480b1804202c655980b195be02c600180b1875202c62e580b195aa02c61fd80b1855e02c630880b18b7a02c656b80b1807a1312042c76506dd01be001806f88a201be034806f804201be559806f95be01be1d4806f8a221392034c291000500fe56b803f95aa00fe216803f81f600fe560803f908200fe397803f8ade00fe0cf803f864200fe101803f83fe00fe08b803f80f21ae2010cac90043000c010c021007f006c01fc03f00d31104034c41b0cf500fe564803f804200fe001803f803600fe20d803f875200fe148803f88a200fe28a803f807e01a6112806984460d8a01fc3cf007f000c01fcac9007f008401fc01b007f106c01fc291007f0ea401fc451007f144401fcac7007f1cf401fcad5007f2b2401fc01b007f15e401fc78d007f080c01fc1ff007f045c01fc079007f1ae433d402195920086010803f8dba2b1a010cac70043008401fc003007f114401fc291007f103401fc3a9007f2b2401fc5af007f1b8c01fc5b1007f154c01fc005007f2b0401fc225007f089c01fc21f007f0b3401fc2c7007f077401fc515007f1a8c01fc3db007f055401fc4a5007f0fa401fcacb007f01a401fc03f00df0d24037c26b00df0d94037c4f300df2b84037c3ef00df06dc0584021958e008656f8021800600862288021852200861d48021959200862d780218dc600862d880218aa600860028021958200861128021859a00860ee80218a2a008603780218d46008615c802182aa0086253802187d2008606380218c6200862428021899a13f2002c451000b0a44002cac9000b16bc002c4c70b61000e563800395ba000e001800595920016010844080072b74001cac900070084001c00500071094001c41f000701c4001c003010b2acc042cadf010b0214059cacb016702cc065cac1019703ac065c375003502ce55980b395be02ce20f80b3884a02ce03880b386e202ce14280b382f602ce39f80b395ae02ce21580b395aa02ce56480b3885a02ce2b780b38c9a02ce11280b3803602ce35680b38a8602ce3c480b2810b2b24042c023010b006c1ba40038042000e20f8003884a000e038800386e2000e14280039592000e215800395aa000e002800382f6000e39f800395ae) (ReplayFast.packedGroup 6 0xde2cb8037829a00de02e8037806e01660dd805992460166492805995aa01661ab805988560166251805987e2016604c805980da0166563805980b20be618682f985f20dc2088cadd02231144088cac90223006c088c2cd02231384088c00302232b14088c183022318cc088c6390223044418fc341063f02c418fc4a5063f14f418fc14f063f103418fc0bf063f081c18fc1ff063f18fc18fc14d063f2b1c18fc717063f1abc18fc83b063f0ebc18fc7b3063f183418fcacb063f025c1274111958e04460c181119592044600d81118c720446319811195ba04462288111859a044627081118006044618f81118af20446560811195aa044615b8111899e04461b281118856044619581118a5a044653e81118a7a044631f811186ae044639e81118116044625181118eee04460ff81119076044603c81118f6604421b2c01b06cb2b141b2c6c306cb02fc1b2c14d06cb18fc1b2c95f0d5d0d4631f83518b2e0d4653e866886830f34334433d80360cf608184168677060c19dc18b0c650b560ab82d4845f08bc19dc3bb02350cde30d832a816702cc565432b95920cae00d837486531bbc1294321879a19d2185ccef0617056467843058a922b2217dc28107bd0a8e1518ac88253063409442a988d22a1a117c2a9102d046e565811b845e0bea041c2630105038608d80e084e30e4c138403d807a123217ec6c515bd02163ff808484cf099c56042f5897a2b72178c49515910b262f88ace82a71aa40a942b189260b220ddc6670375019e158806681f703ec56742ef945617d2057c0af159d0ba61cc8ac88253064c09442e5868a0b962a8858285b710341ba416986ea05a60b4866885ab187c16ac6230ced0b1e1828510825304a4163c26b15890abe1ff82af86f20abe16a82af855e3232138cac104e30b7c138c08904e30e74138c2710429006e2ed801a85872b24161c81d05870dd400dc01b158902b62df80ad8b8202b66d180ad9b2202b628680ad815a02f215cc34715a901de1378077887e01da157c26b027d0a4656f82918a5e0a462988291896a1eb2079c0f3159d045e0ba8116850b1b74563406f80de368a140c76d158d09f623f853082bb39740aec33102bb171c0aec58902bb0d140aec58502bb36640aec5c302bb174c0aec3fd02bb1a340aecd2b02bb0cb40aecd9502bb16fc0aec5cd02bb0e6c0aec10102bb0a740aec21d02bb057413ec351047909ee00184e683c7078c13dc1ed074d075e0eb8c7284272b5c109c9f3042509d628682759a0a076a135cc7304d71b1c638407f929a01fa133c2e904cf033c016426387fe098e1bc826399f2098e68782639a4e073a130c33704c316ec130c1cf0655020e153808387fe020e1bc808399f2020e68780839a5a020e18b80839b32020e2e180838622020e6ca80838b7e020e19f808387fa020e05e80839b22020e2dd8083866e020e05a808284b32cc410242578306119a126c28706e50926143832884870a84121c18b0a4903f612280fc8483060c120c18b0cfd08f656a823d9cba08f638981d88243372c090c1cf024108ee1a783ec84630904118c327067508462328211884216820fdcad703f70d2c0fd4179958a05e63278178841f173c3c7420b844a082a085c10b09f1082e11183de83f72b5c0fdc3a30711076e1ff81db86f2076e1a281db9a56076e19681db9b2a076e2df81db8b9a076e1cd81db99f2076e68781db9a4e076e05e81db9b22076e2dd81db8536076e08c81db9ca6076e01c81db9b32076e2e181db8ba6076e1fe81db8662076e2ef81db8b12076e72b81db8d0e076e08081db853a076e17e81db833a076e3d381da83f3063435a419f833e1a420fbcac503ef1aec0fbc95f03ef1bdc27541dd837611c20ebc6ed18e1044e1cf8113872a044e56f8113899a044e089821483a310940e8c5e10d71071e1c781c788a2149a0e1c925038718242fe40f38eee03ca0ddc66d037718ec0ddc1bb0c6506fe00181bf958a06fe35181bf8d2a06fe2ce81bf8bb206fe2b481bf85ce06fe23881bf8c7606ee0cc81bb8342075a08ec0c709a102d614d80b58f3e02d66e580b5823a021a050cac50143257c3f5409f813e028605080b58dae02d61c980b4836f09d413e41b5811606d656281b5829a06d631f81b58dc20fc20d9cad70367257c31f41a5837606960ac81a5888603a20cfcac5033f25740cfc5dd0c7d04e63518138832b1bcc0cac957032b257c0cac60f15ad06160c582d881df03bc1d2417f831205fe0ba8ae082f72b140bdc59f0d1505e62c5864482df2b140b7c18f02df06540b7c5cf0ea5058e130816384b20dba0aec705158d05660d98ac682af25742d1408589260212088c11102af06d410c41559082055642182f082a71dd40a9c57702a723640a9c59b0b7105460018151958a054655d8358825f0fac097c4810a5d04ae1a4812b88da127208dcb4702370d0408bc3c907dd03861f580e187920382080ce57098503ee00180fb958a03ee35185f081e72aec1b140ed85862b2a075cac901d71b942a640e18682038657080e1878a0faa065c08901972b04065c6a30e1d032613c80c9966209ca063c517018f16a424e40c38b1210c2059c1bb04a101662b4805980b22b02058c3cd06e902be12b8362815b349c056c0871a21025e25f837081230f34239408d8926))))) (q (q (q (ReplayFast.packedGroup 6 0x6c03cc07903ff1b8c0ffcac103ff0a1c0ffc00303ff0d940ffc40d03ff02fc0ffc1ff040718fc101c0890da101e600d807986ea01e60e6807988a201e20e6c365039b08940e6c22307bd01e61b28079800601e61e68079870201e617c8079850e01e656e807994fa01e63098079811601e60ff8079840601e603c81cd839a0e7e35c84d4870302c456341998006066631d8199834206663488199833218fa058cac9016107561e681d589761362058c22301630a34058c0b103ab11440eac38103ab0a040eac82b03ab07541cfca7d073f2b741cfc425073f107c1ccc00307330d941ccc62907330dcc1ccc08b07332bec1ccc6cd0c7d075605881d583aa0e662128adc83ab0d940eac38103ab0a040eac45103ab0a340eac22303ab0e640eac4cf03ab102c56041c983aa07260e486b8873302c41ccc3710733107c56e414d86ca05361b8814d8c520536267814d8d9a05321c0c36507031a8c1c0cac907030e041ccc83b073311441ccc28d0733088c1ccca73073329dc1ccc01b072f000c1cbc63f072f02fc1ba438190420e061c08ac8872712b4335438187020e4e058839386f62b721c4c18b006d0e06146838188a20e061118381817e0e0620683818dba0e060ff83818dc60e06560838181120e0656b838180060e061b2838192be184a058c3810163000c058c36501630e4c058c389016319ec058c0b1072f0a341cbc223072f113c1cbc451072f2b5c1cbc0bf072f257c31f4395831604f21c9c3650d450e261b284b087030a5c1b243778a9a2b221b3c00319150d960018ac4863f155c18fc4c9063f366418fc5c3063f171c18fc5d3063f162418fc3fd063f0cb418fc68d063f365418fc5bf063f0eac18f40978abe2b1a049c0970125018e56080638912018a1a8c29302790cee20c833b8f6e18ea19bc533159107ee56b81fb88b607ea0c0c01b03031dec334400380060606567818184460602145c01b0cb906060018181959e0606145818183020cde00182ce85c3372c170431f95ae0c7e745831f8d3e0c7e184831f82320c7e14d831f8b760c7e6c8831f817a0c7e0e78d268637203c18842dd95ba0b76215861a800f1164003c2dd000f14b4003c40d000d0c1e0c5819485f70e4c37c42f985f62b3a16ccacf05b30a6416b429795760a5e14b82d98b260b661ef82d989260b6611182d984fe0b6609e82d9830a00da154c33b05531b6431d42978eee2b1a13ac72d1591097612c81fe80b3006c02cc2db00b3184c02cc08b00b30a1c02cca8100b30e3c02c425584ea2b1a127cd0f049f3444127cd07049f14340434231807208c6349823186f208c609f823184de08c604782319a5608c619682319b3608c609282319a2208c66938231817a08c66cb82318b8a08c62e9823187fa08c626482318bbe08c62c4823189ee08c618382319b2608c62e082318b9a08c61cd82319cae08c63438231820208c603b82318462092e092824b89ee092e183824b8636092e12a824b8a1a368a10ec01b041b18cc106c5f90c7506ee54181bb96f62a1a049c24b0127024c127416b88562b7209ec22305b104465648111958e04460018111958a04462f38111880e044605081118f62044656b8099958e026639e809995aa026631080998ade02662168646812312bc064406d871e01b6229806d8da22a0201bc037158d01661028b30806f2b7401bc059006f00dc036c4e100db0b34036c18300bb0174036cac900db006c036c00300db2b14036c40d00db1b8c036cac100db01b4048c61b012319a4048c53d0123024404cc613013319dc04cca8701332a0404cc2a90133022c04cc7e501330e3c04cc0c9013306b404cc25d0409024600d80918de602464af8091929a024614b809195aa02463138091829e1fca036cac900db1b8c036cac100db1034036c01b00db000c036cac500db10ac036c42500db107c036cad500db189c036c57900db18cc036c06d0123257c048cad70123114c347406d925201b6492806d8d2201b6045806d8cee01b63a4806d871e01b61b8820480bb2b2402ec01b00bb03ac02ec00300bb2b1402ec37500bb14b402ec33700bb28ac02ec42d00bb10ac02ec37b00bb2b5402ec76b00bb1dd402ec62700bb15e402ec14f00bb18cc02ec64700bb1fcc02ec52b00bb05ac02ec13d00bb1edc02ec94d00bb12ec02ecacb00bb19dc02ec4b900bb1d2402ec29500bb193c02ec1ed00bb2b7c02ec3ad00bb083402eca110439016656380599592016636e805995ba01662208336806f2b1c01bc05d006f2b2401bc059006f142401bc111006f00dc56e405d9592017600d805d958e0176048805995ba0166564805980b20176195805d80ba01b6220861a80bb2b2402ec01b00bb016402ec52d00bb14f402ec32b00bb000c02ec45100bb0b3402ec18300bb0a1c02ec11100bb29f402ec63f00bb19dc02ec08b00bb07fc02ec20300bb01e402ec05d00db189c036cad500db10ac33d405d89c20176001805d958a0176393805d8492017635c867a80b30a1c02ccac900b31b8c02ccac100b31b7402cc00300b3114402cc01b00b30b3402cc18300b3044402cc36500b302fc02cc63b00b306841a8403788a200de00d8037859a00de0018037958a00de0c18037868200de0588037894a00de2068037817e00de103803783fe00de23880378c7e) (q (ReplayFast.packedGroup 6 0x33600180cd86ca033603c80cd8122033651580cd8036033601080cd8d46033631e80cd852a033601b80cd95be033606380cd95ba033602c80cd8eca033625d80cd95aa033651480cd892603360e680cd8c5e033637f80cd846603361ae80cd95ae033617680cd893a033608680cd855603361d680cd94ce033630980cd819603363a680cd816203361ce80cd895e033637680c8818f000c063c38f018f114c063cad7018f10a4063c6ff018f11d4063c14b0a7d02fe1b280bf800602fe00d80bf804202fe35180bf8c7a02fe01b80bf80f202fe04880bf945602fe02c80bf839a02fe3df80bf89e202fe0ab80bf85aa02fe32380bf83da02fe30980bf950a02fe1c780b081270244049c57901270b7456a405d86ca017601b805d80f2017656e805d80b20176249805d839a0176351805c806f00dc048c00301230d94048c07901230734048c01b012301b4048c0910127184c049ca8101271d54049c0b106e902461b2809180f2024614b809180da02460e6809192be024656b8091869e024624c80918122024e2208adc81230d94048c0790123257c048cad701230a5c048c34f01231bcc048c06d01230164048c49301230084048c1cd0123006c048c6a301231264048c49d012305ac048cadd01232b54048c42501232b1c048c579012318cc048c63d01232c6c048c15701232b2c048c2db01230244049c2050127047c049409186ca02464af809195ae0246044809188162b0202cc36500b301e402cc1cd00b3024402cc29700b301b402cc059017f2b5c05fc34f017f02fc24c405986ca016603c80598d460166048805980da01660e68059803601664af805980b20e5a05fc365017f01e405fc6a3017f024405fc06d017f1a0405fc021017f073405fc01b017f05ac05fcad5017f2b1c05fc579017f18cc05fc307017f0e5c02cc36500b3000c02cc09100b31a8c02cc83b00b30a0402cc1cd00b1024630d809186ca0246001809195ba024651580918d4602463408091804202460e680918036024656380918856024656a80918af2024631980918c7a024618380918cee02460c88091829602463fa80918976024604880bf842e02fe20e81e281230d94048c6a301231a04048c60901232b2c048c293012309fc1ca402186ca00860e680218d4600860108091812202fe41d80bf8d0202fe14080bf817e031e1b280c78006031e35180c795ba031e00d80c78142031e56b80c7958e031e2b480c788a6031e21580c7884a031e20f80c795aa031e49580c784fe031e31480c7829a031e1a780c78732031e04580c78b1a077205fc61b017d024605f8091879a024601080918122031e26a80c7885a031e56380c78dc6031e3bb843a8123000c048c36501230244063cadd018f006c063c6a3018f0084063c0a1018f2b5c063c1cd018f114c063c40f018f2b54063c435018f1104063c6b9018f2b1c063c6e3018f0264063c159018f0444063c003018f0d94063c021018f1b8c063c01b018f1a8c063c079018f0284063cad7018f24ac063c34f018f124c063c0bf018f2b74063c3cd018f0734063cacb018f12bc063c5b7018f094c063c05d018f040c063c0db018f0bec3074091800602461b280918926024605f809195ba024651480918336024600d80918d46024601080918142024656b8091839a02460048091819a024607180918892024656380918dc602462b48091835a0246207809195aa02464928091869e024604c8091818e024627180918706024619980919596024637980918b22024633b80918d8e02420d6c021035b2b1c0d6c569035b1b8c0d6c0bf035b0f340d6c5750b5502fe01080bf86ca02fe2058ac680430d94010c6a300432b04010c021017f20ec05fc281017f1a0405fc365017f09fc05fc0bf035b0f340d6c6a3035b006c0d6c1b3035b07340d6c5eb007902fe1b280bf8d4602fe00d80bf80f202fe0d980bf839a02fe03680bf835a0dd201bcadd006f110430d4021800600861b2802189260086560802180f200860e6802180360086351802195ba008605f802195aa00865b18021924a0086494802183fe00860d98021806e008612c8021879a0086514802189d2008630d802183aa00862f58021958e008621280218882008601e802186e2008613f802187be008602e80218c4a008615a802188a60086222802195ae008635c8021885200860e380218d8e0086234802184e6008629e8021845a0086010852c856b000c15ac365056b006c15ac1b3056b00f415ac371056b2b1c15ac25d056b103415ac00b056b06a415ac489056b14b415ac647056b0d3c15ac009056b14f415ac7b1056b138c15ac2b5073f09cc1cfc253073f1b1c1cfc103073f1b7c33b425986ca096635182598036096603c8259839a096603682038006080e334820386ea080e2cb82038ea202c201bc003006f0d9401bcadd006f24a401bc925006f006c01bc6a3006f1fe401bc765006f1d4c01bc52b006f065401bc33d006d06ce00181b386ca06ce04581b3811206ca058c08b016107962dd81e583ca07620ffc365052d02fe05f81ff86ca0a5a05fc365017f01e405fc0bf03ff01b40ffcadd03ff10ac30d40bf95ba02fe0e6873c81631034058c259017d01e61b28079958e01e603c80b181620be203cc36500f31a8c03ccac700f3114403cc1cd00f3) (ReplayFast.packedGroup 6 0x8c206fc27f0079019604280658eee01966828065844a019623e8065890e01961b3806580ca037e70080df905a037e41580df838e037e0f6825880cb0a04032cd3700cb114c032c38f00cb1dac032c77700cb1dd4032c06501bf09640b940659cba019601c80659b320196198806582520196349806586f201961a280659a56019619680659b2a01962e2806586860196185806599f2019668780659a4e019605e80659b2201962e08065867e01962e4806587fa019634680659d1601960d880659ede019656a80658c0e01960ff806583ce01960f680658b9a0196281806585f601961cd8065835a01965598065803a019603280df8052037e08c80df80ee0a6a03ec46f02dd01ee215807b95aa01ee06f807b81ca01ee089807b80f601f603e83be82df06bc10d411381be044e07281138856044e56a81138796156206ec6b90811021604280dd94ea0082042c08501bb29cc0104085858602160898085810a037656480dd83a2037628280dd81ba05be347816f958205be3718ac681bb2b2406ec08501bb044c06ec16f01bb0a1c06ec1d101bb0f3406ec4a501bb141406ec40d01bb0dcc06ec0dd040f081c11ac0d1046b08fc11ac4ff046b0e0411acad7046b0bb411acac7046b1ddc11ac6fb046b0b4c11aca3f046b124c17e420781ba081e11f8207881a081e10382358e5608d620f8235869e08d6204823595ae08d656f8235836208d65468235947e08d637d8ac683a30a1c0e8c40d03a3044c0e8c08503a311440e8c20703a307140e8c1d10cf505be206816f822605be042816f959205be55d816f956605be53b816f95be05be228816f8e7a05be56a816f958e05be371816f958205be0b78235850e08d63478235840e08d656b8235838a08d60e882358e9e08d620482358c3a08d625285e882df0214058410d84f6043600d810d82de0436104810d821a0e82089cac90227044c11ac6dd158d044e010811394e60b0a042c021010b0214089cac902272acc089ca7302272b7c089c4e50227044c11ac173046b006c11ac5b5046b19a411ac451046b14f411ac287046b08d4124c24904f3144413cc4a505f904ce1608ac68227088c089c22502272b24089c021022705cc089c01b022729cc089ca77022719fc089c20902271f54334408586c6021656f80858a0e021628780858a0202163798085959202161118085844a0216010808582e6021600d808594e602162da80858cfe021610480858cd2021604281138a7a044e13c81138266044a1edc48301e1048e09183ea86c72acc01040858ff20216042836395960d8e24184de830b06141b1cabd06c50f5e6d083d780de0f5e25c83d78f820f5e33583d789b6196a15cc7b9057312e415cc70305710f4e08c81d8879f0d5c0124363844a0d8e1118362879700fc1e5cac7079701641e5c7db077f0ed456b4367893a0d9e2f2849a854b0d3c152436588160d92183c6df06c90be61838364832b06541b2425585f20d92118c3670461092e1b3824a849f0d9c12a41d786ce093a0e1c1c306c901de1b3807682af055c1b2419f83ae0d92001c003033d02b61b380ac841f083c1b241f7800607da0a9c15306c9082e105836482df000c0b740cb81960d920bdc00302f5028600180a0836b000c0da4179800605e20e3c1c706c90eee0ca836481070d94041c367010502d61b280b586ce02d2131c36704c5076e1b381da84d709ac1b2425784ae0d9209cc13906c901fe03f8364813b0d9c04e435986b20d92043c367010d09be1b3826e86f30d9c1bc43b588260d921d9c82306c90ebe00186ba875b162c1b243ab8006184a005c00b06c90ea61fc8364874f000c31543a18fe60d921cfc75d06c90e660018752872b17b41b242e785ce0d921bac65506c90d76376836486671c2c1b243298bfe0d92092c367024908de11b836485f7149c1b242ed8b2a0d9216ec4b106c90b5628c8364853f0a7c1b241fd83fa0d9215ac00308650a5e205836484e7101c1b24259800610a20a4c0030291094e1f1836484671a8c1b2420d8b360d92104c0030ced07fe321836483f30ebc1b241dd800619920eac5a506c907364a683648363257c1b241ad8b3e0d920c8c59d06c90616355836482fb1a641b241738d460d920b5c5d506c905662ec8364829b179c1b2414180060ed208fc64b06c904463208364821b194c1b24103800618fa06dc4f10c75033625a87aa818f15e410640bf86ca02fe00180bf832607e2049c3650127000c049c157012718243a94091879a2a0a03cc0030e5101b6324836480bb0d9402ec08b00bb1694104405980ea016601f820480430084564403786ca00de228806c80432b1c010c05d00430164010c49300430734010c021006f09fc0c2402186ca00860018021812200861e6802180f2008602e802195ba008635180218036008601b802194560086514802180b2008624980218042024e0e6809387be024e1d8809382e6024e3ba8093812602fe31e80bf963602fe33d80bf85ba02fe27480bf89b202fe21280bf817e031e56580c78046031e56f80c7818e033606680db88e2036e05880db8c8e036e2578328819b0d94066cadf019b12ec066c01b019b0084066c6a3019b18f4066c091019b28ac066c14b019b0a54066c0cd01b7050406dc1b101b7085c06dca4101b7193c06dc17d0759))) (q (q (ReplayFast.packedGroup 6 0x1edc036c17300db1104036c0cb00db0e9c036c20900db18f4036cd3700db0974036ce8d00db2494036c48b00db0cb4036c1a900db0204036c26b00db079c036cd9500db0c0c036c69300db00a4036ce7700db16fc036c37900db09bc036c1d7018500161b2800594de00165648005829a001607580058dc600162b7800595ae00160a98005814200160d68005908200160be800590520016002866280cb0084032cadd00cb2acc032cadf00cb09e4032c2df00cb2b04032c04b00cb0194036c45300db0d3c036c0f900db1274036c3e700db14d4036c00f00db00c4036c55500db0e34083406580a2019602780658082019601080659566019656f806595ba0196564806580860196032806d959601b62ac806d897201b6011806d855a01b622f806d803619a2032c02100cb2b5c032c05100cb0124032c04f00cb0104032c01100cb0bb4032c09300cb2b24032cac700cb001c032cad500cb09e4032cadd00cb073c032cab300cb2b7c032c3f700cb3d7c032c2df00cb3bfc032cd8900cb0b4c032c06d00cb3684032c1a300cb008c032c17300cb006c032c44100cb15e4032c3ab00cb0e54032c28b00cb0c8c032c06f00cb1ef4032c0b100cb19fc032c63d00cb0194245406d9a0a01b618e806d86f201b667c806d9a1e01b2176c02105db2b1c176c00705db3414176c31d05db0de4176cab305db2b7c176c3f705db09e4176c2df05db3bfc176c2f505db2b2c176cda105db0b4c176ccf905db343c036cd8900db0d14036cd2d00db0c5c036cd9900db0cc4036c5c300db0d0c036cac900db2b54036cad700db08ac036ce8b00db3dbc036cf5f00db2acc036c52900db0d4c036c35f00db2b7c036ce5d00db05cc036c01b00db15e4036c2ef00db0964036c46300db0ebc036cd3700db0cb4036cd9500db16fc036c33f00db0984036c5c900db091c036c68d00db01b4176cdcb05db073c176cd2705db02f4176cd9105db16ec176c29b05db0914176c09305db3804176c15d05db046420040939566024e56f809383161072036c09300db01b431e42df957a0082019cac10067022401940b587fe02d61bc80b599f202d668780b59a5a02d618b80b584c602d618880b59b3602d66ca80b58b8a02d605e80b59b2202d62e080b5867e02d61fe80b59caa02d673680b5853a02d616680b58b7602d61cd80b5816a0f4a169c50d158d0b361ff82cd86f20b3667c82cd84c60b3668782cd9a5a0b3613082cd8622202a066cd37019b372c066c1cf019b08c4066ce01019b09fc066c03d019b107c06640f781ee182a13ccabb0041042600d862681cf042454140d981ce0362003cac9000f001c13ccad702a32b740a8c15104f310ac223415195ba054613d81518856054656e81518036054612c81518042054633d8151879a054633481518a7a05460a88279956609e655e827995be09e625c8279896e09e61ab8279959609e62d08279830209e629082798a2609e628f8279819209e61f88279814a11e20a8c3cd02a309640a8c02102a32dbc0a8cab502a3054413ccadf04f30e0413cc4a704f312e413cc4b704f31fbc13cc67f04f32b2c13cc49304f30d8413cc2870dcd09c60428f6e840f0fdc56f410f87ee043e35b8ade809b021456e40079592001e563800795ba001e2158007800e0136026810f9582043e00d810f8bee1352003c279000f114c003c2d3000f2b1c003cadd000f1ea4003c223000f0894003c207000f02bc003cadf000f0b34003c3cd000f09c4003c10f000f09cc003c52d000f001c16fcac105bf103416fc3e705bf0b7c176c0890c09043e13c810f88a6043e169810f958e043e56e810f8f52043e111810f844a043e103810f815e043e56f810f84e2043e166810f879a043e33f810f8a7a043e08782ed8eca1362087c279021f0b4c087cac7021f0084087c223021f0894087c207021f02bc087cadf021f0f34087cadd021f10ac087c57b021f114c087c7a9021f16d4087ca71021f043c176c20905db1374176c39d05db11e4176c51301910b4e13c82d388a60b4e2078adc859b09e4166c34d059b114c166c225059b088c166cac7059b081c166c0af059b2b7c166c365059b2b04166c2df059b0224166cadd059b1ea4166c42b059b14d4166c033059b009c18a42078042081e0c1820684f32aec010427181aa09c60a68271958209c629a86be8493022401e423f959608fe25c823f8046105a103c10f040f114c103c357040f2acc103cabd040f2aec103cadd040f2b7c103c3c3040f1e24103c7a9040f103c103c3db040f0f34103c297040f2b04103c04d040f14d4138410f821e081e0108207957a172a087c183021f114c087c357021f08fc087cac1021f0b7c087c089021f0cd4087c249021f0b34087c389021f0ec4087c517021f1ce4087c73b021f043c103c427040f081c10c424995820926229824986ae0926044824985be092619a824995ba0926560824981120926026824985be0926229824986ae09262158249862a092617f8249804e0926019824989120926087824995761ea211fc297047f0f3411fcadd047f10ac33d4235844a08d61ed8235815e2b7a103c4890c09030e04380c283a30f6456541c79b46071e3dc8da08323022c0c8c191038f07540e3cac1038f2b5c0e3c34f087906be29e852c82df122c26540e59b96) (ReplayFast.packedGroup 6 0x1714019c3430067174c019c5c900670c3c019cd9100671704019c5cd0067091c019c68d0067073c019cac90067006c019c237006719a4019c203006734dc019c14f0067114c019c24b006701dc019cad700673a2c019c3270067152c07e40279592009e00d802784f6009e0868027817e009e538802784ea0e82007c26f001f023c007c579001f09ec007cac9001f006c007c633001f0664007c08b001f189c007cab3001f2b7c007c3f7001f2b74007cd89001f0cc4007c1bf001f0d94007c273001f0284007cd37001f29c4007c14f001f2b5c007ce8d001f155c007c10d001f0824007c3a1001f114c007c34f001f3664007cdcb001f079c007cd05001f073c007c5df001f39dc007cd2b001f01dc007c32d001f0a6c007cd95001f1714007c0ad001f174c007c5cd001f1724007c247001f0914007c68d001f1c54007c119001f3804007c223001f09fc2bf400d80420036559800d95be003656e800d958e003616f800d9592003613c800d800e003656a800d801e0036112800d966e00360068027829a009e371802786ca009e1398027812e009e2fb80278e06009e53880278046009e216802789ba009e5658027800a009e3d88027869e009e1208024801b003c006c223001b0894006c021001b2b74006cab3001b2b7c006cac7001b2b24006c007001b2b54006cac1001b012c006c00d004f2b5c013c22b004f009c019c043006700cc032c40d00cb06a4032c57100cb0024032c6b900cb1224032c4b500cb137414540438042010e56e80439566010e56f80439592010e0288043808601960208065809e019656580658ab2019625c8065804601961198065822a019619e867e8067003c019c22300670894019c02100672b74019cab300672b7c019cac70067001c019cad5006700cc032cda100cb008c032c2f500cb08cc032c42d00cb15e4032c39500cb19fc032c7b10cb100ce00780339a0a00ce0288033809200ce0278033808200ce0088033863a00ce1bc8033868a00ce006803385a600ce67c80339a1e00ce01980659a5a0196003806595aa01960108065959201965638065844a019613c806595ae019611580658362019601580659a6e019611180659c020196559806595be01961fb80659ebe01967b7806586be019616f80659dfe01966c480659cba01960b98065803601962bc8065830201961ca80658646019633f80659b9601963d98065863e125a019c007006709e4019c00f0067088c019ce0100670084019cd8900673414019c05100670124019c04f00670104019c01100670c74019c37900672b54019cac900672b1c019c22500670034019cad7006708ac019c1b1006700ac019cd370067009c019c15300672b04019cf6f00673d7c019cab3006714a4019c35300672b7c019c3f700670b7c019ceff00670884019ca6f006705cc019c01b00670eac019c0fb006719fc019c1b30067118c019cdcb00672014019c80300670554019c1cf00670eb4019c15d0067234423b40278042009e00780279582009e559802795be009e16f80278aaa009e0138033820e00ce1f580338922186a018cd050063020c018c0b50063185c018c71300631bec38e402b95ae00ae38f802b8dba00ae0ea8212804f2b04013c0cf004f0084013cab3004f2b7c013c555004f0354013c00d004f2b5c013c1b1004f2b24013cac7004f001c013cad5004f08ac013ce8b004f0144013c049004f013c013c041004f0044013c31d004f0de4013c279004f003c013cd05004f088c013ce01004f0fdc013cf5f004f3dbc013c35f004f0b7c013ceff004f3624013c2c1004f19a4013cd37004f041c013c3eb004f1244013c2f5004f2b2c013cda1004f1dec013cdcb004f073c013c09d004f00a4013c19f01350036007800d844a0036013800d95820036044800d80420036559800d95be003656e800d84f200361a7800d85be003623d800d95920036003800d95aa0036514800d80460036565800d805600360068031881a00c60d480318a6a00c62b8803187221682006cac1001b012c006c267001b00c4006c0d9001900ae235802b896e1fd2013cac1004f0224013c021004f2acc013cadf004f2b74013c34f004f0b7c013c47b004f012c013c00f004f0894013cac9004f0194013c267004f0364013c00d004f00cc013c035004f0bac013c0d5004f1554013c46b004f19a4013c38d004f0dfc013c4b7004f14f4013c2b1004f00ac013c3e1004f07140d3400d801a009e013806d86fe0852032c40d0585003e010800f9566003e56f800f95ba003e563800f85be003e13c800f80ca003e379800f8362003e538800f95ae003e14b800f88a6003e1a7800f81f2003e560800f893a003e1f8800f8096003e29a800f823a003e2aa800f801e00c2032cd0500cb0084032cab300cb2b7c032c3f700cb3d7c032cf6f00cb09e4032c35f00cb2b74032cac700cb0b7c032ceff00cb3624032c33100cb2b24032c00700cb3974032cad500cb0194036c14d00db15bc036c6e300db0d94036c27300db03ac036ca2b00db008c036cacb00db3684036c2d300db0e7c036c77f00db0bc4036c2a700db372c036c76f00db073c036c09300db171c036c00900db34ac036c58500db3804036cd9900db170c036c5d300db0014036c45300db10d4036c0f900db0264036c0dd00db)) (q (ReplayFast.packedGroup 6 0xc601880519a6e01460f580518dba014602b803480633974018ce0100633624018cd1d00630c74018c37900630d14018c58500633664018c33100633684018c5c300630d0c018c589006334ac018cacb00631434018ccf90063343c018cd2700630c44018cd95006316fc018c33f00630ff4018c68d00631e8c018c13100633a34018c32500e5009e5678027809e009e59b80279566009e56f8027958e009e5648027830a009e112802781aa009e013803186ca00c62fb8031804600c656580318062014621680518856014604b8ad480632aec018c30700632acc018cadf00631374018c04b00630f3c018c00515a9009e06a8027959e009e5648027830a009e02780279576009e18380279a0a009e559802784e2009e7af802786be009e56f802787ee009e56380279dfe009e6c480278092009e7008027844a009e560802780a2009e62b802784f6009e1d580278cfe009e10480278286009e0b380278062009e00c80279b46009e013806189aa01861e68061815601860b48061857e018633480618e86018669b80618faa01860b080618c0e018608d8061845e01860e780618f2e01860a28061828e01860bb80618a8a01861ea806199e201862d3806185ee01860ed806185de01861e88061833e08c2013cacf004f013c013cab3004f2b7c013cac1004f0144013c031004f12e4013cac9004f09ec013c5b5004f315c013cac7004f2aec013cd05004f09c4013cf5f004f0d7c013c21f004f089c013c185004f0fdc013ceff004f3624013ce01004f1104013c491004f10ac013c12f004f34dc013c3e9004f1e24013c061004f073c013cad5004f0f24013c3c5004f029c013c7a7004f30f4013c02700cb004407240198f6a00663e18019872a00663138019879a0062018cacf00632b24018c1850063013c018cabb00630c1c018c0d5006309ec018c20900630894018c67f00630eac018cc5700633414018cab3006309c4018cf5f00630d7c018c52900630d4c018cb3700632b7c018c3f700632b1c018ceff00633624018c33100633804018cacb00633684018c7f900631434018c51d0063372c018c2a70063098c018c1cf0063171c018c585006334ac018c31100631624018cd9900633654018c5c3006316fc018c5d300631734018c3fd00630e6c018c1010063395c018c68700630194018ca2b006300c4036c35d00db067c036c13f00db021c036c30f00db3644036c5bb00db0a6c036c11900db394c036c19d00db0484036cd3700db1c64036c1ef00db0cdc036c53d036d00c668280318a1a00c6153803187ee00c677f80319b1200c656480319c0200c60538031832200c630780318b9600c669b803195ae00c6745803195aa00c672e803080cb2b3c032cacb00cb1fe4032c1cf00cb372c032c51d00cb3684032c27b00cb315c032c0d500cb3bfc032cd8900cb3804032c39500cb0afc032c7b300cb34dc032c62700cb2b54032c24f00cb029c2e54051959e014602780519566014656f8051830a01460248051818a0146067805188d601462aa80518ef2014625b8051890a014629780518a6e2cf2027cacf00410126024804f816e013e05d804f959e013e12b804f844a013e057804f95be13ba024cacf00930894024c049009f0ef4027cadf009f02bc0b9404980da01265678049809e012603280499576012655980499ede01267af804986be012656e804995be01263d280498d2601261bc80499a0a01261a28049958e01266c480498662012602880499dfe01267008049844a01260c180498562012633f804986d60126298804983c2012625c8049890a01266e58049959601266d0804987e201260e780498b8e01262868049817201262c280499a5601262c4804999f201266cc80499a1e01262e180498636012669380498ba601266ca804987fa01262df80498b9a01261cd80499cae01263438049813e012608c8049853601262dd80499b22012605e80499a6e012638c804880db2b3c036c06500db2acc036c05100db048c036c5b502e50196567802080a30614567404f809a2b3a025c34f0097114c012404983de09da021c223078d01060e68a82806700cc020c42d0cf500ce1e68236801f14340e8400d81422b5a003c04d000f2b1c003c2df000f3bfc003c021000f3624003cac9000f09e4003c007001b3974006cad5001b0144006c049001b0104006c04f001b3dbc006cab3001b2b74006cf5f001b2b7c006c529001b0d7c006c3f7001b0d4c006c00d001f315c007c27b001f006c007c579001f189c007c633001f03dc007c925001f24a4007cc3d001f0abc007c26b001f04fc007c00f00670044019c0270067372c019c1cf00673414019c0330087088c021ce01008708c4021cd3700871104021c23700870f3426a40339b9600ce56a80339cba00ce62b803384f600ce5648033803600ce2bc80338c6600ce4948033924a00ce157803384d600ce09f8033801e00ce5608033833200ce04580338c4e00ce559803395be00ce1fb803395ba00ce6c480338066010e537804394e2010e10480438296010e1d08043819a010e2208043886a0ca2019ce5d00673624019cad5006724a4019c92500670abc019c26b006704fc019c26f0067023c019c12500673444019cd2d00670c5c019cd9900670cc4019c33900670c44019cd950067) (ReplayFast.packedGroup 6 0x9e00380279c02009e21680278856009e56a80279cba009e04b80278022009e014802780ee009e14d80278232009e1d2802783b2009e0a9855a802b1fe400acac9002b089c00ac007002b087c00ac15b002b072c00acb37002b089400ac1ef002b07c400ac1eb002b1b7400ac027002b128400ac42d002b10ac00ac13b002b196c00acad5002b15f400ac56f002b1ec400acac1002b19ac00ac415002b1c7400ac035002b002400ac0150d71009e564802787b6009e28d8027879a0e4a012cacf004b2b24012c6dd004b1fe4012cdcb004b2014012c803004b3804012c42d004b10ac012c13b004b2b54012ce5d004b15dc012c3d7004b156c0f24013844a004e56780139592004e00280138562004e02780139566004e56f8013958e004e5658013802600960138025804a006a015cc73005731c409a402789721362012c42d004b03ac012c42b004b2b54012c425004b2b2c012c4b9004b0f34012c669004b0944012c6ef004b19642bc4013959e004e02780139566004e56f8013804a2b2a002cacf000b013c002c21f000b089c002cab3000b2b7c002cac7000b2b24002c185000b001c002c307000b009c002c01b000b0eac002c08b000b0014009cacb002712e4009c02b00272b54009c42b00270f0c009c5cb00271374009c15b00270a2c009c5f700270294009c40d00272b04009c7250027004c266402b959e00ae027802b956600ae56f802b800a00ae565802b897200ae564802b958e00ae183802b803600ae13d802b81d600ae2da802b875600ae59b802b844a00ae2bc802b804a00ae216802b883e00ae212802b890600ae1bd802b8cb200ae1b8802b86de00ae377802b89f600ae12d80ec804b12e42234005959e0016112800595920016002802584f6009633f8025803600960278025966e00965638025830a0096012802b805600c656a80318c4e00c62bc80318f6600c62cc8031872a00c621687fc80572b3c015cac900570614015c04f00572aec015c3070057006c015c27b00570824015c21f0057089c015cb3700572acc015cadf0057001c015c357005710ac015c3c300571284015c15b005704d4028402595760096559802595be0096015802595aa00961ab802588560092015cabb00570c1c015cac90057006c015c27b00570824015cab300572b7c015c627005715e4015c0c700571ecc015c63300571664015c1e700570e54015c877005710b4015c875005729bc015c04b0cbd00165678005809e0016559800595be00160308005856600160278005959e001656380059566001655d80059ebe001656f80058062001617a800580c200160c28005879200161e18005844e00160038005843e0016022800581c200161128005860e0016565800595aa001602480059b42001608b800587d600162428005800a00ae036802b89ba00ae25b802b80ca00ae051802b896a00ae59b802b824600ae564802b95aa00ae56b802b876a00ae56f802b839e00ae276802b891200ae1f9802b843200ae00e802b8056006a032c065042901b656f806d814a01b6032806d842a01b625b806d8a5e0aca032c0d700cb0acc032c12d02d901865678061809e018655d80619566018656f8061830a018659b80618062018600b8061804e018610f8061844e0186563806180920186003806195c20186030806586ae01961e780658b9601963c480658942019626e8065879a01960528065852e019610a806595820196009806580ea019629a872480c32b3c030c04f00c32aec030c21f00c32acc030cadf00c32b24030c18500c32cdc030c03100c3005c030c22700c3001c030cae100c30bd4030cda100c32b2c030c30700c32b1c030c22500c305cc030c01b00c30824030c13500c30184032c34f00cb0e34032c051094101865678061839e018656480618036018656a80619ebe018655d8061956601860028061802200aa028cacf00a32b24028c17300a316d4028c22500a30b24028c51b00a308d4028c0c900a30f34028c53d072900c60138031959e00c65648031830a00c60278031957600c61838031843e00c611380319ebe00c6559803195be00c65638031809200c60038031844a00c62168031892200c6215803187d200c61f580318f1200c61e48031878a00c60ad8031807e00c60188051804601460d18051814a014630c805182e6014600d80518cfe014633480518f6a08fa018cacf00633474018cac900630894018cad50063025c018c21f0063089c018c011006309c4018c35f00630614018cadf00632b2c018cda1006300c4028c01b00572b54015cacf00572b5c015c15300573a2c015ce5d00573804015cd8900573414015c31d00570de4015c34500571614015cd9900570cc4015c5c300570d0c015c589005734ac015c50d005733e4015cd0f0057349c015c31100573654015c5bf00570cfc015c3fd00571a34015cac9005703ac015c02b00a334dc028c0bd00a30984028cd9100a30e6c028c5bb00a1015e6e5809c80a32b3c028c27100a33804028c17300a30b24028c67f00a3372c028c80300a32014028c29b01a500c656580318a1a00c65678031959200c6112803195aa00c604b8031958200c603a80319a0a00c610f8031844e00c61fb80319dfe00c60038031847600c61ce8031863200c600980318f4e00c60148031810e)))) (q (q (q (ReplayFast.packedGroup 6 0x66105801980420066567801984fe0066023801995ae00660d8801982f600665608019809200661ab801995aa00662bc801880930084024cacf009309fc024c20b0093133c024c1c500931cac56e4047869e011e28b80478932011e12480478c52011e56080478116011e0ac804785ce011e2b48198808b0084022cacf008b0094022c27f008b2b1c022c297008b2b04022c32b008b1034022c359008b10bc56b403b8d0e00ee346803b8cae3952002c223000900c603d8031822600c62408068804f0824013c7e50cd1009656382368033031c00cc1c3041d005e0fd8ad4802b0704316401380022b72008c34100231f5412c400595ba000656780019b1200061988001959200061388001800e00067008001844a00060428001830a000677f8001958e000602780019566000655d800195be000629480019ebe00061fb8001966e00061138001843e00061a9800186be00066828001800a00060c180018562000633f80018026000628680018ff200064018001900a000615380019b9600060e780018b0a000669580019b3200062ef80018b12000600a80018022000601280019a6e000619680019b2a00062e280018ba600061fe80018032000602d80018002005e2368017802e009e1a480278a5e009e2988027885a009e21280278856009e1f880278972009e23480278522009e56a80279cba009e37980279b42009e11c8027812e009e34680278b7e009e00e80278b9a009e18e80278736009e1bc80278202009e67c8027853a009e68780279a4e009e05e80279b22009e2dd80278536009e08c80279ca6009e11e802786aa009e0ec8027874a009e1f280279c8a009e721802782a6009e541802790c6009e0bc8027875a052200cce0100332b3c00cc7f90033372c00ccd890033143400cc2a70033073c00cc5850033366400ccd2b00330cb400ccd950033171400cc5d300330ff400cc3310033177c00cc5890033060c00ccac90033001c00cc17f00332b8400ccc57003301ac00cc01b0033147400ccc7100330064013c3ff004f04fc013cda1004f0de4013c087004f01dc013c121004f1e7c013c2cd04d900960088025959e009611280259592009600280258306009633f8025802600963fc8025809e009655d8025843e00961138025966e0096559802595be00965638025800e00960f7802583be009636e8025804a009e00b802795c2009e03580278036009e0d781b6804b2b3c012cac90881004600a80119c0200465678011844a00465648011800a00460c180118cfe004600980118ff200466e580119b1200461988011809e004655d80119a0a004656380118a1a00461538011839e00462c280119b3200462ef80118b1200466958011900a0046401801185620046559801184e200467af801186be0046294801186a6004610f8011844e00460c2801195be00461fb80119dfe00460228011808e0046114801180560046349801186f2004667c80119a1e00466938011863600466ca80118b8a00462e9801187fa00460188011885a004621580118906004656a80119cba00462978011812e004634680118972004600880259b42009601480258b7e009604380258b9a00961878025873600966c88025820200960138025853a00960128d3680632b3c018c22500632b24018c183006319fc018c7f900633414018c1cb0063087c018c22700630614018cab300632b7c018c3f700633bfc018c031007734dc01dc1ef007707c401dc1eb00771b7401dc0350077186c01dc2bf007719ac01dc0d5007714f401dc7b1007706dc01dc703007700ec1474035959200d61b2803594e201e2018ce0100632b3c018c7f90063372c018cd8900631434018c2a70063073c018c58500633664018cd2b006300ac018c69300630de4018ccf90063343c018c31b00633654018c5c50063174c018c3fd0063349c018c04700630114018c3310063177c018c58900632b24018c007006302f4018cd9100631704018c5cd00630e6c018ce5700631a1c018c031006b004401ac14d006b09cc01ac0a1006b01bc07740319c0200c66e580318a1a00c61538031839e00c62c280319b3200c669580318d2600c61bc803199f200c66878031863600c66ca80318b8a00c62e9803187fa00c619880318bbe00c62c480319a4e00c605e80319b2200c62e080318b9a00c61cd80319cae00c63438031820200c200ace01002b2b3c00ac225002b001400ac183002b19fc00ac013002b1fe400acdcb002b362400ac331002b013c00acabb002b341400acac7002b143400ac2a7002b073c00ac585002b366400ac5df002b162400acd2b002b201400ac803002b0ac400acab3002b09c400acf5f002b0d7c00ac529002b0d4c00ac21f002b089c00acb37002b061400acadf002b0fdc00aceff002b001c00ac3c9002b0f1400ac15b002b0f7400ac229002b00ac00ac693002b0de400accf9002b343c00acd27002b0c6c00acd95002b171400ac5d3002b0ff400ac015006b34dc01ac0bd006b364401ac5c1006b173401ac39b006b040401ace57006b1a1c01ac027006b128401ac3db006b0f3401ac297006b0044018c0290063021c018c07700630a6c018c1190063394c018c19d00630484018c2f51b41009e0808027853a009e349802786f2009e6828027959e009e56480279b12) (ReplayFast.packedGroup 6 0xc622a803189a600c601f80318062020e180808388a2020e244824c807f2b7c156403195be00c60238031834600c61e68031803200c655e8031957600c60ca8031958e00c61b28031958200c65648031897200c61a3803195aa00c6003803188aa00c60298031800200c6269803185ea00c60978031879200c61e280318aaa00c6018803f86de00fe234803f950600fe1c7803f893a00fe1a7803f86b600fe01f8083837a020e03e84ec807f0f1401fc3c9007f056c01fc03f01070f2c041c00b099d00c656380318a6a00c2029cadf00a7011c029c1a300a70f34029cac700a70d94029cac100a72b24029c01300a7001c029c4b900a70d1c029cad500a70bd4029c18b00a7090c029c2a100a70064029c2f900a72aec029cabd00a720b4029c12f00a70f24029c3c500a71554029c37b00a71034029c6dd00a71b94029c08300a70dbc018c46f006311f4018c059006300c4029cae100a7014c08a40838542020e5638083885a020e25c808388aa020e269808388d2020e28d80839506020e1c7808380b2020e24e808386b6020e0ad8083837a020e10d80838dde020e2bc8658808f2b3c023c18b008d01fe0028aca8027088c009402387ce0a92002cadd000b0014011c08500472b3c011c28d00470a4c1fa4005804600165648005800a01fe56b807f80fe020e56780838106023e55d808f9566023e009808f95be023e229808f804a023e563808f9582023e0a6808f8bee068a041c07f01072b3c010407f84fe01fe1a8807f830601fe03f80838526020e1c483f480ff2b7403fc02300ff09fc03fc1cd00ff2b2403fc00500ff2b5c03fc01b00ff082403fc1fd00ff07b403fc07f0107088c3a5407f837601fe1e6808280472b74011c02300ff01fc047c093011f0a4c047c08f014709fc16b409f958e027e36e837a811f024c047c07b011f2b24047c1cd011f0014047cad7011f023c04fc737013f2b1c04fc033013f2b542bc4093959e024e0428092813710b404dc0971581024e56780938502024e5648093800a024e56b8093839a024e04780938e6e024e229809395aa024e12a80939566024e56f809381f2024e1a780938972024e1568093958e024e24e80938dba024e1f3809380e6024e0d180938e06024e11680938cd6024e0d282ca811f2aec047c9f91509020e55780838c2a2b7a03fc2230025008e564802383a6008e0f68023804601fe03f80838506020e1a880838306020e104801a80ff0214567402380fe008e520802395be008e56780238026008e041802380460062041ca41010711a4041cadf01072b24041c28101071604041c2ad010712e4041c00501072b5c041ca5d01072aec041c0f9010710d4041c3e701071174041cac7010710b4041c22d01071b74041c7c701070ae4335407f959201fe520807f95be01fe156807f83da01fe0e9807f84fe01fe09e807f830601fe104801a80f70e0403dc29300f70a0c16b4079957601e6559812680d30eac564400580d200160028079852601e6567802080d30014034c2ad00d30a4c034cadf00d32acc5674005959200160348005800a01e656f807980f201ee567807b844601ee002807b95be01ee03c807b959e01ee13f82d680f32acc0104005832600160cb800583f2001603c800587560016010800583aa00160d680059582001655d800588a60016002802480f32b3c03cc27f0d8101d6095807580b22b82037c18d00df064c1cc406995ba01a6037806980d201d61468075810a2b3a034c06900eb01bc03acac900eb064c03ac19700eb07e403ac07500f30e9c03ccac100f3114403cc00500f3006c03cc10300f30e5c03cc08b00f30f3403cc5eb007901d60c180758fa605ca037c06900df01bc03ac07500f309fc03cc29300f3088c16b4075959201d61118075832601d60cb807583f201d613f8075804201d65598075905e01d656f807582f601d61d58075958201d6045807589a600f2037cac900dd01ce56e8073956601ce0118ade80df2b3c037c06f009305cc024406f959e01be034806f832601be0cb806f83f201be0f6806f802601be0378073879a01ce5418073871e01ce5648073875601ce058832a80df2b3c037c06f00e72acc039c1a315bd01be567802080d301bc034c07300d301a4567407380de01ce0f3807383da01ce0ea8073832601ce0cb807383f201ce0398075940201d62818075950601d656a8075879a01d656e807588561352039c07300eb060c03ac1d500eb064c03ac19700eb07e403ac10300eb006c5644073850601ce149813c80df2b24037c1d500df064c037c19700df07e4037c1dd003500ce5638033850200ca034c1ed00d301bc034c19300d3065c034c1f900d31ebc034ca0100d32b74034cab300d101be0428adc80db060c036c173059d01ae260806b83ea196a034cadf00d3008c5414065831a01960c3806595920196129866880c32b3c030c28305b1016e1d7805b8c76016e3cd8ad6806700cc09d4051955e0062027cd0f1a59012e3cd82a88093006c12c4047959e011e2478047966a1c42022c225008b0a041be403784ba00de005803c804b0224012c34f004b07cc12e4019804a006602280198416006601b801980420066567801984fe0066021801987720066364801985ae006656f801983060066149801980fe00665658019958e)) (q (ReplayFast.packedGroup 6 0x1ce2268073956601ce56f807395ba01ce0068073958e01ce5648073802601ce00e807387a201ce1f3807382be01ce1c2807395aa01a617780698af205ba02bc04900af147402bc02100af2dbc02bc03700af113402bcab300af2b7c02bcadd00af003402bcac700af20a402bc01300af315c02bc05700d30994034c13f00d30074034c12900d30f9c034c0c700d30e1456a40578042015e41680579c02015e6c480578502015e69b8057958e015e0e780578072015e6cc80578662015e03180579b42015e2e180578686015e2c480578092015e28e805798ae015e1ff805786f2015e17280579a56015e19680579b2a015e2df8057867e015e1fe80578076015e286805799f2015e02c805795ae015e414805784b2015e7458057809a015e7b7805780f2015e55e80579566015e56f805787ee015e77f805780aa015e3b580578eea015e0eb805784c2015e1cd805780ae01a631d806982ca01a63018069870e01a6184806980d201ce08c807380de014a034c02100d320b4034ce0100d33624034c28100d334dc034c03700d31134034cac700d3073c034c03900d33664034c33100d3018c034cda100d3170c034c34300d31624034c03b00d30124034c44500d30164034ce8b00d30134034cf6f00d301e4034cabd00d32acc034cadf00d30fdc034ceff00d320a4034c0c700d3036c034c13900d3066c034c30505c1015e0108057958e015e0758057839e015e03180579b42015e024805780b2015e745805795ae015e02680579ede015e03c8057957a015e559805795be015e1fb80579dfe015e41680579c02015e14080579a6e015e6c480578e2e015e68280578546015a031c04900c70084031cac900c72b1c031cadd00c72acc031c82900c70014031c00100c7006c031c0c700c72b54031c42b00c71354031c3cd00c70a2c031c66900c71c5c031c7bd0c750126010804980b2012656b804995660126564804995ba01265658049800a012600080498092018e031806982a22b52031c02100c72b24031c01b00c72b1c031c82900c70e84031c14b0c4d00de0108037850200de009803795ba00de5b7803780b200de02a8037801a00de560803780c600de24f8037883e00de01b8069811601a2031c02100c70164031c01300c72acc031cadf00c70154031c00d00c72b04031c28100c71194031c03700c7022c0344059804201665b780599566016656f8059801a0166560805985020166009805988a6009202ac00d00ab2b0402ac02100ab2dbc02ac28100ab004c02ac6f300ab015402cc45300b3022402cc25d00b306ac02cc1a900b30d3c02cc1b1023901560d88ad6801b0084006cac7001b0d94006ca71001b0164006ceff001b0154006ce5d001b2b54006c021001b2dbc006cac7001b2b74006c271001b20a4006cac9001b0534006c00d00c73d7c031c36500c709cc031c6e300c71dac031c77500c720b4031ce0100c70a04031cd3700c73624031c33100c7004c031c3a700c70ad4031c10300c72b5c031c16100c7050c031c60700c7022c031c0f900c73414031c09900c7071c031c5c700c71624031c06300e7073c039c25d00e700e4039c37700e72acc039ca2b00e73664039c00f00e72b7c039c52900e7043c039c5c300e70a9c039c02500e7008c039c35300e7174c039cd2b00e70204039c3fd00e70cb4039c30300e700ec039cd9500e70c74039c5bf00e70de4039c5cd00e733e4039c39b00e7343c039c10100e7014c039c29d00e70464039ce5300e70d54039c1d900e7085c039c1ff0ab5018e0108063958e018e1b28063873e018e0398aca80b32af40104055804201565b78055905201565648055829a0156006805595ba0156009873c80a7372c029c1cf065d013e56a804f9582013e031804f80aa013e1718778801b114c0064047868a011e2ab80479b32011e2e180478b8a011e6d180479b2a011e2868047865a011e67c804e807f1a4c01fc379007f05c401fc01d007f00a403b403195660062000cadf0003014c000c4b90003068c000c2f50003134c000c04700030004018c45500630f34018c42d00632b1c018c00700630d94018cac1006300c401fc183007f05d401fc189007f020c01fc03f00b3103402cc08f00b3016403ac0f300eb2b7c03ac4b900eb01d403ec08500fb06f403e408f95be0ab201fcadf007f0ab401fcadf007f068c01fc3cd007f0bd401fc4b9007f00fc02cc38f00b3114402cc45300b311f402ccad700b30dbc02cc1b100b311a4541403f95be00fe563803f808e00fe01f80598eee01660d18059879a0166029805989720166000805988aa016617a8059885a01660188059810601661b2805995820166003805989a601660958059810a016635c8059891201660e2805980b2023e03e817e810b2b7c042c0e3010b0edc042c3dd01d100fe56f803f808e00fe0d1803f879a00fe335803f806200fe0c1803f958e00fe17a803f885a00fe25c803f88aa00fe029803f800200fe158803f8cb600fe15c803e8107060c041cac901072b1c041cadf01070a04041c6dd01070ac4041c65b010719ac041c7b9007f02cc01fc445007f0edc01fc45d007f0f7401fc0f3093900c656f8031834600c61e68031958e00c611b803180a600c6000803195be00c60d18031879a00c6563803186ca00c656080318972) (ReplayFast.packedGroup 6 0x2e56f800b811a002e009800b8016003e1e6800f8266003e16d800f804a003e12e800f95ae003e1c7800f889a003e0d8800f84b2003e027800f9506003e1f8800f88d209f2005c27f00170084005cabb0017001c005c1b500172b74005c04900172b7c005c013001700b4005cd3700170094005cad700173a2c005c00b001f0974007c44d001f1114007c0a1001f2b1c007c0eb001f0124007cadd001f2b7c007ceff001f003c017c01f005f08e4017c01d005f00bc019c42b09a900be010802f9b1200be0e7802f863a00be1bc802f8b0600be695802f865a00be6ca802f99f200be006802f8cfe00be700802f957600be563802f81d600be026802f9ede00be024802f9ebe00be294802f86a600be56e802f95be00be6e5802f95aa00be01780338b7e00ce2e68033873600ce6828036805f0124017cda3005f3684017c7c3005f00043134025801a00965648025802600962298025881e009621a8025804a00be04d8ad4805b2b1c016cadd005b2b24016c033005b0ebc016cad70f35001e01080079576001e56e80078092001e56f8007801a001e56480078026001e003802d88a600b6207802d886a00b656a802d885a00b604b802d958200b60128440800f0124003cadf000f0f04003c021000f2aec003cac7000f03ac003cac9000f0134003cf6f000f3d7c003c35f000f14a4003c353000f2b74003c00d000f0234003ceff000f004c003c007005b2b5c016ce8b005b0ebc016c1b1005b0284016c259005b34dc016c103005b2b04016c08b005b0834016c03d005b09fc016cb31005b002c016ce01005b19fc016c205005b059c016c38f005b1114016c44d005b00e4016c2fd005b08e4016c01d005b00fc016c3cd005b013c016c669005b14f4016c0c9005b04d4016c479005b02ac016c0a9005b00b4017c02f008f0254023c067008f056c023c35b008f017c1f4403f9b1200fe0e7803f958e00fe226803f801e00fe18e803f86f200fe2c1803f9a5600fe196803f9b2a00fe67c803f95be00fe01f804788fa03c201fcdcb007f0c7401fc379007f2b7401fcadf007f004c01fc385007f160401fcda1007f16fc01fc5cd007f0e6c01fcd05006d00e60108039957600e65638039801e00e66c48039866200e66e58039839e00e601c803f9b3200fe2ef803f84fe00fe700803f8b1200fe0d8803f95ba00fe026803f805600fe009803f88d200fe28d803f84be00fe541803f870a00fe638803f879a00fe349803f803e00fe682803f86f200fe11c803f803a00fe153803f808e00fe01f805399f2014e01480539a56014e2e980538536014e196805387fa014e08c80539b2a014e01d8053815a014e2e680538736014e01b8053858a014e4018da2807b2b7401ecadf007b004c01ec03d00a70db4029c0c100a70344029c0dd00a70bf4029c01f00a70e3c029c4690121013e564804f879a013e052804f85e6013e334804f9506013e259804f8a7a013e234804f84d2013e064804f826e0502024cab3004100de6c48037866200de6e58037839e00de01c80379b3200de2ef80378b1200de2e180378ba600de1fe8037807600de56a8037805600de0ae80379a1e00de30b803780a601c2015c02100572acc103400d95920036006801a803f007c56e400d80420036563800d81d600360e7800d80c600366d0800d8092003602c800d9d16003656b800d809a00367b7800d80f2003655e800d9566003656f800d87ee003677f800d905a0036700800d8502003669b800d9b120036006802b805600de0398037863a00de1bc8037806e013e182804f9b96013e682809c806f008401bc82d006f380401bcd89006f0a0401bcd37006f2b1c01bc0eb006f073c01bc039006f366401bc331006f018c01bcda1006f170c01bc343006f162401bc049006f00ac01bc073006f0c7401bc379006f0b9401bcd2b006f0cb401bcd95006f16fc01bc33f006f0ff401bc03b006f003401bc50d006f33e401bc1d7006f021c01bc059006f2b5c01bc829006f096401bce8b006f013401bcf6f006f01e401bcabd006f2acc01bcadf006f0fdc01bceff006f1dd401bc81f006f2b2401bca2b006f13c401bcd05006f027401bc7a3006f372c01bce77006f044401bc6f50f2100ae006802b804200ae563802b81d600ae0e7802b80b200ae56b802b905200ae031802b9b4200ae024802b9d1600ae026802b9ede00ae03c802b957a00ae559802b95be00ae1fb802b9dfe00ae02a802b905a00ae700802b850200ae69b802b9b1200ae094802b80de00ae349802b9b9600ae1bc802b9a0a0272006c059001b2b5c006c021001b20a4006c259001b00dc006c44d001b1114006c38f001b2acc006cadf001b2b74006c04d001b0154006c00d005700ac027c129009f07b4027c029009f2a0c027c01d009f0f3400fc6b9003d00ae02b802b801a00ae560802b804200ae414802b836600ae02c802b95ae00ae12c802b96de00ae01b802b888a00ae55e802b956600ae56f802b95ba00ae009802b800e00ae039802b805200ae638802b8056013e08f804f80d2013e56a804f8856013e1ab804f870a013e108804f8be6013e237804f82fe013a034c04900d30164034cad700d30084034cac700d320a4034c069159101ce02c807395ae01ce0108073905201ce12c8073809201ce5b78073806e))) (q (q (ReplayFast.packedGroup 6 0x460018011879a004600c8011806200460c1801186660046541801196fe00460168ade800f03d426a40058dc6001636e800595820016011803480070014001c003000f2b54003cac9000f001c008cad700230b74008c28700231144008c023002303d4008c3570023128c008c01500230414008c01700232b04008c4cf00230dc4008c011056d005e001801795aa005e07a80178cf6005e00b802b807600ae16e802b959200ae011802b806e00ae565802b958e00ae2b4802b8dc600ae143802b864200ae036833a802b000c00acac7002b13e400ac30d002b0c4c00acac1002b15b400ac01500571b8c1d440178006005e00b8ad48027008c009c0f50e41001e001800795aa001e1a580078746001e5638007850e001e2288007858e001e00880079592001e0158007881a001e37180079582001e04480078402001e0098007800e111a015c00300572b54015c45100570a1c015c3a300570b1c015c3cd0585000e56380039592000e2bc80038076000e0118003806e000e56580038386000e143800380da000e10e80038212000e00e80038056000e01c80038036000e228800382ae000e001803d841200f6045803d85aa00f63dd803d83c600f6539803d80120caa01dc287004d005e07a8016800f03fc0854005958e001611b80059592001600d800581d60012000c007000300041be40398002018201bc07b000d00d606f80068067001c019c001008500c615d8006805f088c003402d80020b42015c289000d00a600086c0804f000436740258532001a011c223000d008613f8006803f0a4c003401d80020b5a00bc2bd000d004e2118adc8023129456e400f833218ca006c001001b001c006c6cf04fd00160008005850e00161fa8005800e001614c800595be0012005c01b0017189c005c3a100171edc03f4005800a002e1e6800b95ba002e33d809e800b001c002c0050017060c022400594560016005800595ba00161e68005801e001600d8005875e001656b8005958e001636e8005801a001602d8005869e00163cd80058c6600160d08005842e00160028011839a00465208011959600461048011867600463d980118f6e00463dd8011852a004632880118c8e00461128011885a0046225801189ba00461c58011855600462918678801f001c007c18b001f0114007c3cd001f2b74007c5ad013d002e000800b800e002e005800f8306003e111837c80172b1c005c00b001f001c007c16b001f065c007c18f001f2b74007c2f9001f0ebc007c3bb001f2b5c007c04b001b1b74296400b82d6002e104800b82c2002e142852c8013001c004c40d00131b74004c22304b9001e56780018042000655e800180420006000800795662b7a000c00700030004004cadd001312e426c4007809a001e5658007958e001e003800995920026004800b8dca002e51482e88013001c004cac900132b2c004c77b00130024005cac9001728ac0324009804200265648009801e0026003800980020026005800994de00265388009801a002600d8009801200466d080119b120046003801186ea0046349801186f20046565801185ca00460e780118b0a00466cc80118b86004619880118686004669580119592004656e8011801e004656380118a1a004667c8011873e00463bd80118002004677f8011802600461518011866e004620680119a6e00460128011865a004656b80119d1600466ca80118c2e00462df8011867e00462e480119a0a0046687801184c200461238011807600460088017803e005e35c8017889a005e1f980178932005e0588017802a07a2008c69300230de4008ccf90023343c008c02100233dbc008c079002300ac008cd8900230074008c1c5002300a4008c08700231e8c008ce01002309fc008c82f03ed0036010800d94e2003652e800d9592003656e800d95660036565800d8ef600363fc800d958e00360068011802600461c1801186d200460dc80118976004614f801189ba00463fb801180d600460e480118e8e004620680118f420046012801183ba004656b80118162004602e801188fa058a005c00700172b2c005cac9030100065648001800e00061e680018002002e56581808003003c000c01100030f34000c0070003002c000c04d000300c4000c00115b9002e1e6800b9592002e563800b8026002e13d800b8036002e1d9800b84ea002e565800b800a002e00580178742005e56e801795aa005e1dd801786ae005e2158017804e039a008c3cd00232b24008cac70023001c008c1830023004400bc01b002f0ecc00bc275002f2b2c00bc005002f0e8400bcadd002f2b5400bc4b9002f10ac2234011809200460068011800e004612080118ff20046565801180022b72007cabb0041002e1c0800b801a002e33f800b879a002e1b2800b9582002e564800b8036002e13a800b8022002e1d08016800f001c005cac90035001e0b980078042001e00980078092001e56f80079576001e56e8007958e001e003800b836a002e005800f801e008e1d78023806a008e56b80239582008e229802381f2008e2fd8022801f0084007cabb001f2b74007c04d001f0034007c049001f2b7c007c08d001f004c007c74b001f2b5c007c1b1001f0284007c03d1581002e010800b9576002e003800b836a002e56e800b809a002e006800b8092) (ReplayFast.packedGroup 3 0x22c002c005001714b4005c6470017053c00540178046000200ac3cd0ce100160028ac880270e84564400b80162b22004c0091591004600d8ac8800f000c003c00700230f34008c01100270144009cadf00650046008801380362b22008c0110027000c009c00700270f34009c01900272ac4009cadf00650046011801181ea00460018011800e00461e68011803200461ab801180620046008801395be004e5bf80139506004e0d8801380262b5a008c011002b0d5c00ac0f5002b126c00ac465002b2b2400ac007002b0f3400acac7002b0b0c00ac297002b2b0400ac1b300090046003801181ea00461ab80118936)) (q (ReplayFast.packedGroup 2 0x165608005804e001600b8005803a00160c18005803e00160088005800e0016195800583660016565800595aa00160048005864600160098005871e0102000c00d00030054000cad500032b1c000c57900030044000c3cd000319ec000c5eb000310b4000c02f00030004002c183000b189c002c00f000b) (ReplayFast.packedGroup 1 0x4001cadf00070094001c0210051000600080038042000e56380038006001600c800596fe00160118005852e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000110000000200000100020002010000000910210000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000110000000200000100020002010000000910210000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000110000000200000100020002010000000910210000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [40, 45, 52, 56, 59, 88, 97, 113, 128, 153, 184, 188, 248, 253] 0x2100000000000000110000000200000100020002010000000910210000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 44 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
