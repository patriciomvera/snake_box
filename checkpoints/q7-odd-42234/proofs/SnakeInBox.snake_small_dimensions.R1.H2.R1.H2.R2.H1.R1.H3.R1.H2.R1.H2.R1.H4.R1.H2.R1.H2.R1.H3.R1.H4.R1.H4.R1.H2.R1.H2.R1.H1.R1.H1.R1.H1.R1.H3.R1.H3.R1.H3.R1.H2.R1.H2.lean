import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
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
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2453779 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 141304358969569) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 15033573472) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022027194524) (lf 15101321435)) (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 15704997946) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15369609413) (lf 13134568226422339960868)) (node (node (lf 10671562903) (lf 3514795) (lf 10671562903) (lf 10671562903)) (lf 11879702697) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 12684861589) (lf 14227767301) (lf 12684861589) (lf 12684861589)) (lf 855785096552431766) (lf 51133398278171) (lf 1153052362329948336))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672815) (lf 9371954918371161129118)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 136354072559706) (lf 3288703019) (lf 3288703019)) (lf 14027382981) (lf 61029808365607)) (node (node (lf 101715631349911) (lf 3211631) (lf 101715631349911) (lf 101715631349911)) (lf 12148170915) (lf 16040714439) (lf 130307900350637)) (node (node (lf 10805829783) (lf 17046683653) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 1810525) (lf 140754200363192))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 125355600674856) (lf 127004935774371) (lf 127004935774371)) (lf 175926021685296) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 138553901154406) (lf 15906250925) (lf 15906250925)) (lf 50032947060803) (lf 57731273498665)) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674136010772) (lf 1744981) (lf 16040943847)) (node (node (lf 87046200935750735069642768) (lf 14228185172) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844221098) (lf 105181121531399715324264476) (lf 1711436586065559612))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 57727649128485) (lf 139650057355316) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 15504007331)) (node (node (lf 117108525703317) (lf 3490133) (lf 117108525703317) (lf 117108525703317)) (lf 11879702699) (lf 5436448843) (lf 16712016101)) (node (node (lf 4093878299) (lf 3539327) (lf 4093878299) (lf 4093878299)) (lf 1396149973036711974) (lf 120960574849172) (lf 9372022478413690945710)) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (lf 8389107765) (lf 139103053717661) (lf 1720444884832075838)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 15436226662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341791) (lf 15101321423)) (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 130307766132933)) (node (node (lf 12282159251) (lf 3424613) (lf 12282159251) (lf 12282159251)) (lf 3691421747) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 1302559) (lf 15033171973) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 104576584825608357357895706) (lf 1007699))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 125354526933016) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 6510338081)) (node (node (lf 1812127763) (lf 3408183) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 126458870415456) (lf 3288703013) (lf 3288703013)) (lf 14027382921) (lf 13208337187768711561254)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388627) (lf 1513254010252525584) (lf 15906676941)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550600218) (lf 53332555816989) (lf 140754200363192))) (node (node (node (lf 237585) (lf 3490067) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 138549740404776) (lf 100617059360931) (lf 100617059360931)) (lf 175925887369248) (lf 6913040483)) (node (node (lf 46731190542357) (lf 3227973) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 17047568510) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 3391869) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447589) (lf 51132995624981) (lf 17114718439)) (node (node (lf 1008894837821505680) (lf 15033491552) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 855786745484361882) (lf 123709890977949) (lf 141304224653501))) (node (node (node (lf 918828892453732484) (lf 3178785) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920940892388331929608) (lf 123157516910646) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1613893) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 3342681) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745452199) (lf 7315497029) (lf 16712016041)) (node (node (lf 6241394717) (lf 1089553) (lf 6241394717) (lf 6241394717)) (lf 11437260579116744491030) (lf 1818774) (lf 16040927441)) (node (node (lf 11476983971) (lf 11275477032) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 9298167940976811278492) (lf 141304358887615)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 16644186232) (lf 99517413499043) (lf 99517413499043)) (lf 8523341879) (lf 140202833862815)) (node (node (lf 270353) (lf 3260721) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 15705210964) (lf 129205167038635) (lf 129205167038635)) (lf 15503777987) (lf 1062977070778040484)) (node (node (lf 18143619768341) (lf 3408231) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 7449862223) (lf 1639370194458083372)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 122610379350171) (lf 679987))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 138548666662936) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 123710025212065)) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 139653010145376) (lf 7315234853) (lf 7315234853)) (lf 127557309087940) (lf 131407143526567)) (node (node (lf 828750302635278472) (lf 3539315) (lf 828750302635278472) (lf 828750302635278472)) (lf 1482805) (lf 1712333) (lf 139104127590605)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 68725718605853) (lf 8523833435))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 6715398561535624495238) (lf 116560312827956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5570601027) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228259887) (lf 120410416439491) (lf 1908967)) (node (node (lf 120409073868947) (lf 3506557) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 5704818709) (lf 17114718383)) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (lf 8389107771) (lf 139103053766861) (lf 140754468831420))) (node (node (node (lf 385055) (lf 3195173) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 136351656640566) (lf 128105521160359) (lf 128105521160359)) (lf 11953868503918561476612) (lf 59930430971973)) (node (node (lf 30238247673875) (lf 3490139) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 14832738507) (lf 131407546245323)) (node (node (lf 85837127663781805736280084) (lf 11274616837) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015777091751) (lf 8120967253) (lf 15906709713)) (node (node (lf 15235113123) (lf 12215001142) (lf 15235113123) (lf 15235113123)) (lf 139100906021037) (lf 53332690034767) (lf 140754603065534)))) (node (node (node (node (lf 1597587) (lf 3260675) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 17046839422) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 140202699612367)) (node (node (lf 1319057) (lf 3309875) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 123159932829786) (lf 129205167022243) (lf 129205167022243)) (lf 13893165251) (lf 1892455)) (node (node (lf 2214797333) (lf 3178861) (lf 2214797333) (lf 2214797333)) (lf 3959840787) (lf 13893198023) (lf 15906726093)) (node (node (lf 4228112407) (lf 16643981317) (lf 4228112407) (lf 4228112407)) (lf 833265998702641304) (lf 122060556427418) (lf 2039929))) (node (node (node (lf 1122439) (lf 3293453) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 102265856147496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019321196232862) (lf 141302345474209)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 138553766936676) (lf 12684992683) (lf 12684992683)) (lf 127557309087880) (lf 1071984270166769830)) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (lf 1387141674136125476) (lf 5704933443) (lf 69826438291535)) (node (node (lf 6509830175) (lf 12214919222) (lf 6509830175) (lf 6509830175)) (lf 105015911276715) (lf 68725987057693) (lf 68727732019261))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 8486322024707295297670) (lf 126455917625396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97322144410151951708749891) (lf 15369789635)) (node (node (lf 99516339626131) (lf 3342673) (lf 99516339626131) (lf 99516339626131)) (lf 7449468971) (lf 981897982156300482) (lf 15638257833)) (node (node (lf 981886983818403986) (lf 3408255) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163456660) (lf 14765695172) (lf 140203773485263)) (node (node (lf 3422871587) (lf 16644104312) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 123709890928797) (lf 2089087))) (node (node (node (lf 1302673) (lf 3408169) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 119859250413626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 13134568226422340206660)) (node (node (lf 87421443301523) (lf 3342687) (lf 87421443301523) (lf 87421443301523)) (lf 3288719401) (lf 14832738501) (lf 131407411962059)) (node (node (lf 14832345243) (lf 12214255621) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 189122443116568) (lf 17248886961)) (node (node (lf 55528088969251) (lf 14228267092) (lf 55528088969251) (lf 55528088969251)) (lf 851282596235411612) (lf 69825498701855) (lf 141304359002361))))) (node (node (node (node (node (lf 286739) (lf 17249067233) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 15301640209) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 123710025195727)) (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 136351925076026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15369674949) (lf 128108474425541)) (node (node (lf 12282175639) (lf 3195235) (lf 12282175639) (lf 12282175639)) (lf 11879686313) (lf 5436465227) (lf 1071986469458690218)) (node (node (lf 14832345237) (lf 14228168788) (lf 14832345237) (lf 14832345237)) (lf 855784546461073558) (lf 52232909905947) (lf 1153052362061512880))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 116558433779736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672799) (lf 1843297)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 138553095848026) (lf 3020251173) (lf 3020251173)) (lf 15637995717) (lf 61029808136231)) (node (node (lf 101715094462601) (lf 3285391) (lf 101715094462601) (lf 101715094462601)) (lf 12148170899) (lf 16040845519) (lf 139104127639757)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 53332555817045) (lf 17181909176))) (node (node (node (lf 9739988966106397196292) (lf 3260687) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 126455112319016) (lf 100617059377319) (lf 100617059377319)) (lf 175926021685280) (lf 1153045214564843680)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 139653412798566) (lf 12684992677) (lf 12684992677)) (lf 50033081278531) (lf 66527500754985)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447603) (lf 6241820755) (lf 17114718443)) (node (node (lf 123705863954585) (lf 14630469639) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221082) (lf 123709890978005) (lf 14020088513050138345532))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 10920688686960707141640) (lf 102266795671606) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15235342531) (lf 15772442819)) (node (node (lf 117110136316053) (lf 3178841) (lf 117110136316053) (lf 117110136316053)) (lf 11879702695) (lf 5167996997) (lf 136904835899561)) (node (node (lf 6241361947) (lf 1089543) (lf 6241361947) (lf 6241361947)) (lf 1396149973036711958) (lf 120960574849172) (lf 16040960233)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 9298167940976811344076) (lf 1720444884831944766)))) (node (node (node (node (lf 1204357) (lf 17249018081) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 1916945) (lf 95119098552483) (lf 95119098552483)) (lf 8523341883) (lf 17114603743)) (node (node (lf 927837191354318982) (lf 3178801) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 123159530176596) (lf 129204361732267) (lf 129204361732267)) (lf 56630151012419) (lf 128108474179749)) (node (node (lf 12282224791) (lf 3457381) (lf 12282224791) (lf 12282224791)) (lf 3959857203) (lf 7449731147) (lf 1941613)) (node (node (lf 2214846491) (lf 15033475168) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 104576584816600607743361050) (lf 1007667))) (node (node (node (lf 1220741) (lf 3178761) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 126454038577176) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 6510321697)) (node (node (lf 5570224147) (lf 3424567) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 15705309280) (lf 4094042157) (lf 4094042157)) (lf 15637995657) (lf 13208364209916567142438)) (node (node (lf 720660063086346376) (lf 3359091) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824099) (lf 1712335) (lf 15906676909)) (node (node (lf 14966579355) (lf 10200743943) (lf 14966579355) (lf 14966579355)) (lf 94905178115550791936065562) (lf 68725718605909) (lf 8523849851))) (node (node (node (lf 368657) (lf 3522835) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 139649252048936) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 6778806339)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 15638257893)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 46734814781461) (lf 16040911055)) (node (node (lf 1008894837821472912) (lf 15301640199) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1548349) (lf 121510733455565) (lf 141304224522429))) (node (node (node (lf 253969) (lf 3211553) (lf 253969) (lf 253969)) (node (lf 10920940892388331913224) (lf 125356540198966) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 55530505150531) (lf 59930430972003)) (node (node (lf 7822230220957683957892) (lf 3359067) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226795) (lf 7315628109) (lf 1908905)) (node (node (lf 4093878293) (lf 1187973) (lf 4093878293) (lf 4093878293)) (lf 105015777091763) (lf 1622166) (lf 16040927409)) (node (node (lf 12013854883) (lf 12080021521) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 9298154428528259072156) (lf 141304358756543)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 16912449553) (lf 125905692565667) (lf 125905692565667)) (lf 8523341871) (lf 14967070927)) (node (node (lf 401425) (lf 3309873) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (lf 1695943) (lf 1044961022799544484)) (node (node (lf 1677910037) (lf 3424615) (lf 1677910037) (lf 1677910037)) (lf 3691405347) (lf 14027448519) (lf 1639378441399271468)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 121510733373595) (lf 1666398938913718322))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 139648178307096) (lf 56628540153895) (lf 56628540153895)) (lf 860289795624386718) (lf 141302345490641)) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 126459138850916) (lf 7315365933) (lf 7315365933)) (lf 114362498449544) (lf 1071984270166999238)) (node (node (lf 828750302635262088) (lf 3252619) (lf 828750302635262088) (lf 828750302635262088)) (lf 33538661834789) (lf 15101206733) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 12080021511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648939) (lf 68725987057749) (lf 8523833403))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 8486285992611741450374) (lf 119858847760436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644342851) (lf 13060754226330580041762)) (node (node (lf 86321931657363) (lf 3195211) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 129206509461699) (lf 15638257833)) (node (node (lf 837756402579759250) (lf 3539325) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 51132995510293) (lf 140203773485287)) (node (node (lf 2885984291) (lf 1916935) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 139103053766813) (lf 140754468700348))) (node (node (node (lf 647199) (lf 3227941) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 138550679928886) (lf 97318121808009) (lf 97318121808009)) (lf 13758931139) (lf 59930430971941)) (node (node (lf 30238650343447) (lf 3277149) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 15906480331) (lf 131407546245291)) (node (node (lf 10805813403) (lf 11275378728) (lf 10805813403) (lf 10805813403)) (lf 105015777091735) (lf 6510256153) (lf 17248919761)) (node (node (lf 8338730055520019054755) (lf 12482723857) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021021) (lf 69825498701915) (lf 140754602934462)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 140202699612319)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 125358956118106) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 61029942616163)) (node (node (lf 10330320810210796666888) (lf 3195245) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 92484965266054652776169490) (lf 14966972619) (lf 15906726061)) (node (node (lf 6375596055) (lf 16644087928) (lf 6375596055) (lf 6375596055)) (lf 1116994424628740264) (lf 999920078253801626) (lf 25233924200))) (node (node (node (lf 1237127) (lf 3326221) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 116559507521576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019320927797406) (lf 1153045214564942032)) (node (node (lf 12013723795) (lf 3375425) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 139653278580836) (lf 15906218155) (lf 15906218155)) (lf 127557309071496) (lf 1071983720075411622)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674136125460) (lf 5704933395) (lf 69826438291503)) (node (node (lf 2214830105) (lf 12482723847) (lf 2214830105) (lf 2214830105)) (lf 105015911276699) (lf 68725718556749) (lf 68726792364093))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 15704948788) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 15369789603)) (node (node (lf 117108525670547) (lf 3375445) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 1053955576194228418) (lf 16712016101)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 120960574849172) (lf 140203773485231)) (node (node (lf 6644097059) (lf 16912449543) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 139103322218701) (lf 69827243663455))) (node (node (node (lf 1433745) (lf 3424553) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 123157785346106) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 13134568226422340206628)) (node (node (lf 100615582834835) (lf 3375457) (lf 100615582834835) (lf 100615582834835)) (lf 3288703017) (lf 15906480325) (lf 131407411962027)) (node (node (lf 10805813397) (lf 12214902838) (lf 10805813397) (lf 10805813397)) (lf 855785096552530086) (lf 189124053827608) (lf 1153052362330144976)) (node (node (lf 29140078338083) (lf 14630469649) (lf 29140078338083) (lf 29140078338083)) (lf 1135011022429913260) (lf 69825364451407) (lf 17249067261))))) (node (node (node (node (node (lf 548883) (lf 17249050873) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 15302008932) (lf 55528894341157) (lf 55528894341157)) (lf 4228341815) (lf 140202833862875)) (node (node (lf 1433759) (lf 3244331) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 130307497681093)) (node (node (lf 100615985488019) (lf 3375461) (lf 100615985488019) (lf 100615985488019)) (lf 797232803100295312) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 14630469637) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 104576584825608357357961290) (lf 1153051262549885104))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 119856968712216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 6510338141)) (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 139652607492186) (lf 4094009387) (lf 4094009387)) (lf 13356277897) (lf 13208364209916567371846)) (node (node (lf 88520954912905) (lf 3309935) (lf 88520954912905) (lf 88520954912905)) (lf 12550856883) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 14966595743) (lf 1187847) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665770) (lf 53332555817037) (lf 16712007864))) (node (node (node (lf 11342651529) (lf 3293455) (lf 11342651529) (lf 11342651529)) (node (lf 127005338443943) (lf 15704850472) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969645944864) (lf 1153045214430625952)) (node (node (lf 46732801122323) (lf 3490115) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 16644915320) (lf 15906218149) (lf 15906218149)) (lf 1486230763086635074) (lf 66527500738601)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740197) (lf 5704933397) (lf 16040943823)) (node (node (lf 123705863938201) (lf 14630838362) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 123709890977997) (lf 1711436585126035516))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 10920940892388331929636) (lf 116560447045686) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15235375299) (lf 15772442787)) (node (node (lf 117110136348821) (lf 3227993) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 7315497035) (lf 15638241449)) (node (node (lf 2214830101) (lf 1106053) (lf 2214830101) (lf 2214830101)) (lf 1396146124410372118) (lf 14966907031) (lf 17248936173)) (node (node (lf 12013838499) (lf 10201735192) (lf 12013838499) (lf 12013838499)) (lf 8389107741) (lf 8265136760400524181660) (lf 1720444884026638398)))) (node (node (node (node (lf 1335429) (lf 1157564759124410592) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 1917073) (lf 99517145063587) (lf 99517145063587)) (lf 4228309039) (lf 15101321375)) (node (node (lf 1187857) (lf 3211569) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (lf 1468216364241534982) (lf 130307497435301)) (node (node (lf 6715326495144419672198) (lf 3539301) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187619) (lf 6375989319) (lf 68726792429645)) (node (node (lf 2214846487) (lf 15301640197) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 104576584825607806998102042) (lf 811091))) (node (node (node (lf 1351813) (lf 3211529) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 15704719384) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 12986944728738600452128)) (node (node (lf 3422773267) (lf 3473719) (lf 3422773267) (lf 3422773267)) (node (lf 7315267629) (lf 136354475212896) (lf 7315267629) (lf 7315267629)) (lf 15638077637) (lf 13208364209366475784230)) (node (node (lf 828750302635278484) (lf 3391859) (lf 828750302635278484) (lf 828750302635278484)) (lf 12550824083) (lf 15101206735) (lf 16980484301)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 94905178124557991190806554) (lf 51133398294557) (lf 8389615707))) (node (node (node (lf 630801) (lf 3178773) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 100067638165556) (lf 127005875298467) (lf 127005875298467)) (lf 4765294659) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3211591) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 139654620758136) (lf 3288719403) (lf 3288719403)) (lf 129206375243971) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 3441021) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 6241820741) (lf 16040911023)) (node (node (lf 1008894837687255184) (lf 15301927012) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4094124085) (lf 139103053766869) (lf 139104127525053))) (node (node (node (lf 385041) (lf 3277089) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 126456051843126) (lf 92919941079177) (lf 92919941079177)) (lf 55531042021443) (lf 57731139264549)) (node (node (lf 7822230220957885309060) (lf 3391835) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452267) (lf 14027432139) (lf 16712016041)) (node (node (lf 6241361941) (lf 10200743941) (lf 6241361941) (lf 6241361941)) (lf 101717107957927) (lf 14899789974) (lf 17248936145)) (node (node (lf 15235080355) (lf 12080783412) (lf 15235080355) (lf 15235080355)) (lf 103916399665309) (lf 9298167940976408625308) (lf 140203773386943)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 16912621692) (lf 125906229436579) (lf 125906229436579)) (lf 8523341855) (lf 17114587355)) (node (node (lf 663569) (lf 3162419) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 138552693194836) (lf 129204361715875) (lf 129204361715875)) (lf 15503843527) (lf 1062975421309026468)) (node (node (lf 2214797335) (lf 3457383) (lf 2214797335) (lf 2214797335)) (lf 3691405331) (lf 14966989007) (lf 15906726117)) (node (node (lf 4228112411) (lf 1916933) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 122610245001371) (lf 1859763))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 98967321215016) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196298414) (lf 123710025113761)) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 15705342052) (lf 11879686315) (lf 11879686315)) (lf 1044949476048404616) (lf 1071984270166999206)) (node (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 1843409) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 12080701492) (lf 1318945) (lf 1318945)) (lf 103916399648923) (lf 53332555767837) (lf 8255135803))) (node (node (node (lf 9887797121271134814212) (lf 3293461) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322021408760414342) (lf 123157382692916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5033746499) (lf 15504023779)) (node (node (lf 99516071190675) (lf 3178833) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 129207314800843) (lf 16712016103)) (node (node (lf 981871590655615122) (lf 3359103) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 12544200348022960848916) (lf 131407411994831)) (node (node (lf 6644080675) (lf 1917063) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 123709890928845) (lf 139104060407996))) (node (node (node (lf 647215) (lf 3162407) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 139650191573046) (lf 101716168319113) (lf 101716168319113)) (lf 14295802051) (lf 57731139018789)) (node (node (lf 10256524826167014998022) (lf 3211615) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8781505959783715651750) (lf 14027432133) (lf 130307900334251)) (node (node (lf 10537361557) (lf 12080021509) (lf 10537361557) (lf 10537361557)) (lf 105015642841255) (lf 8120868889) (lf 17248919729)) (node (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 53332690034719) (lf 1153061708313116862)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 98966247473176) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 17114587343)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15503777987) (lf 57731273482279)) (node (node (lf 88520954929301) (lf 3309933) (lf 88520954929301) (lf 88520954929301)) (lf 12282405043) (lf 16040714443) (lf 139104127639781)) (node (node (lf 6375858207) (lf 16912449541) (lf 6375858207) (lf 6375858207)) (lf 1116994424628740248) (lf 120960977551514) (lf 141303956185273))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 119858042454056) (lf 96218610196643) (lf 96218610196643)) (lf 4228358193) (lf 1013431976714698912)) (node (node (lf 12013756563) (lf 3408193) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 15705358438) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 1908841)) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387137825643986964) (lf 6107586627) (lf 1648378493358686254)) (node (node (lf 6509830173) (lf 12483354682) (lf 6509830173) (lf 6509830173)) (lf 105015911211163) (lf 68725718556701) (lf 1711436586065690716))) (node (node (node (lf 1286277) (lf 3424537) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 136351522422836) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 15772475619)) (node (node (lf 117110136283283) (lf 3391829) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 1053962173398212802) (lf 1908965)) (node (node (lf 2214830107) (lf 3473791) (lf 2214830107) (lf 2214830107)) (lf 30239992635415) (lf 14765695124) (lf 140203773452495)) (node (node (lf 3422904355) (lf 16912539772) (lf 3422904355) (lf 3422904355)) (lf 4094074925) (lf 139103322218653) (lf 69826438225983))) (node (node (node (lf 1695889) (lf 3457321) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 125356808634426) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 13134550210374361710628)) (node (node (lf 10268893331) (lf 3408225) (lf 10268893331) (lf 10268893331)) (lf 11215841098488869093392) (lf 15906611405) (lf 131407411765419)) (node (node (lf 12684894365) (lf 12482723845) (lf 12684894365) (lf 12684894365)) (lf 855785096552530070) (lf 1794139) (lf 1153052362330144944)) (node (node (lf 55528894275619) (lf 14630920282) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429913244) (lf 69825364451359) (lf 141304359002337))))) (node (node (node (node (node (lf 548899) (lf 141304224751841) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 15435874321) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341807) (lf 123710025195679)) (node (node (lf 1695903) (lf 3260715) (lf 1695903) (lf 1695903)) (node (lf 1342097980676988962) (lf 139650460008506) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8412670172895966150788) (lf 125909316706469)) (node (node (lf 10671546515) (lf 3391845) (lf 10671546515) (lf 10671546515)) (lf 1466419) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 8117414157133615939732) (lf 14630821978) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 104576584825608357357961242) (lf 1007715))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 123155503644696) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309471) (lf 53332690051105)) (node (node (lf 5570207763) (lf 3359031) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 125359358771296) (lf 7315234859) (lf 7315234859)) (lf 15638077639) (lf 13208364209916567371814)) (node (node (lf 101715094446217) (lf 3342703) (lf 101715094446217) (lf 101715094446217)) (lf 12282388643) (lf 1712209) (lf 16980484325)) (node (node (lf 10671579287) (lf 1105937) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 140754200363192))) (node (node (node (lf 6198790635083801870468) (lf 3326223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 136350717116456) (lf 127005875314855) (lf 127005875314855)) (lf 175926021586976) (lf 1859683)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 16913350780) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 15638257893)) (node (node (lf 120407060603027) (lf 3375485) (lf 120407060603027) (lf 120407060603027)) (lf 99517816152213) (lf 51132995625029) (lf 16040943791)) (node (node (lf 725166411895472272) (lf 15033171975) (lf 725166411895472272) (lf 725166411895472272)) (lf 846779546229620890) (lf 139103322218715) (lf 141304224653533))) (node (node (node (lf 1679533) (lf 3522845) (lf 1679533) (lf 1679533)) (node (lf 10920940888539839889416) (lf 119858981978166) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1017924579749298371) (lf 8634112179769926238370)) (node (node (lf 6641530511650192507012) (lf 3277145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040468655) (lf 6241755205) (lf 2040041)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 1396149973036613654) (lf 1818822) (lf 17248936169)) (node (node (lf 15235063971) (lf 11274616849) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 9298167940976811344028) (lf 141304358887647)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 16643981329) (lf 125905424130211) (lf 125905424130211)) (lf 4228309023) (lf 140202833862863)) (node (node (lf 139273) (lf 3244337) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 126458065109076) (lf 129204227498147) (lf 129204227498147)) (lf 1630403) (lf 1062977070778040516)) (node (node (lf 1253401) (lf 3359079) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 7449731143) (lf 68726792429613)) (node (node (lf 4228128799) (lf 15301910628) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 122610379350219) (lf 811059))) (node (node (node (lf 1613957) (lf 3227913) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 136349643374616) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 141302345490653)) (node (node (lf 5570256915) (lf 3522871) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 138553498501216) (lf 4094009381) (lf 4094009381)) (lf 14027366537) (lf 131407143526599)) (node (node (lf 828746454143238280) (lf 3424627) (lf 828746454143238280) (lf 828746454143238280)) (lf 6863008549520194945170) (lf 15101206733) (lf 16980484269)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 68725718605901) (lf 8389615675))) (node (node (node (lf 368669) (lf 3195157) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 102266661453876) (lf 127005875364007) (lf 127005875364007)) (lf 5033730115) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 3227975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 139654889193596) (lf 3288719399) (lf 3288719399)) (lf 129207314784459) (lf 16712016103)) (node (node (lf 120409073901723) (lf 3473789) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 6241820693) (lf 17114718415)) (node (node (lf 1335331) (lf 15435874311) (lf 1335331) (lf 1335331)) (lf 4094124061) (lf 121510733455517) (lf 140754468831452))) (node (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 15704965174) (lf 101716168335497) (lf 101716168335497)) (lf 55531042086981) (lf 59930162520101)) (node (node (lf 1237015) (lf 3440987) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 13758980293) (lf 131407546245347)) (node (node (lf 6241624093) (lf 10201636888) (lf 6241624093) (lf 6241624093)) (lf 101717107957911) (lf 14899789974) (lf 17248919785)) (node (node (lf 12013887651) (lf 12214255633) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 1826911) (lf 140754603065566)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 17046683665) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 14967070879)) (node (node (lf 1187977) (lf 3227955) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 139652204838996) (lf 129205167055019) (lf 129205167055019)) (lf 1892551) (lf 1062977070777794724)) (node (node (lf 18143619751945) (lf 3539303) (lf 18143619751945) (lf 18143619751945)) (lf 3959840803) (lf 16040730831) (lf 16980484331)) (node (node (lf 6375596059) (lf 1917061) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 122060556427466) (lf 1851570))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 100066832859176) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196298398) (lf 141302345490593)) (node (node (lf 12013707411) (lf 3522875) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 136354743648356) (lf 11611234469) (lf 11611234469)) (lf 127556637982856) (lf 1044962122311188646)) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (lf 29140480991253) (lf 6107603027) (lf 1957999)) (node (node (lf 2214846489) (lf 12214255623) (lf 2214846489) (lf 2214846489)) (lf 103916399583387) (lf 68725987057741) (lf 2072701))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 8486322024707362447494) (lf 125356405981236) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644392003) (lf 15772459235)) (node (node (lf 117108257235091) (lf 3211601) (lf 117108257235091) (lf 117108257235091)) (lf 4228243499) (lf 129207314768067) (lf 136904835915945)) (node (node (lf 981886983952629915) (lf 3383707) (lf 981886983952629915) (lf 981886983952629915)) (lf 846776247694688404) (lf 121510330671253) (lf 131407411994799)) (node (node (lf 2886000675) (lf 16643981319) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 139103322218709) (lf 1153060608667254972))) (node (node (node (lf 9961593105864873607174) (lf 3227943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (lf 15369543875) (lf 59930162274341)) (node (node (lf 10256632915856673923078) (lf 3318163) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 1450033) (lf 14832771277) (lf 130307900137643)) (node (node (lf 12684861595) (lf 12080685108) (lf 12684861595) (lf 12684861595)) (lf 105015642841239) (lf 8120967193) (lf 17248886993)) (node (node (lf 29139809902627) (lf 14227767313) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 69825498701903) (lf 140203706269886)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 100065759117336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 17114587295)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 15705260122) (lf 1417261) (lf 1417261)) (lf 15503843527) (lf 61029942616103)) (node (node (lf 101715094462613) (lf 3342701) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 14966972615) (lf 130307900350669)) (node (node (lf 10805829787) (lf 16912523388) (lf 10805829787) (lf 10805829787)) (lf 1116994424628641944) (lf 122060489179290) (lf 17181909224))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 123156577386536) (lf 100616656707747) (lf 100616656707747)) (lf 4094042145) (lf 1153045214564941984)) (node (node (lf 801725406134829203) (lf 3440961) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12685025453) (lf 136354877866086) (lf 12685025453) (lf 12685025453)) (lf 50033081294923) (lf 66527500755045)) (node (node (lf 10404368998033204142098) (lf 3506553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 6107586579) (lf 1648386740299874350)) (node (node (lf 6509830169) (lf 14227767303) (lf 6509830169) (lf 6509830169)) (lf 102816351084699) (lf 105180088500219139439820828) (lf 1711436586065690684))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 57727649128487) (lf 138550545711156) (lf 57727649128487) (lf 57727649128487)) (lf 15235326147) (lf 15504007363)) (node (node (lf 99516339658901) (lf 3424597) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 1679437) (lf 15638241449)) (node (node (lf 1946378261) (lf 3506559) (lf 1946378261) (lf 1946378261)) (lf 11437260579116744491030) (lf 14295793812) (lf 140203773452463)) (node (node (lf 6644129827) (lf 17046683655) (lf 6644129827) (lf 6644129827)) (lf 4094074909) (lf 139103053717709) (lf 1720444884832075870))) (node (node (node (lf 1302663) (lf 3522857) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 126456320278586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14295867589) (lf 13134568224772871192612)) (node (node (lf 100615985504407) (lf 3490145) (lf 100615985504407) (lf 100615985504407)) (lf 11879702701) (lf 8707854109071898132676) (lf 129207851638955)) (node (node (lf 14832378013) (lf 12483338298) (lf 14832378013) (lf 14832378013)) (lf 828762948696850582) (lf 52233044189211) (lf 1071986469257216176)) (node (node (lf 29140078370853) (lf 15033171985) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022429847708) (lf 12913153249393756454942) (lf 17249067257))))))
set_option maxRecDepth 524288 in
private def p2453779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e8641388a4973f24dc4a5889d0679238618e838506fd209641288e0973b238448088a291bb252c46e4b9b87261e925ccc90b11412e5e27e85e8972b24d45c9c95712a92e464878934971f18542b74b8d903604fa5c5c5a70f812e26324867c970f24a449e4b85902222041434b8386520c9c00e4877926621da5c0c3a5116320a44584b7f86162df6012802306792dee24184ba96f31c743e84b778c1a190a5bac4970d6d2dce42088cf9266233a5b8c7490f052d065a0889c910f14dc4c0481b90ca206c443828696df0c741c4837e96db1b3c5b5c80b0f3d2da624b856a96cf21945b2c923110d2d8e18583d706712d861848233067a2d7e354889b121f255c4874b5d8c9219ea5a6c4f116990446184895512b620a4410889b117622ac19d844302220d8a5adc6930d2213ec395806896a714845a94b598ebe14840454b5785321c225aac7410e112d4e179808a96a31ffc3f74b4f8cc20072379c6f315552d3627987ce96970ed42cc4b498cb61e5a5a3c74f168b1fec3f74b43920e2d064a58936967f289c0658a54967b24a448a4b0b86722c160fa86948de72c2c5588b050de61bf437f8297053228044e4898b164e022c28c84d30a3615bc00e80bb0f2d2c9e216861f0fed2c2e5938aaf0de62c1414b8299052228044e4898b0f622c2c54c84d709aa133c00e808b00d2054419685d3165d2cee060833c964f1bcc582829705320a4450089c913161eac3d68ab11532135c26a84cf003a022c0348b2702a20cb42168b37830a0f0a597c3c3165b06c42cc4b278de62c1414b8299140227244c587ab0f5a2ac454c84d7165a0074584c1510b31242e411890a960f08cc1b046f3960a0a5c1488a011392262c3798b0715621eac3d88aaf1532053c0a8814901162c0439180690e0217442918596960f1bcc5828297052228044e4898b16122abc3d68a99029e05440a48b2d160e2c040348597162f13f43804b09960a1bcc1df8b17165e2c1437983bf16121bec3cb4b09960a28044c58179077a1c8c14b89c90e022c043fb814b164d1bce59b8b05162e2c242cf8a990f622ac43d68aaf0de62cec3e387ee96772c5c584859f15321ec455887ad155e2ce63fd87d0966f2c242cf8a990f621d0c5584b358d4a2cc624485668de72cc43ea86f30fed2cc61dc8b2f8faa1bd43cb4b09960a0a4414b8b0915321eb45578b170f622ac45978b3116671c5c3804b318de61f9c3e84b2f8f2a1bd43e887eb07852ca61dc8796961328044e4898b0b3a2cb455887ab155e2c242e98068962f2c1414b8a0113920edc58b8ab116522abc3d68a990b3e2cb630d861901152ca658b8ab1160a0ebc5944b2b8cba1e5a594c7fb0e861fc2593c61d01152c96376879e96331af43cf4afd8012081457e4b17960a0edc1488a0113161eac3d88aaf15320fcc5924b098ba21672582ca0113162c145848795078e2c5c58c8ab10f561ec45578a9907e60fc4592c59d163b17440344b19962e2c145848795078e0f2450089c9131610b42158b0701161c145918aaf0f5a2a6430c859e962f2c145848795078e0f2450089c913162c2c558842d0856022c26484d5162d2c265828a011392262c5848ab1164a2c1c3848b1d078e0f14195832d1632007258ec9c914022c245588b25160e1c243818b0513162c8c58e8aaf0f5a2a6426a808b08562c341e44b2596122ac45828a011392262c21683c507920cac196801d163a1c1c5918aaf0f5a2a6430d859e96470fcc3914b1d9402262c26b84cd162f2a643d68aaf07e60fc40344b09960a28044e4898b0f561ec45578a991612135c58583c7161b0cac196801c96171eac55783f316192c2638387230ba61672582ca011392262c5848177160a053c0a88b0116222c1c55887ab161a2abc3918b0a96231c0c38482c709e601a2582cb0902ee28044c58a9916221eb45824b09940227244c58b0902a202e4196814502962a641e087b10f5a2ac4557842b0e46022c58585190a3615ba58ac4690abd2c2650089c913162c0458e814f02922c2400e832b07822c5438187090e461354557808b0f562c5a58ecb1d02aa05e454c87ad155e2c8638b87d4963f123c2b54b1d95321eb455787b11562262c4e48a01028210b40d581a70e460f04585832b003a11842b74b09940227244c5814f02922c0c26b87230e122abc3d58b0896370bbc0f94b199402272426b84d31532022c3d88b1788562ac258ac1a9140227244c582f301161d6428e8ab116161eac3d88aaf153205243914b1195321eb45578b0b1402262c0bb83f100d213c45884b138e861c0a588ca990f5a2abc3d88ab1161f1fec3e74b0d9402262c3d587b1155e2a641f884cf00d12c2e50089c913161c1c38286630cca00740a8814b15321ec4584cab1160f1d6c3ac808a906720fc40ac055102a20ca582c723155d203e40780089607198c26b87069603198c332801c95ff002457ec055101e250c4184afb86c22be649a8af792ae229a57ac83d12862352391c7250e4601a2579c4d515e318642cb4ad78f2a2b5a577c41b0fc12bb61f087be95d7125c2b34ae989a2119a573c235046e2b9600480771026251441f4ae3907e01da570c7bd15bf20844a64add88be11743804adb871604c256cc1030ad52b5e12386b695ab03742af4ad381c6157a568c02b016a05d40a9807900d1) (q (ReplayFast.packedGroup 6 0x34e64a98ba1067120864108d1d11b617bc2d0807d00f218bc3108591142a27c450c87ab00f601e421d8c3d12aa20a44a387c107960f841e889ed13ea34de18f83c29a67038c0994d31988a1f02410cd331a3a236c50a8821142228643d585ef0b42027404d879b0d7a34c469ac7850f061c2c39b87bd188a1f7a698c8211a3a236c6984d339a3a236c50a882114321eac2f785a1013a026c49a89371052207c4aa89490fbe1ef439b870b0f0234c6317880c902320443cd4821904234be37387a49043347450c88db142a1eac2f785a100fa01e402c805707120e3420089ed13d20f843e08947129a20a4410895512121f7c3f187370806102c4fa83251a5e202c3108591078534be04e809b0f3e1af436787810db628243858ce1140934b65958a089a572ed447e4d298132025c081838f0261236e46d807d00f217342eb86209a4f00745a783270f2d34962bb89e496af19945ab4d2386120ce2690c0c11629347e06e83569a3b015c02d860b0c2a17a468dc7fb198934561cd80e3073d33861018b5c91b7016c02b88db0c1618542f248db99c227e446d8a011a2a283268bc2030cf9345668b8d149a331bec1e44d178ae21b9c5084d158e2e027404d8785100a3422689c9f513e20c941e14d11813a026c4028d0f8d9e1e0a686c70b0cf1342e24b8a0896e72dcc03b4d098ae22842683c09d012e341624b86d50971340e2b989e49a03032c19e4cff84661a9a46dc62f11b633f65f68a1099f7104461e8cf986c233de4ad8cf5927622aa679c95b19e324ec48948db91b62862677c7011419236e30089fd0f6227e429b862f19c217bc2d0809d0136236c41488eb12aa161c61e87df0fc604d44f887370806102c4fa832507861f343c04ced8cba1c02675c717141933a641489551879236e672893511b6027404c80970f361af425c84bb0aca11a409580c10aa9339e081813099cb15d44f24ce380ae25ac081810901d1338602d80570bda18042f54cdf8cae283266ec0170032199a66dc23313d133166628a0c99b32c045064b4f935225ac32f8b4e99af0c7466ac6550f2d334e3c187850e921c9c5048cd18d7e2812667c4030fc533361e587c09997080c1a04cc9871227c2663c1f10f2d331604e809b0e861c5c3c04cc38e6e1dfa660c1e70f2d32fe1c987a0997b2d0c33d4cbb849a1aea65cc24d0d6d32de2e387d2996b136c2cf4cb388162eb2658c6670f2d23062218827904e2302657c31106c52b7e56f8908995b0e2418e8350995716842b04ca986c2329e12e8440994b10141b14ca388d21582650c70b0fa9327e11986a8993b0c84191801c902725144094c9b837e1122419c83300ed2dc604e809b00b601643a48b710e6a1dfa64cc2af0552112264bc30906c532560dc840f088d324e1c982829923031c19d4c8f879a110a646c2290d4d322e18583cd06712dc604e809b0ff62dc2644c6d90d652b86418805490232b8449c480f9022203a643c3e10f813216065833a990701dc39e884511ee2492468c94311a10ff622e84ef090d0fee1fe806307f532063e987d10bc22fc263fc649157e1d045624c7d8f561f044a3882912aa2bba63dc0bb021931e63a6824b0d6931de5a684d898af127c62b4c7589fa01a42ee873498e7127463886b30ade1d343a5810b011531c600d849d0d661adc3a6825098df13e42434c6d8e9a1e0a635c05900b6027439a878498d319543494b1d8ba62c72633c4950d65319636886b490fb08a4133482390fa208c452c93d0f35211e45288470f35318e3d88c3c98c31e14173877a98bf08f413f4c5d847e0dfa62dc60918b3124c2b64c578e961aca62ac4830ac5314e161806898a301140974c4f8c8e08a435a4c4d872a1e8a625c3950f41312632e8b74988f1ef4622cb93128d310e3a18b5098831a3c3e38558987f0f845c54c3d88221f8a61dc90f120930de61b8990987318a42234c379712263261ac6570f2d30ce10d86df0a0f195c38a86908a0b14142834c31892e12e2423c8271281207603b881d108d30be1eb83a6985b1e543814c2b82a2167a614c3090679309e1c487a4984b0fbc3ea4c2382a20f22610c72900d121fe413887e983f1c543bf4c1d8e721f7a43dc93b10f5306e1c68c198dda1e9260bcc110f8130563b986969713009c0128b889827120c3474bf18e5a2fc2608cadf113d303e32486a4981b19243544c0b864a10a41e14c09892615aa603c61d180b1d743f74c03892e1aca600cb9311f52ffe177808a97fb1b6c3cf4bfb8d9e1e7a5fcc4890d492fde1c487a297eb227445e45078a0e1f7a44ec94b11392fce3008568920f252c4834bf18e5e01a25f7cbdd0f352fb6373879e97d717bc5f4c4970ad92f9e23f855897cb229c4ab88ba97c7208449c4be18fc22f7e34f879a90bf250c42f4bdd927224ec45f4bdb8dda2e6a5ecc1b108752f5e3f185110fc120fe03b813f107e21864a2886097ab226c5e9c82912aa1f8a5e8c3ef07852f3e2428068979b0c741c4837c97970f443e04bc9904621f25e3c7931136255c4954bc58c262f0e26a859e978311e42ac4bbf8e6601a25dec5ef0fbd2eee3a487f097731f045dbc937176b252c4a44bb38bde1f8a5d8c7ff0f3d2ebe57b889a975b17cc3f14bab8a6a190a5d4c60b0ad12e1e5c3887c974f185c2b74ba589ae167a5d1c5c30b31) (ReplayFast.packedGroup 6 0x1ffc5f64d9f8ffe2fea5ffc03d17fd36763a8842b0fe1366e18087510f0532066408d99805600bc2af4d978db61a5a6cac30b0612298a6c0c4310c3e1fca6b8c2031ae233826bfc9d9011535ce3248abc907b250c41e4d7197320ce26afc45d09b530ee3528c3b0cf1351e015818117e134ce015802f0ac1349e185833899fb10a41c14cd98ff21fba64ec7ab0f79307e2d08bca961b0c941c14b0192d626a464e4939813a026c3a08c1e91bf24ec46f4909877e1e5a42ec93b12111fa649d885c86eb0dd450887e9100a0dd467e47e9927227c450a88210b4215a407787e913da2c0458689f50f5e10144aa4b0d8b4220c44f888210ad203bc2b3896b13522c34230859f0776351c50c87ab17c310444aa4b0190620dd45088939104215a458087e912d626a45f080fd19b12f862b4809b012e01ec03c805912d626a403e805b021a02cc2af8569002e159c3cb8d830cae19741128259094609f41cc87a48fd320c458085c314020dd450888210ad224e403d8079135201f402d8d3313ca043463d80b917c228643cb8d830b3e1be43fb87ef0fd210ca5f0c569017227c403e805b1a4e100c20d8be113e9349e2b480b901de28544f887d900f601e403e805b087606fc5f089f507a20c4468bc44317ca0d8a5f0cd4d07921e5c5c1c6ff0b3d2c0641083751422027404c805700b635c42f6495586123654643493986ea28444108d7306ea2844410805712d626a402d85a10bda15a42b38d29021224e450c895501ce157c22d8b8319b12556418882106ea28442b3807900ae25ac4d4807d00b62fdc18e87e90f2e054c5808463196924e650a87ab1a52349c6978a0900ae25ac1c4838d13da039c4f48c870abe2534234893b1ade242450288af8c921b0468b48ab97061e5a453cd6f14090dd66bf8375106220842b4810313ca15dc2ba8a010b8627e21bac82115d627c41ba8a190822229c0778d80914f28244f88375143228543d5882100f601e42d0843b0ad222ac4f88d9713ea1eac04e809b0f7a1f04643870b079627b46af893906ce229c4578957118624d44b0879b0fc21af466149399412026c04b8229046627a41c886eb050122ae4a689471276255c455893912aa2f841b34d9797960c446cac94d19ea0d8a6a4c8c3115d0dd668d83751042200c6a4437591b60dd26c1c019017232d21bac821142a015c02d85ed06ea1e6c49b894b129216843f78bcb1b050dd635e8d9314121d241ba865d18050dd65b8865506e9364e35f8d6d14090dd65b88797104201ec03c87490d8e1fdc3f786b50fd20dd42194d918dfe0f1a6c7c6ff0791363603c80571b1702f40a94b8392d626a45c14d89863a1e5a6c3c3250f2d349e4b589a9093a349a6c2c96b135232743cb4d838fd227d26c0c8210ad135fe41885c70b9a28046bbc57113f1359e1b1878b0fc1357e03c89a9021a31ec05c83c299b333643cb48319042027404c805700b620c42f28d5f0bd520c64108aeb10612cd63fd87490fdd20c650488311669358e5ca87de906335dc5088d63140a1afc41885d7140227f441087cb0ff628642f989fd0f62359c662cd690fc52cd66bb8a111412358c50286490d7e20c42eb8a0113fa208459a8cc5143135f61978796966b1ec42f98ceb0fbe256c49d89131669352e6a585689aef35dc5f64ceb813a026c6754d7b81de15a26bccd2913c935de40288319042027404c805700b617a4321880b142220c435e809d1ac6281404b8d0b8d7e342a6a8c09d01361c2c6a8877e9063208404e809900ae016c2f48643106234b64058a109063208402b805b0bd2358c5028a150b42027404c864313fa1eb44d2808d12ce1e6c49b8939129624ec401894912b6286464387bd0f822f2c4f6870f0e1a0f2c1f289f500aa283418f88311286359c41e87e10fc614442fe80770e7634b26bacbcb176f2edc3cd4d639ac6015c02d85eb0dba2dea6b9c09d013235c640586429adf1b845bd4d6d8d7a2dea689c4030822102c6894d6b8fc235a65ca879a9a17342c25c4d67880601e402b8411081627c44fa83250786055405c85689acb0c8c3cb4d639042027404c805700b61c9c50686571abe17946b0c6dd1825357e40486429abb1c9c04e809b100a1b6c3c24d5b93d20e444f64d5988161f826abc3cd06160cea420c84100ed355627184c49aa71b1c3474ceb8e6e33ac3c04d518e8228326a7c7271671334e04e809b0d7a334a6a4c8db0fdd334667b836291ff240447f47e980b6015c3f488030bd120a632b881f863e1e5a3f4c8031a8e20844d4896b0fd21e5c58683bb1a911fa602b805b0bda351c21489f10fd2100c410809d012e2d44508881f0f361af42b38497097628242418cd0903f015c02d85ed141a24dc40f8949126a20a44538795142a20842d089a900b2015c4b58b0102a2167c37f83c7079610043e080dd0f16352c05f4d4d8032054465a4d4b81de0d8a6a4c59f09ae28326a3c82111b61fda699c099012e0e546994d458f0e1aa26a1c70b0d2135063d783d70f812f2e3d78bca96f7027404b8b7a9a6b1e2c1b04d1d8e161e0446dc743141920864108d1d11b6285450c85ef0b422fb450887ab013a026c69a86bd0f3624d449b8829103e25544a487df0f7a1cdc38587809a6b1eac04e809b1a6934fe3248c9e9a7b01e44d4811f0166043269dc7c10406))) (q (q (ReplayFast.packedGroup 6 0xfc01d856a9ccf399c5404e71837e18b2737c7ad153d39b655585a7153d39ae7318e6988161f8a733ce6114dd39960d581529cc730f45314dad805a36b2730c41b0fc534fe55d8a4b158634fc53a4e5f805a00ac1aa4e5d8cca396e19087969cb31d9c3b787009caf1ebc3d58a869cab198c3cb4e5388ea12ca728c65f0d65393e1a9835906420882197c00b001a0cba726caa70aee28a2725caa70b4e2a6a724ca6b139a2932723ce450bd21562722c55f030615624e2c8210b9627126f5c10906f9370e3d687af14f135c615a870298e723ac2d3892e9383005c19189c098e30cbc01d803d07012786032815293bb00b4015835893b300fc01e86ba933f078c4cf49d5943a0e3c52649d18cae1c0c34881ef133d27361018b62939329ac1c78a28938b163c2e789a700d1270606e89bd86aa0d4c161822093731b543d249b5861626c61018338935b101422049a98cae11f426b8466934f1c0415d8708933f0adc10f496586221014119836117ca11024abc20116b9252e3608d70928b197c63949438cbe31c200ec983003924ce4bd89329263267c498492f931624ba496c99b125924ae4d1892a9247265c491491b92ee246a481c96f120524064c9890091ef263c47b48f192e623c2476c97f11d923ae4c388ea811725ac04548e592d6239245cc969117100e60148038927700b46f540478052011a010c08f00620082045c9650115005600a808a8027004c04540118022022a00ec9c1003924ce4dc801c9263277400e492f93920072496c9d9003924ae4f0801c9247275400e491b936a0072481c9ad003924064e8801c91ef273400e48f193620072476c9bd003923ae4e2801c91cb26a400e48b9934e0072040c081003901fe03f801c807f00fc00e403d807a007201cc0390039020e041801c807700ec00e40559172015203bc8f700ed215647b8854906f248c41b481992462062004c923001122464918890908b24cc42248179266205a469c93311c921ce499887290b324cc42c485192662142417c933105d194e4a28652918b251448d48c3928a234a441c945110521c64a28870909f2514427431b92860c6a440c943110121d64a18874909724ec42548b7929624b2459c94b11d922664a588b29093255c424489792ae23aa0b8c8c302e102c646180b0912b230c45b44599202116241dc9011075219e48088f08f2724c43c9484b925e1e4a424c92b0f25194e481865288b3231422c431b912a0c6a422c8970635210e44c831a82e3219c0b840b1909602c241dc849016101de4228076906f210c03b40559076015241ac83500a9206641b8054801320640044817902e002261dc649187531ce00a8c7298e300546384ae7806a2b9a6d9c6491b6531ae04d8c6a8f4f0e5c3d34ce1864e370a5e8c31f17a1334e3608ce098f31fec6694b598cc231e25aac03f16b103d601980f495df19745aa42fd81260bf20e0c0910381034601180d0891b1ecc5774207804a081a104c025041103de01980f6847700d411d4239806a08e2238c0370919010e0138470804300840214529812a14a2067c023019d390e3d58aec9c831eac3f04e3f8dc21e926f5c2b71bd524e6363893898df00bc6374c7b807631ea073c02b01cd03a601580e881d700ac075430581360c120e3c099038d072e04c81ca808f00e402341cd813207325a9c03f16a5043601d810c84af00f412b4251807a0942076c02b01d9089e0168226839302640e44255807a095212cc03d04b1094e01e8252890f00bc2434225805a0892110c02d0441088e0168222843f00b410f4ded805637b26afc4ef1abd0ff601783fc9c7b06fc2214e3b830a17b471cc067080138de26a85969c6b184c2cb4e33893e1aea718c4d50cba1d543804e2f808a12e2716c4930acd38ae02281329c530ce444fc93b113d389e10c86909c4b125c2584e2389021a5a710c949126d387e0d583c29c3b1c6438d80689c371c8c3e84e1985220f0241ec83d00ed385e15d829c9c2b182c3f94e138d460d82708c5b91c1f0fa43e04e0d85be0b741b04e0b884638262fc87e29c0f031c1f4833a9c0b05b419d483980aa23dc41c4e038e161a52700c5a7151137fe37187a49bfb1eac3df4dfb8c922a32409c813001137e62f7856e9bef03bc6fac4890ad930b661683c0919324cc4644df385a20b3c1b04df1852e0f026f7c0c10675231e4a288c69bdb02d40ba80ea9bd7078c1124de983d607a41e04de78f5a169c3de4de5808a12ea4a4c94b12921efa6f1c2b70781378639b87f69bbf1b643d24ddd846a19443534af595ea01da6edc2990781376618f83c09baf0f2c6eac1f50671374e23b868e9ba317bc2b34dcf891e159a6e6c6150fed1e9e37687a69b9712043474dc987920f040bb8b1098431cac6104dc7848e0dea489c93b12261a9a6e2c31108360e9a6e1c24d070537062e687d31a6b16642cb82c702ee2d340344cb9835a10de0d88568886b10dc04284349253198465c49159226245449d892912b622b469a87e09b7f2d0419c4dbd8bc2177c0344dbb8bb61774034427784ee09d425d4db980ca019c1fc4db7895615aa6dac1b1087136ce35f879b17221aa26d8c35506a206040744daf87a22a026d6c02f0d2536ae188840506c136a618387969b4f1ba465f492d925a1e4a6d2c20f0d21368e0d685689b43) (ReplayFast.packedGroup 6 0x3ab44c38bbd14c2294451a8a551daa15c452e4ed594aa294c2f98a511da715cc3cf87a313aa1b541888a59046633ea5dec9871d5a0c2c76d8a8b15622abc51f8a990a6e3ca45568f31154e3b4c44d8ba1172621244a086470f361af436185751552289c6018f350e6e2ef2769cead151628fc54c8f31154e2ac41858f331e3e2a642fe85fb0bde2a2c51f8f31154e14dc4ff8989138e0c2c06280cb144e3cdc4ad8f350f3624dc45b8aab1da63b5439b86cb0fc22aa420e864f0ca22b9279aca3f0d7a1b0c55486551e693cde51f8be310961e6c32386bd0d862aa479ac49718061c9c3a686b70ada1a440f0810304a13cce7568a8b153228fc7988aa7156239a44ad8be30f361af476a8aaa9e6314dc18586c50f3624dc45b86470c922aa455584970da23cbe3a086b29e53261c76d8a8b153214dc7568f291e5b2ff45534f2b912a2582794ca3f061626d444d88490c922fec5544f1f86760f2c5bc8aaa9db7261c7568edb152e2a9478f8f278ae22b3278fca970a6e292c78f8f2597fa2aea791c57314653c7e185879f136a226c42486491de71b3c5614edb930e3ab476d8ef31e3e17cc790c57115113b861858ee09e3f15c478f454b867a1e342a5867c9e3f3b6c54a8f1d126a2e4c7344f1d8f361af436286c3151a2a3c32a849718061c9c3a686b70d1e1a4423b81e1003a094478cc3290f2d3bce7568ef315462b2c2f98bd51e1f2ff455c4ef39d5a3c3c77985f315122a8478c8f149e3715cc5124f198be617bc1858573144a1e8c2b4838f01de299c20583631e2f2ebc4da4f118ad615a424e84990c4202141294f0f92b222cc4ad830b07463c3c5498aa10a6e168c2f9884b0b0a191c25e8bd5156e2b14769871d0fa21f3c383818505720bb42f2829b09f2078c34a4f0f9e1e17cc7888f1597fa2a6a788c95b113e26d2787cf1117aa2a6c7878a9e9e2714e429d880e9e232f544b0882712b222cc44c895b113e0c2c20583cd1c7a0e9c693833b08860e942208b7d026e04ec0fb81ff01220be41438889110a215441c80d10b4a14dc2c2884b08ae205c4e589d31e1f1b6c76a4edb94763b6c786c571148d3b6e51e8a3b0b4614dc2f989af12e20c2c20583cd0fc6256c4ac896119ea212c44c88b3104e0e9c1d285851c7a04ec09c81df08ae286c40988570f4603d44e4c38f06c628da4c3cead130e27245578a99154e29541858a3f15622aac20589b5079a2f5444d88b117260e9c1d287e10b060a1439b87171092191c3814d7b8bde35ea4e4c9871d5a3b6c4e48a3514ae297c52985f308161f8c4ad896119ea209c7868a5d0d8a3c12786c7a31e1a06fc4ea8e9b04662fec52c4f0d93da110c1e58c809e1714fc40b4f05881633124e4cedb130e3ab41858f0513923b6454d85f308160f343f1895b12c2227c5f1882706723bbe777879a9db31b1476c4f078e26015448f49c99d5a3c1c54d8ab70be639a43d1895b12c2227c67a882708160f3471e84411a4e2724784c25d1d353c1e7568bd5061617bc2f98aa10f4615a4077840b136a0f3444d889d15ee22f41b18e3d14ce0e3c5124f0586163b6c4c385411d5a290451e8a450be6102c1e687e312b625644b0889f19ea2f8c44c8827074e0e9471e813702763c14523879b0d7e1af4521865d1dd53c1650d83cd06161e8c1c784411a4e0cec51b82a91be607f45c24f0382062da2780ca07139e20ca77fc2031a413b6e4c38a611db62fb45664edd993626b4519838f14e93486483889d0cfa348419e4edb9576292c7438ed98f3624dc44e89b4930f261c76d4ed79dee1a424fec1030ad1261e76b8edd0be6261c4fe8ed915453bf629e88b69df708c41168ae49daf3b5c76ec9a314323b745674ef9879a0cea77bc1f519153b6e557898b1db5358e6b1879a9daf2ff476b8ac71deb195c38a8d609daf3b5c6cc848316f615646de87330d2e0b0c3e84ed78d7a3bcc4ad8be30f36266c5088ed715893bce7568e689dcb0f345218ee51de3322c777c26108813bb632a8eeb95d62da46018523035e1882774c6930d1e0b1410f4ee78e4e1dea772c79b157d3b8e081837c9dc30f4c76fc1ff06713b7676b8ac89db7280476b8aaa9db32a7c76bc71d1dae36f43e74ed78e66195c3e882c305721a54381870708fa147463b4ed38cae1c7438087cf0fa22d347694ed58cae1c743e787d10d1e13e4769c1850bc93b4641389609d9f0be44194ecd8db61a42765c41b160d3b264ad895912c2227c44c88271d8f0cec1d38e3d08860574051818b1d8b04fc0688ec390a2218a760c41b06c53afe17c8b8581a22e144264ebd883e10744194ebb81a200244294eb98d7a19ea75bc38f0f453ad609d8afe9d67214441a4eb193fa0054008801311d53abe18588b69d5b1ecc3da8aa49d5721644204ea9864e094a753ce611d4b22dc4ac4ea38c9222da5eac40b17aa26d2750c86115c526d61e689b49d3f1ecc3d88a789d3b1ecc7354e9b86220d8274cc28b0e093a5e55685a715413a5630e861f00293a4e28a851f09713a4673984630ad53a3e20283d108813a3614c8dc89d1706ac0aa4e899562169c5524e8795761b145254e85984201a424286949d070bb417881f28497092c35d4e8194e22a0c7308acc9cff0a6470e87029cfb38743804e7b8112146c73cc709134e0a6a73bc6d10d6539d63d78a809ce7)) (q (ReplayFast.packedGroup 6 0x20f44328f5f1a821efc2dd85bd15c22e0677082a71702226a7afc30b129a251c44f88b1130e0e9a769ca3f06160f5c5568f47154e3b4c49b8935176a22645c987bf074a1f8438582850e6e3bbc3818aaa9da72ab451f8a0113161e6c35e86c30aea2aa4513865516d2315c7818c03020203f44a1874d002600ea40dc57d06160f5c2d98d41129a251c44f88b117260e9c1d287e10fc60b642fc85f71036279c4d78d34903725342be83d705b2227c40d4dc1819a0cfa40dcd271dc2261c0fb881a9a6b2b8c430898786163d3419d80c5027d0f4e1d1898707a629844f68a5f1a6a37045284d3594be295451a8f8514ba102c3d98ed30bde3e1c4f689771a6a2c742e985d107463adc7af8a4d0ad21cdc188848d19a303bc6684f878ae628727c2c57114a93e0e3688c029e1f15a40778103195e2932764c64d0c96204a1e9c98707460f4c5578a011d9237045454ec9956228fc4ff89c70afa3b2476a89b51e593bbe32b8aaa9dab0f3420587b30616226c4588b93074e0e943f087e3032e0b6428888f9903a23e42ff4ec9947e2ac41e6840b0f662ab47a38aa71d92322c76a895b12c22f8c4138eee9dab2ac43d98a3f08161f8c2f787e10e6e0f345568f47154e28044c583a31daa34d43e88b1d057e1b743be4ec9955a226c5d08b9312821f8c2ba879b0bde3cd451343d39d920f4c5678f0f1f0315cc5184f7f8a7214ec4094f7d8cae1a427bdc1e905353c3e3d98a49061615c4565840b1ee626d47874f73913622745c987e30bde15a4779810314e53bce454895906c635ec3f143d39d92261c1e987b31e461ecc77943d387a60c2c7b98ef314663d861e68f609de73dcc5258571159a0c2c5fe8eb70f3e2aec53a89b511362bdc1b082331de53dce2b88acd0ae628cc75b8f6b880a29d27b3c327065224aa7b2c08f012609aa786c2d305ba0992229c453116d3b567b58f6687a715f41e98f0d1eca17e42fb840b1daa1f847bd85ef1ee53dee18583cd1ec215c47b4c30b13ae283c7b4889b15ee22c41b18f799d5602a41d34f6986163d3419d80c51ed132a649a894115ee209c6544f6993ae283c7558f6911513aae1b18e0d1d5603d27b9c30b08160f347b085711ee328bc7b7c9fd14e13da644c83a71e6e0e927b2c57d1daa39a27b1c3cb0fa53b564ad889f1dc23d341858961104e256444c840b079a3d5422083a7074a349c19d82f91da935e66bc89f087a70f4c7b28f6906160e8c7b58f710bde1f747b98f6f116a3d8c3e983cb074e3dde09a85989eeb18a42214f639ece1c2c18585d3079a252c7b18bf09ee70e8c39b87d10f9e174c1fc82bf0dce1df27b8c3d31ed23dbc4ad8e689ed33d4410183a31cd217bc7b58f671ed13dae02b805906ea0fe43e94f679ece3dac3998b1d1a693dae7b38d350ba63daa7b4c3a30fa21f3c6dc85d307f21f4415f87cf0ba60dd41e587dd0bde080c39b83a31ee2227445e8e3d1ed13dc63e882bf0f9e174c1ba83cb04061cdc18583a30676032c7b4cf690db61df27b4c05f1ebe28a27a8cf51083e3da27a8c57d1ea13d967b28d5912b63dbe44f8c8a9ecb3d946ac4f6d8cae265a7b2c3d31eca17dc2fc840b12b6227c7a682030afa3db44b08827079a110c0488ea10e4e272a7b6c95b113e3d344ac889903fe07dc185857d0fa20f2c19d83a7074a031409f886516ca2584413844105f20a1a7b2c7df12c2209c7b2841f1ea93dae3918ab49ed325844138f549ecf263c38e89969ecb15f41e987df1ea3256c4ac889912c2209c7a84f6397f6264a7a8c89f1e9a0c2c20583cd0882349c19d83a7074a0be417d81f7018a2e321e9c9e912e60f4c2f78d35163a174c2e8830b07463d4439b87dd079a3d7c50d8f61819638f45facbf506753d7e2b48567020203f40a9859f0a32118426d8e731ebb1c8c7adc6651eb30a3c3814f5192e627a42be89e7135e0f4c2fc85ef1a6a2c7414f840b1ea21f821e9c40b0fc6258441389591132256c44f83cd081626bc4f3857d1a4e3d541e98f509eaf102c7a887e29eab0f347a9c1b908850f4e1e9830b0546102c1d24f5192b6227c7a68961104e256444c830b08160f347508441074e0cec03a8f4f814604fc432889105f93d3618583d51e73033419d4ed5818a074c5c64ea192c2209c4ac889912b6227c185840b079a0e9c1d2833b0882028c09f82cd1d413b264c383a31d921ecc50c8f39159d3b264c38bed1d923b545674f4b802a004401e4f498676057c1d34ed5959629242be8ed49e53195436386909dab284c4ed840b1d8e1f843f185110bde17e47a4879b0d862bac5604ec987463b244d18a1914962a5c56685cd0fa61f3c69a83cb058e3d1c55d871d1e520fe2764ced5152628ec4df89f71d9217e42fb8f1d1e9324dc4a0889d1132209c799c30b08160f347994f4784061b144238d269e8b080c3404f439e7e256a7a0c203156d3cfe44f8f3d86763cee060855c9d8f258441389591132256c44f830b08160f347634f399b822a5a79bc2d9107d3cce19d83a7088238f422180a302ba0be40688851108134d63e98d350f9d3b26185857d08160f3476487e29d8b028c7624ed5874617343e98ed50f9d3ca60bb81810b3a158478fc51b1abd37062e687d30f9e0b1c6998dc11db606040348b4d0b3a02d47324edb8b9a157276ac2c7177b15740c083f8930f) (ReplayFast.packedGroup 6 0x206e3d9881b1cd127461428702903717bc7ca85ef0ae227f451743d387460f4c72b881b14c2274452a8a530b4e32ca4e8c81b07a60e8c72b8a6114aa15f478889d112b625644b08cf5176a22647e98feb149a16e42db8fbe9fbf0f643df82a707493efe20d831113d625d43cf8fdf15c20f441b1885f1f7e37127f5c8271d6e3f8450e4fdf87b21efc38786db14ad274640d83d30746395c5308f1114aa3f7c52a89d1143a3fa65e58953104e3f827f1c70f12ad3b061888ec09fc3102c7e849d19d6e293420d8e61091a17bc4e88bb51e593c4640d83d30746395c5308f1114a23f844ad895917c62ed45e585a11fc53f962bb8a1c9fc729747f18a351e0a1b147f24fe3946a17bc3cd86c31fc53f8640d8a5d07a60e8c72b8a6114aa15dc7f04fe7874a0ea418c813e9fc72bac52c4fe1943a3f845da8fe31cd13f967c48a569fc717bc4fe8a4d0622106c7794fe194aa2f2c7efc6251cd13f7635e86c50d86295c7d38a589fab1b0c1198afb95f61e6a659cfd514a632cc52a49d18f821ef41ec83db13a13f564ac8fd3976a2f2a788ca5508163c444a38bb517261f8c2f78f2d1f0d3f461e88e3c9e5b27f452683111de53c467888a549e2b27b400880150026246a4e8ca550bee17e438589eb136625d439b8f1515c620543868a5714b61b6c32b89d10f2d3c5639b873b14b2296c32e86cf18053c462d98bca930f3a6c526481b87a6206c78a8a4b130e3a246a0894d113e273455d8fbd17fa2b324c3c987156131c6081838106fa0c9c1948f1118e138062d98e009e2b206c1e983a31cae3c5451f8a3d08163f2a78ac81b06160f4c1eb83a31cae3c5454c840b1e5a226c5d088b11726254c1d387e30afe3502796c40b1e5a2a6418583d70746395c5568f47154e3f4c7e88d411fba226c4588fd49fa325344a38be317261e6c3f086bd0d861cdc7778fd09fbb0f5c1858fdb867603047eccd411faf16842ae4fd597260e9c2bf87e29fa72ab41858a8b0b5614dc6a0894d128e2f8c4258b930f36191c3f086bd0d861cdc7e8cc0315513e9e32a8c129f433bbc3484f1590360e8c1e98e5708163d247e58985138627ec7d08fd115423c5444d8ba11726254c7d387e29e2b3f2c4e68f149fa30f5c7a3879b15361af43618eed15393f3e0bf81329f9b28a45358f0315653f2e2d385f31a8231143f14fc3871e38fa7dfc193015204fa5c0cf47157622be1858fc29037206c5c08a4b06160f4c1eb88af129a227c19d89cd157603047c88a96915f2a5c5258fbd159a0f5c6a08fbf1142242c54b85a10ab211a47c48bfb157622bc5614fc58c921b0433e4fbf8b423e927deca9706160f5c7a38abb1f8a0f5c7a38abb1f7a2a5a7d2c30b1e790b5e16b82869703206c2be83a307a6395c7d28a3f081620fe4ff8989138e0c2c1eb8fbf155a2e044a68947113e22c45c9833b074e1f843f18bd702be028c6a18197107d2e0618583d71a821efc2758b810b7e058c0b683a71f930cec7e3c89f116916fe2df881911e53efe545830b07ae3d1c5538fbf1f8b253444f8fc386763f060608f909f7f2a2c1eb8f47154e3ef66a08fb38b423e227d2c81b0afa0f4c1d18e5708163e947d94fb5802623c27d9c97113ce0c2c1eb8f491f661f8c4ad8959113e2ed444c8d27067635041d383a50546074c05185b71072206444488651f6a04fa7d9cf49135e279c18583d70bf217dc7d9894d128e227c4588b9306760e9c1d287e101463cda7d2c3a31cae3e927ddc01312593ede5388f99145d3e967d2857d06160f5c7a48fb71e870c2c1eb8d410b423ecc7a187e29f7320e47dc4f4986160f5c7a44fb99da622247da4fb7929a251c44f88b11726349c770833b074e0e943f087e303ee028c16c85f917193ed603882869f6718946a04fa586160f5c7d28a651f623d26708894d128e227c4588f489f6327dc4c0857d06160f5c7d887e312b6256444f8cf5176a22641b18d41074e064c2db8ed29f6326fc4fb89810afa0c2c7d38faf976a3bca7d2c9bf13ee26042be830b1d8e1f8c7d28fab1f5b38446088e069f5717dc2fc830b07ae3e9c4a68947113e22c45c9833b074e0e943f08fa981863cda7d3c5f70bf20c2c1eb8d410f7e16dc5c0881510722b8c48e8fa70fc2256c4ac889f11323b4c1d34fa786160f5c16c83a50e2222d444f89cc97030c2c5c04fa586b615f47cb85ef1f473b1c3f14fa186160f5c49b8935176a227444c8b931a8238441d387e30b6e17e47694f9f83a60a8c1434f9d95be1efa7cdc00301a13e662f789fc9f2f29947cac9fd14453e4e24186969f23120c2af4f8f820604ba7c6c65d1f053e2624185589e4b11f42ac4ed386163b8419d88190146219409f481b87a6206c5588a4b130f16cc6a0894d113e15c44e68f251599206e1e983a31cae102c40d8a3f1da6261c18583d71f121f8c4ad8959113e2ed419d854f1a813e2618583d7032e0e9c45a889f1e5b273479649879da628fc2be8f8913fe262418583d71a86261c3f04d4386160f5c39d82d915562aa41d2865d0d9e22d444a889f12a6349c4e687bf03ea350c5534f89947e27fc4c489c70afa3e227c5c30b129a251c44f884b11620e9c1d281df050e013c0ff813f018a0cfa7c4c30b07ae3d7c5eb898792b6256444f8bb511323d347708d41074e16ec4c3885f15c13d7e18583d7106e)))) (q (q (q (ReplayFast.packedGroup 6 0x3b164f189fd13dd3afe608833a9d4315cc4fb4b8585460f5c3d9830b0a822e142f985f908163a847a48f43129a251c44f88b106763b141d34ea18f663d0c67dc953104e3f42638c38f1a5d2e162a087b308163f2c7d1433f8046009419f49c992b6256444f8bb51fb50b5648e8710854702c43d9830b1d4229244f389af08160f3416a8a3b054617bc2f985f71ec2286c4fe8569146e03bc7798363113a22646a48f4d1e6e25843f042a3879a102c4d789710f660c2c3f1895b12b2258467a88991166209c1d383a51dda0a1450d82a3147a14dc2d1813b0272212c2c2864703be12f422b8a451026215c383871d1482192452180f5139226e2151c9af13ce15f418583cd0f66102c3f1895911320e944b0882712b6227c6938f5505463d5a16acea114920e8c16a85ef0be628f42e685690b3215740d380b90ca603840a942d58a823a84058840b12e61ecc1d187e312b625644b0889f104e3bb450d8ffd147a0b5451b838f13fa31c4081856b19723b9216ac30b0f660f342058899074e04ec09b83a519f6349c19d82d503ae0a8c5c24ea181621ecc18583d31d7e20144ed8a13152a102c1e68f6114623fbc2f985f90bee3dcc7cc8f4d14e63a842468ef311323cda7f7c40b1ec228c41e687b317aa1f8c55c895b12c21b6c44f8cf5104e349c220825d1d363ea65398f69871e1e927aec38f13713cc62058f609d7f1ecc18585411e623d7455185f308160f343f1895b12b2258444f8899104e349c19d8ee1074a0e9c776844103ee04dc09d8ebe9ebb0f4c40280b09e6719743ce86b506da1e5a798c5410afa102c7ae8ffb1426276c2a087b306161f8c5eb85ef0bf215a40778f31146227f453983631de63dcc57b889911763cca798c7b30fc617e45eb87e11426276c2be830b079a3bb479888bf117a227c44c8c9106763ea41d24f5d881615f42a087b31eba3fec3f04f5d8afa15043d983a30e6e3fec2e68d330fc617bc2cb85990aba1564277845d0ca6038406b8ad102a60164043807f1eba357a7a8c55d0ca6166278ec51909b53b5e7f7859681630f4c05887b7101932ce38a868e90ab214406840b18162256c44f8be310aa2abc51f8aad0f361af436286c3154e2aa432a87271dad215642a83d3016232cc5498acb148e256445987b306163c747b48aa10a6e168c45b85850c8e12f45ea8ac5156e1c743838701133e1d9c3484f1d816221546598a470f663d445494cb3996615c454a4cb392b62f8c65985711e392156058900110aa291c5508fcd0f66283c4eb854112c2209c4ac889912b6227c1858ee108160f347aa8f33074e0e94693833b00ea04dc09d81f71709400e2448ad89fe316a47f84fcd92c2209c776c40b18830f3471e4855a00202c44ad8be310aa29243cd86bd0d8a1b0c55c8eed1581215605890010aee1504620885514793b9628f862090ab258441389591132256c44f87b30616102c1e68c8b074e0e94220833b055204dc09d82cd05fa034442a8892988302c44ad8be30aee2584413889f07a61e6c35e86c50d863f346208a6d08363b92620c6c30d8a1af467a830b1882102c7ff83629f9b256c5f18961104e227c1e9835b1882102c7724ef1879a3bc2620cfcd0caa120c62050019ffa02c27ffc0ef16d13ff62be85411ff71ecc76340b1816228fc7ca85ef155a3fec534841b15d632a45544ffb8bde262c55585670ad2123c0848e731ff30c9c7fbc6650f2d3fd6329855c9fe70c9c5a44ca1879632827f8c1370b0d02c63d980b11cd13fbe0d5859c9fdb20dc4364f35849e1aea765c4bd0e012f7e124837a8ca705d405a80e6816302c43d9830b074617bc2f98bdf15962a842e68599026a3b2c3298f3186160f3471e83a7113222f2329c5f3154217bc7db8653113a3bca765c5ef0be62a842e6859908363edc538810f0ad23b2c2ae4bdf8aee2f7a765c10902ea039a5efc5ef01622f7c5248a3113fa2bac5398ac1083632a636182330f362be474d4bdf8be617bc18583a3195228f450d865313fa2bac44d8ba1146e290c57b8941083612345ef8360995317bc3d98ca90f361b0c2058ecb15d62a72765c30b074617343298599113604d44588e81879a0e9a654c5ef06160e8c49b8935113a2bdc3298a2513fa2bac5338ecb1539194e2e68d330ab215742cc8597018205d405a815308ba13bc19d808700f20f2c26d87230fa903de1858e8081631ecc3298aaf155a39a454585750bde2a2c6548a990bf617f43d98a3f1e622a9c29b8a2713fe26244e3830b1e6a1e6c49b8935128222dc57b864708161f8439b8feb15521cec32886a10c9e2b8c42083611026216409d80c501ee02c27f5c6cb180532a651385ef19513cde185833b074e0e9406281971e6d32a62be89fd14d2106c51f89ff138e0c2c1e68ed5191626d46548aa71e6a1e6a329c6531ed23e563d98e689ed317cc544857115413c4638e87d49d030f54702481b89d62052329c7b30746206c3298e611d0215c453246539e223e542fb85f90f660c2c7b48a9513ee26fc5498a650836123478e8937126a227457b8eab06c63a6c7068003000a0284055823315c60cf445b82030ca53da62fb85f90afa1ecc2b88a71083612341e68f6890373e5440d4fd383ee0cf27dfc71d0d293e562b985771525324618583d519213d861858f609e23291c659c5711475) (ReplayFast.packedGroup 6 0xc941b7897f0ad235043199070a0c336644c18307001e00340058397071a0f8419d889f129a41842d085ab0b6623ac4c586010b3240645f950718b66262a837c1b50c7935161198d44a0db0e544b7506b826604bc0d081c8a0d336642f250678e86265a832c0cd20c711bc2368afea0c3003c006800b179623b418f891b190e1eac3ff89a2a0bf1a544c7505d9092251a82dc51b0b3941664c590579b3215cc4c15055834a0722829c70f07c61f12828c7210e3e01a2827c0e306a5413603280630e69412e37384baa0930fd41fb806898a71f443e78691030a314a823c363208b35243c9504382921672820c7150ef540fe29a84b8a07b080c525503b87860ae41e450399a6e0f1c1758e16a06f086c348503587c2080c81750338c8e401433c50318f2e02dc195803ea05f217444f902d8cf640ae3c78338a05310a41e050278f5e1bce3798a7aa04b28040098011125d2bf60fe8afc9e5f1974797502387ce1c3c3df50218c9a0c3445b501f87120dea80ec5a10ab1406e57b884906c60d8432780f101e62b9a80cc1a70219405e32f866112454056286819d15c5404e1b182db06c9381e708878b1c0d4046061830f06752f3e2ae855f030a2f3a807c045096d39e63ca8e78a01b1b143cd500b8026005401d50098bf63072803c6c30f3540162348558a003202c5f64ffd8e2e2b127fdc5370b0d3fbe05980e69fdb24dc3cd4feb90121f4a7eecf9f07492d065a0833a9fb715d450d4fcb8c0227f20eac1d504113f2606288169f7b065c16c8ae29f73193c4254fb18a9e0cea7d6c4eb1f5720e416a4fa7912a254a7d1c13b026e03427d0c0c11ebd3e2e2e1855c9ee718343048f4a84cf080c1334bbf8e622efa7a9cf650406280a410cf530132027441086449ebf175c2ae483b8a6e0c2c062813b10753d4e04c809d0c853cb632a8fea9dcb3b443f14ad18bae3e224c3c9b5153522be2e18f8887a70f4c4578a61146a29547728f5f1ea617bc2f985f90bee294c20587b313d626cc4c387e10ace125c52c873b14b62b8c5688953176a209c7f08f2d14392b464f5897507462f2c7b385a10b6e16cc2cb8599102a2944267829f15a215727a9c40b0f66295451a89870fc53cce3158442930f25645da8bcb0b6629442db85a10f660f443df8f6712c2209c4ad8cf119ea217420589eb12ea1b9c7c48a570ab21c3c2348a5b102a3ccc4c38a590d8219247e28ca70d4d261e3738741130d3cce20589eb13661cdc4c38a590e721cec7a98ae2930f26e432e86b51e6608a44c34f678b720f6c3e04bdf864e2f7a7afcee50f6e20341e94f4985a60b741344f4385621efa772c8af07a6297c4028ee49e1f06fc2234ee5915e297c52a8a5d1dca15c45284f098ca208b43534ee5915e297451a8ee514ae1b144578a610f6629542058f050f3617bc2f9893514a62bdc2e685991db63c3c3294ee5915e298451a83d314ba1ecc52a8f890b9a1f1c5298fdd0be63c12769c57714a93b162058e3c97031b2c7d348af816222bc5c04d2b9a5618b2457ca4b07ae0e8c72b8ab1115e2aec10189cd11422e8444e890b12a622f46a087bf159216842d9870b152e3b145198fd1080a29d42ac846908ea3f147b38b2b15853b1655885b3152e16844d18fd70ab2035c2348fc515861d0432e879715ba1c0c0f789d8915f2ac44578ba112a635042d085b31f122a5a457ca4b1da62b341eb8ab106162d8c4578a970b6632146a08a33129a254c67a88271c7e0e3c76248af87ae22ba762ca751d8a10147844edd902a06e417c8ae29dab23fc3164ed3956215c47de4b8181620f4c567880517013b1e2e685589d8b3b7471f4ea1837e03425c0c0b115622b345c08d438ae22a5a5c0c0b114962b3456783cd1e8e2aec3938d43126e22745c04d438f362e1635e86c31f4e2b0a5c0ca4b159a0f345c04b3b818215824e4c0a101e926b60fa8b3a907f17347c441f78aee2ac2058c30b07a61ecc05881f7138e26244ff8a3f100a2abc1eb840b107e2a2c4d687e317ae1f846a18b85139225344a38953113e22c44138f4d074e110c0cb8d359fda07024e4c7b313fe0f5c4e38d410f7e16ac3858ed5136a2d8c55381f50db63e824d6c3d70616256c4ac8961113e2ed444c88271e9a35041d384430b5616ec0c58ed2907f102c1eb87b3061615044e485ef107e15a44d680ef1a8225544a6895314d2227c41389fd0676110c08c8a269393102c1eb87b3061627243f14b8587ae0c2c642889b174222c44a983a71a82065c2d58f5e83bf077c14349ad861616842bf855d074e03047e442a3913e0cea0fbc7b306160a8c1eb81f713ce26bc5c28a3b0b6635044a68947113e22c45c9840b1f960e9c1d287e317ae1f840cb82d91a690cfe5da88a883ef0a8c1eb87b306162e142058fcb1d423b1c2d98d41129a251c4a98cf511622e4c41383a70fc62f5c3f081970bde0cfc0fb8093135a3b12763cea10f663f2c5448ec71e921f8c7d88dc18bde3e5a19fc033006a26ac1b48ee483ef0c2c4a388b1074a0b641d3894d113e0cfc03b883715c622244328f8b0a763dfc09f81f71b813a863d98fcb07ae0c2c7a187e31d4216cc6428f5798223502750cea10f660c2c7d68fcb130226fc7d54f439d420c2c7d683d712b6256444f8bb511320cfc5b18ee11a820e9c1d281f70b6e3ee2772c9fd136d)) (q (ReplayFast.packedGroup 6 0x6d43188f630885327e4048c9ea0f31e6c49a8af71a95327e4bd8121134610444bf896f0016003c00683090ad203bc1b188ad1a922cf44a085670912125c4808c9f125a37e43cd4c9f80c2003c006800b0f460e5c3cf879711e21af43238c9e8a2f0a5c384412985e610ea090c97f12de182c3fe87ef0fe60bcc09490790242040428b8642a0f325ac0158029025615b40e18b52825325fc4b7812920f1424e4bd806100ba003c006800b080610143f987f111da183c30886052125427e14b842b079142761f084110612256c4b0889f19ea209c19c83612137097484cc3e108813ce61ef8f38991f1014647509785da022c3ac829ca12b25343e050598fc62f5c47c497f801e0034005905912fd420e6cc9082a11f03bc5d445178a2e022a82cd08f20b1424e745808b05da0f22848c1b50c7d423e087880b211d31ce3738c72a11f0cc4846c7a30f3e1bb41cc508b9d7e1efa83fc02f005a1af4361907e8847108c1b1819b0fc542263868f4509ce1ef2843c0a30279421621180f306c50dbe1b7898aa10715d44c15081801a002c007907c999b33341e1507f98d2264a834cccd06ad3e3e007800d001614dc7c74f5588123d52833c7b3083e382280dd0850885059e223816708813ef61d9829a9f1f18544754f378c0a1fca6d6c3d10f7d25fe4968343805e00ac2ba897e831b100c70a841113450186007800d001601840c6893110120d0c4c5436b840a0f7419c418d801e0034005907d1e6e36b44a08827126a2bdc5c98937113222745da836b13461eac007800d00160c1c4b48963003e3e3c476831f064a246c4bd83e120e6390c208836306c20ce422181690b761f845eb818d05ba0ac44194f8f8f5625a44b1801f08160f446ac8bcb1fbe2f5c1d383a5088605a42dd88151f793cde6d6893517260dac4d187ab001e00340058c3d0fc624cc205832511d937e635e8c738a6a420a4eec4211c1a1f821a1c00f001a002c1a1497f8abe00724b9c2970e050dbe007800d001616842d98d3300390dae030800b001a003c401898b06870dbc197c92d0ae241f2030cdad12e6268c49b8bb5001600340078061126237e43f887ef0362003c006800b0c16185430e8c7301162f2c6ce88ec80c327746fc897313461fc41b587ef03620174030860b0c2a18740458d9d065e0d0c83487d292e71e54017802d1f1e2774007800d001636b449a8af7172624dc44e8bb5060e25a44b1802f00563cdc4b9897b08220d8c833831f12fe1ecc74e848d17ae066c7068ae3103a249c80d801d0ac241fc2d08bcb1261406e57b8e0d06c2003c006800b20364204478501b92d2258c007800d003e002c36983911202240c11a8f7f2035419e4ee836f0dd60e6a4b9c00f001a002c1b7892d063a0c9448d897f1b3226d44c189730aea0e2c4b74f3793ba003c006800b1b5a24d457b9067172624dc44c889d1bf20c1c3ca896912c61ad44808649210e24cc18e8325123625fc6cc87b3079a102c6ac89830fc62f5c45b8f4d0a6e3cda843c00f001600346fc879513ba36b449a8af720ce1ad44808941104e2e4c1838029005a10441b18361046625cc13e82f7088e06d4077835b06de00ac014812b073a0c7c4bf85690bde3a72842c1b501de00ac0148115025625ba833c30704520db44bd905f88220d826d6cdf9001e0034005836f125a1e543cd86bd1b5a263c35f8f83132537e6007800d00160dbc496802f005637e43cd86bd2106157c4c185710a6a262a6fcc00f001a002c83389a30e6e24f449a8b3d17263564476832512f610446fc87e11c821e1c49889970e6e003c006800b06de24b43ca802f005a1d0448086a50e2e1afc82f4d598f6635626fcc48915ee2e4c183841106c61f940778df8a10700bc01484baa10308cc39e49dd801e003400589dd20f941ce3d58c869f1f263c34a8715132d345e29a84ba93bb003c006800b13ba246c68b83cb07c23e3c4984cbd8d8a080c65e879aa0c306c40d583c4a0af183c5a34129805600a40e181ad0251345e68b89a3001e0034005836f125a25ac017802b005215d42b8896f131614d40998e150c1612cc0e18b530fdd345e007800d00160dbc496857512de345c5af89329a2f0c1c208802b0052345a4eec00f001a002c1b7892d060e017c02e802b00520c7c18e89dd12f60f2c830905713460ffc839907f130615d44b78d17826604bc0da80ef1a2d41fe017802b001e003400585610b9a175c47585f3131541f66cc801ca0f71c5434a5073801e0034005897b12fe0c1c01580291d3a256c4b08cf5104e0d8c22180ef036a04a408a8902a0af41ec305898b20ae41cc4b7507ba0ce1fba83cc7510e9e022a830c31d12f60c7c4bf84030836268c83387f086df0dbc4bb831f20c2277483c805f00ba20141ff5079a0c21e8a83bc6b70e9a0942830d0610f3a2fb2830c79f101636644c1836f12ee003c006800b072a4184481436f801e0034005836f126241d64028beca0e70174015802920d541c6325864d101d41862b9898a9f1f1f4438b899686df1b9c1b74b5f805600a47c7436f8f2a36b44c78d9913060c1c0178029001e003400584b709761e7c3d28489092e2404324836f019625bc1cb838f11e225ec10186c107c208cc5af833886df19246cc8983060e003c006800b20c223c410186c1067a2d8444f8933129a) (ReplayFast.packedGroup 6 0xe241c38343125900a6030801f80ba00bc0158029001e0034005908118e624b42ba857112de262c081812b003e264c24b856d0c6a12ca00fc02d131e003c006800b18e624b4840857512de01745af838b11e21b14101879b126e241c00f85511f8931ce8408df918e6262a6fcc05d0ae625bc1c78df8a0f71ba45b54f579eae2d8a836c65d0eae25ca834c7530fe1411e3fd87f0a0371efc3c3867a900f201c3cf4fbf87ba08141a04fb185f60804132401f805a263c1018907113a334c7e28341067a0acc1ef801e92d306ec064817092c70f942d887c0803f00b44c78969003e13a4236896315c13e3e2fe87e29edb042c1c14f6387d2031c1a04edf8b8e1f3a030c06112ed3a2e17b877e92c7258c00f830f061a203a72fc415106538863fd87f29bf32d7c02e406180c2397a699c5970a461c0264fc7590c321fda0c7c18f03221f8a621c3790add268e3fb87670fe5266e0e38642932f0bbc1294983976a22f24bdce210f350dbe1148382859f0c3c45b402d9eda00b44cb41d985b60b3a0e8c1d903a20ce2167c2cf0881063632b8fbe81170c5429d88b680bf028457f402d805e00b483d405d80160034007805f12ee25ec045831111da310c498878b00c200ac016818d1346104402e898b06aa0d5c1b783cb0f8225344a98be3104e3b7c221899b037e41b2475c5550aea033a02ec05f12ee0184015802d06ae0f2c4bd818d13461044005800d001e022c18888ed188624c43c5805d0f8225344a3895317c62e4c4138edf0fc6110c4cd85ef036a202c5d5405d80be25dc030802b005a0d5c1e5835512f6002c006800f01160c444768c431262168469989830b5623ac64f899b072a202c300800f001600344bd831111da017431f81c71b33053c2cc4c9f80160034007805f12ee25ec045831111da310c49885a11a66260c2dd85bd031a268c208878b12d2258c00f8edf126e24d44a08bb51726209c3df87e117ae1f8c221844105a606441568832831b002c006800f00be25dc4bd808b062223b4621893100ba06342d08d33130616cc2d5898b11d618146cc83cb1bf224b476f8941104e327c40190929bf3200462687f30c7e10b40e34c9f8c0a327a6ccc05f12ee0184015802d06ad327e22181b5100618fa621c061005600b41f78356831b003c006800b20fa022c3c5805f12ee0184015802d031a41a44c5805f12ee25ec030802b005a25344a98cf517c6209c76f899b1bf20d5c62183cb20360d9a0c6c00b001e003402f897700c200ac0168e8b01161e2c02f897700c200ac01690688117017c4bb897b00c200ac007800d001600b464f8403080a104447689a3031a0d5c1f7893106de022c0c6805f12ee002c007800d00c200ac0168d991306262c745c355129a2f8c76f899b072a240e2b9890281170f2c030800f001a002c3e087c50f5a1c2c49188eb0e861fdc30d86190116427c14b85950e0906364bd8c9f0822268c4018c9f031a25ea6fcc97b0822268c4009092993f017c4bb80610056003c006800b005a327c45488ad19ea352448388dd167a22fc4a08edf13360d541ab8393072a0f2c47889030886110417c82fb036e06fc0dd898b1886202c6fc8bfb12022ff44c7864920fa25a44b1801f0d521a9c2878ae3102a11bc7e2867903f213ac7bf81190aa90d0e1a18902993f003c006800b193e22fc5f18e8b125a3b7e02f897700c200ac007800d001600b41aa908312de0e44478879b0d8a41fc4c74e8b92f60d841b180ef00be25dc030802b001e0034005802d06aa0e4c478823316d2264a668c5ab0f5a1f02653c80517f5327e4bd836300be25dc030802b005a0d5c1e5901a9887017c4bb897b00c200ac007800d001600b41aa839311e208cc5b6899292ff0f7476f496b87ba0ce4154c2a908810cbe2d98d4080bf25fc4b7805f065e040402e802b005218de09590550ad10cbe007800d001641f4007800d00160cbc498907500be262c007800d001615c4496432f92f60cbc4d1841100be0f841b787ab0f8225544a9882720350cbe030897f12de017c02e81c90f2e00bc01580290256157c07789830016003c006832f0c2a23ac7c786470c3a022c02e8e8b12f6018431b88ed213e265a31bc309080a1ed48234631852e0f221afc50d0d490cbe02f898b001e0034005832f001e00340058c4312450486184894d12a6227c67a88270672329c1af405f80be01741988121080218c44d1860b12fe25bc4b5863712f6018402f800f001a002c201840511da0f0484b87f692d700ac01481c3020204aa31bc00b001e003431889a30c160484498897f12de25ac31b87ad11d62fcc2b3810110061fbc5a98e148c6f25ec184800b001a003c090893107c218c44d18ba901de0d8c4aa88a90b4222746998fb1130518c6005800d001e048449883e112fe25bc4bd830912d2258c015802908221eac318836301de04ac0da8443117e22ec44f8b9306761f845eb842301423aaa318c7ab07c225a44b1801f115233d45da889d117e256c72190730672426422187e30fc22f5c15884eb02d20b4c0c88832824325fc4b7800b001e00344bd8309005600a409089a30822327c2f7860111d61ec43188637187a334409546318242268c005800f001a327c30088eb0f6217bc4bd841112fe25bc184802b005230f44ad896119ea209c1b180ef0256))) (q (q (ReplayFast.packedGroup 6 0x43d42088d2913e143d604c8db1142a436450c8375013a18f42f787ab0fc625644598bb521e943de84e8c3ca1eb02641ba809d19ca18f42f790d9143236c450a87ab00f601e403e8d290c0210ec75885ab19a2321c5e58ffb079627b44fa81351a6d30c604e80970f361af46184ea986fa3aa41c050ed8b0a1ef425e90ec9a1f027404d87491a1d43ce0658340a1e308541ab50ef8e763902672cce51422202c41050ed8e161c02875c6850b321e5c18f8d8ca1d302f46c6832b11c936b63d78daca1cf0f8c22050e589ae165a871c09d0132180431e50e1864a2d3e3cb86858d0a28545a78a011b6320244104cdf86aa02cc6d84b4f969e284466f8d76a1af0ab422050338ffa1f4a66fc3751b22117c2ae8a0d0cca23940598cdf0ad509c61c1827106f9337e66f8a0500fa01ec03c83750aba364422f8a0d0cca239406e8f150c8e2d3c508865d14121afc234879b126e241c33e820313d20164112809b012e12242518db3045209f26c8c3750ab1336e2018e3c999f06dc221468586ea1a125e9c151078d1a165a78a11013a026c04c80970d0a18f45008bd30ae215dc4fc89e51f122bac2b385690ab227f406b8a051412122423184a3023e27c447281e71b660a0c66d4bd38d0a026404e863d14022d3c508855d1aed1a165068b4f14221a1450c87ab0bde1e5404e809700f6016c32e86570cca198c5048a0511ca1afc5e990d5096612ec24485650dd627a4129879b1b6608cc49a89f11726333a5e9c68514321eac5a78a110bde1edc02c80570aba02d406e879b080224d46898bd28d0b2d3c50887b700b2016c86b870b21c228243428a050e6a1afc86c8a0121ba36444a6885d206635da342c09d012e1b7434284baa1c3016402d865d0caa1cd286fc3e10675435e86b8b4f142215644fc85710c16280286ec07b00f201f430a860b1d62169c5004d918cc61994472879500f601e403e87bd0f8a1eb43d783cb1d6227d40a88d910b392dee5bd8d76a1af117c02d90d70d064354251855d0ad602cc4728665141943664018820a1af027404d877f0fce1e126a8c3cb06812d3e1ba90d713f215645f6809d013601ec03e87ff169e281432a86570d061a1486f4b4f97da202c50087ff143220141ba90d713f2157437390d9169e354486e50d980b60dd486b89f90ab2117c33486e717da202c50087ff143220142ae809d013601ec02c807d21b2437447286650e6a437e3b0877ea1bb28543d5807b00f2016402b807d016a035c06e89e51e2a10040df83e115da344c86dc9830885436604e809b00f201f4385877f141a1be433288e5016a02cc2ce86210ad1435e04e809700b6150466f904b21ab117c24350d382a21672868ccf30fc1347604e809b1a39433e04c8097070e04c27e9c30d1fa524e649c8a0c999f333c1c150cd81c61572865c67d0f1e0cf2864c4610e0137661f78dd8a18f0dfc4cb837ca18b006407450c385321c1a85dc35506a2060485d50c1863e0d4485fc3eb07da01a285ec3210cb60d541a886910d26060427d90bb858e01a258dc6650de20b1458d8dc8a1730cac1968932a16f0a5c1e082f30e0542d636b8b9aa1630e4c1ca8046a15f19bc38850ad89fa06140344f0b8a7a3c2a855c49716d23e0c35c8e5101fa198401e4e258a6a1b444f884971c4a42b485790ab2162121c1fe84fb216a42dc849860d0c7a06842b650b78e96182429250b58e9a42ce35c82e30efd42c64f886d1092e14d471290ab215e2da457581af0c12424c5ac893301661572857d0ad13e21b4424b85351c4a42ac27c8c6f0bb22da45758069035e18bc304909305fe31b2856c9f10da2125c29a8e25215612e432a8f2d18ae1adc3a690930c1a15b40808107008e090401c50ab8036117c72885670d6e1d347b950a9a14a17746dd8bf1214f0fc43e850a58fa61f3c1f98bf087ef1c8c1fb87d2a147217444f902b0cf9428629a863aa12f124435b509393e2004c00880151265420e5758b69035e04327bacf750c4a1f027bac953104e3dd2840c32106460d0a83fc7e117ae063c1698ae2a0fb0c8c32e832113b20c7418f8e7908c21acc35d905b8da60942828c027004a1a02824c96d13c620e2818c66f2055402e82d85989f7b0c241b0400b801641227b9c00b1ee53d2e005900a977f002c5df4f0d8016414270dc00b1c35314e0058c52979f002c5e74e91801640c2746c00b1e953a160058e849cff002c73f4e7d80163a32040c00b010139ce0058e7c938b002c4e2407f801601fa01dc00b0075020e0058082807b002c01e403f801600fa4ecc00b13b138760058e909b7b002c6de4c21801630826ddc00b1b7537260058dc89bf3002c70e4db1801636c263ac00b18e92fc60058bf0963b002c58e4b5b80162d6a034c00b00d12c460058b108e47002c3914b2380162c8a6dfc18502f20f12639c4ef09b12d7e15c8fbc95fb05dc0a94993856e0a6a4c7c17902a9262e1848dbf0f3525de00e896f8ae224ba31ac35306ae0e4c1104343801639ca100c65d0d7501863fe87ce80bb0f843e2402f88de11b457e40298c9200ac014802d005d00a65ae8957005100be77d8ae304ca0ab440a402d84623c34353402b840200a60fc8afe803f002c01e803b060e0c24185893319fa23b2007c1fd061a0cf2006c10b06f9002e02e800f001a002c00f89770052) (ReplayFast.packedGroup 6 0x38c1ab4cef9042280450a87a100f601e403e8f1507c21e6c49b8907176a2274576805d0f0e1e2c2d085b30cf20cec4fc8cc988d22cea657c3e1040640d44a6901b134b242c4524967847e0dea4a7c099012e04ca418c405195d1d8e483889d205902364188763142a1e844558a1910422804046890b0aee28441ba894f0ae627e42ac879f0aba1e8c25185670ad6437430a8d3d0f7a43846e147a19156347450c4763915628641ba8831011a24344138821140215dc50887cf0fa60f2c0df844308061fc44b383ef13ea1d8c2028cc90f41259e4188821140202342bb8a11121a0dd43e983cb174201ec03c807d1e2a2694101896713d126963428da90671259e046890d174220c43d1838d13e20c2419d80c1019615744fc4831915636c450c408d9d9e282432488ab143220845008d1b011a20c43ff8e64906322ac50c8d1d1d7231aa046c8ab143233bc68d8a15141a208450081bf0d0a023403d807912ce01f483e8797219e3c54101820503fa0f8441890d90b4216dc2dc8815111a381c45f88bd113e2ed44d2844b21d243742cc50d987c21d0c02e8953104e110c2018dcc90630f843428797060e01ec03c807d1d6220c43d68f3b2115433e4108a01037e0c7c18e89f513e21ebc1e8840521b61efa6c2c68509ae361283ec8ab143234746d8c7ff1b61381e221844905a20bf268dc8ab1a362862635c8ab143219a404e809b0f061d0c63549a5904228044d2808d12ce0f848088e0715fd407e18483649d9f3b3c6d8cdb114213b3e4558a191a1f1ffc6874e658aee28426d8c8210aee2802632c74918c9364e39d8e4105b633aa69cc9070cf134b600c80e69a0334c43f049098b663272455c9091a020dd41ad882114021a146bc857313f2156423a88aa9a0324244108a0114223404504857713ca342e0818d0a9a230ab415984489a171afc3cd8937113a241c3248099012e023403d807912ce01f40958131219e03041c58f151f7e27a41018cbd1f8a0d0427483df07c23c1a680ca111212208450085771e062792155c2ab05f933ae32486a6994316cc6434c8d863a407a4d6c389137124560f08220921327c44d689e91212244c5048d071422403449a8b931919244e20886490d8208cc48a86a6921324244d689e91226256c5f1900d14222014675491386ea27c403d807910422804342807d18c63ac44898787187a28342f785970b32135c87487969227244c5048737194234444844ca1942227c44d689e90d8a24241ba807b00f201f46808f15040632f4650898a9a0334043d989f5141a0fbc5904d0180f201ec03e88211402318c6808eb0922701e403d807d104228044f88c631d62242439b89ad13d210443ec843b0d0a08cc5068ceb0e2e201438087031422135c6858d93126a2bdc7de8e9b13da2f444fa4909941a20844f88a15135a27a448487ab08221f6404e809b12261dfc3c086e71019242650a87ab13e226b44f484111042280433489a5011a01644b3805b0e161cd448989091422342c49b893512822ed45c98827193a1efc7058c3d17ae05bc2db862707c63b3c223490993e226b44f4870b1a5a27b420887ab1226027404d89090dce1e0a696c20306120f8469c8e42921301e403d807d104228043858e6912123ac2680cc3d0bde43aa489c7370e821f84504895b0c921b04119891292131d9468083750d0a015c00c84d70b2e1c242ce89091cc934063428d84935b27c43348685013a026c04b807b00b2016c68087371a5a284437487830efe20143858735142a26b44f68393050236c412c907d0f2d39a62d38c63188a32724d6c411135a25347214db18136025c14181e1050134b668087370f321f6450686eb1a59364e03c80571b26005c14c81529b2701ec02c88e502a20a6a631c5f318c534b6410809d01361e0c3bf87171019342e342879b0d7e3e0c5044d01813a025c6808a11191a256c5f1879b0d7a342a646c9f1082201ec3ec807908761a1403e87e11c821f946ac87870f6228542f78a0d13ea3ac41ba87170b2e166426b815121d2239414c8dd90e060f0478a87410796282435f879b131624f40fa8b3d191a07ca680c9f108220dd468087e1141a1eac50a88051a271c5c3e74d018dd227c4208895b135a2e6c4f649ad99ea227c1ba809b012e0c247de8d01045227e413e89ad0ab9340667a889f0136025c1848fbd045209f414081f5072e34044f24cef93f230c6410857314012c3636b825904f120864108d2d186227e46898099013a18f486c8a191f1228146d88a150f5617bc67784890aca125c5048d931b661e6c1148935172630f473487e313e227d42018b0c99df208461889f91a26027403e90e30d0a025c02d8e53097213643b7876719dd2c163858b04a1fb05a422150fb81820cec07189eca1f3045422150f587c2356e184833a9a2730c44fc85c3106133961f28ce38b7a1f02618d0d9143236c450a87ab19ca150404e8099012e01ec03c805900ae01f41ba90e30c7a3ac42f785ab0a6e338c6188c3d0fc627c40818387025610046f68d12986336c450a8ce521b228643d590f51422026404e83750c7a01e403d807d21c63ac42d5853719c6256c4ac8be3176a30c43cd8c8714121b0c6ad4ce38bde150404e8099012e04cc09880c119c615944f88c3d12b612cc46f84690aa943d686c8a1919ca)) (q (ReplayFast.packedGroup 6 0x36b4780cc451f293bee527831114993b3e27884da9d7341743de4e9d94fa080c51c4e499c9228da746c59f0b2e05e40a94e7b80c617b273cc0b902a5399602b87f31a4a1fba730ca4d143a293c700c4051fa137ae02b80111e9537565548dc58ae628aa6d8ce01151616ac54c4d91894a12a427f4d8d87fa167c2cb817909f217b26c2c1010ad135e6121837a98a307240e5817b18a135de0c084009adf0e341e481e904a534f62178d3c9adb18746aec7590fdd34f63ad87f09a53015c0098015002224c227ac4b7097213d42434d25835a2d4a685c0450501342617880589a0f042c2b44d038ae6287a02cc05700b1324e02b861f1d2a004c0089093007a00ec1c140b1866202c2618c3291bd5179e02b817500d1178e2f180650bcd2f563d98bd480570094015402f804a00ba5ffc7af1fbd02c63ec80b096f700d477d4b5f93223c025aac3a31d392d3e3d78f66961b1ed47f849578d82255a50cc5231cf524e63d78938942b1b047f14a118f624022506c0372029092e330824a94131ecc7304a058f663712500c665218527e63a98200854f0c9481441df854e077a4f8c2e91ef527960f78b5e9327078c4c948e581724062412c65d202d144e25b85130975208602b801300220054480468598ce025a1bac0570eba2d5403c86b6812f015c00880150026276203eca47048e2afa03dc0d7017d01e602b8bfe80b3004c74640579042280402c8a0500ae1b8450883751aed015e4108a0100ae284402c8b7b1409015e02c8a0500ae357450a405780fa01ec03c88e51e2a0164502882114021a1402b83e10e162824348868f13f207d423485b3186227944f883091a46226c451889f15ee20944a685710f8228443c485550182025a4f2c0570e1628244fc8c3113ca20845008d291a11282602c8a050d0a304a4fac4030fc10dd61ba80591f1228124f4c41b1d35239602c8a05104228044728a111ade27e42b989e513530e5471f48e5904228042bb8d0a914f0f8469147a18b4e2f2a0f5c32b0f2d048618780d0813b0c74081838706fd026600b80e680af015c5a7409793ca026404b812b026635e407783971a0e0d944f482331411015e3d089f91042280402b8d0881371ebc1eb908a80af0c1c3d089f9104228042d9807b00f201f402b80b7065a02ec19189f51e2a1ebc1eb87c3129a227c04d8c8513c9026e04c80970255015e02c8a050dc2015c86789e500b70e543d24057904228043d089f91a061e8402b80eb00b601f403d80791e2a27a44fc8821140216cc04c80971a520f8402e812b13e20164502809d012e03bc090840513ea0cac4728477091e12ca02dc7a11042016c02b87b70bda016450286e303d62394453807d00f601e44d48f1500b2281437187a113f2208450083e115da253444f809b072e340a04dc3070136025c6ea8282914f01f403d80790f561eb450c8a0d1d62135c30a85968f43016450287a1114d07ae02c8a050136025c10781eb04f92c0637188aa93db10440888c3c9353016450286e30136025c4d447a1904228043d08d24929f17dc60e47a193da1e8402c8a051602083c47280d7129d2c0603e807b00f22c0478a87a100b2281404d8097161a324c372828299270164502838b1ada27c43cd83e1061224dc44e90fa961b1e844a7c94f071627c403e807b00f22c0478a830907c22c344a683751e7d2c3603e807b00f22c0478a8b0d0ab92c064f687a100b2281410d8b011926343e071839106a9324e4108d25140127b602c89ed14092c362d0805c93db11f46c849a98436324a49cc3d70f7d22ae1cb87a48f43016450289e90f4222ac49c8a0892f710447de48ab80b2281436188a79ade28423d0c7a11422229c5048821140227a44bd89f10f3624f459e8937176a01ec03c807d13521efc3de85a10b4e3ac450686850f2e22ac02c8a05065a0cac79288e493530164502868500f601e403e87ad0f5e35143cb8a0d1d6227d4244832d065626a4472497b8d0a27b43cb807b00f201f4192831d13ea3c541eb897a93db016450287af141a27d44a5c3251869236e36586b4915727d46c683d70b3a36144f648a780b224e450247a180b2229a046c397183101665a780591156286446d808d13ca1ffc626427988c239e202cc27911b60dd44558a190ff21f4c1e587cf0e1601f403d80791e2a34f4183866900b2015c4a583f884f3236c4558a190ffe28543d0807d00f601e478a8d3d060e236c4558a190cd201641f0827913ea252e1958225161a27a44a58d0f14112c3646d808d13ca026c04b807b072e2c34141427987c234f418388db011a279404d809700f636b44a6889f136a0ce44f481f5072e0a0c13c86d703d6096269ec8db011a279475b88db11561ffc50c4c6b83c6088246dc8ab143231ac3fd88da9a3703040954d0b9a7a279246dca11011a279469e88da96e3038c2b048db942a236c03d807900fa3c541f08c6b14221d9c5b8808d13ca1a143758f8313d22824101898b1a1627c2677c2990e05236e46d8b71142202344f2809d012e01ec03c807d0f3624dc4838bb51a7a3c5425d8aed08d21e1c33c48db9156286404e809b0e16236c3bf4b71942222ac50c86690d7a1afc5048b7118f3125c7974c6b942222ac50c8cef0d7a31e46354cef942202344f28d1b19de34f64108a010ae20dd486689f89a3b) (ReplayFast.packedGroup 6 0x182c59a51ed81f60e828f5c329064e0d0a8f4c6550d9644128f3c1ab064a0f2448282b9053943fe1948011049e43fa8f2c3d71272478e7d383a6a3c30c9c03f51df820615b470a87ef08622d4a823c751208d477623b86591dd1476e0df83e11c0d47661218382a3af10bc218801481cf157c72280e68703090c1c04ad78db2124456b51d58c5e156274ac01509323a528acc75d22b1469624e803e9edb3db41c190ff234a473e8d791cf00753db62188f6ca3a70f8422151d19a121ada8e7c49d0d7547360848568a3972da408491ae9ca72bac28a8e52a3930b943c04feb8f9e46147f551c78022005449551c58a4606c41798012a3871e0c3bd82c1060947064398834a37f135c88b51bd863a0e146e351bb8ea6248a8dcc49d093e004401f51b782fa071a7bbcbcb074e16847bb518987a23f448c488bca36b1d643fb51b3863a0e146bc51b180d212142ac51af8cc2197c01d51ad976a379a8d5c6b5049e1a128d4c6d90d71469e88f855ca34b1d743af8dea9d2b3a542b751a388521fda8d0c74706021dfa8cfc323064224aa8cecd9d0fe21d3c6f5519b81be0d4a8ccc24706fd465e62d80788ef31de43b782c8a32b08a4119809d14d521be2ae8559030213ec034481b8b32165c0a484cf00d108ee1f081d908820ce44b5825d047621bc104405f8f561044350864f00bd0ab61f087ab117e25344ad90990886390c64382ad20fe05a440d5193871e0e340234e1987e23862819c5d7206546461c687a4a31f0e1418e90baa31b32048c2918b8fa21f3c2ef800a80bf0f8418487e112b625644b0889f19ea2ed4413836106c6321c576896b067607440b684eb00bd46265da8b8aa30f1f4c3e791858e5a002a8c1c9b50c922f1a8c0c7b507a2102c5e58dad088611042d785b121ae205483f517f852a004a8bec63d0eee18fa8bdc3c7035205528bcc3f322ef0fc403451758fa61f3c1f98bbea2e71fec8b98c8107e236f28b9c7fb214934561a88d1506ad42a640490a899071f845eb8c82a1af0acc86b42a9855e0aa28b8c3130456417a8b7c899140945b60aa806903520fc414683c0972b1e6c5ca8d58a2d70ef488551698e8a1d1c0085167a2ce198c33288f0a2cf1c0438382ed0e8a3ed25c5c57d1b862e2a8b2c0d70ab9458e8b18a410d862aca8b1c6bf0d8a290a856cab90d8a292202bc057215942c602b90b0a177015c85d50c180ae4302854c0572151429602b90a4a17b015c85e400b80ae002a7b9c0571ee53d2e02b8f4a977f015c5df4f0d80ae3c3270dc0571c35314e02b8c52979f015c5e74e8580ae3a1273fc0571cfd39f602b8e7c9ce7015c739401380ae004a008c0570021005602b80149d2b015c74a4dbd80ae36f2610c057184136ee02b8dba9b93015c6e44df980ae37e26a3c0571a8d251602b89449903015c6404c7580ae31d25f8c05717e12c7602b8b1c96b7015c5ad404780ae011a5a9c05716a501a602b80689623015c588472380ae1c8a591c0571645263e1e383c10352263a8b0c5390a762b9a8afc339067a19f40b584e91069457635f820516ba0acc19c515b8da21d2c8acc4950d71455e02b805900220054009803f0d71455632486bf0cf1339e1c58ce6a2a71c5c382515180ae173c2e58068a29f05fc2ae42258586089270fc3251752182c084810b0fee159c2908deb1c3e0bb41e4817702a945361c58ee2a297200c70a514980ae002c3e89147858a0d5a7ddc057002a3eea6bfc0570c32186c6bf51458fe234241c1514389f613f42b0514180ae086c81b869309f642ea89fc78f06c944f65348233155144ee32d865504a944e62088362a17f015c85f5137858644d60c283fea2670b1c1628358a2633f84897c9831b5921ae427886aa25b015c39187028997015c0348b1d0996165a7dac057002a3ed2895c05700161c9c6e54d2580ae0dfc35b8d250d6944a628e91278b3e2e3c2cb912582f239e2891c569224302cc0864e1f88560f0417687f6920b06c470f443d84661b0432482030cfa24144868af710fe2e841b08265087a0ce288fc0570baa17640344cf399e633aa88ec5cb0b39446e88c8acf0f5a2a9288cc7ab0f622a8a3e6c7170f99445602b8011002a0d0a3e6c0570f9a0fdc3e883f507de36f46dd8a77222a29ea88bc7070e020bb414d51158ae215cc5418c4d1441444e2b98a20a223015c0098011002a23b2886c701221a1c12884c84f10ad1f3602b83f7220e0e8c756910907ea06143e6800b09e2443e02b87431ce61c143f8910d8cca442e175829aa213015c3da83f7220e386c2ee8a990bc22a242b88aa10f461ed41ca8f1aa20f015c2e885d30016386a1fbc05707ee1f3a882c05709063e2434786931c8a13f41628068a207146423084d8a203006c269829c96eb1b645ba50ff82120e0a87dc75f0fed39e60d38e78823b04740bd81c6a1d706c487150e98b563272871c1a90b3143860a483c6a1bb1afc52c50d98c1238b2685c6eb1a1521d6628813090df21d443750cf846608d410350878b1616140cb9086a187183c83ec74f0fdd40b63758784a053041c03f5019835a02fa80bc2a105f940564ac848ca013106c188836881f303e403f4ff187a6293a7f1c7ab193a311461e4fdf856a0c127bdc0ad02793d9e16183c083bb07741434b1b80ae135c267814902a201a458d80809e7f))))) (q (q (q (ReplayFast.packedGroup 6 0x38da964c0bd0dba31ba963c28d12454b161de859ea58706b46f552c1958a4afe55592bd8ae22a4295dc58f0fda1c0295cc7971cba0c8c03f523b8032135c91d52b795624ad67918a96887317240344377a48610e434184a30c2a0dda959c183030a0d5a958c38525154abe17987eea55b0e1c94552ab817e01fa954ca8514e62b045658ca91491166e5e58a7c88731b9c92181b1017a166c2e184ad0b9a4a9421c880d23930bcc8e452a58c2a490a8ebc3270652020a4f0c0870352357c2cf459b817a13e41fe84a318de435400c859b13c2167c8eb8377886a1e5c1bb856aa3af006c00c87eb0c32475c3e8800b1af9278605e8c6f095a0ff44f092a503624aa43098014a5531b9c92dc2e505e6496a952c0bd07fa31bc00c923b8b36167a8b2cdaf0f81278600c859b0c2a167a2cdc1790352054a05ec0bd0b361a0c92e89e124764a940d8847722c94a9e01f8b8e9c6f42fc1ab459b8b3643ac4f092a51c6e48ec23a916584760d0a71bc59b21d6278405e923b084a38dc25191650aba44842b552a593c202f491d92a3a1ca2c24812c03b007e15b22cdc9e1017a48ec1fe859b21a6165c71b92950a46005400e80830dce3eec300857120494a5638283bd0b3938de1798add0101278605e89e10d06497491d8e3703624a1a71bc0bd13c21a0c92e923b21ca128c8718a19007615b250cce370021278691d80bd13c243ac71a8a19247643ac9434e35a48e166250cd23b017a27841798add0102128c94f49e187fa166c23d89e10b2e286429190d500ce44324f0c3fd13c2167223dc2f31d32443205ed23b1c6a02f423d847d250b483c0a8892288f738d4370923b1c6a1a2c05e847b252a4a143008613002a0044950c97712594a16584928d0b2d11ee04482eb05ca357c869859d01020ec40a4847b250908ee008851b21a507460e8823aa53f1574059856aa53b1e6c5664d1f8646347a94dc5b315214a665418a5d06160e9a942c2c900d102f605e923b252a10e421a8e35094611dc9425297863a337c1bf40bd8c2a02f294ac0871abe166a740c30b1d0104ce095837302654a4e1e98a8696ff2dfc4be5291952e28cc2ba8acca51f022421940bd9c6a1a0c91d87970b32165c05e928c9c6b38d491d920f02a20eec3cb845f06854a366af845d01054a2e18e8354a5133a7452752878c26445224cc5690ace37ac0848499007d4a162b5810901013b467688f94a4ff0e441a94e359c6a483c0d49247a4fa157271ad23b1c6a0ff42cd927f0b2d38d671a83fd247616740a883bb0102117c3cb4e35a48e0ff42cd92851c6a2782942c3fd0b394a0e53b857114f5278600a801113c2121a93fc61324ef0054008892295fb2bf43ea5247810a0ff491d859d24ee165c93f843505ca0bcc25684a3248d4a0656487b31501491e93e87810dd620242b583731cf2018c0bb822106b2491a93fc7eb0f9d49de1fe92770b2d49f605a9252a4f739d4563527785ca0bcc25687810dce1fac92d526f87a629dc8898a7aa4d32a542b88aaea4732b143cd8937120e48e292cca8514be26d452452558ae22a9a922c06500ce0ffa91dd24521d6004c92a925924de48ea92cc65b0d1649b291dd255248a496487580130856483c1d887d51abe165c2f7814906560b94175840308d249a491392770d7a1ba491d527987c2295a93bc47f00d249d610882c8a4d3495490783b10faa49146af85970bde43ac009842b24d149ce1959226a4ab49148759255002549c62bb8a329da33b447f05255a4aa49be332925ca4ab021492c801724aa483a92cc6dd24b149b619582ef052607ca935c42b085a004a92cd259248a0ff42cb86e70362004c215926b0faa0ec42ce526b940217bc934c4030d7a499e91a8ac5198a2b2291ad229246949968068a4aa4b31b7492c52639cae1ecc542526194ee497e2ba8a20a4bb0bcc1758702a4b3006c24383fd0b36019492c5233a466256a91ad235159d106620c8a96a4b71e04300880c8b3706c40d4859aa4b3005c0a9859ca4af10c42178012a4ab1574929c17502a549461e98a84a49f0c2c61740eb825e04c40bd80eaa49b3d8452e524b955229fc52c8c411455492689e8a3ea48f0f4c54052458c26490e2518566a4832b2c91fcaaf247b15dc5185223a4462a32919c85d246548ee56492350fc6256c42e9239956a48ac91bc67d14b6080c52252358f562b1a919c67d156948c65669211a4222a5a917c305101a1e02916cab9158229245398a5f087b0c2421e522b9ae62ad2914c7ab1591489e3308796a44b15cc51452238b662a9a910c3091fa9487e33c8ab4a43b0fcc034521b80d2133c7395219863e1c0c38c8df921c342fc8705217835a069c1e4521585de10ea909c5cf0ab92e4635f8ceb17221e6a908c571156110662b886011561105e20b841915c5471e00991c696e70fd439787d0833308cc49e8b3d19d6143c49a8af70f160d941b08e0d08e206645b9520fa016357c2ce520da01616746af8560a4171d143a38deaa4131b7c8a0520786322122902c7530fed480e3cb8321064600fa900c79506a947fe32e8753180547f656980e30aba13e46de800b23f7085c1ac51f9820237aa75ac1371d6946a624b91a8a3ef05dc0ab51ef8c3e47ba8facaeb16d2187c30e8deaa1571b4485551f38ff646328f8c0fd017d47be30e8058966b) (q (ReplayFast.packedGroup 6 0x2c2405e928507820cac81252858d0604145a58c34a4730c143c046839c621a0c34584690d7a1bac91c4683820a4a1434181eaa50b4a140824e31820a02f49bc8e3120da4df419582990026053c1e4537da6f21974082834326f70cb43cb5379820a483c0a8927312454dde55d8a4b14c210f453a52eba5d62922946c41114d9378e14c83c88d17041405e831f0d164a3427c855722a242fc6f18e36a44f1e5c913865d12454dd63418796a6e7104453753718e6e358a9b7c4851c6d4ca649a92c797264a8661e8a6ea51b02f4082868b0aba0374072831f08fe42fc03492c707811a2e08280bd251a13e463790bf1a6e0544345528d8dce041405e928d21a64ca49508a0125814b6e96d8ac4a653041405e928d26514b3e0a792cea6db1d0c90d468b8d160c7c24090bf1c6e0f0469b85e7258f0a44963528d863e13bc1fe90bf0d160f0469b8e3702a2179c148828d251904163738104a6d739248635369946a33fc526530fa61e483c6af9367810e49f29b2c11f0f454d8e5598a43136a29629b0d34f26bf0cfc5e5528b863a0e24945879703ce26f29aec40514d94d6e5479325a64a2b029acc35706a20e540744f3790023cda780cf0117954d5e72b87c0a6ab2a0c9a9cbcb188a35629a8ce570f820f445439073149d4d3e1198daaa69b1f041e88c87149d4c1e1919306a6970f441f08a4ea69345945635347a3d61e5a082c6dd02094d165408ac715563f84516534382d211229a0c0b900753dae7b58a86a67f2a1453d85b314ed1da62058a7e8c83181c2cc92f9033e1d9c3b48640a67b10447ba533b81c21572699c4d51a654ce618e838506a14cde03480e5234d4cd626a86030b2d0b5e1d582d7074d4a963d792a4a6672df44ba5307860e0e6c1909306a663018c0a3808105354cbe8e08206a65b1014532532b862229c2125c097049627625a0cb410f354ca63008596a64f0e7c4de53258b662aa2991c70105da1c1a990ca7d091a29aa98fca7f141229b298ec75b1d314c5e19d8a56a62b072409553138eb60a2c38151e18652478297eca650ae229a2974c321244d4b8e28e8d5e820b4b8c251810525d2344c3ea876725fa11fc76d800b03020fe47ad9168a617104453152e59e560e92952c3d7075545a62b58e4981660d0a71ac66522fe1c0a082d2a525c611a435e8e3509f231bc2ab915125ca1bac25686d122d2041439b8e490df24ae498e4e499c9201fc0a6859f0bde06bc98f8323017d3926332828f0e0d04168b4880d25f23d6c3c0807f056a0af415f87030f2a4aac1ab80ef020a0f4c9548e49150545a6406930b0e8e45a43a28013125624c4476892f2626498c1e8840b1ee94c2e7ad8781056a0af417f82bf0e061c143ca84d506ae4c6271ac6eb1c694c26987855ca60b3b5c267808525f216640d78607017e4c2c91752f9828605349858068a3db0e0c1bd91ed007538d62518e351dae0ff42ae86170b3205d473c856c9c6b4c1497186d11c6a1cdc3a391690e8a004c7da88211f76424c47b8233172138d697186d1254a4c1495484a3017a1af497c847f0aba38d498785ef09aa4c5498b86650dfe4c24986825500d20bfc17a5305a5c6128c9829310a63f0f4c5418a85150e395c6b1531d87a62a0c53e8a39251229fc3cd931b96863f12989c74722d2471c88893131f754c5e381931522fe4c5c1459319a61a34a298bc0690536036c040531581ca03740348f5b125623b44969313a4c63c12988c56b0f2e0424332803aa61f165c97f859ca61b00447da91111f763c5447b83d11e8d392677d879b126e24d4483889d15ee392453e8a3925123f1453f4e49994a3922985cf5b00fd4c2603284870aba039406d8efb260f240447888ed125a24cc2028fd4a60b0c741938329123624c447888f711da0f447a3892ca60310145394efb9b2a3bea97dc41b14c94b8e97d92e925c6128c980530388322b32980d2e925fa483c76d92ff835649f297ed2e925f14bee92192a524cf1af49334e67a5022b245628e670f35499e2f7926715914be624383fd0b3a019473c856aa5ef4bb43f15267a5da499a97acaad145e15cc5494e67926a2e4c73352f3950a106c53952e38b2e4b8c1fe52f1881629f2977c40b15094bb62058a80a5d7080c52f52e98b9a31ba973c01102a54b962e18c6ea5532a14539840525514b8e2cb8e35010e357a970c57115554b7e5428aaf14be310451852d39cc22952967c013124502f637380bca5930c7c96940bda59211dc05e525b85d60b9416443778aea28b205ed2c908ea4b2422f845d06ee02f492d8b1d259e4b661488706a59f496c1bb80bd163a171c37586d1095a4b2422d845d08d20fc496c86bd259e0bac17282c903ea2b149158ab50cfa242c49e8a91201a4b762b88a3ea4b702f427c86d106ee4b2422e845b095a4b6437584690d7a496c6c6859f0b920ef40348b0307620ef4562922b259e2ad417282c903ea19f4485893d25b74034522525b86ee4b2422e845b095a4b640d8861324b6005296cc42b085a005430c874f0a4927860d889e0a5af1e5c96ac32d06560d0a964c0bd095a128c95292c90b9a170c1bb880d23924b3a969c32b04454aae3ca866525554b466f5920b09aa1c12967d2cf087606b40d8856ca59f109c2b38613250f004c94352cd8c2a4b2c5a987eea59718542b34e37863e) (ReplayFast.packedGroup 6 0x28b49c585771555343635e84691a1a02f2970c8150a5216e40de862ca487291455e8ab524562a4492182cf25c14af615b8c6aa4871e6c49a8b93152248d456387e30fbe1cec60e899513a6282c49b8907176a28547f58e5f99ca397a506cabd0dba2ad4016922b141a0b3c55592bd0b9a463491bc5590ede02f24abd0d712ad283635e879b126e24d45c99235158e291435e8a0d0bde24f459e92370fc21cdc4a08827148a1af49e08a6f13fa159c9218e2d0ad2122424785590212042c6d9803b22a2170c7a5822905fe4d14146842527514f0649a8af7127a2cf411986a91bee0d9a91bc6bd1f931f749eb4a0d920e2a447f5893d167a364c49a8af7142a274c505857d141a2f5c6a88fc8a2bf001c11684710d513fae237870d0cf13f265378bd7176a33944ca89d31416205457185f915563f2c1bb4d5184660d9c0cd93c0941b2a444e98a0b0fba4f42167c5c710123faa016c6dd24561af491b87b71416274c4ca8ab5157a296c5228cbd04061c2c3cd80bd126e22746a88a910053080c3cd8937120e19f42368cbd09d224f459e8bc9005a250441389351726227416787390052105486b8a0d0e261e2c48e8f39107100a641e89190e26013c8ae830f0051283686b87131232247441e8839031e0f7c22142cf84061e6c49b89070cfa11b449e8b3d179200b444e8cbd1e120b3c3c5897f22be3f2419e42cf8f3624f459e8f090d4a1a9c49a8b93126e358c3f0850d033a28345bd8f7f059d35462e685610faa03046a853dd90121f5a9edc19f02e6071a9ecc309116d231e2e190a0889b1e6c49a8b93127a2cf46b186a51c82283422688c700854f5e6b193d58d4a12246e853d3887218ea9e8c79b126a2e4c49e8b3d1ac61a94720850d033a4f0291bcac70d7a1b743cd8937113a2ed4483922b27a22ad452d8a45260248dc1f082030b4211a459dcb3b068104965d185350b8642848be876f033e05cc05e81c7096604942ad53d18d7a1b743cd8937113a2ed4483922b156a296c5228a91260248dc1f08203279f154c1a053cd8212123c01f518fa31e491499c53cb81ba15829e4d3c9043a2c7478853c985861c7432b82150016133c88b53c79ab229da9e2cd59149d4f0e2cf81791e1903ee07d803aa78315c447c4b05913a2ed449c8b0516c54efe581892c9f5b05b47d653bd87ae0c2c1d253bb837620ca9dcc4df00d11a2634480bca6374c6c56653b78b662ac2910d1510b3120862168429085600444104fb589b6434a11dc23b16112086201842b085a424c4108fbb1f6a488478a53b599ea3ef29d9c61920f94ebe9d783c2a7631d3c3fa53af8b22268a9d6c99f0e054eae213842500254ea619583c905ea053c0094bd3865a2f4a9d3cc25043a2c729d2d25d03624e5a9d1c6bd0f35311e62387e0a743123c233539f9c92157a9cec151161240ec1e1859f22a210e40c2939b89e217b29ccc0bd0d294e5e0088fbaa72b10e440d50b9864a42e24b9c74712e510e62e284389ecf3d9c10f539389aa1d1438053918e7620f29c7d03b22a14e3605e938b8b861562268c4d1002939ee0338e7aa71334dc1e382eb05394e1e52d8a0b13a626541568ac6a70b2b045248acb14e6488452f493385861002480c91b12662404496922111e14e0e32c865b00754e0600a814f0b3d041655f8a47020a2ada9bfc3e114b94dd62058f6aa6ab4d5456640bd817a490a994ca3b04662992980cac920e6296a81ace37063e0adc9944e31a6022a12491c2b90e0d1656522823314dd02f637380bc887b2abc7808a7a820b10f453840bd817a041471840bd88ea02f21d9d0351299041605e845f0766163c9919378817b0ecc05e81050b2a13e449186dd090d248e2c8915126ea40ec1968922a6eb0cac14683c88b2b0ecc05e81050b2a12b42c883c926ea0a448a88c6ea6f3184c30b8014a6e32a5494dcf81155d45de53485b314c911ce94d8aaa87671b9c1d9845d08e6165a57ec827268911ce1d9845d003211cc8bb859d1dae2bf28bbc61522ed499e2028a7ca2ef0ecc239845d08be34cc9334e8394a2080c51d4473876611cc1d9845d0b3a052474191770fa93a0e30a83b308ba117c69986bd08be3a0c5645329a17e0f02741cd87158a48d42f78e82a63710445385305987a29aa964c24305e94b0628a85230f013a0e994879a9c6318049604d339dae34cc99180148d171ffc6ce4683a1a60d0a1dfc3bf0e0d12b6196834287671b9c3759371017a04143418e830b2a1b74718868b0d7a12b41d94595940216546f143b387960ecc3ca8d8f21a624b448d803d007623c447b83830406262c4994d8f8f2a16546c743b388d24b24277917926f24b242ca85ef07660f2414882970dfa01a40c0931b260a08ea9b8c683020a02f46ed86eb26e1376e1958ddaa6e3041405e93710f2a0f0c9bec15106854dc671886dd09463a0c34181050d161af43ea846926e24de6942931aa6e317bc9b883fd22d215729b8d0d30e0224b4495937112610ece19683b3125a24ac498870326e31eac9b852c98b3a0edc3834de38656378a942c61b065a054484f823a9d071bac942868b0d06041440d82910b32053c2cb84d51c6202f423486bd1d060f0461692c90ed60b22741cb0916960b0c98d86651cfa3a0c009531b925a246c47b890111e21e6c101931aa50b0414341881b0522))) (q (q (ReplayFast.packedGroup 6 0x4f8460e87e3082a2b8c41e88d525c10da61b4922f8ae21bca1b4c80d201a358c1b4873700ce1c6426785311b8348bc3c082e10e0922e630088b886d3192449e8b3d27ca24dc4838b89126a2e4c3f18dc1142a0da245cc6dd0d7a1e6c4a08827127a2f2401681911172490a9f8d0bf063e4f061e183c102924faa45cc6bd11724732921c6bd0f3624d45c98f95127a2cf4118864927ca24dc4838b890a6a11349218a9514ee1eac9f08a151ac630743f18c3d0e6e100c20a8a6515c60c9440a815b1bf201a47ad903b0522054496ecb030039490e35e86490f3624f459e93e5126e241c5c48535089a490c50a836912ad490e35e879b127a2cf432493e5126e241c5c48535089a37043c587ab0052297c9f88fd51e9629ca6e0c93d167a08c432493e5126e241c5c48935172630743f1819d06d34fc40148a5e833b2ed49f08e5e832300b41b4819127a206746a8c5ff151d06769e8819d12434b7451d419d8d7a1e6c35e93d1033a17bc49084030816104453b8a65064a38649eb4921951619242f78577278237020ced3d127ea067247ac57111ea29520ced3d10e2e1af42b886f3127a2cf432493e5126e241c5c487b70052067452a46f38f661bca0cec57111ea24d45c98bd7033923d6201840b14f60c7c6128e191639067635e8571127a2cf4118864927ca24d457b8b930afa1f846a8873714d217bc2be88f903124fe20c8c369005a1af40c88a8f15821e6c0ce85ff8ae22aa2226c719017a490a0cec93515ee2e4c49b8bb5120e188c3d58a8f1322273c50385ef0d7a15f467293d31e9629b49468e4117ae11340388e0d0bfe1e3c0ce88f4889b24d457b8b93126e241c3d588f90e7a108c490878f033b3fac40a419186d2113451d8a4925ba28ec31189e7135e25c435e857d0f3624d45c9893d167a364c4a08827126e4f845da87ab19ca4f4c0ce8839102a2f5c4498ae305fa064422353d38e1e0f8c6fe4f4b8a6a2fcc085920b27f21c6c3b793d2889b1af43cd844d06d23d2c01653f98ace15a4249848f021238d48124f4b901a49a47a593f793ee4fd62b889fe9e9724dc4838a1527c21af449e8b3d046219249f28b89176a17bc9f98a8b1e96129e2538566a7e71eac2fb85f915c620549f6c5b907ca1f027a5c937120e28549f087ab127a2cf4118864927ca2e244a08827126a2e4c5da85ef0afa33942b88815033a39045eb873715c60644223844305ee0f443c08a7b0e161c6c64e85a1103511361b4900d0dba14d41b486490bde00b435e8937127a25044838bc9104e34342268331248622e47a593f127d908c6118873b19d54fc620192ef063e42fc1e08ddb07860a4411085e706ad4fb654a86490bde4fb49e08a7292af25044138937120e255a9f7c4eb0cf14fb67e593e98aea28c27a5c6bd27d23d2a45cc093011e1af4134823313de0c7404980911172111a9f4c93727c224d45c986bd127a2cf46c987ab0c924f94311857d033a1f845eb873711f2063c2f78189126e1af4324893d167a4f944a08827126a2bdc2be8d5127d14fae1488068a7d3241c50a86bd0c924f945c48bb519ca111c221881515c20f44466915f1e2622dc18d809f000a11c4354825d0cf61c2c2b38493091e38d401f52438e32133c2e284fe9173024c0488403081611244f983cb0782376c1e1829102a210e487288b89e9724d45c9893d167a364c31186490afa490c7a550fd9282209c49b8bb507ca43f43e04f4b8f5624d45c98bd713ee24f459e93e51282209c31185ef0afa23e49e08189031e2994221856707960f445f98493091e29dc084803b1e9610946ed524393ee192449e8b3d27ca1f7492153e1976a241c386915509ce3272226c6bd0c9224f459e93e5126e241c5c48bc9239a113452f80291529113635e8649127a2cf49f293e108994f9601b80350d514f863d58935172615f4311819d17ae24f459e8d9315ee354449b890717122f8c1568a4d1f9628362ba8a1c833b192449a8b93127a2cf46c987dd033a33ac3528035141947367a989ea889b24d45c986bd127a2cf46c987ab126e241c5c48bb517c6192452889bf1d0627dc844867d089a1f7415643698bde1b7401686bd156629043cd893515ee0da49e893e114fa0f4c9a78a6b063a1e5c72e8663239a23da9f0c71727ae0a441f88b0317a623dc332832b1bb64e4c4b983c70352004a9ebcb1d10354f462e388091a250da635e879b126a2e4c55c93d1151a1af449e893512822cf457b882727ae49543d5864727ce15f41b493e527c14f9e39d84130fc14f96288850d0d5608cc6c48a6a86d31e3c32387ab0bde06240c7819d03361f8439b86a106d229ac221856707a22fcc249848f14fa042401d917f24314f8631189cb140623e29ebca8d24aa15f435e8a0313962a3431193d727c14f8e26784fea1cf0bec87353e18bde4f045358fcb27bf15d451453d7927a2cf49eb53d195722a3435e8a5727a2495435e879b0c8e24f459e89cb140615f431193e10fba102c53e93e327be10846c38a6a99c70fa467153e38a1a1aac6c3823314d54f865f189cb1406263415653df833a23e29e8ca8d24aa1e6c49e8b3d17c6272c501898d0afa188c9e853d78fba067435386a5046228329e8c2ad0fba104c921c19d0d4a283628688f8805b1b7435e922b005a2ad4506924325b624dc4838d0d15a6) (ReplayFast.packedGroup 6 0x192450789d713321af40c88aad0b6617dc2fc87710f9a2cec46a8a83179625344a98cf5104e4d3c7f08f7091ab2b2c3d593f111aa27d259dc71112b625646788bb504624fca46aca0f13ae266439b873b15c620540ad80690bda3d6c584892c8f9b1c347f581dd95be24220c8c5ef005a2a0c25385bd0b7604840c8895a82430f4420585ef0f56283c4eb899917ae1f8439d81dd11520482388ca1515be4f4a0eec9071132285441c881511122b8c0cb83a903ba0e9a253ca8307a217bc9ab894d032333d4090d34f1e9629c2016d0bf063e00b458490e50b2e24b426a8665053225cc1e3814f1f7500b621c829116062f4c1e3892d0b262802014c6dd0d7a00b401484a702421c2c38b871b1bf22ae47c587ab14ae1e6c49b8bb515d9048625386dd005a00a45fc81210b9a4f441b4922f0f99048636e84a714822acc4e58a030052150435e8ab9271a1eac55388d514ae1e6c49b893512822ed444e8b93104e38440c88d63183a1f8c39d841515c62bb41f09073109e23142db871103fe0bec4bf834119360482313d1511035064636e86bd094e235452b879b1282209c49a8b93126e2ed45f1802d00524e341e98a7d154e2ae43d589cb140626345fc819115da41cc20986270b6e34449f948d5894e1b74014938d017a2b4c72647db851e49d23b8c66309ae4e82253c02d0052129c2e68717017a1562253c02d00522fe435e84a70fb61c2c38d876f0ee237e48a88b3b1f1623545218ac1195e296246ac6dd0d7a192446a879b168634327c5d1511ba303942ae4b3b8c8a05ec7c547db894e00b401486bd017a4e346e88a4315821eac8be83d314b229fc101879b1ac624dc49a8737176a22745c987e308061f6c1f08b3aa2fb2aa405e8ad31e0b15dc5154dd1805a00a49c680bd094e1b745fc86bd11a92e262bb8a1a91ab374446a8971135e279c5248a3f0aee286c569879b1ac628d449b8be30e721cec1568bb527c210549e98e11106523566e886490a823c141e9879b1ac624dc49e8935127e250439c873b120e2f2459e8b9311fe209c5c491cd27ca1f8c201889d120e192461e841515c620f442788c511aa45f45578a8514be4bac5398cbd1f8a487419284e9061e4f0438983cb009e0bec7df8c9b01a145f644e8bb5120e4f8450a881525c20f9452a87c1040605b41a04f059ba22b4c806893517261f8c20193f11e0a255e4ab8a7a9ba31e2c3d586f3133a284c5248dd114be4bac90e4dd195a648f23edc5a122a21f0414883cb1859129e016802917f217bc3ed802d00522fe42538ac10f5617bc0928aa91ba229fc3b483d11ee93746016802917f2129c56086bd14861e6c49b8bb527a624d45c9890717c61eac2f78125155226444e78a070322100c9468413064a4fcc9e09089217e29625fcc719099e14c423f85cb09fd129e01680290bde129c3edc71b22a248842f3855c894f1af425387ab0fb62924324900d127a374459e8bf8894f00b401485ef024a1af42538a49147e279c4d789710f3624dc49e8935176a4f8459e8b9327a6364c9f944a7894e256c5f1900c894f129c8064fc98aee278a4abc5771441129e49e8b3d017a192401680290bde049435e84a71f92192449e8b3d27ca24dc4838b891282209c5f187e112ae1cdc99a917d07a649441568a4ea2fb17bc56992530b4245f299ac0910126111a929c59921ca4f2c2b092f924a545f649e8b3d046219249f28937120e2e2491f8bb527c22f2c9f98a7a894f2504413893d179200b436e86bd094e024404991cd088e42fc18f84032781129e35e893d167a19249f28937120e2e245f181910fba4f520c8c0bd005a00a42f787e10e6e17fc0c890e51612206c7ad891b055a24c20c8c5ef024a20348a882910e061e540c882bf094e1e022ffd0bf063e15640c8d15105224fec38241258b862e8c850917d266a43943b7876702e6067c05e8125038e38d42ad80d7007d00a601686dd032200a45218ab3151e4f3c9e885fea79f2a3c9e78531089a17fa9e7cac1151e1af43d5900d1e0a24dc49a8a7f120e2ed444e8b930fc6100c946832527820f2c85f8dfd0f8229648188203033b4f3c33e402983221b74016819d00522a349e89254a45f45e459047cd87a629f2014d3d112424f4438b80bd11ea1edc35e80290f161ecc91789f7130229dc3e68a511d0648763248cbd201a24dc483889d067225fc7e283df09d23c1a3e6c71700160da418f87cd163a1d9c14893fb22a500a647a802924394fee2c983c6a43b4034782893514ee2e4c3f18c3d0806487453240298c92403449b893d126a241c59e8b9317124f949fb802891eb1c5c26785310ba213fa014c7e30c921c5c3db802911e94fd6267853109fd48761928869a782386490e436980161f520cec1910dba00b40ce8a8d1572495452086bd0c4614d422687ab1396280c782879b1ac629f449b893512821ce439d8bb5113a2e4c4138ce50fc64c142018415064a2b8c41e88c510d24f041e590bf1bfa1f0452b85bb0e2207fc6888341019607020cec19106d2292435e8a3b13ce26bc4b887ab0f36358c49b89350e721cec5da8b9327a606743f14d45969e3af20ccc1991a89490e46a8528917302d41ab4369917219240c886dd005a1af48068937127a24d449f8907176a2cf45c988ff17124f9411893f706d22a5454587ab27a6)) (q (ReplayFast.packedGroup 6 0xb1c3e29395276d3e6e56490e51b332c244958d99174530ae56783cb159216840c287c11bf20b3c7cd90bf09e22804615892a9f371e2c35e8a610f3624dc44e8f718672080c3b5c6eb149519069df894d117e22d40148acf0dba2aec56689a1142e1af49d093cf1cae2a1c1e88dad0e162b24386870f1e9615042cc81350c822ac45a78ae1106a20544408851111a1dac5308f4706162d048ed8f9b05ad1dae2cb84cf0b32439405e92530ed61bf42b093cb0bce49d44954641817a19047b84f4b8dba00a455d8acf277e25345438ac917962b0c5668a970b663d2c55853d18756102409f4f4b8dd6292c932893515ee4d3c7a58a74a79f00a49df894d27422b2458490e512560a641958ddb078e06a40a48df917454e865678acd0b422b245e593a1150d4efe36e802915762b345f186eb24c94e869d08ab1277e1c6c3138d42a77f4e8416793cf17464efc49584d518554f3e0a7921124420a445e983c7065624aa9cdc59f03064e6a9dfcba3238e24ac14b8bd2a743172421c8df927420a4416787450e8e2f4c8e3892b029e4e9619583c6a7430a441678f5b17a624aa5ccc67d1732348a9cec2eb078542ee16290baa723245c6a48366a71b0a241e0520d8b9a320468987cf17e2351c0bb920ca6f737e43a38e988a97241c44e854b116d4b8666e937aa58b1c5c05e836907ee1ddc9f1523da2f21f5a917c3f105224b643ca83c6a43b0f34220520b94f60c2c52a51cd93fe23e28dfc1691c0d259e1938966a2fb3e54527515f83fa0b5a870c5b70e1a327216dcceb05b61f82016c71b005935163d585f70bf22d3c6a28ae127221f8246ac8d50b3d406638783d91bf93ff66d68a809f77020c26d4f71a2a248842cb84cf0bce15825d1c66527262e8c0094e7d8036198c8df4ba38e8e38d2320c0670b862e8c8728641248d397e105828f0591269e33184d7134d32be0cb88f897ab2f2c53f48b9864622e2014c6eb005127d62678a009213133c434c18300d114e600e85b3125d129e20183c8889b0cb49ce901900210ea609084cf0e0d0b3e33184d7272625cc9c0419180d242fc0c18358824b1cdc7204121863e4384034402d87d60c0c1488217059100a6014802d1ffa00a45628029059e2a0c56586dd005a1c2c55b8abf0e3637e438c8f3f02b62a0c52385ef02423e2c09283d2824317bc5418acb0c92283c4eb89990d7a2a4c0908aad0bee17e43e681dd1d7a0642090ca831b5a129c4a385bb17260482167c029158a00a4565802d0e16291c36e8ab7157e1c6c6fc82cf1f1629741d48cd2859f1b7455f8ab7148e2b2c167815b0f561c2c3248a0f13ae266435e8a93089a2ab448485b30f9a07744a6894712a220546788b9311fe235c1188c1d195d11363009394859f05240ad870b0c92283c4eb89990d7a17bc9108a93272a2ab42fb85f912121f340ee894d102a33c41188ae2805b00a40168ac4820b235c226402d805a02f40148a470dba2adc55f88f50a7204142e687d506d2158452e818117aa01a41f88a82820b00a454986dd157e00b429c80bd11ea291c55b810515062f547ca8a5d12b60b3c00583690fa233d45568b1d0ece4d3c7ad8a7110d215cc5174869863a0e1c1a9835101aa0adc9df41058dba00a401680bd11ea27d452e8e5f020a0c9443481b1084a4e5c26a874522a64a541488b1c9cbf00a401686dd017a23d44fa8a5d020a0c947dd8868820b291c55b820315262afc538931b020a08cc1848fbd115222742a8833c93eb002c1b487d1163a1d9c1488f5b160627d229cc0bd1d8e2adc54985ef27a202f43b88aad0bf217dc5238a0f13ae1af473e8a830a72397c53845398f661924119934f12260c4445488ad0e7622dc59e88410a72303446784709cfb4f5c1f8829117a624b46ed832b1eb63eec1e3814f025100b6014802d15890ea656f8e42805b1b74014802d148e2adc52e82031cfa2b2c9bf8bd507523dc45414fbb884e10949cb84d50e8a4b143824f719cbe185c30993970e8e0a5c4b984251b1e1c1273ecacb0bde397c52e937f0751397e2b4810b24164fe26e0c151065a4e745e283c90c2e0a5c0084ccd8cca0cac73e4caf95c614a40c7862c96870cb49ce48d98f56253415685018826397a1d4ca0f13ae2664538931b1a46227c156402d80522b2c36e80bd156e2afc523802d15a64e2c5178aad07522a0c76885ef0ee2157c06e8e5d20490ea65fc93f10bfe1cdc3a2874712264e5c2138a70805b00a436e8ab7005a2afa0c8c7ab0c92064439d90d1046106465718841119e06420eeca150e1e07720c8c883102a056c5a783db0bda25344a3859919e222c409a915f050e0ea2016ca931596291c0c8802d15063e54780895b0b6633d4556934f14e218047a5402d948e2b2c38887ab0c921af418f802d155a16cc3e6850127e2019c267853111b21cdc3a287470fbe4e5c4ac814f176a333246cc80d1b8114062d987ab141e275c4cc84030fc6256c4ac895f19e22ed447f823119ca015440a88d9089a140439c891314e22cee2138425272d11365718529037218b2016c535089a42fc9f8802d0c0e180c9cb93a5052e199433189f597a624b20c8cacb0f5602f42f78191099e14c427f85a10ee2167c09a88d51506102c1e88bcb26a6251c39b88b10e0a0a141d448d59402054449641918bde2b2c3888a93017a) (ReplayFast.packedGroup 6 0x1a406d855a8ef30a2c3bc481b8c3618648a8858f138a4c7433193188f7306445fc801f017a00a43a187b921ca166497c927d0ac11ee601489a30322454401487fb0242007c1fd86eb0e863d6c11187790516168435e879b126e2ed491d88ed0f72368c00847b9817a13542cf80b50abd007e01487fb0dd6064409080290d7a1e6c480893722a2206c44e92850eee186c5d1891b11ee23c449883e1003d1dde33184d71a6514e65b192d283231bac0c843a982a22e0c5e94191824200a435e879b126e2ed444e8ad503222c74587419180521d0c0cc86bd005204843bb81910f3624dc5da889d15aa02f49fa80691cfa1d0c40183a9220e14e21d4c14712dd064601487430322199438181ef0f2d064635e802902421ddc3cd8937176a227456a8743075205e40c18dcd0b4239f43cd8937176a23b43a1840322161c0c3ca80bf01de06b4968842f255206449a687b912ed0ea609086bd0f3624dc5da889d15aa1ddc21c83a88eef048435e879b126e2ed444e8ad5017a00a43bb87fb11ea2c7491e477782421af43cd8937176a227456a802910421ddc0a489f4803f007c4d849f5805218545e1482180521d0c21c8e3b13ea4ecc41087f093eb00a43a18c0b00ca133c4fa936d0e0a1e548b593ae981700a4034814917861fac2c793c10f2a39625e1c02913462f0c4104ad580521d0c7ad890115aa1fec9d987ef0fe2186c605858f161d302e23d8f15002a00448889167136a23da56ac02927f224043a18f5b04460fec56a93b30fde1fc430d925b002a004429c4ad580524fe473d890107f61d0c7ad82230ef20a2c56a86190c3634a400a930c95ab43944d1853921c62862480c0290e863d6c1488b030e061c1426a85ff080610ac214842d002224022ffcd8f1345048609085ff1bf2173c6e84977926a2bdc49b8bb50f821e2c3d7836314c517fe0908bf90bfe3e2c03445ff8052302c09080bd274624dc5da8bf90e863d6c2ff85590b4225dc3f887ef27664aec30d8ad492ef168401487431eb602f46058977193e268c30d89c515ab163c331931d002223b24bbc5a100521fac91d8ad511db23b4498412180521d0c09088b98ede066630a87ee83231e6c49e8b3d126e2ed448392a917aa166c3de864922aa1ebc9f289f314ee28e4531846d0331048645c806300521d0c4bb8703024239f4032819118d6441e5d1861b25f21662635d33112dd25de09088b900c639f49fd8665279e500401448b9a7f622e49e7496f8c2a166245cc0290e8602f40c893f500d23d6c09093fb18161af43cd8937176a25bc9c987030e024c4c15c82b709ae22e429cc9310a7223b245cc8b90022186c2cc48ed979623b24b7c0290cc65002090c19127f600a43a1831f12de0194031814927e2048484f842d252a0a6411d84d712ed1dde05e874300d2133c9f192950eee1fc24b7c191017a00a43a193f500d242fc7ad829127424b7401493fb0e863d6c14883eb27422c0c4b7419180520644605c7fb220d0a6e07e803a83234fec73d80290e861bac14d81910752060c0c2940327261c0c3808c6b0b1e0d641cf89a324ae442a1d4ce7b005217b498384cf221d06463758e7b00520ea491c930700ca05e40c2819118160e7a983ce7b00521d0c9b685ed0cca133c382916b1b990a6e37593fb00524ff414d4e4f979629ea14dce7b1cfa1d0c14d8183030a393c1c394030e0631ac9838356a8071e54332822125650a6e73d8e7d0e864db42f683ff0f2a199426782210e0a0d5c14d80d5010148e618f92b31cf61d0c2f685311b3a48e29fec6eb27f639ec1d4831f00524acc9b686650cc64ff28b5c7eb22d6167aa00c61527ff409407e8568a7fb0c7c8f8c34301aa05448f853fb80524fe640187430c0a1fba495c29127422c0c49553d58aea2a5a9dbd3b714554f3e9df8a230ae2289a9e5c57515214efe2bb857515154ede2ba8a8e9fcb3f9452a53a185222f4a9cac2e903d209629c5c15101053abe3d98eaea6af133c8bc53038bde3e52962c7230fa938ae1c880df038a38aa93ac5771459494e18e89fd013a3b8c309861700f1441e88383f6a26744cc8a852078b424332782cf051551467e9ef8a8c9f3715d45154f7180ae206a7a5c29903e53b1e33281f29857373c84043f394422f2c518402980521b745668c2b15762b0c32486bd0f3624dc4838d0d1d8e0fca6a3cd470f9d30ae3758c2a9b33029c06843f387e600a49814c2b8dba00a45258acf07e62aec5618649159a4efc932894d126e241c44e8d0d18562ac420c857714662b4c53083e104060ce41a0878b018232de6558c8698574e2c98147c5952e1dae2ba8a328c833c4c903880e8c4f122460644cb8e3227d21d4c22103ce078c1d443f380521b7455d864107e62a1c1e58acd099629847a3876a8997189c01484cb258a2b22265cacd0b9a171c90843f38c82189c01491790e5a0fcc1f884cb163a2c2449589f51591190631386410f8a1f4c3b787d48f8b00a456685cd242119064048cb68c4f00a436e8abb159a2b0c56793bf129a19041e58ac90c4e395c9228f4b07f64d5c3df85a10e1643942cb80bd233e494c2b093cb0e6e1bf437c834f125607cc1148b908c4f0f2c56487c50c4e1c6c1f582cf14c2366456686bd0f3624dc44e8acf0b421f043c58f708f8b2b3c1e58ac9159a2a5c6158f9b0e16)))) (q (q (q (ReplayFast.packedGroup 6 0x27f41c692b71fe202c44978a7695fb395c57e839725263fc41e9933f17c2298a57ed2b7125e29dc4c089f7137e29445329107195d24be57e8a7b125e289a57ed2fb0b664d4457e8952a5f73c8c55852dd84364ce285ec21521794b462b98a7aa47b102c91e516fa646264c383492fa4160f444c489c713fe29548b78ab09207240c49752bb996a1fda0e5c1870346072a94ac405143d2d863608b60a50b15a42b388011cc932be1888caea47b0f441858c2ea3cb20043cf443d887a202c945516f881630ba7a6c953104e3802798d32d1fa110f621e912517613a761889045269d35161888fd1143d22561c48393072a351494a443d887a260c4aa8895155e26244e389ff151629ec558840b07a23a7452a920b07a630bc1cb8a269d3b2ac41c4839314d228fc9a788a922de16624aacac115864d6c3b48bd516ce395c5da89fd072a3bec7798a6c912b260c44a8a85152a2ae456792ef12aa297c9288b319ec20e5c51849558c922a141c4839314e62924360934f046622b459e8b310d5122564c1843d1d3a22544aa92930ae60e5c51949559cae16cc9a68953104e253467a856901de25545278fe11d82275244ac895152d3a761c483950b32375647285689a8b16cc6a28a7526c2292a6a2c5b3179625344a98cf5104e3f8450f934f143533ee94a8a769983212c1564caf855a33d46524c2f81960a8e15182ac912b395c53b898113ee26fc5468a510616102c2cc8135185e479444c88950e1a1c3c4ac89531a8a3e524c1d1250f4901d6294807505f914e63c282e70ec103a605a817501d110f62d091250afa260c29c8aaf138e27fc53d8ab1204e10f472783d108164d4c28889470e7622c4657920b0622309c5344caf995e0e9a4c1d125151e260c91e88ab1ba9260e2d087a5072a2d9a29cc5a1224a15a42b387a501de122429c8a8714fa260c4aa8a4e93070e4c1c48a3914c61b0420882332722303229cd1250f4a15a407785a10afa33041e9898312aa0e5c1c68a6116c614e2660d1250f4a159c73d9135216230ac2478c6f209613dc2f681832566330431a49558afa260c4aa8a87150a498c9a683e1129a227c2b98a2113fa0e5c77d8e9d067125564c183d3072e0e3479886490a722b3c53a8f6b1cae25524c1ca77250a0e5c4c14b6794fe2b045618aa90ed228ac67d8bd48a73498c205853914623d8452f453988163bec9a883d1129a251c4a9889f10962e4c45888270a76419c3f083a5074e398429c873b1f3e3d345b34983952a2a5c5118a5126a2260c7765295952a2a5c9968a23059e2f947f0528f89fa13dc3c2528ba24a1e7a942c3d314ed49ee08490c69e6329f452b8abb151a2a9c7988a28a47b0f4c53f5239900a2dcc58e9186a30b46143e9523783fa2e328b7c13522dd47e61778258a3c72a1454a8acf155e28c452f92ef1ec1467632d8e5aa2d701fc04180810f71459e9908aba857b0af415f8356a28b2f949a7512999ee0d9a892c6e7003d44461c48e5d063a4a2c3cb90c70cc63922887c94d1bf9442e00c810ca20f4bec53b50e38b2e44942cf5047880a3d827c5c8b5074d3c564408f9e9cfb0c443d783d11b5a10148f14e59910a3e7a6c1c73304261a526bfcc8b14b535f649a8af715022af4537934f148934ce10d92b0996b021c9474c6b885e1fda605c17700d12e362208443059a062c5c64b6796ce04fa5e1cd0314c92e0e27393ee96c7295c3248a58962f085c99c40b98172360c2cf84f10b312b56290912893eb439473d84d721ca4f0c73e49c589264b2a4d1cb1105720ffa4bbd1f90ad125be2678b169203240455f48d5885a2d0c03f472f8cae4e4a00fc6dd003d18660cf817325cd17fe2d98a8e8ab713c42cf42cf94ee4ca474d8a6483231ebc9de4029963a1cbc853401f8322007c01482cf1afe2b142ad876f1b39156e14b8751085625cc2ff8704859f00a44d1801f00520644215842d272e4ecc014801f032210ac21693970ede2b1426a82cf11a9064600f8029032218642ad90471afd186600f802903221fec30c8d7f0fda2b1417591530b1e344a30cc0290ab72b143fd87430fdd0646014855b100606422adc01f157e2adc014855b0c321d9c6e687670ede2b2c5498a830f5e0f4455685b30f8225345f18cf50fd61bac523934f14e210c4217939725b613548868e7b0b2d24069a78a708ab700a4480855a92370f443d78bb5113236b41d2870b13a124060148615003e2b14480876f155a2b2c45e80bd00521d0c00f8a831b9a100c48d8a5d15a63f44517491b917a22a4620830b145e27f42b48a7101de3292480ca8315962ed45e585a1246d23de1928429233a451200fc029003e156a47ac4291345156e30a855a91e316449c7401f805218540148767003e2c9c6e6856911db10ac7168dea917315844de8355042245421aec6a906ba2122239c473158d208604380890e9e10cc3fa481b8032006c2328d7c8f734b9c00a8cb48323064470a401f803e18640144779885e1fc230cd2cb0c2a39942b4455b9346064696686151b45007e00f80290ff6200c0c893a3126e2ed45638223a4f611cc8b24191a46e007c01487fb24f616849d18937176a4d22090c42b199a020200fc0290e8622e40148743033200a43fd8121003e0fec0c880bd0e861bac3dc86190c362e8c111881b0eee4c645fc80810ef2) (ReplayFast.packedGroup 6 0x1b9c3d280ed00b20e640148c2f19421dc42f786130c2e145c1a1832d02a203f43cb856b017e191c24480c107522b0c5258a6114ea2aec1018b60875337042018e1d0f560ea487b85b322ee1f8c51d909d14a1145e33184d726f21d1c28b50f78f5637040088403052e1f8c9d98bd28ee336342b487710535387654a8ac1133a297c5248a1314e648b455c8309046611bc82f88a9120e22746698f3912fe3c1a076c6e70f4a00a402c83251b0e0e248c990f701da500c9708493091e00fc9d581f10782387471d85650b2e363426d84ed097503b619286590cb603b287bc32519423954076c955068603b49434ff78f0a1dec17383049e470d0c07e856a87531eac5348a3f21ee295202cc059152e2ac43748f2280b30ea402c86e9173622ac5f68c1b100a4e6c91a823b0bde3e047fb8a65254210449f14ff7a456340c7fb8a5a87531ba45cd88ab27ea32845f6880504763e043d583a90bde184c30b8b1f1b820cb40a8801108060bac1e387e3079625645da87c10b664f8c8bb4b1f8686043458f43a9a80240945848e3b07513e067c08a94875315a4a009025020e370419683a927260bac5e94f2391563c8a93dc473258e251a239c4730f813fde18483e108223bcc5da889d116e4c1c3e04ca186563fda5e1c5b32601016637488ab256e1ba4455927b00b22f6c6179235273617bc950823b12b22ed45e1841127c615cc50e8ca114614f8e5118a9514a20f84088539b8ace15a4a008493280d30be9b08c3508ee4b5211dca8b1312271c4ff8aaf14d2289c52a8411061230ba02cc325071a361c6bc86590cb64f8c0a88109186202fc21380590476184c9cd525394d64d3c520492f950e3dac54b892f156136de8838a2314a2310453b43298a8a0cea075c103071e1e946db925302060e3c19480eaa8130a741e2540791ca3b3e2cf8ecf0b31387670e940583da0e0aa01c4b708be13d2943c6130c2e4a1a6bcc325084a35e29fdcabd12262912076c15127f6042421280bf07860604076479d8f3a38fa713c5d3163a2efc71354018ace15a423088e50b3d01661968109084a109c02c837ea7fb0b1c2004c5d820631729fdc32513fa040c1c78ee30c264eac86353f5864a361c1c68e550cca4f8c61881510212109c5e293ef80f20dfa9f1c03b007a0dfa849d09325b133e667c87e0a7873afc3e053c189aa16729dec5970b3e05242f648c188221eac7058c3d15c64fcc40a8953037a0f9446053af83ea19fa90cc315102d132e18f866505324ebc90c87450026053c1e384cb217d4e860a883a92742167a9c9c1510876004411d83c300ae4e4a9d9c3cb1a614ebe3a3829724314e9e95e822105862f4a9d1c96f00d14e8626790be8e531ca46e553918cae0c7c10a8f4aa71f018c10e8b5aa7131ca42408d96a1830c7c85f90c106a6087406f8068965b2cb421d537b8cae1c749d390b98d2a02f434850938b260f1267ec059002a37ac84990b919f94dd681d829ca6db3f0c53a4dff871a37fa9b0c6db1965017e184805f19814d2630d9331885a1fca66eccdd1e31235621688d4824304841968151213d23560a78de3010a186c46a932389ae4e02090c75b052e048433190a589ae1c22014c805005242926b7c32506fa35bc1c153218fc61f7c2018737199933063d583090822330298cc085029e16642cf84f11c7639ec2f683c70306113498a84db00360a7298ac4d7053201fa989c7af0f662b3a753c7b306223a9a12cc21b217a0a0c13f82e304b146168c28b0e9967195c659530f872637fa986c42f26190e061c5838080bf017c82f4c6190161b9c29a8c60a61b1ffc3a887f0a60f152419d4ebb9a460cec0fe8ebaa557195c38a925ca4f720145fe4e2f8a6a38ba617c3e1185d48be0229314a3130e8c8c44159802e0562194c017065147f631180b0963706c458d512b8dba44aa8c3c725245d41a633192aa90df0e448fe46bb80ae21ba0ccc753033219748348c070fde187c35d516d90122dcc6dd9186a2cb1d4c40087ef0c0a197430787f103621aee03c86bb012e0bac384925d09e6440a280c7ab0a0111360a8844c80bf00d402f507f812641fa73ace7522c905668b6815893071ecc4c14329865249ea8e6c9c72399479e18f9388963702148f346f78dee2c6a8a4c0672291324e30e8c929b271afc6c95039863e40e2118c6c1046140d60339034a5f7155c9874e538926394a5d6c7b11759449e30a91269c3f10a470f409b8616026a652c30919494a962e7933aa4a70e1c929528b80c64dea090c75b0241498e18592a4a47748ec872524f8f5e493a437c2c710dd32ee3308cba91b7195446d51df8c16477a73fc6651cfd45161d193749b07196c6c15101811244027bec7d924c531ce22e8c7280af0b1c02b4f2b8122024c2244cfb8e3a3df257ec4130e761f92397c7150e5d27d605182d69307102c6ac8f2b1d0125562b493cd0acd24be5198f6114c110f621e8805251510f68928b6b087a44944fa8ac7224a10f44c1928b13ea1ffc4978393072a0e2467d895493eb27d457e495592aa260a67dccaf15022cc455585b31fd228b2657ccfb15152cc65588a331ed629d452591451fa124be2b3848f087a44943cf89830ffe2bf44978a85152a2abc52f8acf24a24bbc5984afd8ad2195c38a87970d2202ec0f29024925f260c2b480ef15fa)) (q (ReplayFast.packedGroup 6 0x4b2618092c8a4a7494c53e52a79bd6004c953540b94f6326c510514780ae451aa04c39d04f5501e21791d8a8034fd42b35375a6ea165a9fac51908c23b3a5cfcb9f0f354f8e216814f20754e8630a85970ab24dd67168d5ea6c70c7c47844678922119a98bc9b5148d235646a9396a5f343942cb8599099e050c6fc92f8829b05342cf52958f220e9a93bc36f0d5149ae38282b50efd49661c3837c99fb10a467e42838606085c1414cfd86b60c948d1903b0ea21d3c0a78cfc8427196c1098690a41b0e448a051bb9572297c65e8a48a2cb05347674b53810e2d4a8a7c89d176a39d492c8ab8a2671fec90650ff957249e498b50fb87c22d0286fd29514413eee24884b09f6b483c2ac4f37a1c6136c76780651cf13afe12286b89b8f06f42214d8d81ba20926a6c31f1c6e0fac15b83c696a71fdc0d48ecf0b3e118472849c193822092268ce8d09a22d4c7dd4cd9864a23c2633c79508cd2ba61f08ff080bb0f8402e83091d7d206e0e4817b229d200632b91048ff3035c2af40bda19a038c1ca9133072a2b4c05e87a48fdb437c969475d86c62f948e9461b88661fb40d4859f10363b3a263d36314fd039e23e80e68937091c1c68d251b8d03b636b9190812f1d5c3844029a5c20074014861b085a4d249028f370ff249cc0a7842d0c36021498c831f0b3249dc73d94088053007430a802881070e544dc402980520074970824b093603b493992e10d9200a424d88250052126c970801d0496020c00a91bb012d020e00e92e10eba020c5748cd91b19126e970801d0496005c0a88b090022167c3ae84d5098e33646a6424b885643ea076c0ed00264b84330801d0eba319a076c01d25c2209401e80ed13b243ec00a40ed8eba126c3594029803a4b848b288010c0a3cdc602842b24d50076970824b26ea197c330865d003a053c0d8939c803b4f8c01492e126ea1e54125861301da0074008842521fd0076330865f003900a69f1802925c21b3c9ba865d0cc2197c3ca824b104a05449d980890e9a30bc7da93f50d7201e49d053f58aca02fc1a587a49f6b38e471d8fb4a7df195424b94030ad61e940918046a7c72db497053bd99ea325a9d9c43b26314e861748c22a73b021403f832d26314e4e5ac8012a6eb092c30b93749a631eac69887dea7174af41e35375a5c2092c36a937926ea4d6a9c4c41114e54e064bd8a5ea6f3147c29186b2a6eb127496b5319a6ea0f22684c6330f3d2e9e42e867f066e212a125d2e10d9e2dac1254b4385221c6c381424ba5c200a412586610cba20940a88b090ab6167c73d8089098e34222adc1510ab62c22125d2e10d9e315c5d3824b00520cac97086cf1686276293bce3b0b3138e60328e38974f4b843678ba70e9649dc359859f09364e2a5d3c02904964b8436789d9035a053c5a1859f065a01fc2308ba69a9b39ec684c5ed053a06145e94b538a3a146465d428d851a0f1a2adc55b1a992d0e40f931893b34d6c03c8b530d69092e97086cf00522d0c9bc8c5724e600a45a192e10d9e092c01e89d91a1211849c0859f0e9a052435a85ed05c613f427b877e807b00f401f86b693b3165c2cc814f26b6118401f424b9686092c3a08df913b205245d24d09805239ec97086cf0d6e1acc3a68d09053a053c40f8e3b07892ba624d8ae8a70700540099024a6f3197c3309024a3a3295c1848a6a84972d0c6db906d002a004c01f91d10495424e2e89179163a174c391829121252d2e3cb93d716961c943ea535b8d6e342435952778a3a1464359526ba4d649da3d3c80b0f4d4c8e39b8d00a60f146425852e1a0020162963cdf90e0949ee094927b087502066178bd306560202752c3091d49308e1968c22a5370a1417a4dfd8f561f8c6228dfc9a031eac680527b85ca1e0a937c7150cae25ca916d0d30d1e13cc0344c478f56311a8eec309190943de0c78442a1a71a4c162868e9fe30c249e14db7995e053c5a18de300fd32be04280872645240e10e835680b3016421ec61507534b2c2b487ff1cc90a064ca89d3141620ca11dc98d1396280c419401d92060072076c103071e4fbc77140eb8602090c140405980b210f42f780eb247208ec1d480ec912b2b3c5b38cf71cd503b6373805b01da1e94657929b112a2cc65988a86912b03b4657929b1cae39ac4ad8cf5112a2f0e5e18a7a912b22548894bc394d24d3c51f4b67950a29249a78a7287532f6c075423b81d6079e1c48d2e81db4d6c5b340eb80b210f42f780eb20ea03b4046925125260f4c72b8ff11472298c84e8e6a81db4adc8f18f7d047639ac4ac8961176a209c9a885b31b6d03ae02c8c1b01d649ba02cc6e700521e940768059063e42c41ca87970752500c249848f126648d49cd92e1158e199c2f786170026079c5e183cb24f62b225e1c31f26b205246174933863e1e5c650803f02a24e8430b8565002202fc1a58c2e87530e5418f8657233a19649cd83430c26185c0a88011185e42fc1a4938880b303b437387a5005201641cc83a9246a24cc5638aab1592434c2f792a112b22ed45e18a90a1a71b9c3d280291b1a15a42b381230926123c25d853109b64ef2499c0290dce2d843098617126638748ee83429c3b196c0f54933865a054407e8011017e034c6108c2f1c7624cc8698d5f1b2d30be9ce83c696c315a42b380fd091e4e0c0f583428753) (ReplayFast.packedGroup 6 0x10e4627c21916b52e3e1d4803926924b3470a49c588521fca496c2150d21235645b8c4f06c11de601c860507521be69578e148c2b1d7c3f743a9900600e20a8c7510ef100e630a83a900710536959935882433b0c067407f9e9a2f2a01cc07f1d9e00e426a8493224d00e6767807f0df22ab40908615272e341c9cb8a8300722a4c5388151171e449c08081ad09ae28bc6e6814d208e29720a8ca71150610149cb8039152605446c2848f145e05349264151a72e368c6e6407f80fe1be40908ecf11aa1d6426a8bc5193e2d5c0a48151077a27144964ecf8df22b1203fc6f90242185403f8ac49d7f053c7674e8d8caa1b1c35949c59bf22c0a37cc9c50c2a048400880391b0a4f3a0a6d2b91cba1be40a690249b174d749254bc397862aa2611c1ad03524fd45c74b4b94d2231c1b1401180224e0a578c7430fed1bee0f4825089b708cc134407f8df64e5c657842d00fe136a37dc75915e21fba03fc14f1bc62d2c03f86fb18452d2e8498b4a95e3135457893d70f8e0a443824d4b86222a0267ec66113791dc615b829c8c330e4412c455b863a03fc92c4379a4ce29aa090c61500720484970875f16a1048630a855b085e048401c861915262ab456585b30c2a156c2158a831796254c41389471162253467a83d10f5e0bcc3f78403010a29c418883a71c0204d4517859919ba48ec1bc92ab18de44944808a47008a1dc425d877317453376a00859e8ab71d443fb41218c2a00e42ad875b1b9a1fbc1bc92ab024231ae5798b458ae22aa450c8aa695e72a3c5468a198d7e1e6a090c03902424a0c2ad875b0c3218546358dcd080624dc5da889915e61ebc5a28571143229a25a2c7af0072299450cc31114312bce49a8af70eb637342018c6b14e60c446a543798cba0de43b7925c8ab7048404486150ab528661e88f768c33185430c49e19dee2962476c2fd1e1d231e53d840514d1156e9658569091e3cda090c55b0ae2048455548b9808a09623fccabd0f731afc55a461b96b6086403446198ea22d122adc03902422a42292c71d273233ea268c3e30475119676c8a3a887b0234516439b85ee4a6a083c6d91d7d00e601c86051006231a01cc46522a200e43a185cf1bf23d6c4d38615073601fc0838568873700e421e94170c2a0e6c232874322a2173c6fc84d11eb6269c008902489a314ac26a926a88cb00e4579839b0c2a1d0c97c8a1921ca4a9a1cdc615087a505c01c8743010a0e6c2e791511bf2269c17f8ba30efe159c2b484a1273d0e6e30a859900720484042924686f3021404492050cba276205cd15100f7163c945403b8eea0b84381403980f6185421e94172742173c8a885cb0172120c23a8557007200ec18e8d89228e0af41bc874925c61d3c33390e324ae50121bccc6b0fee1dfc4f0852b0f7100ee30a939b0c2a01ec9d085cf22a2172c05c84750aae00e401d92e30ea21d3c2cf90e30c3204ac252912682a7458c3cd403b8c2a01ec9d085cf22a2172c05c84750aae00e495d861500f64e842e791510b9602e423a8557007210f4a0b803b13c21fda01dc4751e6e3b3c2ab85cb22a2173c0e48d8b0f7204ac8a382ff095e1dfa01cc43d063e42fc67e8e371a9a4f8c1a98217042205440e4839f007200ec09540b9a74245442e7807b087a505c05c8c21282902e605c807b2742172c2e78615087a505c1bc81530ea2506a0a9c31d0b96173c63587f708621ee40a98cdd01ba45645a983711171054e0a98e8c86f301ec56987f8817301ec56993a122a2185467e939a80f702e423f847509061854899843d08ca4bec03d874925c61d443a785970b3e438c30c85a10b9e4b9c8a7861b13c245ac09987f923c208fc1c14133808a04aa03dc465017211fc30a922d0b9e01ec3fc8c6b0fee2784869407b817248b42e785a108ca4bec23f84750906185421e941722661fdc4f081c9073610bc09987b9094a12bc02291d70a4a453c2c9915909a20de403d439b996a3cdc1cd4465817211d430a846525c61d443a7859f0ab64b3a232c0b9087a18548d1922d0b9e155c26d846511da3732916c61526ea02e230dd1650f7102e630d85590b96173c91680b90c2a1fe498387f728371d3c68387b8a60f48b42ac861b0ff2172c2e780b90c2a10c4869ce2d0f712d4e12391588ff318549cd461b8ab2172c8a885cf245a185421e94170c36308410990d30ff219648b5461b8c2a27f42ac85a1245a02e430a843d282e44cc5a987490e9e453c02284bb0eda186c3f94b538ab2172c2e785a1245a02e430a843d282e44cc9838b53229e403c6e681a927eb4fd42cf53078f72054c3fc8e8ca45b185421e9417260e48b40a7842d09b6167c3f993f50eda12c2983c55b02a2054c2cf522d8c2a02e4716938289b710b43fb41538a564c1a05cc43d0c2a022404287510ab2173ca0d8c6b02a6006405c8ecf24fa11969cd839b83920e6a0a9d41b0ab2172c2e780850112185421e94171d1a136c232922d087a505c3a880890ab2172c042861528363a3426d85cf02a64fd47288c6b0b4244cc8a7900f021a2e3a8a7d14f1589506e3a8842b1b995066022827ca82f1b4400f5415843a1a5aa09c7490da21ae2105c2ff0dd608f4105827aa82310bc12483270705453e8b1879b229e24daa07c38b008a03aa1cdd22f073604b2a06d1d121fd3d4e4f58f5313cd))) (q (q (ReplayFast.packedGroup 6 0x3cbc2939235169639c205bc6cf14e60e4c52f8b6b016e2ec42ae8acf244e46145b48aeb01de17bc77c40b7a39a1e5c05b9082a44f2b3c5398a5f06123df492351cd8cbe19847248b68a33b420c06e8398a30b446c91a91510cba1d045a14f5b97e203947af403f808a0e4408080fd1eb600fa8bbca970b662b3a8a0c31d2281456e2b281af26b544be1e58cd0a22726e41c483f2a21f0c741908c7b234a48ea7e8d12f1d1d3e0627c83572566155c2f241c78c76190c0bf81c697732ee43cd492380ae061433189229ef3015c0c286630d2a248e27c845d124601a2798c47d0ac2015c34a4f2593f6004450b4e638f5a29d40088a66984735948ce881f068611f46118f249a8b185c2b34d1fa05e443a03fcb6d0d9e01fc68f8bb11561347e674807f137242c42398d1f1b3e06fc6a288fd176a2f2c5438e891591351631685271a09347e4dc839500fe367c519407f80fe33a62f78aea98fb0c7c00b80dd1a3e157c2ae863509f21bee03185e880ff1bec4dc839307121edc3ec807f17f61eac858839516da1b3c6828aeb092e2da4841852b0eda1ae40d7929f00f218849b18c7d128e35145c98e628df726e41c983890f5611cc5b686cf14d21bec57589470bde33a2744c65d103d347e9d38d1e98fb11cc36787bd1cea1c2c797865d0e82432463e4d458fb23dac3d58953176a209c6a28e891de6287a744c7d91ed63f42653c5f31e011ad612686b498f32b3c2f98aa29803456c6f54b4b980230f2239c6cf184e11ca4a1ce89159d11ce3678b9b08e5246e5c98c6288e7168423986cf128642042ae80dd244d11ce2d08b6d08e6246c03f9239100a344c54885a3153d246e2d080110ffe461486944738b422db448d80110ffe11cc869491b96da168403f880508e7344c55543f3994e01fe367805b169601fc88d8f81256a2db486986cf00b60fcc50f8a23144a17cc63185371cd2256438588b3250a28b21f9c6cf0ae631e4548407f96961b3c5b6805b128600a42398c7d00fe25341f98e751ffd01fe563891b00fe444a63ec6cf1e5e197472e8d65007d01fe63e8a7500fe28ca63eccf51cae3dac1e88bcb249a3fa463e894706223b044d589e3172622c4780819b17ae3de248dca23152e3fa453b44738d9e00a47b58b4b16da016c99f9313239a45dc7988311117a0f445da84730cba1d0448d51cd96961b3c02d8f809fff15cc54a4f318b663cc45114b4b8d9e2db402d8989138e27fc5588a3f144e29a454586f3155e104494d857d005229ec18883d1239a16ec5a588b5117e256c1d390e71cd62f5c0cb82f8969729a453d831119ea3ffc5a551cd94d20c4437986fb1e024d4c4a6851119ea421470691cca5371b3c5b68a6908222abc37990d30df6251c5c987e10e6e4fbc7c146fb9c9e1ef43858aab0cba1d0483686b50df61c0a942c5850cba1d04765525982f24e2a92bc3c7078206a40944f6b9ed645149854f298b562a426d3c41114cd1d965fd8da7042a3ca43b28f2c9b4f1b3c6139257093a19543678e8d1b4e4962935ce4500d1499e8a28e9aa4b3195483b8e8ca4af1b3c32a8d65007949365348a7514e6287c7f48a629b4f369c3b29036a497182c31d51cf9efa328491a4bf586122fd26bbd03b1aee0f0a0e4c17d033e07228a7d0bf08fe2b4a77ccc3d08224ef44ad47ed8f563bec77c85ef0ad203bc8e793510b4215747a880c10fda47845d7ca690be6299a3f6d14f175e1fb28e7c94d239e254a77cc7ab1df203042ae85a11d85491e5678aaf146229cc52f8a8523c23bb291dc1af0acd48b65308a7521ea2b3a77ccefb1efa48b445f91e1113e293477c8a62a45b3df4735895b113e1fb497792de8fdb3bec3f651e191762e4c45f8cf51cd635ec89c51d7985e4eca8e7ccf5104e453a5fac3cd17ea323a8c5d2d5078544ce8998a68a29f3bec8a7516b985e10ea8accd5926161f828a7d127227244ce5268a1f1dda298a893ca5514d2104464b51178f622a7a146c32b0519439637488050f3d1c963e987251b75438e10e80689a13227c46f810f152e477464280cb14ea1e441858341150e07d400e8aa50ae62ac460d8a4b008e080c55d86e1100e2b3c2d5855508d212ec3498d090cb6255256acab10aee2b52869cdb115462abc2d18a94a1371f443e783f11b75424e44e88b720420d041879047901e0f7c57042a387c20a8a812c05723153fc623f85628937197436b849a85f3110422182f92775372e0348bbf1b953dde30e85669eb7006c10690bd18be004c24984f484ff083411f827e9e9b03947c84f3788fa3912787c0fd239d3c361cb8dde994b24bc5f9cddf25c124be1c68bf307260e5c4974bf38726298454b838d14ea0e5c51980cb154a4ad45588807159e446c1f085ab1fe124be5308a75061228cc54b801d150e0f34642889b15ee32940778bf3125d3b3e32b8ac89d8739ac62293509ccb182c9424e159cca159a6e6c3e1082241cc1568953113e33d441383392136417a6b8c3e106622e2c9a8801114f134d667a82ac81372a0c04d8a5c9847195c7868695043a085488b84f100d12e3e40490a095ab433451944198022106201cc2031569004600893f900711de638d8d710ef9181610e8690875340dc4f5415d8316057469a4011807218141d48b8f00222b543f7401187521de401c86051c2a308c0084c9f8b92) (ReplayFast.packedGroup 6 0x293453589b1146d314e62987cea80b0bc4171877ca3631b5424b8aeb0a4646c2394c6dd0e51411e0078fbf208e0d029eec5d727b941de83b86b29b034b6444a851d18e535b66b68d3d1b02004aa00c19914b53f3e06f8fce9aa719546a94ecd860a1dfa308cf810fa9036606c83428c1f1ccc30241ef8c1e07ba256c6570e2a3b320f7c611002502060408c2f03de12b29fcc83d27c7222c70353cf8d0e1582196cc730a3a1c0a073c33115764f2c1988abb1602328461a832d01ce0d0a9e5c657194230d4774832d08fa0d0a3a2c7450e8e004a849c2030d821924483889d19a619f47df833d09d211b43c5879121254ef62478ad8a777068c0d08382900b021c402446b902611ac40a53a78dd6494a985c31f078d448e18890451d3538ce381851d0e0d24ce3aa8e32886f0c7c4998b2b086d24ce18f8297185e0f0421282f311ca448c1ab893306a513ce381870909e61362499c089063e32843cb856b04424c2c331893300ce136474c5123863e30bc05a8e5519420d0a21bc31f086e0d441a992bd07820f1c0d49123002510de18f838927764af414c83570f2e198c1a18e49016a0f0c9d3843700254e9e04393a708754eee1e083c7270606a44728013274f18742b45123816a05d40aa86132222448a752cea518794e963f787f11b3a06c400950f387c243ca9d0c65307854e7e85f834b16cd4e6627c855e8c631094318539781c206142ae538b8b462a92497c6ed125e30629c1c3c7078206a421d53819e362a629bac42d0856004a98ac5cf25c1036e06d8342a4372b0c53a8a4b269e2a1a349c47d0d252c2614c93a4889b195c397871524de2d0c38087030026486c98a8b0927ae060c226441d8e7610743f04efda2061c12327c64f1df9430e40190c2a6c712449acc47509614d569aa8acaa5eb197c24e85670c1246c62b5915b0acd443e88f91b09e6b068431e4d6581ca17642ae47578caa33546b2910e816713d424b856b0ace17bc0d786010c12182c0598013235e04349738f350d7a1cdc3ab8ac5279628cc51287b11ac513d69e792f48167125c2b3856b035e006405993490da24a9c97384f50d72011c137826d24014d2632a86cb25cd4c2e1628220a5cf4de49ad510fa21e4b9a96fc65d09e6440c96f53078be6282297cc5f315154b9e19091a50ad54b7e37886b2a59f1d047c6433fa4ce0cfc6d652cd82861672965c5ab152d4aee62b8012a5731c64299877a927724ec13e52b5848e4abe3698c48a54f1d343a58012a53f3dcc2b74e77892a39da94dcae3103a205449393e10e794a1630e861f092e041c0095253a8325022926c3871dc5266e9258ba90c161764085899aa48f08a467c523b8e923e0a91cc8030c161fd2913cb9315ee28246bd8ec09e6f011479b52138a6e3ae2673c4f918d306142f4403f891e00fa5a9c42f08622d4c0094c51912e251a01ec391008a1b9410d920d217a0964634832308ee00f20d2c04513fa040c67381a518a1473e0d88d84a39b04045b4519d8c3e18740095183806600d480f89b685bf1f7c16f87e2a2931b946094d5d8026183c6ae50578cae1c743e7868f18a713e462950398862004a2eec7d30bba386a4c3c987147901866898dbb0e2e1f4415c85c70e86415c03045db99ea212c324925280c3018438187050bb6198c26c498f89f61562402c08908750536402814c8577022426c414d87de1f4c15d814d0022173400e42bb87de1f443e984fd23060c7c00b82bb1c3601a481c80b522910aee03181830c6905361f787d10fa613f48c1831f131e0aec6de8069029a060c0f18634a2f70c7c1f7917b1bb1460e18f83ef0fa21f4c5bc8bbf0e6605e4959821523cd44562f98f948df3182c37c509b846627a2841cc1d0e72143435546a78f1e0c34187881716f6210439d86a68e4b07f478588b6875b1c9484d42a58b1613943de4287875a281415282869e6f14d437584b88e4b2c8c3924deb8616460a6e0c5ef141134a64248947190d343629b88489a0b175c6894c7d88220c241514c238dce40fa5e9d0330bae0b1c0304b4b8a6a12ca009c01322292c3e3938b0e912b018c148912c816f4dc405b88950d9e26e45a5919d0ab902de5ed80b712632b1c25fc6db100102de25f8ac11bbe0e5c05b44bf811a2ae43248a7314be2abc5678a31037e489c1d18931045208d411b84bf17a62b1a25fc309159e104450989db133a2a8c88d8c7918c63bcc45b8ef9022222cc0558f0b01e60f741ef8863108220d409e85a5097e16225e9cca1157219245398a5f061210446118bd3079638e41128443117e217444f8cf50676325c06080ef0abe484c2b58d0d094a01a415f827c984732e430b8db697a7308c2498ca11a520a5c5e98b1e926329cc557922714622b3c208938119ea22fc4ad8e3d18c60f2c5518ac71942308c247893117a6370414b8cb90875308e2b3856b0c2e184c4728deb18f630ba44ac895115b0e646974895958229cc5248233155e28c40df88ad112a2b1c32b8c3521023cdc611489595822ae45638895063e328472a8d05126203745b3c55f09f21572456cacf08221e2c91a8f7d239e0d8418f8cf5186a395445f893108860f2c63e489594921b045398233112a2d9c2f788ad0ace2cf43134d05a17e328463e893096972abc3d28a310b422b3c53980b7008e2bac24b8d050bde)) (q (ReplayFast.packedGroup 6 0x29dc05c8473149e16844be89f3137615740608c7ca5f729ec83a8a850b4e29e405c84730d9e39cc53b85a10aba15647ae8f51250e093c62492fa9ce71504739862320ea4cfaa2bc65d25a31b54111449b82aa126a739c0b914f61b544038a850b5650d453c40b981721b8473992e114f229dc83a9457150a16ac9688fc31b422a1c02d8ec2a5a339cc968540b8dc2304a9a6c6db16d54096413940a9ce702e425f8a809c2b3f045744c4da28234cc85e8b9b8cb2037257fc60b1c2a2ea205ccda101711cf639e902507ed02e683a8a7f017229e45cd900115fe306c51c4aff950a29ec54385f314fa1b0438881e704b62a1453d85a714fa3b7c4f989bb149e4a249a5934d0766305c4a689470e1a1e44187830d113e428c44b8aff06812e6e53e9075150a2a1c6268a7f0fda28e43608b9a8fdb41d40468bdb0dd22dac3f64b9b94fe29f454390751dbe39cc53140b9989a29f483a8edf150e29fc05c8a63173628e43608e7384663dac7398c0d0912159c2b585ef01de44a47354e73922e2cf46a4895d06ce35ec7354b9ba0ea2a14543808d17b61ba45cd87ec8173306c5408c4d0172198c26b9309262a4544739928b0e8a4a1c68340b9989a44445278ff914fe29f451c86c120ea3b7c5429185021215a430b92870e8a0ecc5fc870b01721b9c2ac855d0942036c3bf82ff00d1313662692d1944229dc80092d0989b4b846d08a871d3e29dc53c853714fe29f4324945f189a29ec2f98ea5149e3306373805a989b29fc324897d13e626ec83a880b150a31346608a4ea8bf31c453143b387662bb22a5c1fd0a964082a04c6eb1b35375e76f8dd725034a04a044edf950a4c4c0088dc29baf375c54387fd00c1375e40487171dbe3a7a292c6570a4a375c788545d8a220b4c41e545ba1020d5aa2cc09d13fa090c7b95457a8ae400453d54578be63684543543f8c1a04045f453e382d24f8a419d3e11b2620ca940c01125013f4e7e9833d0682418c3c782b3197950ee3628f450cfa3c1c15990309abb0e2c0d24789861e031419e454b8f121e343c8854a9a7b357469e943383de1fca733cec90cf619e40fe846a81773d7c9888797287602ec96b87d90bae15642f786010c1218342b292e7002631cc35e94331ccd50ee2eb939d88ea1562988c65f0cc239227d3c9391f4e064257fc02315fd47861ad91e09d87395c76152678f6e50ea6c5cd8b14fd1d76184875ca3db47ac8f6492b802224aa8c2d1eb26212b5656a8acca16b0d6c93343f3a16a0fca20ec7b3083931768c2931280770b9c01d4327864e3172926c14b2739444e190943e971f175c5c74e1fa16a444a676c0111c3d18c6192863095af0c7492643438ea633b20aacad723d5037606e8342828b05141a1414b82960d0a084c1090685034e069834281af035c1a140d581aa0d0a05dc0bb068502d605a8342813f027c1a140198032055200bc01702a9043600b810ca8ab288c5128cd11461514e2418e4498ab03842ec8c5495b7011456d54518dc62002a27c17d02e62c229c4d389159d51363a68a4ca8974b5461a5449852e0bd2a23d19d26634cc40095445836a1122a21caaf037e28c2774c6e11dd1357669e84311ab951062029188a87f08540f9543d952a2a2453b8a2323122a2aa1dcdad267d50e68bb8ab09e333c647fc834298630f4c53149679862259c1a14147828e0d0aa1bd0bd01b20d4a989d3131cae2a12a1ac60115d550ce14a8096a8632f1400949038aae240c8a84fbb88ee3eea342c0130eaa1a128bdc1831b7a173406e82b722f5151e3c687890f7a151c33c542f8f2a0dfc0f690c6a55b038c9565247861219243608efea41f08cc3608266a3c7223c7034edd8c9208cc3e0894d12a621746788827142a33fc60684430882143c0de8edc9a6b34d47de514f863e453c82751af861246ba832d06506812bfe2c3858502be113c57f4e1b8e7a0fc45918dbd0f9d1cf63e985e11c3501ce03880730e7946be1018c029a770f841848d3a9c531b545b4822301fb03f48d74c17982e0ce2601c2ad07c238a235bc6d5092e300c35b8737248d27660d889d8a36311a47e25165a7de088a6efd1510ab21574907847f0bcd2fce071906a9737170c30088ab17363d42412d2a70d711d362088a6084df09bc5f9874d0e9620925f9d1b104df377c36b8bf304de2094111426f892a1ae413791338a5612e2412c82522ca004a5f9c2452351007600e839717e5088e8d88c02803b4b8400e8aeb2352185c953401d80220074970942f18363dac77d86d720ea08a45b592b723c6088c4a6895319ea209c1b09132a2cb185c00c808722c950be85a92e086471e541908322994b0044652542d893a3942a15c18105860d3c1fc4c05980a004483a9234980b41d4a1446158fe6301430a842d002550a67378ac6a2eb0f1c617829ca14f45d46de8733214d445e88b8ac8a84f0bbc12b54258e86182c3f754238612373283ec61d20f94e2e6e1934c8eb31d643ad8012a34b4e2c54b4b1f8036006460c848f071a159c2b581af163d09061208b7486470c7419191a520ed50861e98a38a247101489152f9a5f22a22883d107152d351e64085d71a8e3d7aa0fc087010a1d82a0ec40b14f102fe05f8342a83717cc55554178fe206c43f75415950e0c2c530540995021ed454f45db9df6227c2ed84c69363) (ReplayFast.packedGroup 6 0x1afc15880d114063aca43ac301010a0114685823d053621d2816d19d1c5a25da704c6eb04fe2b2438585351006366c97d877b03de1d3c70780131522082613f8ac9100614d42ba8643038628b20e7c7b704fe2b240088a9f285200e438583e50b621f044a6895317c6209c0a986eb039e14d44018d9b19d207bc17b94450c85073e3db827f15920044a1483e5153e16c43e0894d17c62db470486bf0072054c375825b12a6209c44f815b009e2aac7268571037a01145488e07201e22344388bf314b640b41c58a6f114e2ba410480c1039e0a6c31b502d808a41ac0d280c128192fce1c88bf29c131edc13f8ac9002250a41f28a9f12c716c45dc427f8f322db401c922b0f56477449b893d126a2ed459e8b9304fe1af400f835f153e1b244b1902c84ff3824555853523ba25044138935172624f459e89370f562db401c922b0e1609fc8b192e306be40b420a818f1c82111c39b8e8aa5c700e413f91631c122aac29a91dd1282209c49e8b3d126e2ed43d58b6d24561c2c1f287c10b4216c40b48a9f08920bdc3bf87371ac61a942f784890b2e4b8c2584e0996da1eac8ee893517264f9c49b8bb528e6253c3dc93ed28c91ee620a8e0884ff2db43dc825b16da1eac8ee893517264f9c4a08827127a2cf401c922b28e64f941af9387082a09fca328a2d009e01241f281bb27f14e1e5b687ab23ba24d45c993e71282209c4ca9473266a43f486b881528ca22340c7947484ff4e1c12d93e314b6477449a8b93127a2cf43d5803924562db41af93e728e64dcc20a827f28ca2aaca3ec3e50b722ee29f1d1dd126a2e4c49e8b3d0f5600e49158b6d06be4f949f38941104e24dc5da8be3132a51cc1f08c871e560ab420a9465107a013c9f15387a3ba2f8c3db838b07224dcc9c34c5f891e124c022803f025e04c406a81c3041a317c009427f808a09fc29a8e2f0976116c06a80fb025d47768ee879aa6b3123c9ac4d078c1a341a16ec6a905ba1a9287bc41521ed413e1c3904e9f5f29bc9b98faf0f81436e86d87c08d171ffc345907d288d51860468a44a7b34f6452d53a59b422b12807c48f08ea403a8eec7b916d9473600f877aa05b00e49158b6d27ca2654a304e0fa23e4282674c53520592f1e2d88e0e96db00e455e48d58b422ee230ac309178e477201cc43d14de00e43a48ac90e6e23545628c0508221f8430a8a5b07c242740888a451e1a28b230ac8d500fe2b1201cc8d5158a301421e8a6f00722b245b6880b155633a454f85a718c625645da8c870c2933a646a8ac50d9e10f467487a504de01fc1cc50b3a6fa02fa674c8d5158a2db44058aab00722b2421e937314de1b3c6028f0d0f4a29141ca8a5b07a6427405c8c630fc62a7c2f7942d0ace49cc9be93f49897246c4a34b6d91aa2fec562461580fe296a01cc8d5158a1b3c38580110ffe2a7c3bd8b6d1556185405c803914b6312c6748a2c8c2b1ffc30a8515274933a621e944114dd2db65b688d5887a29bc8e68aab19d22b243a4947b150210148e68aab0f6e33a4564874928f62a041e8843d14de0c440088a9f285242cc45f88bd19ea2f8c5da88990f3639d41d386bd0b022352859caab28f62a0485986bd0f3624d457b908fa11e20c2a3dc80328f336740f787eea167200c385877d0ef60bdc2968e8f274a2a02674d1cd15561c2c674895b17c61e6c35e90b30c122baa859c535092e2bac30692a72166004aa3ac2fd088d33a621e8a6f0f5633a461e51cd8aee51d451691cd254d51de7088a5aa8eb15dc8558a2ca8e71c3455a547199a22a42a37c6090c1a004a94fccbb285a042494f5469821215aa35cc6d3048e1ae294fc6b9049e4a7a5b6cb6d158910f6368849712522da40859468807310f452283d706160e8c940946f153e169c01c8c16a8df10f4198862300220f4a21ec3a30dd251bc564843d153e00748c8d1910fd951be0088a9f087b169c1eb830b07464a049e1946f1522032c21e546f9b42306c3f68ac8a8db458c5dc546b87a602e2a34d2a7285a0422a33c49f02164e4c08440fd8ad6159c08080fd25cd519655a870f0501518655a870f141620cc55e545f83de1fd20d3d45f034e005aa2fd341034e006297dc30320593d763958d60983b029c750435f983a1ce41af4d0590123412692cd2506f53c6618484229c0b0c241f48e05177135c620882ac8d9317f420a87e288e70f84668422383ea305a076c655044502e623980b912fa27cc4dd86cf20ea2a143648765269a293c5d880ed150e2884a2f8b01284628e2364d075150a02e4364807f149d1b2605c86c91442517c53e90751dbe2a142398d3b25f51b2605c8b6d01db29ec076857314ed03b605c80ed0caa1b2488240eda8c2293c23980b91e321b5ca328a851dbe35c48f280ed150e298c7618d7b17c135c6a309465150a4d2c78c8a4f1eba28842398a7b1ae2254c4138e3d183636847b55465a1ca3c667ae946101723c641cc89b89e335194a309289149e02e45d09075150a4d2c1a080c10abe11d4540865d1e3151964a9907528c2293c23980b9150a41cc6cf8a869ebb02e47ae80b91e1a28e4a308a4f08e6298c83a8a851dbe34ec5748fc114f9518e0db8446a8c302e483a807f15094cfe18e8b2aa5f73c3451c447381722db42394e739cba0372239d2fb14c629ec83a8a850b4e29e40088a871ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x330495b4e15a2222b22259c4f709652f4e5e98e569c13038c1fa4bbd977a29d26fac0d70ab9378618f8665273e03741ab4d6b8e061c1c28e84d89acf0f042138c61884a004a62cc06709fa3fda611d34d0dc22ec4611805b14c1308e3708bb1156241d41f08ac926c212b424181f522ee3d5c60b80b917a700a488d4bcf9f6638525dec30910912d4e5a991bc9767035405f4b9b81ba0d4a5b6cfcd22292cbe20a81b723a52b7e56f8c9c93eb0c9472a89f489831304265840317664a8a57ac9cf140e2644536928d235d27d66c38ff925464df4318859d2016004c8758d8e92670c940818ee3218e50bc14c93ab18b2471428d8708907f159c2b5860d22151eee3a087028ec311b433e475381b202fa3a6c6bf259e2b0a398c731185e16642ce851b00251cc60a78b2e8d2b0f9c7a1902a8c23194c6bb43f586b208745e7855f06a611f4840435986aa0fd41ac45d781a2000c4fa44c1a7e2132c26787190b9616743bb937c87eb1e547989080875b36f41fa83ac893b196c5cd43ad8bc236f45df821d075a0d5c3ca908108fa1a521d6cdbd043a17845df85570759092e853831f049636f42e687c7043a18441ab83ad8d2a360c5cd424b863e30945df873101ca38dc9e78796845f2da408093490acd02ee5268a35143a22b452e80bb14b208bc52f824b289a15dc7ea8a5521523bea125c22f14be22b452e8a1d075a29441258fe4889b1fbc3f8842b2339092e3fe85d717a640cc1258bbc875b15d452e424b875a296a117ca35115a297405d8a590d8629341198a1d13d625d44d9879b126e24f449a8941167a2e4c57b8827269e293c1178a5300222984a26849d0f56420c9f38a5b21fa439c1b38737187a03cc2f7929b089a295a117c7ad126a2e4c52e822f0bde2bd461e8a60845f297449e8b3d126a2bdc11780ef0d8608cc12583610f1e37d4354424b88061d343fb87371bea1aaa117c6c304660d9c1b284030e9a1e3c57a8de119fd02ee4568a5d149a28d44f5897513661eec41f80bb14be1eb43b08937126a25045da88b31726209c1258a61289a45c48c08c3d0d922f5c87e90e70bde2fa4077836306ce1e4418a822f106e2b8c4328815102604f42d784c10b15092e5268a35115a297441f80bb14be1d844a088270496293c84792d2849728744568a5d149a20fc57a824b01de24ca125c24b14b61d4c5938013093e15aa499ca5d15ea296c12587530cba4814593840300260d9c114893295eb182c76948fb83de4cc205dc8ad14ba02ec7f287fd280102ee4568a5d143a29842bb8a5514ba15d45288aeb01762da241fc8ad14ba35244a0876114691eee52988ad14ba28742bb943514a91be68948c62893b1f64a268a4d0df2296424e87e112b62f8c3b0ca1d0aea294480691e914ad127652687d9289a1be452c87ab0f621ecc52d8a5f14a6293c32e8761126a2e4c57b8d670fca03bc2f7856f27ae127444a829107e24b5492b4761943a40342ba8a57107e294237cc6c31ad61e2c7ea46ad9a5a02648b44645864e5162294c5b11069148617992c285ff28940658a88851319746c342098cbe04220e7c907176a19e43de8469203900e60e78ac5007228b413f81cf158a08245648039145a2ad450589d3132a10441448a5b235e5182144c1cf158a00e46608a2c84ff1b9c7b48a6e8413073c9d24039839e2b1401c8da1159100e60e78ac5180a0a24537937304fe202c55581bf05fe296c5ed8a450a42191415983e5132a51cc104881511ae2db401c89d3156a4fec39d873911820a04294895f0bf23b52322cb6d039e2b14602899528e6274c5058ab50d823b72290c7bb0c4a3b9422142ff839e2b1413f880b15560a245379373180a0f8418481111f5e189495042898fb2073c56286e700721c2c1448a910ae62aac405853518c21ea43bd91930ec214846114289839e2b143738c2714b60f845b687d9021e301401c922b28e61c2c13f8c1b1016291455583d3037e02e41448a9f0b4e17cc6438d310c8a251c39d87391ce22e4c4e98a0b0a521ee457a4289864a1b9c6138c051bbe0bfc943842505120f2466c8ff485ff018c1f086e7184e159c2b48e2d12aa3d44244810b01321684009855f190e0bfc250894d12a61dfc67888270e6e1124352825f0d5919165b681cf158a1b9c602947311fa23ec5da8b9305be4a843dc894f28ca309ca3b427f839e2fb456241cf839e09fc5648577155609964018afe839f073c5164209a8e601ac036806f28c9073e13f8ac9039e2a442b88aab1006182c37c907d0412004a0e7c7b70072073c0a98941104e24dc5da827f15920044a14870b1c122aac29a880304ca296c1f08c870b4218ec32281ef036a1d4473aceb30891099613f8ac91c122aac40185350e1609942d0863b03de1d448e487f084cb038c3db827f1592382455588030a6a00e40e78153127a2cf45e48937176a458c522801128522db4915870b177239d41e5831f06ae413c0fa8a6f19fe08cc39b82651d670bdc3c04e098f6e00e40e78153126e2ed413f8ac900222a7ca1486230b4e321ca368e7514b60f2c18f902d219a2b4c61784f902f217a20e7c1cf0f6e09fc5648011153e50a45b6803924562654a3986eb1c122aac2d385770ae228b4548900f205a21d41c88a5b1d66503c5374eb3990e25341f0830915d22ee44258c17014e) (q (ReplayFast.packedGroup 6 0xc2c3928aa1130a2a644e68e1112721f0481184eb0b66205441c8835111a22244288c8b067619cc2eb879b17ba476a392c1df176a1ebc1eb83a312721f048118b8b09d616c44e38989106a22743d783d70616322c8188724865f368419741d5856247040ea432f93b20cbc5da83d70f6e010483d8f50898f27641978bb507ae131c5528cd1152d131e4ec8bb50f6e399426349d9865e004402089d90dae3294197807b113a0f5c7d249d9865e01ec44e83d706163cf49704997a6f22762263d0d31a810cbe44c8bb50f5e0c2c721840b20e61c2c0c8924f050a31743348039065e1eec2638a8f25c219244cb8a88898f0c2c5da90731c861c2c44c840b03220a1462e866900720cbc44e89b5249e058c2758bff0fb2077c19883a3098e15f464f89710b7e188ca1044c7976a41cc721870b1132102c0c8828518ba19a401c87bb249e327c334889d0f5e0c2c19883a3130e131c2c08ea2993f0e8c37487d923210cbe44e8bb507ae0c2c2a0832f190a334464f92e10f7719743dd4c9f913a2ed41eb87b7130e2a643d3945498bb2ed483988990816493c0b18e4309d60c2c5ff81df113a2df47d542d5a0920b52627c89d0b423cf25c2c4ad0501077e44e83d7061637bc0ef49978b0222da0efcbb503be3f644fb466f8cae0a02229c7150501077e5da81df1a81075633781d483bf2ed42d58f25127201b40358049113222743d783d70616102c19d8191249e03142a4813f116e21945b281de88a31144229460f863a02744cb8ee280f7004402086e9194a00442e18ab10b9e41d4567860f14ea01042d08903072e0e4c5198a61037e0f8458e807b26263dac86d407b87c200448a885a125aa2e042018cb908761d7486d80ef180a01ec2b44b81a2a223c46ea903a963b11d4696855e9207004460c80408d9b085c18e83550d13395406e460f8022306c02042238022088c3078dff0081183e008860f0b862a5c566822300223f2c3b5460f8c1e004456686891562313c36691510e5f08647c946cd8022350a307c60f00222b3456782230d9a395c914926f0e5e471c2138db719b21062366c011163a48c4008860f159e2c742d08acd14962ac46278b81126e2ed43e083cb0d12088c8a88b850d9a4a4c18e89028d9b1a2462791510022183c56782230b420c9448186cd14c12e063cd85710d862a5c5c08ac2989f00445588acd1842173c6a14b1d8b86088c0088fcb252124ae1e88bb88d9b3fdc56646898d8e313a307c2230022171c3078c4f0caa335c3668d872525183e3448b1d1b06174c2e380111256183c10e8219056e0b0c3ca865925261cce9be83c68447004453a82231586313c3998acf0b8e173458e85d30d12360c495860f25c2087410c87950cb22b345308a4b06123f54949840326fa40ea627c011003e389c020473380223b3c3994903843a240c34b47338022088c6278acd0e6629849c7843922a24842627c0110082313c97047338022088c1f08733152e4b845668571156217240088223158629d464f8b5b149607d4361898a8e673d748a84223802229d42d08655203a2b34a1a8ab10d8e183c567873314c215c418483e1152e173c62e822316b5407600880410caa1b8c6528c4fa2a2173c627473380222b343998ab10caa1b1c9c791511a851cce32a8011087208743994f27a5aa0f1a713c6e3003d24ae3448bbf0d2d1cce80e90b88d1300442e385cd15622a5c344865500b23c9a344c6890c1f2c7439982130022171c85c8e270c1e0b0c949892b159104365758b69035e0432259cad30ab2157c722804701ba01a424784b2a0670a6c05f501d8e2a2b227fbc3e117713fd6365801e9f9b195c38a90b896e30eb45b8450d88e2142428685849f6719347d7c31710912c2e3ca830716153d4688d89430f822b3a7a6c18503024b3426b80be9e63035c2af4ed3803619946b54d97858606040344d09a6fa16749ab8730984708c439d841321a12b7e3868adf1fd52f3e88d802926250cb638a86570659044e1b381130aa92cc629784810975228e252812a865b1a444cf868f065a1c1a1b6c65719f61c748b7868f18e6120423b8089132635aa020c0410dc20db453088a3090638fc7a690b1184212ec6cb853121c5228e020836d14c21b8402d9001256d0db683a8acf008240041f0836d28722f4c643894d1a1228cc9b6830918450db683a8acf15621b842418cb3180a0db45e78a7486db38fc2418bfd20ea2b3c1f086e11f86464c519855f0976030429387732816365c32d81f51f1225541a085a10bde228c47f8e70808340045258abb166229841b68ac31da641d43738acf00823da40238ac925261b9c7b48a6120ea2b3c1f086c104062e642348fc5214624344a68ba106721e2c3e085a113ea250a5ccc3250abe12ec329852b1aee18c4213801280830f8455d8ac30c92292c360820314ea229c5cc88a108d22f2459e920f1a7e010424484b69da70db48008abb14962cc45308ed31e613d0e1c789329da72ac497091a5152e2b0c3608a171342277c3db8bd31c2b080c1f08c870766305c4a6870f061e0c3444f906521450db636a8b3120022b2432e89b90f2e0db41e980b919424b54248907686db4d1c1b6909696632cc483a807f159d2cc656190011c2a33047698b311e6341d45674ed39da633046978ac91dab4e7c21b4ed3a002) (ReplayFast.packedGroup 6 0x3bc99a88bf0fd2046c060855d1ebe0d5489b8352834b02544f383850c8a069213cc27923d50a56372914084c7038c6878217234d07ce9ce91ea812b01ac036804b00de0124026891d16be098c50786c30126023c048809514261e6c49e89411792209c1348229046627bc0f9873714163cac223887b07960f4420189eb13e60c7469b8ccd07064d04331881e83e701ac036804b00de0124026891d16be024c0478263141e1b0c1bd809514261e6c49e8bc904d208cc4f787ab1ac617bc1148b3d0bae07d42b385690912123c249810b0d4a47ac08480130c8e282c14a81f2812b02544f584db22da27fa26dc06b00da012c0378049009a24745af8263141e1b0c4118263141e02544f5806b00da012c0378049009a24745af86c309b62fbc34a44db80d601b4025806f0092013448e8b5f0126023c1318a0f0d8609a411989ef063a3d940fa8942812b01ac036804b00de0124026891d16be098c50786c304b6024404a8331125e24f449f8941179223fc4138f651ea6136c0fa872713de14e440489ff1e560f2c3ea85a10c5a15dc2f789fd13c514e61bd8263141e096c29c89ff23fa27cc85393f68a73098c5078b6f13c60dec3ec891d02061c9c29a86dd18b63b9c67d853896df15d456889f6925f098c507806b00da012c0378049009a24748038b5e86f7098c507806b00da012c0378049009a24745af86c30f3624bc1318a0f142e0dec509806b00da012c0378049009a24745af86c304b624f44a08bc9104e3d4c3938695167124be1318a0f142e0dec50987fb22da46349fb437b84c6283c035806d009601bc024804d123a2d7c361879b125e27ac4a08827127a2f2450b806b00da012c0378049009a24745af8263141e1b0c049808f012209a4114823313de0c74223840306f60e1c4f1914b0aee27fa497c92f1281250e1a883871f91098e1319075142524e62018446925f209c43dc3e11e55136e035806d009601bc024804d123a2d7c049808f09b511c60f0809c84c724bc4f5891d04b6098c795933507960f4420189f308e227bc208868b142d11c618f8cad191a0784129808905d2359a131c92f13d601ac036804b00de0124026891d16be024c04788bf10f611c435e86c1140624e461381f513de08cc131493980d601b4025806f009201345c2447190f61fa44f5806b00da012c0378049009a24745af8093011e02447b2826903ea08a411989ef063a0e245b7835501de030408d8470925f01ac036804b00de0124026891d16be096c19883e11e5622fc43d892f04761b047a9492f94160f8479588bd176a22fc44f87b7123a12b40fa83390f16321c2d090011f124b84869491d80de01b4035804d0092012c9678280920750fc3bcd2a71e591a561e58f2a8c0b1eb479245d78f362e1c7b2436d99f60db49bd93c88a9308a462442e18e061df43bc82e1060914a615c8dba88e302744f1441988ea157a1fdca3300824f5456641d58cae18120d0c0011fd9065606e855c83233c241168c0d0a1e11c20b1d1510831047614883c681ef195c38a8ff51825039e07385b10b5e20e2073c7c10f7a0f94386883880f701a488f8be6808301ec83d804080f701ec497804080f72b240209075159e1ba4558825b1342277c03d8aa52236250c0b18a3301ee04740df8a610186306c1f08c8721b629d44a389531ed610341848827182e112464c82fd01ce222c44781fd20e23c2c5de4163811a010208ed0751286446c0208acf01ee298460d8ae914e903de5ed804080f70104558807b0aba030407b8a872612133c26b811d146606fc0c8816314c106460208c1b17ea29d20b1c3931205047683a80bd254a035c1fd8df900d20c0c72f40f7808203dc0468a3281ef01ec4fa855d0082043c060807b20ea2b3c5588bdb1942298432992a307c2167491684d7113a4b5c45e8cdb1b1d02be26b92d4800304740b18001113a0f5c185833b0bae292c77089cd004a077c5da87af12723eb43e0400184b603dc00080f704b604740b185d7004a077c44c8bb50f5e0f5c18583a315622e2c49c87c1056213ac40c81d510ca22dc0c880af0006074c9e840f7913a2ed43d783d701ee1f020c8cbb50f5e0f5c3e085d71132064492781d30341058e5da89390f5e0f5c3e084eb0bae0ac401281df11320c2c2058191249e074c0b18839123a065445b81a18b0202ba0cac2b1215d02be2eb8bb512720ac43d783d70f8213ac0ef80251072222440c886511320c2c16b80af027e01c40ca869480031ebc18581df0bae00945da83d70f8224e427581d5116e0ac441c88890c46226444e833b0a9216fc0d0858100020b5a0d0c5d7176a24e415887af07ae1f04275802503be06842944b13a68215ba582c6571ac1175e44e8c8a83432ed43d783d70f8216c449c84eb03be226418585d703411a567cf81908343075445b411d823a2ed43d783d70f8224e427581df113a0c2c45b8b7d01ee1a548188faa823b2ed43d783d70f8224e4275832f0c46077c44c889d061604746458b7d067603dc15885490b7e20d44df85d6823b2ed43d783d70f82168419788030c162ea431f81a1023a1572572ca8d0b562a6a4ecc9d713322b92392c6571625175e2c08f0b03a6498a197c3d7176a1ebc3e087b70022434c1978e4b1cda195c2418b04865f004419781df113222745da87af07ae))) (q (q (ReplayFast.packedGroup 6 0x15c44d5837b8d7a1b0c4df837b135d114e22989c7098220244e98037006a02f44eb8db31396195c4ed8525126e00046c389ba8a4b00dc01a80bd13ae36cc4e587150cae1e6c35e86c319661a444d7820f0a6a11dc8d081091a0e316c00944c188a6271c01b8035017a275c6d989cb136e460c4548d49113a25043cd89d30d7a195c38a88090d22276c0fa88a688a700dc01a80bd13ae36cc4e587d90c46203422989b723060c244548cf5113a256c631857113a6270c4df85cd0a49114e3ec80bd0c4600dc01a89d71b66272c22989bf09821b7c4e98c35196611f48f544c1817a275c19889af07a61b0c4dd879b1b0e24f43238b3d27c9114e05e857113ad02f622987ff017a272c83a880b138e276c4ef8035006200dc2608c0d122e21fc6a4826712f626bc60d89b6898300cc35e86c1135e1e94046838d135626dc0df84110eb9114e3ff80bd139600d401b89b31016271c4e98453181a1b045ed89ae88a7277c34c80350066245c59e8d4912ba114c4dd91152012270c4db9125184d114e18f907513b61eac34c8ca10f2e198c22989c30be6318c3f189b7080604245e64453a5c213049be80dd0b9635348a8411b96220a644d140bd88a602f408d87d90db62dac1e980b913a61c5465984ad133e195c383845d289502f605e907513b502f605e84538ffe277a05ec0bd1016271a05ec69908a6270c97080bd13561e7401a8033184e26dc208836719ea22fc7f089d3105202e2229c03500661b6c61389b708221be208dc11b17b626ca08dd0e513b6046c4ef869908a626fc97089c30b5643944ed87ab00662f846ff89b688a743944ed87ab006637fc4db918306122f8445483e1189d046e37188ab135643944ed8031006600448f289c3138e1eb42d381bf17b626cc643894d0fd215cc08d8fc1137d08ee7c982191b79077e02487ad0b4e379c3e085850b0e0acc27281611f5503de0499104812b099c4d740938cb61964798409186264862047c6d118da0b945dd406fa7022a22036cdc30f6a2a8a035c2990522052c0a084cd00d1013604280871ace4e0a025d075154101260248a0f012a279c02590e51425012e04a89e70092283c025839313d60e344f78309072e278c1f0887b117e22f444f8bb50676321406089f70aba16843e090730c09012e0248a0f012a30644f3404980960134035806d00de0124229823b01221afc503808f13fe125c35e80fd1f91023e34a8a13012214d435e808f13de024c0ef80f7142e200c2eb877b13e61c2c7e840f78d2a284c025804d00d601b4037804908a608ec04886bf140e03dc114808f13de14e420887ab117e22ec67a8b9306ce30f40778bea8d2b42a4025804d00d601b4037804908a608ec04886bf140e03dc114808f13de27cc59a8dab142e33d445f853883bf012c026806b00da01bc02484530476024435f8a070e820a02048c04b009a01ac036806f00920a04025804d00d601b4037804908a608ec07b822901222d7c5c88737011e4e543cd8941104e24d457b89ef1b563cac0ef89f30796100c1e08c2d063e1c5c4f5887b142502463cd8941104e1d040488539142d024607b809513ce09140498091127203dc8f787f68cdf3dcc2b4422f892e08ba229c06f00da01ac02680490096114c411809513ce1b7c07b8229011e27bc04980910cde285c4708403088e22fc67a8dab0d2919be04a89e70dbe01bc036806b009a0124025887513d619bc81b48e190065014a19487581ee08a404789ef0a7210449da88be904727fc04a89e70dbe01bc036806b009a0124025857113ee200414046958bae27ca31dc7e30fca1e2c7094539811e27bc04980910822111a26dc3ad0ac2121423e800b28b503de037806d00d60134024804b050202544f380f7255e281a1d4c0ef17d103de04a89e70dd60ea44ff84db075227fc07b8a17012a279c375808f13de024c0488941104e111c7958403080a0f2c4f9857113ee14e42bb89e3008a403c816887506021d4417a8391127514e670e8483220a157c3ca8659016a0f0a26dc09513ce15c43cd89f70aee1afc4f18a0306f7403c88284830cb63cc207bc08f13de1e64037806d00d60134024804b08224cd445d8b930ae2318c4fb89fb141603dc1bd43a9812a279c375808f13de14d41d48a131012136c50b841103be1afc50190571415136e04a89e70dd614d41d48a13101201bc036806b009a012402584da875302544f38539117e22f445d8cf517c62ed45c9879b0752285c4018d9b0bae07bc4f98c1f0c750ea635f8a03011e27bc04a89e708223904505869f0e2a195c7de83a88baf200ca3d8d9d0e9e23ea29cc08f13de024c04884471d1e100c20889f3142e200c6ce943289b70184140437b84761afc0efc79b17ba4cd20d2c14500d1023e1bd81a513d602544f3808f0122136c4f1857513ee436468380130486077c4f98325084a33b41c18a1701de14e445f88bd0fd22ed408d80c11ebe284c7eb90728a7327ac795887b0796284c9d08f5e83bf0dec0d289eb079a3cac18588bf117a227c0ef833b1f42284a26dc37b012a279c0818fcb13f6341c4fe85ef0c16182450b80130f620e042018ee526690dee04a89e713fe15dc6ae89e286ab0e143728c4c834b0c7404a89e7070a023c04881a513c615dc2ba89ff13ee341c86c80131af246cc121840311c2) (ReplayFast.packedGroup 6 0x285e96a80871d7e06c4478814f1f69284e0a783c32076133c6f18f4d00d1283e70e944b2499282e14c8ec6940f47ac1088217070e03ec8634a038a5a21222d4c58d0b1222bc2d487e893ff491c45449fb902e20da4fbc3df1b8d27ce6fd8a8e92bb0ab467a805e8d2b244459e8bb512ba3394364866f906a1d72073cae50d2902463378ab2806300c404840498092039a4ecc04913b127be0248faa93d700c40248d7093cf00c4024905893c701240188e1493bf0124a1d49db809200c47e949d7809200c473349d3809200c4a2e4833809200c441949cf809200c48d749cb8062012469a49c7809200c460149c380620124a1149bf809200c476e446b809200c423549bb809200c482349b78062012484949b38062012494d46a7809200c435349af8062012483149ab8062012463e42a38062012415142f98062012417c415d806201240ae49a380924cba4a1c0311d7524ee0248f06918300c402488c080bf00c4024805e927300c4024923c8c8300c432048d98062012446c41058062012408248f9809200c447c450180620124280492f809200c49f9491d809200c46414417809200c420b49178062012475a42ad809200c415648fb806241c2470c04922c122be0188f0a914b00c483f402b80620124015402f80620124017487f80623dfa43dc0311e2521d60188ec8908301240188ebc8b7f01242df483d80620124755400980620022409c0311025205e0188816901f00c44074839806201245714837806201244204835809200c441e481d8062012440e48238062012441b40778062012403b48198092206240ac0491071015602480548fd3012441a479d809220523aec04915c11b8e0248b7a8d5701245734695809200c452b8a6b23a226345208dcd157119be52c8a4315ea2b0230cd2670f79181655b8abf0c922afc5418a471d3a29c2296d32b1505149698f8ac289631bac258448d959a2a0c55f8ab714e2192475344538e12146c27944318cbe1984814406d80da3b7a20cc1a70ad50dee8cd806886cb035414d812c850f0124018889906221234504841b1d82277421185111d5601dc0548889050d08763d58e62824b4204071841881fb4204a1b40bd8db2091c5b4849716ea24a410440958c1a4a9a018c031139e4b3c4e94037a54e46aa01ac6d90067125c07e4031806e02f458c8037017a00c43248bfd139500c601a803127ca245c43f8125139600cc04a803327ca245c6a48037043a0e348c1421d806e02f43d14033806e26cc9f28917017a00cc5fb89b6806700dc6a4803500660d941b383110172104434589de824b00dc05e8bfc80c305448ce4037886226ac4eb812513be02f401a803700c2271c6d989cb06f608744db8d6d13a5087649a8af70d3200d4019835b043a1af4361901f135e26cc022861886f700dc01a8db3139615c41bd879a80c310c44d589d7024a277c05e860b23be175c4db89bb080a0182218c9d70aee271c4eb812513be452c4eb80bd024a277c08780111386100c22989b7086210a421789bb233a004c5a389db2312271c29681c688a7275c2298577138d114e4eb80bd024a277c30585d71376018622989db00c2274a229c033006a0d9c67a88bf11522ed45e583d10b42424422142698c3a4ec210ec03500661a52092c125138e00d401b8db3139615c44df86dd0a49049610e89b7017a00d4019853504d21af435f89cb08220d9c67a895b13a61c5482b877b024a276a134c8a5017a00d4018803717922cf460686ab13a6272c39b87150f021dec17b86df04d226ba193c38b064d087610e84530c0a271c2b889bf15b2120c2478ff31e61181610e8103017a316c3028013038618345d54605843a3f2c4e187b108a619bc7cc86048cdf1af4361940f135d181605e8d6313a61cdc29a86dd2081114e33789ca843b00d401b89ab0c0a26bc36186e3136615dc2ba89c7137e114c6b288af15a2120c7c4910f2232276c2af85a1043a127470188108dc71b0c4d58575137e15dc4e38331006a00dc6d9879b139624dc49e8ad109063e245da8b3d13b6157c72285a11a824f943568d2d1376191c7484605935600d401b8db3139615d44df86e50a4b20044e944539b66272a05ec453136602f44eb8035006e14944ed8db313961b8c35e86c3135e1c9c404821b1f261812371c75d0dc626da3aec75d1396114c4d9831d186a274a3aec0bd13ae19be01a80371b6518164e38571137d149605e89d7006a00dc6d98605137e149433746f98c8e207a337c4531366272c37c89b7063a181405e89d70f6e2034337879b127a2cf49f286470f2d19be22989b3063a02f44eb86bd0d8626bc10d83850c8a42f494b8cdf048619ba37cc605137e02f44eb8453136600d401986e30d7a1b0c29289af13be1eac208836719ea256c61e857513a617bc4d5865718564832371c0bd13ae00d4019879b0d2b24f449a8b3d15ee44fc9f24525817a275c40185248c0b02f44eb8453136600d401980371b66272c302893515ee1a544db88311376130440f4695817a275c01b80351b66272c302893d167a114c4d98355135e1b0c9f286471b11181622989b3017a275c3cd86bd0a734414260c483093a157a229c45313be00444e188030ff6271c4ed85a70f5a321c4a68be3098114962b889c6898300dc01a80bd13ae36cc4e585770f36)) (q (ReplayFast.packedGroup 6 0x19a43608c2312261c44a018adf0e72122434a8c0c8d6f29a40e68311017205ec40f8a54839b15043738bb102f6295470f92e105fe14dc6d887a5072628fc554804114d210448138b0711522ed445b86f91c9d05ee3738bb1008229a420890271312150419889ab0612272c59f808d24924fbc35b40ed82f6073205bd0750097012c037d2cf158d012e80080ed155e2a540258573011a28c2025c0b7066203b49708da1155e31e454a804b0a6e01bc55c8ac10c922f3c56792511416212c2b9895b14622b1c3f18f432711282e50580b78dce297c613805b016d282e37380ed26e20c247d449b79f8a15444db49318d920b7c41c449b847e282a00ed2e109360072436c86d038103b649880ed0dce02da498c93120022aba498cda101da188c60d893096d730147be9119064a27d45098e55262a45443a28ff91bf20a449be87050c6227fe26a801292631b9c5f68c2713fe2b1c19286e7184e306c02383f3173239544fa8ff90aae042485945058a0a24c247dc8fb0cf924c641a924290db208c4364471a6fa18c4a1840ed811a03b475b847113fe0c9449849ff9b42202c928493181da0e3c4fe8ad902063b8c28f837f036201e2238c0ed071e01bc18e80e3255a11c44de40ed8dce29cc524806f157236843d29389072a297c0768e29158103b618489ff160d01be3708b6b155e01bc7e18a3112623ffa02cc6e101da0162037c6e116d636845399389016e01bc4d4c48301ed01be4d48a5f061202345248da1159e2abc54a8bcf07a62a14014806f18f231b429b8ea51582191c35b4ced9842024a66ecd33218d2f966478be5106107860f0825299b710a46664cd9802210ac14b8dbf0e0a13c42f44cbf8cb2207a190c32121e132de0bb81a6815f17349628149208602bc3984bf39d5a3a7c5434bd395d6125c30b92e6851b17845f841598bbe36f42e6917902b20a32049c483012635825cfc5df1b7a17341478ed2964b1bac29884ba82e704ac0b980be95b71afc5a049bf808a0e448668fcf17e5255640a8892892b125489948c18d8a080c5cf48ab87c20d048158339018219f43c58469196d201e2f985ef144a27f453347cd82061bac717940f15b6070c24980128f531b443a4808f23851e9e54487998ae22a621a2d4792235046e332811a85ff3684025c04b20022a620eec1770c6105d618f835306a24af4985804d01d205d400b801901a9012e3cc81dd0096446a0eec62305fe077405c83d3068a3304512434580820d1454d879900962a8c03f8a9d03ba02e417f8a3d130a3b443888c230ecb3fa42fb85f90b6e16e433741dd80821e640258aa303ba294c3d38765153d1e9e1a28a9b05fe28f44c28a671b4e273a3b2c62307e70c9472a92cf230a3fe4249895502121884042842719b107760678a89068a2a7c17f8d2f072a3b52067c79900960104551854117a6188c869876514ce0d1454d82ff147a26146d389c314a60fcc54e86490d82077461189130f9a1ce44df8a9f11820f2c1e883e512b6256405c87e911be33d4045843710a22c1c8b889af021e033c3c885548ecb31c478d42ff8eca1bb44038a9905fe2a240468f1a8ecb0bfc3b290d31cca01045518a89130a1ba440587a7197e289452980cb0f520e3445542ff964a0bfc3b285a1130a43942ae8aa301821ffc0208c1b115726ac5334765964a2f6c52990750dd21ffc4058aa300822a641f0907312a6209c4558a251c7a306c6d3469399e61f821a2cbfd00de1ffc02042ff97b6294a037c9850fb241d488d8aa305fe28f403786db068a1a4c3b28a5319b63da45334cdba13a272c3f082290e6e236a349c6db00de0bfc51e907515462a7402d87a514a60e3c34943459ed2369a037cbfd101601bc8f4806f20ea1f6417f8a3d15462a741a28a5307a602e4349894b153d319e4cf8f668d2726145338da70466272a1a2c6db0f4a319c3ca9081068a1a4a17fd07515462614046930f14a637fc53389ab01823e4417f48f788521fc4291930d11ee06bc66cc1ab1add319e61a8a9e90ef319c96a4239906e21dc11c4cd793a61d723a5cf8315d62da4368874b22b532b67ad93dc8e5b1cb43eb4ca5a3d604248634bdf884a2f7a64fc3951c1132368308620990747ac1c1423b8dca08ea5dfc6e51f1208eea298bbf047531f60718dbd0f96313a63dc61d1c5931b61198bee8df7019c37d4c5d863a413a627c39123f53136988855c98271f1c99d8722980703e405f4bffa4b64e325fbc47d25a9119e32f846686b3038c1c8821b06b1140e86b89ee89c339c427085030f3a04125fac07711260bf25f7cc6319ee417a13bc48309fa13dc13b8f92816f1e7c4058bb1016d2fae14d812a87eb038c1c383f497c310bc81c4bdd82ba110a5e6ca4b222a28e25dec6dd1f252e1e8be8a60830f03840c34b85835e31ea5beca531bb229e25bdc6590cb603525bac3090e721cec4a6894719ea2f8c5c9879b0aee3c6434f869b106e407c4258859015603d25b7c1ff07ce262a59ad0bf185d2c660b785be96234a1c66e4a139426053c042928727ea3512509ca13195e135c3318ed722a20a4496c82c720c12b9e08f855e95cb458c4084ae380721ef2570c14f010a40ec1e193191e9a100250bcacd15762e445614a13829e284c91092d5197240ea509ca1725aa06c40d788f114263b5a568c6c51489) (ReplayFast.packedGroup 6 0x29345348baf0b4e05ec4a68947113e2e4c44b81750a16080c535450b83ea12b4537417587c2305c7ab83410f220c342c385851a62057c2858174812336843db801d14ca023451b810f14d6087453a8d2f072a27540bd83e10406253460b885d113e0c1c13f834101822c545958090962b080c58a8fc496e312145b84bcf9e2e24025d1d2c1168d2e66216842b00261d3c38b8b470a361c141d787d096d741f46ce94469643125ca094af5947a004452542a58f5a23bc4a682a4910f221c45749f5846e10341b043458f6e446c73788030e860d124efc5751511276e49a8b9308222f5c9f389291faa0c5641b831510b203d2494c6c304661e6c57c836692170f949a148a1892e1b4449492f528d121565bd9200908f0c2449b889d06762504413893515ee25ac64b8e3d0fd2028442a45b58822154c3128c3c8aa725844138f32833b2aa42bb8d5d145504fe0ce813f157d067612d9163108e096c8b188a109d61c2c55982030b422644806890b126e2b0448389f5151e1e242a98aa910121f5c1e5902b0339154e10185b513be154c4ed49f58faa0f2c8158341199219f2485d00d126e227448382030b4226441f0870f067240ac1a0830d061e19f4060816d135e11a42b18a8e827f2acc2d08991200241d45548ac1264a169c2db85b9151e0bfc0088ac315ea2dac485889b113a227c45888bd129a2bb4811870b007220643bb89f51ff2219453f8769013e3a047aa813e92172acc83a8ac120024c9454783e10406168479d8340914316845598203164240bc4a68ba311422274485893720361e6c5cc4ba384060ce4815878b197a0ecc5cccabf20ea2b02590cab307960f845609075157e32f4590922a9703087c7c94b5b8612404a59fc6dd090614d459b84bb0432011a59bd11f1f11282e2bb8aa893db284c0708df917f22e8c3a28069134e035a4d8c0df16f62d6a376c4cb254508ae49a8af7172624dc4f4822b050d07ee0209073129a227c80087b70f5630f419886bb07a602e41f082ff13622aac02087ab132a41cc4a888ff0fc6105416f801d0dda07ec02881bd01cd26c63f184030e660c1c19289e3136107ee3d58931109e2184839895111fe251c44b894d113e1f8c20a82df07c205d4001830d027a0cec19c858901a207ec27046ed929e2af20bad073128e225c3d587e3082a0b7c1f08931106e2184457858702ea1bb2399c6110aba282c2af46eda7860c3c09e46bb80821eac80083e1003a306c35d92e11446299497c89ec8d771edc8008c1b00820f8419887ed044a01043db8c1b0dda1fb458f92d5166e100c4028cb9095e377c9cd85ef1bfa1c2c3978038895f004c3108569224223942ae855f19ce30ba112cb1f25aa306ca288ca1166e47e44028cb900261d1418082970e661bb411286bb04fa1dfc25484af22d2157a399c733185e32349a08568966f18442ae855f1702282e27c85e902f22cda4ffc9ff0e09278e36d93ca938b3cec4d548f794ca4ca4461c41113951ffe3648a1110691f9e330865f01aa33f237cc0a106c51ade3818fdf0f011a560e180ff026117d6405908c803b400400e45f186121044779425784aa095ca1382f11999131e00488528727009c0118554865b215c2f885f5107203d4809401d9b42007216acbfb092e159c3f3928480b71ffc5dd40598ffe23dc4e2401d80b6079c02c805b003a15cc6388a1c803b01642d98041003a0bfc2f98f010f6e15045e781cc803b016c2a092e10052387c05c801d07a507362f985370b6641cc1f0894d128e34c446f8b93112e0b7c36485850b0e142c41c8861118605d42aa844f1aa905d6051815f0279058609f88611071039e282862c819f0e540ba405b80b2033c0e686e70082150497082ff0be61edc5e780e70cd2058402d82d5065a4a8216ac53712b22ed44598cd10be60f844ba81de82f7321c52641618f6e039c71f80cf073201640e680410a824b8417f85f3179e16cc0b08f010171058633485f30a6e16cc18f817b12b22ed44598c9d19a216142c38573056613940b082d482f730d495040e780b2033c0e680e7244a016406781cd01ce371402c80cf039a039c020854125c20bfc2f985370c9205ec1c98ea70172318c734895900722ed489784368727016406781cd01ce340a0bdc059039a01042a092e105fe05ec7c340e78dce01042a092e105fe17cc29b87b7179e16cc02d809101ce3b0c32483930e761ce4263802312f22ba44ba44c78c9216cc2f98ec30a6e131c3f1944d07c233444a6884b061228dc36089e2898f17cc29b85b312b625644258bb511660c1c64e8cd121c2161c15983cb026a05841e18c2f0f3a10ec0c48838872717cc69887df0796256c4ac884b11660c1c2c38135078630bc8e7843a839b1b54067854122c9033e02c8541019e00a417f81cd008202340bd40cf839a016402087b70a822f3c05c84c712b20e4c2f980cf25c2515c13743939cd601020e6c08d00b22f6c7c3417b8b6641cc6258d0280b3150437387a502f6464c0e6805925c24b4424b9402839b1b9c0bd8c1b147e1e941c48a55071e2cfc51391930f3e150417f8db10a6e11cc4a688df113e1554879846903ea080c8258c15154d05ee37387a51762010481389890a8229a40bd8a551c3e42c41c992e1155228fc92482ff1b6207343c786b70d2a3bbc55346958a82)))) (q (q (q (ReplayFast.packedGroup 6 0x18243ee9320800b22745da8907115619f40218005000e210c22842dd8c460bfc1a58a89171e2a8c1a28aa1130e2a7435f8649153e1e6c49b890706b626141e583d107ca0f8c1f08a7914a627b4408870b0e1a1d7402a88cb05ba19f40218005000e0c6c22842dd864a413c51282ff15420d2c5c78aa30d7e1e6c4a08827126a2e4c49e8b3d126e19241a28535130a07d41a8933906ae28f402380e50d5612ec5a588f509122a9460786a905ba0d7c12e89b3082a518a355c47508fe378435547a98a6a200c3d4498786962baa46dc0d701ba0e8235cc203115518269ce819487372504413893515ee24dc44c84050735139e14b86571b910d2e6258aa305fe2a843058aa5223251bc4e585ef06961af43048a671b4e30f44ad895912c221745f18bb5104e1ae41f283e307c2294c12c8a250aea2a245fb8a3d09ce0c04385863289cf2a2417f8aa10c4626143de85a10b7e3e245f484e71536455454e46b98f7e110438582f70c671df4319877e87370c441e88dab1d1e0e94114839a8c13312c55182ff1542182c55288db0bde188c4c2860914f250747ca806107a23c0479f896114a613ac4138ad70886435c5128575037616fa304c34b28de236c192860905fe2a848ec8383147a093c4c3460986961af4304946f11b6272c17f8aa10aca31e435c929f05262a6c54e81090d8628f429a847709610d2e625860b154a1824a3788db0bde30c46d3941d0696277c6138c79864a359c65b83c893bf182c5528c4b22320bfc5508aa30f3624dc5da8a5315da1c2c46d946f0bde30c46d3941d064a18244e5838305d2359c2b58e391dfa2a7a1a5c8db28de182c55282ff1542312c2f78c311b4e5074192860915ae289463c838306fa0ba46b383eb0696469c4ef4c798c162a9462585ef1862369ca0e8565153e207c3319184989745b45298061215229e2613c297153d236e305946f05de272c2f782ff1542309c63c8a9b189629e421a806114a6236c04e8a9d144a1b0c2ba8a3d06aa2a2263cc2ff15421b1435f8a3d23522a72625c2ff1542100c55285ef28de06c461390a922321f8c4ac8bb512b62f8c55184250d7a0b944e5853524f61dfc317870b1f12390c5448a530aea09645124c27954a100c6138435215230c617f8aa122323312613c2ff1542109453c8d691f291ae617f8aa10d8a1afc51e86b91539305617b8ce89397305454f41d187c2272c18481d0982b1d1ca3746aba7d635aa264c2f30362148c00940f19d82421407886aa872b14d436e877a834b0e5461a406b852e0a440358013099244040d24c0d8846279a5fdccb3153d2fe654d86bf15392fde17f8aa10d861b1454e91e915352fb6386879c97d32bac5b4855d0c1a448258acb1515312f960718ff097832f040ca4baf937e278a5a3c64906be20ca58ac2ff0aee2a823ccc799154100f6372821b10aa450401e4b0b8bae2a924f6cb83163122e61c886e51171278e2bb8a2493ab11a465548918dca2002132ccb70781098651e815d95320bfc55085771aba2892030c2ff1542018455283a317e650740c58d59079a3e545eb816102ba110a0b0c3cd061622fc45e889f11320cec1d28e8105b2065c051815f02c1057617f8aa100c22a941d1941d17e6062c5eb8d59079a063c448815d117a110416989e682bb0f34185889d11320cec1d28e8102320b640ae418b879a0c2c4ad895912c2227c5f18899104e322c19d879b074a3a04221896b088209840b282cd03163d3a030c3a304ca17bc030860b1531261e3618a9c84cb09940da83a311222a644018baa912318a4030426587460bfc5508265153201842f78577144a15a44fe80ef17ca299a0ecc88b05f9018617f8aa114f20f3403085770f3615c451286bd1512076444d8b931f2a2a94816875121562a7435f89a91535076618582ff15420cec0608f911536261c35f80351539018653c83cd061624dc49a8941113a00045c98af7104e322c19d8aa31f2a3d54552806114ce10146d5883112d61104620825d03b2028407a82fd1122216a030c9d50ff601824eace21168e2f82481c2ff15421b1435f8a3d256a2a72158c2b113dd0d161a28dc28c8b27ac44f8cf521ea151402f425985fe2a843cd86bd0c8a240c51e8045006a0e4454e82590d7e2a6a481c2ff15421e6c80686c31536240c54e464585fe2a84081809d15ae0e1c3228c5b147a01e4361943f153925e617f879b15411f2654d801115751d961958f4a86eb195436589971e5a0dd40d68be88a17194c6cb83c6898306bc79a43978ab2157423f80db00d102be70d85cd015e4b54684439597ee2c2a11cc649181a0b7411c42a58b5e0a92048c0911b4229d2048c397200213041ca87c914da29bc535821d0a1628dc0488a1f12f229a437387a507321c4461187651daa02e2405c5a11ce615723b2c7651da113061ca80910a1612de02386e11c7e120c25b8399091e130490147c98a16024436a87a5073241d403f8a72815f173405787c90eed142e28592cf14dd142e8728a7301222f6c5268da10d750246373839501221e921cbd07514e50e56532817b803a02da048c79f20ea29cc0bd880b0a161684048839500220e5c1e980b913c629ba285c55d00220e5c1ca827f13da30c20bac7b1190e30440ba417ba0ea29cc0468a3714ce08744bc87a50f3e2ec41ca880b14ea) (ReplayFast.packedGroup 6 0x46d4533840306c603bc2b780bf0a320ec41de87dc84570574737865d034a294c40f8dc2834b0f840ae87b7223639bc6e1878b000a2a6417f8aa10ae215dc5448a25100240b449b842b0eb62274578833b089a3cea0aec15d05fe2a841258a530df22a8c54f8987153608ac53c83e1034a1f64002880d153226142dc85b70b6a299c1308903126e24d45f18bb517260ab457693d30f72104c385875d125e20d46b187390e6e2a7432e92b520da2d0c18286d10ef905760028a9905fe2a842bb8a250496294c37c8aa311960f840d28c8717722fdc51e815d006a299c4e58b751539154e3f085531a01272e1258a530df22a8c1f081a5000a2a645338da70b6a34024c3cef5119523563328cee900f13a449d40ab815620f237cc345126a2e4c0d282ff1542001454c8577144a1be454e8aeb1e0617bc6d387e28df30c6c17f8aa1000a2a642bb8a25034a0d1449a8b930f7224f459e822b14f21be451e89db14ce201c1928ad90206361c3f184890c8e100c93b46f9800a2a640d2893517261ee49f3894f106a222c4a08827126e22741258a5304b605745338da7061230f44b582fd18710c6e0028a9905fe2a842bb8a250ae20c6c544434585fe2a840028a990ae215dc3cd8a89144a0c6e5fb8a3d006a2efc5fc424b85fe2a840028a9913c608ac53c831f066206943ec82ff1542001454c810f0636299c1a283ef1196092c4ef8d1515364af451e900d16fa495c0268935100a48545c98c8d0f72276c54e92e91e1e15a21a5c0a50df10d1617f8aa1000a2a6479082ff1542001454c81a50636369c533810f045629e418f90cd15a613e485f89df147a2fdc4bc8c310bf2276c1a2431b845629e418f82ff15420e1c18d8a3d130e43041a58aa31196413c0718bf7090a0f2c46a856086970e1c1158a79130e0d2c8604987863628f417f8aa1000a2a6454d900d126a2e4c1c3835b021e08ac53c831f034a232c0718807137a4c8454f431b800a0572115c31b15460bfc55080051532018452981a50ae215dc5448a25137e04948668a3d075a177c54d800b201a413c1158a66887f102c452843f10c21e741508fe6850f2f5c1888287000620f2312c40b0aa618947ca431b834a102c0028a9907a23dd43f185531e010696465831b1536069452982ff1542001454c8577144a038c7c84687893a1a1c9b744518cb619545bd80fb070e33721a5c2ff1542001454c8b711e410c6e17f8aa1000a2a6479082ff154219a40d28a53000a261c551834b139628f48068937120e114407189ed07960f4453c831f06360d5c54e81f504423f1437d8ca293db0694529845105fe2a844c38aa3139628f436292071771277e071927e939706944e5431b834a0c6c52949cb94a60bfc5508005175e2a624c3caa5034a47cc52948f581c6278a464c685153d1ace70d87c70d651fd63ea86b3985a0a446de41a5953e0694551806114f22a94342c7430ff62e643f841a5954a232c54f83e10f6e018453c8331100224dc5da889d15da1c2c0d287430fea2a7432e86d11cee0d0c83686850d6610b424891031c7223223fac0051532232c54f8801126e2ed47088985190e16dc54d9023102a224c576870b1282209c44e890707c21fd447a862b1c0d242e187881691eb1ae454d47f585fe2a845fb86bf0fea28f2400c2ff154225e435e91ff10022fe2465c2ff15421e9e00287a69193376c96a83c30782052c14b8eb09087373c14d479985fe00143cc47f59536195c8a447f3884243ba3eed30b0e0a05146fc47818cca198c37f851b0a322c4c985472fa19a2892355c5a10ab2434a24fc49f1049114651280051629113622687eb233a0a5c66c8dbf172d0ea615391a3072f0a5c8ce434b83d62a7a0acc5e102b107ae332834b0cca01840f58a788697396c529418d8e3a2e7c10a8369090a063200bc177002d098600282ff154240341304345953a0c6e7448a9e857720dc18c881684b300e46d6400585fe0964533800506962a842ba89fd1449071e29a81c684b30aec52982ff154200142ba8a250a6a096449b8bb522da2a8c18d8aa51616200c9258c1f14f10c6e8b68aa3068a001417f8aa10aea289412c8941104e24d457b8b930696188c2088c3d15d62a749f389e7031e066c223892906ce0bdc51e82290722342a15dc06114f20aec8548aa28577018453c800506962614585841113d6191467a8a9d0752325a002ca89069626144c38a9d000a2e3c551834506362a946d38397126e24d44a08be3176a2e4c41382ad1c82294c54f873708a216842ea911f0f822f2c38d83cb14f20c7c1488b4327061c1433182ba88a30d2c5c78aa30a6a182431e81b508860f4453c944f1cfd0e5e17f8aa10f361afc5fb8a9b147a3e24a298c210086447a18dc34b171e2a8c29a88032142383c321831b0ea21d3c00981a30fe50dbe35f881086370d2c4018643036a16841a287f50806068c86d81c707a20f8453c8a53063e038c15e91470f010b7688f816885a30dbc5c84169a73a0e5a021c6e50e5d0016544800515361b742418bfa800b0d2c5448b8f15460d1417f8aa106b6261c54e8623130a1afc324879b126e24f449a8941176a2cf45c98827153e0b743df8bb90e1e1c342d085bf214243f40b4890b10060b44552835f082a5074205883700ee23244498e07000a080c12e8a5319d6)) (q (ReplayFast.packedGroup 6 0x53496a802900b215a405f80dd01b6035c5fe8e3f09061b8483a91d502f6377c25b872b008505ee7c486fb0bd209dc1f98b80829b387405a8f9082530c244a140cf80b2033c09489b91c520e62094c14d00ff01fc02540cf8dae02bc786802900b243943cf82d525a204345758b69163e1e54218826f26224d045b393b30aba30bc3178c68815f05ec5488029a00200a204bc65d052e41b496f809680531a2c014405ba21203d2014d0750096007402d802921a600143d680590122010497c8c3d12b22ed46438a510f820f2c4148bdb00b600a4067843680b704a402d8ca1015e10040a283ba815f11c4650812900b602bc0348b67076a0ee41ddd2d51a324b5a1dcc0af00d2395423c84cd07750ed605a8e550cc613341df40af88e2328402d8291015e15642ae83b9071f1e5496a845d25b102be02d847108320fc4148806700b202bc81d879525aa4b64581892308c217a42b58567107e2b9c31787a2815f016c238841907e20a440338ca1076a0e3c057441985220f041e2879525aa4b645818461083111c609486ef0de21e5c96b84750777123c43b412982520a441dd879525aa0ef41f98069080311d472243f389fa263a1dec70115ba133493543bb80b63334094829102d2016c1dd83c302520a440c2806909f2157c094805b052236f41dd8e551ce635da1ddc12900b6333472a8291028a02d4034939900b6333472a80b50ab904a602d8ccd02520e3c3ca90a525a90e3e72a937d079104a602d8ccd02520e3c1dcce55016a0f221c7c38f0f2a4b54384845d0ab10e3e094805b1b7e0e3c6fc8ccd185a1c0c85f91790f2a198c05a8d7682531574094838f89fa13c4382412980b615746df80691686016c03487951c321574057d0010bd1016e02c805b077a0eec72a8ca126fa02d40a281a9025237e438280af044b136463984f10ac102be402851b16a1016e65080af00b601641128e550cc60ee465c81290e12117423084d30ab239142af85670ad61ab49ba86210c5e4d92112d2d525ae089437f83c7071e386c8bc87cb09de15621c7d2d525ae089437f83c7015e016c1c78e39085646748818566844b0894216842b18f6004a112c22525ae4b5402c8805071e461c6de83f3002606b483480db0e464b141d7870487e70bac6178b230e090e3e02c880525aa02bc02d9001071e32e4257438fa5aa016406b8df5017e1bec0d6817522d5089602c8cb9025102be18f8e5500b2328440f88291ce602fc0d680af0252089414883af0c6908969858705228642fa094c759025102be37f930b217e13c4277856080b701640088a130876016c175930b217e133c88e405b9942284c0088059087604a4112859d09ae4b5c6fa865d0bea3284057801100b2016a112c011194202bc02c85c322a2269c96b80810cba015c74c858f0ad20a6c02dc22511590166192805b00b2284c1c78e551ff211c21c7cd2f071e0e2402c9075064a016c3cb8ddf00c62c741f9865b1f224df4308842516210fce1f986e708010fce02c9075009634bc02d8389071e377c03183f301320c943cb855d0abe11a40f881ed24e600e460d88f10782159c15f8e2d09124ea439b8abd156a29143608c3a880334bc1f9919327560dcc749856887e734bc1c4838f00b601646ef8063163a464c19287971426199c9be86d5207610941b98013017e402c2ab851282eb0614200405980b205d405b427f8cca1d920fdc3251caa32840844175893e40040208175000a016c1ad83f304fe2aac2f98005007246b44ac85a703f6079c52d44ad976a379c55543f3a0020fca1d8c3b1017d127e3db900100b61b6c2418e3f232612ec2988e4682eb40044d687b702e90dc66f387bf07c229520bac05b0d9e3da419287330d9e1e94213842506e2127c009405ba00241d4025805900821be460d801d130200a400290d325f2079c5289073128e2e4c44b817503ea3a0c2568a8c80b310a402d80588df341d4025801d15211a3650889308a3b46748d14139861604e44258f8a89b706e420a8442868b02e4541431b893a08aa17fc0411599092e2bb8035146507ae49a8b9303d621243248ac30ed22eb20f5c941104e24d45c98937113a14dc457853d0a7e223c409800910a607ac54383cd1c0e0cec0df81bd01a107ae2f98bad0fbe1da439c8930834b4bb45d6415d87e20a4416440619b7a05a2002c2ff1542001454c815d0f0e1e2c0d28aa30496294c030834514f224dc13091170ae215dc18d8a89144a386c0f58c1301262a6c6908203147a1bac242d00f25aa035c14d8133017e067c40d444da16e1c1c38193830a3a359a164c303059109860d28aa30496294c03088c914f1092e17f8aa10f4e0bfc5508005153223d40d28aa3049636f42ef800b0bc205741308bf3222e40d46a682910e4606a400c8d6b0e8a454c3c084d884c32a7c0d28aa3049617843918dbd000a2a6417f8aa10aee157c512902d18f631cc98e424b85fe2a840028a99219a278a115c56109b612143468368834b05743db911b1cde1d0c0ae8dc30f6e446c593815d1b86069452987b7223639bc0028a9905fe2a843cc8a8904563ac421587f70aee1134397422b82ba370c0d28a53063e39bc72a81eb01ba1edc88d8089233a0bfc550822b153a0694529815d1cde370c4148a9b0d7e25e449a8af7063e1edc88d878b2346) (ReplayFast.packedGroup 6 0x53c00f92d526fa0a6433281230e12372446a86f709aa4eac21d412380224c4c0bd80148103198c4d393a2803f00449898015029e007c3a289a6803f135c3318011262600540a7814900d2007c2cb874512dd007e0089313002a05242c88df90eed00560089313003e135c5d282690b3a1eac17f8163174a135c00a401f80224c4c96a801f01020f0c1e38b0905221cc4a188115836206b42cf8909017d007e00e826f00224c4c00f83eb217e0fb4267811b0d06015c21c84f712de203432e91cc803f0044989826f022a1eac17f83cb14c2007c08d88d504ea061438a821d04be2aec0fa874d1315007e008931304de045471c92d503ce4a8c9e0801f0c62004c0d881af15c1007e00e93c1254600443d58a6105fe0f2c96a857d0f16087400f8069030202fc07781af00260a5c1e48403192e22a46a4889d12820ce494e81f50e9a3f343e4401f803a08749e080110f56298417f92d50afa1e2c148903b057e0b0c1638703080643ac03c865d0cae007c5618abb1faa1d3457a90fb04f609f4060839d024602fa0f3c011022a1eac530931304de0bfc1e592d50f1605d402b822305aa0a4481d8abb01821c14201874d017e13543cd80ef242e24d40098af70c62325c10e4115802209bc989811507d642fc1f684cf0236079c341411584de004498992d5022a18c413a833f017e06046bb93fd075e109c4ff433f80224c4c137810904eb2d5c6f184d52755045600e8a5f15960f2c137801126264b549c48a73067e0454332811b11aa061438a8ab904be07d44c586bf1f062b0212fc0112626378c332926d1659045608a801126264b5405f80ef192e33d445f844302320a6c5184115803a2b2c008931325aa1e2c5a0833b1136227457b88bd06c2325c2208443045203bc12f81b5022a2924518812d025609d413f80be867f007471c8a5f15960f2c3c580c10302365c6bb8b4100d24ff408d83af0d7a0afc381865d23f2494c9c2426f80224c4c96a826f09aa1bf41e48521099215a216ac01105fe088c5308abb0e9a2d02137c59f00224c4c96a84c907920a5c943426980224c4c26b8ba50b3a079c00ac015134d079e00e8acb0872454493440158a46198c14892d9058e0f1483082f3002905ee0a7874482cf0a5c21292c882bb48e413487510025053600e8ac481732b4c27c89df1a1e21bc85f913681231afc7c88a56810700745568a2f23122b2a03fcd87064a01fc05f814b002610941be838323b20ba46b3801d273e0e82025cacf146642a40258a75064a27f456c81031b0e147c231807f01ae02fc76d814b0c4101fe19281ed27560e0a025cacf215228cc17f804b157601fc5308309011a24dc44e808301820384460833d06762fc452581f507961f546de815d1591020e567855d051a020a046cab105fe1e6c93286bf04962b0a041cacf0aba36f42af8083071e2b22041cacf0aba36f476d855f0106117c6c08ac881072b3c519855d02b2157c23485e100fe012c1ad90a9053602fc5b4814b158648bc9bb407f80962aec1ad90a905fe0c7c8668ad307de277c07181590b9a177c6de85e108d23e047439265257a353481a81f5126e495c0268805120e0064639867d0fba191c7c18d7280971c9c04940418622411441840298a7e250a00ec08d1b3e00a405c807f20020f4c02090750096007401480b90f5e01fc041809114a2000445e89591dda3e542f785f11f2d024660d8041005241d43f6804a811b00a405c907500961ebc03f80831b4201040a6808d1836024477d91e10d7639820a6d0011b42053403fccc100fd02be008826080ff01fc0b38abd015e05ec00240af82ce301480080290172004483a80411a5e0e240488311015d05ee0f38bdb02ce291404880290172101401480b901220c440418b0711522ed483a87a10095059e03f8cc102ce4b84137907502f509be03f8389183238fc8884167998200a405c81670122078c18890751b42012c02093131ed63bcc5da8e5510162f2a0b3c4bf17b6059a0f1d0811856123c5c2856a839f0d1c34441b78b5216942c4417b80960074800802901724cb4a1e40b78f2a1f9a041cd2f0106400405b8a3f021e262401480b920ea012c3d7801d07a22a2c6d08041081605ec55483d30712024425b9249062225948f08aa719f20bec221833f0e7206dc38682f882f700a405c9001016e41d40258da10082102c6978083147e043c367807f241629541cc800112b205ec3f285ef128a159ca33856882f71b3c01480b90e6e50b48f5817b113e26d466a8aa682f700a405c840b20ea012c1e887af116a25341d28e43050a1c2c3dd8aaa80ff41d403f4167a67e444205bcc19016e40041c68029003a2a2c3748bb10fda01020a6c02928d5033e45f895b02ce111c5eb86c910d9020e83a9001144e05340678aa9010600a405c86cf17620f4a0a6d001011a289a067d001144e012c34c8029019e22a46388bc2819f40045138029017200046608a54815f47849a2405983c61dc2014c029029a2ad401480cf157a05ec014868b0082033c52280af029a41d4025803900b248ac602809104661b049b981cf115225641b38d7b254105ee014817b17b6296a0bdd0e50096033c046868b0d750536057814d0036196423e817b193e2c04774417b829a11f42af8e450cb2207c696414d9c3a05347248f90829b))) (q (q (ReplayFast.packedGroup 6 0x391c2348f051c9a1afc4d2915482e700745568acb1506462451740d98cc619943ca8df9043a02fc0bc80d90aba01b206ccdf90f2a198c332874300ae1fc43f7919d05ca15ac0b984a909561e0a02bc74303ba199433180d900ae18743fb8cb504d304242b440d9a052187c2b44057803a1dd437a86630cca1e5432381dd0e3637e4385818502f600543a1801104c2004c02b8acb150a2ae456086bf01b229cc188879b126e241c45b91550a6e11a454a80db0abd036600e8acb085e042496482f5122a03648dd4057803a004c3b987750ede1bd433186650f2a077438d87191bf21c2c0c2821d02f600543a1801104c209544a68be300ae10bc08492c905ea24540a98ab7157e291c36083b314ba036606c835702ee02fa02bc01d00220984385825512a6209c4a6889f128e198c33287950c8e056c00a8057155a2adc5418a031d2e29c412f8e7d1c02036409a9033145d09566d68de714f5015e00e80130cc61994323870b002a015c03c87eb0ad2159c14d91211c9a13d42ae855f0b4211a425287bd15ca253413e885d275d015e37a86630cca00443fb82f504aa09a406d805702f21572134c01d21aa379427a40578cca095433187950e16005472380db017e157414d85650b42015c72684b90f7a204413689530d7e3e044138d8a83bb37e43a18011164e2dac0ee876f0eea1dcc04b8c7b26ea004c1348ccd052e1e543318145079109a63a18b2700224dd400987f7052e0bd4229870904ae118422e84b0812f197404b42658d7e1e6c49b890722aa192433d8941104e24d457b88b3061232f40fe8205116e193c4fa853f115e204c431888f0fd20bf42d2857709c63254196813d0b11025e04b92ba84bf0074538853d0a7e14dc3c8899926fe297469d88a7128607f410281bf04a722bc8f1424fa33a1fac6f841dda3460ea40ee919c830b1c5c59c87fb1a26093c38b86850e8600440c283f9057e0ae45d1912d0cc631dc8a9424f8e2e1fec342874316e61f441fb800b0fe213c48864223897a162205cc0b921990876401942482f71d0c32b817b043a1fdc5948743043a1fdc95587150cae05ec4c986dd0d21087638a87430cae1c04008861d18e61b7465941ed8aee393a0bdc7150e49020e00e817b0e8600446b681031aba1fec2b58a471596124c2478e9717c247ac3fb8ad70706467452e82e908a63d5c32b8f40803f007452e830b0ff600543a18acb26fe00440bd8e970f82251c44b894d113e058c47e88bd155a26641308a2f003e020c0df8573202232442f78407182e4f0c2248c991526138406085850a7a3e4455b89cd03fa069e17e8817111d05ee4018d3c82c700740088015176a00041a285d71d2e1f0200fc01d002209843fb91a30fde100c54188030105005e0b18429064a004400b8085003e0e0ca0882e9049e0f041e48cb102ee006200fc0170112058c21483250022005463c82e905da0a4c8d181091eda040c6c3860b08be0534355923f00722b8c572894d17c607b200bc325002210a400f817b198e005a0bdd31902f6099200fc1a7233a175c192842906fa0e2c1c28383048e058c0088261002a468c00f803906e225345f1814d03db1e6c0f3ce4d03631afc0ce401f9572007c56041a7864a10a41c1879703da094c358851c82c7058c19284290706069c6f482a705d2385c14e806700c60ad419284290706079c138861b0cb2283c009874f234614543bf41a7864a10a40b18383034e07a417483b72631069e19284290792058c0d38163036205dc610832508520df41c1941105e20b8c10e86dd0efe1a5c250856a843b0d2463341e784a61d2474686c72346147c58d915683630c94a0381a7a33a15a20b1c163021219646c3417ba6320a7403181a6802f485c00b4163864a2d22036c01d09e9006e0088261002a2a548698ffa802f0f0400b83c8802b0054a1480112469005600a911b0e86006a035c4691a71007e00e873705a22b2a00dc015223601b40b1801f0036198c1cb87028037006c0b1801500da446c96a909f2339006e00e8163002a00143d6801f00362b2c036911b00d6198c05a861d233a182c14b8705044a49a2035c70300d61c020b1c01d002a00143d6911b00da468c539817b0fee100c565878b02c62ae432e8ac10d7e41e20bdc01522361fdc00a801f0e0201b43818297223610b400985190acd058e00f801500da446c32b87030e020a5c59380130a323dda091c0d3017d007e38a8719002a00143d6870b00da446c3c3801f06b60c9421491a30246059c6494123803a2b2c8dd90bf0751007e7c68015000a1eb45398ab91582007c00e8015000a1eb45659119081a103c0918db31722143c39f881d124d048e00a806d2236100c1148162803f007400a80050f5a2b2c56086bf14e637e4385801b00da446c3c58787003e1e6c0918937126a250411a890715ee209c33d867906c60aa4077817b085610b40ad899d1d2a4b5404f8145017e26bc06d8a9482f70054036911b02c72dac3fb877528924672091c78b15f5007e00e8015000a1eb45398acb0f1608a457d401b802a00143d6806d2236336c5398ccd16ae006c14c866509e6235438a801d002a01b400287ad1596100c385878b0f0e2ae400f876f25be2b0435f879b126e24d44838af70cf60d840fa822904fd007e00a907d223500560089313002a) (ReplayFast.packedGroup 6 0x4f2099c53f0a6e0c244c581fd115e223c70381bd037e250a041c01f0112015c0c2821d02f600540088261010605cc77d8133133a2a1455c8ac114e638c452f83cd0d7e19243cd898b126e24d40fe8899116e2bdc45783a513ea3962099c1a1002a0044130934b0332169c5c588a9117a253444f81dd14fe29b452c8f0510622ba40998c8e83bb00549a58bb91df61afc53e837914d6393487f883121b604ce06080ef036a04ca0d0caaf154e2aa40cc86bf1fd905ce0bd821d030a015c044801f0106096c00a801104c206840d88937126a25044838bb515ee209c0ee86bf186e05cc12a81ed0e1e29ec4638a6900920f441888893088227d417e4173843a05ec0c280570112007c041801104c206840d88937120e2ed40ee86bf186e19244a08827126a2bdc12d8015150a29cc718831106c222dc4fa82350a6e22bc54a888f044a05cca2190d728e907b610e817b030a015c044801f0106004413081a1036224dc5da85a717964a0c10e817b030a015c044801f0106004413081a1036224dc5da85a7179608940f68a20844b022410e89be83bb2aa456085a717a906c650c81a9955215dc2b88a2b137e2a3a0d0cab914fa2a9c5358e4b17962534a208be3145226fc6354083810606a40b1c01d03b9020e12d801500220984041899d150a2abc55c8ac114be0c2c1e686bf0c922d043cd89371282241c44e8899116e193c413915d191614dc29f81fd115e203c442888f109a0b5c70381bf1f45020e00882612696066449b80830b4e392c50c8aa88107058c0418aa682c715dc0418d5d1451020e0d88bb8803f0074044825b00ae061410e817b002a00441308aad15962adc74b81a126fe29740b188bd044a35b40e78a830106007a112c01d26fe1f044a6889f14ba2afc324899914e20c24691884b03fa081412f88af037a478a0e7c0890e86468c0b3919c83430074008821d030a05ec55b808900ae09840d081ce835339740088385063a39540848e73017e0df41a981a923ed073e00e8acb1d2e2ab45418bcb12a6209c00a8225137e397451786091c021bec89a8a71070a0c7499c81cf06a5089600e8a831796251c55f8649152614dc50181dd9aba13d20d0c743034217bc08241a1803a1d0c0c28015043a00a456580111d2e2dac18f8091020b1fdc716937481230044130919d049e0a5c84f83cb0e0a04d43e084bd18a21622044c01d00ae00a40c2821d02f600543a1801104c2024404480851c6a07743fb85ef020a0a5c61687030e0a0f2c3ca8663097a427c09a80b5044a434c2c488ef10ce2f8c4a881530f822b2a082c01d00ae061400a821d02f606840828aad155e09bc53d4105803a077400882610e8605ec10e818500ae02443fb85ef020a06841288ad70fe2022401480851c6a09c45658a83145e2f2c1e8895112a623fc41384f504da39c464d86090cc6149c17b91850df61dfc25184b284e300548b18577146224ac5104251803a00541288a5d14be293c137d1631255094600e81e92716253444f8be302a62adc98b8a8283d300745658a8515723b6452441a1803a0044130874302f608740c28057012207743fb85ef020a07a40d085a715962a1455c8a491db2297a0d0c01d155a2abc53d8a5522c606820f4c21d030a004486985a1012202240148743010a38d418e8e550329041600e82cb002a4aa40828e970b4e054c53d839b14d10416082801d1506291c9af8900820b458c495815315ca25f453d8a7d14fe28e45318bb9127e1c3c386823307ca23fc3ce8db31722143c08241dd803a024404480290e86021471a821d002210ac92e847b0cc631cc26c84f109da47243f585690ab20a6c27a4097803a1812048c743233a1fdc04884931b46004a048d19d0acd015e01487430022015c46a906d164e46748dc80972346416c4fc405780520d0c3a1865d0e06004402b89f105d207a403391031e5e1b4c048825083332ed4008826126962e2c53d832f14a902468ce8c430fed015e32e8c648053004438d81dd005206643b792df189227c45774029803a07746fc815b0e361c643858185043a05ec00a87430022098402b826f00522ab45658ab715062afc74b82550c9225344a38953113e33d441380911202280c523853704be26fc5494091803a07740418a828053004401481030ad6440c38489f10926123c5f08c82805300540148c6b126e2ed430c92688053056c00a801104c203840148255129a251c5f1809114fa286453f409197c6227c1e8827104ea3bec2ed88490f3602445b18ab30cda40aa138c27104eb04943cb42718022098429e853f0f220f442a0810f26661e6c0a98091156629b44a18a5881231af400886bf012231ec80783791f4e0a142794029803a15040878015133a2a1455c8ac114e64aa435f864906221e6c4df893714be227432788b7079a00a2137c01d030a0874920801d002209840bd821d030a1c2c0ee826f02e635b402b80150b4e09c41368a8284e315dc515836f145109be00e8aad155e2a9c55482550d7e2eda136cd89003d05ce00e801104c205cc46390df1c6246b42bb88bd15063804538417382e6393491f8255129a2f8c06dc79b01b31afc7824057803a37e410e86650cc6015c06d80d309e9015e00e874300ae1fc4201821d030a077433286630e321c2c0bd801104c2036414d817309ea)) (q (ReplayFast.packedGroup 6 0x5d420d83a3057239aa28ac1ab02ad144e25392ff000913f678f8d5f26ce129227bc0911ab605d20dcc1bd037219ba27ac8b311322c3409b929489e749d455542698cc609a207dc80328bd02de330865f063a0e1c07d9199016d13b62768c5519d913b659f8b370e562ef2271c5ab0a6e2ed445990ec89bb00d452c42d594aa0244175857105a913660088a5a89af14dc82e8cd089ab1b4401940b78caa02da269c661049a3492122c2451049133ea378e2d00250bbe04e82ef15ad13360e284530c79132ea3789fc877b198c1de44c9870a1b320c8c6c1032101263d6804880371e4400d44bfa3be266a13bc6e504ed0dfe32c837e897b15f42f444b78afa1882259c57d0bd512c62be85e4803315f400c44af8afa178a255c57d09b112a62be84dc82af15f40ab40058b3a0012253c597000912962cc800489474df40024147828e0012250c58f0009127e2e580048937173c00244958ba60012246c5930009050e0a1800482930524002414f829e001223dc5cd000911e62e8800488e3185c002446b8c0e001222fc60300091176300800488a7172400244518b8e0012222c5c5000910e62e18004886f1354002442f8c260012215c4d7000910a6267800488331edc00a8e10881f1edc00a87c0881b1edc00a8c86880f1eac2a94405882225720c8c007032110061c88c5e86bb243c1ae401b8f16006a1fcc7b112610fde82889d687e74a0497b405780ae0d121dfc5a7194d078e09281e287771ec434643b98f621ffa13bc2771f110ede5e98eea876b20246a343af95e604121d4d1bb02290e861238d3e873f1b7c30d422b875a08aa1cec3870c1d0e6e27b8c5887331ec43644027804e11aa1cbc027135d0e3e01289a2871b019c6a64389a4ca0bfa1c0d46f09310dfe840845086570cac24d43718da212521adc6d916a50a561c2829486930c946b343478caa2702193c32728b10d0e3658fba867f1baca07432f91423892196d23f022900f61c8803c85eb177c5f34159865605620eac72103a90bce32d91128483198412042eda5060d12175cfe501210ba68568114848f3a1c17f41559c9a0202075c0450d2a091c02281550db246640758c0085cb167c00242d1820627f456c946f04860e0416882eb05e61e548f584610e110b560498a5085a3040c1c5837e8597196432d8108857f1ecc3f141d783ae2e32091c29b02450ae61e692e4803b00745e742b5803a236a153c01d142d0a7600e932684fb00742964275803a2762138c01d091909be00e935481670074059426d803a4e9a132c01d15a9026e00e809a84c3007459d425f803a240212ac01d2709094600e931a849f00749bf4225803a4a6210ec01d255107b600e92da83bf007468a41cf803a47b203ec01d00f9073600e8fb6836f007463f41b1803a0e7a0d0c01d0741065e00e8a46830b0074556417b803a26620bac01d14e104ce00e880c822b00745654105803a2a4a048c01d14b9022600e8a2e8107007455f4081803a2ada02bca7f1b6629f2014c01d002200545568acb15260bfc2d984f5259e2afc0148a8326aa3c0420583d11796144439d85ef0c5217e44a6894712a620d44fe8cf51162209c445852d1202111480b83a4805300745498aad259e2afc00884f5159616cc17f80150052001429b85f300ae02044ac8bb51166321c3e0858714ba0f2c09a831f1a6e241461786210876147c56c4081803a2ab400285f30746318c3f18a7108062b5c0e68a5c80af007417f805718c63dba02bc01d05fe17cc29b83a30b6626644ad8959176a22cc64387c119ca077c2c38a5d07960f8c8708649026a0c7c69b875d109630bc42f80ad13fa04f40c4843a805300745568acb152616cc00882ff002a00a49bf87c1128e2e4c04089fd00ae4c6c99140818bde4a1c28b93210fc60a5c9be92d5094d00a618f84cb0052145c8f8402989960c7c02b86ed0e8a39ec014405781060224951808100ae39ec0ba8ba52315022633288d51cfe0a641958b4302923dc41e34057a546020473d8175174a4b5402b4083863e1bb42658e7b0102167c26793f1217e015a040c14901024df202bcbc5185e2e9408a8012805336dc0a78caf0229007e3dc82df1069006e2c2858b032e3dea008c029030a08743a18083020a04cc08287430052020c5b5801f0112015c0c2821d02f631ec00890d3063e2c9c00a937500261fdc84f85ef026a024400d8ab911de2f8c0d84133964e235463d860919b2004a082c7430052020c46a81cf16d60e8c00f808904b6015c0c2821d02f6005400882610266041449b879b0d7a31ac0d086bf090a39320d0c17b043a061402b8743002a022412d801f01062dac0e7801104c20e8c0998105126e31ac3cd86bd005223542428f04820b00441308bb5034204145548c3f14b106865268c3f14d104160088261176a0dc444e87d9020a1f042d385b10b5e392c4c48a550e1e40c418480490fd224940d04105976a004413087d907960f8493c83e507c625d45b1870d00921fa449281a1060e093c08241a18d7e1e6c49a8af7127a2cf445b89f5115e05ce11a8ddd1b66143c39f4133802a26745578ab9158229cc52f86bf0c920c243cd8937126a2504483889d116622dc3278af7104e457429f89f502660f7c132893b0aee1394274867d03fa22bc4098863111e0cb417e81b7192a) (ReplayFast.packedGroup 6 0x5640c6895b12b2258467a8827033e0d240fd8c08833f0a7c32481850be61ec4048817b04a205d4184897b1d4a27d492382c9046a065c35e88af090a223c4768088831b1f8c3ef84030e6e1fd2070c14d00c30ed417a9179063601844ad8be30f3615dc35e80e1076e1984104865d031903861da879b0d7a054c07080db145103860708159090906361db8b6915d6197c3308795035e0a6c47291d680c3063418d85f305ea45e43d88067175a1f7c201873700c21acc070819e80c30bd48bc806725420c946c383c103e2018403182090cce4ef458e420984122da218dc18d00ce0ed4553831b07e2256c67a8be30f36403435f8a3f155209043a58b690cbe03bc084912687e317bc17a91790f620ed43f183ad08060c946c383c103e201841488aaa86370ed417a9179031a2aac70d87170c6e0a4418d87450ece1db4026935925a90c6e14882f5112a454c3318e2d09550636033847b014203842ac818d0ab903865f3855d22f2038428940a188f61c5c3ea828d22f1016e2f98345081602441e687b11cd605d418d8b6d12b625644b08ef919ea13d441380a10d023d5402d42799ff209e43cb42c99dfe34840cb81f505910eb661e8a68863713dc0ba891b11350a36214800504e3183c0a7874484571ff457f419f8aba194c0cf818107e20264030419fa58a2c240318060831b194c19141579562102c53d40678636019a092c4fd0ab9019e033873d031a038c09280af04e236f42ef87c70abe11d463d902d09564c72092c18d024a019c071835718ba09c423d8dbd0bc2177c108855f08c611d414d80bf0a2a055c2b6819f114506361388067031a1cf43e3822a831b09c41d68dbd031a019c138873d0f8e2e7c06e866303c61e5a138c27100cf47cc033418d83c61a2a033c18d0f6e0a3408780e318ba04947af89df1a3a019c95e81f50d1a11ec6de82110abe11a423a869505362da455586ab1576012c90d8af901191aae8b1922b24662eb234ac4031bb23daa346d0cd051b0a347af80670d1a11ec6de855f08ea42041ab868b042204242b58569017e124c0d584b68d1b0a342ae43738d7e2aea191c0051e3e1292146c18d195a019c07282f500d20a3458b868d0d26054c49a8b93063a11ec1b98796851b32b4033868d08f606341468ac90d260c8c4ad8be30f36036606c81548d2736343a5428d851a039417a8069063e05648bd8bff03be0374375848f26b214ac00989050acd1a36072851397e21f5227ec51309fa1562344c78b0f22162a231c31f1c320a441c6804d100a0064255868886e70dcc55581a515910dce18e85e108f605648bd80dd06a2118c2b3856b16360dcc00c8d368d170d5c1088357042e0a72191d41b07e506360c6831b85ea002a138cdd1258906360c68c5d029a1c5c3ea822b973e11ec2f0807f863a395473991850212124c03f80bf0a2a15a2111cbc100d1069e72a8e7306ad06360a6873d02ea34148f9818505fe063407190cd0b4211ec6de85e10f9631f43d88c630be6065c4ad895919ea22cc0d3834504be19743a0912d056e077c3688322834f0c7c148838d24ae04d41119152831b47cc12882ff029a34140c28717031a05d40bd8089037e08ac23d8dbd0f62318c2f9829f12b625644b08cf5104e111c9678083063609f41388bef0c9e37cc636853f046a069a18dc717173e1cf43e58dbd063e00b40ef917b053908ae0ba8c2506d21f5413e834507961ecc76288bd117622645c983a718c604d42148004831b0eb40a68f11031a2f0400540678e4e0eb41b4822b06361f540328067069e3a12344c74522a51a1619882ff16820d046659415061207d4525832b14e91a0e3d885f31ac51a061a580d08c832bac8fa875f250918de0348dbd0aba06043ea463591220532233c47508cd188640c88f28c3f1f3c3e982c7094e12945a68c0a8c3b10dc253461b8c8e06dc381427b8dd609ea30cc7950cca198c5cd461788521c1a309c5ab2425183e0a486071cfe128a303c42b0cc61c02210c4210e7608dc349460580024052301c7950cc6128c1e34601915e3ee440b45f5883216e469545cd8cba1d542e645e58bca1c022f5ce7f0bd2198c9ff45e98e022d0c2f2c42900d1178ea3789768bb719e4340864d055e0e3a2e9c0110299174602286e50975173e41b88d30af5173621b87008b9701a40a484a48b9310dc22f84a68b8f10a425345c58e6e44b22e1c149000916a621c8f888b4b1144253459f84360e1494b459d8dca148c2b582cb1ba604222ccc65b1259165e25184a48b2727f468391b70c7d054640190c302a22f84a194591870e4302043c08718b6040c0e3458f9f5e19022c4c06700c612ca2bec44508a601a2235c14f08d612922a9c0a30aa911862308f1c856b47ac15a936a8a5b2b642478f3089631f54a15856088fb15cc0c2421595a611f48408ad3219a13e425e92b302f20854091435386a60d5c10d81b0843f0e1c85e839c83cb1a44347899f18a613e43e584b100c605e410f81e5078d148e32d8da48a43196423e868e8953128c05f42f381c61e5c343855e852715a465f80af0fd6467430e84a90a420a4c17945219e46035481a80bf028a01a46c8863686cb42f486083650a3e019482a451f908615a228ed13b103d146e7c4806c80b34c2c61780588a2f1ee45eb883888e311c421780128573))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3acc067422586160f347ee8c8a82771da453f8a59123a1f84169921c8273118c033409581c245b40258a51151a04e454789f30d7e1e6c49b89351282227444c8b93104e42a40468a7708160c2c1e68c8b1d5e3e5474082a9012904e602580e1151a45b4528823b256a119453b40e18e2e202409c4095874a0cec0fe80a70b06057c5c6406780ce2b22043c89d065222da033c80900ce1c9c020809521520fc407086bd0a6a0e543c2941f05ce004ca378086812b1b1c40487270129019e85483b500ce0104025916d152204ec8b18575033e1afc3e68a28833f1f34515413b8a6e48ac3cd893714b63abc540406791420106404806705fe09440cf8717008204e63e782c908a101060ba916d01220c2402581050102118c041864921520d1404683cd055614dc42587932246010430a8139116a2e8411b8225074a349c09d80f51f3e2d9442d419f829a019e025806722da119c1da82c9033e2a5c5618a61157614dc8548a870f6a37ac1758a4a859345b438b88092152195c5bc87cf069236e41648dba833f119c1da87b100ce45b438b8809009642a47b58efb033e0d745358a6514da1924686419f917624d41d781530f3615d417a819f182a48721aec7b117262bdc18d915917ae0e649f3913906c220dc11a86a30d421a7c443835c88cf019c231c7170e82197438183499012344c29485dc86372e4c57b83990599019e0338ac885d7012c54b88090aea14d43758a331e6e011424784010976121c637831a80cf29bc1a4872700ce0ed485492811ed62024025916d1df60bac3cd86bd152214dc1f88cf922b2256c44f884b0c8e1a7434889e114fd0fc639b839485d724dc1758d7d113a191c36f869115023bdc52d434994de019c1da90a9009645b477d922b25023dac1a483af0f3615d429b82f5033e22dc4248ea5079a22a44ac889b0bf617f419d9159018a20f21dac80908a2117430f4349a5020d2449b4067a1523dac564880900ce1c9c36380958caa314c6a9406780ce012c8b68a6f1df64a041da83f1113a1e6c35e9281012a14dc2ba88b70c8e315c2318a29092e50fc9ad44638cda35fc54043f19df63bca04aca8d201a28ec575809501690ed677d8699250224d45c98af708460b321a4ca910a6e352c45b4067901245b4228845d00ce0c6c2308566863736e439642f5a1ba295a175c7b1126e2a4429b93d8859b277448e42c9858638cc3838f7909550aae40484511a2508ee32e87410e2e20248368b431b761f5c8bc853325721b4c35b4209808a2faa0f9c325229a109426541078a5e120408341f194720b44510415982b228aa0f5c7b10bf614242c241af88ba159a0d2c45d0ad105661688a4282af080c4db4143888e0aac221412582f6241c44e90210f1221d43b08274820f10a427f40b5892e02d2070cb95150102d6083946f15d5024e0a384a4811b1ecc6eb40798e461792033c45d0b49012e02580670e3a2c12033c14d00ce012c5878d4f0e4e36f41618bbc80cf012c1da80670e4e01e42418093177a12c411d83d312ad01e6025872700ce35840498bbd0f2a3e4417a8bbf133e142a030c30d1215016e24584c308b1012e02585d30096004455a806100ce0ed402d804b00221364940922b1556023449b889d16fe2a0426c83cd1e8e0c2c0578541113a22dc1b58c8b067614fc29e81fd115e00244298079011a223c1e689410143209c703408d8f36054c06d86bd0ff6320481693970ea20c045f8877c80f306f460e406180961fec5dd8749180e505c03c8b2080b745cc025c04b00b62aec033941514c22a1c1e683b5011a24dc44e833b01820bfc64581fd06d64a4c12d8ab11342157423d87b503d61354938405b80960ed4033854100c202440408345030a1ecc20580a10be61f8c4ad8961113e209c4da8eed032e02246ae805a8143019c030809100960d1420587b308f6157406080a10bde1f8c4ad889f1aad028623d855908ea157409282f5094a04d493e80b50bce050c4c18665051e1712030c067076a012c03080a102ae1ec42a080e102b2256c4ac8961113e2f8c44c88270f3615dc0cf830b08160f346458e81243a0cec1d282cd1f463c54426419f94fa288480686bf147200d453f415980ce0ed40258061014203843d887e30fbe39ac7ca92f10e6e05640d28a7f0d7e3fe43cd8937120e15dc5108d5d0a5a2f3494491b0831b122411c415996d22bac24b8f032396042c65d8c89096e04240238e5282af295c5278b8707a6256c5f1879b05d61afc26e40e1a4162a9c53d8a5502ae0f347ca895b12c2227c5f1882706761e6c22186bf02322aa426a8a2681431ec42f785f315d6482c5538a7b14aa055c55486bf0c921e6c49b8899116e160c740406180ce012c23d81250aba0304030878b0f661c5c9678a4f14fa1f5453f83cb15b5018605085ef08f61574025806112b6227c5f18067076a1e6c060847b0ab211d4025812501c215dc0ac8d5714fa288480686bf01ae28e41208a7e82b3295c35f92cf14b1018623885ef08f6156423a855d024a1f8c7358403230a07cc0308ff90aca476415a40e194f629540ab818b1f29028623d855d0096019c252927d1b0a194a030cb2b23d610ac233404b80c20bfc1da8ab10f6e15dc025406180ce0ed40308081030a0bd48bc80e101421ec42f992cf0e2e020c31b87d50522) (ReplayFast.packedGroup 6 0x260454581f1151e2fbc4ad895912c2193c9948235113e209c2918c2913ee027c26380d0803b02c4033807907460072058c06700f2195c38b8041009601b417686dd225604e4612844d03aa1a3c6e5829908ee05e409140798016019c38b8041009602c403c87b501da061417f8105010205d42f985a3222a14dc75380e112b103b68a2921107464bf4967831102b22d141ae8934816302c40c282ff020a02040ba809118c617cc2d187b10a6e256475280e19166191c0db8ecb0b0902c690887b101c24bf496780b1187903862f98a8b154e29a452a8537061203849678b4481c310443d88937126a22dc324831a80f3002c0338041009601e40c282ff020a05d41a285f30b461ec429b8c6307de0c7c4ac88b30b0e11f409a808917a22c246178bd9087606b42b6848f176501e6020804b05da0104025921100f2019c005804100963a2404380b192b602365f18c6a810f1ec40f88571075901e6020804b2422019c198800b0082012c3d885f30bf617f44c48a8b154e29a429b84111d122aa435f86490f36108449b8935128220e441b8907011622dc57b882710e22164018846d277e455433e80f521ae433c1b3400b80ce002c03c8c3505ce195c38b91eb0c0e10ac3a3870722de279467d876716f101e6033800b0cae1c5c020808d003a01e404882ff02ea0d141e680b10dbe148c67d868f0e5207d410c8477073e349c0a3889b05922e4c6e040798096019c38b800b011a0074020807907a61b7c67d85230432195c34784770e520e7c0a382c90bde3dac90887b316aa062c16a40798082012c176401d8dba0db2005c0670082012c155810501020074005809101c20b9c1a283cd06160bfc20587b300f2020c15f8649010e2562070c2ab0082061417f8067003a0b9c1a2840b0096041400580911ec23e64044407985ce0ca41a2400b8556019c00e82ff05ce0d142058041030a1c5c03c82bf12c2209c00584790faa0f2c762808901c20d5a005c2ab00ce007499f82e700820c7402581050e2e002c1b4849508fa01a40448b1702060e1ca178351140e10ac8b74079863a17bc3cb8e5d04d1007615580810096041417f80670e2e09440ba807901220c2400e808d068a1ecc1e682bf0572256c4ac8961050a227c44c88270c36348c79c896b140a022c91b408d80ce1c5c17580670e2e09c48bc8b09026202345ec82970c064972046d179078a0a4415b87d4803b0aac0ba807901220c2412880810096041417f8041030a05ec03385ef0bee17e404680ed0106192409883450f6600741e68349116a22fc4ad83a50882356416c82a113a60762098c71704e245e416482e5052210ac79340eda59e019a046c5ef011901e615582ff00ce03b41a287b3010201e4041864904fa05d4128804b020a01040bd806d06c21f8c753895b12c233d441390b51d824d3c4fa823501de065c43f8391008a223409881b502850d861558041030a012c082806d05fe019c07683450f66020403c80830c9209f40ba825102f61c5c2f786290bee17e4046834900160da445f8495088e01a417b87db0a3d0d2667a884b11c242d2155c3490ae20aaa1abc4790e2e0d5a155c06705560b9c020804b14f601b40b183d301c227f21abc08d06d10d2603382ab05ce01040258a77065201b40b183d31cba0e72194d2b5267e0f4a173c71704e20b9c175c47905190b9e318832522f20f0c1e384270522004c0348437092a170a164c08d094a0ade24a80688557019c020804b24224b3c97e8411056e0bb40ac87b3062215c45538aa90d7e1e6c21082ab12690ade025804125fa484420880670082012c9679211059215c43798aa715520adc35f8d688593010403380ed0e2e09c402592cf24224efc036898115162a345328a8f075e294449b893512820c24483889d17262bdc41389f506c62c1c8ae82c90fca1cdc39c860711aa4b5404f8123107a17ac26d8471079630ba164c941104e17bc2fb85f9019e208c26f857710b645e407a82e5161210ac04f42b78e2e1f843f187370bde181c46a8597092a11e403485e922f20a4430140cf8bee17e406742ab97262bdc60641599516299454783af082224dc49a894117262bdc4138a77278e1ecc504934f083a419c2888287106a0562076c71704e20fbc612930b092a11e49f5407980ce1c5c02087410cba173459986070e0610a4840800b06d21254250848d00f217a414782b7051610d41ab801301aa392407681b283e32a2c6318a6482b306fc445814282731e546e992d4812b0254070c2ef08e1033e03b81b91126050a04ac09d020608a4313856e811b11e42e34067829a012c95f804180962024020806705fe041404a871701c245b4040809108c6020c32490a9068a023418583cd019e14dc6f58793032e2e841688c85011102560a680678082202402580670e2e45b4070809515762a5c5308575114242a45198ac3150e033c16885370f6a37ac52540cf88a211742c987d6812b01040338095027215d407080cf02a6096c3cd815905a21afc51440cf8082019c04a813921520aac046857501c245b438b8809126e24f449a894117c6227444c8b3d1726209c1cc813b27ce284441c8883019e07c4205822483e322745bf8907011a15d453e85dd0d7e19240f883cb010e080c11dc7610d4d033e0468623149e4f1420585350e6e)) (q (ReplayFast.packedGroup 6 0x2bc00884d50b4e00e41b78a8e8197002400a8a95151626040698a8f0d7e1e6c49b893d126a2ed459e8b93204610644a787b9106502860059255001200540058f8500da15c455783e101422ac405784d50b562aa435f8bb8814300242b88989155e01b40a38a3f006a058c55492fd0c920c2405089aa805f002400a81151f3a19fa005c00b0ba604e4005808101061924082802f001200540488115049e028419d93c31136150c42440a1802a153c2a28d28805f002400a8139001604140488081022a05ec187802f014211b423785510ce219d412787bf182226ea050c00b0272020c040802f0d82065c048830902ea0c2c1a28791014207cc0048015020a024408a80890196093c3df894d11be09a2050c0830d82065c1848175029a19cc1688009061205d43c88105022a022403380cb21e62e742aa402f81220c3c186810502f6188c11d846d101e238c017810f0af500be00a800901060bfc133817b020a11b4030888f0a9a1544187811501120a141018205066600bc3e1895303760282142c30f061a2d744868ba106823d8c1f3839684cf0024186830f020a15342a881150e1e19dc1cb83e90682227c133426980ce155211dc091020a08ec17f8009061205d43c88105022a019c2aa88df04cf2534839423b802a002408a854f066e0cd4851909483b716ec56f40cd802a0fa42de80cd2785019e2d085ab08ba27f40c64055802a1cec16d4041802a056c5e383e91bf211745dc827100cd002e0208a51027227cc5468a8f00aa002c54b40558012005435f8a951302188c3cd8937127a24d44a08bb527c22cf45c9882720460d7c0ed87910476015441988e9165e15e20edc009002a1afc54a879b126a2e4c49e8b3d126e2a440008a77116e0c2453282670012005454a8d9313022ed481193e1178e076a133c1af034a32849e6423b802a0fa45dc816d1681057600484d923a20c2c00b8a7c808300240208011015e14d440185750c162dac85086430b1231d451691df038620840ae91c9002508ae0088abc83cb0044563417d894a017e0a48df904e10106004804115722aec09c8ab3131a05f429a81e50d7a458c2ba8a29008a3cdc25d848f18de121c27d822b11521f34535805f0a8a26aa115c00915722ed400080ed08e629f48d0804a83cb002455c898d0aea28a43cd893717c62ed40f289eb14d507960048ab9020611cc0d2418d88ba14d431e93db0949010600a817d027214d4115810f0082079435e91630d7e1b14022819f158626440c684bb14da227c23488a721ea19cc3368545174d079609c817d045601040f28ac30c9200544d0879b126e241c5da80010a963fac8118ce3150e1d7443d88b706120c3c53a839703e640f433e41e5802a04e43cd8937127a24d45f18907176a2cf45c98c372046051c0f2818d821e290c0cf89eb14d901060048acf1582002400a86490d7e2674087879b126e24f449a89070a962cf45c98af706be063445b85370a7621fc22e89fd14e63c64020418d802a0024324835f061206345398103073206920c6c3090476096c0c68f3684770024324899d14924bac11d422b82fa04e43b581e104561afc7cd422b802a1e6c49b893d126a2f8c4838bb5167a2e4c61b90230aea28ac0f2c64906be4f8446c41e180124fa20bec009002a295c530813905ea296452f897502fa29343cd8421126e24d45da93e117262bdc5068a5b036e334487482b319ca076e1dc875c836f0054526853514c2188c22e84cd289a37e43f089e70e6e108c2f58efa8327153433c417d8012296417a8b6314c2295c4ba8a5f141a040c0d28a5b05a200542d5879b15ca24dc49e89350e1e2ed459e8b9306be0e64672883282b300240ba82ff022a05ec12889ce82af00045404147802a1b14101900d126e241c5da889d0a96408c67190890f121d741cb88fa8273135409840eb871603aa098d2cf029a034c9678376824b117457540f580122b1a076c009002a2ae401c8aec802b002400a40e18d821d2c04140d3a59e2a42058d22b197a2912054c837115e23e203cc2ef03c20272025c4710095019e2d084a480971874252814f0025010642b883901ea2d6a00ec66309123c8a005c011152100260048011029a0024008804b257e08ac004c04b0082019c38b800b00120074054818505fe041404885f30ae6022408192cf1aba020c1e98197068a0c940588079010102c60bd82030162256c4ac885d136d02c636082030f62308c29b83990fc628441dd83b908060494415838310f2008443e40a9803a002400580670e2e0104025921102c64b3c1e982ed064a02a403cc6570dba079403c40a98f6201b40818163277e458c0a98937127a24d44838bc9172630dc1cc80a90be62eb42b8868305be100c5288a8d14762a3c39c8837070620bc114802104cd02a64838a8b14aa2a9c51f8157155101e678886570e5245e200ec009063a0104025806d02c60e1c0818f03285e1e5a004c00b0082012c00e807902f6061417f810502ea02442f985a318c61ec429b83090ae63be4752895917de076c45985851ff6115c05481930012027e42d80f480f301040259211003a019c03c865700161c5c020804b00da4efc97e82d5045e1b743948411061233ec34781f508ee027c2b88aa91faa28fc291839f01a608240be817f1e21027e18484110f62) (ReplayFast.packedGroup 6 0xe040bec74502cd05ae12d815b802a1afc3cd8935172624f459e8055126e4f843248907176a05844a0882702b6063c20a90fd12aa050a0adc0150d7e19241af8055014201dc1f28893237e2ee2039c015006602c45618073117a29641f0895901a622a455e813b031629b49468309059901ce00a803314b22644311800b0a822ed400090231c8641cc53f8abd0e161c342d080730b7e11ac02f828d02b605b43a284a50bd201a44d5845f0f2a40ec6308a6c80e700cc52c8bb5157a000453f8e43113a002c03986730316229c5364073802a2ed481189911c861c345e3881910ca012449287e90f3a22741f09031000222cc483879b115624d44a08be303fa2e4c41382ad115e034c20988b716be0c3c03085fb002a1e6c6b1893500e62e4c09e83f9098616320b0c0150e1e1efc157867a822f005435f879b126a2e4c49e8b3d126e039c1ed896281cf00545da90190d7e19241af93e1106621047c740b1801200cc5608acf0082096c00580f500121afc3cd8935172624f459e8937113a241c52f80b101ce10e422e817d024d039e00a80090c921afc1af80551132227452f899d073220dc03b88af111222dc0b08309031629ca058c0090c921afc4ce830d03fa003c1b5833916ba19f40b588068083045c073803322c6002c0a98937120e2ed444e80410d72292a020c0e7022e02c400a803302a624dc5da902322c6241c61b8941104e24d45c9893d167a000400581cf03fe28e402083e101a602820ffcbb5113a241c35c41cf948604fc83941178162039c019916316c6296408b81cf149d074600a879b126a2e4c1dc875d07ca258a0e7c01514c21e6c49e8b3d126a2e4c1af8d93146a24dc4838a1515ee25d40c58a4d289a02ec9b48c3d21fa06dc2fe89b2831700241928d0721b21d140098631084a0a5c1e081fb1caa38e40bb81a509564b1a08bc01501ce29840198b6322c629643cd893d167a24d45c9835f1b2628d449b8907142a2504413897507464d2c9e2840b01a643f44d940b181ce00cc52d80390161039e00480331582192456791630016054c1d48937127a24d44a08907113a2f2459e8b93104e03d400a8009158229249758fc509d219241af80550e16297c311854101ce2a1408b83990872117413884a4822f207448f871307ba0bec6888fbf0382045c13540e7801226740c58ee1127500ce0198011156a039c320803281cf00cc0e881cf0d8a1d240738a3e83a31ea401941cf802a073c01984d90f3624dc5da8aed002200e20e7c00903ca00ca0c5c3d51e8d05860048015150a4bbc11240338066073a06bc9eb14d100ce019820101ad049e0048015133a2a14977830b079a062c6ac8f9517ae058490e80d308860b4c4e9888b05fa013c029896b1f8e10fa06bc009002a00cc1338699001607fc4c68ab9148208ec576894d12a6227c5f188270f361af4122812714d6035c781815481af14d49b1828901ad049e20881d081af4b5421c812701ad091653e92f11de108ee0048ab9048a04cc11d424580122ae4120c0390e1600ea0ffc009001600cc1338125026607fc11d801503e61d2c26a8aeb128e191c8e585ef172632f45c483ac84771c2c01c865d0e821b4417041ff801200cc09283d30016099c1748a4925d62a143cd8937120e227412083a91e8a1e3c5638469067a07fc11d4241801204941e98a8500161c2c563823b8cba1d0483685e9029f126c02541278646053c25192a70cc21ad201dc65d0e821c0c3688535028e1dfc01d8fde81af1b4429a9363050a158c023812709a6035a100c6d30e962bac24b8b690862091423841ff818237e424d8560806700cc0e740a584962ac2019c0a504ce002c01981ff0f361af410092cf076e00d41208aeb16d207cc11383e100721e548e584310bde23944a982f706023cfc9d9902484030804052422780124b3c1db8aeb16d210c4988855d0abe4a9c25b84f90a5612f4826877e840302d400541ff8066002c49b8bb503e70054967874b16d22b8c9888fd683db00e425640338012029400586d3016a00cc19640b58da614d49b1824103e602d20f4c74b189a2da2052c00904ce029455c8abb03d2390c4a68be30f361af40f6803302a907b60048ab91c862ed40f641c1809e07fc17d897f0682112418781c110d603420f6c0150be20cba0f4c00904762ae2052c0a5039f4b3c56440a584ce02940378e43129a2f8c96781ec81cf15dc8558a1a80df002403740a58476002400a8267001615044ce82e914924bac3cd81e9126e24f449a893f12820e8c483889d11662f245c988ff104e0e6410081cf054202940de816f0be6039a0e7c00921ae073c9c44201802a014427484eb09ca19f4865878d0c9a192c843858b10c6028c40b41cf80122924174870b053e435c7d88227158e100c114827f0cba1d0410090c9039d029600480150f3624d45c983991282209c49b88b3113a241c4ce826905420f7c8188ccb067219f4052815f02ca1e4418686890886161c22784130bf627ea150c009133a24ea134c009133a05bc13442858da2345a0b7c16d02de0d02134c6210b81099e9678a5a84774b3c01c41f396d240a495340e785be039a0a3c5350da21dea069c01521ed028600a8b4680170024050800b00520532065d2cf029902860048015001602845458a51151a2a5403680cb152e))) (q (q (ReplayFast.packedGroup 6 0xeb600a8516842b002410a43ab802a2f1a1d4c01509ad0e9e00a84e2874b002425e4395801212ca1c5c009095d00a60048028803f005400f4097802a025a196c0090659005e0048016850f0054143436f802a14121b6c0150b690dae00486108237002408d4369802a2b921b1c01515c50d8600a8fb286bf00544084357802a14321a4c01513b90cfe00a8f18867b005486d433b802a279a19bc01506bd0cd600a894e86670054611432f802a1ee2194c01527cd0c3600494388603005460b42fb802a0eca17ac00927110bae00a864e84df002413742e9802a2ee216fc01505bd0b9e00a915885b700549e142d9801238e216bc01519f10b56004913485a3005499042cd802a43f212ac00904a90b26004918e85730054950421d8012087215bc00925e50ac600a82d6855f00249a242ad80124bba155c00924890a9e00a891c854300548434297802a3392146c0151ee90a2600a88a4811700540454271802a108a135c015204509a600a8ffa84cf0054576425380124132125c01517ad091600a884a8477005445b4239802a39aa115c0091c75089600a8e0a83ff005461e41fd801226720f6c0150fbd077600a87e0839300542c341bd802a16120cec015074d05be00a87e282670024099416d801229ca08ac009022905960048a5e82bf0024518415d80122a5209fc009158104a60048aae81db002456740db801217b2068c0150755031e00a83a4818700241ff40ab80121cd204dc009157101ce00a87bc80c300543df405d80122922020c0091509003e00480150c92024408a817b068a0c2c00083d7122225641af805520ce20dc03b883910a2222400780410f7e026c68f894d128e3e7c42588b124c6057c6cc4041802a0f5c185870f006610642dc89472786305c458815f22bd003e0048015022a02441a283d702f6003c01987bf0136347c4a680c3040a21741fb40338e1e2fb2007c01507ae0c2c2dc80c72785000e00480150066000c52b8ab90016003c008815d007249e4576908b129a030444f8cf517c60ce43cd81f50d7a01044018ba90a6a175c25f80ef14fa20c45354041802a0024057801114ae2ae401c8aed129a002c63d8be302a633d444f8ab3154e05542d3902d201e357418081dd04da4dd496a9395047a0f241e081c90411009e0048ab91bce2a9a007c003156a002400a800b00062ae493c800f0c462aec0198ab314ae26342a08027117a24dc4ac879b27ce034c02083b911c615e402e818b14d61044461869f0fc101760048ab9131a29f4978830b009f0a8c08c91d280830054311843908ba279c252805f25e1009e0048003001e2aec52b8ab9131a2ed444e8001081a390c53e84eb031629aca0688a702da0ac2007c009002a000c55c8abb0066295c5539279001e169c8398bb9176a01048b1400f8012000c55c92790066295c5538abb004e458c0208bb5001e03b2020c009002a2a9c55c895902aa3574535933d2609003e004801515722ed4000840d14fa16842da800e804f002400a8ab915762ee455a85a10c4a16d453e800f80e629aa001c009002a00cc00585410082000c05784d9001e2b0455489910b4e00449158ae3007225344a98a0b197a2b9444f8827145640b419f8a6d06123ae429f853d07c20dac02e88a7025205940fe8252801f002400180110d7e02bc020879b126e07b4563400380120054020803300062b045548a5915860f840079163004e24dc4ac80db1aba29b49468f751879009e004801515820f845da8001081a390c53f85a10b4e16d401c807314d9003e004801515820f845548bb9027e16d4521819d14d9000e00480410066002c2a086bf0f3624dc4838bb5186e000c5678a611562000420c81cf081a2b2454385a10b4e017c00284a508564b542388009126e2b3c0008a8707c218c414b8a750792100c42340038012005435f879b126a2e4c49e8b3d126e2ed448386490006297c52a81610f7251f40504003801205bc5578003002a1afc3cd8935172624f459e80550c920d7c3dc8835111620e44628941104e24dc483804f00a20f7c0de8e070e26334a001c0150d7e1e6c49a8b93127a2cf402a864906be1ee441c884f1282209c49b889d120e150400183dd040a45747df8763061e3a846884003802a1afc3cd8935172624f459e80550c920d7c3dc8839109e24dc44e85410aee009c00180d1001d009e004801514621afc3cd8935172624f459e80550c920d7c41c884f106e2bdc49f89370a82009c3c88d991182018420887e10156325a030c00914e6400c11c4027802a00243ce8907116e0c24187806114e60fdc0138ad909ca122422c416f83fe005435f879b126e22741f48bb902b6080c0b741ff8d7e1e6c49b8bb50c92241c0b08935172624f459e8be30142105415641e59c1a08dc15341cf802a1c342db8810831f127c38c828c82d711c421b82e480e7012c02f8630808300cc020822b0d7e0044401807300722dac9a58fed02cf00544a440b180120792039c00903ca010600a80b10082188c019800b0a8201cc35f86490f3624dc4838bb5113a30dc0b0816b14c200045648aed081a2a1c38685a1031e017c2df846b094a38143a2845f14ea059c009418f802a1afc3cd8937176a2bb43868001150e0f84324890702c222745e387e9115607f445788b706120cdc53a86851a0e) (ReplayFast.packedGroup 6 0x22a449b85350dba0fec8038a4b08ba27f402284cd14ea2cc40348dab04320c0c1149418801f05640298623001e02440418105068a033608a800112b222f41eb830b02f6033449c840b1ab2034c221824b0e7621b2007c15900a6003c22e816502ba049c12d857502ce27f40af400f82b2003c5288a5901ae296a09dc5a120dd035e527805301ae28d436190071aea24d42d0806717262bdc0c6841d036d035e00186570a6a11742ba8a1d0ba21334240839e801f014c22e815901ae05ac007879b037204ec55e416b81ae4d2c02981590c46000c0b5800112b20fcc0be800112b222a41858f6b031629b41258349067e23e20bec45d0f9a06340d78569088a114c2308e7905c905ae22e8a7702d615d432c865b27fe288206bd34b00a611740ac80d70f3605f40dc8001117a256409d80d3002904ee09d86c3146e28ec4fe8fda837329fc8038a3882fb056400186572696014c22e862302d6000445488bd12b205f47b5818b14da0cfc00a418b8002256445e841d01a60cea0bec5350dba1c548d086570b3a341c3a2827882d714d453b85750e522884266839e81af014c49b8be3176a227406b800126a22dfc03389eb14c5056602980e189da000a029c05301c203de26a806c81c3000c8f4805380a6055c029921101c20f4c02980030cd205640b58aa914aa04a44c48a7b147e0f8404c86c305d229a42d580f7155505ae001866900a603842b8815881ef017c07b416785ea095207bc63102d603da0acca5102ba26045458a8f14760f8480386c3126e25041748bb5104e16e42db862b04ce34444f740e180a603840abc02902990386029921100a603845548a55131204a454581630c8a29a2070c05301c103de19286310096004c1158427078503862b8816314a205744c08a8f07c2299420888c306da101c34f82e881af05740008a76818315c40ae40538006014c08a817b01220bfc0418635032e0f4c1a2809902ea0c9461a814c813308cc46140538006014c04c8ac301da2ac45308a4b25260f8480386c305d216e42d385b701da24dc5da82671586292c36189a10cd2038453a8b6f13dd026602983d30182000c04c8aa914aa04a44c48a3f200e2f8c06b8325186a2aaa04cc053000602643cd86bd0aee120c07b8a1b200e28aa04cc93517263bd404c40e1864a361c70e865905960ad4254409989061b747c8910501ee391404c8fef0cb215a415a85ef057103060018669149e01049a5897d14fe29ec51c86c3200e0ba449b85b90b6e22740b38a8113de195c6d4897e80fb126c03440538266000c36f84831f12514c61080431f2601a45928273251d003e0ab893680173e447c480c10b420b6a001c0030ba6038403e86bd00060bfc0078091010204540bd800b049e014c1a28159029a19743a08c491686093416e415985fe05f40ba40e18006020c03e82ff0122020408a817b01c205d418482511186271c34f867303ba311413340e1801e000c03e808101061b040a6809105fe065c07080a70689038608a817b07ae014a03ec00305fe0244040807d01c205d40ac81970da605f60a6817b022a152446140e180fa000c08a80810122003c070819705f61c2c01d814c81c3000c0e6807c819f198c255407d8006020c0bd81150102024417f824f00a60d14007800b00fa062c0a640a79a0e1d140be946f0932004c2b3851916ad01f617f811502f605d4128815906120edc46189ab080a271c11a80a7040a01f429e88af101e223c17e9099117a2ed403083ab0e1a1d7203ec4391389014e1858001081622f44ac82bf213207744e380d313a60b4c101820503b1007e2fe82be801f000c2e9800b0006020417f8133001e007c17f8091029a1a6435e811502f6197462480e1045201f44618174803f04541278185012205ec2a080830d82007c4ad895912c2227c5da882704d6438420c8061044e2064339888d10a60ce41a08e07061e3a8200fc18501060cd436086490d7a04541278091037205340488185019e0d140cb801f0bde17cc0c7805f094a0b9424d842b1bf201a496a903b0606100c3be873703b9007e048811504ce254c413895111fe253442e8185019e0d141978197049e07fc0b782df003e05d4201888b064a3574044836b037e381c029820506de19fc4ea862c8373033c1a2811502f6053433981b90bde17cc0c7805f094a0b942d0849b085610dc180806925aa0c2481d826102e9073695a814c801f000c0c281330196003a067c32f022a05ec18580011ab2102c7ca88a9117a144462082a3039a0d2c41e400f80060bfc040800b0a82020c007814d022a093c17f809102f61504067895b12b2258444f8cf5176a209c13590e10832103440c85a10b4e214c025805f0c6205d412884f71c7a1a02067c2ff022a0cd419780cf05f6099c68f8197129a254c1028cf1104e015441a888b05fa381c84c81bf0806094404483252299033e17f811502f61c3c38681b90bde17cc0c7805f094a0b942d0849b085610dc839806925aa25344a9903b19e2209c201826100aa056406741b98e1a1c3c385832f066a2bf40f6801f037220e439b875d044e17d44a98527104e39d2113c26b21c210643ce4201844e080209dc0011152181434f89e8802b005409d431b802a0c6a1dbc01508410ed600a8612876700542c743af802a1802004c0090b11)) (q (ReplayFast.packedGroup 6 0xdf413b82b4804b000400892bf0006008e36e89a8802b30847118068801f0c1c6ca8e1d22e900060008053001e1834575400d884e0032007c7790005000600780530006000400a809105fe053432b808302f6045401181050a6e10144a58174804705ec08a8d8702ea02644e281970baa17641cf4015801e014c001801500462b0c0768a6107c203b429a86dd09da2a5c2d582e90aea1b0c51980251495008e00a8053000613b4011804f276d008e029800309da1b7429a8015010a000400780230176013c06281668177057401281e08047014c00184ed0dba14d400a80850002003c01180cd009e02ec062c1a10189033652880251419008e029800309da0054000800f07c2008c02781a1019a035c2d582e9020315d409240cd810a031608584271d51013e3068d84804713b436e8535004a341c011804f0a6e15d44b68405143d013e1f08a231302299446184110d3e0444720402387c21e6c17485ab0045009630681c30202011431e8009166221a40954015802a2b0c0768a6107c2003c029800309da2a5c2d582e90d86292c0278ac8802b00041d1800f00a6000c276801512ea059452c8a510b5614dc0128a350d86401c174835f126e24d41f183e511ba22cc5c9832914220e640e8883909d2139443082a10aa900960298003002a013c52d401580a6000c27686dd0a6a00040078015276e03140d080470972124c2478013019a059c029800309da035c01285750f3604963618a1a81af260447b40cd97be3292062c04f06ee013c2768a90809f1b7429a86570e2a05f43a291a10e021dfc009851904e612e2011c981126e24d44a08bb51726209c1d5840d04ce0ca41dc85a10b5e1c2c3ae8a911a2246840da946f0c790056029800309da1b74000800f002a008c4c8813f151e290c2d5853708e6270c4a38a6d112e0c940818c5b002610942b5838313fa123c178824905c617bc31981c9184204d409140238006014c00780150002008c0b383250206316c009842507060bc427380f48047000c029800f002a043c27680010c46008c29b80250f361b0c4b88405146e0c940818c5b002610941c182f109ce2912012c5ab126e2ed4874870b2602195c0be87452759008e4c08a3b07c21b0c80382e9126e24d44a085af113a2e4c4138329073207040e84015821e13b436e85350c461f3479b84930026005455e80f502d626045328579080a230c471853f0a7a08d440740158e2a4682000c0530c46000c000809105fe020c06683448003009400780530006005456180ed14c22a1ca0a934b000224dc8038a4b09da2a5c1fd85ab038604040228d1b05b5005600a816501ae0f3418582ad027e07f4012800f00a6000c276815d0a6e15d40ac815f0c1a110422181c302020314361805d13fa011421a812b1bda06ca00ac0d7001e014c9a580150816000c29a86dd09da29442d58cd126a6254c39b8a5b104e1c547458440802b035c0128189001e014c9a58623000613b402780230002256445e8014804700044ac830b083a284441188e70af216ac66882db129a2544011818a81af003c0298125149d009601283450006014c048808305fe188c066c4ed019a0412012c00301ae168401280ed14c22a1c7ab81f502fa2b22012c053000613b436e80d7001e00940fe8165027e01040ae830b0a6e0ab41e68159088611042ba81b505ee057c06286c300ba3cdc0228493091e2cc400983950306082411e820f2831031629b830b0f362d0449b8935018a3abc1758b930ca2204c144402580a6000c27680d70b42003c0128a59149e294429b934b26a20ba49a9894d0d861a6c1228a350aea3bec3e68a1c804b000c2768623024a0c2c00083d71a823d5c16d8959129a25440fa802502fa0fcc2fe804f0bf62af40c5c00112b210740c58836809f043c2ba804e8317234c42c83d7061627242bc883b075219441d7417d8dba141a092c00309da04949304127976a209c2818dac81af014c00184ed0a6a003c0938a6102ca293c528934b0b56102c78080d70679049e001805309da003c09383fb000613b4930830b02fa4d2c00093b7126e1e6c02785ab07521a6c9a9404f800222f418589811446102c02741278006014c276800f024e2b0c0768a87282a2a5c9a580010b560ea46ba88a90d3a1b0c85a8a4b0f9a29d2093c00300a613b40078125061605f49a581270c8e195c1d48a9082fb0c2c27686dd0a6a04fc156815d079a14dc0ac921d08860bdc0da863d01ea1c543a2863282b322fc45d8be3048a2e4c3cd869b1ab1049e029800f00060494000895926061b7429a863d038a308428f82130e5201a2092c00309da010453f897d14ee4d2c2d5853705d210143618a630f9a28e206bc5ef20dd003e0298125024e0bfc00780530006035c0a64127801e05640938ac3152e014c001845d02fa24dc3cd8575200e1af45198a4b0a6a27f42668f37008a30842498b3100d20c0c10c877f04da0bc42f1417d88ba03b45308bb5081a1684252805f1591049e093800f00a6000c06b8a5a824f049c55e812701ea014c0ac8127152215d4516845d13fa05ae4ca864514dd049e00780530006035e38a805f0cae117425282e50b421114229857d085617a414892d50e6e1d1422683c90796100c2138d01073e059a007c15900a6000c0078ac301da0bfc5308a870002) (ReplayFast.packedGroup 6 0x1da454780cd22c615d40cf40cd87a21e6c6ba8937126a250416685bb176a2e4c41390191f2a35640698cd70881025602a86230d7e1e6c49b890727c230dc0668117012a00e408b86230d7e1e6c49b93e1012a038638580d19a0e06bc0d287450926123c71a8108819b192435f879b127a2cf449a8b931b2624dc4838bb502c230dc9f08055005629dc0e8804324bd02a619393de812b1afc3cd8937120e19245da8161126a0d7c030915507b62c64236875d0a8e0eca02ac02b016200ac068916302a624dc4838bb5186e015405480cd000224f459e82ed022e025403640d18056058a066ca87061a35d2054d2230b35015655485ff17a900ae06680a922c600ac09f804101da026c02e805502da0adc654405580ba01040688001027e192407681fd1aca1e6c49b893d126a2cf45c98055066e007c41b8f951ab217bc39b80f50ace15a46fc84890d5208b4457823b06321b8c22581090cca3d6403d402b8152458c3cd893515ee00ac90d802b0152458c3cd8937120e30dc49a8af7172622645da80cd0472039c07080f114da2f541e8857f1409039e00082e70e6e08e42f791631aca10e42ac846901ce171c99b86091856046c10881de8057000405491630f3624dc4838c37176a03346b28d0701a204945618a871576292c3248a151aea36b412c85a10b6216bc38587450aba15643f484691f8a07e4457823b063200ac22580dd00f611fc86c828f09561c12092c0cd01a202a48b1879b126e241c61b8941104e24d45c98bb501c20f440958d7481c3458c49b8907186e24d45c9893d167a29fc51c8a7d27c2364c50a81d081a310e4070855c81530334068813f01da026c32486bf008207f4311879b126e24f449a8b3d17262bdc20e8337024a05b41888a0913d209c411d823501510496000809b0d7e1e6c49e8b3d0c9224d45c98337008210744a088271aca044412d933907960ab406180d308820a7c5fa41118002085c106911f0445034600080d1019a04940888d65026a1af403d8535053e4d6484082631ed605941b98ac282cb05645598a6b02ca25344a38cf5172627a434f82e682cb26345e58dad0b6216bc4f7415987a21afc5368a2b0622056445488bd21f23b020acc3d1176a22645e58dad033a19ac2c0823a826b034409281110f3624dc49a8907176a226457b8c37026a2b0c53a8abb062219241758161216a08d41e88099179504d63cd8937120e30dc49a8af7172603440928111026a03c600f8117142229ac8b38311083627a414382eb01e104d69138a6c81a30004066812502223594683838501a21af403d853521b2085c9ac80132562082c06e40d18176096c3cd8937126a241c5da8899186e04d45618abb0c9205841e88bcb0b4216c42d7855908d219f41c7831706c2074c2c080d0826b25044138935172624dc5da83d1179604ae6d6840b0882110c2d885af21ae1e74144412584b60312088c0cd000210e4866818c81cf00e4915921e81c31174683927d09490336066810b01ce054c8b18935172604440708a63150e318c53d4111a2c6054c49b8907186e24d457b893d167a2ed40888125158629d455887c914960e843248311039e2d3c50a8cff160e1e742878416824b458c0a98937120e30dc49a8af7172624f459e81251566290484d8a6a824b2ed480c8125155229b429281cf169e419c18883490bee19ba092cbb52032000c51f909b14d104468b18153126e241c61b8935172624f459e8a7f14c62a1c51c8a7b14fa28541128335106616e41f282e8821704fc02080ed013604a40b682b70d7e1e6c49b893517262bdc0ee90670aee0a1a073c25b018a039c00089bf1c9a1afc56183d1155228ac3128fe881cf00041e880cd1ed61e6c6ba8937126a250416685a1120e2ed45c98827186e36b4220844321ae13ac3ce828904c903863cd89351726038455d8aa7260e29aa070c79b126e241c61b893515ee2e4c49e8b3d01ce0f641ed80e1158629d455886490622073c0f2823b0fd22054457892502e5038608b8aa90be61492066c0cd02520384083857702bd038606b80f4819b03848b18107019a255a083c00100f24ab2070c25b01c20312073c79b05d224dc49e89350b4e16c459e8b931552262455880e7154d038600089bf03ce033206bc001070a0c7472a87971ff239cc30c8109099202fc0bb80c2819b00041e8879b05d224dc2d08bb50aba15646d684751ce600e2062ca7f12fa2a1c0ad8a7c81770cc400040998b5e16c43ae8917013102c60608128813322041584091888a1c7c083407388ba15f42e385ca803f107c00f40539bce01cc2d58a8a809f15d40ae404388ba27f2012c015052215f200ac46b0b92004a001cbb5169e419c05040018006174c000400b8e92200c29a8375011e517a001c0010162000400588030c16000c004c535038e2ddc0d1914a80070004005880316d64d2c30584d9015e000c8ef8efb01c21b748508bab0b4200240e2830103ea0052005c0030002002c32a923a8017000400880f5004a002c036400f8b4e2a2a005c025000202bc001800b008e1b747c884831f12060c25d85310749002e01280030002004402780030002136400880af1f223e24a2983e10ca630841d2800b00860b64007404f815e005c0cc89370f36146c35e8f91220a31ec0c187950cb2196c1658be1074a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e845454057a4120002028c0010026000c36e803d00a201562768535100602bc305924b17560e6c0bf839480a30004009803d00060044057879b126e24d45da8af700a22f0c6d78b8a80a3000436e831d06fe0e1c394938f217a0dec1e582d519a22e2c0b48a8a803f1b0c55e40138006004401c80131006007c35e91630a6a366c0f780510d7e29fc6d683d112a6209c32181b5088605449ae40518a6a200c008803914fa36b41e88953104e190c0da844302a20de2004c60b1006002200fc01f02a6000c0088039126e2ed47fe401f8006004401c8013100614d4a0481ef214216841af40138002000c057801322c6007c35f81a8803f0004553857102aa26fc546401380721e6c1af89370b4e2ed412c8a7a800700040098003003e087461980f4803f033407a40138002004c001801f15862a1c0338051152e16ac6ba86bd0d8602a4525405180020d5452586c31aea169c2768ab0803f004c00180511ed6007c53f8a6d02360f4418884ed151e334418d8946803f01447b580130006015403c83d100ae007c3cd8091128e51c202bc00107a219a46198057200e28dc51d831119a20d744a340798002000c02a809318662a0202ac00100a2004c00180551dea007c3cd86bd0122251c6d68bcb0e16168429085990329015602a8a8080a30004009800300a229fc08d84ed151e16ac6ba86bd0aea02a410f8a2a80a3004c001807900a2025400f879b200e1af452280a980020c7410d838525ba34cc0b18181136243142cf8cdf12ce341c8cb40958002000c0288a770126086c69986df1362497a028c00100f2004c001835515020efc00f900709da28fa00fc40b126e24d44a08051176a2e4c4138dad1796284400f841d21ae13ac14040798002004c00186690cae1c5461980550126015c3cd90070d7a28ec348857500f2286a02bc40b07a224dc4a08051176a209c6688dad1796260402b4093802625f453b81b9147216ac29b8937126a2f8c36182e906be23745c983e307ca28441cc832903a2208c15284e910ca154c09e40559dea000a009c0010006004c5618a8700aa019e53a8f6b06223f545258c33159101560668ac880571024667401380262af40008013024a042c5478f6b01b6188c00186691866290c0548a7f1322251c45d8bd5005636b487380548027049406d810b08ba004c04a86c30122251c45d8f6b000614d404983d100ce2f2a049c00114ee28e42ba88b9144102465c98af705ce1a7c5408dab14dd004e00080db08ba04947b5810b0006195c38a8c330026256c67a8be301a61e6c35e86c30aea075429a809114361334034401388ba188c173823904961cdc39d86070e061c0447c8429086e0624009917f051615f40498068824b000c09280cd1579049606d8003019a02543618001019a0694165829514890256001866925da025206dc10b2422042c08d80db024e1b0c0928920824f042c06d879b126a2bdc0928bc30ae2034a092c001000622e403640db8236042c00180cd024a1af436182ed01b6000410f8a1b147628fc2d98fe881b7000410d92dd1a6600f416486970556060407480db0645049600180cd02161e6c49a8b9307e617bc4fe806c8217000c2d480010006042c5618a871562049453a8f6b062215dc7ea8a3306b2292a092c001150e0d5452586c31aea00042d082648217000c08b810b1ed6000c3348ef5012b2a044ca8094823729fc3b48aa907a218941468f008217000400183f5019a042c08bc6bd01c1042e3cd8941104e0aba066c6570199042677a80f481e31b0c52240e781aa04ba070c5390001034e5479107059d034636e84810e5214c46598647096a12242ca86a8819b362400040c58632203a04ac79b1aea24dc4a08051176a209c6d68057a1ae015627589ee80a3102c16640418c120002015c5bd07b6103a001c051005601047b5800314fa263454680950d7a458c2b88aa700022a342ba80c51451000e02880411ed600ac0018ac3152e2a1c53a86490d7e0f4418883a90f3624dc49a8941059a241c5da889901162bdc4138161018e06740eb8e9a8007000402880411ed600ac02b8003132229b454780cd0d7a458c6a8853500aa0564062c4011e6d015631183d108ba01544a388bb17aa019e09d84428007014402080571ed600ac35f879b126e24f449a8907176a2cf45c98af7186e40646c980f10006033403340579ed629fc4be8a630d7e03143cd8711046624a449b893d126a0b3402b8b3d17262bdc050819b0c750106028802b027e0104076809b021605740b686490d7e188c188879b126e24d411d853700ab106c1888b9315ee015450440a994fe29b420d831117262bdc29280558692092c02a406794ca441c18882710675015613888f880a3019c04d813f0d7e1924015815d01da01040fe80550f3624dc49e8935120e2cf45c9841d066e0ab407a805122aa11b40218537003e0d8415d823a8087010c068818d08a637e2028c0bb013604fc35f879b126a2e4c07a8649127a2cf419b841d1282209c49b88dd120e05740fe90d701c214dc00f83b906c208ec41c884d12320c64409871308da01445c188ea80cf000402a802b00ce2aec53e898d25e22a3404a80a922c502563cd8d75126e250416685bb024d019e02a802b012a2b0c54b8a870d7e019c6ba409580aa00ac04a899114fe) (ReplayFast.packedGroup 6 0xde51f86c3155100d600080050046000c01a800f026600f401086dd0f360d7c49a870b172607c42b892fd0822077495f87371dde0b8201ac001026600f418f80350e2a195c062805f0016026406a8c030e8900d6000831f006a196432d8b7b094640ca01ac0010dba1ca49c790bf00d2052406f832123cd0086000837f0e521642002c0050042057404d803500ba403449a8b93126e03b40878037012a0bd40b6824b00760e6426a813f0652192449488230116027a01dc05d201a24d45c9816f0bde077439b80950a6a133426a800102da0174001831f027e03d449480c51bf2017c30380ef176500de00280b100430004002809b006a01748068935172603b4001802100a20bd40ee816f0e6e17bc6b280f51cfe147a010c001000600fc0718005013600d402e900d126a2e4c076831f025217cc5d682f5070e03d416889bc8033000421c90cc800b00dc01a80030746001404e80190042268455d824707122a5c49b893d0a6e16ac5da88b3167a414c1af829704821c340198ac307422064466864910ca0d5c11d84550035008626a8001021e458c0a98087126e24f449a8369120e2f2459e8b9315ee30dc0108a41156629ac8ca83990fe62844208905f062a0d9a010c2e90566043c1cc83e500660284416928d14860a9c0108f4903b900660008035013a001401b80e3003200040718035006e14d4001831f0da202449b18009223e17548a38e3700761dfc3c2821100724a9c31c862f00ce052c07c8403036500660008003063e054c49b8bb50aba168488f85d90baa0d8c1f5829107824e0c02683c7100a4a2c00c84aa813b00dc04ac003001b00041c3831f013a3b8c081800d232d021e8b185ab0b5e260451d8a8d151e018e388833303a1014600092ad18ba0b0c1f68094804b2b4455a4005806e00d4001803f09aa0004001831f22c6054c49b8907176a001420783630796017c617802526150016000831f0b42014402f800480a32ad401c922b03262a4201bc035000600dc55d8389126e2ed49088063007d00de01a8051006e02d426a800f22c6054c1b482e9126e24f449a82b3120e2cf45c98c3703e2021c92a85710bfa2aa41f280a0816b13540018153126e2ed4031c00101c6157456985a108fe0d8c85f83a51c6e018c0bc8b09044100de0008003016a02e436880b7006d02e60008387000624cc95f40b580020e1c8a7800280a300d4001803f00a203dc8b18153126e241c61b8941104e24d457b8b93127a2cf497e841103fe0b3412580b5018615c48738aa7227a2aa41b3819b106502d68b18153126e241c61b893d167a2ed451d8a8d15162a3c38881cf046224ba01bc037084e156a028c001070e000c01f831f01ee3b8c1ce8051275500fe00080e3219a157c24d849f08ea01a471b821109460e3201ac00100060c7c05a8263006a0e4402286eb0a6a38ac79b8283097601a422d80f507fa13ec500803f01cd02d600080c1006b0004001831f01a600044df921104b602d42b88989154e00d405c40c1825226fc060401580020c7c016805f0afa0016002801508522cd2069c26301550316000805f0189031e000820d0655031614c8b090cca42fc38c8616818715c407b8989154e02e60ad8aa8816b00044df825b13022a340ad8035151d02ce3a980008157000479b86eb080102a600082ef09950296000831d1a0e3594088835101860c0c13d823f04860e0204cc6dd05c101be05c800080171b746e94003801601bc001409380021b4429a936321021a4c05a84d5021a0a72047c9d1018d01e6794835e80ab16c42d7875d018a0262007c5ab001d014621789fc8017000400186d100aa14d402880110e92200c3d4800b011e051c3c1835b03de03ec1608433034631d431f40518002000c0288079016502160008655271d01e626a800280a3000402880550a6a000c36891e926c6420403c80850126094c052804703620a1423f90bb015502960008095058a0b1c68e40958002447c5f280688127000c02a805100f202148f480390da23dac0338047092e40fa033c0010a6a1b449b1908123d202443bf8737254e070c04a80930b42019a049c001008218f410885ef0126347204ac0010386447c5f2863d00d217bc0d5818701270f2c0308dfd129a2aec5f183888123000407185350da24d8c84082bd223e0c145ac8040810b00046b28df9007501e600180b500a901460008055000601440598001000602f418e80550a6a1b4405b8387006e134c04281c30ab603fc2018db5025a18f406a85a109220d0c7978e5100721cdc033c35f188e091a028c001017a0c7429a86d100a2011c142903f06e2019c88f8557057a451c3cb86af0efd019e000831d0a6a1b440208661049a4e4c9dd84c10c7a265c6704051800247a418e86d101d6014202ac0030272000402a8067000648ec26a864103620d1a033c06701ee000a033c001000647a402a8aeb0d2607cc26a81e3021a17bc4a3829d172608e40524055887a000a028c0e3070e134c4de4013826e16b41e789688013433400040038006004407a801300aa0024001401380aa014435e801301c201b202ac0010006004c02880670d7a00f402a406780a2004c00180110002000c05782151aa200f4078405180a2000c004801300061e6c49b8bb5002202bc36e80e11502019c6d78cd080cf)) (q (ReplayFast.packedGroup 6 0xf2c07e80e9013a10b49ba912118b601b2013c003004600dc00b800500060004042879701f203742b080fd0b42009a01bc003010a30d40004023800a008c0af804f0046042400040238002001406180230f36000400a85410cd2000c01b8575007e01f201bc7150cae25cc07d805f002200ec025847105ca13c4058402380462a4400084ed000a13ca011c79b127a2cf4011402787960ba2011c005000203ec02386570e2a000c06681b11dea2a3c36e80d10016037c05880e300d100562ba8005145900460398067010a017c08e807280030004002815f009e000407a8003010a2cac00a80010022001409f879b126a2e4c011805d065a03b404d80d300f205b417a81ff046624a42f78df71b65008e0118003005a447c00880ed014e0bd406981dd1bf21cdc46a8040804700141964015803e000a000c001000a04c400a803900020d7c2d081e8802b000c0758001804602bc00a8011007a008c0088039002a0014001801702a624dc5da80610796241c057922b010a02dc0fa80010cf623945d48026804700dc0318022806f015c915803900a5008e00a8057007200dc002806d0046063203ec0050f8900de02b922b0072001401b806b8872063201bc005006e055202bc05700d6018e00a800500fa0ba41b482b302a624dc4838c37126a2e4c49e8b3d07ca01fc04380630f89021e00293b680ff00148cf407d810e4b2a035c00300be01ac039806705220312035c00500ae01b2031c3990141015e0018015010a007c03180d31bf201e412b806b0b421574020866504fe0a644b98057270501e600280659ff201fa031c003003e00540a98937120e30dc032806b0b4e16bc5548aa7147e018c558406b802a00140d88003010a0da4174870b079603fc85b9383257a02da032c003003e00140428ff903f6395415a8059817e051403f401f810a063c02f80b1185e0314025829100f9005600a801f015e016401c807880b3004400fc01504b61e6c49b8907186e007c0028575146628a40ad8a2a803f2a5c546815b151d005600a801f00b2000c057835f0b4e175c5554059800602143cb866301e23f5c1af401f802a007c9158053956a00de1af879b0b4224dc0358558803f005412d8003003e1e6c49b893506be241c5da8b930b5e16c4030803715662aec50883990652134201bc35f0b6216bc2d0900500b1005601c80110f3624dc4838c37126a2e4c01c8003005a00543858035006e29b4561841118c639045548737223e23541de80ee806f000c01c80350f3600b412d8005010a014c519808d00ca024417483cb0aee00dc558409180ca169c03d8ab0811b001451980690132469c0fb40539282209c49a8b9302b629ac2088c63059a435c55389ef01a64ee201bd1a702220244001808500a6040a01ac085009a031c6c381fb0cc603fc1be80f10761005601c8003000a021400a802d031e017c05880690786026424d81ca803f0214016818f00be02c40348c2f029d003e154808c800b001400880f5000a000c2eb801f045e000c00f8085021600d400780510ae200da02cc0bb0bb5000602c800080ff01fc000410b85e60002081c1a7000103fe30c800081fb0d4c00040fb9866000207cc687000103de4df800081e339cc00040ef832a0002075ce890001039e627800081cb0a7400040e381fa0002070c2630001037e0ea800081bb127400040db81ba000206ad0810001034e6b28000818b4c2c00040c38eae0002060d147000100b60168000817338dc00040b783be000205acad3000102c685f8000814702ec422409f9cba000204ecd37000102660728000812b038c000409186a20002046c0bb040d021618f800080cf0fac0004057869e0002029c34d000101361c28000801f000400280af0006007c18f82f3001e0d7c174870b07960004001831f003e00d40028011002e147405782f3071632fc5b586dd06ca0a4c08f8321053500f601c8f2906d1007e00280030bae001400880f509aa00140088039015e007c00080e300060c7c037855d004716841b4401f8072014c046894c800b13540018005003e008c29a80f50e2a0082011c01f000a008c058403b800204cc18f865700be25cc04c844d08e21bf4172403580020e4410d885500ad007e0008005000600f401180350a6a00ec026801f14962a5c56185ab0d860d7c38580211591013600086dd007a195404283430e5242fc03480df06420514026874123cd013600086550e5242fc36e80850122479a00fc001009a00ec01a8535000a00f4001802309aa01440338959176a43a4385801f0043000401086dd007a0c7c32b81d504ae0244394800b27221d1403481410245019e0008005007a000c010804d00ce00d429a86dd03ba1cdc048801f803e2912048c0010e2a195c4b981d51d9900fe05d85ab0a6e000c1d1893717c623745da88b3007d019e208928d0d8628da028ca3b0d862a3a026c001000a00f400180210f3624d457b8b930076008c334810f09aa013451d8a65151e0e6420887f3160e284418a8928809b02ec3cd893711662ed446e8be3021e000c1d185370b5600fe1c990e919a20acc14b89ef054a13a427285550542028c090403b806a000c002845d16c100d600280232422000401a8005007a008c01d8a3b0d861354547403b800200d4002803d0ae228fc36184d51551) (ReplayFast.packedGroup 5 0x4c00b8029012a002405a806f09f202c41d292590171004e000800f02ae000400a400f8002000c00781970046022404082ff01060ccc00f8623068a102c1e8801302ea097c04b88a919ea2ed444c88bf12b62f2c502802b0b020cea009c00100060014011808901020bfc041800f032e1c44360801f068a102c1e88649004a04140ed80130b5633441378f0112a61ce42fe882705f100960008003000a022404082ff06661b041a2840b07a21924035802504de3c045e5833d0e7217bc2fe894d12a606ec2b3883910ba33c441380330912110433d825d0d510096002800306661c4420583d10c9216842d885af0ab21d743f484690772256c4ac895f12c2217444c88271f8a00ac0fc82f9115e016c02a40238002003c00f8623068a020417f810f0152000c0008083032e0ccc20583d102ea097c48988a919ea1ce444c88bf17ba2812007c001004a005c041808104b6008c044800f003e000429a818d0dd616842be826f0e360c0c6614013803e010c00b400f80060014000810505fe0d1420583d10c920ea42d58cd106320c5c1378f0112a61ce439d85fd104e004c41b883904ea21cc019846d001e00ba012c0010006008c082801f068a0f4404180810c921f3413e83a908ba14d43758f37008a12ec22d83fd18de129a011c0010046005c00f808301a637e40128026806f06ec19e402780020014001827d02ea0bfc1a2840b07a214d4375807b053e0c0c3bf873704de0b9c16b8959046a22641758054804b01340524023802e007c035809501c200248d380d50abe248c073401f800200140018345002e0bfc20583d10106020432481850052007c0cb86c10e220ccc01180891fc23b440df88bf117a0cf442e8bb5170624ba011c001068a00040018197020e002412f85a126bd007e00082ff030a020407b80d70002000c0028089068a102c0ba827d1c0244c47f488bf117613ac38785b919ea2e4c3ce89f507590046008814c802f00040a64015803e0532002c00102f5000e08a8001800600140618015000200949678002802b005400b8002802b000c3208003000a04c400180bd0126000c05e80010d7a0014100810d0606008a001c0270006000402880050202021a001c00301f6005400180fb004e2a42005c6590015009e00181170001000e001800100fe1afc04340038006009c2eb8036804f009c3fc8000806f000400280d8804f00048b18003005a00d4650802380021af4001808502d2008c058806902f23914617809d08ea10ec0d680b2804711fc298855f26b2036a00bc0050185000601b80f50006008c0578001000a02140138037002e1e6c49b8bb528e2))) (q (q (ReplayFast.packedGroup 4 0x540ba8251002e17f42fd801d076e1cec11b8c4703ba19c44ad88df19ea044a00ec003000a16ac00c8537106e01dc41c889300660ed48748031129a254c23688df104e155408c81428033000c1f28036802f000c00285ab0a6e07fc7f1895b12b22584387870d11be09145da88b30116209c1898049052e09a44498397103215544328119027a01c40a14015809a341c6bc84ce8027447c06985591bf201a42778a0100810046008800d8002000c00280090112020417f8083030a06fc00681970e220ccc00985a70be600540ba825118da318c19e879112b2257c1f288b311fe13840de40158002004c00b8029001e002404281fb1caa027c06d8058801b00040018005001202240c281bf001e020417f825b0026169c2f98017005200d40ba825118c639a419e895f12c21c3c38683e511fe209c3ce8e71088e223446b807480130004007808301020bfc00a8623003e065c36083330012041400c800d02ea08cc4898737029a1ce40008649021e00742fe85ce803b000c2d581ff1fc6256c4ac870b19e20e9c46a801d0d51006600a80118022003a004c001032e021404082ff0106006404a8009020e469c2ea817500ce030405c8913257a1cdc0a68c2d089a1c1440280ce803f0054007808501c202aa008c00100210056000800f010a) (ReplayFast.packedGroup 3 0x41429b85ab03b6004c0038411046600643ce875d10720ee40799128800f001400186490d8214dc2d5801303b60ccc388801700321e743ae87e91072217c46883b90bfa256c4ac8245116609a400d80ad0146001c2624017800a000c3888649082a140441c8837129a254c3ce88cf19e209141f281bb019205c405681910145004e508873912b6256467888b303d61a92006c00101020bfc0418015032e00440068009001e0214069801702ea244c39b814d1cfe004c07280db0cc62d0a00bc00100ca053200ac00100220034004800f010600540a6802d00250056000800304b602241d180810c920bfc08285370b56)) (q (ReplayFast.packedGroup 2 0x1c36e85350e52002c06f8021016201a40d880e2800f00040038156800700040a6800300020bfc1a2840b07a2001404186570e2a03ec066819702ea09f412f823305ae22a439b8899011d001e00080051dea0532002c0010006001400783a30106020432482ff001202240088015032e1b043888333001a) (ReplayFast.packedGroup 0 0x406580010ba600040a6800500061c5406680fb0cae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453779 : (runProg 6 (evenMask 217) (s2453779,get4 s2453779 0) p2453779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h53 h58 h59 h64 h96 h100 h105 h107 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2453779 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3296,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z4000,Z858,Z858⟩,(R Z1533 u96 96),(R u107 Z2409 107)⟩,⟨⟨(R u71 Z309 71),Z3517,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,(R Z4085 u53 53),Z1002,Z1002⟩,(R u100 Z1731 100),(R Z2567 u58 58)⟩,⟨⟨(R u107 Z507 107),Z3763,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u120 Z1196 120),Z1958,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3917,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1373 u123 123),Z2283,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3333,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z4018,Z894,Z894⟩,Z1552,Z2432⟩,⟨⟨(R u1 Z370 1),Z3568,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z4137,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1826 100),Z2607⟩,⟨⟨Z559,Z3820,Z559,Z559⟩,(R u121 Z1251 121),(R u71 Z2003 71),Z2786⟩,⟨⟨(R u71 Z717 71),Z3937,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1427 u96 96),Z2329,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨Z928,Z4041,Z928,Z928⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2485⟩,⟨⟨Z421,Z3619,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4156,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1857,Z2651⟩,⟨⟨Z609,Z3864,Z609,Z609⟩,(R (R Z1295 u28 28) u58 58),Z2117,(R u120 Z2833 120)⟩,⟨⟨Z761,Z3958,Z761,Z761⟩,(R Z1476 u125 125),Z2355,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z964,Z4062,Z964,Z964⟩,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨Z460,Z3713,Z460,Z460⟩,(R u71 Z1139 71),(R u6 Z1909 6),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z641 6),Z3886,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2168 u105 105) u122 122),Z2858⟩,⟨⟨(R u65 Z821 65),Z3978,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1494 32),Z2374,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z3304 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z4004,Z868,Z868⟩,(R u32 Z1537 32),(R u107 Z2413 107)⟩,⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4114,Z1032,Z1032⟩,Z1746,Z2579⟩,⟨⟨(R u107 Z516 107),Z3778,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u57 Z1220 57),(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨Z686,Z3923,Z686,Z686⟩,Z1405,Z2300,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3341,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z4025,Z898,Z898⟩,Z1573,(R u44 Z2442 44)⟩,⟨⟨(R u1 Z379 1),Z3574,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4141,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1832 100),(R Z2618 u59 59)⟩,⟨⟨Z574,Z3830,Z574,Z574⟩,(R u121 Z1258 121),(R (R Z2034 u36 36) u56 56),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1452,Z2333,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3408,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z4046,Z935,Z935⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨Z434,Z3635,Z434,Z434⟩,⟨Z1105,(R Z4161 u53 53),Z1105,Z1105⟩,Z1881,Z2675⟩,⟨⟨Z616,Z3874,Z616,Z616⟩,Z1306,Z2124,(R u120 Z2837 120)⟩,⟨⟨(R Z789 u96 96),Z3964,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1480 u125 125),Z2359,Z3199⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3469,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u28 28),Z4069,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1693,Z2541⟩,⟨⟨Z469,Z3732,Z469,Z469⟩,(R u71 Z1148 71),(R u6 Z1924 6),(R u120 Z2691 120)⟩,⟨⟨(R u6 Z648 6),Z3901,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1348 u59 59),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2891 120)⟩,⟨⟨(R u65 Z830 65),Z3982,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2379,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z4010,Z876,Z876⟩,(R u32 Z1541 32),Z2418⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3548,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,(R Z4118 u53 53),Z1039,Z1039⟩,(R u100 Z1775 100),(R Z2589 u122 122)⟩,⟨⟨Z528,Z3786,Z528,Z528⟩,(R u57 Z1229 57),(R u7 Z1978 7),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,Z2306,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z4030,Z905,Z905⟩,Z1579,Z2465⟩,⟨⟨Z391,Z3589,Z391,Z391⟩,⟨(R u6 Z1076 6),Z4146,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R u100 Z1846 100) u108 108),Z2633⟩,⟨⟨(R Z578 u108 108),Z3841,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1269,(R u120 (R u100 Z2049 100) 120),Z2796⟩,⟨⟨(R u71 Z732 71),Z3946,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2339,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z945,Z4052,Z945,Z945⟩,(R u1 Z1649 1),(R u57 Z2503 57)⟩,⟨⟨Z443,Z3661,Z443,Z443⟩,(R u7 Z1118 7),Z1889,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z625,Z3878,Z625,Z625⟩,(R Z1317 u122 122),(R u44 Z2132 44),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z795 1),Z3968,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1485 32),Z2363,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3489,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z4074,Z986,Z986⟩,(R Z1715 u36 36),Z2553⟩,⟨⟨Z477,Z3739,Z477,Z477⟩,(R u71 Z1155 71),(R u70 Z1940 70),Z2729⟩,⟨⟨Z656,Z3905,Z656,Z656⟩,Z1353,(R u44 Z2235 44),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z837 65),Z3986,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1516,Z2384,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3323,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4014,Z884,Z884⟩,Z1546,Z2422⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3560,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z4132,Z1048,Z1048⟩,(R u107 Z1783 107),Z2594⟩,⟨⟨(R u44 Z540 44),Z3810,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u57 Z1235 57),(R u71 Z1997 71),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z703 7),Z3933,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u96 96),(R (R Z2325 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z4034,Z919,Z919⟩,(R Z1584 u96 96),Z2477⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4151,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R u100 Z1850 100) u108 108),(R Z2645 u123 123)⟩,⟨⟨Z596,Z3860,Z596,Z596⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2072 57),Z2823⟩,⟨⟨(R u32 Z749 32),Z3950,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1465,Z2345,Z3167⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z950,Z4057,Z950,Z950⟩,Z1661,(R u121 Z2522 121)⟩,⟨⟨Z453,Z3696,Z453,Z453⟩,(R u7 Z1126 7),(R Z1900 u69 69),(R u100 Z2683 100)⟩,⟨⟨(R Z631 u69 69),Z3882,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1321 u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2846⟩,⟨⟨(R u1 Z806 1),Z3974,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,Z2368,Z3211⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3509,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z4081,Z998,Z998⟩,Z1724,(R Z2562 u58 58)⟩,⟨⟨Z501,Z3757,Z501,Z501⟩,(R u32 Z1168 32),(R u70 Z1949 70),Z2738⟩,⟨⟨(R u70 Z668 70),Z3909,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u120 Z2903 120)⟩,⟨⟨Z849,Z3994,Z849,Z849⟩,(R Z1528 u96 96),Z2392,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3298 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z4001,Z860,Z860⟩,Z1534,Z2410⟩,⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z4087,Z1003,Z1003⟩,(R u100 Z1733 100),Z2570⟩,⟨⟨(R u107 Z510 107),Z3767,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u120 Z1202 120),(R u7 Z1962 7),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3918,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1374 u123 123),Z2289,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3335,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z4021,Z895,Z895⟩,Z1553,Z2435⟩,⟨⟨(R u1 Z373 1),Z3569,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4138,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1828 100),Z2613⟩,⟨⟨Z561,Z3823,Z561,Z561⟩,(R u121 Z1252 121),(R u71 Z2004 71),Z2787⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,Z2330,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3386,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z929,Z4042,Z929,Z929⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2486 u108 108)⟩,⟨⟨Z424,Z3620,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4157,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1863,Z2656⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1296,(R u44 Z2118 44),(R u120 Z2834 120)⟩,⟨⟨Z772,Z3961,Z772,Z772⟩,(R Z1477 u125 125),Z2356,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z972 u28 28),Z4063,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u65 Z1682 65),(R u121 Z2531 121)⟩,⟨⟨Z463,Z3725,Z463,Z463⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2688⟩,⟨⟨(R u6 Z642 6),Z3897,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2169 u108 108) u122 122),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1496 32),Z2376,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3307 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,(R Z4005 u53 53),Z872,Z872⟩,(R u32 Z1538 32),(R u107 Z2414 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3545,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z4115,Z1034,Z1034⟩,Z1758,Z2583⟩,⟨⟨(R u107 Z519 107),Z3780,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u57 Z1223 57),(R u7 Z1974 7),Z2753⟩,⟨⟨(R u7 Z688 7),Z3924,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,Z2301,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3351,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z4026,Z900,Z900⟩,Z1575,(R u44 Z2448 44)⟩,⟨⟨(R u1 Z383 1),Z3575,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),(R Z4142 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1835 100),(R Z2619 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3833,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1260 121),(R u120 (R u100 Z2043 100) 120),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z727 71),Z3943,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1453,Z2335,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3410,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z4047,Z937,Z937⟩,Z1640,(R u57 Z2496 57)⟩,⟨⟨Z437,Z3641,Z437,Z437⟩,⟨Z1110,Z4165,Z1110,Z1110⟩,Z1883,(R u100 Z2676 100)⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,Z1307,Z2126,(R u120 Z2838 120)⟩,⟨⟨(R Z790 u96 96),Z3965,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1481,Z2360,Z3200⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3470,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u28 28),Z4070,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1699,Z2542⟩,⟨⟨Z472,Z3733,Z472,Z472⟩,(R u71 Z1150 71),(R u6 Z1925 6),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u6 Z650 6),Z3902,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1349,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z832 65),Z3983,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,Z2380,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z4011,Z878,Z878⟩,(R u32 Z1543 32),(R u107 Z2419 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3550,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4120,Z1041,Z1041⟩,(R u107 (R u100 Z1777 100) 107),(R Z2591 u122 122)⟩,⟨⟨(R u44 Z531 44),Z3787,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u57 Z1231 57),(R u71 Z1991 71),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,Z2311,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4031,Z907,Z907⟩,(R Z1581 u96 96),Z2469⟩,⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4147,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R u100 Z1847 100) u108 108),(R Z2641 u123 123)⟩,⟨⟨(R Z579 u108 108),Z3854,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1274,(R u120 Z2051 120),Z2797⟩,⟨⟨Z735,Z3947,Z735,Z735⟩,Z1459,Z2341,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z947,Z4054,Z947,Z947⟩,(R u1 Z1650 1),(R Z2511 u53 53)⟩,⟨⟨Z448,Z3663,Z448,Z448⟩,(R u7 Z1120 7),Z1890,(R u120 Z2680 120)⟩,⟨⟨(R Z627 u69 69),Z3879,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),Z2135,Z2843⟩,⟨⟨(R u1 Z798 1),(R Z3969 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2365,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3491,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,Z4075,Z989,Z989⟩,(R u100 Z1720 100),Z2554⟩,⟨⟨Z480,Z3746,Z480,Z480⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2730⟩,⟨⟨(R u70 Z661 70),Z3906,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1354,(R u44 Z2236 44),(R u120 Z2899 120)⟩,⟨⟨Z840,Z3987,Z840,Z840⟩,Z1517,Z2385,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z4015,Z886,Z886⟩,Z1547,Z2424⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4133,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,Z2595⟩,⟨⟨(R Z548 u28 28),Z3811,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1237,(R u71 Z1999 71),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z704 7),Z3934,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1423 u96 96),(R Z2326 u125 125),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z4037,Z921,Z921⟩,(R Z1585 u96 96),(R Z2482 u108 108)⟩,⟨⟨(R u65 Z408 65),Z3614,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z4152,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R u100 Z1851 100) u108 108),(R Z2646 u123 123)⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2074 57),Z2824⟩,⟨⟨(R u32 Z751 32),Z3951,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1466,Z2346,Z3178⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,(R Z4058 u53 53),Z951,Z951⟩,(R u65 Z1670 65),(R u121 Z2523 121)⟩,⟨⟨Z454,Z3707,Z454,Z454⟩,(R u7 Z1127 7),(R Z1901 u69 69),(R u120 Z2684 120)⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,Z1322,(R (R Z2165 u105 105) u108 108),Z2847⟩,⟨⟨(R u1 Z808 1),Z3975,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,Z2369,Z3225⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3510,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z4082,Z999,Z999⟩,Z1725,(R Z2563 u58 58)⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,(R u32 Z1174 32),(R u70 Z1950 70),Z2739⟩,⟨⟨(R u70 Z670 70),Z3910,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1370 u123 123),(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u120 Z2906 120)⟩,⟨⟨Z850,Z3997,Z850,Z850⟩,(R Z1529 u96 96),Z2396,(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3301 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z4002,Z863,Z863⟩,(R u32 Z1535 32),Z2411⟩,⟨⟨(R u71 Z311 71),Z3521,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4088,Z1004,Z1004⟩,Z1736,Z2573⟩,⟨⟨Z512,Z3775,Z512,Z512⟩,(R Z1210 u96 96),(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3921,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,Z2297,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3337,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z4023,Z896,Z896⟩,Z1571,(R u44 Z2436 44)⟩,⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z4139,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1829 100),(R Z2615 u59 59)⟩,⟨⟨Z564,Z3824,Z564,Z564⟩,(R u121 Z1255 121),Z2005,Z2788⟩,⟨⟨(R u71 Z721 71),Z3940,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1450,Z2331,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3388,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z931,(R Z4043 u53 53),Z931,Z931⟩,(R (R u32 Z1611 32) u64 64),(R Z2487 u108 108)⟩,⟨⟨Z431,Z3629,Z431,Z431⟩,⟨(R u70 Z1102 70),(R Z4159 u53 53),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1875 u5 5) u53 53),Z2662⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,Z1297,(R u44 Z2121 44),(R u120 Z2835 120)⟩,⟨⟨Z778,Z3962,Z778,Z778⟩,(R Z1478 u125 125),Z2357,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z973 u28 28),Z4066,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u65 Z1685 65),(R u121 Z2532 121)⟩,⟨⟨Z466,Z3727,Z466,Z466⟩,(R u71 Z1144 71),(R u6 Z1915 6),(R u100 Z2689 100)⟩,⟨⟨(R u6 Z644 6),Z3898,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1346 u28 28) u59 59),(R u107 Z2214 107),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z826 65),Z3980,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1497 32),Z2377,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3313 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z4006 u53 53),Z873,Z873⟩,(R u32 Z1539 32),(R u107 Z2415 107)⟩,⟨⟨Z315,Z3546,Z315,Z315⟩,⟨Z1035,Z4116,Z1035,Z1035⟩,(R (R Z1768 u36 36) u43 43),Z2586⟩,⟨⟨Z521,Z3783,Z521,Z521⟩,(R u57 Z1225 57),(R u7 Z1976 7),Z2770⟩,⟨⟨(R u7 Z691 7),Z3925,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,Z2302,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3352,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,(R Z4027 u53 53),Z902,Z902⟩,Z1576,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z385 1),Z3577,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1073 6),Z4144,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1837 100),(R Z2620 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3835,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1261 121),(R u120 Z2045 120),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1454,Z2336,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3412,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z4048,Z939,Z939⟩,(R u1 Z1644 1),(R u57 Z2497 57)⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4166,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1884,Z2677⟩,⟨⟨Z619,Z3876,Z619,Z619⟩,Z1309,(R u44 Z2128 44),(R u120 Z2839 120)⟩,⟨⟨(R Z791 u96 96),Z3966,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1482 32),Z2361,Z3204⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3472,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z4071,Z980,Z980⟩,Z1701,Z2545⟩,⟨⟨Z473,Z3735,Z473,Z473⟩,(R u71 Z1152 71),(R u70 Z1935 70),(R u100 Z2693 100)⟩,⟨⟨(R u6 Z651 6),Z3903,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1350,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2893 120)⟩,⟨⟨(R u65 Z834 65),Z3984,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1513,Z2381,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z4012,Z880,Z880⟩,(R u32 Z1544 32),(R u107 Z2420 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3553,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z4121,Z1043,Z1043⟩,(R u100 Z1778 100),(R Z2592 u122 122)⟩,⟨⟨(R u44 Z534 44),Z3789,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u57 Z1232 57),(R u71 Z1993 71),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z700 7),(R Z3929 u53 53),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,Z2317,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z4032,Z913,Z913⟩,(R Z1582 u96 96),Z2470⟩,⟨⟨(R u65 Z399 65),Z3593,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),(R Z4148 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1848 100),(R Z2642 u123 123)⟩,⟨⟨Z580,Z3858,Z580,Z580⟩,Z1275,(R u120 (R u100 Z2054 100) 120),Z2804⟩,⟨⟨Z739,Z3948,Z739,Z739⟩,Z1460,Z2342,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3418,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z948,Z4055,Z948,Z948⟩,(R u1 Z1653 1),(R u121 Z2516 121)⟩,⟨⟨Z450,Z3689,Z450,Z450⟩,(R u7 Z1122 7),Z1892,(R u100 Z2681 100)⟩,⟨⟨(R Z628 u69 69),Z3880,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R Z2142 u58 58),Z2844⟩,⟨⟨(R u1 Z802 1),(R Z3970 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,Z2366,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3498,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z4076,Z991,Z991⟩,(R u100 Z1721 100),Z2557⟩,⟨⟨(R Z496 u43 43),Z3752,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1158,(R u70 Z1944 70),Z2733⟩,⟨⟨(R u70 Z664 70),Z3907,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1359,(R u44 Z2239 44),(R u120 Z2900 120)⟩,⟨⟨Z845,Z3988,Z845,Z845⟩,Z1525,Z2386,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3328,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z4016,Z889,Z889⟩,Z1549,(R u107 Z2425 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z4134,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u107 Z1786 107),Z2598⟩,⟨⟨Z554,Z3816,Z554,Z554⟩,(R u121 Z1246 121),(R u71 Z2000 71),Z2784⟩,⟨⟨(R u7 Z706 7),Z3935,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1424 u96 96),(R (R Z2327 u105 105) u125 125),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z4039,Z925,Z925⟩,(R u32 Z1589 32),(R Z2483 u108 108)⟩,⟨⟨(R u65 Z411 65),Z3615,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),(R Z4153 u53 53),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,Z2647⟩,⟨⟨(R Z601 u5 5),Z3862,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2081 57),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u32 Z755 32),Z3952,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1468,Z2348,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3434,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z4060,Z952,Z952⟩,(R u65 Z1673 65),(R u121 Z2525 121)⟩,⟨⟨Z457,Z3708,Z457,Z457⟩,(R u7 Z1129 7),(R Z1904 u69 69),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u6 Z635 6),Z3884,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1336,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2849⟩,⟨⟨(R u1 Z809 1),Z3976,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1492 32),Z2371,Z3231⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3512,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z4083,Z1000,Z1000⟩,Z1727,(R Z2565 u58 58)⟩,⟨⟨(R u107 Z504 107),Z3759,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1186 u56 56),(R u70 Z1951 70),Z2742⟩,⟨⟨(R u70 Z673 70),Z3911,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1371 u123 123),Z2276,(R u120 Z2907 120)⟩,⟨⟨Z854,Z3998,Z854,Z854⟩,(R Z1530 u96 96),Z2398,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3302,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z4003,Z866,Z866⟩,(R u32 Z1536 32),Z2412⟩,⟨⟨(R u71 Z312 71),Z3522,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4089,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1744,Z2577⟩,⟨⟨(R u107 Z513 107),Z3776,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1216,(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨Z682,Z3922,Z682,Z682⟩,Z1404,Z2299,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3339,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z4024,Z897,Z897⟩,Z1572,Z2439⟩,⟨⟨(R u1 Z377 1),Z3572,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z4140,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1831 100),(R Z2616 u59 59)⟩,⟨⟨Z567,Z3825,Z567,Z567⟩,(R u121 Z1257 121),Z2011,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z723 71),Z3941,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1451,Z2332,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨Z188,Z3390,Z188,Z188⟩,⟨Z933,Z4045,Z933,Z933⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2488⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,⟨(R u70 Z1103 70),(R Z4160 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,(R u120 Z2674 120)⟩,⟨⟨Z613,Z3873,Z613,Z613⟩,Z1303,Z2122,(R u120 Z2836 120)⟩,⟨⟨(R Z786 u96 96),Z3963,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1479 u125 125),Z2358,Z3198⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3458,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u28 28),Z4068,(R Z975 u28 28),(R Z975 u28 28)⟩,(R Z1687 u105 105),Z2537⟩,⟨⟨Z468,Z3729,Z468,Z468⟩,(R u71 Z1146 71),(R u6 Z1923 6),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1347 u28 28) u59 59),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2890 120)⟩,⟨⟨(R u65 Z828 65),Z3981,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2378,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4009,Z875,Z875⟩,(R u32 Z1540 32),Z2416⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3547,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z4117,Z1037,Z1037⟩,(R u107 (R u100 Z1774 100) 107),(R Z2588 u122 122)⟩,⟨⟨Z527,Z3784,Z527,Z527⟩,(R u57 Z1226 57),(R u7 Z1977 7),Z2771⟩,⟨⟨(R u7 Z694 7),Z3926,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2304,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3353,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z4029,Z903,Z903⟩,Z1578,Z2464⟩,⟨⟨(R u1 Z386 1),Z3579,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z4145,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1838 100),Z2632⟩,⟨⟨(R Z577 u108 108),Z3837,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1263,(R u100 Z2048 100),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2337,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3413,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,Z4049,Z942,Z942⟩,(R u1 Z1647 1),(R u57 Z2502 57)⟩,⟨⟨Z442,Z3645,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4167,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1886,(R u120 Z2678 120)⟩,⟨⟨Z622,Z3877,Z622,Z622⟩,Z1312,(R u44 Z2130 44),(R u120 Z2840 120)⟩,⟨⟨Z792,Z3967,Z792,Z792⟩,(R u32 Z1484 32),Z2362,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,(R Z4072 u53 53),Z985,Z985⟩,Z1710,Z2548⟩,⟨⟨Z474,Z3737,Z474,Z474⟩,(R u71 Z1153 71),(R u70 Z1938 70),Z2727⟩,⟨⟨(R u6 Z653 6),Z3904,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1351,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2896 120)⟩,⟨⟨(R u65 Z835 65),Z3985,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,Z2382,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4013,Z882,Z882⟩,Z1545,(R u107 Z2421 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3557,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z4122,Z1045,Z1045⟩,(R u107 (R u100 Z1780 100) 107),(R Z2593 u122 122)⟩,⟨⟨Z538,Z3792,Z538,Z538⟩,(R u57 Z1234 57),(R u71 Z1994 71),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z701 7),(R Z3930 u53 53),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R (R Z2323 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z4033,Z916,Z916⟩,(R Z1583 u96 96),Z2471⟩,⟨⟨(R u65 Z402 65),Z3596,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),Z4150,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R u100 Z1849 100) u108 108),(R Z2644 u123 123)⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,Z1277,(R u57 Z2070 57),Z2806⟩,⟨⟨(R u32 Z745 32),Z3949,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1462,Z2343,Z3158⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z949,Z4056,Z949,Z949⟩,(R u1 Z1659 1),(R u121 Z2519 121)⟩,⟨⟨Z451,Z3690,Z451,Z451⟩,(R u7 Z1124 7),Z1895,Z2682⟩,⟨⟨(R Z630 u69 69),Z3881,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1320 u122 122),Z2161,Z2845⟩,⟨⟨(R u1 Z804 1),Z3973,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,Z2367,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3501,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z4079,Z992,Z992⟩,(R u100 Z1722 100),Z2560⟩,⟨⟨(R Z499 u43 43),Z3756,(R Z499 u43 43),(R Z499 u43 43)⟩,Z1163,(R u70 Z1946 70),Z2736⟩,⟨⟨(R u70 Z667 70),Z3908,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1360,(R u44 Z2242 44),(R u120 Z2902 120)⟩,⟨⟨Z847,Z3993,Z847,Z847⟩,Z1526,Z2390,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3331,Z35,Z35⟩,⟨Z892,Z4017,Z892,Z892⟩,Z1550,(R u107 Z2427 107)⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨Z1057,(R Z4135 u53 53),Z1057,Z1057⟩,(R u107 Z1789 107),Z2601⟩,⟨⟨Z556,Z3817,Z556,Z556⟩,(R u121 Z1249 121),(R u71 Z2002 71),Z2785⟩,⟨⟨(R u71 Z714 71),Z3936,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1426 u96 96),(R (R Z2328 u105 105) u125 125),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z4040,Z926,Z926⟩,(R u32 Z1601 32),(R Z2484 u108 108)⟩,⟨⟨(R Z417 u105 105),Z3616,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1097 70),Z4155,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1854,Z2649⟩,⟨⟨(R Z602 u5 5),Z3863,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),(R u57 Z2083 57),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u32 Z758 32),Z3957,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1471,Z2351,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z958,Z4061,Z958,Z958⟩,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨Z459,Z3710,Z459,Z459⟩,(R u7 Z1130 7),Z1905,(R u120 Z2686 120)⟩,⟨⟨(R u6 Z638 6),Z3885,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1343 u28 28),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2850⟩,⟨⟨(R u1 Z811 1),Z3977,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1493 32),Z2372,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3515,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4084,Z1001,Z1001⟩,(R u100 Z1730 100),(R Z2566 u58 58)⟩,⟨⟨Z506,Z3762,Z506,Z506⟩,(R u120 Z1193 120),Z1952,Z2745⟩,⟨⟨(R u70 Z674 70),Z3912,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1372 u123 123),Z2280,(R u120 Z2908 120)⟩,⟨⟨Z856,Z3999,Z856,Z856⟩,(R Z1531 u96 96),(R Z2404 u43 43),(R u120 Z3295 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453779 ok2453779)
