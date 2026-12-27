import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2471393 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 62129655382064) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 16644104312) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 423386199232135190)) (node (node (lf 1302663) (lf 8523595838) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 116560312827956) (lf 128105521225897) (lf 128105521225897)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 47830836371475) (lf 3277083) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 119311039013061) (lf 129757943210180)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (lf 3825639449) (lf 14027448519) (lf 13429734148748914294828))) (node (node (node (lf 1089541) (lf 9445818464107210014928) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 516143) (lf 1117012018962530504)) (node (node (lf 1204243) (lf 141304359002353) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 15704997946) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 8523603999)) (node (node (lf 252219172996694036) (lf 3211569) (lf 252219172996694036) (lf 252219172996694036)) (lf 132503030849709) (lf 1486237360290627659) (lf 128108608413863)) (node (node (lf 6375612447) (lf 13422862408) (lf 6375612447) (lf 6375612447)) (lf 8120639513) (lf 7583965257) (lf 139104396091565))) (node (node (node (lf 1368199) (lf 139654621610198) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 16912621692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139650796044446) (lf 122610379350219)) (node (node (lf 29138736029715) (lf 3326211) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 98530627489893313900199942) (lf 1144036915530088654)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482805) (lf 5436448843) (lf 132506789388489)) (node (node (lf 14966841503) (lf 16644087928) (lf 14966841503) (lf 14966841503)) (lf 279256166205636634) (lf 5839151123) (lf 13503521126143398363182))) (node (node (node (lf 1417361) (lf 8389361724) (lf 1417361) (lf 1417361)) (node (lf 252224121671548936) (lf 139648178307096) (lf 252224121671548936) (lf 252224121671548936)) (lf 5570601027) (lf 51133398294557)) (node (node (lf 117110136283283) (lf 3244303) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 125358956118106) (lf 15906349229) (lf 15906349229)) (lf 1646665) (lf 6913024067)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (lf 101167217803412) (lf 14832738501) (lf 130307900137643)) (node (node (lf 2885984291) (lf 13422878792) (lf 2885984291) (lf 2885984291)) (lf 4094124061) (lf 121510330671253) (lf 140203773485231)))) (node (node (node (node (lf 548899) (lf 132507192074417) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971885) (lf 14967038103)) (node (node (lf 1695903) (lf 17249067247) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 126455917625396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 1135028616763703452)) (node (node (lf 87421443301523) (lf 3309861) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 16913350780) (lf 16040452263) (lf 16040452263)) (lf 119310502109321) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 991289) (lf 14966972619) (lf 139104396091627))) (node (node (node (lf 565253) (lf 9445818464106941382832) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 14630920282) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341855) (lf 1117012018828214424)) (node (node (lf 5570207763) (lf 141304291885304) (lf 5570207763) (lf 5570207763)) (node (lf 129205167055019) (lf 139650460008506) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172895966150788) (lf 69825364451407)) (node (node (lf 119307280507017) (lf 3277117) (lf 119307280507017) (lf 119307280507017)) (lf 1080961229026328720) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 4228112407) (lf 14362386518) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 132505178595529) (lf 9298240007368016167084))) (node (node (node (lf 79790579942186610048679940) (lf 17249018041) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 4228358177) (lf 122060556427466)) (node (node (lf 29139004497941) (lf 3227913) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 131955623329876) (lf 7315234853) (lf 7315234853)) (lf 118210990497987) (lf 6376104017)) (node (node (lf 50031738707987) (lf 3178833) (lf 50031738707987) (lf 50031738707987)) (lf 33538661720085) (lf 6241787981) (lf 128108474212521)) (node (node (lf 2214846489) (lf 17046741118) (lf 2214846489) (lf 2214846489)) (lf 105016045559979) (lf 1744981) (lf 140203907735787))) (node (node (node (lf 1417373) (lf 141304224653501) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (lf 6644359235) (lf 8389369941)) (node (node (lf 117110136348821) (lf 3178773) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (lf 44535120437257) (lf 59930162520133)) (node (node (lf 981886983952629915) (lf 3178861) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228276263) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 14362402902) (lf 3422871587) (lf 3422871587)) (lf 68723570860085) (lf 118761551593620) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597573) (lf 132507057856689) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 11275477032) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913244) (lf 136903762043093)) (node (node (lf 139273) (lf 141304358887615) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 117111478853827) (lf 6376087639)) (node (node (lf 711652314142883974) (lf 3227943) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3288719401) (lf 139654083887216) (lf 3288719401) (lf 3288719401)) (lf 8560262142083443769540) (lf 56631493189671)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 3825639465) (lf 16040845519) (lf 130307900350669))) (node (node (node (lf 1613957) (lf 679987) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 15436226662) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 51133398278171)) (node (node (lf 3422773267) (lf 3162371) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 125357748158536) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56629748359235) (lf 105785658223678075989245982)) (node (node (lf 119309428007061) (lf 3195205) (lf 119309428007061) (lf 119309428007061)) (lf 3959857203) (lf 129206509461699) (lf 128108608659625)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 136351858360472) (lf 1080978823360086160) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 141303956185305) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 117657945423896) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 34088887451696) (lf 122060489179290)) (node (node (lf 83417800140907063963435012) (lf 3178765) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 119861129461846) (lf 11611234469) (lf 11611234469)) (lf 127008023060679) (lf 6308986960)) (node (node (lf 87421711769747) (lf 3195219) (lf 87421711769747) (lf 87421711769747)) (lf 270245118056103956) (lf 7315628109) (lf 136904835670185)) (node (node (lf 270365) (lf 10201653272) (lf 270365) (lf 270365)) (lf 104466222637226) (lf 51132995510293) (lf 132507192058063))) (node (node (node (lf 253959) (lf 140754468831420) (lf 253959) (lf 253959)) (node (lf 101716168335497) (lf 126455112319016) (lf 101716168335497) (lf 101716168335497)) (lf 13624713411) (lf 68725718556749)) (node (node (lf 7822230220957885309060) (lf 3326229) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 15705342052) (lf 7449468971) (lf 7449468971)) (lf 43985364615176) (lf 59380406698052)) (node (node (lf 1946378261) (lf 3342701) (lf 1946378261) (lf 1946378261)) (lf 34088618967078) (lf 7449747535) (lf 68727060930661)) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (lf 4094074909) (lf 52232641470535) (lf 62129856946257)))) (node (node (node (node (lf 1335443) (lf 141303419314385) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 516155) (lf 136903762026697)) (node (node (lf 1187977) (lf 17114587327) (lf 1187977) (lf 1187977)) (node (lf 96218878664867) (lf 117660227125306) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 6376054863)) (node (node (lf 1253401) (lf 3244331) (lf 1253401) (lf 1253401)) (lf 7583703085) (lf 8560262142083443769480) (lf 56631426072614)) (node (node (lf 1302559) (lf 12080685108) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 7583965263) (lf 139104396091621))) (node (node (node (lf 319495) (lf 2040023) (lf 319495) (lf 319495)) (node (lf 3154436131) (lf 16107315312) (lf 3154436131) (lf 3154436131)) (lf 140200551866543) (lf 423388948615282714)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 136352864600136) (lf 3288703019) (lf 3288703019)) (lf 47834057990211) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 3211591) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 417827) (lf 1053955576194228418) (lf 136904835915977)) (node (node (lf 12819095707) (lf 1917061) (lf 12819095707) (lf 12819095707)) (lf 33539064487963) (lf 5704933443) (lf 69826572574799))) (node (node (node (lf 630813) (lf 2072701) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 15704719384) (lf 22542605918217) (lf 22542605918217)) (lf 32989107322912) (lf 8389369947)) (node (node (lf 99516071190675) (lf 3293453) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 131955757547606) (lf 12685025453) (lf 12685025453)) (lf 8486430125394151096454) (lf 6174670880)) (node (node (lf 120407060603027) (lf 3342685) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 15906480331) (lf 9150634525732254580904)) (node (node (lf 88521290481808) (lf 12080701492) (lf 88521290481808) (lf 88521290481808)) (lf 104466155389082) (lf 50583239688212) (lf 140203773485287))) (node (node (node (lf 9961593105864873607174) (lf 2089087) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 138549740404776) (lf 97318121808009) (lf 97318121808009)) (lf 46734143692867) (lf 139103053766869)) (node (node (lf 2080579607) (lf 3277079) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 4093911069) (lf 3309935) (lf 4093911069) (lf 4093911069)) (lf 34088216215574) (lf 6375989319) (lf 68727060930605)) (node (node (lf 1351717) (lf 1917063) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 51682885648454) (lf 62129789829200))))) (node (node (node (node (node (lf 286727) (lf 132507192107241) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 16912449543) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 122610110881991)) (node (node (lf 1433735) (lf 69826371108926) (lf 1433735) (lf 1433735)) (node (lf 128105521160329) (lf 117659824472116) (lf 128105521160329) (lf 128105521160329)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 5838659603) (lf 3178789) (lf 5838659603) (lf 5838659603)) (node (lf 12819226795) (lf 139653412798566) (lf 12819226795) (lf 12819226795)) (lf 128107132035269) (lf 129757943210148)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 14966989007) (lf 13429788193594314162220))) (node (node (node (lf 73733) (lf 9445818464107210014896) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 516127) (lf 977398781112287384)) (node (node (lf 1543675923) (lf 141304358969585) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (lf 7822338331541218279556) (lf 52232909938767)) (node (node (lf 252219172996694024) (lf 3244337) (lf 252219172996694024) (lf 252219172996694024)) (lf 132503030849705) (lf 113813212455107) (lf 16040911047)) (node (node (lf 2080595991) (lf 14227767301) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 101553901283135817486237712) (lf 139104127590605))) (node (node (node (lf 1630343) (lf 2039929) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 17046683665) (lf 96218610196643) (lf 96218610196643)) (lf 139650795946142) (lf 122610379350171)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 125358553464916) (lf 4094042157) (lf 4094042157)) (lf 98531217785703672605851654) (lf 1004422578034032798)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (lf 33538661834789) (lf 5167996997) (lf 132506789388457)) (node (node (lf 8191210140627843104918) (lf 16912449541) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205571098) (lf 6107586627) (lf 13503584177088541343790))) (node (node (node (lf 1679505) (lf 68726725247036) (lf 1679505) (lf 1679505)) (node (lf 252227970163589128) (lf 98967321215016) (lf 252227970163589128) (lf 252227970163589128)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 99516339658901) (lf 3260687) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 126458467762266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 6913024035)) (node (node (lf 120409073868947) (lf 3342687) (lf 120409073868947) (lf 120409073868947)) (lf 103366241058964) (lf 15906480325) (lf 131407411765419)) (node (node (lf 3422855203) (lf 14227767303) (lf 3422855203) (lf 3422855203)) (lf 8389107771) (lf 120960776315076) (lf 9372026984762366017742)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 10200743953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971869) (lf 14430036119)) (node (node (lf 1695919) (lf 17249067231) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 15704948788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926090784102505085681668) (lf 1135028616763637916)) (node (node (lf 118207768879251) (lf 3326245) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 17047568510) (lf 16040583343) (lf 16040583343)) (lf 128106595131529) (lf 1892455)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 3825541145) (lf 16040714443) (lf 132507057873101))) (node (node (node (lf 1122437) (lf 9445818463007429755056) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 15301640209) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341807) (lf 1794139)) (node (node (lf 1812127763) (lf 141304291885296) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 116561655005256) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172896167501956) (lf 69825364451359)) (node (node (lf 119309428007063) (lf 3309885) (lf 119309428007063) (lf 119309428007063)) (lf 1080961229026295952) (lf 129206375243971) (lf 132506789404901)) (node (node (lf 6375596055) (lf 14630469637) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 132505178579145) (lf 8855504637150434525356))) (node (node (node (lf 79791760533807327459983364) (lf 16712016089) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783718705347707014) (lf 102264782405656) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228259873) (lf 122060556427418)) (node (node (lf 46731190542357) (lf 3260681) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 136353669906516) (lf 7315365933) (lf 7315365933)) (lf 127007083520195) (lf 6376103969)) (node (node (lf 10404224882845128286226) (lf 3211601) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524986916) (lf 7315529805) (lf 136905372803273)) (node (node (lf 270367) (lf 1187847) (lf 270367) (lf 270367)) (lf 105016045559963) (lf 51132995625029) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 141304224522429) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (lf 6644392003) (lf 6241820701)) (node (node (lf 6641530511650192507012) (lf 3195157) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 43985364631620) (lf 59930162520101)) (node (node (lf 981886983818403986) (lf 3195245) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228276247) (lf 5436465227) (lf 129758144315562)) (node (node (lf 6644097059) (lf 14630469639) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 120960574849172) (lf 9372026984762097385646)))) (node (node (node (node (lf 1204359) (lf 141303419347153) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 12080021521) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 119311441764505)) (node (node (lf 270353) (lf 141304358756543) (lf 270353) (lf 270353)) (node (lf 25841543503907) (lf 139650057355316) (lf 25841543503907) (lf 25841543503907)) (lf 125907571876035) (lf 6376087631)) (node (node (lf 963853893275631750) (lf 3309863) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7583703087) (lf 138555109113976) (lf 7583703087) (lf 7583703087)) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 3825639449) (lf 8781650092566125297862) (lf 130307900350637))) (node (node (node (lf 1105927) (lf 6577340466) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 1916945) (lf 3154452519) (lf 3154452519)) (lf 69823216705567) (lf 52232909905947)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 126457259802696) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47834058006599) (lf 122610245099727)) (node (node (lf 101715631349897) (lf 3227973) (lf 101715631349897) (lf 101715631349897)) (lf 3557187619) (lf 129207314800843) (lf 136905372803303)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 1080978823225868432) (lf 69826572574823))) (node (node (node (lf 7379382255801213173892) (lf 141303956185273) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583015338118) (lf 119856968712216) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 34088887451680) (lf 1810525)) (node (node (lf 83418980732527781374738436) (lf 3195149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 125358687682646) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 6308986912)) (node (node (lf 102815008792731) (lf 3277139) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524872212) (lf 14027432139) (lf 9150666052579048063176)) (node (node (lf 270361) (lf 11274616839) (lf 270361) (lf 270361)) (lf 104466222637210) (lf 50583239802948) (lf 132507192058031))) (node (node (node (lf 385055) (lf 140754468700348) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 15704850472) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 68725718556701)) (node (node (lf 1237015) (lf 3162391) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 131956697071716) (lf 4228243495) (lf 4228243495)) (lf 114912455614661) (lf 59380406698020)) (node (node (lf 4093878299) (lf 3162479) (lf 4093878299) (lf 4093878299)) (lf 34088618967062) (lf 5302214727) (lf 62129722662989)) (node (node (lf 11476967587) (lf 15435874311) (lf 11476967587) (lf 11476967587)) (lf 8389107765) (lf 52232641470487) (lf 62129856946225)))) (node (node (node (node (lf 1597587) (lf 141303419314353) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 13422362641) (lf 99517413531813) (lf 99517413531813)) (lf 4228341807) (lf 119311307448473)) (node (node (lf 1319057) (lf 140203773386943) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 8523604055)) (node (node (lf 18143619768341) (lf 3260715) (lf 18143619768341) (lf 18143619768341)) (lf 7583703081) (lf 8560262142083443753096) (lf 60480052314150)) (node (node (lf 2214846491) (lf 12482723845) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 5436448841) (lf 132507057823949))) (node (node (node (lf 581639) (lf 2089191) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 16643981329) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 423388948615217178)) (node (node (lf 10403111059) (lf 3260675) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 138551887888456) (lf 3020251173) (lf 3020251173)) (lf 56630151012419) (lf 140202699612319)) (node (node (lf 7969822190145161576596) (lf 3227975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 417811) (lf 1053962173398221003) (lf 136904835915945)) (node (node (lf 14966579355) (lf 16107044869) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 5704933395) (lf 69826572574767))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 26940786663433) (lf 131951596797976) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 6241869853)) (node (node (lf 117108257235091) (lf 3326221) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 136353804124246) (lf 15906250925) (lf 15906250925)) (lf 8486466154191170060422) (lf 6913040483)) (node (node (lf 120409073885339) (lf 3162463) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 14027432133) (lf 9150666052579047833768)) (node (node (lf 88521156264080) (lf 12482723847) (lf 88521156264080) (lf 88521156264080)) (lf 1548349) (lf 121510599237829) (lf 131407411994831))) (node (node (node (lf 1302673) (lf 69826438225983) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 139649252048936) (lf 128104984289445) (lf 128104984289445)) (lf 55530236715075) (lf 121510733455517)) (node (node (lf 47830836387863) (lf 3162395) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 15705358438) (lf 11879702695) (lf 11879702695)) (lf 119311039013063) (lf 130307766132901)) (node (node (lf 6241394717) (lf 3342703) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 7449731143) (lf 68726792429645)) (node (node (lf 29139809902627) (lf 16107044871) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 51682885648406) (lf 62129789829168))))) (node (node (node (node (node (lf 286739) (lf 141303419363565) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 16912539772) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 14967054551)) (node (node (lf 1695879) (lf 69826371108926) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 1135028616763703500)) (node (node (lf 5838725143) (lf 3195173) (lf 5838725143) (lf 5838725143)) (node (lf 16040452267) (lf 16108044400) (lf 16040452267) (lf 16040452267)) (lf 114912455598217) (lf 127558718357668)) (node (node (lf 10537361557) (lf 1089543) (lf 10537361557) (lf 10537361557)) (lf 466985) (lf 16040730831) (lf 13429788191944442740780))) (node (node (node (lf 172037) (lf 8892402629997261095088) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 14362484822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1040447) (lf 1117012018962530456)) (node (node (lf 1812111379) (lf 141304224751857) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 136351925076026) (lf 102816082649251) (lf 102816082649251)) (lf 8412634141899923931268) (lf 69825364451415)) (node (node (lf 252219172996677640) (lf 3309873) (lf 252219172996677640) (lf 252219172996677640)) (lf 132503030833321) (lf 120410416455883) (lf 16040911015)) (node (node (lf 4228112411) (lf 14228168788) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 114912858317001) (lf 139104127590573))) (node (node (node (lf 1122313) (lf 17249018089) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 17046839422) (lf 127004935774371) (lf 127004935774371)) (lf 1144019321196232862) (lf 121510733373595)) (node (node (lf 46731190509587) (lf 3178761) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 126458065109076) (lf 7315267629) (lf 7315267629)) (lf 98531217821735768159698950) (lf 1144036915530088606)) (node (node (lf 50031738724379) (lf 3260747) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834773) (lf 7315497035) (lf 136904835899593)) (node (node (lf 1318945) (lf 16912523388) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 6107586579) (lf 13503584176538181550126))) (node (node (node (lf 1286277) (lf 68726725247036) (lf 1286277) (lf 1286277)) (node (lf 252227970163572744) (lf 102265856147496) (lf 252227970163572744) (lf 252227970163572744)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 117108525703317) (lf 3293455) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 15705260122) (lf 1433647) (lf 1433647)) (lf 40136939708425) (lf 13060754226330580041762)) (node (node (lf 837756402579759250) (lf 3195235) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 15906611405) (lf 130857723322570)) (node (node (lf 6644080675) (lf 14228185172) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 990910679573102740) (lf 9372026984762366017710)))) (node (node (node (node (lf 1204357) (lf 141303419347177) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 10201735192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 851282596235411612) (lf 999917878962077846)) (node (node (lf 927837191354318982) (lf 17249067199) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 131953475846196) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681079912863791333380) (lf 1135028616360984732)) (node (node (lf 118208171548823) (lf 3162407) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668971721) (lf 61029808365639)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 8120639529) (lf 14966972615) (lf 132507057873069))) (node (node (node (lf 1220741) (lf 811091) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 15302008932) (lf 1368103) (lf 1368103)) (lf 4228341791) (lf 52233044189259)) (node (node (lf 3422740499) (lf 141304291852528) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 117661166649416) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 69825364418639)) (node (node (lf 101715094446217) (lf 3350935) (lf 101715094446217) (lf 101715094446217)) (lf 1080961228892078224) (lf 129207314784459) (lf 136904835916005)) (node (node (lf 6375858207) (lf 14630821978) (lf 6375858207) (lf 6375858207)) (lf 136351858458792) (lf 941365585509941392) (lf 9298240007368015970476))) (node (node (node (lf 79791760605864921497911300) (lf 16712016057) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 109961363914776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4094107697) (lf 999920078253801626)) (node (node (lf 46732801155093) (lf 3293449) (lf 46732801155093) (lf 46732801155093)) (node (lf 3984766962290204688420) (lf 138552693194836) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 118211393167559) (lf 6376005665)) (node (node (lf 10404368998033204142098) (lf 3260753) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524986900) (lf 6241755205) (lf 136905372803241)) (node (node (lf 2214830105) (lf 1105937) (lf 2214830105) (lf 2214830105)) (lf 103916399583387) (lf 51132995624981) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 139104127525053) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 119858042454056) (lf 101716705222823) (lf 101716705222823)) (lf 3615931174303144902723) (lf 8389369933)) (node (node (lf 7822122132367603810436) (lf 3227925) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (lf 40136872591368) (lf 55531981545509)) (node (node (lf 1286173) (lf 3244397) (lf 1286173) (lf 1286173)) (lf 3422871575) (lf 5436465223) (lf 130857655943338)) (node (node (lf 6644129827) (lf 14630838362) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 990910679573102740) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335431) (lf 141303419347121) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 12080783412) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 136903762043081)) (node (node (lf 401425) (lf 17114718431) (lf 401425) (lf 401425)) (node (lf 1342097980676988962) (lf 109963645616186) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117111747289283) (lf 8523604059)) (node (node (lf 963857191877664902) (lf 3162411) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3288703017) (lf 139654620758136) (lf 3288703017) (lf 3288703017)) (lf 8560226109437932765320) (lf 60480052543558)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 8120639541) (lf 1712209) (lf 139104127639757))) (node (node (node (lf 73735) (lf 2089209) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 1917073) (lf 56628003282983) (lf 56628003282983)) (lf 8523341871) (lf 423388948615282762)) (node (node (lf 3025491222364862709779) (lf 3195139) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944579064422562) (lf 15705112648) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630151028807) (lf 140202699612375)) (node (node (lf 119309428007049) (lf 3342661) (lf 119309428007049) (lf 119309428007049)) (lf 3557187603) (lf 129207314768067) (lf 132506789404873)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 34638710399027) (lf 5839167571) (lf 62129856897103))) (node (node (node (lf 7379454313395251101828) (lf 141303956054201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 34088887386144) (lf 6241869909)) (node (node (lf 83418980840616371454885892) (lf 3244301) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218155) (lf 126458199326806) (lf 15906218155) (lf 15906218155)) (lf 127007486173379) (lf 51683221176352)) (node (node (lf 120407194837147) (lf 3342675) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 13758980293) (lf 9150666052579048063144)) (node (node (lf 725166411895472272) (lf 11275395112) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 50583239802900) (lf 140203907735759))) (node (node (node (lf 647199) (lf 139104060407996) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 131952670539816) (lf 128104447402121) (lf 128104447402121)) (lf 111063963566275) (lf 105181121517887267174711324)) (node (node (lf 1677910035) (lf 3211543) (lf 1677910035) (lf 1677910035)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 119310502125765) (lf 55531914428452)) (node (node (lf 6241361947) (lf 3244399) (lf 6241361947) (lf 6241361947)) (lf 30789681332246) (lf 6375989323) (lf 62129722662957)) (node (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (lf 8389107757) (lf 47834326425623) (lf 62129856716849)))) (node (node (node (node (lf 1597603) (lf 132506789224625) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 4228341791) (lf 136903762026649)) (node (node (lf 1450129) (lf 1153061708313116862) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 125356808634426) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 6376054815)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (lf 91882494582086001678942224) (lf 1663051) (lf 16040927463)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 3825541145) (lf 62127843418185) (lf 132507057823917))) (node (node (node (lf 1122439) (lf 2089175) (lf 1122439) (lf 1122439)) (node (lf 6912532515) (lf 16644186232) (lf 6912532515) (lf 6912532515)) (lf 105015844126878) (lf 414381199000682522)) (node (node (lf 84672462880915) (lf 3285391) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009387) (lf 139651399532616) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 7969822186296669536392) (lf 3342663) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840803) (lf 1053962173263995074) (lf 128108608430249)) (node (node (lf 12819095703) (lf 16107217008) (lf 12819095703) (lf 12819095703)) (lf 2287666513556575436826) (lf 6107619411) (lf 69826438291535))) (node (node (node (lf 9887797121271134814212) (lf 8389492828) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 136349643374616) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 51133398294605)) (node (node (lf 99516339626131) (lf 3162383) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 138552827412566) (lf 12684992677) (lf 12684992677)) (lf 8486466157489772093574) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3211615) (lf 102815008776339) (lf 102815008776339)) (lf 103366442524836) (lf 14832771277) (lf 9150666052578913616040)) (node (node (lf 1335331) (lf 12483354682) (lf 1335331) (lf 1335331)) (lf 4094124085) (lf 121510599237781) (lf 131407411994799))) (node (node (node (lf 1433745) (lf 8523726942) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 102266661453876) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 139103053766861)) (node (node (lf 5838675991) (lf 3195163) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 466997) (lf 7449862223) (lf 68726792429613)) (node (node (lf 55528088969251) (lf 16107233392) (lf 55528088969251) (lf 55528088969251)) (lf 95509714816837451367415836) (lf 47834259308566) (lf 508967238280806448))))) (node (node (node (node (node (lf 548883) (lf 141303419363561) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 14564384967)) (node (node (lf 1433759) (lf 69826371108926) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 125356405981236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042054213) (lf 995415378645057692)) (node (node (lf 84023517438318590189256710) (lf 3227941) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 16644915320) (lf 12819226791) (lf 12819226791)) (lf 128107668906181) (lf 129757741613220)) (node (node (lf 12684861595) (lf 1106053) (lf 12684861595) (lf 12684861595)) (lf 466969) (lf 13893198023) (lf 132507057873125))) (node (node (node (lf 303109) (lf 9445818464107209818288) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 14630469649) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341871) (lf 1117012018962432152)) (node (node (lf 3422724115) (lf 1157564759124410608) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 138550948364346) (lf 129204361715875) (lf 129204361715875)) (lf 8412670170696942895236) (lf 52232909938719)) (node (node (lf 101715094462601) (lf 3178813) (lf 101715094462601) (lf 101715094462601)) (lf 797232803100295312) (lf 129206509478091) (lf 15503777959)) (node (node (lf 6375596059) (lf 14362001413) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 132505178595533) (lf 9298240007368016167116))) (node (node (node (lf 40134926082057) (lf 17249018073) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 92369177608216) (lf 127005338443943) (lf 127005338443943)) (lf 4228358193) (lf 122610245001371)) (node (node (lf 46732801122323) (lf 3211529) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 15705210964) (lf 4094009381) (lf 4094009381)) (lf 113812943986883) (lf 1144036915261587614)) (node (node (lf 50031738740763) (lf 3342667) (lf 50031738740763) (lf 50031738740763)) (lf 29140480991253) (lf 5436448837) (lf 136904835899561)) (node (node (lf 2214846489) (lf 17046683653) (lf 2214846489) (lf 2214846489)) (lf 279255615845777434) (lf 102157552558725185994768402) (lf 132507192090855))) (node (node (node (lf 1417349) (lf 141304224653533) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 109962437656616) (lf 101716168335525) (lf 101716168335525)) (lf 5570617411) (lf 6241820749)) (node (node (lf 117110136316053) (lf 3326223) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 131956025983066) (lf 3288719403) (lf 3288719403)) (lf 44535120453641) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3309923) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228325399) (lf 8707854109071898132676) (lf 130857723322538)) (node (node (lf 2886000675) (lf 14362001415) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 120960776315028) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335429) (lf 132507057856721) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 11274616849) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913260) (lf 119311441764553)) (node (node (lf 1187857) (lf 141304358887647) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 136351522422836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 1826911)) (node (node (lf 118208171532435) (lf 3211559) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 119311039013001) (lf 61029808365607)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 8120639513) (lf 16040714439) (lf 139104127639781))) (node (node (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 15435874321) (lf 2751782947) (lf 2751782947)) (lf 8523341883) (lf 51133398278219)) (node (node (lf 5570224147) (lf 141304157634800) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 119860189937736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 119307280490633) (lf 3178821) (lf 119307280490633) (lf 119307280490633)) (lf 434227) (lf 120410416439491) (lf 128108608659657)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 136351858458776) (lf 1080978823360118928) (lf 9298240007367613317292))) (node (node (node (lf 110512261243017) (lf 16711884985) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035920284480454790) (lf 116558433779736) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4094042145) (lf 120960977551514)) (node (node (lf 46732801187861) (lf 3326217) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 139652204838996) (lf 11879686315) (lf 11879686315)) (lf 127007486189767) (lf 6241787937)) (node (node (lf 10404369013426501156891) (lf 3342673) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 252230719546621972) (lf 7315497029) (lf 132506789159081)) (node (node (lf 2214830105) (lf 1187975) (lf 2214830105) (lf 2214830105)) (lf 105015911211163) (lf 46734814781461) (lf 140203907735783))) (node (node (node (lf 918828892453732484) (lf 140754468831452) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 125355600674856) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 8389369885)) (node (node (lf 7822230220957683957892) (lf 3277077) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 126459138850916) (lf 4228243499) (lf 4228243499)) (lf 43985364631560) (lf 59930162274341)) (node (node (lf 2214830107) (lf 3309933) (lf 2214830107) (lf 2214830107)) (lf 4228177943) (lf 6376005711) (lf 1941613)) (node (node (lf 3615787041520735256611) (lf 15301640199) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4094074925) (lf 1761367) (lf 1974385)))) (node (node (node (node (lf 1597575) (lf 132507057660081) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 119311441666201)) (node (node (lf 663569) (lf 17114718399) (lf 663569) (lf 663569)) (node (lf 1342104577880981547) (lf 116560715481146) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125907840311491) (lf 6376087583)) (node (node (lf 963857191810515078) (lf 3195179) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62125695672361) (lf 139654889193596) (lf 62125695672361) (lf 62125695672361)) (lf 8560262138234951729288) (lf 60480052543526)) (node (node (lf 8117414157133615939732) (lf 12080021509) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 5436465225) (lf 139104127639725))) (node (node (node (lf 188423) (lf 2040039) (lf 188423) (lf 188423)) (node (lf 6912548903) (lf 16107044881) (lf 6912548903) (lf 6912548903)) (lf 8523341855) (lf 3468402267056396386330)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 131954818023496) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3162439) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 483379) (lf 981897982156300482) (lf 132506789404841)) (node (node (lf 10671579287) (lf 1916933) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 6107603027) (lf 62129856897071))) (node (node (node (lf 368669) (lf 1153058409375531192) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 126454038577176) (lf 26940786663461) (lf 26940786663461)) (lf 34088618950688) (lf 6241869901)) (node (node (lf 86321931657363) (lf 3260685) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 15705227350) (lf 11879686309) (lf 11879686309)) (lf 7896134315035445444742) (lf 6308888608)) (node (node (lf 102814874558611) (lf 3277149) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 14832738507) (lf 8855486620552901755048)) (node (node (lf 88521290514576) (lf 12080021511) (lf 88521290514576) (lf 88521290514576)) (lf 103366643761306) (lf 46734747664404) (lf 140203907735727))) (node (node (node (lf 647215) (lf 1153060608667254972) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 121510733455565)) (node (node (lf 47830433718291) (lf 3227927) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 128106595147973) (lf 59380406452260)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (lf 34088618868758) (lf 7449731147) (lf 68727060930637)) (node (node (lf 93469629776035) (lf 1916935) (lf 93469629776035) (lf 93469629776035)) (lf 8389107741) (lf 52232641372183) (lf 62129722499121)))) (node (node (node (node (lf 873787397950718084) (lf 141303419117745) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 8523341883) (lf 136903761928345)) (node (node (lf 1712273) (lf 141304359002361) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 125908377215173) (lf 8523604047)) (node (node (lf 18143619751945) (lf 3178801) (lf 18143619751945) (lf 18143619751945)) (lf 97318524526761) (lf 1486230763086635074) (lf 15638257831)) (node (node (lf 4228128799) (lf 13422362629) (lf 4228128799) (lf 4228128799)) (lf 8120639529) (lf 7583965261) (lf 139104396091597))) (node (node (node (lf 1237127) (lf 1892567) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 16912449553) (lf 6912598055) (lf 6912598055)) (lf 139650796044462) (lf 423388398255423514)) (node (node (lf 1220629) (lf 3293443) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 117661971955796) (lf 7315234859) (lf 7315234859)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 7969822190145161576584) (lf 3162443) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840787) (lf 1679437) (lf 136905372803301)) (node (node (lf 14966579351) (lf 16643981317) (lf 14966579351) (lf 14966579351)) (lf 279256166205636650) (lf 5839151171) (lf 69826438291503))) (node (node (node (lf 1286289) (lf 8389492796) (lf 1286289) (lf 1286289)) (node (lf 252227970163589156) (lf 138548666662936) (lf 252227970163589156) (lf 252227970163589156)) (lf 5033730115) (lf 68725718605909)) (node (node (lf 117108525670547) (lf 3211535) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 139652339056726) (lf 15906218149) (lf 15906218149)) (lf 8486466157489704943750) (lf 6778806307)) (node (node (lf 120407194820755) (lf 3277151) (lf 120407194820755) (lf 120407194820755)) (lf 103366442524820) (lf 15906513101) (lf 131407546245323)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 4094124077) (lf 119311307415701) (lf 140203773485263))) (node (node (node (lf 1695889) (lf 8523726910) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 109963242962996) (lf 101716705222793) (lf 101716705222793)) (lf 55530505150531) (lf 139103053766813)) (node (node (lf 2080563219) (lf 3244315) (lf 2080563219) (lf 2080563219)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 119310502125705) (lf 130307497435301)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 3825639465) (lf 14027448523) (lf 13429788193594314358828)) (node (node (lf 55528357404707) (lf 16643981319) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665325) (lf 51682885550102) (lf 62129789599792))))))
set_option maxRecDepth 524288 in
private def p2471393 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e243f64ce38eca28d25bdc78914692dc6031805f0d1922de03f807b0d8e288451285b50d1e194c03f807b139e26343618ce30c82190c41a883b0c4a28c445b8b7b0bf6333c07980bf16e202f40ee801e96e30d0408c85b5139626242fd85f90ba6333c051845d001622c445988e901a205dc36948b7947a16d434786531396262404789cf131a28541c1832f16f617ec2fc85d3199e03cc051810508ba12fc05f8b29017a0dc400f81dd001622d445b88df16e12dee2da8b7b0bf133de25685f899eb04c409580bc99e716d46384cf199b628d2671ca21144a338c2da868f0ca633c45af8a0c99e3026c04c813919df02fc6674ced882e2202675c3db10c133a611b831b04c5339e0e986d299c728843478ce299cb20dc5184ce381e62894670c5b50bf5337e2da8b5e99bb0cbc1a64cdb813e02743e48789104d336618d87fa99af0f6c1a54cd58b6a174a669c7b10e2933461ed8874999f16d42ea4ccd83921b5a665c5390ca1332620f8bc2998f22844384cc5914221ba661c69b10f933060e981209773121c5dc4cbf866e0dca65ec5a1100132ee25b87189973194c2f54cb786e2095c2284cb5890a1bc2659c47b095e13b2658c5bf168932be07e8cad88320dca655c0e706c132a623b85ea994f1dbc43a4ca5846e1c62651c5d7194319ac64fc5b90b762cfa64ec1cd0192048264dc00b121e32664c088b4992f074c22c4b59916e12045ac4c9583a22d2e5a58078992703f42fe4c91858e0b0422c4c8f8b421fe2646c32f06e5322e0e5842308ad32261d3828e990f03241a64bd9819a2f62642c1d30dad320e1ee8452990317741b14c7f872a31f619883dd069531ee347864a98f3234402e4c778512284263ac5b518dd31ce19a8b4591662d12638c4b70bf131be06685d498db0fcc4304c6b819a0d32634c4870de1319e03c87c111ca25844bc4883883e220a49fc97f127d104623885550951103e2088069081d319643988710d062fda631c55f0ab61c02630cb7f0a6d317e2b084a298bb15842544c5b808e049262ccadf0c222b3a5a9c67f16a5315e11b826098ab1a3c6104c5384860a2a628c76f0e01313e34886d2989b10bc5f34c4b85da115a624c2dd00dd311e212887e988b268c621cbdf134d2e4e5c989bf107220d44d389c706ce2f9a3fec76f0ff92e4e4df8b93178e265a620c69b184130c61f98bb4984310944404b93984230c44c783a918822e4c6014c418c3a300a5c9c9890042039c5c9835f187f0b741b04c3d8e661cfc6114c3b843e1d0c3814c39896e1c5261bc21f0e8630d63c3870297f315bc5fc495b92fe256a619c02900462ee25e6c029004a2f32618cc31137e0e3c473c02500463062461c0791186239a618c0fd184130be22b8c2d8fea1b5a615c3e9078130a62d086d6984f16f43488638984b058c3284c2393662edc4d74c219072269a60fc8310bad307636784f0983711bc26c4c1983a6049260bc40310e930560b183d898271e6c0374c118f0e2092607c7bd10f9303624f870097ef1e7c5fb4c0b8f66302636d8714980f12dc602c6db0e31300e5ef89a298031b6c3d9871697ff0c1c0464bfd895a1c525fdc69f0dae2fe62b8887c97ef1e840374bf5893e1c125f9c49b0bc523ee4bf88fa97e307042214bef910215f443f4bed87b621ca5f5c079029a237c47ec98111f92fa63b88b8c97cf1a6c4404be58bf215ec43e4be388060f4a5f0c35b0e0d2f7e014802517b12f7610f87490e052f6e250806e97b316d42eb4bd787c621825eac6b317a714cc3284bd1892a178a5e7c7a500dd2f3633485d897971a3c43e491b8052009448d4bc98d1e22025e3c027004a2f16197834e97871a544404bc187ba0efa5dfc5350ca12ef63d9887e976f1b6c5db4bbb8ee226ba5dcc5a109e12ede01480270de922f645e814c976b19644304bb3896a1c525d8c6db0de92ebe4598915052924464be8910975b0cc45d5c027004a0d3a5d4c49f0a352e9e3dc887e974b1e3c4384ba3897e17e45d0c57d0e292e7e4708b9d92fa24ea5cdc0791736237a351c5bd0d4612fc2fc4b9b916e245c14a4b998ca618d248dc5b70bad22f648088bd12360a525cbc33107d20d2a5cac32f06fe0d3a5c9c5e70bd20d7c0ca8b918ac201ba5c7c4870de92e3636d86f296ff155c5bf4b8b8e0a1c0c2b1879d00dd2e2638287030ac6128a5c2c58f17092e1e155876c970b0c2c0464b838ab20b540374b818ab2193a5bfc55910dd2df614d83d496f7174c256847708e92de6082810316512dde46e807896eb02fc2ea4b7383f21c1a5b8c42100f12dbe05f834e96db06541e94b6b87a62da60e0864a96cf058c3254b6581fa0dca5b1c4870ba52d8611b837096bf03f42fd4b5d8aca1d925adc88910e12d6645a800a96af031c2ea4b558e0e1c043a38222967b002c1048b3c96a719f40374b51880e2ce25a7c7670eda0b842ac806e969b0c1c0fb4b4b91be2d2602e8b47916e234a5a2c8b100152d0e29a876a9683033c59fc00b167b0174458897f11a12cee46e897f12912ce63cb879500dd2cde2998b358d721922599c42f10fd2cc63b88b2f87e6217a596c4c7165714bc23a4b29847a08fc593c00b00f222d44c088de964b237c03c4b2388e21d92590c0e10bd12c7e1088360963b039c2f44b1b843e1c1258cc02d017206140b2807b00dd) (ReplayFast.packedGroup 6 0x27c23b85150baa0a4c52284bd097e1b6c3858a390eaa35442fd869d11be1c5c6eb88b31396023c4c483a5142a031c59448b3845a1b6c4e5809d0132023c4c4828503f21bcc3ba805d116623426ebc9cb011e26240628b2891bf272c04789890f6e01e446f898111a6375c36c87f10fea2e346ec805d02fa0e2422c4dd9871232426ebc08f13121b340e8805d1b531dd418c88009aa302fc5bd84bd097e22dc4e5809b0132023c4c4865301e617dc05181370da60dec1d281cb142a0cbc594871706e21ec420b84191aa22272149ca2d097a12fc08c86db1396023c4c4869b0bf61b4436980a3039607441498a390f662de438b429389c21b6c4e5808f13121fbc3a785a3142225244a5897f130222c446e88d311d6002c03c805d01a208c41008333052607ba6d0c331069535565168a210db616d44e5808f1312174c23b84811aaa35665d18d5896e320d45b84cf9890e13aa678c7750de52dc641b8a3116e228e452287b319862dea5b8cb71114a33c44708b710cf228844528b7b106e28c45228cf90d361d2c6798a1c96e32dc45bd86531b4218745068835148a1a6c6734da19a26368451c865316f620dc5b88da90e7e027c04e8dbb104a37563d88cc29b5329042f78a2d14621b6c6d48a1d096e375438a4da98e9636a26eac7b1013e02746ea8d25104937563d8809f013a349442288269ba71dbc6e8c31b1001373623b86f09aab027c04c84ad096e35526e2c6db1aa536863298b7b106e28c45208b711b9a371442e87711b4228b26e2cdc510ba1dc451687450e8e287450884b7046e1c6a6e2c85d0ede1dc46e24dcf87b6218a6e6c7b31a2536ee3c38a349823027c04e87c7182136b630c8dac96f728945bd8d069a5320c42ea4b7b944a2dec41e8a45148236ec51c86531a52027c04e885d0ede372e4138dc98f62311a6e3c1790da534a641e8d2896f7289441e8a451b7628e4470807d00f619e4510883f14620e242218425146a1e245bd886b1b8e0dcc43f832f066e1ec450a8a190eca19145f14dc791c2272c047898910fe1ec43de87650ece191414883d314320cdc1e3888106e2069c055870f165216e44194b7b948a10945228b7b10fd37163808a2c9b87006c05d8cca9b8303cc6464dbf8f621d9a6dec4870bb136ee41e8a45107e28c46d5c7b3188d35ce20b887e9aa3354450c4d698b422dde0e986d891c3017c03186871ad228a404f809b0132194c6b98a3911c228942de869119fe35b450e8a0d0bf217ec25680f316ed23863298a291ae628e4470893b907a2912470c6951b561c2c41f8a250b7a1a5467f89cb011e21f43dd87b90da622040cf807911c225f449d85f90c6a11942614db3840e0d3a6d4c09f0132273c03f85190a36124426f4d739ae636cc6d48a289ae736cc5148d7319e229126b9c6951ae5344e41a8a4499f3027c04e807d00fe344c67c882a96f7027c04e8b7a9b730cbc2de8db78db620ca6dac839144936ce02f80630d1536c63298d3099c71ec46714daf8f6221fa6d6c745175136ae6848a309b5322845228da78d2a30826d2c5bd18e1368e2de86910bf12ea604f80991751368623b849f143a367e25b8d9d8b4213aa6cdc84510e1366641b87ea9b2f1cbc6064d958b7a1a446384d938e8230326c8c799013e02744528d8f8e7e20aa6c6c69510f9362e10f87310e09362625b8c089b0f0f6c4384d858e621c026c1c36f0e3536061b98b7906e135fe47080789afb12dc2fe4d7b8e561c026bbc0bf01e604da6b4ca2900be018c3438d690c26186c5128a1d0b7a1a446bb8a450bf212dc6bcc83b146135de3098a251aeb1a446104d73813e027443e8b7b8f622dec4134d718f32331a6b4cd69148a28346b68d6f907a28926b6c5bd0d222d7a6b4ca0d0d2a35a26b5c743142135a63298ce69acf16f42fd4d65885e22026b1c07b139e039c07081109ac322346a84d5f8036058c6654d558a2628726a8ca351aa20f4c44483d11aaa19143b28867148235763b78d5b8ca621726acc71916f217f26abc21f0761355603f807d00f6018c030805f02ce006400d82af0a6e1d94433868a9aa71dc43784d5190d629046a7c3db1a8d35362de8b5e9a9720d451e4d498ede1c0a6a3c65310c12dde5bb81389a8b0fa44304d4387062852699c0f30bf522de45b8a411a66194c03f807b00c6017c5eb8a1910ba21843b783db146a350c44a87650a6e006c0b3889907a5350e3208d41912a1d9269fc0f3017934f611b83749a771dbc69cc8271a6f1f2451a48b79a6a22dc03f807b0cf21b0a69ac83d1a6731545224d318ee22172697c6db194934b641787169a571fac3b24d29908622a2693c0e7028134963b7885c96ef178428948b3916608fc5bb4d23865e0d2a669c4ad19a5345e05f8d169a4303841b14d1f87620d8268ec8a119e1346e22486d29a330eb407383b09a2f11dc2f44d0b840e2e3245bc06300be22dc68586b50d0d342e5b8868f00c6017c52286870c82342c51c8a350f12027c04e8d171a22209a68bcd170f12201c3b24d179a22344a68ac4251109344e04f809d1052219c4124d0b9a1622da688c7b110f9342e522868f1a15343e3b786f09a1b13045cfcb9f00f1342e684883f146134263d9887c9a0f20e451e4d05819a0d3a681c6db1a0308dc38b4cff8b421b4267ec32f106533ee103834a99f3)) (q (ReplayFast.packedGroup 6 0x276400f497d93a2007a4bbc9f5003d25ae4f8801e92cf275400f496593ba007a4b0c9ed003d25564e7801e92a7273400f40838106007a040c081003d010e021801e8083010400f403d807a007a019c033003d24b64c1801e810b021400f403f807e007a02ec92d00b9002e496800a921724b448548cf925a233a478c92d11e101e64b08078917f258445f48cd92c2233246bc97711ad23064bb88c0917725dc45d494d92ee25324a2c9771289232e4bb88ca917325f445c490792fa241a47bc97d11ed23b64be88ec919325f446446e593021b92471c98111c525464c0896a928326044a049179302245a482c981120923ae4c088ea922b25fc48a490d92fe2432479c97f11e51b964b286e491cb259c37245c792a6171a471c9510b8d236e4aa85c680f3239403c48d791c601e202ec8db00b9235646a805c9183235c02e400b9182002a45fc8bf001522ee45d800a917322e40054b79806e2de2594c039165137f60218dfc9163009c4584c9d8726327271ec3ab1c7938c61d58e309d4b0e0c5e34107806e041a18ec0950639034e01280d281ab009406a420b804e082a106c0270419090601c8240898300ec26044c580761312261c03b09851236014848c891700a4245404b8046012a024c0230091168e04b85a2809b008c02640d1804a034271dc2d11c753a8604e8ea09bd7027c6f54c118e56304260dc0431835336e4508cda98bf00c462f4c5d806231722d8c09f0b61137e02184de89af010c26b44db8086136a26ec04309b9136602184d8894f00c42534055807a01522d9c09f0b6516b604f85ac8b5f027c2d740eb805a03aa076c02d01d903be01680ee864f0274193432b813a0caa196c09d0659076604d81d880a300f402841db8136076a029c03d00a52e160218b84822300fc0884115807e0452089c03f022509460208250849701041254117807e045a251c031094503c601680f086530274194422b805e08aa0ebc09b03ad093e020824e84a70104129424d80820932254c0310951129601884a4895700c42554229805e08a2112c02f0449089e0178226844700bc11141d5813607524b9c55512e51046018841091631b6c37086e300160834458897f12053a8e417833904161bca750c2cf06513a7e0e9839308a53a760ca868d1d3701b420a4e998a66192274bc5330ed53a5635986489d2714cc3b24e91904616144154e8f845a0dc2746c5330fb61d92745c5330b253a261c08b649d0f10d443f4e85809e0502741c7610c9d3a0610e87029cff25e43e04e7d8f221d942aa87009cf706ec1e94e798b7a2afa73bc78b0f1a01ba73acb3910e139ce15183d09ce305fc43048dd91ba01e2737c2d5055d39b625b8e149cd719bc734c3fb10c1399e17b82f506e1399621b8e638d422202730c0c907f60d3272fc17f069939765af883106e9396e653880091b301744b088d89cb316f42fc4e57905a1bc272ac76f0e0d394e32c8ac09ca311dc2754e4f865e03f41c083749c9b19b442e4e4b8db62b0a724c8c7193332640054e478ca619225a3c05d168e2482499c97d1265391617582e906e1390e1ed83d09c8320c45af4e3f929624c64c089309c7b1d4430f88569c7707cc1144e39809e04da71bc65310e938d60fa83d09c670abc1e84e31809e187c09f4e2f8cb22172716c0fd149d38ae16883d09c531ecc6614e27847a1b8c38b4e258b462cee59d80789c470aac1e84e2183f20d2a70fc4930e01387641e8abe9c3720e455f41d5835e060c0ea4e159c2a1c5270cc3db10bd385e2de8ac09c2b20b42fe4e13893a1c02708c3d907a2061c5a74c1380f2237446247a98f3a304a3d3c7a700da1ea2707c07911ba247a49bc97f126d383656287d9158d382e37986f70dba122a704c337085e0f02703c06b00d21eaa702c67910e61106325864905c2061c5bf806e887f1104043843e9c0712dc2ff4e0181fa17fa6e3c66f1b8e21826ffc4370d5e22026fec4d70b02163c4124dfb860a0aba6fcc6830d0201ba6fbc69519cd37d634c86d71be715b42fc4df180d601b42064def86c20d740c880ec9bdb0f8c5504b89971200c43824deb8abe16b26f4c6db18d1379e19b8de588320dc2271c4e30da1378e109870297ff01045ff4de186461f5c4144ddf805a00c42f44ddd8b6e2d8a6edc2d90819376630885e69baf28040464d59906a20f456d4d558db62bea6a8c1870c9d23764bf88dc92e711c429c48df805a06445fb48d3805a00c42f548d1946222d41498a41145a2dec04789890ca61a6c430885d0da21b4c6618be702f20b2c3b8877b17f20bdc02e87c111a222ce4bf8972852728b41498b7111c22dec33c8a210b6a17bc04f80990ca6174c4598477090e28343128a1d0a2612b464948b394622dec4708679144216d432985d308ee122424384810baa22cc34d88b590762912459c0bf143a046451889cb013e026c04c808f131217e42fd86d10da612b407980a30ada05dc28a813709861cf41bd89391422260446988eb116a0174068800b04060fbc199834a85272dec4708679144216d451689cb011e262432986db0526174c2408d5885272dec25688e10cf22dc42f786531aaa18843128a2d144216d404f80990ba611dc24485150baa0a4c5228d1d0ca62dec5b888e10cf217bc51085b5147a35543128621095a28b42e984890132) (q (ReplayFast.packedGroup 6 0x2c2a78dc2071e3528a619889ad1e1a28a47d08d650d2a1a8434f8ac1135627ac5138aeb1e622b847bc8b251afe3ecc4198fb51f6e174c2ea8463018e22e40f28c7e9f6f19ac3338b489f6b0e647c3c3311f0d3ece56089eb135616e42dd88b903f631fa798c39910860cc41038f311f630d3c2e7c82d0b9e1bd27d7c82d0de53eb63d98b329ef310c47bc887e9f5707ec1018c9e9f5319542db8c6e9f4f16e42dd8b449ee7199c7c84f098b6e19545b14a29866229e45348a6d0d2a21f43d88a2914de3dcc5394a298d2a16dc78449ad945226b46648a849f37171445c49ad945226b47cd89fd19922b827d2c6f5164a153c5a44fa38f0601744b84fa19aca1a5441c8ae89f3728a46648a6c9eff28bc4f98b4a9efb081c68b4a29935a28a45494d178dea345c1a74a299e9a2be24d6cf9b1efe1a544d68a291efa2baa7cfc5c310653e7611a8231164d3e6e6b28f7f939229147bf8b169f3316543684f9791ba24ba7cac6130bc53e4e32b8f918b361b427c7c1f90e113e36382870105be088a7c5cc630b593e2618d84509f0f0f947c2c20306953e0e49b892e9f030c6c4f44f7f98c22c2a7becae518c31e3c6308df910dd3d5e18d87fe9e8b2c142d08ab498c31e9443882dd05a61c1c3b3876b0932162c6304f25927e31e2786cf451eae1b9c7808f0d138e281c56f8acf15da3c945494f7b950a363454587b11ee53de63d88ae51ee71e3c3b2886f10e22dfc7b94f77891a034447889349eeb1e3c43788710e0215847b9c1950d0d3dc62da85f89edf34245714f698caa17527abcf451e023d5c7ad8f011e1a2b7c57685bd148a27247b48f6d96161e3c381886f10e20b746fc4f6b8b2e2d2a7b4c72d0e8a2c0c6388abc9ecf0c445a54f6586360e442284f63885e0dca7b0c8e901a53d7e3c787009ebb1cfc3814f579e8a3c047ab8f5b9aca2c5a7abcf571eb32a4c6268a829eaf1b9c78083311e1a2c544e38a0714f62b7c57683990b7a20cc2fc85fb08d20f7463f834d03f207ec05188bf161623943c784b70e0e127c55e4f55863632f27a7c49908e93d167808f451aca2be27a2cf4b1e9e3d127a9c43308622d2a7a8c5bd10653d3e6268f4d93fa29ea7a5ca6b13fa2a0a7a4c11b0da53d1e06988bb11dd3d166268a929e87052459f4f4197ce2c5a79fc55118f13cf62d084ee9e7702ac31f4f39812e024c36b49459202251428f4f3795a61a445704f359452005c009801512c13c961988f249e6720ec5624f31935627ac5138a6d15d2081c1cc8f1a9e5f123400589349c1b1b6c7064f2d8db62b8c3ec8ae49e570cdc4194f29866220ca785cf0b02953c9e0ce80ab02de052a78fc6db0dbe3c7a792c6550b7a20cc2e98ccf0c6a118c06385430bf23c942b9848d125e24dc5a286e309853c9627185f89e4723dc6bf4f218ede21ba78fc03b0ae6130c005893c9e3b20dc56a4f1b866220cc1a78da10dba1b7c06780c707ca2d1463c8f198cce3c5e24485d29e2b1a4454c4f13950a1a445414f1195821a4455f4f0f90761b6c5714f0d9e023592785c8fd16493c264e98993141e220421984311e0f195441985d50c7218d436e86df0da202942b58b269e0b250428f4f03871a0e0c53149fd87ba27f2780cf010d2a1a6c5684f0195be1a445764eff866e0dc277ec29d0ed13bee32c8ae89df3160c2c685189def106477ac3e308a13bce1558e109de3167c2cc8b4a9ddf2a84776c41907813bae07e8a589dd3140428388249dcf0e3c1c68a469dcb19645764ee38f5201bc25087069dc30c1418481f69dbf0aac73b87669dbb39dc3b24edb811616243b689ed05593b662c6858908e93b5e0df81149dab35945504ed38b1a137a768c1bb02c93b067608b049a5f2be453d8d2f16053b3e2c887eb1d9b021c36346c5805e00b41b046c18d8a02243604ecb810a02043634ec9900e20343b24ec78936144a762c1bf022d015604c80549d870e141c38a469d831dc45784ebf8cb22b8275ec0fd14a53ae632c8ad093b3276475c885c9d7738ec34585e29c7717a40c985e2916f22dc33b8e3a9d73217c1f4865915093ade16787669d6b19644b04eb388e212547544a0980322822758cd4510ba1dc45434eaf80d60592756c6db046e3aae41987190beb17d41ba4ea98eca27b43d74ea78ece3a8e38389e583e62792750c207172d38ee320867b13da01ba504c0e1140b0d841af82dd0449280629a852d0c8212942f149d993b221724fec331072233ea4fcc419070a11424fac49913e314d423a49ed8eca0b543b649e983a60e7422c49e585a2088a4f0c33708320e145b049d98cb22a6a4eac205171927461978ea2803f26f400f49cf935227624e6c9a513a927164e289d0938327044e7498d939227324c1c9b9130526064d0898092ff26644bf497d932225f24bbc9b512ed25ae4d8896a92cf26544b34965933a25924b0c9ad12c102364c6808c92ab26344aa49539316254a01ec02b007900ce4c28032925b008449649dd805e38ea4c3c2f91d410156015805480a300ac02840538056014a025c091009501260488048809b0244026404b806a012a024c0350091013601a804c811b261c0464017802e023200ac0150119004e009808c803f27f400f49d993d2007a4eac9e5003d2746502801e939f280400f49cd9412007a4c1c9f9003d26064f0801e92ff) (ReplayFast.packedGroup 6 0x264c507900187d2351442f866d2001416e41c8a76a0030cc46d083bf10fe0b24800505786fe415a82cc0151381415e820888120a70cc434d8bab20a620e451150539cd60cc4829803706e541063158d450ca641048278ea5137d41560398294a0a71a7c3508d450cda3e1c5a48b2510fe0cc41f482f1077d414650f89a30c562b2c1cc904f86620fa46a28e6b0782220433686a1206d3e463368f908577078415d8294a09b028c2e085faa097001406950498b2e1b5a823c52d0b59411624f8708a0872fe436a504186620fa450f8fc31456024404b834d017e17ac23b849f207f13c450d501f9a8a19b4735843108660cc41f48da11f0e40dc0fd88d9203e0f1281ec49f0bc540ee6d08f8703f62cfa81cc5c1015617ea81bc3311f0e0d3446080a5206b24040a65033800a00242e35031833e1b4a817cbe50775407e48e829497cb19a46a246ad8d5a2f927f6c57b0bf13ef63568c0e96b31a7c7f64a2991ba407c59243bb877628a45498999142a2a445ac8a810cf23ef25accb59151e40ae20f902aa05b2a343d98a88a0572204814c69b10722a0a7efc87310e21e945a94b599522284c4eb899714c60ecc20f8fdf10fe22045f3857d0d422a0c7818b5903fa081480482f51dfd402646e8b251f6e406c2ea85d30912120463c80c519312d6650989d7132e400c46e8b2500f223144bc9009205229240e9845307c20f7c7fb80c30b9e2d62814c119009620fc13082371511409e80d85d2a04b03cc65f502381460dca7efca151332298c5438f0310fe22043d8868f1fbe21c443783db1be22d4c22882d305b20c6c5468823104e1d042d6857f0ed22a2a810c8dd164a3edc810901b0ba9408606580c3203f31e423e8c9896b3405441986f5067a2d6280ac6df0dba32625b8c69b19c128a61dd8a2916e2405458b501d9f6e31bc80dc5b90b76326280cc8dd164a35fc45c8c791f6e11f280bc1f50559405653c837f0c5629e480a8fb91625405651f8a03083e3ff67fe8c7e96e328a45b883ba9fd32e943c7874510de1c0c16e8b5296e32dc453d83911fd1404e1ee8e9e9fd329ec7f48b1507ba36840fc900d202327f457c500da01a403e7988702a01b1cb44f08b02a01716d456f4fe99486281c4e383310c560e647e98f8707ba31fc1a681fb018e3fa420c8fd9029a0f027f4c8ff120222e4460866708f92dc65b88fe920163c0c53b500b87223fa2804c487171e401437b86db1f6e1dd43e05007812202541325005890e174c4168b8ea0070bb417a825ea0030bc45a54ffd91021a7c350887f1fa607ec01383311ffa080c0fd8207004e0cc43338fb71f56236459288330f7e0bc44728463077e0d242eb4ffd96ae3ff42dc85d31fff118c4194ffd917622e44808d7f029a0bc41e34ffb8baa17647d3848918f13fe61ed814307813fde46e8b2518f23edc24485d89feb23746bf8b2518f23edc23e88b916af16ec5ab447d8b7211f42e94fe987ba36847f4841f06620f7465b4ff386620d3406389ff14763c8e1b98e671e46041a7f8c5d31fdf11dc3834fed97f21b427f4c3310c56283c4e9841f07ba3f9643f88810d421a7c7e9834d07820efc0638bea96e33f741bf8b709fc320e456b4b719fba2ccc7f0833107662dc46b2868f0d3621ec7f28fe910e60f6c1e081430c953fa67ef876f0cfe0f746858fe917ee20dc4da4feb890e1bda7f2c87107b636827f0c207076635943478b711fbe3f925b8c05f00c22dc420688729fbf3f7c7f087a516a611027f0cfdf088219fc7f04fe5876621c4437867f081a21ec34d887105b20f6c10387b11fc63f947f4cf891fcf20e456c4fe58e7e208a7f1c83915a53f8659c8af09fbf26c43c789b89fbb359434d883914d53f6e15087669fb30f747ebc1cb08a53f4e19883e71c0b033c1a64a29877628a47028fd3162d3f5600b801300813f4e6b28fd18d360cc4599887b15ba29e4589839906e23f3e11b883f16013f363c38f069f971e4c3834fc5808e13c2783c72b0e0538161d98e051392291453d8acf162a19e41cc887310de11041ed82e11f862be43c78f07081938167028fc515953f263b98fc78b3e1fe27d2c2070db6342c3df8fa49f8b29a41cc89e3143e3594350869f02df0cc420f83dd02dd3efe47580d29c0b3efc1c88fbf0cf221cc43782e107b6234c1d98d650d1e3814325864900c601fc58c8fc30bd628b43c789729f87081c6d04fc1840e1bda7dfc67911a628447dec4411f771a3c6b24a29877628a458b8fb99aca1a6c41c8adc9f672c3c7d68b009ef32c3c3d98b0094530ecc5148a45135a2b3a514ca291ef12fae1788bea82df0d341e084511d3e114c052816f06223dee06988ed1afd3de66b2869b1c351106439844110dd28a61d98a29135b19e4439886f05c2234c70289ad0f1e1e8c0378f07830e064432785eb1aa316244b94a298cf221cc43782e10766017c20649ad8cf221cc43782e111a638144d6819100de2dfc32780b91da126b6170867911a6179c2f586190ac6129403784711aa10eee4d68a2915262a044cb89d714262a4454283bb1ef62a1a1ddc6550b6e1a5431c8881028e10c41dd8f069e371b8c5934f0d8cba3c5a514c9ad1e1a28a44e38a07148629ec58b8acf15da16dc32a8839162a0e642e98f1b15f23de46d083db1f432e945854f7988ee07e43838f318f1e)))) (q (q (ReplayFast.packedGroup 6 0x179a806c74517e911a66a2839917ca19642349062996f05bc53d8b17196e404453d839107ba36840fc900ca1c712dc27550e18ee61dd486fc8c911a943760e980d2a1b71b4486cc1a10db1435e2cf854f0ff143560fc8feea1a72c8c25150d18b6e174a65bc16f14f62c541cc833107ba31fc20c8cb6a19f12bc82950cd83a205fc36950cb893e431a864c0bf0bd5431e30785e2a18b028c08350c38db62c0a860c6130bcd42fe1758262a17b19e42f34fdd8dba24cc24543bb8c1e179a0f6c1ed052905be1dd8fdd02dd42ee38187070e8a128a85cca1f0cd2420285bc49f0bd1414e2df85f8877705bc1dd8d65085e0dfc8294317862e1de43fd50b58b3613aa859c0971de142c646c8207215b25bc3c043bb82de3f740b783bb215a3ee2857c5a10f661fe2856c8a5215a107c7b250ad883e2f9c7f350ab8b421ffa7c3c76510ce19221cbc397190e3e1c5a44f6587ba3d9284ac5810b5d41061ed834ca0034254324416f82de400453b837f208142a63c38700a0a323b4069504f85a61d9a820d04117ca2b2a820ca772082416c574501f993240aa800cf0302de407c4e98993141e10bc4408bef0d4239ac800501f82de2f9480f842f20b64144560501f82de359434a9041203e413a820c5c9085e4102853c707214b27943b550a38cd6033c66750a18b3e1b4284fc19d06e5427639587990e05426632d9098a137168467f817b0dad42660a2863882df05bc6b25097808e13b284ac1bb0c9d424636b85490da53f462a686d0914f14743b246e5830a02e407543798af613aa0b7c37906620ecc0b78a77162610bc809869515d21a6c56d868f14ba0dfc30988a682df3f4434a868f06f20cc40b78a6d0cf2192c0a1841f1fe505be372839b0d3e1a8434a83790b9210bc84889eb144e05ba848c68f066219e432581431fe70f741e04f3d807600d479e89de9f9f10bc73fc2371dfd282e41f8ae2914f19e446985e30bce192c32480bf030a02e40b284710aaa0d34044807b07b614e459c88748dcb1a7c350837906620eec3728a03147e29e445383990fde10bc5998e6706e201e411b8e7e8dcb3f3c329869b0d3e1a8434a833114163c044f58a2714da294c30983990bce10bc59980bf1e460dcc1b8834f1cce001400380af046e081c59286e51065282e329869b0d1e0cc41d9864b0c92050c84883991fe6282c51186130bc6179c7048555017e2c641ed834f10ea081c3d28a2aa1231a3c32581430c92234c34d83b3142229ac52386130bc6179c70484710aaa039406d83db02ca21d40448b390a713fce19883991fe60e648458fb50d1e194c32581430d3e1a842e48331085e21fc1e382f1164a23ac48b8295000a07ec069834ea1170cc48484fcf8d361a7c3508695066242047e789eb211629b27e7c69b212a29e456e8399085e3f3c77f50958d1e19e43258ffd82860f747044ff3806e00e41ba4beb86620d341e083bf018e069c5f5437986f2359434a89eb144e29b45608ae9083e3ff21bccff306f23592849c78f10e942461f38e5e86f3194c198868f06f229a4325814313a6264c507869f0d4210bc43f908f878e0f0415e82f11f6e2c921bcd08d06f12e6e2a88b4886f31a7c350868f0ca60cc41bc8a1f13c62b2c1cc8fb50c96050c2178b331dfe399c1e3822f17350de634d862b06f228ec5118399085e3bfc11b883f145d0de634d869f0d420de27f9cd6506621a8434f869b1fe6283c4c989d314ee29a4781842f16662d5c7918eff1cce03346378b25069e077c80d4ff39fe6423621790129fe71a6c34f86a106623fcc50f89e31596422e1cc842f16663c8c1b98eff1cce001400380a3015e08dc592834f1066081c3724ff3a1021a6c34f86a10c560de61bc842f06fe2ccc1ee8ff286f30cc42178ffd006e00e41bc4ffd87323ff2844c1fb069d421e3c78706990f0cc41f38c86a10b0124277508385221d9a840c09701261b6283cc3eb10be0afc1df502b886610c459243bb87762a4c8159078a0ff1df44ea507d81e60dec7b1c3371ec541ee20f906ea0f30eec839d073152541de06f8196a0eb152c5a543c3877e0f0c19f814ca0e72a3c6b28a630d362a0c781842f1dfe08dc81750718aa616b2837c3e320db074c2295067942a004c00b801512fd40be41f8a8887770eec817906720d73b946a2506990723c02833d02f077641a41bf90669ca719a47295067a05e0eec8339069a0b629b2833d02f077610bc82d904f9356289c8275065831e050280fca271356407a82dc6591a8940de56287b3159140be8178a7b06fe40bc53d862b0776416c81b5055834602ac0a6503787d239ac52189c71a8a19b47c388d9123a36840fd833107820efc82a9036a0c735141f48331069a02fc7c38acf1f862be47358a43138e194c33685eb11aa127c47683c1157a40dc05281a30336034c0238122a0b740bc1dd8a7b0c560fa46a28e6b0cda416a830c597096613ba82ec1ad0d322c9282dca43138e0cc46d08f8703f6236448e9057078a069481b44699a8a39ac329866d07d22b3c7e18af90662290c50389c71b423e1c1a681fb11aa236405f88ed123a17ac23b849f157a416c069903b008e13b423484671065416e05283c520af0bbc14a502fa05e0eec217905720ba416c440505f802a259a82dc69b14d63c0c82d505d91021a7c3508e6b13a6) (ReplayFast.packedGroup 6 0x47fc6b68960a43b20d44e4521b81fa48660e9837d019a048290bc3ef22b93c8679086f0a42b1dc44324e4f846e393a909c69b19bd4846334885ca41f406c592520d886e0dcc905c1ab110148263bd8fc1240f153442e5205814a052a046c5690119480e1fc9100a40310dc07c83729cab395442e49b9937200c401787430e1147fe018802d239547f631c841702860f4a494c8c1125147ee41c89cea3f319c442e408d855202328fbcf6d0dc620ca818c69d206147d608285faa3e720f44e751f18d7619228f7c1610c9547b667583629fb310747ec4e638866398a8f5c39b18d547a622b817908a1479e1898e670ffd47962a3854919a9478e8f0845302f605dc66751e1830205f466751df8ffe112c36c51dd8f721a7c43e51db8402406a8ecc3131cce1fea8ebc69119fd47561f4885ea3a7168436c51d184120fbc1a551cf886a399c43f51cd85521d9a8e5c6790bd547260e9897ca38f10941b851c5a37e21728e1cfa71066470637685d6a37f20cc37485d293731e1c4dc51bd840e1bca8ddc1c103760f528dcc0f3038a04da8dbc65311a646d633489a4a3673e9c8d8c903041546be36e86df168946b618d91ab846e097a8d4c08909b1469e41685d6a34b1b7c59f49f9863627e28d1c141027a06c40eb51a18f121d9284ac517212a146a8cfc771003d46762448481167d466e3348860a33316243275197837210f28cac1b503ad464e3be83f510c946463c9879100dd463e11b86e106ea040c45c518d875245de073835ea1a70f6c1b14fe9896e324a7bac74b0a353db625e84bf164d335e204840b00dd2e46438886f0812102c5c84601906e2c0c41c8adf109a212452289c919ae11dc300918d14c20eac53d82371eda45dc57c90d3157a3dd45854c4990e221bc381819518913dd67f48f74a1a7138425b871b0f622c2c73e878f21a53db623b8a45139245dc7b68af8a31b180466b883915be21241bd80fd08ee0cbc8c78a45139232b4554917d10e221cc6fc8797161545f620284071bf201bc2b1886e8c03180457c884d231a1dbc38181f922f9463e5ec8acea31b2cbc58b518b82b6193a8c4cacf230f19a466a51858cd2174a300cb1719ae11dc1978837160620e456f884f06f645dc1d58a6107e645f4300834ca30311bc26f4601841208041f9832f017e033406480c1159e179c07e8a43140e271c3009180a3071a6470051818ca62192300c6db0ef6235463c88b90b7e12f4300846d0aea45aa8becb1707e60cbc1bd834aa2ef2c0c53d9171840e2ec266bc32f109a0dec66b8b1722ee0eac53d917d1f430fcc1a54cd7906e2c0c426884906f645c453d917d23061dbc66b8fa12301335e1978cd6a30729ec8be832f19ae21c28b8c83915be2124427837b075645c28c0cd0b15f145fe0c483d6a2fb07e4103917ca2e30cbc53080fd22fe2aa45309171068229144e4834d07b621c44398653230231d456751818bd237e437282d507ad45fe1978caca2fb1c1457c5177909e29848b89177162d45ee20c8aa8a2f30f4c1ec82d3082945de197837b22eb0fcc1a6517387a60b4c1ec5171817e03342f48acea2df278453d4e6f87a60f5c1818e6ea2db087c38141cd87ee073422c516b86e6454c21188dca2d31bcc8b3c82f0695459610f87930f220d741b0819100dd2cf61008b3ca2c70fe43be885ea2bf1b7c1998832a2b71b6c3d9915b0e29457601d915ca2b71ecc43e857922be00ec43f915b035a1b6c3b8911b118624f4378857908ba1a6c2605161907228ea8afc7b30ee2323a8aecb4922ad456e1798c00a2b320cc1b983710dc203d407c8b28822306dc08851578af245560d68b24a2a70dcc1798374a2a316fc25785fca29f030419a834c97b7179c2f4819517b545363a4914b809e145a8a4c6fb0dfa159a8a3c49b218d451600a8017007d450e3548c0e9f870e647e15141805a00c42f6513f894235ea81fc097012240fa89ec789160d44ee2db8638a27302dc075513785760efa0f2c1e5041935260fc8d48a26b031c45c51338ee21fe2898c551215b2364856512f8cc619947a9512d82920514069512b86261142894c39318d5449e170840ca24b13dc23784a4a22b4454592512388e6161c26b5121896e2aaa88fc87d0f662bea88ec0c72029446e04b80950ffd446621891178f7621fa5e7c7a3179d401e80382071455445680a8832a22700ec01b85fca2232314025510f80ba253a883c4890ee63f02839c4b720531c5441685f8872f41cc1cb8a932052441a886d103221231e4885c66d0eee2172884c66f07da2182883c3971aca2a4a882cdc71f2231e2881c3eb22031de442f50ff907e2a0a87ec47719a943ee23d8c98a1f30fac42f50f792f61f0287ac65319a143ce1ce90f183a6115a847c33706e63c8c2dd80a30156423c2ea50ef8eea1fea876c6e304621c5a875c5e321d311c4873c555094941ce1cb9072a1cb0f6c70450638c96403637285ea996f107c836439782de29ec65b837f14f60e5c7508af888d320dc5814397872e2f945674397a01a29ec2348b150b92290c50389c720c6187462c8a610d3a1a641cb866d1a890e5e1cb8b250836404a831c3e90662418c1a6500d94f611a458a8b9703f20fa4198834d201a2af42e48a43140e271c831861d18b2298473080c11a8a19b4867903aa0c702fc6a290118ca6)) (q (ReplayFast.packedGroup 6 0x271283ac7f708b141260468065133200b401789a1909e0d82046c00d001e00440328999011a0cdc4b28df5138a268432991412369383e0328999005a00bc1b14df5805a00bc6efc40306c527264be80fd06ed26860328999005a00bc8f648d38902174a046c065133200b4008800f001a00bc046841912ca0d8c20189c5236e33aa046c08d0d8b01944cc837b0d89232e32f8860829f46dc430408d86e603cc0328999005a00ac008800f001a00bc1b183db011a114a05ac5b70cbe1752046c1c502724722032d2371352019462089c880cb20d40324067863642aa032c067001a004400780651bbe2732032d1f3246e26a41be806720ea4124197898b130a00842da8e0500ca0dd467085fd016a41744658e0f018e33544698483242e0d2a032d237135216d40068011001e47cc4b2837d00ce41d420b9049243a02344c8832f13162614032802d00560084079810306de04e40a781c503ae06bc6fa86d307a62c941ed89a11f6d41d60468991065e0df4032802d00560dcc0799075027141260468991065e0df4016802b084239148a9845701e647ea033d23713520df40468991065e0d0403389a5209209541d691b9245210841198370a4530df4197923713523e14702921d131626140108b251fea3edc5a48005045e47941b88375029e1b428dcc5b5005a00ac34c8df5237233827c2c3ef1f0941261be832f209210841b8823f248d41261be832f246e26a403389a51c0a4874824837306e2040c8ff9229047a491a91cc43907a148a62da898b130a00847fa86990bf23db464dc4b9193609028ffc3ef069647de1608450a09348dc033862109c20df419789a90022003c00689a50b6a48748f9898b130a008405a810306de053c2fc883b23ee25da0a7c98b130a17dc82e8e0f19aa491c4c280210e321b8c2318c98816b0df41979237135238142da921d13162614010837519c217f4348905d0d3223f46bf814f173a02d47078cd508ba2ca42614e0f931600843658fb707de2686648834a9197262c010834d2472333a05ac0c70169019e91b89a906fa48740468991065e262c4c2861b1342232c21080671c1e00142e0810306ea17ec2fe8699096e48a46bf4e0f9316261470788c7247e2c92707c5c91316261447592452092383c8ff524583a21124069834ca3ff23ac2e4898b0022003c010800d248a034c1a683f307de27145a491ff0b36258434886d6a48b015c1f8834d08b205fc8e9831c80cf232c21092371352487404689910682262c4c2802d005609541d6806720ba2c942599049237217fa033c34104aa0eb40068011001e47cc4b288cb082e172491b89a906fa02344c8832f00ce0194016802b11d649240799245026e0fc40eb81af069a0f4c86684150d2247fc4b0524986fa0cbc1ba8237248f20ec4da5245a46e26a41be800d0022003c8f98965011a26441978065005a00ac0798103026e034c0eb81af069a490e1ed83d291970df40468991065e0d04032802d00560dcc0799241119609541d6813720eb07140eb81b3035e41d2920c3f1247b074422948cba46e26a4197837d06e6040c1b885c9243a262c4c28011001e008400688cb07e60fbc4e291ff12c216f43488f930bf22d2446a84b3095e2c9411c88b8919748dc4d4832f06fa0dcc081921d011a262c4c2834d119611428f9d237135202344c8832f06fa262c4c28011001e003420c83dd247a27348f9861b1342114c0e881cb1b420d3477f837308a2028c12b88cb9c8a034c47488ef11ba232c91fc04920c148f691e91f38682019c03283b3081a0f7420c9237135202344c8837d005a00ac22981c523e604e291ec83506fa0f746d092371352106477f81df045a48741978e050b6a17244c58985005600440078021001a00bc3108451061e0b0472282571fea265434c82890bf21cf425f8976a0eb0df4008800f001a114c64183db20e948ee30985e8a46f02344c88011001e003491b9233139948de41e89c9084a0234197837d1316261401092371cca220443f8bef0d96399c2298b2524730fbc7db52378bde0cbc4c5898516ae399443f8bef1e4548d686f8048a467184c6ef5231920e0832917c5790e2948b63348c6ca4570c043b3522992220902913c30b08854896154843907b1488e1f98450a43b0cbc1be8423020a0dca702c3f11c09234e4c2802106de077c46951fb838a04e2641c37d0832320a8f9c5ef065e0df4008800f001a03cc08b81b706e606f420c907587a62592730c13d0282257e0d8811691a7454464c408d8022003c00691fb068204641d7832f06fa00ac01781d3011a27144af837108ae08b4187828512ce096c11b8125136a03344e691ff11a625843298ce70d2a20ec4e4495f801a003c008808d138a10944e48e6119ce257c4e691ff12c21a448f9495f8842262c4c284231cc2339c0e986d90ade235c4af8425243631bc2db86b09cc300340078011084a272432988d3134a486c8f9408d8022003c00681d3065e0df41a0898b130a019c032802110b20fcc730841506963a7c648841708321084211896507a20f4c83a866d1d6a2d240b08b25011a260a83ac1d3131626140108ce710ca1b642b79074a3f747ec212921ca4430fcc63550498d3241228fdc00d001e00448fd89c5243f0fcc74f51fb8022003c00691fb0022003c006921b139a) (q (ReplayFast.packedGroup 6 0x4074463804ca4c31cf4518525f832a06241ea525d8ac6129292dc0bf137149660728626a4af1a9443e52558c3603aa929cfc918f1494630d8138a49f155429b524d85b20ca2925c3a120d949260c38164a48f1ec4599524585a20ab2919c2d106c5485e0c48166a3e70e0c69151558ade455258cc00d246627044aa8b39081647cc006878f12d6255459c840b0f2a1e5c3c48043007a021458c86530d062d4c0c989cd095216bc4b0835f06c616dc112827d0ba614542438980963300343c7896b0f12007c4aa8b3902da1dbc0198953125a2c643fc87fb19b23f242cc8313063231e446c9245121227448b551f386f60e841af80e312f92c66006923313821e2400f878f12d6255459c876f23e626342128b18a3e70e24205816d0066254c496883b12ee2e343da81f906c602fc07180e912fa27340e98c910f6e048407c8ff6963300343c7923313821e2400f87b112aa2ce420587950f2e0104021898d0f6625dc394883f139e047490b91f312c22604610873d0d1e08943258b1906c54916006816d007e00f4019892d0ff21fec66c85a10632259c4c090b301f204144be89cf074a038c30b813ca46700344aa8b3908161e3c3cb9233113e21cc91fc193246f0d7c1b183a7044948ce006804112aa2ce42058789003e1e5c3c78081010600f44c6844306521094919835f06ba06141128be3051a259439d8fad12ed48ce00f83a9074e25f44b3922b863643ca914c19306bd485e90b896b0f1e260a90bc00d003e13844c688430082010c01989530dce47cc4b2841f166644644408bef023a1ec43d9868f0d5e25844bb80790e52244c3ae864b04aa050c19b83891dfe0f1c0f38240a3f71abc2148884a3e700344c68081010625544c18b39088610945f1811d02b625828f6c69b0da147261f98864967b12242408b3ca3731f1c3944feb8db6347c5f68f3f1fd541262fe85790bf52fb65c689d517d93fae7ce8b2504be0b145a44f3f846a400c38b4e0f81f617ec6fac1a10241347e1028bed83fa2cfa4e4c5b50bae081c4de8481069e0d4c417833523c21bcc45c82cb11a926f61008333069d26e607e812093631f748e649a987de08241a949a5862a081412f499d8cca21824ccc6ab110126568ad801e849b0934184922a89f716f427d499197da0d324c5c47b0dba1bd24c2c69120991b162ca851489f71a942fd44ed918a01220f4c669244220c4637414f88522d2a08ec6a5110102362de86910bf501962da8832806316d42fe402f8c9200b62c887648057067c0d0888080430cd4419400f85e6003a008c1e903be0d2a007c2e908a1003670789bd005626c400689b913290036008800d001e00c44bb8065133200b4017836307b6053c362898b130a00842288453062a0c4411b8371105e0ddc38c8717033a485c276857b02f615445a54031805626c470789bd006200bc395870480570044007800d1c1e26f40a786c500ca2664015802f23721144229830f023a260404689a909f61d3c4ce828f045a0e944e444fb8d8a053c008800f001a46e4229811d130202344d4845109f60b144c589850042259c18881d1039626446bf88d50d32152c2a886d093230044007800d0d8a053c8dc845309f61144162811d1302264404689a912ce0c4468f89a503a237d42da8065130a008446488ed009603442eb86ef0902098411788b89beb16d40a786c51316261401080fd038e2d7c1bb85fd0af208bc46e8f3f145102360468011001e003430b91c89323053c008800f001a0234362833b06e603d408189910c2e273a4dac33b0b7620ca27dc011001a003c08e89810d8a053c04691b908a20c3c70789bd09da08b44ce8967046e26d439a89830f8e217c39489c509f61e244124d1fa09202340328999005a00bc30d8d1e933b00ac017874f05110476362814f23721144707811d09da0ba46fa899d090a1bdc37881df04ae1b6c120831d1222248a6fad1b9023a13b411686c5029e11441878e0f137a00ac01782c1062a2e344ca89b50e6e0a224cec6c5029e46e4228811d09da0ba42298e0f131600848f6817b169224848f9831d134a095c7f544ed8022003c00686c5029e01944cc8eff12ca217c8fd411d8d8a053c8dc845308a201944c5898500420b1408e817b0aa2235463c8907133a0ddc1b8819d105e0cec19c88b908f61bd4105825d062213c4276856d11b926764c5811d0aa20084362814f23721144162845302f62d244908e0f05d247cc18e89a504b6121c60e411d8d8a053c008800f001a46e422882c508a601944cc802d005e485c8f684850a961dec27889c504b637d44ca8361133a0e9419b897d023a0dca8f6c011001e00348dc92170d8a053c229845123da47cc4e652178022003c00686c5029e01944cc8eff12ca21848fdcdf5138947ce0e882e9039600b4017806513320d847079049131626140108c7916922374490831d04aa096c1d8923320c226a28f6c6c5029e46e4229898b130a008424385d90ba605dc41885bb0b72173c46a837103be22e28dcc065133200b401790d2a36f074c67391b58db215bc2d151a79c320d8a8a0c487234e31a2707c14f0d8a01944cc802d005600bc70783db08a2114c187831b038a074c4ca8991074a04dc14280f3045a0dda0a7c065133200b401790d3002200340078065133210644b28df5029e) (ReplayFast.packedGroup 6 0x395e72b85d2a6a7146423784a8a69701f403d807f0d1e1a5479a934b0c954d4616282cb08b14d3e2a8854b0db14d36161831c86f3165c1bc534b8a6a25529a3c6db0e2d07a61c981e8a6830f6c0fc835c91a32344623533f8eea31e2468c8d1267d3d9e3c4887491a301ec03e807f1b4e3cd446887b1268228441c2842510f2110c3d98237147228d43c487650ece14d44aa927b1dfe28545f18a1891a3109443c809f013a29047b388d10ee24d2c51c48d1946a01ec03e807f1482369c79a8f6726822844373934d1472456c4688cd90f624d1c671534d9ece109443c809f013a4d2e6d78825104e21144544f6794824d045088385084a272c04789890ede217442f8e6518422fbc0c0866d0d960fd47b38456a68b212c2f15341813e027404c807d268228e462387b1268a28f43a68829104a22943b78a41165e28541d3828d269220dc1295349813a026414781f105194d1662093411472311c3d883891086109443c89cb011e26245128b7b107e28c436d87bd0f7e28d49a2874f143a4d2452092911cca308446e928d07ea0fdc63c534980f601f403f8da71e6a1e243b293478ece14d44aa8c550c95255603d805f12aa0064155816492ab01f4030895502c60ab226cc47309b14d1604f809d105220943c488a8a6871e244375341988e1ecc99fca31267b20fc99dcc4114494ce63b78b72a66f05ec2295335817e0d340738a14968f2d1c18e4c5b98b60c72864d0c906994cce332866316913ace24c8eb2a6631dbc70c532f91024cb60d485faa6571ec46b9532987ee4c9e3398860a64b026c04c805f028204fc05b80eea6470e241bb526b862649aa990c77906321fea98fcb290e3136ee6dd8a2ca63b47142464e878f763a1a98dd28908a54c661fa9100a62f03ec35785fa9fdb15f47f6531584320d8a989c4270f7e21fa628c47718a14c4632f90d0a5f714d497d530f907e20f45188d0914894c361f1885ea6170fd422853098ade15f43fc5307884a2d92982c5350c914c0e3dd8b24a603013409252ff8636116297ec0cd14194bee0ee8954994f100c6534c6ba0ea1b5a60fc39b18d6033460f52f9858a114297bc76f0fe621d41ed8450a5eb19e447052f399aa2882978c16307ad4bbe47680d0a5db0fa41a652eb8ce24ba63bd885c9ce30fec7388352a5cf0a5c0f752e584a60a12971c0db0c4d443e88785a2a5c3252c2d152c78d1e1a4496352df8cbe217296ec3db06a54b6e0b1864ea5b3094c1444d3b813e027469d52d79c6a092a96acc41116942261999088a5a710d43dd8884a5a32c941fa8b48a59f11dc3804c11982228d2966c13f028202dc08b4d6b9396027c04e808f131212dc63885ff205220b42e085bf0f621ecc3de88810e3228e451a81a90f0e3e746b58824a5971ecc81452c98c963cd2963c6491e694b1617b8f6ca587039c2f352c18a32460428d52bf89be11cc3b252bd8f22125c3b2858f08e94aee20183d08beb20c42fa50e79646439a95cc19318be006c07652b785561daa957c36106ba064495752b586ba4ace1ff840100dd4ac61b0835d0e061c140c88563255f0b8403752ad918625ea955c69b10fa17e42bd84c2969b1d7c16f8b4d1c214aa615487e10ecd4a9e15483d106161d9a88bc2eb222d4a9642e88610eee0fb463c52a387a60f640ca82d300dd4a861d383a900a14a7e185844501121fa294ec6110bc54a6e2b2819500dd3e6e2e18f9a9c4b1a546c685d30912121c89d888116b21b440d282f71c494a6620288709e1718fc31a81a502ea3c2a94bc87310de101c5fb52959672102c43952938bd61bfc1b152918ef632d2947cf910da21b4c2cb817916954a36430928b8d96114a944c87f17de00ac1768b24a50f00a401386f6a50b26d419c88b8a5071bac8b3528181c203a40b35199a332192a93fca0d002a005c009897ca4fb0cbc6db527b865e0df41b852798b3e199c8f6527783a219ac3695275832203aa939ca631512278453e527195aa39fc54c526f8a0e317a936c6e705260e840e98cd108a549ae18c8b4aa4b711dc2f581d324b5414e22e9052a4d311dc2e490c908ba074c4e58989024204942fb80f709ca339c2a6848b125e24d45a288cf03fa0132933c4770bd602fc09290c709ca2872932c76f0fe6336e43a83db08b1325e1bd825509c24994506861724ce28925c8c6e70682027404c8b91107628c436d8c05045a0a2438a81f913ba1ec45c6876f0ece28d25c8cd790132027c256851508ee1b9c149837b013a018c36d86f10dea1dbc0fc8a350512336c1168a390e2e1ec43f98b23095221d430d83db192e2832006c00d172145f6006917c99af003466b5145801a45125e7c00d179d464600691909ceb003473a5165801a4592624c00d18912f6e0068bda888300342204fdf801a3f7a7eac00d1fa93b8e0068ee298c300346304edf801a3b7a779c00d1de5020e00680829d9700347654edd801a3b7245bc00d116d02060068080807f003401f4085801a0212020c00d0081010e00680429bf300346fc47a9801a1ea2708c00d1c2139de0068e769bdf00346f74c65801a31925fbc00d17ed2d4e0068b52970700345c14b8b801a2e2a5aac00d16a901be006806e969f00345a74b39801a2ce25a8c00d16a1499e19785b50e7a36dc51852659396023c4c49263819a074c4de89a9024a))))) (q (q (q (ReplayFast.packedGroup 6 0x23c03e807b131201fc05f80e701b2288433493290baa02d463c8fa725f63cd29b1c259141a30744c88a41147228d468e8ec9100e203437387370e9e0e945188a1d21ce1b6c738886107b645dc5108b8f090e07e42ec80bf06c939c632986691442039c2f54c1d948201f403d807f20ce28e468e8cab147a0e541f98e71040e28443a78a1d0dde1dec3be8259011e26244308e6b11b22d2449288c7236e012460e4e718ef61df412c808f131239c41a5835310c2230419a8669260323bc06952c785561d9a68eccab11a2291404f809d0ede34dc4124cab90be234452283f3258e28524c8c991148232ac68e88d1148a4b1e6bc8259141a2e340fc885f10ba0f6c3348a2124b7039c1b14cab9482347403e807b00fe328e5979066932328f46558a1d00fe01f403d925b20ce1b9c1498259141a0cbc4c88ca3144249b630d85e6994701fc03e807b20ce0e0c6518a39065e1b9c14989cb011e2624702926d10ee0f6c8f9834d041208048d287730dd631e47d38832a4db0cbc702876f23873fec8d2c9cb011e262406391c31cae12242408b3d23e61bcc1f791a4a387031c4e5808f1312199c2e886f70de2082410086dd167d3fee70289cb011e26244de89a9069e3fec33391c318f1264603f807d00f6419c1c186e7052602fc4c8525b994628e4373829310e60f6c2018a1913f228441c48259141a0e9450c809d0132496c1ad8285045a379a92dc09b04b228341d28e3901e632fe20c8cbe9d0b0e9430d80e71d0932ae6518a390dce0a4c2d0886f0ede32ac6e88a1099571b9c1498a3d10e60f6c437876f04b2283403e807b00fe496c5108cab20ce0e0c9b18a310db61bc423b832f266a17aa655d25b1442234452286e7052621bc3b78259141a0e9465581f924cb3924379525b91a22914373829310de1dbc6348e498db635e269dc48704b2272c4c48c691f82450436f86dd0092031c7244d1d91a229143b88d3b147131de3b88d0a84b34d8c51886db11a2291412c8a391a3a2904932926d114628f41d08c77143235be20c906e98ef31dc4688a4524ca4d8c51886db04b228e493688a3147a1bd41d08d6124b635ba936c8d1148a34ec379526583f209649b18a310232234452289cb011e074c41e8835144a0e1c07e8121192202fc9328a1506c20d8c1d883db04aa114c22c91b705d6108c48f926991ba499e25f9182a4cb347452088d1148a20f49b18a31070e289463b86db24ca4724378865324b5499612c8a3911a2291468e8a411a76228c51e83a10ef61df40e9808f1312081c1f98e6b1b7946de229845905d60c726dec45308b22d2417589210639347612c8ca3147131de12c8a3911a2291468e8c769947234468e8a4498ef2904510866904b22344522808f131248443be877b26522d244a591b7090e33546b74259a6c628c436d825914821dc4378847711a229141b78a3d071e34c43298669144217ac05f883d144a03f409086cb0d9e2d7c2ff87f90e2617d212cc259147a0dbe4688d1284b30e849b18a310dce0a4c36d8ca306de074c12c871518ee1dbc43a83db0806114c20c8a1898ef4d8c51886db171a499c378425999464d8c51888430dce0a4c3f786db013a02640e99265171a1bc40fc847724ce1c6411685eb0bc6496c05f8a25024a183c12c875318ed0dbe373829300fa01ec03f906706de36f40e992649b7b01fc03e807b20ce328c9b18a310dce0a4c3f786db1a162e343788a1103f236f438c926783a649a49338a24a03b0cc48644dbd88ee4d8c42186e70526027404c822d05121d4c863925b14490dbe65185c926c628c436d89cb011e26249a387151f920dbc5c686f10ff21fec9b4820908ba16842cc82e9091624bc49a8b4511ba017407f8c9c86df4d8c5188fc90db61c549a386e70526023c4c4876f0eea21d41ed81d318d6003c74f915d06de3272651c07d00f601fc5108ca30f6236f4833901d0ede49b280ed36314624d1c36d8c690ff21fec2cc82e9203949b6373829319a2033460f86ef06a536f69b18a3119461ec47e486db0e2a4d1c51086e70526023c4c483411b7a1dbc3ba887507b6074c635800f24da11648ae87f70cd61b626ded36314621b6c38a84ad268e28844218119013e02645c68c690de21fe43fd9369143a11dc24085990582095c10585131206189449b85ef0981328e51093631462210c4688a450db6046404f8099258e328c50a8dbd26021b9c149876f10ea100c50c841924d936f69b18a3110861b9c14987ef0db6027404c807d00c228743a98c69171e16842438a350ede07e47e2876710ea284420190170511328e510936314621b6c4e5808f131203344de9373143a31a42438dbd0ee61dd46515373a6c628c4963884311a2291436d8119013e02649b993018de211dc98053739086234452286e70232027c04c876f146a1d9420893018a2620f431252c794424d8c373829326e64b1a80ed363146203344de89cb011e26246858b8d0412407481088c703924c029b9c8d112754b1e51285b5095a01f403d807f144a137c2fc8473258d4d4e9a9851aa6e30cbc1ba536f9dfe28629b6c3f510bd4dae4aa864aa6d31b7c0ef86f2a6cf272c0479365a55a1f129b1c8d111694d863df887f05e64d1a9afc5990f721fe29aec1650c954d6e34d8b5ea6b31b6c3785357865e3a229aac01b01d5) (ReplayFast.packedGroup 6 0x315c11b8261107a2914030882f238d018651a8259145a1c1c10c807d00c21c5c38c87b109ce1d9c3b282ad26961b447388a410806424a62bc259145a341c38381f9141a011c62b493b977224ea68ec01901d5341e12c8dba927709645168a390e5628c43a18a11046e0cbc8e3893a97732ee46834c97852629025dcc8430b421fbc2f78b7b17721dbc41e8a45115a21bc52087770ef2325c51a4cab87b647ca64bc7ef0bde2dec03e807b00fe21e4644868f0d2a3cd4324934b0ece20fc3f54c89a3ba272c04789891b8e1b5c43e8b4900564c0a5dcc5a10ff2200412c8a2d063628443988bb91461306e12c8a2d0e021c1c3a4827d0c424c921b7c38d14210a4e149921114410a4e1b78a3d18360a4a60ec28d2692094a60dc36f1a95264612c8a2d0e8e027404c8990916b1a7c607436f80fe01f403d8ca306de0964516821f116a304e0738c11874a0d8245acc11116a356c2f148b584b228b41b7821f182222d45068c13017e01fc24f8c1b10be0f6c1ae837b1ac6074c09080fd144a34d43064c138bce0d8c3298dce98230964516836f043e30442ef91a698230964516836f043e22d451888430e0a1d0c3a48a39143a189c2d087f917731ecc49d4b918d2218d245ac83b1169269603e807b00fe1a3c34d869516f64b224c8c21f191122d699e8a4486f3109493d436f9422272c047898906de28f41bc8a31046e0e3445a87190e36217c42e882f0dc62434336866f06ea0dc45a488d50352463c4c8893b144922d61c682371396023c4c488b5144a20f4522885d1cca217c336866f121a2d244c8887d10fe10d48ab49919396023c3df87bd1649243616382c304bd22d62568259145a272c04f8099011e26242fa84b7143a127c289861b141a2d7c07e869d06ea0ddc417833906764b1438b4379916a272c047898910ba399442f866d0cde0de451c935f1d0e4b421bcc259182228b21b7c835052720e499d8a4484b30dbc1bc8c1d0dce01844868259082e106450c8293142a100c95d835d11a307cc112429391a229144c88c1d114228e44868a11063628f41c4820704be08dc6bc4259921a284451e838906f20964506809b013201f403d807f0526419c197820706e635dc1a7429391a229144c88c1d147a0e244508a39121a284418d845107b6115c64583790dce0a4c12c8a0d1396023c1af8875017e039c3b78a211ba233642b886cf0baa333c41885bb1e45243660e8a3d07120de44d28a19121a08b45dc837124f62e4450a81f908060d725dcc9a514320de460e8c13142a100c5dc835c982723445228991183a108c210890d045a28f41c48379114228e4373829304b228344e5809b0132023c4c4832f06ea03cc09b80bf13520d341ed83f1088e3bc472d490d934a28641bc8a3d0dce027404c807d00f601fc14281f91722243420b8bb920ce277472191f2977307e44688a45183a1b9c149840310ea1dbc9324b91983a1b9c149882f065e1bcc6538a14921b026404e8379050a07e414689a51432307451e83890dce0a4c12c8a0d01360dcc0798137017e0d3c50a840301ce24324d2cc1d147a0e241bc86e705260964506809d0136026420c833706e20dcc11680f3051a0a1409b81f9017e31fc50a80e706b6243643a8a210ede45045c6926114390de651e88d1148a264460e88a114721b9c1498259141a027404d809900fa01ec03f837b06f2286419b841906e20dcc11680f3134a28441d2906718fe0f7464181f904020d3400781d1051202fc0518139121a2e446098a1c921b26444688a45183a228412c8a0d0dce2884069861b11d21d4c486870b048126961bd89cb011e26244fc831b04660f6c1ef83e1191621d47788dd286f30ecc1bd88d1148a264460e88a114721b9c1498259141a272c0478379142a0e942018a1110ea0c6c3b788010ff632f42b8859f191626949b388dd046e23140258262934b23445228991183a228451c831b10b2023c4c48421046611448f489a5125324a41fe437986f628f43738341065e0eb412a8379144238145dc8c13143a325c39e8a311956470a5fecbfd0a2532ae36d832f11a229144c88c1d1c0a228451c8259141a272c04d8099011e26243b987751ff6235463c80bf018e04e4079837522d608f43da88b9097712ec38a4c97813e02640319352982726444688a45183a228451c8259011e262424385a109e234ec870804897730cbc4688a451322307451e837b1c0a0d041d68255114228e412c808f13123fec8d287730eea2d24463804917222ee450e4b9191a2291460e8c9717210de64688a45132230741a083ad04aa0cbc1bd8a3d114228e4373829304b228344e5808f19560f6c8f993350bce184c30d8a25143a48742d091e706f21bbc27584f10966304c0244cab983a23445228991065e0dec4508a390dce0a4c43a876f23b232ac1bccc1d11a229144c888a114721b9c1498259141a184c30d8131144a287490e85a10ff217ac23b86f106f21b6c9b34cab8dce3074149887511a2291460e86e70ede0a4c2f184771c921bc260ec991183a1fbc4574c1d983a28e45209363132209645068cab146a3474764877b0efa201c40686e725f64dcc32986691ce2288493690e6a6e72644655877d0ef628d468e8ec925f6201c40687670dce01844308bd707b62864155822506c54bee12c8a0d1396)) (q (ReplayFast.packedGroup 6 0xe447c244d18f3644fa235c46b1e3d0dbe2c88eda8527025c8aa42598076455a0f6c8350c01044615f81ec813f0c0480b409d8b0e136204dc1f32489026605d8110811f145c2c0851a80ff017c00a8013002e25da03ec0db017901ee02f8bfe80c300547ea405f86de018450e8259145a017c3a287490e821cbc51e8a111e0628e4518831b142a08dc12f81f90e0e11dc24f85071489017e1498a4100fe01f403d836f20ce018450e8259145a0df4197805f131228840478617144a238423b8cd50ca635dc03f807d00f60dbc8338259145a07e437f8c88811f0dbc51a83af141a01fc03e807b20ce0df41978259145a027404c80cd1a0a07e4382828f08ee023c508405f80c2287404f80990a32017c26892d51449017e51a8259145a018450e8ba9013e026428d8477148a01fc03e807b06de419c1be8519065e027404d805f230226441d7860b027202fc077834f003207e496c4a4580fe01f403d836f20ce0df45108a11075a023c99292fc946b09645168a3503f235da51ac259145a0a4c520807f00fa01ec1b7906700c228746d68a21065e0df451a8d05141928d612c8a2d00c228746d6836f0c3e4c941d58a1119ca09645168d9114720c6c03f807d00f60dbc833837d23550a4e03f807d00f60dbc8338259145a0a4c1f9876f0e06272e0fc8062931328544c4499184b228b40308a1d0e92027404c807d183926260308a1d04b23034516493b893e17aa047c07f00fa01ec1b790671396023c4c485d70bb220c4333866b1f560d3a1b7c991147a24ec1b7893b06f6018450e8259145a027404c821f0e920a3a4c8c99114220e1449d4a19885e3bfa49dc259145a018450e8a1916f62ee4520893b0e921d045088a39142a348a49dc259145a28d449d916d14222ee45208a1916f6289441e883f10ea29145188403084a08dc9b74bb99432289412c8a2d00c22874149876f177245b43808a1108ee127c51086690ba620f441f8831148a28c411b91c697730a4c3b78a1916f6289412c8a2d00c228743a0872f147228d441e8bb9261d286612c8a2d00c2287450c8a41052631043b78a45107628c468387490e82284451c831b046e097c0fc870708ee127c8c38a20943309645168d391ac22884470847719aa194c6bb8259145a087c37f8a1110ea0f6c2018a19189a27e45228cc51471358669c8259145a018450e849f17524bd42f5861b017e28346a1c1d3137134e612c8a2d00c228743a487410e5e284451c8a31063608dc12f8a1503f21c1c23b849f144233543298d2390ea0f6c20189f91431341e149876f00c2287412c8a2d0e02341c24f8a209a0f096451682930cd21dbc9678cd499c7006410c8dee91470fcc031c37d1a4501860308a3d00c6341c6bc88a3148a027404f8259145a1cfc6e4882492ab02fc2ec406180c2289441e8954934b19645eb495592aa210c0318d07013e027452288a91b9501864aa884300c6341c04f809d00c229144548dd5104d01860318d0704b228b404f809d19c620943958a31096e34e44d280610e3134e612c8a2d00c60274683809f19c620943a18a110e5608dc518406180c60964516809d1a0e027c412872b1462018403e807b00fe20b46388a350d1e1a44591876726d63cd269bc9511649338e69b8062934b194c4aa8a4100c6341c04f809d17ae28646b08d3892ab018c683806108ee25545228d43198925560318d0700c201f403d807f134a338c43a840314323594599868f0d2a1ec479a86490c9625cc23889550ecd338e6208b7a934b0964516806300fa01ec03f9067134a1d0c3958a11146233462128cab846e49ea4d2c259145a018c6c88a3d1a0e1c0c0fc8c4113493226668834a934b2dec655887480c736ec6c78a1500c64bd443788ad106e28e46c78a3100c228540318dbb25ea21bc45685a108ee438c6da406384b228b40308dbb0932285403f8063134a14dc6718dce934b28e45208a3505261de43bb8d8f04b228b40308dbb0932291450a85a11b9e1ec43b38955134a32226e7ca4114720a4c3bc87771b1e29142d0806108ee023c4c4887f084e477c644866f22ba13aa6ddca3500fa01fc0308d8f148a285403184e109462c8c99e87ea9b1f20ec5188a390b42018423b883d21c6289264ac1cb192935e612c8a2d013e02746c74d77942a1c0a6b5c8610da60b2c6b1c02b251d352e34a86590da1350e3298b7b25ea4bca69dc34b06a634d619a80d29a270e0c1a64c9781820d3a62bc1f923e5306e4b98648977301f403f8a450fd61d9c9a58764873b011c1ce826480c30184470c259145a2854380406184b228b40308a2511c228f439f872d147228c468984b70d364b2a470c061144a4b544704a15927628d2470c259145a238451a870712770964516876f0f1e325a470c93b108613843ad8259145a087c6a18061144a28c425b893b1472168412c8a2d108613843ad821f09de28d437d81f900fe01f403d9067108647cc19783db069e23841f98a4091c3096451690930ca6238433c86d91836047c506493b80c2289451884b704b228b43f787431a0e28441c6893b0e0e07e411b89cb13121c6438d882d105e1b8c7f690030f86463c4ba493b84b228b434d8d6a80c309645168bb914721cfc3a18a3d14220e345dc8a391a0e0964516872b14621d0c50885ef16f624ec50a870703f2) (q (ReplayFast.packedGroup 6 0x10b4592541383921b4c0d58122a7ab00549ea54118ee21bca5a0cb8f16ae17645a085d2a81f10243d08870a81b0cdc1b184031551502e8cc89730c9d502633c8fdf10de1e3c5e781870322501e8cc864f12e617aaa02c82710420be41678743064d500e66a85d30b6e2b42a00c74326914ffe19f8832a7fb1fe462884eaa7f7184c9f980e70bce15846fc8cd727f3086c1b2523583a2074c91a53f7918e01229fac61325854fce073923a9b5b36b422b53f18ca64bda7a1c1451e853e261cf8f88a7df104428a53ed91424ec29f5c05d12e21e129f4c16100fd4f9e3079204a7cb23ec0a553e383a60fcc59891b6a7c317a471d80eaa7bf404c52b53dd8a6a1d929edc01713054f661f98452a7af0bf441353d58026005c4c653d3920e23529e8c53525894f3e00b8013002a273a9e6c3e121654f2e2b2806ea7930f6c1b24329851a0a2c16b8328a78f0e8c0238260a78b08849578706a7870154310813ca7831f341918824a77b21b49de53bf81c60d7a9dec35f01c62fda68dc69b0cd2218468d8be6a777197c31e53b9903620341714f698b6e3da29dbc64b0c92056c911c52d00dd2e6e1f9922308a62cbc63682c5251205ec5cd53b5880a39ca9d9c3a114b14ec66329333275f21c4437868119ad35be32a8d6ea75b0b4c15853ab84261c129d4c21106b94e9e439886f26671e7c66b512fa2324ccc89786a98f721aa443e512f8866440c89788dd25494cce88c910311022fbc35588dd164a4ccc9524baf88322eba9d2c419077d4e8e1538014a7430cdc1df539f88322a629cec41f077d4e6e1eb81b902cd4e6643a9397880e4e56202806ea72721cc4378407179d2fd63a48bf4a72322849c68c65080a37e29c7c7711c5d4e364509296a7170d749c4cd1906c5319e43f8bef18cd4e1e5448ac514e2295c7428ab2a5f30b2c97c51f7858e47da9c2c385067208bc8e3538382ce01bc0dc840527030a7c1e8537f8f961f340094b4d81b649b202fc05f16994a6e02f929aa543017c95052a380be4a8a957c05f255d4ad602f92b4a52f017c94b52b180be4ac2006c05f001945f602f917c99af017c66b4bcf80be2f3a8c8c05f232139d602f8e74a2cb017c8b24c4980be31225edc05f17b5110602f84409fbf017c7ef49ad80be26b2771c05f1dc5318602f8c609dbf017c76f4ef380be3bca76ec05f1db9005602f80148027017c009401780be005a6fcc05f1bf11ea602f87a89c23017c7084e7780be39da46fc05f11bd319602f8c6497ef017c5fb4b5380be2d4a5c1c05f17052e2e02f8b8a80a3017c028405380be014a5c2c05f170901be02f806e969f017c5a74b3980be2ce25a8c05f16a1485e1eb83d10372485a9bec5b90b762ca29bdc209171a0b2c1a5537995d6047458b537780be01840098017002a010c39453758f121da29b9c05f0cf619dc037536f831a45da9b5c2dd04514d9e02f8cd710e24d8e16f8362a0b3017c00b90589baf017c35c86bb1bad4d4e64c8b49066613629a5c05f1bf21eb29a4c05f043e45b43828563255d4cf62128b10a67732944178374975f0e245d752b380be4aca99ac2dd264b0654209530f85c20b7c1b2510f8da24334887530788322eba981c05f16721d9a97ec05f00de2d4c2948648a5f7017c2038405079601bc5a9852d0c99417e02f801720bd4bd60c48c889cf7070473d52f3896a165c27752d5943a2352965c6770c9d4b2602f8013002e2c62962c76b0eca0c1415650ef863243ba95ec05f002a004c00b8964a52b225c3b25285883249961c48d80a4c30c0c156524580be19f433f8cd71ce9488602f929510dd481602f849f207a1c043828e3b0aca0b7c03751e78b0e11cc29b51c3803a14c415751a582aa192a8abc0f3021e2dc45414e259b1a19542db87b31c4932260db8c88a2ab070480b514582fa2d2289fc15b07ad439e1518766a1c30ee431c4a2d8e9e28b280bc1b90c953fee11b823d04153f561fa8fab863211422cec59d090a13aa7cecc7911aa237448389d123b12ebe1f1833717ae4c348818eff07820efc2a8817518f2003c0f38bae9f0b013c3124f7f943a0dc41b98833014607ac5a24f6d8c7a18d40d392049e3f0a441714ef1845a4d1a76dc5b51e5539c608780809cb706f405e4e499f3220a213fc05f04fe01426eac57f20e1374e07e8a489b9f04240404dcba2b62a326ddc2cf064d02c6058814a9b6b1dbc6f44dad839642ca6c8c2dd07a115de440887d0c6a0bdc2bb8c669b1f11bc62e4d79866e29f26bbc5570a7135be34886d09ac30df46564c7795462a745328c77153d34e654e820714c9348e0de843c9a3f1944324818902c9341e034868c99cb2a8c3b88a9c991302ec0b24c1d949229f45ffc3871add2ee62438d9c9753017c009914483d32b1454481e914ad2d062dc820116812dee15283d0967b15fc2a985ae948b10443288649031215843464a4183ae07640c5804f027928f62da927c9473017c00a80170026271251ad01314bd28c60fc8be8945b013c1464a258612018602f806094431dc456b87c915b1285612a8a1482df0d040b747e5870e4c1a3f1c05f030a01ba344c7e301161f92342c68500d61a2250ec82f2509285643c83969423009c68f4a0d804e2cf24c8c03b1ed905be43c816e931300e47ce45238a464af2470c9b31efd18061c9922089b3) (ReplayFast.packedGroup 6 0x5126045843c9d5f3abca2487212816058ca778649079621d48aa94f70886489c04582fd01061244363883f296620e4a7cc8a9104e1d4aa7bc43929eb2cd49ed54ef92e611c40425449a2aa5124222944529dd34e669c8a7ca9e70e0c54954f18bce538ca0554ef8116306aa76c46f09ad53aea59882710a222a2a24c89928913b065458aa116123b048ea54e9874a0d7aa59c5030ab616b2a24ceaf281606e4a7186490aaa11c4a5954478026007a757c7211d5e511c2089448a88f1044a5a8b3529d13abe7578411082e10e4a1786489d5f1c84a238411296a11142088b351d5e51f4a744eaf802e004c75784a8a9d3005ca73c013130553969248874a9c3061c644544788221924a708899010e022c20b94470d8d538e05c94aea88f1a3c41f88810d1e511c588548fa8b2523aa70c2fd0616535c4138893087d523e5848ec1291d537e760885ea9bb456c58654dba9822c2aa6ccaa7152227f453c54d78a06156c255548980d601b420947218e42455400a94b92911535637e94cca9a70fcc54354d1842a0b8aa44d4890e4225cc3249155002a10e4a2254898e42455400a830300f6522437e81f68c07180c26b54cf90be2a741f48a86a91352e40439489003a0064a058165295e01aca59d4a309495226390801d2966522437e94c9299a00540b081c10c9a25cc29682ab09461d9c39787410fd5533618394cb854a07daa64c43908760052a44d4b30e421044a448648a98f3b0458454898382005421c9488a98b2c2c5788b0929872beca5bd15b160952ce39094b70dfa52cc4b994b9002a0704a5c901700295306440887f28ce1ecca3454bf96c2291aa5dcaa5152e47ac52554b986160c0c3b354b3a96652ec0e094b8a97b29ec58a8a93073229ec5b08b02a97719340aa94b9802a01ec18181f6a96f0074254841100d652cea5994b5838206e432654b38032059432754b1a9520e5c5548a9d153e456c55154af830a0592a56c747292d52ae3a19496a9530e5c55354a7842207da65dcadf160632ec55e47218e42529604580890879528e28385e698570cc461554a1827a04fc0c580eea93f2a7c9ef8a88a93b2a8c546901314b5526e56485b515b152668c28ac6a92f0e5c55054958b6a2b5aa30d46115bd524e54c85b5152d52461589454a91f1bc4a46c85d291719a4561547d8d721932a17c68f28691c86045942f23320f3c39086fd0e861caca2a4721a85e0074390874b094a1554a3e54898d1e4adca21548795e25216a2c94838dea2a2ca1ec20714e51c86390942f082e50f4a41868f0b124adca1a5483a85e46641e7801d0c92149429984a50e6a1d3c23b9482a8ff51fc0138a3313ee2e6c54550f1a1e22962a41c08b04a207dca40c1f928ff5164a29c6f515e150f68cc815b0112007459a8525094a141c285874f107a01bc0eb85e71a324b34372821525691c86a17801d0e421d2c39f84a68e4350bca1e872b0e42514c3598840a8b72c5c8c28acea8a750bca1e801d0e82128c2aa872b0e861bf4045945b0c991c863a086b90faa514c390547da56e192434786b9288551ee37a8af6a8f30c9c4548826a8ef1d1ca2a53a9874e4ea2a3ad447160951ce1d3835ca8e32bdc5808a7922e22a42a37cb170d362b72a36d46922b651ae34d8ad2a8d31a6c56a546796221a6c56c5465896e2b5aa31c4b71569518655e8acf28bf33cc581545d95fa12dc55b545b879e5152a2ccd5515e1515e045945584a207da8c4d18915bd514e37e808b003a1924325883f0a4a0f3c251945183ee1d24128542fa85e512aa27c69b15ad513634d8adaa87f105ca1a943f15ad512e045808908855126a228648a88f447c58554458d1e510e20b9434a87b11dc208943ca88322b4437543f8d362c2aa1ed2b70c92193c35983cb10ea50ee5848ac7230e2b5aa1cc35d06c60e9407654378e3e07daa1ac881161550be35c9435106a50baa1ad4350a4a4e62a1ac64d079621d2a17d42f0dfa50d48cc849f09420f3c1e5815b10761d6c0fb806f04de0b8aa1ad42f0dfa1ae4045883b286a1d2412881f7079e192aa1ac01d094615543245433872a50c61978b608e431bf400e84a30aaa156c3268593079e136c39081f6a85f50bc1e59198a85f1ae441d87550ea629148cc849b079e056c037820f05c609bc0fb542d880e01baa14c55b0945509e0ad819107ad507e43c8013002e1ec44c18e11283e0a8c037937328413dfe3298013002e3dfca11cbd712c93dfe00b801303260654a1181890ca601a40b6806b0066254c49692a307ae105c157942727aa20f44e794290cf6273466a8ccf0b6a218442e8c6d07ea153c46a8c7911da3dfc003845d2857324c06854298a6e349494a542780d206540c483d7055e01ac95184170ca6005c42e887f11021dbc3d8868f0eca14dc43c806b02b6192c22192a2a84b2ca41b8542386f60e0c1af897ea843056c41c864b0d1e1adc304860500264164a11942107a5508e009803d07b64acc0c6819120ce179c09c832f139a47ac93f542199da4f52a0fc2a305520aac41f806b0a5a507ca0e87650f22159459c864f02c2058c9ea801700fe28e44cac99512d5507e29682a30d66507c5ae93b6a83f14b415182ab17aa1acc2c78163276e02142b08474a83b01bc2968edca8371d9c3c58e7728334acc89f5417836e02ec08b54158856)))) (q (q (ReplayFast.packedGroup 6 0x1d942c887eaa4df176c9374445888a10faabfccc315313b063068840888b3b04390889b106a111244dc64111361d92ab1caa51a8a2a3a691c417087a348cab181b302720a0c09d5561a49649fa222c7211d8254a4ab08444aaef0b4c1b14445907a3b0422286fd0e42158462f926f0a161cbc3a487412af652e4329841708ee0eb421e8d23036604fcabb8a9714d22b247b28a80aaef3b0cabb557d871a2d82abdc88d2a7e49143465529803614d4a945579959e2a4c6378a60aaef33549384ec1aaee5114760557791323b02abacacd0b6a2b72aa5d53f0d1954be041952e9d831c84aa58ec0aae72c2ca9b950502de33545405543959a335456e553f832606541b15449811254fa760c43f1d82512441a883b0e424dcc33c85e1088a127c37e86532a861d6aab8cb092adf2a2c6a28aa0aadb2a6407e8a4aaa87551420b843d06060bf417183db081e0d841d29546a8935514aa19449296555ae4309558aa87551421e830b05fa22344134ec1888a1bf43908c5f24de142c39787491d8210faa9bca972926174aa96c1f7010553d654b8acf02de2a02760c56121763b045a9867f29ea551421e94e30116550aa7ad545082e075c21e808b06060bf44b982e30ca20f6c66b8143191249cc09c832f078252eaa21c5d3287f2b24534922b149d3b062b090bb107a1584329841708ee1a345838193032a2c2443083631e0649c466a8a8b07d22a5a757c591002d111675787211d821904a7a81c1287e111444d88b6a87f317400e836f002d3b067608eaf0e4250fca9b85e1092255acab693732886022404381bd037254b4aad554195ea2bfc36d9540aa5b54b47ed4e9785423a5c00a556d8e961cd4420550f872e543c5f38a98aad71c84757943f2a6e1244ab0c5e12ac155a600a955eaacf55a43ef80152acd55a67458fdb2acf28e4009896b2acb34c400f5561a6e6225cab05563aac62a9c5898a9114be0f74925556397ae292c5528a7d07e6492aab0cfdb252a52e4322843d1a46556aaafca39002601fcaaec01f1b8a25aaaadc0bd010152fea4f94bf16ca49c2aaccaa7160239fc53c555597ae2a92a99cbd7153950fe2b0943e9d8320f475787211d82070432094f508893b0675787210ac2449476085070c1a06f4a21d4b908893b062b084ab21d219ec2ed95529d5f3abc3478ec128854f5e18593d6a87f43a4a9984a49d5f1c847578561224a19ec2ed8ec12aaa50faaabd44f11015556aa9860d12e606f4a9f55538c1a32243284ec191323b02aa8caa71602278453c554f802e553600a94e69d831c84760954b803611c4a944ec1aa8a1c842b084a51d8210f2aa4c83b28b1551e58388612496297aaa2c0890372550e4b986509d831c84757850326e619e4185830305fa223441d8835104e1d54760821b05c60f6ca9e554195ea2c4c6a98b0caa7b531c42f8b089d5f1c842088c5d00363abca9e8650aa7f022c222553d91325112a9dccd5158554e66f68860aa6f31742089533803654a67578650a6572c24930d4c710b9405e42e8b089d5f06240dc81648e43105c3908eaf24c24cac37e94b9202e12648aa95292a66546c0429530aa6754a4a5c8b67276e192c04282a307961d9c17188092a5b1c743f55529913254ca80bceaf265652e49308721082e54a480b81c12a3654b42499520aa5b405c0e08eaf297254a439084172a1a1d942c880172a61405ea948eaf265652e49308721082e4c145b38649202e02144c6950d0e5e1d0403f8bbd003d54a644c926108763abc99594b90dfa1c8420b8477260a2d9c32489cd010a14b4a86883b107a42ec3a4807f139e41644b385b507122d842eb832f017e419ca5ad2b306c54caea9694b522aa498499595292a363abc39084172a6e1244a905537a1d2193c1e7876aaa5b52d48aa9261265654a4a8d8eaf0e4211dc449889b0d722c8c3b294b321d220ec283807f10de25ac36d8a3912d6105ca96532ba4c23abc390930516ce4edc15195370ece4cac4c655379d5e4984a99d3b70546225c3b354b5a4c23abc3908417082252d496d86492a661d9444d8591002e5482a9ac74b0e721faaa99c30b1646020a930d1551d5e52e49308444aa63004ca905261a2aa3abc39088992972192c74c816500d249843b38897088954be0098017139a1ad4a974e999d32004aa97d187139d53dea8694f7094554b600b80130dea1bc43b8801f104e1d3c1878967040e419c96190f312f954ae324864b21d2538ca515529a9723abaa93caa915260cc41a654dd95ea2c5458994dd15fd53de03692c4a9eb0c2c3b24eafa9ee3abc43a83cb28153abe3908eaf29ee53d424c9525a816548e0b18982aa432f244c654f58e4253dc20b94f5285e5472a8fc881131954765b394ef0c91546e009858925b554668c48b16aa034b6c4c154f5aa0211dc21c94f50d721ad400b801314724f3c8c389cca9eb10e4a808b6729de53d2a8bcafb0f662c1284bcab514e62bec56b909714b15456584951390c254463348ac6825304a4142550f95520cdca5e550d8aaa11c4251550b962e2c045de8b0eaa132a7c3d98aa2aa0f2a9458a816f151d49c69388a6aa9ef53dc21f5505953205bc541550381ba02f284bc4b7212d239e473898ea9ef2264a7b5501811225cca5a54ff86623fcaa7ec397155153ee5d6899aa9ef192c32481b912e6) (ReplayFast.packedGroup 6 0xacc18655d3883e2a72addca452ba21cd43a795bb2ab1574687484a50ac21922ae7cc4115b9573620f8aa6ab97107c55055c9a85e2c22ae3c3b106bd57161038a90a9e353c466295c38cf23172a78ce970a0e1d3ca7855c18d721aecaa755bd80260592a78c83b2b7a1aecaac95c12b3a53c2ae0d42f2ab156f6aac8a452b77557cacec6532a7155665538b1314f20e3420c9558aabf1924a95808912e5536e40d830ca85f37b4a894e97907643a425284a70eb201ac2ad856125962cd48f8864902ca004c3eb83230e43222c4134445826e111460e832f0e42301e1f18eee8e432a7454a8a99180e2a7a222caf715762c046038adc83d31c842b0844503d23a5c2388eaf2a8a536c37e8835285e110c32995bd07b610144308b08a9b7111474b8eaf0e42194ca6d8679265611140f48e971d5e551441a8443108a5672a6dc4451d2e3abc23881e90e421584255874b106a50bc329932b1b3710146cd542f882e01bc0ad942f0ca13a5e0f484450e42158487894db1d2e1bf439690bb26e620d4ac94e97a9b61c842b081e921e2111423b91250952129433c93730a061ce4ac9843908763a2c74b955ea9b71c842b081e921e2105cadd872d106a20e4a6d55bf802a260aaddc7210ac207a487884450ca611dc25484a50bc219e43a887392b764acc426835eab77531c42e9470a1e31cfc3a584a483d31114390856103d211c42378eaf2a8a43c437e84932b762d4c2028fdf2b7a005cadf85b3115a56c44488592ab7f07a42228eaf2a8a43c437e87212b762d4c20295bd198e110aaddc1e921e212642228eaf2a8a11c439085612b7556f618182fd05c556ee20b868d02b6194434795b1286956e6328944583121a32878c44503d23abc390865321e2511433c932a9d5f11c43b594b916460f3c32881c11d5d511639090f1088a194c23b94452b722d4c20288ad10e156e641e95b4ab6f20fcadacac719aa2b5aa22c44503d2551452294452b6310e435c8016a1e307a423884450e4243c49b995ad2b6156ce1c18a86ab631c84878867908ee194c22281e908e211bc9b984912a8a56c4454959d088556c621c8dc1002e20742c1883b0ca21d64a2c83cf07960b8c0fc821b290351ec37a8c6d150d43c60f48471088a1c848788b53290256b6151876aa90343c4222872116a61584255873529ae07a4237847108ee55142028dc108860c0c17e948105c543c68788a44a9ab2b3c66a8adea353164c00b50f1888a07a4238846f29ae37040e0944529722c8c3e580169b8310e421d80170d721f542c941e9888a1c842b0841724de07a42f093731b8246a4ad595ad093e1cc4ac994db21e211143908561011653540418163017a18246af55ad8e4207a46e08561235256ac22284a50e7a19e49b986532b264caa6a9caf91622354c58b55ab8e861d3c25251a9a352370439081e926e611142b095ab093e1d6c41f95a92b5a56be221954583825512ad6c08b010e53543638d5f010556ae390844503d24dcc329867923521d5499595a985461c743b355a79e0652f6545943195f650c4539544395260cbca5e51a98e4207a433c94430e56127c6e0926f1152567442090f1a1e246a4221559d811652cc9eb55618dea25aa04cc0990c19510e3908561094a1cd428191251b8207a433c926f11524f5c8788840a43f1dac3b385330f6221fc9ea50f1888606f40e0860c9b831c840f493730cf2178433d926f088a158420b84390876075c90f86fd093e52d4a2187310e8616cc41e84db1b823a5c74580131752419c51c89c1007a55826e0d0f100a60a0c545813b06fa3702878ca8b06fa0cbc1b9837101e608b409c83af050a0c3c878544383d2487c24f944310761d6aa21c72103d211149b9959b088a1c8493781e90876487c24f80550cf6075c2f085610dfa52d41d68141107a1cac23b9096a43f1c840f484450cf610ec0eb843926e619e42f0926f0ac2105c23b9125094a142c281883d2b3a0b7416894432b4e567c39e827d2b4a0504745927f20ce487c51c55a785a20b7410d95a6a8871d3ca2195a786be0f5c1d8941724a15676a5a959c9d171ae43ef8e8aa8871cd43a783ad02823b0ca2182a30f921da4299801320ce01fca18905eab3b10ec21c84172b3a567c39e95a505463a5c3b387df00262ea48338a39138255861f981392ac15696a2c95a3a98e56863788af0ab3f20ec3aa559d8e6a1d3c1d681412886566e15195998f921d9aa21cec3290a2bbc5379431150d07a6390926f088a317462f86fd09ee1cbc3a081e92885565e14f8982ab2752e415187670ed6563e29987eaa8873174a21958f29725604ac985330ed656561e78650ab2752e4420860d037a2ea2ac8cf7f1471563eac4958d96a61014ac5c8ad1fbd56263299587961255ee6368a8aa8871584a9f868d25f722b4006489b96a610147ef41e98e42317462f87410e921cbc28586fd24de11142b08477107a07a421c832b11364becabd83ad28854bee5a992fb05460b8aa21c43b0872194c20b868d02b6063c32892cd0a66532400993cf139a16d4a21558599aa27320f4cc5d0876158420b84772b0a07a45a98405111a3f7a0f4c3ad0ca61a340f4818f259907a67618b09288620c40f48b6114e556162b0953f0d1a22340065583872e393e5328a7d153e2a647278a4aaa0b541456f55818c82)) (q (ReplayFast.packedGroup 6 0x1d94182876aa1872ccc54e4d53a9b63a5c23b92332c1651ec347955d2186354cb29d63d0f663594551563d9aca2a7a861c87d1aa5265600989949aa72be48618d52932b28e403f8015132a4f52b1dc29d2ca6020aaaece9729b648ccb0587530a0e51ec27b85031d16585c24d86bb2c7a557432993730c825944b1d8a38aca31f8477e555d9d2e536c919960b0ea6141c27b85031d1651ec35d9617093611dc2f3955d2ca201bab29c24303ed594623b96372ad1593e6898a86aabb037caae964d8fc253ac041563d88ee593432985e12c7a4dcab26c5e701c203a4037955d0fc23f6c041555d947201fc00a955cac8b371400f561798ba12a4208806b00da585aa3dce9729b648ccb05947b0ea6291424d85072c5e194c2f093732c8a58ecb25cb0f16022c5cb24d5cd1779591e10781f6ac8b086c1b183db05a61d9c3d888612c872a9c5998b16ac83075c928563f810e1facb00562f8c9214cc2f3952b2bea559e04387eaa8f73a5ca6d92332c161d4c522849b0a0613dc2858477107a58bc32985e126e658dcab3819928f61ec4b1e963b15ee270c51f8add16022a4436d86f5268e07e4100822d047e1c544c880a101020a840fb563d84360d8c1b083db06f60e944308aa714be1064836547b83320adc3b38fdb2c020b4c16882cf04a6020405e8363050a028407981091af20deca3d80272c762a9c57b8a03147e2c3c56e8b011522297c9ac91530402321c3b9899118f2460c46e563bac723ac46988a9cac732a8c6a28a8cac6f1f84b1ac29d0ecd58ceade962b82be0202a3dd62b28f62bdc36d8b00ac5758ac54e8eb115e558ae37a86f70db658aab18c77123a958bea6d864b0c9248ccb058e970ea6141c522849b0a16179ca9595f50fc602e40d781b70f621d8c040820f03ee08b4139826f027e0b8c1ed962f15ea4d1c57f562f8712239cb178af7268e2c02b17c85f19ca58bc5158baf15e558be9a3962b8ee22bf2b05c73d1d1a567c87484a52ba21d94965806b0fba06ecade5233a9b63a5c23b87552b3e58ac2f0937310761d54b05871d0ece0b4c919562ba9b63a5c3ae87550a0e567c41f849b08ee58ac41d960b0bce0384074871d1d9658b67ed806eac57536c74b875d0eaa141cacf849b0bce1c74afa560ba9520e5c6728a9d1a721bdaacfce8d18ba12a4208806d0ed640049d192c4aabf475454554cfa98e2c2437894cea933531c23b95b51612522c378882d2931536e74b94c72b3e536c3299016a9b7536cb0595e32abd58a6ae5887eac4f086c1ae562586be09f41b156239592456c56254dba9b65886329932aa9b7582ca6d85072c3320ec3a9560ba98e11dc253873d28b24cac58486f12915567e74b959f0eaa20fca27d44f161557762c58972a89f513caee559f9d2e567aa6dd55f2816179c35d94e29d2f536c74b95c32c32536ca5f85071d2e570c9a18875100e582c24d90bd19ae0644b0fc40d2c3b0b4c981550f884a543ab0dc2d10ecd5866ad5874f00d601b42aa95d12c2f193c76880192589584e1f483c4ac0f179cafc853329d6580c14e801327aa01fc95e896713820e5c9618ee71f9d57de2178b60a9d74e8c3b34ec181161b1a74bce9729b611dc760856118ba17849b984a52b56140c39a9607010e53acb0986450ec657dcb0a8081017a281408483b0ac2b0854a2a5613ac1e02040af86512c2306fc05e560f85421daaa75c8a929d5581e45494eb0f9a4dfc3e58015131a27144b389651382581c1f1839f083e4a32a75ceb7104d3b0674b94db1d8256ac3a7806b00da155425395d10c9e57e48008ed100324dfc3b482ad0bce022c19194eaabe7400429680872c02192c0df80bd2be651e2b00c15502be57cc0374ec19d2e536ca5f873509ee141cb0090010822179c760960d8d6e2102760c64b030a32247605601a9b652fc39a96010f621f349bf87cb002a417c03f8d0312d55806a6d94bf1d2e141cb05849b0bce54acafc868f0a665802b05c4110ec958261cb887d155157de1cb95f6ac0f1f349ea8d65257958063b396012746580c14e9605abfe28e2b01c06f055a037c041560181d203840378fdb131a35944b255f98c9257a432754bfa1d21d643e387649d2f536c74b856110761f2462e95ab2ab222dca6d8561224a12942818e8b03d220ec41e87c918ba4dcc7ed95ab0bc211dc44e8ec90ece191414e82d105a60d8c6bc95ff010202f407981092bf23b0ca5f8419154957fe009905f257a416483395fd92d657ee1f18fc2abf335e47818cad2bef2a7469c8bb1153d3a5e74b874f0a06141ca6d87c90eca1d9c29684110bce57d4445882705f236eaafac64b2a561f8c05c95f39fb60202af8d4e306c557be6388a9eabdb2b745808c711575579e11e95bb968a44126bcc32f1af153c656b95cb17cd536eadd95c32bae579c28395eb095201b4208864f00d63b4400c82b30e6a53c43a781e9049e21040dd86b32b7a21bc40394daabd7502c85e95e98376538aaf3d5bb2b86575c34794f121d2193c43a814307b6308455495e5866e3bb2addd5bb29e2578e34795e19daa2c2aaefc38d14e55776ae5943492bf0504504895f0279576658595d92bb72a9c5898add14be0cdc2178ee716c957665838ee7207e239c5508337085e38245998f63241a41e45f783ed1cce00dc5a555d78c92557c20855d5849e) (q (ReplayFast.packedGroup 6 0x107c54f5607961657dea8b9628aa33513458a500ba0162b3a60dd65310f918260948d130dfa182439587431836128401795f72c121d9ca7595190c9600bc36396090ece1814b0356098f9a4dfc00a807f257a4f5482f8e95138157de6898c1b094204a4304872b0e861d0437e95f72c02583432555f7810e094480087b10ec657dc325868f0d6e599aafbc15f03ee0202a96c8a929ed5466b3a8ee3053a56f2a7bd4050ecd51ee599957e9837344c30487412a1a53dc3b2876b0f9640049d146098252344c37e860918361cbc3988e8d2cc24e2ca5495071e060e5c50b8a7d155254641f984252519306e09486091a261bf460d875b2aba1284017952d2bee51ec36354e181ca179aa3dd4e10c0a004c2f3923301be51ec037876305fe0b8aafbd52d0c96538400981592ce55386b4894e0aa5b54b4420402f8a6600ba74ac337071a57da60dcd13093e04a423b8c1b2c1214cc74a56098252344c24e8477093e1d2460d952d0c121bf4b49868f2d2a5426a7e83972a125822b4ac35d06c60ec407180d900de59f414e8eecad271274a9684f70a0e1bf4325860d017600fcb48d3a31dd900b6299802cad131a6c54c563fac7e538ab39c06f053a0c7c1715661aa1a4004b30566790fa2c0c56f907315795576a8684a329ee1d943b5923300d60064aae80890fd5182609483db1a2611dca4486090e5e1cc441f871d0ece0b4c03781870c961a3cb338aa514ee27e45865667a07e5464ae7d5cf162d546661089c715522ebc5884609a91204a468986fd0dce11dc304875b0946103ca4483db108254b4a8c80e118220d842f3837b0c0a192c74c818705ca104c15b82d30ece1ec4b338aa516662c52b33c8e72c8640fc42f88610aa219bc46c8b4912de1e04b338c21175e2aa2b33cf3d207e1b249468259035a13ac59291dd1579546692491992a315386041967c8c1352240948d130dfa11dc28384f7093e1d24aac8c1b2a5a5384b3886b3081e0f6ca8c8609002648cc32380bd01b23b9cb3354e18c965384306552d811258fc35b864aaa333bb49d182d32ce53bb63b38a252a5a1faa60dd5192982107c5538a971a362a62094cd13025221bc43a8cc52d12306cb47883d111619242aa8cd7107611dc776946595f62ad47a2946509d53bb6283850b093e1d24776568f8c96193c35c89729ddb0f6c9398d790286061ca71941703ae3bb2b44c12910de222cb44568d878a5a2e1df81a502995a26094887510de192c32481870aaa01bc169888926055a1e05184b509622ca2b41c91520ad52ee02983af05093bb609c8eed297559fe56a8b5f14ad47c63ff82c50ff1415e1e29057078109be0aa806e825304a435d8d132cba306c41d80870dfa1b9c23b91f10c9615540aa815f2c0201bc04087b10ec60adc41e81f728aa08b4139826f0e920b8c25183db081e0d8407396832cfe5a165878b0115ba367c55d568395722bfcb408adaacff0e24473967f152a2a7c54c9681896e1c6ab3fd03f2212217c430855100ba25c49838780acbf2a0c8c38a8098371aec0448c1aacbb1aec04491f10c9615544b987c92c01593600981591aa758dc03741299a26597c24f86fd03d2354cb2e883b107a3504094875a99eb007c4e789811b3e25da094cb37115e593400987e12c6e51ec3b3889d013e179c4c386470c4e33d409480bcac9b5934b3ed059002a4af451c801f125a254c5d756779756265ab2ed65f1aa62cdca598d130dfa1f243b3965d0c96222ca02565d8f921d9ca7596752cee3b8a6a9cd132cbe127c37e940b0286538c2f38d53107620f43ad86271822103c1b18c079af22c246038aa09aa7344cb2f849f0e860154a0594e30bce1bf40f48d530d6a1ae431394b311162254a0b88272cba3b8c19095bcacbb061c0c183632bcb0eb409b4d53893e1d0c395940b02861bf423b864912e6596c41e808b04a25974771816500320ad49dc83db1aa657945534d5390c2354c4188eeeacf712dc65255ef953210649384d5395ae59ec3648d532bde2a52b3dcd53152a438c54f5185802a28e48c289ccacf311dca1d566b958a2afc6388aaaacbf344c23b883d1076572459b965f2cc21d24b355677ac6e56f2b3ac06902b259ce04182acacd75564b359671954a59be53b966d93c22bfab35c3892cca19a4b34cbd72a6d599e8cd9665943e268c5649307152d598e3348abe9a8335043245661aa1a53dc9198014acbf1d043e494eb29ed54be35c952f138959764b9808b00d2056415881f729dd596e4b995dd0d722272b0bc3db2a29580ea5d8a7cabeb4f4c1054e978bae05fc2e94d53866e3bba689cd532b863a5c43788ad1aa6570c6899001082243a428390bd10de02244b9852d0d762224afa559f82062642689d6031aa6570c74b81e92b3e1d4c283961710ea126c85e886f2a560f6c66b80bf29c60644456840d23321ad444782d905a653ac6bc8d13151e374e1be834c9a27344c5a68013061a08b41c4834d06ea374c5414d139a2625fa05bc0b7007d585eae184112c2e1922b2cc1d318d5567eb018d532b863a34acf952b2caf20fc41d86c6ac170ec450256039aa6570caeb8e972c06582c3479474acab545c43e562399be2972b05c88b10dd580e6a995c32bae1a3c41d95e0aabb05949d185910c99536e5619623159951ee919852d29d61d9c14e9602a467) (ReplayFast.packedGroup 6 0x4b6c254853f230a4adca1d56d3802a532c77082fb104d1fb63f69478ada31bd4b67caf715a6522ca9d5185939a259c4bb808312d600cc4a989c5010a020436d8669230a1bd42dc85bb142217640be8860a91f42ec0948c1703d2531496d84772d864adca4756c3810602140409568ad474d845a550bb825207a4a6292db0dfa5a8c3a38745217601540358649200220e44269195259a37bab40cb0b2a2e2ad457d968115ad5a8e09481e9298a305cb6196a308ee5b3641f943aa997532c00a56c982c256fab61c6fd025207a4a6292db182e11dcb6187410e86128c035806d0ab65b3cb64943b0c921accb6687ed1dc2020ab66c8a9280a51e441396cd01055b2696d941d256e1ec4b64898cad9f59743a084a30ab61bf409492db08ee192444a86b9111654bc4139405002a5b3617d81f6ad971f24a0e56c3825207a4a6292db2d865b1c58595172d932f2c32456c7a56e0214b62c76524661faab61c12903d2531496d8c172d82128c2ad8477107a136ca1d8e8b24664adc4e689cf010216d48c256c18dfa127495994b507a20f4c3f195978546565aa62c55508224acc37e83d107a652d40b187e305460a7ca774739953a29948b88a9e82531ce4aae95c32d7a04a239cc129106e04a439c955d298a1d2c87890e92d813b360458eccad5b0cdcb5654c582521ce4aae94c521d21294b60c5612d8151b65858b09160a51b4a3a56c190965a9eafc85e6932b020c04280811329531609487512d4e5574a5881290e7253142f096a9ad524dcab5fcb0115ee2c3c53c96b98f66340ab54c84d2d720b741af562fa2b62a72a62c5070e72179cb5b8739093604a428385e701d201bc070955d2d4e58bc41c8ecb1d9e3f6a39cd55d2d4e04a4253874b0ea21ce4a5881292aba129c39c87510e9612a462e96a7082201b4a4496a9044a07cc3b594c4aabb04a4aae96bf108a5022b5fd55d02521d1462f96bd908a21baac1d5171665557609487450e8e1cb439f86fd2d4e5574ac185e12d7220e4a8256bb9f662a9aab5c16f2ad62a32a82d4fd2a0a0e5c54a8a65153e2a8c25b82370f661c6ab5cc84d06c15aae6808a62ab075aacaae84a102521d143a3872d0e7e5a9cac196af154205bcb5a56b7abf2502c4b9963f8112538aac1c8392c7e1874ac156b595125ace4f08a62ac7f00bc2f3963f0c96015442692730d8e06d40df813f1c9e05bcb5756ad87162d92b55d55d02521cb439f96a72d5634ac80096ac9a5748cc0178d2aad5704a4b5386fd0e7e1cb4aae84a10e8e5aac41c96b1ad5e545ca3d56af955245bc58156ada816538c42585e6ad5714cc4258839109a179c1ae80e92c7e104c32582d31d9e1d9aaaec1290e8a1cb439f86fd2d4e42ec62f955d0e8a543462f86fd0e8e5224a4b96a9abf20d8ab53c835025131de63b8a7cad3f2bbc53889fd151153d669e8ac4a957598c56e52fb8cd22c3a69ec6691601344e1b1835d075203b2094cd13025234f433c8c5f0e5e1d243a094ab0cf2194c23b92fb29fa599ca7a839714ca2a7c3d985d3105a3402a55cd13025234f433c8c5f0e921cbc37e8477107a59c45a986790ca654dca558f031af257bc66a8ac514d210645b054ab88120d8c05f85d9158a36764f08a689a7b36746898d3d02521cbc62f86fd0e62194ca5587310ca620fcae78ceb2715367641d8d3d9b3a04a468986fd1a7a1d043a18c5f0bc25a7ab52caa517ae2c4ab4fc6532956194c1b183db10c25562947d031251d59a658b8c4d15b934f66ce8d3d15fe2c54aa5cb0d2a131ecca27cb33154934f66ce81290ca6344c37e8d3d18be17849b9944f2d36592aa27d69506c60b4cafb876719d649be3d896429a7b49bc2b086530dfa11dc27b849f0e92513caa594a91a7a1a3ca844d3d8c1a03cc6bc8f032c7259a45328d3d153d59a66a28a932ad73eb454454abad3652a2a27d6692a8536760948d13289e127c41e865308ee52ac5528b1315b636743a18a7707c60e1420c956a9b3b2bfc55c84b71b3a2c32a55c1291a26513c2f086530dfa52ac3a1955919d65a7aa55c1291a26513c24f883d0bc21bf423b875b0ca652acb42969f86c65a6e430967d87c60fcc53e54ab8ca60f6ca55840eacbf54e458454ab98220e244308aa715ba297c19b8caea89f158437e84770d1a20f432995372a863514a9f965ea81b2f5c5514609810259f2094cd1302521824437940d0e5622b2a06d69f160e04a4b4f8d130c1221bc43a940d0942335ca5588aca81b513c37e950d0946581c3a18df1281a1924347969aa81b2c0c53d839f2bf245eca068b60ad3f5a7c689872b0252510430456a38e3a1d92b50d6672d465a8453256a382de298c20f8f88ad4310947c4569f9a2604a4304886f2d3e1d0c456569f90de21d4a2783db0dfa11dc3ad88071d921d9c2aa85332a1a0b4c66b8ee3030e064432590bd207e0e5c54a8a65153e2aa453e969f0c26292c2128e9ead3f2aa44cd868f0d8e2a640cc8c7120e6433c25b882d0b821ef4b4ec9890e31513e3a088ac8c1304a46898609289e1cac3a18b0716165a4eb498afaad3758f4b49caa11d2a29caa27c6090252344cb49944f2d361cc4afb9695ad2a2c52b4dc83f0eb55a663478ed4ad2f02fc1b156959486271c5548b11175e2c5ab49c72f2c0d59ce1cd8a58accf2a8c0b78a8cacc32a9c3348a96ac13)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c3b38a250dfa50dc5b3875d07b65b344e2921f093e466c4e6521f81061d9c3ad87c9131a109490f5185864e209a285d4570fde1d742859525230a516409481e908ee5b4c3478d510c9e40049478859286a1d3cad584a70a7e21d48be83cd100e206cb6080150ad21accb119459110240fc57886f50de20b2443e8d3785ee27dc3c184291a6d5b960e891b6ad83090c1865623957a2c0c4e38a430d1e1b1c56f8cbb0ad2380c8678b78a86b1d748c2897d08ee521a947c1292da63544800868f28ae1d74285952503ba46140f484772c461d3cb7283d1054a00543598b0b286a2c24b609459207e2bc443e86f10dea0bdc3be885b004e27dc56b928f15695b96a2b96232b5601b44be81292da6354432796d982b61052b60c85f207e2bc43be89f715f626dc56b8ab51c06433c6389105015e2d12b11d18512fa04a4b698d510c9e056c800875d2a4a07a423b87592d820f4471a89e5053e532cb11806eada7515c3ae918512fa11dcae8874f290d515e09481e90eba4614a92850b28ae3544327815b0ea64004a2084771612537c1ed83d1053e0a9403780152c47126cb72450baa4a461409481e92d1e058428596230e9e43a459a80150fae0a9412183230619588e28581292a4a46143ae897d03d2588cae082a52cbb5b041e85623825207a4b71829f1b225972285c1292d1e056c0b09525003246143ae897d03d211dc3a985070a1620f4a2b868f0d72005415283d107b6556c202806f03ae126c0779417151604e4b698acb2c462b6aaadd45908ee568aa2bd45908ee5b8c14f83d1080a568a8c2c75d025225f423b86fd2a4a0064aad87430e820154b2e945710ea0f6c20284071dc65b8c8ca950d01de193c80083cd03ee461436383ad2db205045838a8b2da72b1c60f8a58a8af1d7437e95252ab61d0cb2e812928ae354480088410d6652cc45496d2acbb04a4b2e94570d72222cb73d4b32da5515e32496e312e60a7ca2b555b8eba556cb7056e58d6650eab71c6490c9615540ad806eadc32c2cb2bd517188d556e09495250dfa1d744be81e92d1e0584aad86490d72222ca65801510de38d412183db0eb6127ca8a555bad1e056c0ee86fd0dce11dc2aa897300de022c2b482b7053e5b34a2a83d1045a09543a483db160e0e245459371065e47cc01b8371041a06a4481903f08422372a92d525025154066a89500a97f1cd439b94bea86f04a49db8e8d880a21d23aec75d025207a4746871d1de53a363ae8129136220ec74681e9286e1a3ca0f85550c8e0f4c1ec82d300de0644b2b81bf2ab5595e34795a998424f52a0fd2db283e1d92a1bc75d025256a49db475d825225f4b2b875d0e6a1cdc87484a528164b6c036822b13065b8443a83cd286d5b86b2b81290eba1cd4ae890e9200225f439b92db1076260c252806d045609242b4868f0a7e2c2ca1a8a8b146627dc4db8b09287a10dc21a83fb07f22d2ab60c3db28791d76b2b812903d25b04a0581631076260c3ae873d2ba25b6e34796de8ebb502c0ad875d093601bc14f83d105ba1c7cb6656c1acae04a44be84770952129c208806d0e7a4b6c8008649045620ec4c182490d665104a1d4249a996092400a565782521bf4b60940b094205840b1815b00de1c7cb2b96cd853e07dab2bc0852cad5b06395847710765104b6656578e3e532c4c155c595f229ec8b88a92ab2f2c0c55e8adf1fd22982ab0ce29160950f65838a8b15e250f48f954c584d60c3297fd5c514f14bee97d8ac89c572c1497f8a7298bb0aac1ec497d825207a462e897d0ac217849b98d19a56638aca5a497d92fa212c4be883718ba179c070812912fa346460b81e9298a574441a88391d9625f423b812918ba305c68c92c303d2179ca6295d10d1e43a441a92b728ea1d3484b54c581c203a468c883509361d2c959806f2702265268cc6fd0942213495a497d8252305c62e847712fa141c2ef8d1921d21294ae892cb25b601b42ad94c52ac2260c8008c172db220ec313871d0d8e022cacb82111821565ea3c875caac34004746883b2db21b1aa62c68f0eb25314a2c959703f20844ab055978eb21a3c1b08c110502189c35a94f91a222c2aa62d2b712d625dc36d86f503f20d8c60883cd0c4e1da441e941f8f6242ee43e898c9a331bf425094b492fb31742f380e903d204a44be8d1901c25b04ae8868f21d2400485d80852cad42ee95b883b2dbd346637e84a10e62346495a497d98ba179c07080e9258604a40f494c50aaa126c80086490d1e42ec041808512fa565c76593d5283e21f2acbc977010a020c4c0883d2dba4f3a85dc12918ba07a460b92c30bce03a407090bb298a1554324868f0936014c3ac90012b2e5b6c95b8b352dbf308458550bbab2e1bf42508ee3256642eaacbc4772b2e1d4c24d96c325664e0403756dd81fa380ab6dc211002a0a94121832307a20d5c14256c189365312acbc4a1298b4acc03790bbab2e0f4262ec12903d242ec2b08c5d18be4acc1e981632d8142ee09481e9298a42ec28396d910961882b6cc6050c915b561b1813106b946160458250a17742ec253812903d2531496d8c1708ee461439a96d5256e5b32b6ac9cd12d6007c4e2948f8cd234c28c2d0bb095214fc0948c17094e07a4a6292db08ee523c3a79185256e5b5432490010d66005415296d7ac2e0f42b6acc1708ee) (ReplayFast.packedGroup 6 0x299c4f08ab28e4351c439086b503d2092432194e516a651847e08b7d2bc51c86124872128e2194ca9ac4772b6954be0e58b2496fb10145be54e584921584390868d032a51c432181e929ca1ad41e995e2aa4b2aa45eb8b16a9cb1c84a389678a96704e41d84721a8e251841248653093219e49959471049253949b995e30d725704a5987d70e415456a9c950199ce297aa72c1e904925356321917326e551c6a3082490c822c8c01692330f623f0400b86bb28e21a3c329847710fa5352a4ccec910e151c6a3082490c8248cc01680170d7619e45a1937305462c8c3d8868f0ca651c4610947797ae2aa2a38c87d162d518612486430ac207a4951812884d70a7c1ec4249849211c41358648a86b2a9c56e8edb159942ee0b78a8a9f831acc35b80168ebb51643ae458395163f04539426b849211c413588350b0509ae124847104d6192284bd2492be1123e55a8a73278e2962135c24908e2006c247826b0c9e4004a724e359daa5182135c24908e2129c85d86b504d620ec71a875309225262135d0bb0d7209242389001002e1ad400e84a7091e006c3278ed100d20acc0c1816d249257e422d81e908ee425c13584910e6a1d3ca2c96d12d9e009c2228aa7140628fc5668a7915ba550c10281fd0cce31e45a2833f00c911166f6951484d71f5c0a194350e6e0c8c186822d04d609cc13a8365282e1112a1ac83b0eb14e5642d8eeea703106454e509788ee1bf424984990e561d0c02a862106c6505c1d6813f212d45c66f6885ea17709242478471094e578a760caa516262b2c2c8c66917ad123e12484710c9e056c76090bb200207a42c886b9002e20ec9c687530eaa123c0378405063e21dc447872ca1e321d424a9394a177125c9ca88749d83092423884a70b221ad471a8ec129321244b0c4ec1849211c4327815b094e164435a90010d72005ca59883b1d813bb607e93709d831a3c7608eed091e2dea776c7d700de1c8619087209d8338d43eb8491092a1d64037831f0e4138d623b8499287533d614d83d096f72ad45638afb19e62b5a396c29b298a0b8a2c8c24908e2160e25396da8a17160c2c88826894f40040179233002d0926285812912fa11dc12484a707b61cb4324864b2a3a5b8c2aa8973079a20dc20282dd21e2022ca3b95d10ea2537ca38472d8a165af4396475d95f62c2c55a8ad72a2e30e2396c50b106a04a428584a70492354432783db2a020f34800875d2a7a1bf4396874728aa20e4760475d849204a44be850b094e3544327815b1d3643c2253c2490a1604a44be81e9094e54749c096e2894f354496d9001094e1ae44c18b7b0029129e34784a7106e51d2253c73f0e961d34253884b0bce02fc5458a7315e2081c5ca42498a1604a43ae8e3516ce192432593b702c20f3416e88350aaa43c4299812919ea0924b484cf58aaa43c4299808319ea1d9a71ac50b2d7a1d7409494571c6a07a4094897d0c8e104487485070bce39ce0c891789c6b07a4094850b12fa1d14a2b950d0c8e0f64151884b22f206445ed475d825207a443a875d1ce64eda67ac7eb2a6a1cb4874475d8a1620d43ae81e90252388c2858cf5286a4b6c41b899499eb1d740f481290a161cb4a1a8d2a8ebb07a40948e230a161cfc094874b21d24b6c4b5874d12ce1ccc4bb847712fa45c44bf450b8a161d7409481e91dda33d471a90bb08ee515c2aa93972a5e508490f96c2a1771d7467a8e3503d204a42858eed2a5e11dc01790bb25b65b143b2888f10ee5b0a85dc1e9025250d47764e3583d204a42858eed2a5e1a3c71a95252b56155496d864f079a1da43d887c92175549671a81e90252142c776952f19ea1d744be87590a065492a97d2b70c8e3172a92c47728ae15549cb9525243e4a3aa92d4570c8e0f6415182a90ec601bc0c8928f2be6546a71ac50b025207a47118e34a83f23747358c789dc35b2ca0e8d1127a938d6776850b025207a4a0f87c9286a1d9267aceed0a161d7409481e908ee1bf40178ee10e861d2471a94570aaa515c3238c5d19ea5086a2b864718ba1a3c1ec82a3055201bc0c894212c22546aa10c977003e34244c64e359c6a50dc67ac6b5243e33d2770c6fd1dda142c3ae812903d2508477087412a4a38d61558e3503ed54960179525283f1a3ca1a941eaa4b1a3c3e486bb0d6a487ca7589cf12ee259c4c084b7194a20b46384ee18a165084849802f0dfa3bb43ae812903d211dc3ad849f1dc250deb6294358c8e0f4aa10ceed0a1604a40f49435286e515c2aa9420a8af193c1e6876aa86f00bc3e494b3111653daa1ac6fd1dda142c3ae812903d211dc3ad849f093a4e5c0178ee12d8a50863238c5d005e0f6415182a900de50840c88ecb2c221b1a770c6bb243e3b84a97521f8d76058c912951a9ddb142c3ae812903d211dc324864b276e50dc2aa85330546487ca1a95ab07a20a8c0b08b6705ba3bb40b092a92ad150d690f897d0a1604a49db82a30c96058432485330eba07a423b83d116ce0b749478ee19de63b8400a528f92fe25ac4bb917112cd487e4be850b02524edc151875d03d21bf490f87430e920f4412a86490a66192c0b093b705461d9c51287b1056e2d9c1ed963b2c8e3bb482c807f20ce00cc4c0883d139e12dc8f98e6d0e2a040c458521f8252142c9db82a303d20f4428581290c9214cc3258161276e)) (q (ReplayFast.packedGroup 6 0x279438f83d1082e1c82396cb0114f22c4ca198a908e43569c583471f85ba1052344c97f12ee2704a198966856b0b741ea42498ca61c1c1109586825303bc41b80ef107604a20f4c01702c21942094c0ef049207a433c82b5025220fc32984772b6a1c7459142b5849207a433c8b5301de194c23b82b5082256b4adb42b5849207a45a9840501de1cacac54275957a42ac58841e981de1c84124827503d204a441f82b5164652fc3d8947b2d290ad623886510312322400d8165107e06bc0a1865308ee54d42ed85e109222c2c995873700aa04e4af0946b2bb24ba4aed41e9849207a415a93732a460ad4124827526e6194c34495ad26551a2615a80ef0492158413a81e926e6178468c8653297e561a254d46b18410ad696b8275849207a413a9373093204a4a91824904ea03bc24c812926e61bf439086512b5a058c38f96cd130509d6077872f290d03be15a88352a6e0ad439082750492158407784a9107251c420886510cfe006c32984770d120594044872c8d13092415a95371b362d4a15ac27501de09242b084a92a6e2d4c3298477056a20f4aa395b489572b1466a8ad4856b09d407784110492158425487212a6e194433f801b0956141c892865308ee1a24aa9816501120ad4396d6c52b690ad613a80ef082209242b084a90e4254dc328801b0cfe1a240b28087224a12ac283955316a6194c15a8b4305a6526215ac4ab0e9e12a400e847728b20ad4ab9800d19ae4ee40fc86f51c9d1a2613a80ef082209242b084a90e4254dc3288b5329ae44940f484052b5a05848d487550d12164c00b831f0e5946a613a80ef082209242b084a90e4254dc328816116a61014a6b912503d221c440391a8aa6f09d407792d78e422912727d53b15a5140e1f98a8e81df54dc41a824925ae09d4281955d09261c84a9b867f08e2194464488390ac251c43a3801b02ca021c195801d035e02245a986fd2d8a0ad41718cd701de53f402a884b0272560c727558d83121942a9ec69916f154dea9e824925ae2d4c281955d2a6e551e5918b4305a62d6aa9bd53d0a06557424981e90492194c390827525ae19fc23886510036059441e95470eb6021c04481430dfa11dc3f3889d10d650e4a9b558588324d5aa9bcac72a6e106466a94ff1505551e23b8eeb2b6954f642082490ac21bf4281955d08e2124c96b801b0cfe1c843288165011206bc644814308de09d4aa98629288a03bc6bc94770e865b14456887107b62a841e0947f885e45eaa3bc0552bc9511666b96d4a5af140caae847104ea1c8412485612b71140e12481e928fe2d4c9da81e9049251fc5a991730c8a5114a3b947f04ea140c27b824916a6101439085610ca607a45ad83d10b260a6c96b5477a8fe09245a9944528ee09d4390856103d2543425185b308de19440b0840516b646a68d483d0a90f1c8412485612a1a56e2a22c2750e4209242b094870e8a5434328818900de511420288451fbd5396a8b8b0aa90f51dc124958d28fd4b5e24984771abe521c3a484930a0e1bf4aa192d72d9951fe124856103d251fc037815b2545521ea40816104d60202a40c0152b0a4f3aa3fc24904ea158468354778dfa09d439082490ac21d04a8684a308de19440c4816100de51dc2028fdf1032201c8d493b8a8ef09d412485610e82543439095b8a8c708dc534528fa8c61c6a13ac275106a4a3aa36c21b06c14a3e390824928ee4a3c33c867b0ca651b4094801b08e219440b280892d8a4caaa36c275049251dc41c928f0cf207a4a9e946ca8ef09d4124928f26e61c842b081e90dfa1d1424c85b30252578c344917302c619140b0883909b651dc2c98083299608b4b4054778d12136c2c995bea51f09d441c947692fb2c2c6208ad684eb092433c856103d211dca7282750ea6124409494872b4909d6a3f824929ca19e49b985e10cf61c84329897d0036007423884910ca21d6413a8165010e3bac15a928f043630441b183db2a8e54e420c8aa6a51f51643ac832508ee103c17181f929013bae3e48b2284eb07a4390947f04921584a72912512fa11c4947937309221d6419285db107a1944a0b85e12b5a058400b87d705361cb418683ff045a09cc13a8b07151604f41c493711dd62b5a947c7d5113a20642c9497d83d209242b094e526e611dc094897d2b564a8c0b186452b5a57cc9475487a6e6521cad6547f849219e432981e928fe58443a98491025254f499556238486591ab08d47f04924dcc0f4849902525b84af1d5232b5951fe124867926e6178433d85db0e42158423b94772bc64494b0884710922554cad6875928fe086ca5a547f96162c1c1c48b09084a51fa8d4c29b23515846a3b87210492176c2b095e326e607a4094897d2b564a8c0b186452a8656b4af9c29f2cb9578ea3b82490cf24dcc2ed87210ac207a437e8743093204a4a43865102c60584aa1829f03ee0944454808b2dcd550e021803f0c19521e32292a2a8ef092433c94e526e617842b0865308ee521ca3b9459161254e457886f503f231b4a5a8a8aa8ef11c459195ad0f62590ca3d9476a90f0924a72856103d211dc094897d2b56521ca9ed373054654f2a72c2490cf2194c0f4849902525394a9e8b0919d60f42a9ed3730ed6548e3229172a9cb12649b98561053e0a8ca9192a2a8e31cfc3a584aaa8c30b4c3b54fc1952a) (q (ReplayFast.packedGroup 6 0x510296bc70709a6088c16e958a849b2c2c58387430252043438384d313ca093410b81f116a621bc43a8819100e206c203806f0ace14943f6841707962f2432547ed87b20c340b08014849b1d0c08681290e0e134c78189e504460b7443a92f1049a190c96b82b489a7305c1108b52849b04a408687070e821d0c11182dd1fbe20644038983049a1fb411182d713ca0ad40b09572849b14bc2c984d3049946a620b9556849b2bec21291a8821b04a408695212a3e50dc12695f3131a551c0169421297207049ea5437a86e00b4a989420ac2f4acc1e95531a97207046c8551fa56e0aacad3852d0a661d9c10b806f0fd6056ca5c8c5ca86f57ccaa389c0849b54840868129286e1c1c10f822104320934af995310d1e00b4b62852d0c82191c95992a71cf60f4ca8d84172a3d54c6af995472c864edcb6380850102020c9b9852d1efe1a32a1bd521021a585c01696c50a6a508420b94b903820054a985421805a5b1429a86410a5a5084a1b5643abe6551cb6389c50a5a14cc155964303ed585ea90810d02521c1caf995472c2e2714b638b01161e0aac10b852d0f664edc037887f082e497ab0bc129021a548438395f32a8e5b1cb0b852d0a660aacb21c2170ece4edc03787eb2972497aaa3c1632b722d9c3289593297214b4299806f2a8e004ab0bc1292be625fc04280830fd61d9c15193b72c23194c63655f38a6a11d43b2858f2d89569e95b82ab03ee14cc3b383090fd55486585810d2b4e54840948707021a545c6b995f2ac1b4dcc2f555f3843e0864adc82212be6393e325864902b6393aaf9d5b90ca6182c322875b10822c2443083db07a20abc04195e5899211d2a90c10d2a2e569c6b99520abb7192c324815b0a5201baa90cb072a42576c09f81f9042657941ec83d102c6056c1ed806f2c1a57cc584560da3e625faaf2d5b92bca192c3288557254557ce2948d470c9157960ad806f055e020c29495890c91576ea9081292bb3087438355b982c62d9c8b983d30ca24dcc0ca95b78aae1a32ad3c68f2ca9548608695212a2e35caa90c13f025204343ad9521044600644f283d107b2061cb0b9583a6e649562f592550bc554864f2951705ba5482ab9c24f061a005aa90cd7307a13b869ed8b2d965a021209fc1290e0d043609487430e8204fc6b191cd021a4f545818abd02c23b8434781c10d6e317456f84b7205231c43d8900b0ece22dc15187072a6a088a770cd63239a4f540b08ee10e0e088410c864b0ca214b429a806f2546551c4c64ee19ac647349ea81612a4231747705521882e510a770c707056b279415a8222821b043409f8743025255cc38382210432583434791cd1ac6005c0099521082e3b840ad840107a555ce7518767297b1ec45e5410d827e47346b18743025204346c88161297a1c1c11082190c9619449b9852d0a6a4a8c34689c12a8f06f4aa354bd9ac647346c8870702c227943b594bd0a5a4edc4f294bd00de55760ca83d6a97b0b741eb4d9180264162086c13f0e821d0c0948d910e0e07e41108219108247346b193b7297a2c0453c8abb1472058411b8651278e14b429a8a5f00de02040869547832602f2a96c5b51af936466c8813ea39b1f348e654bda76e194c6b186e710ba218416583db254e52f40b0865107ae14b43b185ad2a5952f69b986530fde005c0098f7f12a600cc5ac8e650d1a507429f87b10f0221fc4b4843511b936463a181292a8e358c38389e50ece1ec43e68d7313ca52f40b08d90aa8f1d0c09487071ac627943b387b10f9a21fc20b8d9102c2192c74e83d49b23279400a8d6b9b22088a6b1c5330f961d9209fcb0b027e1d043a18d630d1e35aaa6bcccf10c205f405180d09ad72bec4408c0f146626dc55a8ad714e6433c25b8e0329ae31c26b1c13f0e8204a46b5868f1e7227dc4db8b09156a358ca9dc6050bc535ae3a0813f0d1e35aa7dec3f910c1358e440887d05ee194c9b988610da60adc6b14d6b910221f417b8f3913ee26dc5848ab5158e19a46b59210827f2c2c3a08743027e3ef2a9ac5e30bd6039c3134fbd95f628cc4db8ab515ae29cc5f3869b096e3ef47018c71219e535e0d4882d0b825a72a43c7bf11b904fe09f812929ae554ca9d95470c9619242f59535290d554e00c816316ce03843058677044252d2aa3d53b0c9619242f58707044208643f1852912ed54ee9b9953784421c1aa9ac741027e04a4a6b93f30e862ad45398a59046e2dcc9e355238cee52d2a6bcb070e8652fe7818a8b084a50c2a5ec64b07aa526616e9372a90f1c1c11082190fc614a44e054718a5e021289fc52f002d341e0368d068fdb105cad3413f827e2102124cdfb280904fe3a18129027e2d9c324864b02b609243838221043201bc29285290aa6020c3f6424984922b3c58b8d9ba45a2a4a124cb07084a092209fc7410e8604a409f4721960e09267818d9a827f015412487070e420864305813f227d182e32885572566181e1e983d706060aba09fc163031219140b0806f03ae157409f860708ea020c04287ec827f550c23a860b02720d6409f513f8ca60ec4584886107b60d7c0c9806f01da155c61247218e0e3a7439089e5227d4b5e20b94bc891f29cc11b848ea3532ad456b8a73096e0e7c5b0882f1949449635688e09c9f01bc29489829b372a2c51989f7136e2e6c58447218e0e) (ReplayFast.packedGroup 6 0x31ee03693c48d1314a4041410d98f62c5434490592a361e3c0868707155207e46868c7f1525546e63d8b0aa84303842f54d0daae6578a63dcd0d18f65084aa58afea8434164344951b0f1e1c1c686942120b21a24a8d878f0e0e343463d958aabc708845a99092ab17562c1ed96a12ae70b743c7821919ae14b4962554796a621d2a90cb33152d546e6868c7b2bed34fe1c78a4898f71a240868bcf0cfe056c686878f18f65952686c68920b21e640868d0d1a7e1c1c110821916a64b14849852d19ad34fe58386890f3204343a196929a1b1a243cc810d0e864164a4b87990e0e50dc4378fdf05ba2d4a344cd3f1a1a1a24b4a544f91ba443299cc6730ce231e2806c5352be64c147d9c65103124642686cd0d15fe34fc58687b30d12513a58ec61b16393de6a90806e9a1b3de43448d3f20b2403427087491f66343283ec6fb0f224aba7d9d5f71f662cccb29857d10f61ec419b907920fa1dbc8c8879310ba05b4a9893390f661eec5388ac5071a19c490688e0a67329d4abe8afca0fb0cdcaf987070ece1d946df822104320a4404d852d07b60f1c041806f0286037405e907d06bd4a3e37087149a1b2a7c5518a65251e1ecc680882f1a1940367bc86891a7e41643ad821f2bee3f2c383876f232254c480696bb043e1c1c3b7930ca01b2a9c9088a969a1b276c50b8a9f14ca1ecc68082371d0e483443e86e106ea1c6c2fb85791a193f3e8ea9339172d3de669f8fcf0d123de48065085919242127bccd79085e21fc8168f7907d247543b78dbe9b0712dc6c18e6ca8871f8c2f5500d8d122a7c69f8dab15453f3e3448d3f2bed3a9e3909373201934fe34490590e86510c3c38d3f155229ec753870704420864962852d0a6a01bc4c6815901ba02f40798b1516060cdc11b838d06e93a9e58b8aa90e861e1c82c8a9306620fa43838b1514f62a4c1cc8e209a7f510c3c387430d124164753870704420864962852d0a6a01bc69f8a77154a27040ac80dd017a03cc57f8841066e08dc0858a5d07160dd269fd0591d4e510c3c3870704421a2410c87410e8621040fc92c50a6a14b4037951b1a7e259c19b842f02b2037405e80f302163b9c1b94d3f871a4b14296806f0a6a07e4a8d8fcf12ee3d8c0ac80dd1a7d3f3e962852d00de14d40fc8fcf2a3554c6074960caa430564325551b952a2a7c5328965251e056406e8237017a21040858261008e292a753c68928861e1c7538b13151e2a9419883e9085e36fa898c17f226136fe1df887f052236fa753c68928861e1c3a190591d4d52fe1f48331077d51f6371918ea17f08d485f4ea79d4e51f454f4ea79d4e2ccaa3ecd791e0659dc4ed8a1714ca29f411b8b6106ea10d4a3e8ea78f623a9aa3ec87d0e2e43b438d82590dc232640518b7396e60d3aa21cb0b0d121d0cb498b06a51f0e3453250598df203ba344c10d0df64a3c3c891910d12056c959953f2a351a26086928f23221e4c34490590e9205b43b7952128fa52fc52189c7140e2c5c53d944315262c4418d83f300c6374421184210ff6080c2b8854916955486329947da8fa2174212872caa37193c857c76107ad41663b790590ede42bca5fcc210d1e4eda857c653215e51f658b9471a3922a4a857c85d16022aec8578b0ea867545c43f53c385aa0f42947d6e10d13043437d87870e861e6c3d48689296a4ad48a4c0e307611a263b78689170a52fc82ccb171b832cbc5494b85884a2c52390d3730c951a263909442849b093455d45a7887610e4009848e849b19a45554249849a043409487070b4e0864124843908761a2440ed51b16cd1a2630593da849304a438385a7043208841268741021a1a2495982491032159c40e888b0c95207695985250432058c0b083cd103909260868b8507b209242a9864e970b058c0b083cd0c1620763a1824f27b61f5c041830d0a5220748a446898c0e0f440b1815b055e182c03780830a5211d441e84dc8b4f04a4383824d0e8604344f286890446169c5c2871f02b622341ec4b85844600644f28b8508720f2c247832728fa1f542bf8826970b0f640ad871e8b4f2e142d346898e86279408682dd042e4bc430583d1091f105c21c843b091d182ea388b34891f01fc82c905f2866419a126c7410e860434094870703f21a24126822104324dcc6e0835b06aa182c44683d9107a505c9e1848f15fe2ae45658d5914ba16d47f45185957612dc56e448f891e2bea305c3cd1116182a6e0c60702c6191441e888d07a20abc045808309ba11d2126c74313ca09349b98e9d170b22341e8424d8e860b74446824c8d1304a43838743021a1a241108219230a4acc2ae855704924a3c21c843b064e209c5c287d51b82539a947c7410e860f640b1864302c2227441e87b10fae1f5456b905f00fe08dc94751858c0e056c321806f0aba548421c8897230954861e8889d0fae0aba344c743021a2794344822326e63a742d3c3d707a2056c21c94c900de0c9c3ea85a7104d1a263a189e5021a0b5c16e82171a0e4bc41268417087210ec34480170faa14bc41385811e9d09364f283d0821b04a4086824d0e0e134c44d94372be6547c5a99093080e01bc29692db2d8d547e16e95932bc6424aa1bc743100e4b5e4f287669137226c437424d821a04a4383824d25ae508610e9420a5af04340948707049a4b5c10b942196a6)))) (q (q (ReplayFast.packedGroup 6 0x95e08687590042098c4c982570cf21e2409488752daa431c2f5819100de1014a87560d94fa46f453254a3a6e654c407494a284af095c61054a9aa6201ba4e9cce710fa19bc33687bd0f7e5b6cb214257821a1d64010826313261a3c12b94690c1e274c3c693730e421f8c2f349d3821a1d6401082631326095c5808a71073e274c54f960907c64a324e9c10d0eb20084131899304ae29c41cf89b313e628bcb7b49938f1614b42d5849b0cee159a12bc02104c61a3c12b878d26e61c843f186db1a1e17aa12bc257132629e21b4c3691065264e50789d31326401e90396db26c25b4212bc129021a1d6401082630fde401c212839f0db65a445db887f2c1a1ec4b7c8257072e52a45cd8a7c84af1a3c2e484e1163a52bc3298256adf3024c04a8456a95f192c98294210bd65804a574257873e5aec36d9691176e5be452f8cdb04ad5be690396d0a00f0e7c010810d2df2024c04a900708ae4acc20b9026adf30e7c36d9691176e5bde21296f5825204343ac802104c61a3c43f87b12d265bcc9828b67276e3f6c4bf8b9b13895bce8739372ad271a3c95996f316ce4edc863869b2d255bce9b982a32dd21da2131c26318413d9e9cb8f66ade30e5c54e56ef8026417ab76c6db237a0e7c1a584d917620fc42a78fa2add715b438a56e98c8a0f5ab73c7890a5a16ac33e8566adc314b42d58566a85b409c9da942cadab335c43a4f53a2123d4ab69c8190a2557de05c8362a8f351e4413943185f21da285cd2b3204f0f4c1e8815b2d290b16903943084c70434010875909c21fbc347902721720b145388ac5071a4fa454f86a1136627cc51784251666098c633820520054fa63c49145054610146b192a727d20f5a131c6a118ce21fc188900305ea47a422b90f303fa098c365804b118a231c7d38f1716910b1634787ef058a264c4e98a0f14d257dc532816f084a2ccc3df83890db63fdc8fb92f90de53fde350869f164a23ac7d2954b1f6e01640028cdb01a23fdaafbc789228a0a8c20292f11ac64a9c1eb816120bd3e9643f87bf164a23745a4891f063a47a2162c38d058a287c3c4885909c21fbc212960d04ae016429f869b157e1a8450f86db2d222edc347887f1f4a2a0466b88750ca6336c52786172bed336e0e9934f0db2151c9ac42578d425aec36d96910d3e2c944a88931176e1e0c5a49359171a0744245845d0e2a1c6443d825708ad0b163c482c5012e024c04a86d90ca6336a162d6bb0db65a445db84e12da6015c02d89d5040a0b145d8826509021a7c3508feb11ba16ec462804b018617543658833015a048285cd027021a1d6427087ef217228bc4f989b314e22b145808d3d24221a7c35088610ef61df4b6a96e1071a400c43f82eb05e6097ab70c1fd0dde17642e9817d193d5b564f98a2f11ba5b5447050b9a04e42e44c989d3141e29a453c920724224d843be96d0adb71df49b650b9a04e04343ac838d21715b564a481792ca7168c36c50b989c21fbc85c8a3f159a594c4ea8205058a46aa85cd0b920fe481cb5d86db2d222edc270869f0d422c9446e8b49129219bc2d1886102f21b62b69c4e12ca75aec36d9691176e1a6c34f86a12a96594c6bf56d18d3e1a845928b492d9f19bc1fb8860ad7b1ec468056bb846a1efc9a356a18aa21bc2b4ec23704c55a56151806ead270a8c7ed8b43139d4cde1fb933710c1481e3bd920726b15a4601d80390e31401e5098399200d409e347810d00421d645778a6f204e562cb40c9e11539562e3c49145054610145a192f112d6388c6b191cd07ae06e400a514596a64eda813caf7158627bc51589af204e20b4989948b0d3e1a8490888610ba6175459282cb0a9e4512813cac313de28ac4d784e10fde522c34d869f0d42484443082cb1a021efc03c8d7f164a25bc5ce87812b16153c81356798a5a159a985c315261559762a7885ca64f0fec9935653973a562a010c02118414ba633692e8ac8701745a4894f164a168c01586d69a1f11dc68780eeabc70b444685431a652053a010ca7315f6043457889b713ee28cc01094590eb21384a18869b15ae590caf18ac6ac8719e49d890c7101a03baaf1c39f0d421a7c34d95e310fe1efc6bf8b9d2b164024b06d2f913a9578e1cf86a10d3e21ec21390ed2a9635fc4ea8205058a0b2c464826513d2012aa18cb0914e650c41c6868f0d362b5c53995e314e6183cafbc2370e320ddc25680f30c19578e43d8d00a8630e34a18554b8d424022a18cac726c241fc4db89f7146650c45f7954aab17002411884c10e3155ce244877b0de1552e11b938506ee06ac8045431958e26dc4fb8a3310f650c296ecfb70be3074436c44378af217c423384c080430434a2c87ef086e216451989f7136e2bc457d8a8b14e646f410383990ede04a496e8021158d42261cc878312d225bc46c80cf211231cc1a74021840e0e6437a8481237a153c79f80210f7a55cc214954aaae70e6446e89690f06015c9bd83351fd5552e97c878312d225bc46e88d900560fc42294021840e0e6437a84811e7e43b438a871710fa21fc2bc81ad04b2262480d8020a5bb19e42f58875017e4b72a8dc5eb0c361b9221bcb09021a10daa18c87d0e2a43b443f8579035a402221bca7315160e645789459237a1df457d89b713ee28cca1e943107f6340421b8fa58f7a3e929e2c3991f9d) (ReplayFast.packedGroup 6 0x285c8038a9e9b5f1f34a754629825209ec347810d0fde0adc31489af14562bdc54e869f221241b46d78a871a8a475433690ac9b5f2a744f78a2b135e01b415b95330ca619b4a578f531b5d41b608694f915ed18a603482b7025209ec010874f0c5244f45808abb28de1b6c34d869f0d42334c8368a9124de27140508aa7066228fc50189c32b9a2ccc1c183711e461efc643871316522c9423d90b5169149be7ed87b12b9a21fa836c21b27e6297c93789c501c20d8cae6838907b641b2669c53508ea334c76e526fa4de3f6a89ec68f04f618a409480210e9e5c54325913d26ba02e42f5535da60a0c94034935d081e5c4a89ec649064a01b4a57821b2a6a1ec43b185eb27e60b8c1ab8053227a0a12b8ac27b0c520adc01086532e2a173e430885d0ef61a7c35085cf1a8a0fb45448a13132e275cb5145cf933629f44ed8a170b9e2a7ab8ac653043633ac6908653064a01a409497150a6a11d476e84ad0f623024b84462980d20adc13d868f00421d3c12a8d0729f2270c5018a3f16022aec566946f154e1b6c5c7869b0d3e1a8432586490286322404e860d0c52573408c8337166626d41e38f23106607841c191b2a9f3341c9828021064a01b4086874f2e2e192c324815f0a664dfca7c5717ae2a5984b7b92471fb55c56675971328454d76040935cae27083c15082e2a27b08b443f93472c1125b64e18a0316022aec5668a910db6121c5c785d3040216ec2dc88b91f4e395c4b688c50bb21e0c066913cae230124278570f92ca35144bf570d8a6a27b2b85c0d918215c265eb8a9eae0f2f5c54b56fd97ae2a5213dc68f021a00843a7827b0ede1e34af296fd2e0b543c57b56fd8ede217432993b6aa1f2c0455d8de9159909ee347810d00425bd413d8af72dfa57941318a8718da194c5b3864b0c92543c4b556fd821a09ec57b80212dfa2a1cb81d48b18d95c0629692b6adfb2bdc34796f504c6522ca35886107b64edcb7e82ab055225ac0b1865117aa396c9ebc52d032601ba13dc68f2dea00843a7827b2bca098c9eb8b01151231b43298b670c9619244bb950f82c214cca3c53d78d1e5794151950f0d1e57941318325054601b415b96f52e02058cadc92f10ca20b7429988a90b5a4f5c72d80db04a652eab80c97f006624b44a989c52d271a7c35092070b9f39acb51427b80421d3c13d8ab3158a2c0469e848710c2174c2ec83db017e173c0fc955d86920d8c544427b80421d3c347969304f655749db56f78cd22732aaec6db2d222edc34796f52aba0aac15496f70d1a14b4328816312fe27344c08953138a1a7c3508b8f26c2458c1009008adef064c0ad86510a66396c4e280811efd396eadc8e5b00255576aae96f70d1955760ad955c84f700843a7868f2d265bd413d93b6adeb14d46b191cd03d109ee010874f0d1e5a4cb7a880904f60a04b80806b28395c0603792b303260d92914d22900dd5bf6a0c83d10a5a105c6d78768adeb00843a7868f2d265bec15482ab115200843a786db2d222edc34796932dfa14b42ae8651104e1f2cb7a56fd80de5bf4b7fc15b0ca15bf608685330ec653e62d694f8adf75064b7bc52d0ed55bd60b181611472254c8035419a83201bab49cd0704c64c145b3969315662b145808d3d1512121c2e988610bb20d242e7569385465a4ca87cfdb2a1e591ab49c97f138a550e91689ccaa1f1ec47785479a39a005289ec0490a9613c2655c2e325e207e41078b8f1301098e1ff83250546086c17140218042098c89e8caa9a6b335c4394cab80422c1c01082630ede29dc0868af515fe1d643c68e771956528c6858a8e99572c4c3b792111595098e0108263160d13664a58d3484c70084086875915fe098ca8794790042098c086875902525b9c26c8a8f14ee2bfc5c28caa89b3335cb6a887116a6201c1518fdb16861362a87c68f2a3204a483d8a772a1e2784552550fa28a101415192f11382388c7ed83d702c2489a131c021160e043401082632a1d4f7677993dd1381543e53b8af5151e081c589850300c5098e010810d02522bd457f8a770eb2098ca878aa52a863592666c05d1692253c66656438f7a12fc38a4ccd964a168c66655438d1e5464307907b218e17a49b980e12a860a8410a8fdb03ee1f34128550f932642e420b888113265a4c3d88d0284c700840868af515fe098c3ac4f67964a44245a4426394ee098c7b394799aca2a927b3cced217201b429685ab1a2222a4a3c4d35964a168c0e586d489b34bc44e04263962604a434782630a5a16ac2b386532a3241ec328955507474adc0b189c084c71a3c589907f159604a436d95190cd21a7c350907b2ae6555412bd0b91ae628ec4ff89bf0f621efc5928b4902da01bc3468fdb16ce2702010c10d0eb20084131825707461dbc3c4878d1cee2bdca518b2f150d0e8e12b810d0eb200841318993074619e4b6a8f672de10e8e086825714de2bbc4f78a2b04c617243f78af707462a1c1cc8e6b2a1e21f460788810f7e10a45928b2f07e631b447589510cda1e04101831509b20d4c4f48d34abcb4dcc9db550f821a095c53783a3150e0e640108263072e2a7457b89ef145626bc3ac89932dea2cbc63684270d9619b49a896d0a0f714d4af243a3821a095c010826302521d6458e8a6f14aa0e8c57b89ef145626bc4c9907b153a42e420b96f51101)) (q (ReplayFast.packedGroup 6 0x2a742f790c316a60adc350869f13de28ac12a87ef10f61efc03c8925063a32ac543908f87ba0e542284cab96a619f44f78a2b135e335c10d835d06f60cdc8e3937d22b2423a262c68f098a171e3c481290cf2192c3248875260a21bc2f5852d100e1f8cb00840529c513163a7878902521314a34874f0b8e32aa7fbca9906622a0a7d2c69b155932ae5db86db0d1e1e2442c87ef195619249078ff70a5a21fc38a934701223624b6a952105e62a0c5c78259041223ac4a88fa48b8f1e24094874f0d36171a262c68f0f12131433c864b0c92178c2f5852d0c265b5437244c58d1e17bc3c4941f13e626cc5598ac5090e1a7c9f4882d0dba175c2e986530d92192467c852d098a5b5449c911d15114fa635084870d1e4fa454f87890fde2e3c62389f3145e1a3c3d8887b18ce0b941789443260a192c324852d0a66580403f544383f2194c2e985d9106202fc1df83db2ab9507e34786db19565a445db85ef1fee171c907887f0e2a4d1c0d682f32a4215e42438b8f18d240fc0ef82c9164a406c7db85d2a41f1a3c324852d0f125b547fb86db19565a445db88590fde21ec2be87bf0d42483c2438b8f18d240fc16488d711862c947db88ef12e2047a907c64b02862a5ca7f8a809f4b3edc08f45c79fee1a3c36d8cab2d222edc329867f19a6171c43f8715268e06b417985792a42121c5c7903f0ba6077c90745c796a6194c3c487b110f615f43df8fdb0d4242045a982b70ca61b6cb488bb710b21fbc31588d711862c944778971023e2a5c4e680a11f4a2a0419888330b8e11ec25886f109d6166c3c14fa596a60adc33e865304aa1fbc66b821b06ba0dec1d28fa519b6293a08fc6db2d222edc2438b8f18d2174c2ec87830b76406c02c859b269e0804278811f01a13fde34786db19565a443c48a1b15562a5434f86a11fee192429696d514fe0cc441993d110f610c438a88c3127a10da9e8c64b028653fa7fbca9516a62ccc15b86a10d3e286c36d9691176e21643f787bf11862c9449e89711fee29fc1988833086e406c60281df26d21bd42a787829fef1efc43d82b7143609543f7834107123fda655c7892dea4514202832505465c4c65592f1139949be0bd91b6a4471df437982c710bd462e3b78b2ea27b189c2f150f99de64f744e0878d1cee14d49b9918a9ea7359453e425784ae3082048c0970122288c25b84ee9b6b4c9c1008c791f4e20cc13dc3470bad093654a824d17ad095e13d8b0704f6095c5478b13147627fc4df8b850c530df45cd425784ae1a3c010874f021a18a49b993050c92574429694a88c5309ec010868f04ae36d45528b13021a2bd457f82b725d228ec4ff89bf0c5137d611f93469b6b098caf2425784f6095c5528acb162600843a78ab9021a2bd457f8a3b13fe26fc36d95731bd21df4314425784f62b2c58980210e9e2ae40868af515fe28ec4ff89bf04ae2a3c36d95730cd21b6c8b18b41890e2d0264fc5d90ba6033c64f425784f62b2c010874f1572043457a8aff1b6a00843a7827b1572043457a8acb16262bfc36d95731bd21df412b42638f1a098a314c69f0d4244247a98c79290e21fa1d1c2a325e25c4c4e042578d1e5bd434f86a104ae14b41d1865084f7043413d8af104f62c24314827b021a37d40104f6787fe589a6fad4591a1e1d3c6fa8aa11ece41b63be90f89ecf28cc4fb89b715f62a8490393610d3e1a847b34df58d1e1fbc51989f7136e2bec903936120da4dcc3908b670c92576c0ad8161130601bc29280150646090c6fa8a8b22c644f26fac255042217ac05f80e700a60a141bd96db1be941b63f7906d056e28cc4fb89b715f65a4c545513d8d3e1a84a0f506d80da0adc12a821b296a4ad405f80e706f637d651989f7136e2bec2128a59240e2fbc7d281ab1be918a613d810d15e209ec5848ac7179a28cc4fb900715f5173e042853884f71a3c010874f021a173c3b7878d1cee09ec836948d15ed09ee2e78e770f1a1dbc13d868f021a00843a782550c5241b69b987210c9206144b6d0e90bd518a60b686292a1e21748ea96608c534a1c89e906d10be21741f5869f0d4219a43368ac513c6287cb5145cf84f61a3c086862926ba173c4b6937324461c824b6c5cf04f625b2911c6490a5a01bc0aa81591b5e25aa4b6c10d15ee522ca9945cf8c5204a413d868f00421d3c12a87ef216a173c4e18a0316022aec5668aa70db62e3ca8782c9227a0d04198820112da20cc7d3855112d21e0a89ecacd15762c0436d8b8f2a1e0b242438aa7147e280c4e187ef0c561a7c35090351e323a5c7d15035906216ec8d981df03c24d1c43d87bf078e0efc46b8173206942d69b987210c9214b4a2145cf84f618a49ae868f216a173c3299661227a5bdc6d781990d3e4424334866d158a278c50f89a315024d8446e91a5a2c631e22e7c86110ba0b2c2e750b58c5209ec347802124de42d489ec64b0c92056491150b5a0da1a3c34f86a1216a19a456289e3143e268c80350b5a6ba4424430885d07b60b2c3bd90b5227a46946d7cd631b5e0052937c02104f618a49ae868f0ca649bc43083db27a214b4037827d832609f4a9f53d18ca202e4b12427d84fa0d7a9aec01d27a149be13d865310c2008442e906d07da1dec16583db0d3e1a8485a82112a7e44f61089438a16b25dc0198953125a5a8a836c99b13b6) (q (ReplayFast.packedGroup 6 0x96c37a871720a615c47cb848a9a9f008465d8d4f29fa43946da8cba9a9f00840868b1514f60e7c5678d4722b22a4a6a3ccbb0796353c5a986411a8e1e84ad64cbb804247bc3a78abd021a2be458b8b030db62c549488d0f04aa0f2c34789c71486507c2e48cbb1552371c1f18bd7261a194c3b78b0b0efa23545a488ed1242462c54994f306624f8c419834d27ff02a4069518baa6a17aca1086b701d24ffa65dc021021a2be41e5868f23de1d3c55e8b15162e2c0c36d88a91a1e281c4e38a4328862a4ca7983f322c6462c56f8cbb18e2433c00885c12b75462e58586b30d6e4f5419187cd0552462c838c82720e21da2a21caf90d1e1d3c55e8b170db64a44a0f94432a6a4dcc1318b0aa8872be43478abd162e1b6c948941f27e6298467386532a75507e58b89c714862b3c3349277090e31b4673919311aa516c2ec88ed280f16ec06853ff99a636bc4c651ef821a1d64270802114f62c5c1e5868f15f22c0c36d8b15138e290c3f7839f1a1e41fc8f7916f14c22c7430d8a9307e6081c1a980bf27d331b432985e4a2df339c0e9866d0cde45bc36b51ef8d1e1b6c4e38a43159e55cc33492770da245be5a4894b0b4615c4b75515995f229ec1038b030db60cbc12b511d8c364b0a825d30f01dd40d663c8c259f4e4ffc5a249fd8f165c02404c22503e65bea1e5c021021a2be458186db1012309481a904b15520f6c58a911d152653cc1988fc3069a29ec05f8d0f26f617ac5548a9318fe1d3c55e8a07138e290c56789fd0cce0f2a88ecc25101200840868af916061b6c81a904b21cb4474585504b962a194c33c867d16a6335c15b89fca06b30944048021272e1e7c203840525fa2d4c5b3898d2e022c2a612c809184a36d4778c873101a21d26dac021021a2be458186db162a194c33c8b53056e36d44fe4cab98f22d2446e894b0396594a4fecacf1552281c4e38a43152653cca7e83dd06622d5c4fe8c7f1fa61d3c8f58a0d04022af46559159193d36d658a8acf056e194c5548af916061b6c50389c7068245bc3ac8abd04aa121c5c785d322f646cc1c481df1dfd30964048021184a2c2a6a7cc17101a4a5a6a3c021161530963c490e516a640d44038870901300840868af916062c5c40483db16163094a448db5081e218442f86530ede4c143248129295e17aca1087b10ec60d6c4c68ef103ed30961ed8b0b184a57943c696f51a9e351c58b4c25962e0f6c5678c2520961dbc8edc66910c9412e58593051a9f2d9c4c691ef1b5d30966a78b169013008458b810d15f22c0c36d8b15138e290c61291db15520f8c986876f16161dec3be8db50b92192c0a1910918f223545a4891511da24844048a9329e63f0c198834d27c6412c82b48098c9214b43259305025252bc40487630bd650843f194d1131936d6086802115f22c5c554930d0efa1dec1f18b030db6281c4e38a430c562b3c9948c7911aa23ec483916f0eb22af412a8487171e4f446da820aa7a3001419e81e12d19483e1e2841d029945be3a7916ea3b704340108af916061b6c6128b0b21cb2d9c982898d0556388c1eb81b902b640fe73b8dae984b2c5c57c865316162f5c5548653162e30943b78e77032631b43798a9303f20d8a612d6f521ca36bc81f898d0a663092872c16121ca1c8487dc2a307ad43960b083d307ae06f4155898d017a19440c995b6a07f36bc9ea898d05524bc281ac2a32dea3f6c978898ca0570be44134fb186060f4a69bc2d3169d328633c8c6516834d0c4378bf711be061ca0343a39cee1f3477e42579f6220ca010c3a300422c1a08fc679252e2034094953a804304341d182570042047c57896990d1e516442c874f0fde2d0433c9297101a04a460b88750bd60f6c9cb80bf0a7e2ad457d8f39176e5a445458395219226f44d48335110221f46078429084e34dc59290fb26b12d06a2c825516821fbc57d868f156a21645db969114662b1c8158b8e9683194c5a982b7241d0f2e198820116823284419411f87460f2c08680210e9e095c08f8aa10c9611040a1880d21ca21d21e5c257021a00843a783a3023e2d9c3258649088205844068807103621d42029397079a0f2caed852513065b0400a502b98d21dbc1648c1715163dcc3c18b4112de19ac46c411fa8b209543298b530cf20adc9078af110b209543f7862b15f65a4481a8f391102303c55a8ac71542047c8155035956a2b1c2438b8f207e174c4189691176e2a848ed869f0d420d0481a520fa8b22bc457d8ab5158e5a445db8487171e40fc2ec85d303f202fc4188ddf23b7121c2ec8a8b1682033465591598b36231cb88511d8f1204a4b6a9221103259e21d1c3a318412f565a986412b5913169cb8876823f23ac4a8811e87471314a26810d098a2bd457f82570d1e1e2401083a3260a192c324852d0a664d0c40396011b5e36444e081592c6a01ba1d1c68f16a60e8c5528b330d1e2d4c350869f0cfa1b6c51d89ff0f121ec443d87bf1fb6235c592890107462a943a78ab90b8e2b2c24389ff137e2f545478331195720cc8ed86f497ab0e8c552862b19ae503c10d93b905220a7419b83c7077e050c1f08bd50ca205346c88535014202021d1c3250f125bd420283a2898b043412b868f0b8e00842628ac328d62bbc655868f2b162a743c486490a5a5b5454393d110f6430a655c68f2b16) (ReplayFast.packedGroup 6 0x300636d8a8d205a284c4cb86f30ff63f2460082c126d257d22d2c2550ca619e45a9879728b24c6ca688a88886f21b45e5810d00421d4c09485a528b253e457d84e115162c1421b85eb0dca192c347911e886f3004b488bb714b22b1c1cd8437019a26f4a8b911b223e50cc8ee86c90d420bcc8f89020a9f300842d2810d28b221b45e5814f0ea61384329867915f64c6e98d8a8a886f2edcb488c0b086e296298dcb05176e5a446058a59158e10de1cd80cd18de26f480d911f127210da2d2c12910da2f2c0a7810d00421d4c270875504aa4c6c5448a5729a21694a7c550f87360cc47319119190e47748f58d05058e3fd2a7cc8ad211a21dc9cb8a9ea9a3295c1cd89b313e628bc329867916a62b1415b80cd18de26f42ec901b1f4e12244638c79009a073c09245a58a5a1694b3c43e7946e26ec4fd8a8d14b62b24551839b019a0cc44198257069a16e42dd820104120f9c45c8a0d11aa199c2ec531b8042053c98d94408b0b2cf42d785850ec9521e53e839b14954e7615192f0a63700845e5814f0cf222b4922931b0f6621b44388d7907b62cccb0152458cfa4e5c4385009860207d41294bfd971a28340818b708b4b1694b62486d97fa2c1c5fe8afb004222b492283db021a1d543a98bcb17fa2c14a8b804f029e521c3b7886d05c2381c206806f16fe158c96d8a8b171a560c013820104120e549ce93470ff2185c01c800f012e302c56b856d158e47ec8045487804222b49228bfd029e545c599886f0cfa521aa46c61b0bc5521e9cb8aa0a48b2ff457d810d00421d543a98bfd28b22c140a788ad10e21dbca8b804f10e6194c33c8b53056e4e749a386f30c2e00e401391ed958e2b5c34d91ed23f649dc442842721652ff60a7802117fa2bfc5869245115a54245a8945ba72e510e33e886ea48b00840a788ad1fca2ce433f88729fcb21c40a74bfd9796053c08680210ea618ac922944307b6516ca43876f16722d440c8926d1fca043401087530eaa013c9ce850d17f9521e01088ad248a21bc0a74bfd8f66013c5fe8b330c2e55fa7f2ca2f13e62a245629609153e0e541988fe4a8b7510c9228bcb029e008457e86db1a1e22b44378b3916a206442f5931aa88749140a78021283f22b4439531b951a4c6c1ee8aa2a73b1ecc3fc859517fb1b6c3d98d0f17f94db659c8874a48b2f2c0a7810d00421d4c3aa867916a619fc15b936d283e0f6c20282d92636510c1bd8d792cee4e749225443809e510c142544d872a2a22a21d31b273a510c5998a9ea88708b4600539da73a4c6e51b89bb13f62bf45468ac915461b6c1ca841f0662095c419820120364c6c847541f8042053c456867f1ce9491688d8b3313b62a7c54b9347084a389c68a823f2489504e3cb8987063e4c0c3b5858b0fd54e763d887b3205a4c0c54f829107ba0cc49ce53c9883e0f741988dbea6db00840a788ad16a619fc16e8e74a48b2e9caa54e8382b63a0ca0c51ef8a4a14a426f518b81c62ce25e5c14f004222b4872951723162f2c220518ba1ca545c33e8b5319ae21c416a94332c52105c95d51598b5e144a872d2452441412e2fe84bd16520dd24adc9ed2bc9053e0a780211622043457c8b170ee237040a780211622043457c8b170ee22c0c36d94dd0ea61d5412a904b14c2074c1d0941103f2343c9868aa912b62b7c8728acf137202fca9185eaa1cb1dc41d0936d0db6281c4e38a4304aa16d433493292ae62e8c673869d1f39256e0e9877107424db436d89c71486138431585ef12b62b3c30785e9218e02fc3298125242a336c02683f721bd256e1d087710cd24ca4ab98ce718f22354984895b11921ac40269412a097053c0868af916061b6c58b802116221d4c3aa83a5209650440fc8d0f163a2b3c80586690baa485405f93c8a0971dc458186db1a1e4fcc803d211159d36d688e80e7163a412c9b94d4fa8de342265dd62700dd274e1c18c8c858b0aac0fb414f80420434a6e8753058a053c5798aef0f6621f43d98af713de28ac4d7932110fe109c88596d0829f053c57e8b0113a61dc4b6d885d10fa4774440866d0cde1eec21488e093a72c044d989f3145e1dc4b6d885d0d9219b43fc87bb2da1053e65d915b146e26ec4fd89d3151a0e5480392071736303cb6d8e6b26c2053a4e9d15b13f626ec51b86db09c2401c4e98d0f163a296a162c10d00420b146a3cafd15de2c045628d3d1a610b1616289af145627bc5798af729161ecc42e932110fe21f43bb84272da10b1612e82c5197736ac58742c5a2b628dc4dd89fb200e303c5db86db10fa22043d987bf146e2c3c91182c496835924587418d831606341af43cb94962f5c52f425d9592456c566411f95b2456c56e4021804209743a78abd19760f2c3478b151606353c33c8ef107b62d0440681291a8e2a4ca7990c910620cc46388aa9023e2b7a6a3ccbb1a9e19e47788b41101a04a42f5881b04ba1d3c1e580211a8e0d6ca1096d52a6a039c1ab95f90d661adc02982850a524f541218040968319e45a04d4f821a008457c8b030db609743a78abd159e0f2c65d8c690fde21643478f73171e0b244e38a4324ee3e8a12ec021021a2c541e58cbb0eb2138453d868f15f22c0c36d8a0714860e7c6878d4f0b9219e42f58ef1218e178c05f83db15be186c53081d3249627a484886d7024a04840d482eb04ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae435d921f002e550c51c55f78f923bcc3298e9d07a20aa4afb86b90d76005cac5c0132b1557de3e48ef32dea56e4ac55543adee550aac5c9c52a8731b44bf4d9da0ce004caa18a38898b09cc0108d9d098a55765a98cc4898b09cc26280212a4f3c0c41e95ef1af255646a0966129165a7c36d80651d5a29a2a84c6531a835a6caac44c584e636743ac81290042350445096e716a613126a0c2731b3a0084a8496cb02b6350267dc32f19f535063e48d411ac61d9c8e6864b0a6a0aac193868f0d76487c445882714725bdc7cc550980423a743e48d630eca169c2ab90269b3b00846ce94a380d21f2498182d3198d3676010880f1a0e3674a40c7c91fb601b46a08d630ece58dcaac853528665204aff4d9d8042341c407840f0f923f6c113806d27720a743e4888b1ac65564982864b2c0257fa407d59b004109ce0108273101e39dc3c6883d0cf603a4a1194a30bce43a43ac864f030e56dc313480f84e604a44078d9d284701a4a984d9d8e9e04a40108d9d209f01b4b654d9d8f9201bc1318d9d2a6a1ad4a574d9d84c61f24a9386531a6e086c7ed876506c614d40708810901f09cc3ac8993101e2346a51806e901f008413987c9209e203a408d4231389203e3b382d1271509f600980172ab909ce01095270f92367441e878b0f1a39dc40788110ede23443a7827d2a125c1442f83db2bee007426d8e8b04220d8c95795f9030a09cc3b0958aabef589406e95f90a6a54ea126c24d157556de07194e8aa13542473b427d880242e444c827d276d55769e7807f139a33cc4c048d18042549c6ce876f11a25572ac5c64b0d7622641868014aabb55648a4954ba61a5982a68c18706c5452642e955891a31e2c3c68e770802506446892af22920d8aa40c6bb11393676a6880212a4e1f24a40954b00d601a49ae87671b3a1d3cadb9121aa760374b3a953b0c9602f434786b501e637bc67085ff22422b126f7d58b15b9367601087c90ece5204aa5806926ba549c4688d9d2aba00641d88deeaabb5574a9d4d9daa9601a401087c90ece52049ae806b29a2549c6ce95b79b5e1aecb00864a9b3b038c03482ad2cea020c325868f0d6a02f407995592b1633845628d9d152d562ea55957f97ae2a62aaec0dd2c15552ea4094d100425574b6595270f923f6c10d8d630ece1d94b1b82d32a95557601087c9025253443ac96e100de3f6ca4095271ac61d9c3b2963705a60b44aa5c5352a7657dc00986bb0c9550ce44c94330c9554ee4e289652dee2f5aa40d4d10042549c3e4953b00d605b4034815b21725064912841708761d94155881d0a6614d44e289cd12ee00cc496895312d65bdc36d883d0712273ca4085b5091212048c98ba311aa28746c0553b80425b2c13194d102521d64b70806f00421f24151941aa9a30084a68952791424392a87c43b2992005c00989cca9a30084a68950f0eb1548eb7e8abaaa1f516ca84c19504f9042e085803ea9f3189428954d18e9e008468387c928b6064c0ca876711a20d8aa2dcd072d9551061ed886114712ede79c8bb720fe2e8c8875433ac020f3c21e535f81ca49b298bc7b7268e0ba43fd50218ee6408463c50db990e31e2810c9bd069e3e9c37785d687cf1edc3f890db1649053e151939d021b2d0c4c6402187ce04340108b15029e1d4c3aa88ad16162be458186db140e290c8728a9329e6343c810876f16722ff4379935902da19fc55483dd2a4e02fc88f85eb159d447e0638a0ca04343945498af9140e271c52184e104aa40845309263159e19e44375021a0422b3c33c948ca0432be44378b11160643945498a07138e290c3298b53248a2d5c15b8aa91fa631fc5068b9f0402327e3b98c9e9fcb19e4439886f0806335c2b1855910db57e42f543e7821a0f9c578810d0042053c1f38aef15e61ecc4568b33153a2ff4922944087cf0f9c4368b069fa30e4c72b8b8d18de2d5c5068d0590623812436c3e715fe00840a78d0510d92e7e36d8b9e9a0b2c34456950917fb2ce433f8bcb96a221ca5cfcb8d141a1bc2436c02107ce2c3457f814f115a3f94a2d95088b4b2b6c21bc5b51e510f9e1f38afb17960f9c544886d14ae008457e810d0eaa1d4c270814f086e16943b7935f17fa2b145cf887d0d1e51a4325860f203d2e7e0a783e7004210dc08687550ea613845e5886d0b4a2a2452b8afd0ede4d7c5fe8ac5167205b44f98a2f0f76341441686dd173e2b5430785e70322507a5cfd2ab262e2e7a682ca8926be26cc4f986f31a1e1bc410490c70bd651a4372864b23321b1c0cc90b31fa223825fec79707362bf44d989f3145e03344de950f153e4edc347832f25a648048f58d05058e40821f3c10d00421d543a984e1179621b421b876f04aa0f9c5458b05223e17245fe805914b24d64605839b039e032422e81250916013498dc8cf1269447e36d8bfd263619ac563501f8dca179a600c389084636021f3c10d00421d543a984e1029e2f2c21b876f04aa2ce40b68c0107ce2ff63d986db176e2e349ac911b0ff2435cb488c0b0412166402e845d126a24f42458bfd09810f9e010810d0ea61d5412a814f179621b421b876f167205b460086db09c2169451b89bb13f61bcc1008d0f26b20f9c2f590c70dca0644a338ad90c96466432790532c861b1c3b091bb15463ca4a6085c1203d0f9e1f38b51283d) (ReplayFast.packedGroup 6 0x350c52a550995ba350c52f54c5a7722b5aa2dc8a12b0d42be41e80209b3b51645788afb16122a2c51989f7136e2ad49ec929124f608fc64a40ef804242bc07782271b3a1d3ca84945b298954265a9940f298b2a845788a8b14e6081c63f4d9d804242bc0778ca1044e20f46ce94838d1e2deaa40caef158633cc569545b998a4ccc778516f953e2a6454a949318e1367601090af107a1d640778ca1044e51642208b530f42503c6bc916f1b3a1ec4a2d8aef156230e4569545ba52a019456b5295958a2afc6c48aaaa2df022404587d5087a2272665d5bd002e332a40dd13f0a7107ee19b83c081df089cae48227161203bc3a784e110361a3c010883d044e51643f7953903f6194c88e916e81df206c3478021107a089ca2c953903f6194ca9a80ef1a1e1dbc80ed30d1539206e010883d044e40743a794592a72194c40d911d252a50ce577968114dd4a5641e8d0f0bd602fc56b8ee72771206ea9c865310354076a9c86530c9243a4a9a901ca15f089c01088a12b92008411388a11612008485786b50d1e089c406812928b21fbca9c865303f654d4270874f163a45be5788f3919a72bec4db8a7314b241fc8b741fbaa725164669874f1e064a544d78a2b13de29bc54e8ad3150e3ed41ee8c7f1cd619b4198834d03f631e4419904d19614a56a418aa1261a0f8c3778da11515334e63e8f39156a2bc43be8afb151627dc4db8aa115ae31c463f9105219e334a857c22700422284ae49295215e00844068129044e17ac2f180bf01ce20f4313874f1dce57bc9dccd4314b14a5611380211142203a857c021114220340948227101e4074838cb092a7259845458be5158d407640d8f7f954e2a44651c3dd072a407240dc64b028654e463e8d792729203e329965e84e700547bf42278042089c4078e7702b648943e4878d0f121dbc139881b19461ae435d9071243e005c51c9067002a5bdc8e450718d761ae43298e9d0c820f4c5c384392b62562a651d3b70ca23a74857481b844e39dc407815b00421f243c687890ede09cc33d95e5166e193c35d921f0a6a20446518a38902310e47798082901f203c11380210f121dbc13988112cc24c34aac874f2e09203e40782271cee05b4010883d0f121dbc139881b0d1e41c43a79149a2924c34aac5149953a2a7c36d960ca0e33ce463e89c314062c0457b8aa715762a44af68add0db61bcc9ac839506624dec2df85c10402121459f4c7da61a2cbc53e481b8c96055440cd52b0989203e1138e770f121dbc13986530cf6203c3a791489023203c3a79526901f5a6cb8245c780264af483395fd20bd1316a84864a844f131413980210f92089c41e8ca10b8e203c3a78811094e33ec34786bb243e36bc4c0895328b520463e493730cee411c19288268b8f008413984c5044e171c40884a70d7636bc35c868f209e1f2441e812910321d3cb028daf081e129c04194812aba5b2a40cc7590b5a209c1918a391e72550a408c7c9116d171e0108227209e1f2426282730b8e2274a5c92950ece14d4a19865326e60b3c41390470e9e3502113c4c5025209cc01087c911422064838840f044e1d64408868f0d721aec35a88931b5e3ce463e84a72cf2206caa18a389037020c40d806f01be17aa40dc81b27720a74a62554380264af4833807f279e2604019896b125a0e545cb90cf18e2458c8828cd3840217045a24c7d8d761ae432993730c825944a514811a0e22064262812900421f2440893050c9659e4aa14811a0e2089c13980210eb2228440d84c502521f24329867b26e619dc7ed8c7d2b2257fc5808af7154e2a4436d83dd072a0cc463f8cd3069a07e44089601017e56eaaffc27320e257de329969aab7702f41298109297556466b194a38026005c4084c7d898a4dcc329907104e60084450840f277207e41c4969b154e31f45484227804222841399071081e131409487c90e9e528c35c86bb1b5e089c45b84a72c0a264c04193b900de55760ac80df0bca065c30d81d8a7730a749dc54a3898a264c838812900421f24a5193050c96550eb009509a9c617aaa51c021114209cc838874f2a1141c601088a1098a09cc3e4880f0e9e41c434786bb0d6a36bc79c96f3243e129c4c0945b92fe25dc019896b125a273c4e284b718e20e541f9832f22c61b6c86787190b820d2c0ef95baa0e31f2467dd0e72bc9203e262827300423c0c4079373276e487c25386bb1b5e25fc4b58967138a0fcc67d5047a08e1ae42d6504f80d6413a823c7c9113a4a546b19046898b008469184c49b3b2d4c33e83250b5a209a691d4a32ab9131601087c92a8620f46ce84c50e9e09cc6f7824d1a461a3c35c86bb2b3636bcb4d8653094e54ec0098323104e41c42d6829d00d65b2a691c7c9107a1d3c310889d252a1d9ca5c852d0a6a50cc329945b0326348aaa1cd9d098a1d3c139802111420934aa1888b2b21566e5808cf31599129e29a84a6ab231f2441e8d630eca37bc29685352b22192cb00964d2b35564629a852d0ca619143468193031e564407980bd0386566e6d7953aab235a6c580952d1599550e44680209b3b00843e48d9d1142550c44e8bd51989550ea5188992289367613980210f92550cac88ef3113a1ae435d91cd002e3672ac8c439087636bcacd88991ac65b2cac893b6aa871f24acd888d1de657dc3b382a9276e)) (q (ReplayFast.packedGroup 6 0x192c329953f2b0d53de406824892cf1f243c392a92dea1d9c6b182ab107a44849e7801300fe254c019898112ce24b44e684b7046e0e342da803118e206ac652871b105e1b8c8c78e670afa35fa890c43b2b720202255c0211d4612ac827c8a1113512ae0108ea309560922751c79d0f52056c39044ab8f921e1c67d424d81de1d04010824d0d1e1ae435d86b509561e644508cc5198e2d4c33e82d90b5a448441344ab8042093407787410d6a1a3c3a1905909563a8c5bd90478f921e1c827904729ed3a8e2228ea3161144863d887d7279e004c03f8015002e41cc4c04ea38d6a3a8ca1195310f521c1a222c6b50f921e1c3b388b7088912ae010824d01de1d0435a868f0e864164406880709562c248908b7aa9af2b1469e9708a24303bc01090590e861d04126880d0d6a3a8ca9887069d473c0cb4d8c7d1af2194c42d90c924e512ae35a86bb0d721d9c3b294eb0a6a1904222953b00260a74b6591211d451116a9a8ea2849b03bc82c8021049a1e646628cc716a60b74383424d81de1d043a190590042535c41e824d113a200c3e484ab161222743e48444a86f06bc0c195bc89572c2438381f92a6235e4781969b0ca617ac05f834f15150936010883d01de1d043a1824d286e5564b0284ab2a721064b3044ab9bde12ac329864b0712050cb4081fa89575c2425580bf0712333cb49560581de1d0ca1b96052ab150de07787432ab20084077874320b21d0441e880d0e0e54c47818d7903f25a6ca1b86530bd602fc1a7841914f954c611093732a6950de0779059101a1c1c0fc87432d3635e478186530c9617ac0a180bf03f60d3cb598a7c849b03bc82c8021101a1c1c403883d0e821d0c3b38765286e026c16881f30a6a5b2c04196752a62037432580bd0ca655640798389049a37bcb84952d152e1064b4954d781de4164010962529ae2c220fdca9f07c607eaa6bd60d004258d407744ab8682218425583db06f60d7a601c5570ca112ae42e8861059659240488c032d022b142558a9f23c2153c19b837316ca235447694d6ad272a5ca318efead03334c539882f16c15926938838d14d5590e00a93daac6b4164b12953920b25894ac85629a0ce0fa495e56258f921e1ca2d560d804203bc82c958d0cf64dcc3d4960d161203bc82c87a92a6e57dab06c7c928b557c6af8864aac0b03bc3a190592b633c0cb4d96611f9e19a4540558d8c9617ac0dc94e2a8b752e46cec76701361c1a077c0211b3a55740774eab96a61e8494c40ef9b3a03bc0108eab27bb375c58393b9a39a39dc0ad9224a1f3375c3eb843921f2535490f4eab81de00846ce93b92b723aac406880727ba2c1a9dcc0ef0042367421c843b1b224ece58393538a6640d4ac68b3692b714cc4ad4d9d81de36740108b071a471e24691508980ca2b2a841c5c10d3a2ca281ace771ac53aae44e87c9160d36760778b13154a008458387c908320cdc1f1930d077e1dbc8414cf9a8b2334e5638ad71db62a825dbc33d206928161c68237066e3aaa26cc337106616fc2e08b7916521a747014227ad7a2272048ca2f0122286a077ccf90e9e13846698021140a136441e80ef044e1fbc6ce8bb699f3334c010883d044e33e26ced38d281e2d4a669c021140a328426c883d01de089ca2c87ef15e22bec51989f7136e2b5c5848d0f1b3a13843a78b1d14e6334c9d98a5920fe1a7434c81d32112194c336866f0bd62d2405f8b25024208d42fb8718a113074c83f8cdb0db2168c4a4894b11ba2d2418881cc9b3b2b5c3ac953526e619dc10d8f67296a0dec1d280bf27711366010883d044e1fbca2d8d9d0d1e4224270874f09b1272600a801712d513667818f3928b22bc457d8a8b13ee26dc5638a7315ae56c410392770b6a2164b768bb11e7e2e8c78c8335090227249a985d109b14226010945b1b3a1a3c41e822716f536760778d9d0e9e516c0108227107a51643f78af115f62a2c51989f7136e2b1c5398ad72b62081c2da91bd10b24e345d88f1916a6120415b90889b3b00840778d9d2abb4e345a987a1080a331a67ccaf115f62b1c55a8ad716f612dc2438cf90d9256d26cec021140a3672a2dd45b0e9e2814650955cabfb2c2454583f3072a57f2a2dc021140a20f465082272c0a1a3ca2d5605804228146508d9d907a089c6ce55fd865e43226cecaf115f62c245458ab515ae36241ca87b122c6227420b945b0d323672af3d4811561516e79c945915e22bec5848a8b13ee26dc55a8ad7096e458c8678c710e321704af34a058042228411387ef28b613843a795fd140a20f45dbd45915e22bec5848a33136e2b1c5398ad72b220e24ab985b5199e41fc11b8bb70e3217dc1bb932908424572502c74f101a04a458e83b11dce20f4a9585eb140a0d8410a9372abfb516c3a78021114255761138b092a872a2c1f9943ca8b70084450880d0252089caa1945b2bfa5572b01c7192bff0db441955fd804256ee41e9534ab63561cac8d5111611516e0108227107a1d6412a88a128b21fbc43c8af115f62c245458a33136e2ad41f983952522458ca2d8ad70cde362425b8c7916921c64459892105ea46dc3e1923525e5550e01088a1044e550caae558b847a0dc2aaecaf1158e2ad4243883d2875550e3298759004203bc11393730cee42bca2d821b1ece52d41bd83a52a5702fca62552795a6) (q (ReplayFast.packedGroup 6 0x19e4010862b287220f473a83db1af20e2482f918f07820efc69b834b069a078405281710337114422982e7033622f2a1cc02111122eda9eed6d5260f14b43b252bf8a9a5a82749ca870db62a225dbc021044e259c07787531d26008411389671af20e2441e905f231e2edc325814329fe34de5438a891502123c5414bb78ca62d4c33f87971a6e2eda8c7c41920bf2a7454f8a97091e2a625dbc2b72df23c7c5438a8913ae2a044cb8a830db616d466a91e300ca3c642408bb69e3f0cc463f83dd211e07e41df830f1e3d3a4e41e8dc30c964c1459b86490a5a5b5459c876102aa056458c80151cab090ca534dc3a1ca00845a9867d0cfe219c435821b02523f6c6e180890b5e4afc4f8808106c60d7406c828329f1370e10d963724c2004ca1c4cd388822d4c33f961d1ce9259e33c864b10324c1432481550a5a2ce4b0048d18b1e162c23a80848a1b022404387e6862f1944b07962a84931f7c7494227844e14343d8824901de0c5c3ad84e111a242bc58486e72b2250ec430885d0052153c1658aa1160a0fb488d88d512662bec66986e1091902ee05d8dc30ca2155c32548d18a1a03bc11389670fce021c468824892cf089c2868b090b16567432448d1a0b213149838b08862f089c124905911a214340778227062e1f9c043824920b21314329960516110c5e124822720b20c5c468cb092b22581218bc08904921d241139059098a259c5844227849239543a4850d00421f843ef87b1062e270c5018a3f16022a9c51c8a79033243b441e8889112e2b741138337071a08dc5b0918f0e3610ac25f8d7e862f23441248e550e92143401087e10fbe1ec482c80ef107a0c5c9ee870701362d0c3b5852d2b620864110808100de057c06e864b017a065408495c6862f4af403f8017002a4f3c009892d2dee417c4a98033003e442442e831721da1ddc19b838d1a02463c46a48d1849239543a4850d00421f843ef87b1107a234456e89c3140628fc5808aa7147229e40cc8337046e0e3468083751dfe20b408193c588564eca468c0210492416428687df0fc239543a493c527ba1c1c04d876b0a5a53dc11088d0a9ef5a6c329903d2a36192aa3cd1ab14c94f1626292bd00264dcc82f8fcb278a08848334e5584924164077875b216a095428690af29ee416401087df0fc203bc3ad90b5215e13744f88e5527ba1c1c10f82130102057cafb864aa7bb1dbc8c8875f10ba0554329864c9cab0054009953b2dee087c72a4fb38a6a4c147d9935ca16b42d42d8c21d1f9514369ee8b090492416407785b10eb614349ee85b114f20e345808237154e0cdc51f8a0313862b348578b6115ba10b421585b506ea040c41993b38dc21b8c64c899120ba17e2286d3b90a1a13122d8d3dd004203bc124905904aa1d24a3c85b1215e13749d994f795762c0456e84b7161e168451f8a0313862b34018810501fa040cb4284ef2b3611e402486991652231438c86e316894ece9dc864b276613129eec24927ba58343a494f7154242bcac89513221250ec42e962507d600a42a795df076a2bec51989f714e62b5c669947d11a95896aef968115f5586e0a183c6ac1b53dc9ee80ef0eb60924ac890592c0b21743b78707043e55baa7bc24920b2008407793dd29ed56f6a75964d010554ee00a80132dee5c3aa7bc8af113a516c3b7838924225992a3cc08b0a6649843b68765055a1e4400e85b31d1620f426d53dd804203bc1249059115e2274ac68653277254e2983c653260e4dca286d3b9207a192c28684fd27654ee633d93732322586c7e553b382aa46444fa96792c01259e82c80ef0ca6259c9b9530790ba1dbc38382212add498629989ec92cf1d6c10e8e54891f16d46db4249804209245808af712ce09245538021091e1ec45808af70db628fc50189c30e2a20f456e84ab897e12f4942448f84922c0457b86db154e123c0778753004220f444e8add082e0cdc687838916ca297c30d8b1d0bd22a4405f83dd06990926077824924b2413c97d9661088b1dc49864249804203bc9d982490956008407793b304921f8422280210fc21ec4077875524b2413c32993050c9619240af81550a5a1d8c304806f2c8e08b49a38389145e26cc57e9307153d092601080ef2766123c44e9259277251649308d0f04914ee69dc81b90c96194c82753b9888a20646ae94b8a767022440c86530cee49843ef85331d514a1619b928488272d3c1698412a4b326bc5158af3175e2a728cfd2bd16ba4c32827c85d10c20f8c6724b7ba8b220f46694b5d802600548cf896a92cf1b6c41e9434901b526c79548038a5a2d72255c7e7010e531c6ad8818891f03bc457407d821201f2222c017002600544b5801f1a62194c40c427da61a2a8a126d459215e334a124c6532b1903be0108249049a4f7401080ef049a200c124874304fa12ac24788030f921e1c22244ab84924ecc010427d8042200c406880704fa53dc222d2a92dea1d9c6c882ab224109f640680211006358ca7b424d84922a9407787432cdd092607787410042093440184ab0d1e1ae435d86b504922dec3a08787277251e413e424980421ad440187410e86416422282490f3a1ea49b98e3b24b217aa401c799209d123e124879b0f52200c6af815b113a123ca6492b31cdd12ae01080ef0e861d0412684ab12ce092437d87a902b6) (ReplayFast.packedGroup 6 0x4ccc439438ba5ea1d7454f8b03085e0e2c113883929811d761138835044e20e41138c0b0e8e1d143ae838b2a09302e113883907161d741138c0b0ea220d4a584c0ba5ea0e2c8618b0f15ee2aec58b8add096e302a861c75d0716586cac78af9288e430aac7d5670ee2456c8ea8a92aacf3ee458854b7802625aa750c37f1d4151b658787b3162d511e57987b315f14b964ee829d130e4b9283ec0892acd353e2b287ae98f72b3c56f8c7514c11d761138835044e1d743a3838b107231ecb58475d844e20d4113907d0ea2353c1c5944710721d72a23c227074e1d441c5944721d257440948649092a1ebc2f0930ea88f089c3a88839074e0e2ca11944728da265410893a91096178c33b9373255e58ecb07958f082551b6a1080e128da4dcaa23c9f10a5e137283ec227106a41f28acc043010a456283ecd4f071641f45858af1296e5afa83ec38b0eae089c83e812909361ebc16f884d255d41f61c58fe3044e1d5c30c8b1d0bc617a4028867726e60384426907d06ba4abc16985852be61dac289853309bd41f616f82152be626526a7d2f51a9d403600a94469a9f353c1c596069b3b558456b4d4f844e20e46a7838b18f7089c3a3874500aa4164426884b201a31ec83e870704324b14299852d1b3a01bc0438083031a03740ac92cd2c5f045405e4d9d8fd63672b15c4871579353e7f18d4eac4b0b5c16c8362ac3758945544d4fac360e2c1138835161e353c58b49c980262722b0dd61b044e58ac41a8af8ac570e2cb0d8227106a2c44a478aceac370e2cb0d9625ac5e2a8ab0dd61b2c3b51ac6b2561b90f2456c7dcd4671ac90e2e113883507162c0c41c94692c790e2e11388350e961d3439f838b157a20e456f84b71a5d0e2e113838b1f722a9a7d2cc41153130f67618b6492bf039c1d4861d12bd0e2e1138c3d107220d43a6873f07162a745378ad3072e586c52a842f2d590e2e113874b10720e2c7d28a9487171b6c113874d07162a6425b8ca514c90e2e1138c3d106a1d341cb961b189a29ac1c58a50ac37039c30e96a9258539fe1f1841f17ce466c55f4c3d844e1d2c73f8fe3187a520654c8a972c1a2a5261ec74b187a3e967d28d64987b1b6c3a68c3d252244248368e632902313453554818db65a44b5d8ca5096e12d45118b4a9fc720e41134e7f844e1cfc3a58ab11cfe51aca404e7f844e17bc7f1438b885e0e2c73f560d8d3633cab02c42f152d555655a84b7194a29caa21c58712cd4bd641a8226a15f19e42204cd38f46510a2d8c37f151d089e11385b1160d259e32492f50ca116c64b39059044e2a9457f8cd30b62278453b508986fe2e5a6d8d5631625334e4b39059044e008466987df0fc236446d893050c9619240af81550a5a270403782171f95334e1138b13154a00846d89305166e192c324852d261a1dbc6694db1844e2c4c329955492cf089c5838db112ce0084a1c8db1044e259c0108aff15ea1b6c0778aa5161a2a3c19890af15b6581433c9088ac0b2a3c1ee83310fc21f7c6c881990f6228ec4df94f703ba0df420c912b1b86264460454f7a60a58ac3254967844e259c5834ff3819e447a6e1c10306e5259e01089670c9214b46d8864b166e4c140778755044e11046698b3910d205644e08dc3030a08441b14dc3844e259c3258aa508320cdc0a18ff3151d334eb0095bd1b21259e6d88b530f2e3f6c32982270042259c5658af5154a03bc51d89ff19a63e1c29a89c1107a02846e18adb151e0f7466780cf19aa28340314dc38042259c3a98755107a370a6d8c22715ea03bc5868b130ee24c345524cf99b622c4a126cb5310ce54da113c2270042093467c94f6abb331fc5455491952e29f490c8a4a917b106455042e78b1614e2126c227004203bc45e824d20b233e4220864b0c920b9ca48888d2bb221a40c3840919ae1c1c19692fd0a4a086412782b3061a58caaecc875179e1becaec4be197c221d2afbcafd13c229d2aeacafb13c229caa48c6490c96110482c888d2bbe01ac034818702aa056419688750df6575429c808b2922182aaeac01d2baa44faaefcbcf10ea1c1c16e840c85cf33e4113864b028622f4126844120b21b9c12a82e7043e1c1c5e788692bb306141b155d795ae2d9452c54f983a62962173caa108322a845458331072a0f7463f908f23ee0ef40f082e7041a0a5448a890299f3089c126905916a61e94a9b8227117a093482c8cf916a61e94550870703f253e267ccb530f4a4164aec4b7b8cf21312126c0ef117a1d4c0108b7b049a20f467c95d72b6b17ac88e95b1817e546e1c494c4a31f2a646a18a4a849b089c33c88bd04992dee07788bd0ea600848c795d70c96529c5bd4d81958a278c50f8d81157d463e11386790ca622f40108389107a56d433c8a8b154235e41ee834d231e31fc1ee96f908a605dc57889f7223e2b1a297c089003614bc0b28650917b089c07788bd0eaa1e3c82c87071a1a27943b5852d2a36566e849864b05ba54ee0c3806eaa37089c07788bd0eaa00843c790590e0e34344f2876716a60b745ad54f998fe5ad2a3cca9f1546299418d9478976f419c63f92bc917b089c45e90590b631e3c2d8870716a6087c849840d030e192a45ec021176e089c45e94f791121102a53d51b0bc522f60108bb7044e22f4a1cc88921c934de148961a917b089c5a982b70cfe)))) (q (q (ReplayFast.packedGroup 6 0x43d49e2c591152143d6315833107ba0e545f28b011386280c51f8add069a3f4c7ec80c70b6a0cc403286e10dc622ec480814d278a53fa7accacd15020e54b324bad95965ae45474601821a089c3f7860129e2348c3c48bad1336285c54f8aa5152e2a64a498a7d15521a6c1ca8b710bf249dc25f8beb1eb20ccc19a8be7085226427acc9db142e266c42c8101153a1c0c38081f908ee0d2c87a8cd482035bd49bd800502023fd25f5c4270f7e22125d6c10d0c0253c469187890fde089cb7e960d1eb22164315833107ba0e5463f8bad069a3f4c0fc80c72e0a1c0c5f5972b16052fae1ca8fd307ba0cc420f8d65166601945f796f913ce2faab95ca071486402cb7a8af8ae0b4f2458186db0e062be2b7ecb152dcb54646b254f1954218045638a8b29e2089c56b833100ca2c2ca2c963391425c62838c10d160d30d62e08c7f07ba0cc41ca8fc326f6080465888e9123e5b940694601a82641c43008119021a18ac61a9632a7bf1e1c6b14c35a7be1fbc113833107ba5ae41ca8be51602270c5018a3f15ba16d463f834d1c0a07e406396f5186a2bdab7acf1926f63e8c5cf56b997ca2c4ab19cacb159a268c50f8a81072a0f8c198885f18da44241a5834d0cda0b244608c79120223bc48a93d101a654960529056a8275b8455350e397ca2c22300c10d2e0a1804b5c8acc8c03438c30093dfad7a2a42300c3310c01438e52f8be51491180630083dd23d62c4a086c83902193ee68719632824f1e3c38096f50e0504360868835024e3a267dc8e89153e38a454c4fb99f722a8a096c78f0e0211dc0969413166640b43d9841f27bd504e54b8a9914962f6453e52e587ba018a744d47f298104b69bf8aa2821b20d409681272a4a089c97295c31d12089ca92812d25ca570c8728127106a504c1d496b516a621ac433835f06ba036416882150219570e3c78d0d0e05504e41a971ca66732bc55452e5906a54940968127044e53f4ae1858525ca1e3cb7e52e5906a049c1139525025a53f4ae1858526662c0a2c2c5850f1e1c04381849d043a2d4cacd45858756187c0278e3d2d6a19f433f8b5310d6219ca0997130b0a4b9428d84110ed55ad630f8649167a5ad2362c4ad0d895ca610f9472ae4f526c56c8a5b28ce2d7ab92cabf195e293ab8ecadf2e372aa46578a60ae1f5c3c43a818708195c3e2ac87aaac0f088438155c3959e455c554549d95aa438c5694e89959e3a24588537f883e52728abca612e1e2a4a744caf915be2c0c6dfd61b157904b609388352c0d049e41a9525044e2294744971901e31e24452887126862d4c1698b432e4a20e416c8e9109be208c3e682dd2b8603c471e861f04a2215c28b8127025a1dac0fb8645017a00f2078c8a526861e244388b5305a62d0cae18c0b1af25c9441c82d91d22137c16e83db0cfe194c078971d28fe1dac3228397104620ac5a19727109e145c13881f7007a4dfc05e971b1b7e455c5494dbf9b7e31eab93c8570a1e0a3a744d5251816229441a82271d125c9cb92971910725c86a2c8d792e422a5c0328a98ae4f229422057258cfa19fc5a98bf710e25c8e16c971eae4338f41cb4e8990723a22b8fc82b1d2216b2744d525181635e441a971d28fe302c744571d9532524c554935b14955c6e5409013149d3a265458e8915ad5c66669879918915c5e47d814c9c5b38b455f4cb18b8232c2958c21925613a267448a58ae0b292c54b9661292631bc53e50a5ae0a4292b8ac21f074e4ac2852c7870e021c0ca8690a4ae1f0f741989128a59f4b3c8c357058f0e5bf638087032a1a087410992c4971308645c456f5aa1a5bce91996ed81361daab73d60d152d5b86b30969aa11b5af45678a81211a293ab65c19703660762b5ec6692d355ae620c8a4f070e41bc5274caf866e0e1c65756b588221444239858709bd5ace25685950a21549641a9524ad6351b443e56ad84ba2b0aa6bd4d71601549641c9524ad530b740375525ab9e5494b5494aaaa4b54945eb8fa4ad5319a4b50cc41159d5a6620b8be6ad0302e40c280ecacf320c45ba835e946b2c5cae68a34aceb2d8c55e566f95ee1b6ca1a563b953e2f5c580563595323104554560d959e313455f438b8aca0e2a7f1ce770d1a0e2e2ae882a844f089c1c58fe3135a19e442885e70c96178c0c2812916725adaafbd5f71545563e00d82e70ca13f8e11388350716089c7f188392a0b1cfc3a387452a0a2114861cfdf19a6335a7f1c22710723f8c11390c30ea21d34b1a93339af2563c57e8ac915e61b6cb3750c39fc6089c861874b2c1a4cccb3a560dac762bf2861cfe321864a56b4f8a9ea1c71b6c3d992952c1a59e424385a121c62ccc54c560d9506583453f5679952a10dc5565675872e2a7ab37c06515b158ee7f1822721861d2c5518af3151a526c36d8f28a1873f8c86154818ca64d0c55050c3a9fa0e5ca404fe38716089c86187511fc652c4b1aca9f1606313456a50c3844e0e2c60590c3153e2c0c2178fe329822c0aa58d4b12b1f563c57c9633a8d63422ac7d58f15be2af4567961b896e2ee2ac7c7b31f5a2a646c48a94a963302c5518af30db6302c40650c3844e0e2c6058fe321864cce9998aa9153a5ae45325333a6664bd4b5c96ae91071ecc34d8882a6673eb453d52f5ac3a2be2861caa315e61b6c4064c0b914a503c5a993a68ebb) (ReplayFast.packedGroup 6 0x28f641a8a3d1df32a0c6208a92947b28f457b8b010db6455a51eca3d295631b251ecef92e0628f4a7a8c6ca6ff220443e84170f623bca77cc8351df14bd67f9834aa2df14ccb7f9034a2af2b7456690a5865e01927ddcc41279d3a7604381610c9619442ab8e9d1a0e1a341eb81931cb63cac29c801d055d3cae29a82ab01013be6b508abe823f047c5694edb820a567a760d6ad159d37ae36d8f2a8c032c54b728aa4821b087c95882fa81e304340788a8f15fe180436d8af5160e3b04628c78f1a1a570c82c870696832d4c32542fb851e0a2c17d82528ebb19045a988672ca118060868acb154a3b6c56d45a59142503c5a9875d19891646b1e8b02825b16d4334885d18a2174a086c10d0d1e03c4300812d158a2a7c77c8a89214a34f4b1d412d9bd6180436d810d0d1e03c47dd8835025a164497a95052b8657822c8c5a50b222d0458b412d821a2a4c54093c5072e3a4c5459505024e06d409650a5913e439486194589f77043434788351f76302c2d285911eb53eee54093c52e323a4a300c10d0d1e03c43008a9f1df22b1454f8a890b222c0444f90e515f518063008deb821a1a3c41a8c211551180641a810d0d1e1804441cc2115bd18066f580f1021a18047dd88350d1e438c44196ae9bd703c408686011f7620d48528deb22ae0e9c0868ecd2a0a087c9588253050e49341ae515781e204343008fbb106a42946f5868f21c652c40da8fad2e35438e6108b10a14b1a3c7a94deb906a37aa675c83319d659e27ddc10d0d1e20d46f58c0b1ea73d4c5494debacd23b6cba64601a90204322d2cacf1f760432078c0f115fe169458386db15ea2a945658adb0b6a28ec4df86010d1e5bf435c86bb1bae1f8417290a51bd62c4a2d2c0f10b4942963c794eb2c6e4d744e080a10832423690e927b0bf208f44c84f319e622be27dcc159032d10de0f6885681e31804347843701e245bc54f4f41ad622c5a51ac7b314b503c641a86db0d1e0d040788aa9153a28d46848aa2946b5c64a0940f1906a3b3436d834101e23b3c1cb8a352e9a2b4c56b8add0e8e39fe3c78bad01361d9a51ac835068203c41cb96e70db61a3c51a8e7f036a3d043a381272ac22c2a7a0caf91f722bca73fc3411aca455a51ad6e728fe37ac7a040f1906a1b6c1a08a352e325164b78874d01e128d61a096e7072e1d3451a81b51cfe42948714e7f95ee39fc57c4a358682423451a4deb86825af25f2c8291bd6208a21bcbe5158a2b5421b8a9ea2df20d477ccd65160538d65af8a609b3b004c00b916e97cb18043478e3517ca2a8c41a8d0915512f963008e3529022f943478341106a3d6c1cb937f036a3be456c8adf293a54140938d9c9df335946798abc836b187c02787511df21b1c0df81b51c614dfe1a091571f5a4dfaa2dc78f28b55c860098017002a2602a40c68f106a5d228b7c01513993d1e1be8063069a08047a34e358c022f9434783411c6a2a9c45288352902292cb90916ea9032a5c54c88a5290231d2b90d7190e9603c4b904e358c022f943478341106a0e5c3a6974f1eb62294b8c8e3d01e238d2ba7cc212e395c66452873f2e315d2e5ab8b9eadc3157c2d74be590b20d04b70883517ca5d2aba6c85929562f5aba5c68f2e9335945675747a6e21c442fe574598f223545a28907018e0d341a883910419363e28c8d8f0a355d0e20e94feae830b2403145a595961694552573f819e19ac2ea573d9e325ce45a48fb72e77033c2ea57398eea08245c64601821a2a941a08600a76720b49d9510f804a443a952d103254959060279640a98321e4a60564d82be59329c1c019270557ae33c95eaa46b024c91a57378f2e56b29fdc3a527f54eee2db93baa9cb1fbca724c61a8123182a12c373020a040ca124f9da50e3e72810c7752041498e1c99262999b3ce4666510f9e72443a9f1c39327c52fb69438bec9b03268c6c05735802e55a2741ce8300dd396e0b18e5aa51302549444e0ba50e382a18bcb43062d456601e9158ac9b0924b265383a70605aaa42c6e72909274694389d0a94f19e4a5351b3804e46caaf5d5eb2e6148d60119234a6cf01b49b3533b846e4cea02fc2ab00bd28561a08a1484771b8c11d4b5d802e2d729a9c6b926a5093612690c29a3301b468c56b78bc25ada964c015259135861978d60ae670e54920535f8cf64d7a1d1c069074520463f08810a9cb1c2ca72521fa43e2d9ab09c3312c2554a6a949304a69715949a5547f876651fab98c6790bc5180e2c68602a387022c8e152b98bc24ae2927c471249d4a6e170929aae5f2d2463c8b2504762d12b96c10519c15cae86b848cad730b041648c910d9a20027ebc41d1fad447e63f81f9072a3f6419883dd069a033c06389e71446269cb0684bb15a62eb456b44bba6f62e7c10087731fea31e43da84bb168941c6049809508b12eb63c787028c0318045d6810d044e2bfc5658adb151e0cc41ee90712e56428c88f86db2d722bd2b95c37d151d5c1634e96f583961b4a11dc7b704761c5a88fc3dd066218ac88f96b98f1e3884381566599aa194cacd511f961a0f741988acb15b62bfc51d89ff137e2bd488f80c7069958363db800f0e2d447e1ee83310b6a0d346d082090402447cb068773173d583663c893f168a53c625e8f58a1eb1ed45924f5988da17e434c8520975b504c0868bad1eb2)) (q (ReplayFast.packedGroup 6 0x5a041eb83d305460aa42218a45011202048aa87eb01ba2e06401806e932b4acc1ff852d148a26540b18b810ca200b4b625219908603c490c82252bc60b7c16e959307a1486642180f1074e086c522899502c62e04b7d914d005a1b1cb628e7b0a5a4aca5c0c7af1a9e2e028a6c163276e56e432883c90a5a48a2522c535148a1ebc6a78563260a400476c86c6948b14d469595f32466560452250c388064394861913590920d72877c0810885430e861822505be564c9da50c384363a0e5a98c170f2a3a0a269c83509a5421635d91209e631e6c7094e9d80d601a43d64e2984320b1270ac06904422e2a6c7d2b300de056c30344d389a628d66208b0a89a7210c07881b509a628d439f93df1fa21e1c8e68703043208846c790b9256601bc75784431cf6020406e8e5a9b1f14b424b856125b631044c64a35836a210c0788c751b1e42e420b8d9b287e16d451a8b0326b6295a51ac5b51c2a1a6c6618b5f146938565888a61245629ea6cdc3a918e5363e3c8852d24665b1469595810a4619440b196c698eb1d1cb8a4c73a5664ad41af822101c601ba5b4c7912831134e86184031c52226c5b488670cfa19fc5a984d31a264ad40b192f110a62f8c14d95af0e112da62018c17179e1e8c3d2815b28322f8c73782a516d2110a44dc78f09a6112e38381290e0506d641a81b51506112ca558c6d15b9112e0da844b108603c4b8c8ad70f1e31cc44d886b16a60a8cad695930c8a0f52639c78f2126129c6c79396836b06d441a8c728ffb194c228845707b61b3c3fe887496ab16d4197837d243a20cc1a68d7f0dc21b8c89a41b5906a06d2591cf390da215c451ed2ad0f8516068428d7e836b28f40da8c411b3506d642180f1089616045aa87b1147a16d4a36946f0e7e2c2473e8fd10f0e4f7c8e6870316461d9c51c84a313ca3a740da8c6b96be297a5aac7b12e3238a46358b112a2e1e3c5aa4c6b9c525c643d886e70f6653947988b5598d61d943b3950d05460aac5aa4c6b8f1e38a43a28bad0e021274a8f93972a8d204e8b982ae8b0320d470a844b0b0228f46358813198643ba409c8130b42330c3ff831b14f531ae51e844b18d631d4661866923922af43b78745259d43be9168b1698d7160451e844b108603c44098cc314f6281c4e38abd06361ffc66c876f06fa322c3a2870108ee12749cb887516a631ac15b86cd20ea11641f890b298d70c6c3ff8cd906fa33543b786530d9e21d41ed8c6a8b0320d42c0507588420c4c22b45818b0238566618a9290275c645889467267a22122c0ca3d0b0220d44094bd98b4241d2409ccc31486271c25b91ed0e3633cca9e8e148b03112c51e8bd9106a330c3a385b5157a187c4098b172e321602409c859230e11dc4095075a4d61ffa63acb1728de34525ecc83521de31d45ec866703a60e4c06682550dce47b483a8124a1df330c53045818b0211dc66a85d70ca602fc8774581809e453428d858118c616ba8f6c4bd251d43be1d5804f036a187c3259417027941d6026931b09193f7e5a2892f2e553f4639f90a89f8f10844c848138e8e187c71e804f1156146c40987009d5707c41294e29913e334e7ef8cd3272d2e4e3bb8fc6947b20d4b50444b947a20d42258a1313ae265c5448a8315022a1c5468a93205a1a6ca09444b947a20d42258af915de51aca238d148b0b073c369444b9c5228f441a8b93134e288c4f38ad515be2b643d985850b42323c3b987750ffe0c4c22586a10d3e2c9496e926a8897112c36b4585947a2e4c56c8ad5106a2b7c3d98e291d5616146818a6a9b1f14b4b8090ee8b0b2b7c55692190d1e2b6456a87b313ce288c2c281d10cd60fc436c85951b1e29441c990751fa1363e3a8804f0c3e363cb5a458595be1a7c3508ad915aa1ecc7e489e71446269c93587ff0ff61b24366877523da42cc2c2842714a20e4c22b521995b22b546848adea1df4b6c4e74b93906a2e4c639cb030d3631ca6dfc1cb0dad31ce6108b028897221422587fe9727536c71485b5106a3aac42180f122262e4c5ef8c730d361ecc93b8f3921dd31ce2da9113138e290c53d94f518e61a6434e8dbf0f6e2c9468587730eea1fc47db85f18be22d226dfc31b0722342c3ff876f0d9a116422b83db082e21d4711814f16a531ce2da911324ee31cc3db87b51a16441cb9c87f1169254bc36b4c73a4ee1b6c2da91131a163f242fc8775097a31e4419915f18e52e4e71485b529b6444c41a8b931b7e1a6c3d9927719e63ce44cf90ee972738a42da94db222628f441a8eab108653d42c2921b0d361ecc93b8f3921de2e4c90c898e9fa31fe43648fd0a437486c53054f58b6a444ca72911b16161a6c93b89b721dd536e41a8a3d296f2c4499e94c08b0b1d440da85849c5328f441a8abf158a2b3c7148ac8a9630cbc212837d2849527618987faa48b49144374eab947a3aac5448a8715222a348ad9481906a2a4a755ca3d106a3aac56e8b01159a270c5018a3f28da2bdc5878b1728de504e93b90eea78b10eca075225a78a503c4e488119022058c912540f82c2317493c53c58872532421d8017296d49e604386bb224247ee29a81e890231f8415488110a6a1db28abc4392a1d43be2da85f9097e49e45f591fb11ba43bc63c4eab9d5648b4a6d4eab959e2be4588866907e6485251ec84301e228f44528eab252d) (q (ReplayFast.packedGroup 6 0x1284a0592db02b601bc4c18217002a0a94a64870307a21eb46615761906a45f435a95fdaa6a57f2bacc0152eb145f6893888b2811449e347976122fa20ecbbd84772b4a222c43788731fca381c893577ba2fa1ad441a9779aa6a5dd65838aa119462a2a8bec68f2ec220d441d94590d6a222cbba847722fa568abbad5350bd602fcbba8b0716122a2c1979777870645d2bbac87307b63376583838919ba2a2a8bed17d10e55dcea2c95a0aee35bf4aa6576f95ee2a448de8a78aedb2c3457a8d3116255dae5878cd914f15da66578adc8df31be409457678c92022c043897309893daea9195391e72270c5018add0da61b44b8281d10b363daabb2d53929b3536457b576391423282bb0c6530cf25d82750caf5162629dc5528ea1151d5d86a63885d2ebf2c3c67f8abaaebb53fc553575b81c25d42119d543138628fc5018add15762bdc5488a7924f64bfc37a9733243a08cc2428b4a89ab135400b54e7a9ce535621c94d4aeb35bf44c1510599624412b78cdc72de14b8e97185e2aeaf16b4412575595ee534cb2755f3a6e619dc321829b064216b4af983d4aea71064525496792ce14e46bb806b19115d46a5a83ff05a20f5aba7c1d314a95af6b5e8b0ea243006c0b19121022a2d9cba6c5dd01792cae21d816116555d260c792ccae375cc42f193e129aa56e2b8cd18121dd5bfeae885db26095bf635c86bb002d5bc66588c7897a72f4c408906724f31ae43ef895aa10b004c00b803c831f075c0c5818f0bcd2f4e044927892ff2044842897f20ce058c5e956e78026005c00f56e598f2080465856d983c202940cd501f88324af27e8c72126e6407a696d6ef13c24af2512cfd1144a34b218fc29d063e0c32b63c0db0bd15afe55384192d695af652d8bff15455ad65538a5f20262a42b58d30d239229f2b56d0e90ed93d9e1d38f66ad43295454e8caf15a55a3e52b8ad5195e2a7ab3cd68f0bd52f4e35c8bd2acd359ec25b882d1925594629a8d1eac7b1f743b6452f8ca219240c4852e831b06340eb563b8aba16baaf9d29b10495786af183d6a9372b64a4d85f89027204c1ec55db950e56be569935714a9569e56f8a9326ae2982ac9c2150fc556065888cd914f55586151878d0ecd300e0b18c0316cd3a6e0358e9a9abf0a7c1eb4c039806357a3f4cfb11cb50c2e18587e8aa8f20dc7a24b2b8226076c0e144d589aa2caaa9ec32f150d54be2c38510a8e71fb41e883d905b25b62a0cd41914bd4f0e913947308851eb695993c30f59547e58b946d10fd543e1548e10aa0b0c9c16782d907a153d6951864aa9b70b5466183d6a95707b4549547385fa20a2a35c7872399515e5b382a50536576c041515b953a2a7c5548aa322b62a9aa23c2a323221daaa1fd40f0e021564037411f823e2b52a0cca5714b6456c52a54138056114aa07c70505be1c029d4d1fb02c256e462e8080a3f7021c04491faa6b75a041b1531b96221dc457c4dcb95122a4c5488dcb150d4b764db89f714662d2a967c9af13de28ac5a552ad8aca1eb27d8cfb107ad4a3e415882105fe0c9a922c67f17ed08a611482faa453253c2d1521b845a07e4144514d8f521c02877c5190a2e156c2d750c38e8e0e9c0864fe3952a019c5324fd180c20ca27a2c839036935de3288d770c953abea7c8f450dad3a0e1be838514c5393e43a8567272d38ae1be8c8c9ac719fc5a98bcf1d0108ae16e822a9a5b0bfc1464cc385c210525fecbfd2489302e24b8700946b2be4a238cc2939f14cc32743598ca2056c34641e99d8249e49e741b5906a07a456b81e915be06d442180f1146a2b741ac8ad515a62afc4f38a23134e48443bd877d084a21fc61087bf2da10d660f48adf108603c40da8a35084a530439f93df1fa21e1c1ab90ef1c2a1c0c9e781611816273c8a6898d06b2486a605c4971d5e42e2522cd2d06e128d6605889b2186226c6058a4483d320d40f48a3493fb53e4715480996ce393a269c33b117107a642180f1036a20241ab883503d10d5e15590ef28361f2c00a816107ae27f495941e9836a202460584d3108603c4877922903d2058c6b18e830112263490d80dd251e21241ab884d273a0f4c1938fe322a94a3e8778d630112058c4c6921b01ba02fc95a806d0a5a507496d87b10ca6333c5628ac31a0629a2914c84301e206d440490ef18160e9c13181e902c6358c044898d229a486ca3992b5017e1e2c29694570ca6333cb504d6382c6110c009881d07a64a6c6b1514d82c602244c6921b06b64bc473d914ca437058c05e8ed71cb5263606c8109017907a642180f1036a2024877898d03d2310480550ef8f9a0aa4a0d41e98a6a06d4404884301e243bc044900103d21a3c73d92b30ac233dc4f8521983a62982877c017088640d403590b8931b2634041808501023eea404c83510113b0640880152992503a1abc16325660d5c29680bd1dae1942741d5e3044a0b74978499588063a0c9ce93b5010643ba404c4d3108603c40da899505562024ad381f71d82094418383091c213b0642180f128e60ffc200929b169e3b3c9db4d4f9d822b12404c84301e206d42698995148a0aac1088215101250643b78d4f0ab22e1c767864d02c2489c71183db10be5afc58b4a458556006420192bb27520f5c0ad8b391a26564c4044995908603c40da90c3243226541ae83630752) (ReplayFast.packedGroup 6 0x12dc2d08aa509de13ac23b8a012ce2095489e88b72a6944f619b8419162628ec4df8a8f1a8a0df4336866f22062d24463837301fa0122500c67923965cc44f895f90c4e14b406d80e501062ce4b1646098d1e5024304913d29662804329975f19fe5032500c6b5106a1824a9a84771076060ca04913d22ea52cc3478091112a3acca6894890c4e5a9c2f38a0101d21be48c8916ca913039ca748c112912087c25254d1871257dcaf78c33263d44f641a86b50d761ae434781831076204476096fd00265c8403f93cf003e405e25b85a119fe194c72895348c13502441d868f0306405ca59913d0c12194cbaf8cff2c7144f6a0486b51076060c80b917529661a3c23b94448c1320d435a8609227952ce4cf8ab71576286ca32cbaf152918260c1883b0d6a1ae426e89f10d7620d4a04901710da14b4a3285eb1efe036c0728c7d00de1dbc7ed96370c1151963f092bd1946419a8bacafd2bbe2a7a80bc6bb0d721ad434788111d825bf4009972100fe4f3c8338a3912a624b4019801f096e380c1ca832f22ea168467f80a302fe19b481485f9219e1ed436b882d0396405aa04c1830cf2222ca04886f10e62ce40c381910c9e43a48e54f7b8b922a2454f8f7b08ee328aa22c091071235e4b3b931f15b22a645418d610b423f6420c83dd09d649ecb43834ca63f12dc70190cf18e213ac81480af020a20b42b8931e9ef727cc5178ab315aa2bf45448a9f289a01fc2d083dd06620b9467f8fd7069a05fc275904d09663dea736c4b701fa324c8a88e6d105a20c42e087b50e322d949ecc4231651405e98c972e830720d4583883d0305203e38984ea84571dbc80b41838456060c33c880ea5e30c9410d828e99bb19e458447ad8ca655c2115c1830cee4dcc33d88350456176c2f087ad25663464ba894b506be10eca0b821b03ae0154a5947ad830619e4ac442b182c6300cac786510afe209416782d925e108ae41a81830cf219dc9b986530f5a20ec11580ef2b0e4acc1588ea32a621c22603c37b22ed0ac657d945915ae2ad457884b728ca301411683252c4e086c14483a500a508ae41a818326e619e433b865310761724457822b082e10e421d82b1265654c41c494b5017e039ca6242b187120ac401c8b0915165be457d83f327b20cbc715954f047e0d3474f81770396028c2b48f7a84571eb441d889d2b72561c95983d105360a7c46887e6830720f4115883b106a060c0778cdd0f5a192c3248c072d6e43a4aee89730aaa02242bf85e70c4e511470a95eb00de0c9c0ac88250dfe425aa22c8350456301c3d6864921d2060cbb1883b01de192c0a18f6b15160e245508d49a61a35245cb4f6b95222a9c20c975c980f20d40c197632a6a08ac2f580bf2eee3dfa305cd792ab25d9463e885b2ef508ae41d8835030603bc3d6864b0c92056c11590e92a3a5b8c3d48233842e1c0a115c7ad0c92192c0ad883b106a060c077943f106a060cbb195350f5a192466e864b02c244fc0ad8b67107603bc305822b082e56fc2b485250afe01bc15b8233064a22344144233a8b208ca305c7d52b7d08ae41a87ad0c92192c0b0913f02b62d9c41d80ef0bd6178c3728131025e56fc292857f0c1601bc14f94e707a208aca2a4183907a33743d68649106a060c4578f6b180e596caa2843c980f1eb47b58183106a192c0a19535180d3dae41d8183106a22bc66e87ad0c92192c5b3815b02c244fc4c180150b16149444e806f082e0f3cafe90e90df2085c1c481f728aa08b415895eb2a5652d2158d27b1515060e41a8cdd0f5a192c324883b1ed6089ca68977d2d6e42f43138555282e5534034815903060ac4a7795c104325112ae0c3891af251dc10981f7045a3794550554d979e01bc43a82dd0e05534687497789ed71eb48578cdd0c9619245b3815b02c22e0c446913f07a24e5c29295be97070f345c188749c870c84bab4cdd907a20d466e87ad0c92022c4b995fc99bb022c3d6864912e6021c41a91cb098a02fc21c9457257610e47218cdc986b072c93547ad8f5a20ec41a80ef186a4dcc15b86532ec61ad434795c105ca3dac35c87d7087257ca61ac835160e1eb441d883501de5d84bb186b5186a5df4b5b940b0932128435d86b92a9a1ae42d6977f0ede1ea437f94d118fa2c22bbfc7d711162082bbec5eb0bc657e431380e5287d30d6bb087ad2ec61fbc41a86b50d1e20ec61a847715f626dc4fb8a3315ae2ad455084b7205213ac8678571250930d6a2c85c92a6a2c24bbb8025017e1794313811915f627dc56b8aa115e22a2c61a8f28aeef2a8454583312eed5dee1c4834d151545362f585e30c4e03948a657618f5a20ec41a80ef2ec2225444587ad0d723e2c410879b0f52056cb3cd5552cf15d863d686b9107620d4077888b112a2f9435a976106465702bb0d45928c9597e8938982aaab1ae40ad81910c9e3ec4b7e8538a9cf0c9414782df1049519657d955515ad449e00a82a529920f423d6c7ad0ca619e4b2f87ad0c864dcc35c9127299209aa893c83b0d6a1ae426e91270f5a19047a786bb29cd1eb635a883b0f5a11dca3255eb874a4d22aefc9b3145e2ebc580517d95120fa458047ad906a1ad43d695fd160d1eb641a86b5224e1eb4af5862722fa11dc41d9464a2fb54d42f580e52bbd1eb689386bb0d7220ec41a917d160e5d8482c8d510932))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c9a38fc90e2a0ba463c84b511b9352655d8add161e12dc6c485a127fa2bda5c9ccb1106528868ea8d450ede194c3b293050c9614b4b00495b83f6060c41d8b370a6614bc33b84db0b663a2a40ec83d107607ec4ad8e8d1ef61ec43158091103a267c55b8abb14fe2a54a91910d26420f7463f91090662194c47d89150c964f440a19056903b20ec0fd895b1d1a060c7bd9175012235240cc87b1044e380c40e930d2d361dbc32993050c92192c296815502be01bc040823324b23624510481d9336276c54c8aa314fa20745c986991cd62f62701c83b03f6256c746883503063dec8ba87b11522270c56e8aa7066241cc20c8e029a9320ec0fd858112b63a340c18f7b0fbe089c95e8a3920ce0e548ea8d4916b93dee4ad8e8d106a22bc2c081fb030620ec44e883d1af20e2420b843d0372192c32996772a465a6c8ba8e032ebd3a3641d81fb044e060c33c90af0c964c143248b7b0a5a33ee0aa8b39111258024adc18303f657945db8581107620d44578dbd12b61ec43ef8ec1278a2f4c00b8013065e00cc41e972101224f3c752907323da360c34c926492b720d40c181fb2bca2edc4578069107633ec44e8cc323220b6c16f843b12b6449c3a9908500c20a242d34dbd830607ecaf28bb7107636f43ef93c500fd36f60c181fb1076227421d895b00fd2ede33c87971d1928ee42e8b008b0320d40c187e103f6021c408883b044e20f451d8b7b05ca22bc8ba94b3113a52e43b78091176e36f413e9309261a266c4ed8a990b4212dc34e8f55071239b42c04dbda61a28025dbc835107a20ec0c1808703f620441138b7b115e45d43f0889d082e52cc4e18aa72d0a0cdc23b8e03176e131251dc835107628ec04881fb0306204411387e1010e2dec45794b3113a0e246bc8417297259dc3b78dbd1c064c344ed8a99154629f4b99869d0d3212dc2d08cbd2d6249ac2a684ea9c0702445018add2d0a556434c8477216a499423d8af69b7b060c0fd87e1106a021c408883b044e2dec457889d29721dbca598a3b288a11dc2628c7d176f194cbaf4b7b8cf22dec98295d10942566c5d64a3b90762bf40c18811153e2a241988ad5145e27cc4d981fb044e0b94043808b289a3f641ee8c7f069a07e405f8a3b0d3223748868b0116f62eb4b7f90bc94772acc57e85a119fe1b5c32981d31ef5280654c901715452606148968c903b266c4ed8a99154629f47c884b71c0640a463890cf213616843da882d0b821b5c901819d2e5d182641883c083f720d40c186b90c121f2441d80ef03f6375c57f90f92ec62c4ca0686b50d762074a9a84771302129c500888b208d280687484a50ed2156c971481d81de2bfc55c8adb096e2a9426e8a8f103a11dc57f8ab901de26042758595104a27d617c876693031dbc3c3935915e920761988ab915b628ec4ff89bf13e2453457a86db10664414948876f1cee05b437982092dc907ee41d86b50d722edc23b86bb0d1e27d40fd881d00265c8400a93cf012236f240ed01d03061a3c35a86b90d7620d441d86092ec62edc23b8a0103f653444fa87c901de503440e8a95261a1dbc6d7898101c2179c31394891f81407641a86b50d1e3ce40c186b90d7620ec3049763176e11dc50081fb29a227d43e480ef281a207480e876f1b5e020c07085e70c4e522481d8a6b073e57ba81dc68f096e380c27580f30b2a02f4412864728614076986899b263e2a620fdc6092ec620ec5808183106a1ad435c87c901de50345db8477103a2a7c35d807f13ea2804347862b1b8e4c343b78daf0106028407085e70c4e5224538839f153e0f8c20c83371dfe08bc0fd907903360efa4fac83b030620d435a86092ec61ae43e480ef281a2edc23b881d09ba129c4fa876f1fae4d6480e8af69faf2c049868a9e903b1aec35c86b50d1e2044760881d2dfa5c8403f93cf12a636f6496931e94032edc23b81830d7218243e4883b106a03bca0697630fde1ad426e86bb0d1e2804aa2917d29a23f5c95e80132e4200549e790672c52254c4968033096e380c1ca833110be0d340518dc7294631fc27590cf1f220b24367903b1b793f5e31582e52ae2267c50d8aad14fe2a541ca83dd066231f47eb8dc72a4631fc1a6866d0592413446c88c1123a240415d814d2c2555c63e4809118fa0b947c89571134e279c54c8a83221231fc1ca82c91fb22d245928597096a13aaab8c76f096e13ac2ca969b104a4f0442d86cf061e3c0c22c54d1938628fc55d931f15b945f631589b313e628bc5598ad515122c0454f917d00fe53443b78dc71b5e020c63f90cf1f2202841648c7911f64f445a25545894e27d43b794d12a5731f49ac8af6a9a331f45804a018d761ae435a868f10225bf45004bb783061ae430487c9107620d4077940d2ec61ad426e86bb0d1e27c4a9a8a01176d503633d93730cee190473b85ad28131da489ec2cf10492ede26e89f1176e2aecb908c7d0ede44166d7913c976f03bcbbe9105012213744f88f7f18fa1dbc6d7913d257a004c9e7906713922edc8848f91125a00cc63891632dc944f689e8082a5c70be4412513da5c617aa882ca8919462a7a500c8111d82004cb90807f279e419c51c832f12a624b401984b7072a0fcc1a58c71105a217c38c82c903be4412304c8350d6a20ec35c84dd0306182455c8dd715fe2b6c58688110fc2) (ReplayFast.packedGroup 6 0x279416e85a707a13d3e048860f0c3600648904b2d8116024424f8b2d281e085c14f945089fb02440c187ad093e3cf441a8cdd107619dc9b986531806503c768874909fa169c951864510ca3d3c1ed965e9e7b192c5b3815b24a93b4621d816122e51eb63d68679298e194c42e8cdd0f5930ce457889c8f5b060c325815b16ce024492a8477107656940488b670c96056c92a954908ee30cc9cb88750ede56820c1c83503062c1a115c1d3070e26e20c1c0910306127c768865326e619e43d6822104561c1a3d6cf3d1da219e43d64f3d9da21aec35c94d52a9d350e9e7927f071e350a739ce7307a53b460488183093e17ac05f903d0c361ad4a8d4183906a060c5834e8dadaa225640e87aa830722540c14e8ba566449a0c1c1831a9319e4b1041838d761ae4bb880911a92060ca1080e12a9211dc24d940b02b201bcad1881dadaa335c9b1418383062074a6386b50122352435d8e8b09225adca05808324920d8caa4883b03f208443798aa115de2b4c5028a6e9d171ad404895b51a91207640e8d489cdb11cc7694dbd8a9a151c36844ed89da2c026c4c4cb08e935260c180911a922d346c4847709365adca0585e702b2141c284806f1b7a390eaa494ce9b7b1ad441a8389075e2a2c5508ad71b1e36f4378883b1aa936f63b7887510de0f6c16c82dd05a6224c7e1830d051e08b47768a469b1f4e04ad74d898122006c35c868f09c217acafc85390a7e15646c4883b28b217246bc94cf005220cc2308f39091624cc584956f29be19bc46a83eb07f229f26c4cdf110e935260c186bb1a9211dca058ed12492381c41d887528b2533a6a4c091030617ac92a81911c0e21d4a6391711efd33e63aa80510a2930ce035849b24a9060e35d86b92ee21aec35c8439030630cc959912707a20a6c6c74c338d6a024488e849b2b6217aa5bdc0db0bcb186c2f241839076060ca63843901222dec619967922f130ce0b1815b24aa11dcbb94b7b80d601b424d917902c6560a0c1c1830d6a024460b8875272e1014203849b2b06472c5a695b094031cf414341838f4e381c0c1881d91163f922c0c255271507ee9c38d4315a9060e21c86bb0d7202440c181fb0a724e5c96d9127010507ee24d8559294e193a0c1c01b0922560ca538b7c8123060c5bd87c9107607ec40e822701221e1c9ef8f8b0ece1c0c41282f90135024641a8091030607ec5bd8d2316261f2440e883b044e16044ad8a010ca6558a2c0c8350122060c0fd8b7b0f92207441d82270b0219ec9b986771cee4d4c7218d908b03060c0fd881d0b012dee41a8091103a2a9441d81fb044e060c5bd8c3319f219ec9b9867923222c4c38181f904420874547908914ed33e698286490c9614b40aa815f00de464411989c0986720d40488c330ca619e4bb64c33907620d40488aff15ea2dec55c883d15b630cc3d88d889867060c04881fb260a20d4325815f13821924296815500de0a840dc889d260622ba5bdc18316f62cdc3ef926126e52dee0c18b7b106a024455c8b0d0b4220ec57f8d91107a2b6c25b8c330cf64dcc8c89636986707ec40e883501222ae472884c496f720ec41a809115ea2c3440e81fb044e060c5bd8cf90b01207604881fb030620d4af2881124f22edc2ced3c51b2113b657e8a89153e58c4577409183f6060c41d883501221f2407784ed103a28042ce878727be42a470a8e7d0e061d9c77587212b7a026a500c08912b619ec9b986771cee3f6c2d68825059e0b6416b8b431a420202297cfdb011614cc29780850ed203844cfc09b2aed20760c180910f9220ec41a80ef09da20740fd859d0112256c33d93730cee39dc2d6913d0ecd256e98286490c9614b40aa8e772c0120763c393df1f161c0c3b3882501360c8c4f2459d830602449a9809109da060c0fd8d230f921604329867b26e639dc7ed94a32c6e060a2c0d3052ba21312276c18303f613663e482c1aac257920e7c2211f95024641e881d106a07ec6de883b044e16044ad81cf0b3a06640488d490582267ca328ab6885703f41c7915324d10b06160842b08ee54c4382442b8dce02442158ad913762a8ca2e931f221213ac364859b10c221741f590ac8857024426c8f3d1866168488684eb096e12d446e87b708561fe4b24876f22d913666cf8a98858302441608ad913f626ec551945d15e6301436d833709b208dc11e883325e6460c65884ec85830b0479e8c330b4244345008ad30ee21fe498b87b511b928062d08f3d096e13ac23b95350ca633fc34c88dd0f6e08fc38d42c18682276c54c8a0119ca2a7425b8699197a4c5c5c68c051afe0b04701c9071ff5352641a883b030607ec40e8dbd044e380c8ba459d844e4f3cb908013002a01fc00b84b7003e16842758477098a194c9b9885d281e2d720e7c835030607ec40e8dbd1076089c701895b0b022c0451c89c3147e280c55d8add161e06642d084b71a925a1427787b10f6a1edc23b8d7f11ba54d4464865326e64ee436c82b715ee1b6c2ce8ca518f2073c0244e038cf2570c98295d12a6936f640e858103f6060c41a95e500da0ffc5db9027273a10ec4578dbd24f23b0400b801f107a060c0fd95e507fe01b4813843b24f20e24b9085a1273a005c5db8ec1125a28e441d883501224f3c25b8e6d09d649fc23b80e706c607e4a988be924490ba62d091f12156)) (q (ReplayFast.packedGroup 6 0x4561ff8cf5022a023c41d867926e62f4c7bd8227281e20f46d88835011e0ffc67a883b01222f4c7368679022a3dec9b982b70ca61ec43ef8fc3002600ec0cc90169b6320d404783ff19ea02445e98e6d0cf204547bd86531b6230ce80e8417186540c60479261002540766bc901d2c723ac453e8a9926ae292a80ecadd14be2a441cd8b649ef749e49e280129cdb186cb634bd387fe33d441d9373012239b49f0860f17a6089ca078cf5011e0ffc73693e10122183c5e98e8d106a20ec08a867926e60adc3298ee103323dec3d88fc30076405e6d88fe589da10ae6bc8fcb2c722184758911b133629f454c8a4b153a10ac1fd92529f9735e458789c3147e2bdc5538add14be2a442158fc90736436a7e1c4ed0e2a1b6c7c8caf3153a3ac457b4f7b906a33d4329867907fe04545e9808f1d1a3b8441d86770b5e4dcc048970d09be020467c82a1041e07dc1168db11ddb3cf4b1c8eb114fa2a6452594871dd93cf656e8a5f15220e6c7764ee1802a28e400b956513912f4e41a808f07fe33d408a9373056e19e432992791d824f1493f8bd31b2228e400b93cf07360cbc4968033003e03f47358b6522a6105c8188c3321661ec48ef4e6d87fe33d408a808f107619e433b9373012220d430d85e905b6089c9028e8d107a39b2746c0890a66347a736c227017e16bc9608511009e12b426f853513da1ec47508d7909da1c546048e931a7f2a7457b83e92c9d0b6e047809124f23b049e28f7a822b023c41d867726e60244045808710221f842d78227277234fc16d801b107a27b408a84df0c8a5d3428842db811e022c04388111a7e089c3f08091106a59449f080830c1e53ac26f82df05b633e41218e43875e0a1a69fc2270122186c2f4851101b6594441e84de99eb0ffc0478091106a2cdc98286490c9614b459e8cf5223a508ca1090c70bd601bc05f8d3f1a921314040883b042a0a8411384df1f9651540fb8515045a09c495796d5295e1ec4b50850d1c034d1c8ba4d49906a05846a1cd431b2134fe043881102c933d61ff8ca383aa02425aeca9d1013295456985cf88564432233c4df0a210ffe04780910d721aec2e7846707fe4dcc33b86410b5e328c5ae8b1d19ea5bf400a8013008620ec4044cf59036023a651d3730cf64ee48c88fcb0fc25bb25aec5cf07fe119c047881b10392cb61be8389151d207635d86b914724af48338b5d23a9206e3f088b687ff119c2e786b5011e024441d83ff223a508ca1085eb2bf214d42968b3d1cda01bc0e788098d761ae40478091106a33e43d6919f14711eb6041829d2c4510b6216842a8f4f1d249d543ff8d6a119c2f580bf0122178c30d883507fd17d61c18d3e865335e41c48329231e4bb4a8444678b9e1aec35c86b50d1e023c41a88111d82375cb7e8a3900264f3c00f8953125a20ec23386530cf64dcc32094471a624892233c08f102201fc76080910bea2f4c88e8467071e49fa2fac08f102201fc048838308cf178c2f5861b017e49fc5af8e011372170423385f5097e072459445cf8d6a023c04888350cf25cc48e5861b04da57e429685a728462ce4b6a45a7817e0ffe1ff850d954a2b6c27eccaf14b90ffe1c4918f19460ca6524822b150509b64458bfc83072a3c58985031ba5023e41a8b070122060c24f808f04da20ec24d955b2d6e19e4746418384da023c0c18329284620ec113943f281e4dcc324432990760ffc329832926550ffe41a8329011e060c262958d0a1a30ca194c5a704db023c194809104da127c23b8e4286530244136849f011e5adc0c188350cf2192c85e86492ece49b4284850712e65c3c044806902ca006441d83af04a62a8419495d484db060c048826d03aa4dcc047832b044e503a195c72f281d09fe2c384731aed09b66a4809103060756a469062811f060c27e808f2aa620ec0ea81fb8122127c9b9867704420ffc7688865165a52d489380170bba45620eac183011e13f4048849f1076554c324864b0bd605840ea806d07fe2194596881a83ab1f8c2ac880904321c1a047c835160e13f4aa481830122023c248849b03aa1e9ca6381fb26e61784ba894b502c607e410a86f312d507ee048849b25665474b718cdd053e085417192b504da0caa0eac4fd0122023c24d92b308ee0d040c184e1106a172433c864b182e4474b7181d50ede0b7c40e938b071220f441d80bf04aa07ec9ac9526811f13f40488b1d0f5a1e9c2e793730cee3b440478cf502c65d6a047c3ff10ca0a7c10a801505c64ad4a5a832b04fe1774140808e99eb13f42e7937307fe21947688ee10121219621c8cf48b9f1eb43d38835030613f441d8091163a19243259421167a0584432806d07fe337489f85cf0a720a7c10a8587256a0b8c67c826d84da591a66ed4572471219632581610c922cf42f58091218e2c7441a87e30a4a47bc67c8809002a090c108945703ed1eb627e85a781222c7433c90c72b62472a27ec835160e060c3d6883b0122127c79e937309fa17a42d38b2d02c6036c3288b3d0b0e1444289874900a1169e04887ad093e13f42f480bf0b4e1dbc5458383065e2dca2d3c183180613f43d68091093e3cf441a8cdd107619dc9b98653240a3b443a485a710ca0f6c1e8912705363dee00b915889fb060c3d6883b0122127c79e867926e620d47a78b2d09fa1dbc60687070e92) (q (ReplayFast.packedGroup 6 0x127c0fd883b01d6126c248808f04da13b42e782710f621ce49e2808104de0a8410a81f728aa08b460996bd0f5a2a9457a844516251eb6700925915ed1ce608a80eb03f6173c048849f011e124424d84ed04da20ec23b973484e3045407581fb0b9e023c0488491093613b4136883b093e11dcb9a93c5010209bc41e822700d20a8410a8b4f06ba0d8c0fb94550bbe09c4b8c45cf811e0244248849b09da09b424f808710221f8404194eb0f5e0b8416f909706c6178432544ed812220d433c96d519ae447459c8b1901d210b61b182db86be08441d841fb81d6024408a849b011e1ad435c86bb03f6038400987e105b62d3476b80bd0c8e05640378efd07ff0b8416f8d2085b74dcc32088091df90a2e07080910cf25b5466b8b4d03b23ee459c41fb8d761ae40758091022a124424f8477011e20ec0fd9569011e024408a8491093603ac0fd86bb0d72127c41a87e1010653ac3d782e105be4abc3d6938883f7222c87240eb907a0b6c41a8115051620ec23b8091093e07ec04780eb05f65504113849b07fe1ec43ef80130332057c137864b056e194c2ed9719085a013c77680391fc910b651084ec87ff0b6c0fd8115051603ac04783ff085a3a648189372885b20d408a84770122127c145883b011e03ac17d954102be192c3298c3287ff024424d935f169a01bc048849b093e023c9308ea90026191403e42db906a045423b8091093e07ec145883b011e03ac17d9541093635e416d84ed07fe10ac3b79359145610b2215d64d2c6e1c8216dc091022a127c047849b03f60a2c04585af107603ac17d82270c364b0402782db28650bee4088f7a83f70a2c07580190122045424f8477011e20d433c864b29ee487c5a68819017220ec85e860f0a1207ea16dc47709da1b6c68782db009e4b0216dd3590dea10ac97f82070ee22a32145c11508ee024424f808f0d7203ac35d801310220a2c35a82db10760bea216caf3135e27bc5438a5515ee2b4cad7842d221910ae53c877114e90ffe5518aa71b8a2a7217dd6bd103a206c3b896be85b7024404786b901d61aec00987e1116e2d32145c08f0d7203ac35d801310221ad43478019022a024441a8679169a20ec1458d79093e19e423b8389103a1dbc43a812907b607ec16d8509069a02fc85e42db951a596452441fb875e07ec145ca8f154a297420c901283f70e2440e876f10ea0f6c9b582fb24e625dc39c40eb811e07ec075826da4f23a32075c8350122045424f81fb1076126c2488477011e0ffc13693c5010209bc034954105b603ac41e828a85b7023c0488115092209b404083ff278a07ec41d8835107a2702145c49b04de0adc1138199093e11dc27682db0f62289411680391f9610ac2e78653051614242f345cf807235e47738c772cee08dc5358a0f148e173c53a428b841e0a2a512cd79268e3cf457989af145627bc5ae428b875e0a2a137c26f0e412706113849f093611dc30d935f2e3201bc0278ea109da0b6c3d889c1017e49b43298a219f221b6cb5586f5040e34e497f8eb114e927066bc89c11a7e2a1a4e0cf031af21b6cb5586f5069a34e41f492fe85b73f6c3b79359150e2a745108af684db20f416d83ff0122045424f883b092211dc047826d2d8600549d187e10ece1dbc40e42db907a024408a849b26be01bc30d849f07fe07ec41d849108ee023c13682272e3200f400a82db2c6d0ffe048811503f6126c248808f0cf242bc3258cfb07fd25de6d0881b2bde081c6578a4687ff07ec33c864b022a20ec048849b093e11dc04783ff00d2056c9af81871fa221d43b7860f103b206c9ac8ad514ae2a24ac28a9e9037363c54343ff80de2edc0b242a78d761ae440d801483f7023c08a84770122127c248883b03f60a9c35d86b9103a1f8404194eb05b71dbca9584ec854f1aec35c826d90223b04912807f2c8a28e20fdc8350d6a024404781151076127c35d86b908ee19e413681fb05b60ebc1ff85e70a120a9c3f08a251a5a01fa153c67908ee127c1ff85e70a120ebc24d8491054e01bc59c887529d60b6416e89770082020c1428d2c87ff49d4b50968f07fe21d2153c491093e11dc2ef8509075e0a9c57a8aff138253ac1ffc76f26b10a9e6bc8389054e4f3c93f901f16c90a9e1c48d7903b2020c15394eb0eda1dbc323819707b60ffc0fc8c5324e61ce46c793592d3d0ffe37b834b150d0b6e35a811503f6023c1368091093e20ec23b81290ede5a849ac968e83f719e4048808f092220ec35d86b90d6a186c9af8b3910de04a4447971929d600f208ac08f012220d41ff8cf50ca64dcc33b86791076045458e81fb003603842f4860f05b6089ca07880917a633e43ef852e99f316bc26f8cf897a7086c69083db10c20f2c51dd769154d202694d936285b7204493c8e5a83f720f40488115163a023c1ff8cf5107619e433b93730ca620d40fd82271d1a503c2d782db1dc206645e987b1101214442ee8a3a901312b44048af518122bfa51dd40f13e2145467c808104360a841b0827103ed20266408a3b0e361c5401c885d105e1b6c6728af3135e28ac4044a3b95de2bf43b88a3a99032bdc6048b0097a74dcc33d970d0102137c10a82a10a222d3c64042db810e594426f87ad19f107ee33c8677011e204493c8ec1278a0b6c0fd807f002e272451c85dd0db6007ca0881f92969) (ReplayFast.packedGroup 6 0x4a6a2b8cdd06465b0434492b2821f013c92840bb821e04a4329826b025202ec2ed867b0ca6043cb5b80910922127c0758835011e0b6cbb19765009e09c404485a905f6510c28c42719aee259c17d81af24a104a6094809101d602ec41e864b0286043c24f8477011e5d8c1454129812202ec08796b724d9043e04880bb092203ac047810f2bba1f5c3ea865118065b22087c0910176126c24f8477106a023c07582db021e19ec9b985e10a1a04a417d883d04e2105c41d827e84e320d41d78091093614349b98491093e023c16d97632b7245cc322883b04e2590c2d480850b260a7c27c94e709fd09c61d7808304e20a6427f4129811e5d8c41e9417022e536c158410f81d6024405d849f08ee20d4047976305b6192432589730b0e20ec0b0815b0b5220f4a0b810f0dca04a420b827f84fe2a3c56d935714b909fea2c83892bb61bd454594c5068e575a094d6e32a3a0a7c047809107a20b8416c8ee90bcd043e30d82fb0a3202fc0278b07290a043a05dc0bb0252194c13f826b811e5d8c18640bb82524dcc41a8091011e0b6ca078091025219dc33d865304fe02ec0758835011e0b6cbb1826b011220ecbb2826d011e04a4bb1865304fe03ac41e84df08e619440a195391ed509ae048861b011e332c1358e6d1a3d09fe075827f106a023c04882db1d46303213fc0bb01d620d4048808f05b609fc094867b107a143c1ff87d51656590a1ffc8350122023c16d80eb0252143c13f867701765d8c28683fe8a1f023cbb180911e9e143a1ffc3af26e619ec16d96430b5214bc1ff93e08a5f014428a84cf098e010c14f84ffa87a0f6caa183d1082e1cb21ffc5a9064a539c41284ff19860b54b74859284ff02ec07588350122023c16d861b04fe19dc287850d07fd143e601816304d619421ffc0eb011e024441a82db0176186c13f867b2ec60ffa286c16108764a8a1ffc61b03ae590c2d4851b009e0ffc41e83ad017e045c09d43ff960e043caa18a9125fe2e5453c427f8c92192c5b38161227e09ac00a8539008642142d58ec684d716a4a9740bb906a023cbb180eb0122022c04381290ca619ec135827f003602ec6bb94e3061a0bee0eb861b05f509fe13581290cf6021c07588350122023c16d8d1f287e20d4048808f05b604a404380eb04d6347c33d816504fe194cbb1976504da0c3641e83cb2a7228ea136c61b229509ae047812926e60c8433d87d7106a024416d9763107610e414d830d045a503c43283db25361c7c412826b075e5c6c287828f287909ae30d85e9017e2c1ca1e804f0a2e043c256826c8253328c075c091011e03ac35c86bb002609ac3eb8d5102520ffca6a86530d1e5d8c286951487ff126ca0592db2d4e0564037832107fe3ba2286c0eb0252038441a808f01221ae435d80130fae1a3c16d911d0ca64dcc19088091f322092276c2d5104904a6094808f01d61ae435d801326e60c8432980910fae1a3c41a82db11163922215c04f05110b6e39a80ee8253023c35c86bb01d6004c048826b0936502c0ac806f064204a46a887d72d4e1404283888b10510a9663e976e84d703ac35a809104d650840708b1d0c863b5c05e426b811e1ae435d80eb002609aca6a86530d1e5d8c0488e6d2a2909ae35c80eb0d76004c09488350d6a02440758b7b0bd602fc0fd41298036023cbb1816325b610e41e98e9b0a7103ae35d86b92a9e0244135849b092203ac35d86b90d6a1a3c04797630fae020c74596b7054a194c33d9373064220240948825232a3b1428292512a290a9635c86bb0122126c24880831d165adc41a940b223a492416d909684d71aec35c975901d6024458e868f011e5d8c135865329aa5452135c0eb0bd6024458e86b5030720d40c141fbaa3614320c1c0bf2a362c1a075c6bb0d72553c04880eb0922127c41a808f2ec61ad404181830ca619ec9b986430bc209ac8ca81fb075e5d94138c3210e9e090c107828684d710e4135418381d6502c0a180910922020c047849f08ee5d8c35a818304e20a2e41d8d791ed62beca9c881b272a4d62138c835011e1f5c048849f0d761ae4bb18439224e0a941ed9473048650f20c1c0eb2816024424880831aa2186c0c196a683f7186c762813b24a2013c1d641838122186c04787d70d761ae435a9763106a10e4893815b054a330c20a919528e604a41908243104a0eb428292cc81d71aec35c9759011e02440758741240a3034798940f0c361dbc3d493730bd602fc41a808f2ec61ad4aaa8d7903063dfc1c4885f07c6463a075c091011e03ac41d883501de1ad49b9976304e22c1c41d83210fae1fbc329976505ca1a3c27085c905160ebc0fd822d022a54e420b96b485f759041d6813a8517186c2f480bf15e2182c0278517095a09b4116828913ba22641864271a9aa03aa136cc0515f507eea2c8d7910660ca40548f3910360e24b3b8f3d2a722bec60e9691180a1c5c95f857b26f605fc4608ccd2601045614389dd0619043ea9e975481d7024441a85e324aa17ac30d9275030a3ec4bba408f811e024408a849f093603ac0fd883b04da038413882fb044e0a2c21584ed0112057c137864b131a02f432985db021e5c645e9805089db004c74c87df0a5e4dca215c091022a127c24d80eb04da023c0fd827108560a2e1ff87ae84e3006433c94f7051509b641a8091022a)))) (q (q (ReplayFast.packedGroup 6 0x1ad40488ad6817749dc2d08f73215612d405d4091812204a4373883b068200fc172868f158e27dc5198afb0b6a17ec7b88c7124ee12fc25e8b5f020a040c59288eb126203442eb8dbd091906be2da85fb020604145af91131ee22c946bf88eb173a034426190530bad05962e0883107124f64a1241298d6a2b5c01f868f10763ce4a2c82e5158e16d45ef8f7119c2444c5828afb15e249dc5d18f19022b12f408281032e5e26443ba81ff0de503ae2d084b3197a02ee61a86d681232c1c545803f0d1e1ad479c883b05ca2b1c4db89f715ae2bec7b88ce1072a0244417871106e2487408193b281231ad456b803f214a2b1a047cb530c862df201fc03f26e6023c05d87c90cf639dc7ed970d022a5d8c04881af02ca0204209876701363482048c03f26e6023c05d87c90cf639dc7ed970d0ca60454075883501220b6c4c9976302520594040960110761d9c129809b059e01f41d782871a81059605d88350122023c16d80eb022a00fc09497630f924dcc33d8e7702ca3f6c32994a282cb16a42999408807f02ec075808f0f92256c08a8b37012207ec88e927f1d32005498288351b22010c41e93cf2ec628e44a98033125a0b6c1d0816503a600fc95e94a3261a4424837866d26a22d2420d905c807f02440fd911d017603ac0478115166e4c1441e864b132657940ad8d49017e00fa0fdc0bb166e0454075808f0f92256c83397631472192c0a181af257a407c61541af817603ac094c4d9011d0456048808f0176264c08a867b035d0456075808f01761f2440880870122264c41a93050c96538c094911d098a179c08a8159030e10b404141298176204404380eb0c96538c04883bb012204a4047976301d6192c05d93050f9220ec408849f08ee021ca71899303f6179c08a81590106206c6d7876f26b23f5a094c0bb1022021c26280eb8d761ae435a868f106a024404782db01761f24bb180eb0252375cb7e9377175228e400a90851da6059493f80e70c36063c09c4165802a42149bb807f0742339c0e986d70b2a14549608477093e27249ac876f10b63ba41878458825302ec04781290176204407588350122023c16d89930f925d8c88e888b04d603a4a1185e70a0220846f0876f076220ec1af8e192ab1045673b806f06423ba2075c0bb011e03ac08a8129a6e619041d140eb812203ac248849f08ee20d404797630d761ae435a868f05b602ec3e4906726ee004c51c8015279e01fc4e4832f125a00cc4a986db26b21bd43bd877d04025bc44194115811e024441a82db0176264c3e4811504d64d7c04780bb0f9202444c9883505b6045413597630252103c0758491093e1aec35a81d9075e059441d80831b5e1dbcb50968f0db60a946f0832304861414146426b9cee01bc190882283af20544fa4115825203ac35d86b5017620d408a8aa515b60244047849103f620d427e41158d76024404780bb01d612440fd81d92ec604a420781d71126127c35a883505b61f24135883b022909ae048808f0176264c0d741fb969a4d7c81f808283af264c40a83211b5e01bc041935f03b20592094c09101d6124424f84770d761ae435a868f106a023c16d80bb0f925d8c31590f910223b047bd922512fe4ddc51c93cf00fe24b401989530db60cbc1c483f326b20d348f9877b0efa4334826820118f224fc5a28cb129e103ae35d86b9106a024404782db01761f24bb180eb025219ec9b982a72772190473b970d07461da46eb80611472421404d82cf0512171a0d7ce771aa504561d7840f065202fc0cb86470eda48cc180876f022a45220b2c15920ed04a609480eb0d6a20d42d385ea8253523404840eb8d761ae434788350122023c16d80bb2ec620447608f7b2dfa421402185150a2e165430d8c8524fd02ee05d81290cf64dcc33b809102ca12442f0803f011e5d8c329830d01d602ec094867b26e619dc04881650922178401f8835011e5d8c0d787cf2bba1f5c3ea8651286e3a14ace9558835f02ec0949373012205942f08835011e0b6c0d785a91012589441241af81d602ec094867b26e619dc04881650922178401f8835011e0b6c6bb81d7010e20ec0af81af01023a1410a9615275a0d8a0ebc49112ce178433b93730cf6075c665925110120c842828824807f024441a92b3296a5d44768835f043608540b181d7076200f401f925082cb023cbb18165012202ec58e81290ca60c320b2c09101762c74094867726e603ac41a808f05b64acc76888650a1e20f40b287d5256621940b285a903f652d440482d7104907ee05f85dd04e2146a0b2ce8b27b504a605d80eb106a024404782db0c92192c88e812903f65adc2f3850910765adc4b980890122126c24f808f106a05941d8835f141249220b2c973011602240b2815929de084484b416580de059410d832500324b620fdc0bb012244740758129107a126ca8e96e3256608541b1835d017e09aa094c0bb01224474075864b106a023c2f590c7017e04a43eb87d51a9207ea094c0bb0bd602fc04890c7223a20d40fd80eb017617ac05f8091218e508c88e8649106a023c16d81290b5214942c3851500de4acc138c0512c4e09ae1bd94c48253192c0b085eb017e0244863911d106a04a421c8d428253192c0b085eb017e02448639421223a192404788351076350c66e8129256601442d591ef0a29) (ReplayFast.packedGroup 6 0x3c413f80970126025488d8a1710021b641c4841927e109fe31582e5007e17bc41d84bb065a023c11380f1074612ac2da911317be09fc34e8699118635fc4a382b10a0904d601f84f9167a104429a852d09be335c26c85110c4a04bc09a835e85631a6420c9285000e0ac2282cbdf0b6a17bc54e86db1e32417c4da84ff867228744c884c589023d6213fc2e5007e17bc41d84bb01e216d48898bdf04fd12ae2da9113145e2a7c5778f190712106419b8caf1bca0dcc52b822d020a040c15885f9068e1664259857b1eae1ffc5598a71061e013c1d2828c868f2f7c1a38b2487472f7c15284ab0746024c5098c83142d0e8e34c869d071235e42da911317be17bc592905f098a0e8c54344c59fa631fcb5c8ff5047a3792255c5b5222617bc79c827f8bf212ac13f42a5871235e42da8a2f153e2a2420c8de5243a3f4c6e182b1054a17e21d1c41907450cb64088b070a0a023c19683050f6212ec408883b098a2bec58285b522262f7c21c92bb10220b9488d8a8b0d3a1a648518a8b09fe389c1f78ff48a131a744618b25126a5cac66a86c923e23eda262c83b097616d45ef85050872023c196830525761ec440882e50bf617e479c8afb15164874713959e865b334c21c88110116300c262886b080e21a420294572dc64bf4383808303e21fb4109832c8a0b12ec41d85b522262f7c408945905ca023c26283db08060e248388afb174613fe5aa8a8a897720ec047842d044e12ec3eb83bd91420ef417e8823248a110225dc03f085a20ec0478227159612ec563803f152e570c5d68a8103f231fa27ed1ed250912ee01f8acb107610b454b808f044e12ec34c8a1f05ca278c34e8d7f11922b144d185ef01162b0c56387e12e4a10641c489e1195e4a14b49804908b632cc26f8aab009e136427c83030ed913e67c3889c89b32cf49f744c599ba21945a944bb885a20ec01f8ac5159617bc1728091007e348c563442d807e204456343ff897a12fc0b28b790bf50ef63eb88a111390e8e2da8f19068f478c17d42b18d321a742da838917be444c8f196f911ae2c9446e8901029a0ac419b8eff065232bc1868c7886530f7c22882b907790c3646b88ef00b6199c2ea8a2901a2077c63f42fbadf249ac5a483df08a10ac65518a9d1e3240545a496b919e107ee1ef8b48811f00fc0fd86bb0d72023c00a96fd00261ad49e7803f0d1e20ec1588a392dee045601f8d9d00fe0054009804312a624b401985b5007a17548c38ce119e63dc482692770da25c1423b90531b7a5c8425f85950a2a03bc00f81151e5e123411d8f968563023c35c86bb107601fc6eb803f0d721aec6ce86b5279e0054b7e801312a624b4019868f0562007c6708f71097e12f401f8d9d0b4a419c1c1832f284a0414081842127660192158d6fd0d761ae40098015007e36744a9892d0d6a4f3c3478ce11ee212fc25e8983006649dc94292bd022a27243c78cd317aa21d49cb888f260d045608184bf097a041459485b50db63c6408a829f8f6e4d1a0d7ca3f1602270c5538337017716d441986e31ee23b6c670408f807e1ad441d80bb0d1e023c40880f1035e18ac1454299917225d2145c26b1bde1fbc172828b29ae07fc01d84bf097a2f7c79c92848517276c50b8a9f154e59840ff84bf096e461cb8286d1118636f4914426b957e2b3454b83e308320e2419b933720f20efc1e08eff03ce40e40cd41af85ca45d404881ff007637bc25f84bd17be3ce49428bdf15462a9cb309277230e5c143688dbd21660a2c8804091957e024456440bb811e348c135883b017504fe3c7813f175902ee14c803f0d1e1ad4172808f102203c479c827f017626ec56c8afd083212fc25e8389066e509205dc03b007e1a3c35a82e5011e20440788f3904fe1f840d78ad5134e49dc1c48419066e278477f83732bde08f4388871301760a9c54190e518a21d7456993dd0ede0a7a153caad066e0e244d383dd00c60d347ec911f014612ec3a48ad2835f00ec01f868f0d6a0b94047881101e23ce413f8bdf09561a3c93b8ce117be16d401d87e110220b941c48419066e3bfc0818105054a2a248728c510eba2bbc9ee8f190ede03ac0d785990af61fe2152c03b07ba47fc7b2801119363fd214cc03f0d1e1ad4172808f102203c479c827f29363dc456a89a713ce0e2420c833713c23bfc1b99277047a0a6454190e518a22b4c36d8715053e1d7497b429f971a4d648fb8dbd2be90a6619b841907120f74031834d1fb247fc0518ff511621ed438a427fa926266c54f8a990bf217ec081810513221b8c19c806484d7023c40886b5007e20ec07882e50d1e2afc5648ac501232a5c4f18a1f134610641c483371dfe0dcc11e8103020a264481485f90f6a16fc942408f906a024435a803f107603bc135808f01e209fc6f7803f157e2a6456a85a5150635e41ee841923d655f45288a73009e31fc93d8323243509fe01f808f04fe5722145c66924ee5c14968427f907600fc047809105ca1a3c2d28ac70b6a26dc5198afb15422a2c670841902064232047c6b515ae00fc34780910fde2b1c2da826b09c20b947b88ce122263ce40478669230e1b443698dbd0ada168c0ce8b3a811f02440478b0884e312f45a2426b807e1ad441d9482811f10e4047938c83ff3dc46f74091812200fc0fdc83b1e8904a601f8ac68123)) (q (ReplayFast.packedGroup 6 0x5c4a98033125a03bc916844121524892124c0bb0a121f7c1248b372536200c81345098b4a023cadc80bb275200fc0d7883b1b3a28e400b801500fe24b401996f712a6045413987b10f92007c2e386e71c4e47b46678cd507124c8428491e3018a360c7ef4509a3da435c34c869d17b212ec210850884e74ea451c8e1105464edc13988030d19171e01f8d9d1472523c91245a5811e02ec208cbfd228a0e8e44693b4860b235463c88b9060a040c8a94129829a0f1205dcb07007e02ec09495c884e3087c384412995ae02ec208883b02520e8c2da887900622c243349187077a420457d824d071216d42ea80bf17be31b454585a5084208fc8f1837706e203f4081882f0672034438c827111d116961c486e7164a35fc461893112f61f0c8f68e27143a22e493281031b060dd424682370a7e29cc10f94b48a1b0e248f185b5077a093459288eb17be16d403289b506720cbc4c8942a87472beca2c862b00622c241c48bdf0b6a2e8c33491870baa28cc5788c6d1e32464c243910f074613fe8f1844087470e248c384810cd2464c2da8f19146617541de842120ba4b746bf8941018a0e8a220c5b51e32464c24088c111aa23bc50e837316ca040c0684411807e02ec2088aa11bde2b1c5848bdf14662eba208cad7007e02ec41d87ef115e10445638afb00622f7c519959116120e24a1d824d2e0a11dc220841723c63f5425d87b71afe4b7423e8a1d24c912ee8f690d725aa4992220cb09007e56440d7808f2b7222743f3858b11a2192468392ad0e0e0864abd44118fde531ca2c8ac715f616d45d1959116121434578970507ee0fd4ab9931725b90d1e8f48dac86070b4415740bb81762c1a080c21f074a0d7205dc83b10b200fc05d8ac7136e27dc5198ad7160a0e2457d85b50b4a03bc545832f21460934aae8aa12c6637946b08af1047e040205dc83b007e2b1c4db89f714662b5c1c48afb0b6a0ef412680bb15420cdc20c84fd195e3bfc9428e6723c60a9c003830c849b12fc18140bb807e2b1c57d862b049a389c8f680bb047e108452240bb8b6a0ef457d8a3313ee26dc5928d7f1282326450e8441136a02ec373852e849b00fc56385b5077a2bec51989f7136e18ac3db8b251afe23ac4a08411151611041268417068e1c4c38795ff0bf911062da8afb146627dc4db945915e220cc4da8f1909fd10462da832f2e7a019429780ba868f478c2da83bd06e20ddc19d8a1d01fa03442ea85d70ca6199c82992f724d61b24400424d97c6056c5e78c170ca643f4126432da2362f7c3fd87f923ca49aa18fc1f904bd0c1646e8b4502064122181c6991ee10a9e19b84190b6a399c7f68346806300ec01b803113cd0a2e0e98a4c83ff10eca6496e6835f20d40d78d5903fe0a2c01f81af107a37ba145c83d011e07fc182828b035e1f8401f883b044e12ec55f8ad915322b4c56a838908320cdc1b98371054e0cb4116957d14d60c0c18f435988222cf426c8f850a210c0e18187e1111a4c0c33f8440863f1f8427c831f0a5a2d4c7bc432d810e594404142a788320cdcabe8a6b0db60e244f38a23134e0b94043808b274653ac981876f02da4d643798c69091247dc1538e0311a90c1641d832c851720f40d78ad684ff20f456b41ff907a06bc4088ad6835f00fc2f7883b035e03c44088b06835f20ec01f827f011e18ac182822705160d640d794d703fe19a45eb85c6821b013c08645c7a30e11dc8548aa083ff16d42f782e5147e270c5018aa7066e0e2420c8caf1bca0dcc1de91e3047a040c4c881ff0d32237446b830d120231e4216d055065106be315803f011e09fc41d830506b20a2c113842d025a16d437385ef05ca2c3c51f89c314060ef40d78699164a50d4297c6990dc21b8c64c81032a5a00c43868508885b04b458043598bde09ae5668a9708320f8c1c4928d04d50a2e41d83050bde00fc13f82e510f218ac1ac842d0fde0a2ca6b852f0b4f19a4a999187090212242438669199e16d4889869d0d322f7c5eb9193142e32ac4618d7f071203144a383a3943a0e8c825452f947e270c5018aa70d321a7451e84fc8a4b25e43e1442d86b220ec182803f04fe351c21692590bde1b6ca47880d154510b62f7966f1a8d0d6641d83050bde00fc13f862b159a2a5c561835908320f8c145838925190d6601f883b158a0c1454b827f159a021c0478ac90ee22fa4698885f23aa07e432983db2be22a02182c83b007e09fc045808f102210e4216830501de149429785a70e0225cc2b083588b4f1ea43cd815b29e914be045864b0c92056c4b9943e8a4b2044a2c87ef0b6a17bc172803f15f65a445d18a33287656445848af1090e1224b82919311864b744a781d12ca5143e5ef91e118f20b2c16386f2860b09fc01f8811011e10e4457889d060a5b5a286d59116122c1490a8af0898b2e2c10e806e86db17f41b68718877b1a748fa427f811e20ec196827e87471a7436d85b50bee040c38c84c516510cb63eb80ef077909fe41d808f065a089c13f83a30977021c04587e10f1e39f4b1b935d2b7a2d021d1c03f0bde20ec19680f104fe023c1138aa1074607e4aec821f2ba90e8e25d808b011e1c1423b89731c8e335213fc4bb107617bc01f832d01e216d4172862b17be444c13f8a3715fa2a8c1c483371bca0ac41ff85f884ff00fc2f7883b065a) (q (ReplayFast.packedGroup 6 0x1ff62e78e168fdb339c52847e7a8fe3bfa3ebc08b064d05460a895028f9f08dc25a87b50e351eb6959849b27e51e7630e96c68ebb1dcc99f47398f32364a38fc4b1096a2c9a2c2c65b0b091c367298aeb0caa2b32363d1af0f011b1694d93ae837f06fc35a46c38996124c28a46bb80de2f3c70946b98a561d9235ac6c300621b1a344c8710aca1a1a305c031004116962e785a50ba9173e2db85b515a1171e32a85a78d22143a2d2ce530caa2baa2cec11f15bd14be1cd8335192d148639787008a1f33546d186d108ee1b12286c0a702fa2cfa284c49f1c7514163a285018c324812208caed0b7a10420a0c0e9075218749b7814089ff2af453d883710722c0cacb8adf09fb20b4b3d44d989f21c0404582ff09b2208227cc7011d2220ac26cc5011f1512ee2db8aec89730e9ca5544ab8ea25c52152c83106760ce42fe83bd132106d60e98387036a22b44dc82a5159e03345498441a1ca2c2a152c85917fa0a920dac1d301fa17bc1c381b50c3242f405f8120887b2aa42f784192b4d10b61af92b501d20b7c03744118bde3c045af436d98ca201443a43598482243c4898c9900f216fc34c84b90bf10ca68c8870704420864962855700dd0a9658482a5215e00c44564317833e427a186c03116150ac60e58c2d19150a9e567962b15f10a9634780312dbd09ae1c38a5c84971e3475b88228493005c8064227829a415a0ffc73122d906be98c81ae83eb08745c541af871206bc0f4c77723f106be99485b511aa06bc50e882f097a0db20d7c5b500ca1b84371830500ea30020afc5b507064dec8518f19049a0ef45a541338e8216b2018c835006103c676189fc81df54fc6894031907a00c205dc79d104900fe5668ac91a622b0a018c03f01de00c441d80f0811f4bd42e94031806202ec04781af01de1f7c29992610eda3a3400c82ac80ef440c99c92a4806304cc01f807701de023c3158def04d620ec11394d7025a00c45534133807e01dc07781af0c5620ec09941358f6e37d2099cdef29ae09ac0998031871216d45ef8031049a0ef419b84191bca5be48f18373047e08f4592810311fa10b480c41339336276c50b8aa72cc24af454e81990db633542449193049a48b40998421164a23745a4850f24ee48542d341338b6a266c4ed8a17154e598454e83890baa13fc8c3409183ea092a03bc08f017603bc03b87df0a66529427c407780ee03bc54c80bb011e024441d822718a22eb4541811583f24b92048c0ef00ee2a6419b81af279e066401f8abf0176023c6918ad913ce288c4d38ad31076089c56a8091082e465ca94964909be0e246f28115155a0d64328409180ee2b4c04780bb01de06bc9e7803f1a462b6441d8ad50db6089c54c833703322afc4f38a23134e0e2420c8de524e2024426f8115155a447c1ac8a83287213e208acbb9090e12d4389937d1d2e0ba2048d3050a6a2d4c32887971a6e0c5a03bc0bb011e348c077803f035e02443d887d9044e01dc3c78bad024e1c0404d84772302124c24e876b022a0664b328ac51c4e07a203bc0bb011e348c04887d9007e03bc0998031044e1ec43158bdf026a0cdc2da83bd071210646f296f923c60a9c57e8aef1e32092403b823902be07fa124cafd09560a920afcbdf065a14843ba8f24826b16d41de8a17153e2a7412691ed268e0924594833b24c904ce01f87d90f62268c50f89e3152e2b145618e0d0e2a12fc27e409181de02ec0d7808f026654a4048883b044e137c73f862b007e03bc05d808f1a4606bc21e919717be00c411386510a3a066420b838923c65be409a8eff054e348c57e8bdf035e10f40cc862b111a07fc8728239054904d62da8a9f15462a74126961b1e3249ac54a835909b22994022969c8123023c05d8133035e03bc21e91970ca214740cc9529082e348c01f89a3143e278c54b8389066e20ec11384df158a37941b99693047e08f4081809113221a642f984fd16f21c3c236847728b6057a099c62b007e03bc05d808f1076348c27c82270a6a137c0d781150332227409981dd03d239fc28e803103fe0e2409a82a708325be2153c389049a2f7c1248eff09fa08fc38982b11ee104d6691883b09f214d426f8227007e2a8c54e961b152a04d41ac8d3928f1092620c8421164a35fc4a0850483ff2f7c5178a9f15fa1064577838923c616d478c82a703fe1b742408cd508da1ff425c926a83ff0cdc1b9810311760c14480814d065107a628e89a3143e2b1454b838908320cdc77f969306e608fc081809113221a642f98d810dc211b423b8f5f02bf2b0c1ac847b155504ce1138253010253dc0af86530cfe21ac981809b130e0e240998ccf017e02f41b180f3021235e4656949082672b1454b84192e4a5a4c0848287051204cc0e14115a03e4af46ce8013002a01fc19b85b5003e24b401989530712478c6578de506e609341de823f020613f418682a681df02ec0d7808f007e03bc20881150b3903be05d81af011e00fc2d280ef03d204563ef8533166a1944683815b170103be05d808f0492225c07785332b2a1db2077c2490876105c01f85a5035e02ec41d91571472004c00b801500fe16d4b7b8115125a00cc4a980ef07121a7434c81ff0baa33548f18fd509761edc6368b250a1a110429740ef887628e401f9157230e11dc1c4841723c616d42ea8013002a) (ReplayFast.packedGroup 6 0x4c00b802127aa08e44e680311e6a37e44fa90670436304c51449f5802a005c0098239139a37e44fe8d91055a27d450e8867145a3c7c4b24a2d80424f5400b8015002600c411c89cd0d0214dc6fc97372a9d28764fa8017002a004c11c89cd0d0639d4aa749f580424f5400b801500260cbc4fe8d91072a0d0411c89cd0d0611f437382ad007a2ea403083db26d649341a68e9f051202fc93f96412c3111f600a8017002608e44e6802127aa27f46c886e7055a00c479a803d00c222849d88c6520ce0f6c9b58395065e11f46fc868105b20a2439b874f2b560d3403f9721017e365474f93cf247649fa23ec02127aa22844fa423980424f540188f350caa005c009801508fa259419b802127aa00c479a89fd1b220e2411c85b7055a254c49680331066174ca5186390c6a20ec2318eff0a3a150c03f81eb0db63d0c4e4954f056e1e3c962447d93fa36441c4823900424f540188f350b6e095400b8015002624b401983b308fa0cbc19d83390baa02fc2e98a2d0c7218d44b5817108be121c50e88bb168a23fc47788c50296034402681c70346048a23ec01708fa419c11c802127aa00c479a85b7002a004c2ea80bf145a25ac51789c5080653a4673927e945f16dc8e24a2da0ce087c6ef944106c511f623e8c6d147111f601093d51412216401093d5076627f46c88389047200c479a85b7055a005c00a801312a624b40198e050ba620cc31a84630dc61b6c8ff8543145e5d1211cc015002e004c01093d500623cd42db89fd1b220ab44a9892d071217542e9823912ca32fc19b8eff0356028c419883b08c601fc3498b28847327f46c8838900424f540188f350b6e175405f8015002e004c51689c5055a0ecc519845308a205dc0d0823923ee018c833840308f908e601093d500623cd42db89fd1b22174c1c482ad002e00540098953125a00cc51d823918f2235447d88dd1eda391422f8a1c947700849ea80310d263cd2519c3b313fa36441c4802127aa00c479a85b70baa02fc5198a3a947b15e45d04a3b80424f540188f350b6e27f46c883890baa05f451682ad002e00540098953125a00cc5178693047128ce1ed82ad07de0b0c833845708fb53a40e9927e847316dc2e9847d0a8618f47b680a5034e23fc47e88b9164a287411c8370945f17540be85d312a624b4019892918f20cbc93d8b57106607ac2318b44945b00849ea80311e6a16dc00b80150026254c49680b50ba64ca45eb885d10c20b2c2a78c7911f624fc7b6845f12b50ab601093d5144a105c01093d50062005c00a8013055a2714517901f20ce005c00a8013145a2f8c58c81670312305a517c421084600849ea8a0900424f5400b801500260cbc4fe8d91072a00c479a85bd12a624b401988330dc21b8c3518b251932040cba342ada03e105c2108423055928b600a801320ce204c0b38069080238ca156c9fd1b2200849ea838900623cd42de8015002e004c4a9892d006620ec03f86a311ba0ab41ed83f507ee0f4c63c814312c3198c31e854510b90ab60098015002e00849ea80311e6a0ab48338953125a218442f86650cc61dbc63c93190efa092461d89c8855b254c4968c6d065e0fcc59786650cc60d2c1648c7884e70e545cd40219842311c13987b113fa21e400b8015002600f4030869b0d2a4f3c4b0883f0042110c03f87b32a9e09243c487650ece14b4a1682ad01360b3c14442738f6227f46c88879002e00540098a3911523084347869b0d2a21ec9e78961107e0084221807f07121ecc946954f04920f8c125827312c90af61e38e09057a0a52515c6591f7928a693f8d6d1449289e0188f351b2a289641e93ce94431a8c2de8c71096e35f435389c0942f1cdc8dc4a0f86ea0ddc19d83391f8d282641d807e93fb20d49ea88391f7527de2db86550ba527d69a1954e8c53109431447398f3233120e4c739010a0204041849f039227d4035806d0f461aec6cb87070e9201fcb778223182e27844b249f5839202140408083093e010c01e85af22b2145430c872f0c1614dcaa7878f0e0e393cb7941c9810a0204041849f13ea4f3c00f8953125a00cc32986791bf21a0479a82b7281e1e9419591590d221d14383807f0c3636440fc822124fe419c36985850da207242cf852f1b4642cc63c84bd04762d124fad0c70c1e1a048ac46378da21b4c5918b250b3e23f44a08f270a3e18da4f7c06905464c0a4eec79321cd09ceaf28272903f18740278e3d07565d2404480872582207c5168eab051d276e3e395609383040c5bc871b0e321edc78d49b9959e19a458b4993819617524c6c0e92525260e2b083632a7e1784343497f9c6a2b7a4bad29b032a25d24bbd29b032a1c1c4bac56108e251840374971944e00c452146c78b6e232c42e85d3059605f42a78c7911820174477893512e225d44bb80d1068a1b1c4194977800e029c98e49758b6e174c2a784870f01259e00380a5277644ec4adc5750a3d226655483371131243e034868a91a353e436941fb87c207ea457cb170d2a2baa44cc81115be30f4530488f9dca2c5a445ceb915b921a672087e4903b229494b840310e22fdca9f81892bc1206e3528f709033402c01885ce902b0f5c1e881b9244d1ff620b83d11021173e3fe85cf157d2046212917a901b3bfcab6837690133af456848059c5a0dda401d007162d))))) (q (q (q (ReplayFast.packedGroup 6 0x105c14687cf95da3534530478180fe006c00c82ad113e551c1ce8b6725b650844ca8d508eab01fc00c840317c602e468c9236851b3c0414684b1823a294c9098ac0851b006c00c80e11a4248dc03682df05a25d4440a815d0886022c29b876914b23534572407f855a227c14c840300fe03b41af968107a6105caa380ef907203bc5688da715bd03be78085cf1c6a03bc5608e2d09f503be909811d14a503b642482ac80ff03b460b82ad080601fc5e787a301d210b46ef88550dfe17b203fc0ef01da305c258828d055a305c452807f0f5618de2b185e280ff01fc59c457581d22ce2146c2ad114a261c14c840310aa214430c835d085a014c0f995e30f2a0abc180828c89630ab40768c17113e100c95d83d7037221241af842d250215642b18649253a3b34221447d8bc6179c2b187e281df03b460b82ad080601b4424842c81db0ab414c840310ce0e7490b80ed1bf20b4489a40ed81de07cc16880ed03260c56424835e81db03b4037835f246e15844298700855b100c4398315055a0e7633c9546862b100c43888730aca00cc00c83151cea01bc73780b926cd0c56034923e855b100c43888730aca00cc90b82d51bf201bc077819303e648da14cc403075245dc1ae835f2a8e038c06c804305a201bc14c88710aca21ca14cc40307520d7c07191772a8e0364021835d03e60b4444f8249010e0abc59c823900de0224452852b1b321d92124c1671f62110c1e94239810a020c04089fc8087100c02141c99582333c568407f81d2179a021d39b257500ce201887110e62e945e787a5031254fc10c860680430e7486a8fc4802f10244384013802e4f540098a08803f07a45a44017802601fc43c883f279e1a6cad440159b7a174a009c9fd1b220084b77839f003e4f5400a80170026010c4a9892d00662ea411b8425270a0ddc8e3882f10620cec610806110fe1c6434785f703561efc9e78b2511ae183464c88f90962117408397210c1e27342e990f3062a3eda030cc0f0f7a15e438d403d906220b4680887b2af9007e0188f35003e16f4512401f802e005400989fd1b2201844b586db003e28e4419887900425bbc4968033007a2ec45f486db071a08dc680833b06723cfc602857b08ba0a643e1403d802e005400989fd00c225ac36d80311e6a007c51c8833065e419c01096ef20fe254c496803303f207f401e89cd27160f6c0e4403d8cbe02d4ab985d309021bbc2868862803f005c00a801300c225ac4fe8d9100425bbc00f906707320cbc103834b046e49ec223825e803f287400f89fd00425bbc0098017002a27844b284031bbe305c9c580bf0ca617544e6401f802e0054009806112d60084b7789fd00621c2c021803d03f2578c1128bb100da102423b8537198e007c3aa85af2a9e14543b497210f62019a030c0311e6a0084b7789fd1b22005c00a801300c227342db8239138a0ab41c682370caa175405f847d0806377c0fc825f063635c4124447d802a005c0098061139a00c479a85b7004219542e9847704722714aa7878f076e1c1c29b806d04450ede3c790a6855b005c009801512ca00844f096ee847327f46c880212dde005400b801300c227340188f350b6e254c49680330cbe02d4465885d0ba605f4165854f169208e44b2838d046e3bfc1db9415277615d431c4239802a005c0098061139a00c479a80212dde232c05a817d0cbe2174165892d12a616dc2e9854f11b225bc63c893f11f6235449986e707663db422f848d0f021f3c28f406180c208e451c42858f6e18da11cc02113fa08e41ed828507e607e49c59066850b0fdc01096ef046e27f46c8838d121a00c479a8017002a004c4a9892d0066097c130831b0622111c227957d105e3ad468087191c5e1b642bd934f09ce32aa11cc031002e005400981c99d6a218209bc237071a1c5c417837506e206a4370871b21da360c07e810313222d1488890be80c3005c00980150392289cb90402180424f5441d807f050a01844fe8d91055a49ec11e823f13a600849ea8017002a004c0188f3512a624b490e81031322368a030c015002e004c11c89cd00c2272401093d500623cd4833821f107620f4609807f279e49fc2de80fd1afa2fd4b90406193fa36441c4802127aa00c479a8061147238bc15689fd1b22018451c802127aa00c479a93370026005400b813704aa254c49680330ef64be43b888d518f22d24490883b00fe1b6c23e885b13ea0ce4ac549f58db622cc483820b1f361bd4419833b168a117422f87190e2a18d411f857d0f8511f6228831d001e0bb438b413792a624b40198395065e47fc63683f3165e4cdc331834b250623541008f9b106501864fe8d91002a005c00982ad00424f540188f3504aa254c496803308fa007c4fa8137072a0cbc03088750ede0a14348808d1b4649ec8ec921d02064da41ff8358850b008451293d480c3005c00a8013026e0cbc4fe8d91072a0d0423e801f0dce0ab401e806107b64dac926834d08a2114c1a58289050a02fc1898201075e071400b801500260cbc4fe8d91072a08e44e682ad04aa254c01e892d00662ea408781390ea6184c93d89d3062e1c2c9e7818d82060d6209bc0150026005c11c89cd007a2ea48338a2907b628b493f83a501ce063409b4a2d93fa3644156924a9453419c4fa8875143b4b24aa749f5802a) (ReplayFast.packedGroup 6 0x273441c874d145a194caa3868500fe173c3118a8318de2942311d5470d0a01fc3118a4924265202311d5470d0a194c66f8a531b4e31ec21b862314b21e243e48871104216ac9cb4a2d943a551c4e288391c7a20dc41a8a2d157a517c56f4a2d9b4e2abc5688cf315c52876aa389c51072173c50e8e3d106e59aa50ecabf16be293a4e6c9cd138a551c3428653106e287471e8839145a2abc6d3883515792896ba58a25199d28b65168a2f1467121ca014a2f95a633cc5774a2d8e8e20d41468a2995ca289e6d38b0a943b20e44e689c52a8e1a1403f86530b9e28745248a531b4e20d463d4a258ede361c0474a1d96be31bc5414a0995da16dcabc49f5887610e400946bf8d7e004a4e6d547138a2734564865310722aac56091d7157d273671e8839149e2afc2e78b5e938b20d44e249c99ad22c424e2d54720d126563c48ae4930f19ec7a240df81be02024b5c6a1289d0c5618a8b2492cb4c145b3808092a73d04580493f85560f5a429d3df0f0e51acab087650ece004ca0e8f2b16ce45140c98e5a90531efc218887e902f1b847cf47a7893e1e9a3eec4cb0a23124428845ed894a2c84040450f8e061c0411084a100dd10ae16f822486471cc49a442778d2a2af20c6caf90d2a2b82042d287135d020e3ed87dd0025020604080850106004a03ec85d26f22b72020c07d0ede1e2458b8041261a2aa2084c85d162d010603e8789162e39dc3c5876f0f8e09547178aed02b60104084876d0552217c1f98a93217209dc22141098f122c5c3b787870f8e2be458a83891c5e2bb473b816d0fde290c4e3876128362a4c19791c922c639143368b46808301f473b8789162e1dbc3e38b15071238bc576815b0f16010439b8323105206343b08dd50212506c1238fb11526214c1ed832f1c41063658b8e2f15da1db4154885f07e62a4c85c8443031a02245f2432380fa39dc3c48b170ede2c541c48e2f15da056c3c580410e6e0c8c40b810910be0fcc54990b9278609de0e0865082131f1c3c48b171cee1dbc3b081090a6614d40ad941b00262a4c1f991c908a2194c20b864b1de6305435b8eca821338bc576407d80821cdc3e38b151042208c187838902122c5c13b892d00f909de77b8aa880fb1f1c39b804110460c940378109162e2c541c48323061e20843b387650afe37540098153031a0f4c1ed84010322065422c8a9303a648b45308acf0c3601f42f68f2b249d063620b81bd0366114422b83f303a62a4c53083a501c638e2084c7c70e6e0104411832510421c2c58a87650aa63754037883f0319010645487890f8e1d9439b8b1508562af46ea882527820c3c192804100d609dc549850f272e21d40c492a308860224084427780d6335cb6a953f032609dc1af410980d61e2428793971cf604248a28af9249e42a2287caa91022423a084c06b272e39ec43a91450ca61a0c5768ddd159d010645487890f8e1cdc3b2842b1baa2094192830f278220fc56f8b1507121d9c037941d0aae14ac2938aed1e021b0443a84d7002616f41ed8a17048a027c0208b83079211640e281c3021238d2215c83f15be2c5445483890f121f1c3b387370e1606342878a61009e24fc19289ef05a22aa4408842b066e3a3a49fcadf0f121d94037941d0aaa154c5768f010a2a16f467b450f8f121d9c287887505a65074208450f8f121d942ab806f13de4cca0c6cadf00d2063453080fd0a1e21d46fc8b53159e3c04670450f80d6102c9cb88112b4d0636034806b15be0e2412a8a43140e271c027893f15264874287887507b64e5c55487e7197e003c008818c8a1f2b7c3298df916a62b3c5768f010a1d24fe0358cd72b6d24b62a9876490db197c5674863830240823e9cacb0cbe2ba23e8c7d30fa2004a2a4cb2511862d244bd877b240e1f0442e85491ba121560188ad090a710ac7214851866e2a623e7d37322391e0664c901b08ba175a3aac7492bd518de9b9886c898f00dc01c9370896321f417b8880862b245c64c814920ad0ab63a48c0c851b1e3c11cc86f0e0215846244169956e296c71e8a7481df1fcc22c40ed906a1c2c03f80ed02d20224a7180ee82d31c2c07680e902d201b48c685af04720d74b1382df00a221c442292c084731c2c07680e902d201b42d792a1109a4b02077c70b01da03a40b480e101de08e410a835d051a19e478082ad109221c2156c70b0f2e51d2146c70b10ea46643cb8f0128e905a66fc806f0c6e21d2077c70b01da03a48c68491098e178c6fc80ef06ba589c16f805110e2211428b40ef89224a8428b88531cea2c14a728c47161503b68c6807f06be0d8c85e85e70bd24a846fc868309224d9c10a885304725c6404481692c5d01fe20182ad113e229403f8019003603b4385828d0eaa03bc070883906be48dc950885310aa01b42f4975b094a0574b8c808b088503be1468755082e0ab43c0889f053203ba146c0ed0e161e0403f801b00320ab4452889f0532100cb9484b100a220e418a8fb107a60a34849878f108a211c221870101125c6462f4315855a100c03f80b906290a3620183d70c0e01a414640ed907203b2146c06d05aa1a1c60b40ed9e3a0a3407684b180fe0ab420180e11a420d7c11088551bf2179a076c40305320ab444f87811e021f3c076835f2d020f4c20b84b0851b0ab444f87811e0201fc14c84030eaa)) (q (ReplayFast.packedGroup 6 0x2a3419791c696bb20dc2f7889f296d0a662f7829916ba2a8c44f956696bb20dc14c8e3d2bed2c7e519840516a237e44374a3390e61a0c73a4a25a6e6178c2f3940b09361f8a50dc0e72345277e0e886d6914b0e9c30e80e7258653a4a4c8360903b109454947e198822a0a39fca7b1eaa2af2399c3a7163d188e0c882dd06b6103227fc83900622c2c0c68ad70d3620dcb2a44f9a72637e43d29298860f0c1c128443795260b668168c468473506453042298fbe1f8400941b5836a2b3a0c6c18d04521d3411c874b00aa0b6441c895f09fe1ccc21b84f9143620d431186a51449063639f82290e6620e440e818d04521ccc56282d909f21d2c3a680550472257c5ae84fe85b3277c1148733114a0b640c693b11589277e16c88a527621cfe0c682290e961d3411c8ac3155629a436d967b1c350b660c689df04521ccc16c873f086e2b1493e8a808e7f13e411487330e7e20e427f8b5d103b20d4581473f85b21b6c6bc89df10650b66114874b0e661d3411c8a6f15622bbc52a88392cd22b4a0c6c83504521d2c27c818d155e2af439982390e9a09dc16c881d0e7d0b666b28a94831b13e40c6807f14662bb416c883914cf2f9c5684a33831a3c2403f82290e661d3411c9432831b08a43a6873309f2289427f818d0d2a2c0a0c6c23904521d3439984f9144a13fc0c68a330d2a2a4a519c2290e9a121c11c8a330d2a29ea519c32f1d0608dc8e395c4944b29b45718aed19a22a124efc9df09f220e42e749df84521d2c399874d086e13e44ef8839143729ac56a89e11531277e41685bd155e29b4b3d8ae291bf2b7c2de8aec910f581456747a194ce29ac6388a7089ff20e427f473f94fe299c5598cd1157913fe114874b0e661d3439f84371f821cfc21b82290e661d3411c94330e7e10dc114874d09fe1cfc21b82290e661d3411c929504521d3427c84b70db632945368db914c51cfe114873309f21d2c2e7966b114a1cfc94b865304521d2c27c85cf0e661d3411c87a113be2ac453f8aad14ce286c559832f06fe381451247a184521d2c39982392bce229439f92970ca613e4519473f89f208a4399874d0472173ca198d791b6e4a52311ca9315f23d3455444ff9e962a6221bc8a5086e319216cc41f153508a611482d9114a1cfc43988df252e1e2441a87a11942179c30c861d0c4613fa3d0c837106a3d1431196ae84530b64452873f10e6237c9d387a10f1208e441a883704523d1444386230111221e16c8789114a1cfc41a93a704721e8443988df045220dc41c8f450b9e3c04311966b036a221a114c8370bce18642f5884f0c3a014c92e801d045102f605e808094532aa41988a92897712ec567473f85b21e845a98789106a28a2311cda715c90b6641c8835114a21bc438865304720b64036867d0d0215742e788210c464a3c39f888781122be4b3a8ace8e7f20d403f88110f62229443788390cfa3c044434623914a0654947862308190b66452886f10e206540378cd7272e0b6439f4b5d95aa1a94571473f914a208c3d88835102220e4b8f84f90d0e3c0430c8857110e52aa27cc837114a32847a242398f321cfc452823889b313e426c870296ab100c6ef83d7017206140214b4d8e823cc25a3c6a51ac9107620d841d07be4f3209fc78f210e04fc1944b41ab5a27bc2c5924e8d131a244394b3f95063c4c34d803115252cee3488cf2966f038c8324b3596c229b2595c01d1711218e3a28862964f278457148639632218c2058a409647070435a44d989b20b5c1934b21864e2092194c98310e90036019878f24422e9400681950651037606e808096331e94b034a4598c64a3a279c4f3285129061d493be94771e1c7ae4a399472551c9cb85372126162c31192d694731dacb7989e5272e188c849412380822c2a06ac123024a028c06a4a2f8f961f3400948638e8a1aea297c0cd07361dd429785d7183e20c4431452f819a0e6c4de86ef0a5e0d4c0c0919c945b1ed4b7587f8943b1b6c36f8240803f3f54994801e938b047456c447f993211fc5a4497f8e1a2172441c7670b161daa26fc7670eda156429b44ab8bf217f43488ebc887b03940ca85e6886f4e5c4528681252d04f630e83a901ce04f2208c1d31e021b4a010c31b1ba21dbc01041b58caa2bb2076cb391a561554aa690e881131d440768a9309562b3c41c8619086e229426f8837036a013cba48089138a5c642f141b589562b3c30c8751106e03b45498437114a20e456f8a61082206d421e44df81da52aa208c41115bd12ae25c85c92a8e172441c881901da3c0426f40ed8ea20e9c03f8839155203b441b88571606186440c84ab110503b641c88a512fe2b3c41b8619160603b44358bf319ad25fe41c85c912fe2826aa38f0092ff20e456f85b500fe2aa441b897f10722c0c56f85b5009e430c441cdeb15f1137e2e488371e8a20e456f88831c7a2294699861f009e1d44a508e310036290404484df21dd220e57686550b922822311c8392a8e1a14311889f00fe220c54289cd9b4e2a4a0dcc3d707a206e422149c5ac764b02441d5470d0a188c44f88831582369c5674883aa8e188c342889f11062b446208aec9107551c3428623113e3c0444183b32a8e194c3118685113e173c780973f16ae33541978833227618d423189458a865c14368814b0ad62512311ca1d138a) (q (ReplayFast.packedGroup 6 0x254e42c954a8b4b17242d248af905e51f244fc6db14591436012850c829f00c40a742ff806234aa0ebc2ff03ad206e3e38edc82d71f643b240e180623cb2040c0e10101055e0ab808082bb057404040d781ae020206dc0db0101036606c808082c7058c04040b981720202050c0a10101006e00d816a82cf006c0b341138036044a00cc01902cd1fa653c93c715751eb65328f8915451e7652d8a471eca292a3abd46d0bda21fa399c6552de9180641e946c850b1e1c3c78285005a20f430046fb8b6e19742a385d2850b1e3c016860515ba0a1452f8d4d15d50a163c78151162600b4302878715d62b742de8b0f160228fc50189c3232205b43b78da71b461a8c04695ed077a12f494282850c361422142caeb1b4612f435185bd147e280c566870d050a0cb2342c6a72e591816575869115b9180645789528a031d1c28040ed81da296a21bc0bf016905463c7883502a21e1c3b78437103a2cbc2f64437aa162cbc21b45ed884a2c5a1e7c1d314bd05666388aae82a320d43c881590f1e4acc41c95cf005a46443b7815107a606244c6897e82a305643c88d9b256617b441c878718ea01440169191082e512cb70860105521d841e78443037a06cc0a880810c0a52d495a80e9109e21342e794c12582565a302c78f005a3c043c391910dfe1bec23a84dd0a021a1438694c1032e1fb46778ace8c03512c20b879102b2366c95988390f0e31d4028802d0f2646441eb881503121f8c3b6898d296a0d7c8f385cf29821bec42790ef2b2d17b615582191c4653340dc415998ea20e43c38e892d5d00b68c885ed005a05647a28987284603a437f89a10bcd056641b802d8ede1e1c8c8802d0f1e17b430286010c161e4c3c887330f5a1e740ac849f28450566018885f10ba0f6c32987570d1e192c3f1815906c6086404047ad8bda00c43c78787005a1e4c8c8876f10be21741ed8653131a2cac3ab868f1f660ac4325479d892641ea3abc85d183626e2399c60100622102300c605006200b441f860100621e1c016862b0e662c445548971138e2eba399c5ed005a1e4c8c8876f0e66217c90883db152e4dcc4c6473387121dbc3c7878710ba194c42f83db0bda464419b842f1aca2ccc7b18bef1cce00dc4c692fb2422268c50f896a8c0b00c43c78787005a2c5c55395cd2a3e181458045ed80621e3c01685ed0e6600b43b78c7c8e672a9c58b86059aca20fca3745ed8f1e1e1c016876f0bda1814018964a8c0b00c43028aa9153e1ecc3fc887d0d922172302c03123aa2a4c54489d7132e284c684869f223225aa2f6cb0f1546475454642b182b20202016c02d0562551a016c02d0bda46443b7885f02b60f6c3b792430382356c4e78fb100250ac62f6919102b61e4c302402d805a1e3c3c385ed2322056c3c98b0f16260ac45668605a6e6193c8cc876107b20f5ca1381c117b6181435a42b1947e280c0188b171522270c347816d0e660e0c9698757084a0fbc68a8ba71f6e0ac45924757865e1b4c368831707de42ca399c68f147e280c0188b17138605b41ca8425065e018c969927b174e114c8ff81df03963fd22f6d19102b617b449f81950c9517b68c8815b177e1e4c3c789650bda020494d81930fd100b68c8815b0f261ccc3b086512322056c3c892b31f6239ec01680128e672da4b7d402d806200b43c8944b217117b64b285330ca206240b1806f0a46020221ec5b50d59010e0c98df90cf203841688042875720b442e82998b961bc20d8c5ef0d2206c4a3341ed886a399c4424179926e130a0a0c65326d904f61c6813726763294082882d105e51f47f68e671afd047e0bc81810da503b641a883701da3d145738ac9023e2adc57e8fe7162212dc40d40ed906e2bf40a081ed15ce03b482c8af30db6343a076c61d106e2bf409e8a8d03da2b9c018933d01da22ac93d8857046e0eac53a40ed8c3a07b457382490062050408f883709fe19e4076424981ca19ec2f341ed90722b6441b8afd023e365455b41418c3a0924587973115ce050408f80550f3a20dc0f6829901ca10f442b8757179e13e4383862310e110f644f8b110d2a438a0f6c141027a2a3441b8a7506fe2bf411b832f238e07b2124c14104910a6691d8e60849304f4546883715fa29d411b8c6d24f6092499e4141827a2a3430e883715fa178c71d865305322bcc41c843d02822c3a21ecad92e6236e457342998e8e503c9e58700836300c45734141827a31b4546413d8c3a039c2f4811f022e04f407383a90c3a304c8bb87330436020424a843d00dd04f630e801900361e74b8592c3043e15842f6411781ce0ea402a8141022e20e44af84a122ee5aa41b04117827a0ea430e8d2703621e749f9811684bb43a4759925d0ec905a619786db06fe3df208fc11f15ce20e456c883516224cf408e411f823e38f40b48859006222aa124c0310cb22b9a08fc83514ea20dc57e823716ba05a499e811f0e8a49ec5468d9b0a0a12745648f450e022b9c3b792de823f4cf40b48859162229d441b8afd16ba28dc4fd89bb15e62d9c54683a916f20a64573811d023e1eb412e88cb07b60d7c1ae8a4101b2578c1248b7b810e06e23d6c7ad22ed2de60b488590c3e22ac42b4b67870a2e6a5aec8372bed0a666da8f4482d33f9c58784e1106e2bf408c8299151a2d740b4837d046e2d9c41a8b1096cf) (ReplayFast.packedGroup 6 0x1f3a44cc6531616218e5e5886e8f9f230446a89011172117c7b6474b911e218458b474598d22aa22fdc01d18c5163e16e819100dd161e109821d00de0ac439044ed8f9a1d9c14e941c8823495c56b43a994b632bc56c41b58d4a2b5a0b4c09b0116493a08bcbad0f1e5bcc380924f093a124c045809b18c501fe08b81690e8a2c2c28284ed0e06161c1d4886300fe343453081b5107210421d4ca7b07522c4408b81690e8a2c2c2c3831b09da1c0c3808493093a14145498a3906fe30d45b34587822e05a42829547022e05a42828acf0e8a13b438089b908ee12ec2e944ed82d22c2c41b81508753045c0b4850502d2063458b8acf022e1d1441c812d15bd0a9641c8a3a8537298456f8acf1412337a0b4c117054a186457c8837160629ec14d816915250a9657c829b152620dc7a284bb24fa2c0a14dc837107229ec1c28b03046e045c14d82a5075201fc6f38b668753237c1d4861f070a2be436d8b171dca17ec5b384ed19d62b3a276c0e722ee17a424d92b2854b0ea47a287cf01ce30fc8bb429b95be29ec1c28b03046e2be408b8a43138e014453080fd14763d1430c8899054a2c4427685ab0b524acc14d841706ed0a6e81383d107a6289414d8161002513b63a58f450c323dd496085190936022ca2585870b1e4acca8281b909da4dca152c0fd070a08dc1524a3b95be3c0446f8e34854b04d415244fda71e2bb208bcabd14f6045c5308839106e13f2234c4b708d1045e63e861d022e2a4c64b818d162e53f451d86e707e62c2c42f876f18da194c44784a70bce178c06d9701094928ee5858c7d192e2be408b8a93031a2c5c51d81f91145325e63e8117152629ec1bf861d10722af456f8b111616168441b8b03046e12dc0b48af902a2325c7288706992f29ec18d831e992b2ce48784c7d90722af441b8c7b95be2c0c7a28c779b2a2bb261ac811186931be6148b1098d3351454944fd89fa2c0a632c0db0bcd13f656f84fd1fd22b7a631c7670ed6162c29b4c53991e2c42628c08b29d93126498848c987b16f456b4c3587ba114227dc0fd09f52f86a368b009393272455e4b6b8f8e1d9a509c4810de9283e06e80bc8b13283c7d8864b0c9e16240094a0f82c22daa121c08b0486532a500c6e51ce5275e06980052a49263685c83570a5a1e2c33b864f094e058a205c40b0e7b37e4204873c881726345e780e908164a4a4c6c9d7131a2f824ebc5eb131b1284b6a473d9bf2088439e83628f3b1264383473d9bf208843418bcf0bc21c1a263c4f9098e37e433c886704420ca61948706898f305c4c68bce875f1a447a4808c8237210c1d783890766046c0188c7f10220e5c3f381f9211e08b418794bb1402182c143411b98fe07e41c484c7076635e41ee834d2cee210c1d784191ac2320c6f3908f014605dc08d822d061e294c3ce828729761cf43a4949f14aa1b6c79488170b6e3d1a16cc2d9150a273416c8a85149220f46244549907a2a0a16cc2d915220b6c5448c3d151e298c5458031152630d43d8881d2afa35e4610868f13de451216cca6305b62a2411b8a491d06284c4cb89d713c229f45078a8500622a4c40e8c3505b201849898a8b266e4c2c1bb87b1184203e4347854910a62a1a507c2371426265c6288a8301fa16f42fe80fb141d3146628883d17862a4a628c83d103931266b68a8285b70b6c41d89cc85b730f47418a63150a43fc52480fd00622a4c61a87b1103a284c4cb89d70fca4e141bb882f10620cec11682f50d5a37fc2fe8b2511ba12b464c872908ba454453f82db0e5e2a34543831b0de247a43ae4c3d906a20e477c4c3590f2207443f4c338cca2352616c7b721e91a9e32f8bd6819b294c0668ac08bf708dc6f340fb8b7a1a9c07d85fa8d7b197c363458d981e163435e8b0a982b368c56b4bdb87ee267250dc3a51435163660a93130b1a22d47328bda8a2313242884bdbad9e2f6a60fc71905ea1c5260ec42928251afe264849104d91af6a2c89b70b1a00c4572883d15ae0676348865910c20b2c0ce43b98d7a1afa0cec5bd0bf6047c3699081106618e40ce80ad18f20ee49f24c1b8cca39a260acafb181f20ec601cb0b17eb31045fa4c018d362fd641f8ad68b1b1dec57845878b1a161c32447d191962b1a03dc7d100f61ca25f4c6b70d66004a5efc39716cd2f6e578877d25b92f56357932e97a71b44369854b192917c63da87f10be20f9a5dfcc790eba082437b4bb9981e1ef49174ba9890e20b437a8c69040e08241008fa7118a31e42a8854b0bb213c40668048974f1cc43054ba184021bd25cac383065e48325c4c7bd17650fee1fd8e5f10c12e0e6ea88249703109413946ab8d5610a44404b7d8db620cc5f4834310bd07c60f8822296f31a846df4b6996c220bc6804b67906a2d9a362ca330d8a4882152c2a506e92d9e55488391f492d766d38aa894eb2a546ca8a988e2320bc388837484af080412b915e948315f45204a478b42323c400930914830bb446e4a3f891a38fc2d140758b6e18e431a8967029601d428f4a37817e02f2516c6712cba335250fd2072d45280e3ba83ef041245a2489c6a100561b4a363c6c70169095e416883104ad0906489824088ff405437986f1040211fa1a3c31b191647a41a388dd0eba37424e7d1910a1d27062d08b0e93435a44b97497f820a27020b2c5bf02c9)))) (q (q (ReplayFast.packedGroup 6 0x17a42488163041e5b341169370829f00c408d8af916061b6c03f9373031a2c5c3298abd10722b7c0a783650e8a2c2cab087b118710d963a688a500a64bc20a7c4b900fd046e018858706ca046c0a78b1686cb00c4305836500fd046e08d80310b0e111c3998f4516164dcc016821d08951cce0188020888f00c403f8020823700c42c38b030236194c39f8b150e662a4c70a9373159e349461d844b0e0229ec0fc8477046e097c8cd85d31062111cabe473f806201fc0fa8f448e6700c41a088590ca61cca2c3c0310ca620dc010872b029e161c399ca9318da2c5a0fad3730cf607d22c3c0310ca62c5c010872b1c2a4dcc692870108ee20fc8c444bb9362004a242c16307ad0d963a3860a82370d94018811a86cb00c41b28a93089a112c10e93732a8e0e5458a444d80fe29ec1cc8b1486cb0dec018844d06ca087c03f8a7b071a2c521b2c48506c91136018844d162a31d403f444d832600c442184bb044201bc2b285610042113438044bb86f60d74242d29b089508ce66b895506c5053e5a987a5046600c42258d6316320b74a7e814f16151136395860a868b0d1469444418b321a4c3684275893643220d0c5870895046e0168b0a821f400435a86488043043c0108abd0236068457c8275093e200a13acaf9162e38bc5768235165e2a4c42e89b92846273c58541a19622043c010811b162e2c5413a8d31162e26e40d0866d0cde19a43298477157a290c4e38b1d14c2431c2f583a103a62b7c05f96db024a23544648933009a122c6e886c920a509d658b8a43138e068437886f706821b7c0fc885f1a620f6c0c082c7137219b42c095f483432cc4549411b8042043c5888b0b162e1dc457c87790eee1dbc55e8b1502362b3c4dc81a117ae2aa411a8c6d152645b43808a7b08ee12742e99189217220c441f84172afa2c0a11ac72f0c1506864dc8acf162e290c4e38aed097621842e983e307ee31e446a80b511f624cc7b6845f0919046e58b877115f21de43bb876f162a290c4e38a07093e365c1568c0d0e0e2c0c53d860b03f20e7c18d8aed111e21841fb825f0be208d47ab859921661a5c5e94021821e2c5458884e102362be413a876f16161104549802108961c1c576888f0e9611dc67f89c907b627dc7808a61159e260c9fa4021962e1de43bb876f0b42290c4e38a0703f2087c1108a7b073e0c6c033802104be1ec417a8a61045a121422689b919fe1b642f881a10afa4d92242cb170ef21ddc52189c7140e2bb44478cff0be21a5c3499364889b039c270876526e614cc2f593f529da11dc37c8adf09d61ca425b8b0288832c5c1f989cb162e0fcc225874a84eb043c58b8dc102362be40878b1109c21cfc58b8e2f15da2e9caf5811b15f22c540878b1109c21cfc10f8b171c5e2bb45d38cbd061e290c4e38a0700a6298414481d3139208b4637866f0cda4c2493581ab035a4c8a08dc10f16222c5c27086e70b421dc46298f55197a0c4c18c811b054e121423b8a43138e281c597885f1a622a4c2268181089e194c63c8c6f2a6a17ac52393f3017e06ac0908a6082371dc427586f126b21bdc2bd86df0f8a2cbc105890b12f5043e456810f023611043738275159e0a9c58589f721ca2bb213ac8ad04ea043a08dc10f115a046c220caf9001a2c2a08dc10f115a046c56782758d8a2c2a08dc27515520cdc08d433d8d2e1cca08dc11b15da19542db85d509c220cc36d8b03107e2bb44e38adf1e02368c826846b0c690c5636f833d1065046e08788ad0881043e13a8aa9115a2c545888a9329fa53cc51483dd11322b3c1a68b0b017e28cc6308df115f22824087867924da046a087cb1518fe0f741a6820104123f6452189c7140e2bb40878f010d2620fc58186db102e583418a410f95da138405f8a43138e281c8668a2515be183c2f385e90ca625d46fc929b0da6339c16981c514c217ec085810e944b16f46d1904d106611ac8d786ed0c6a195c5df4a09957a22b413a8a9329fa2c54a798a2911322b3c5548b111616318457c8a331be20f741a680bf1fb2290c5038a09144a17ac8e58653139233fc53086131e0128962d084770bb613ac437876f26b232f464783130af64d92504c5e70bd225d425249779212083244ccaa907ba2c542e48c7f069a07e4063889915f22c2c46fc78f174a0a34843886f12ee1d2462f489995522c547e98c7f1622290c4e38a071406080450687cf0ca6199c63c91af1e411f3e64f8e5684eb22b45858bfd163e12ec5678899162a09d45888af90baa282405f88df15da290c50387cf014e031c06180a5106646fc5498a610c721b6c201835f074a1a5c349958123b24d92504cb1f159e05b40678e7508062a4a46fc37b29e60e84201835f14c2038c34447cf97fa2c7c25d8af9159e174c57688630766290c4e38a071e32175405f88df07b621c43448189127e282450182570f9d28261ed83b310b2290c4e38a931252377c5f182c30856105c22b94e92431237e25d8acf0baa02fc2e98a43138e281c46f8a930806377c438868903f21dbc0c486f317c61b7c20b8fab2339237e501808f10620ccc8ce85d284eb2c2c456889907662c545888a43138e281c9c98cd30f1e31845d2828d001a2bb456784bb07b64e5c54994f30a7e2dfc2b085d316ae17543b283b7210e033c3d8874903f209d41a583190666) (ReplayFast.packedGroup 6 0xc08d85e7012a2aa4b53852d0a6a02a453081d319062a4c074806f106e0e9c107836481530634452824901b6103c73b806f064a5c4a04ac0030236179c04a8a61049239dc253802f239a036c4fe82ab02c245541ec40958236000c2f380bf107208ac56f4003906e000a038cb1f1359000e001861d012a01c454940958006025458588470d890256001861d14c2074c5818619157a172462c807f162e3654576811b012a2c2c5ff8aa91ece4edc3478c6e812b2c5c03f874d0006186430e8053074e4bc42e48c59157a29845818d9515da046c308830d17fe2aa49db898d1d9a2fc2038cb0314c2271c52185c90c32316455e84b701fa0e049b88c9322a25b749339082800731f430c86150c3e0a6a000c0ed0a86000458a800307d20cc4226834d015229ec7da95fb004e044404a91d522622182001c0b304aa02a4013809507d20cc45da91d510c20b242a888c108aa24044198071000600140f0920e8167150c00080ed162a0fa41a0886129e6422a038c3e910c202a4a5f8c2b03c218c40014001822200040548027012a0fa48ea886105921544337842f297e078485891d507d221842a880a90592009c04a88d501da27fc19884550ae6000c419400187d221840008383211500068ea83e910c2154405482c9004e025419888c111b2240448e816f04aa115441980010252000c00281e1077e0f14219814c800702a48ea82c907d221842a88095004e236448e88c112020cc482b80b3029a01cc0d286ea800300040388003176a089a094c0a923aa0b241f488610aa2009c04a8573186502a619883e906a20094088809523aa21842a8817f01521b9c85683e91b420e0c076833120f2150c2178b1481530cc41f4835110c205fc0128da102521734054837d07d221848ea85510a86025419888e911de23ec4609163057e41e457c83c5086618c40a6412986620fa41a8886102fe47542a880251b4203b404a883302520e6c06089ff15ea46bc8d2412986620fa41a88da101da0d0409495b315e904a61f4886102fe47542a88025012a0cc48b1915f1182236448088ef123a275c82b865f07250446076809507d20cc48ea88612406154408885c9025218ac33281751b420d4401288c111b223bc48e89d707363bea0bac12907d2150c901886123aa154404a8665004e236448e82ef0c6224241988341106605d40f241298a860d04094817584aa0e5a094c391025247543b883e910c2480c0ba439187660d04076854323aa1dbc3b883e910c204442e485512406025419889bf15d22bd4a838ba70e0607e46d0835102fe230446c88ef123a0e42088c09501da1ccc4df8543159601dc48a88fb264e2c5435383e910c247541988a1508620d442e680c7072620cc08883c08e671a9c2a191d50ee2480c1f4886102521ccc5678a1502eb10c40ba961305de078491889188863009c8ea877107d221842a89203012a0cc446088d908aa2404484891d1066083417780b308611cce094802723aa1dc41f488610aa2480c04a8331264e01dc46c88fb122a24241778393069a0e64106800508630784b454393a64e0fa443091d5066217340638833029a06941c9412987d2150c43091d50aa2480c04a8331068236841a8839b004a05fc46088d9120223bc48e89d70b9a031c419839329e604462188433022204a21c9d4bf18560e4c08846a787d203b42a1886123aa15449018095066218ac46586650fa62b3c4d189e31182236446a88ef123a28542b98da106a20e6c4eb457387d2218433291d50aa2025419885730d4d1bae15d94be85df0fa419883c12c260bbc15d46a788aa20ca305cac90ee22b0a2c3c6db15a515ce3188f9b03c2584a2a1c3e9176a00c41f4886101da3bec1c180311cd626ac42c83e910c21c342a18ebf0b9247542a8876f012a0cc45cb834d0592236446a8c79123a23b447d8ae513ae453c7e784a1093226046314543806203b404a83e90662416c57489ab2bf639ac8ea886122c615443348b4911b22354490891d11da0e541a693e313ad03b641a80ec88ab0b249e981e481db1154076906a88ab20dc076803102360fa41988f4508aa179c05f8dd288ab03b430e8bff14c10e4e039814c87230e044eb437d8702034a076cb2f01da1b9c2c6876f279103b607687ef18da107c6158175165e15441989079012a0df45d590ac81db31b420f8c2b02ea2cbc2a894bf066241e404a83e90722009405288d911aa31e4484891d11da23ec22a80ed1662150c6d0839301a61a9c2e6814d00e60444419454383c2150c10640ed959244a40764543883e0d041d982551eca599a22acb2f18da154420f8c2b02ea0cc483c809507d252fc1c8802511aa23b446c890918f2029405f86530b9237640698393172e078450a820d03ca1dc44fd8b9315b10e461a6835107220e4c01381e101da23645988976812b025482d8970812b025404983e9083e11520f2c6eb03c911862308ffe8973118c31a8f710a8611ac2b98447891a3e0c261414f96ae174cb9f919c823700c408d8af9029e2c4403f9547088e22945498679162e1dc432991c8888f00c40a7811b2a8e19e49b9865315f22c445308b170ee201fc5ff8aa91ece51c20a7d547106e19ec0a79373041f00c40c6807f0c322c5c3a6883915be207c53080fd070e2ffc5548f671526323420b91790dca)) (q (ReplayFast.packedGroup 6 0xdbe01b8b4485ff00dc0498b2485ab00dc0498d7e8583024c01b88dc850f00dc04988c284df00dc04988d680f300dc04980788493024c46042178126236202ec09300b9084e04988d4834b024c5a4418d812631e2087c093131101fe01b88b080e3024c594402d907220dc7a28835000600b42828619073a01c403f818d034a043c10986530bc6179c24880e9010201bc73b82a1042a13b4a2a4213906e20e4016807f106a000c7a285050c320e74038818d021e0694ae782ff15aa2b4c5358d0317ae1ec41608b66834b20e441b8f45005a18641ce807100fe063441a8751074e215c45581a5130e4dcc81a8e771ece589c10d841305a60d844058b430bc2119a0d2c8371e8a00b430c875100fe0e9c42b8835073a01c40c688ab0006178c2f3849101d202040378e7706ae3f6c9238b66831b19e4b6a8575217901fe41c88371e8a00b430c8071073a20d400181a5031a01fa0d2c839106a0694ae78093006e20d400188391882269c31441a58fc2000a0d0cd73275101fe74488371e8a01fc207410f98821672038c67717e500be2c6885c805b20dc7a28071005a13fc017810f0ede0b8416a82df161206841ae8363109a503c24c839a83432a2c0d091d516cd06861e88417106a000c41c9556821f00bc0168071107220d4001844b04420b4416e810f0e0252b48d483d0821f00bc038844b043a0b741688221005a20d4001810f07ae42ec5b3410f906e3d140388499005e112c10e8217044220d40b18bde805f00b403888371e8a20d40019373021e0684225802f0df2502c250849900de1f8c158815b0bce084c5b3884709b255aa0d0c071005a043c41b8f4526e613fc3b781a128161284037815b106a2d9c41c955f2b9d0686038802d021e20e441b8f4526e620d400185eb0bc6187483186e50d1e3b3432791990026156429c81c1003a204c76a410f906e3d149b981a1021e193ca0585592951043e41c88371e8a4dcc23e884b109e4ac40d294230bd650fc05c810f1db219220d2c4a10dfe4aba0d0c8371e8a112c10c802f0df2502c24c82b10a1d00be9a28700805b01c441c88371e8a00b422581a526e6129c017810f0a5a01bc0d080e90432092415881bf0e41068641c88371e8a01c401681a526e600bc087852d094e112c0d0806f106a088c5ef95e502b62c8c62e41a580e200b42258835043a0884168821705ba2d0c2428bde80e320e441b8f45106a01c41ce836f0f961374137806d0f1a16b40d2810f2b5a1dacb078b672de6402416982cf050e01541cb895f06c64ae44f88080850f1d344158849050d0696038839d06de28bc3d8883500061d8c0d281611ae60f620d2c36f0f6220d40d2800284df01c41ce836f145e20dc7a2883500064dcc800852d0ec60fa4037826f284e1a3c6b28b6686df0e740388839106e3d14160843126e610cc08786490eca18dc1e2836e88670e740388431283a20dc7a29373106a000c1608b67085e43a41f4942301ca2f2475344318f1a27b43b38dd5059e209c4228824858320dc7a282c12ac222dca0e815b0c9e16240c883e8873b3f8417fc83505fd01c60388837106a20e42ce82ff9882000a038c8371e8a063427f867900e2211cb9890e905fe193c3cb847c80ff101c1ce807e881f2edc03743e98bd6179c30c90e8878b007492e41a18342087410981bf0c8e01bc06f80bc87370204b5b8835037253341e8439392a621721c8d2b70aae17ea09ec093006e12dc09e4381880645fc3444365866e2a921a8c0d9021604ea15ec093006e0cdc5998d65085e3d8c8e7920d0afa3c8c03c80ab123a0af2177c01d25890a56428920c80770a5401cc3bf078e05cc82a4037806e27cc177883f13cd00de1a88039006e00ec1b28375105e1c621bec60f216d0d961c489fe86a30bbc41c89e6861b411410e8df885df0bbc0188a070d3600dc01d85fe85df27ac2de9112857f0ce426942a588be3c1214dc09319c2040c21e888109620dac88a4249856202f211acad3192629520a9c43b07a20f4c0a981e516722d6c3b241e585560a8c0ae81530a5601ba0d2cb3316cd025e3388f168047024c01190df009900d60498023006a2d2a049c1e51446024c04b81a483cb07948b041a5834a1b5a118c60f0a11089e39e85eb0942335c1b141e583ca0e24b7c420f82ae01ba0f2c425148625c441e8a230d223ce20d2c6910d3625c20bac8750ca61b620a8cb7f0ec904b634a9654825312442f1411b8f0e2daa08bcbad02362c643c787012de6045c2aa950d1bf25b5208dc89b1a190446001802081db43b41188c050af61302054d1b50da5025601682351819022604486650cc62362044c86110ba0fdc3bd88d880ff056c2c44003906e02a404a8b0b162201fc581883915be000c57c874702a214043808abd08ee367a001c839160602a404a8b0b000601fc37380ed01122af4088811b2e6243a4324864f2d4e3b3c0ad8b87192a058a088cc7715bd03b604a8b11162e13f404a8b11162e1dc458186db0152000c08d80b39b9a178a054c839106e01fcaa38aed159e02545888adf1e0202a463d8abd01122c5c096938f15f102a603f87510e76517c55e4095812a551c15280952a8e2bb40c68acf162e1fbc4e38a071486046435e409596160254152809515da01fc3a6883710722b7c780881f157a11a472c409580fe) (q (ReplayFast.packedGroup 6 0x4a6c0c4835f06f620ec737885d15ba297c07e8b171ec62a9a028c83b0e5e481430c8c0d00a22f3c24f832b1bf217ac07485b10c361c140fc82db115a4e4c6bc8b6e80a31cbc902861b0c32127c6068051012a273c07485eb2536571a0f8c49f0e5e30343618d890afe5b8204ac72f093e1c1410c832b181a4d2c74e85eb287e362404040518e5e481430d8051093e0cac3828c0d03e23e344f2801d012a4d2c74e89ec812b1cbc9028619093e303404a87230e52133c26f47238fb65b843918514973b217c1ed83d113b12e6e11385df0e0d2e5e3b791911727217c07490d2970311ec37847d59bf20b4c3418b070f924c0a1e4c43b0872004c3ea87890ece0f24438468991fa02921c0d3a7006200cc2018cc70d124ef41c0953f074a578a5b6c85d10c24ca4165854f11352d4e11f842106e10c5e211831708a52d2e3f98857033f11440cf845896934c8438b821303be48c22fbc42517de30849898b452afa00f416a882f067623dcb0185f7020d2d1611b93229687166c36681fb08a52cde1c4832f069a47fc4e98e9f0426028c8284b29871210949458c20964f0cbc8a94b258b3e195c5bb4b2380f224924b2c35712c908be50c822f05792c7697c91f71719291e0e886d2940328042f38a470bd12c6610e9044948f1584345818916d90c263559143058106d60da8c20860f1d9c6dd882684a31a9435683010c7223f40a5424f849e094418383091de505c628f8f6c814b02940b8814a94871b4c0e986bc8317062c0ed465d8912197466a4a41a09a1872180c6ab09620bfa048c301012128ee83a82c088e311c438048b991722ab251cc7f10db128ce06380cf115d09061e282409027205c4094a25962a2af45818a6114f608dc9e34a238bea0d4a510c68317ed287e3408df90cf24e5c9c18d5e8bf71a046fc8679054217ea1ccc3991b65286e3a785ab0a35285602783a5166e286a42ac2171249167656e8ad315b216749c78854942316a428c4a0d87e60d4c8b380bf0dea11dc9f44a0987ea4d4442f4a0788322a6a4ffc83b164d27f633788aa93f71ee417f49f38092232416a46b593ca35aa17ec2fd17c9022e04580870d6927c641888ba93db34742f549eb909e0632326c68f0c9a3c024f3cb9d05a926364c6851e93c71a046fc886b2e450c363a48683179e0c324ebc0e71bf221ac4e5490f80da243a4e5c3a527f1272604085e6935b219ca708b38934321d41718df89323373c05e41b183622b624c6c94105fd262607383a5043e0d823ebd28f2e3e1f5c2d6479b89421e6a4c3ce6710892606074953700dd25feb79870692ef188c383497594f6332453249718e8241124b5c49f055a0eda4afc457058615d24aac1cb0e99254e8498ae492532a1495d8a9a8f371e6c384420384060fe48f9452995f24d1c5814415803a021c9b982af200217ac8dd8529272e064420a490b88b6020246ec7b7293923661168071058a028246bc3651065235673880bc91872b6ca8c869100622ba2460c63f0c76141432d82128b633c0c2d88a76917f07440e5971703191366713848518110e36417838d026e136473382d49177580c2fe4839abc61d9a41ad2df158d00b641a8839005a3c04610800282b3056457148b99ad2294203fcb6100fd22de0e581069163392c56245878b0e2b52457c36f031922ae160818c914b3fec37a42bf85460a6e95381b8806f00dc15f4093806e0a6a044c0930111115604984549137024c856414f806e024c0a747cf812600dc3e74899806e024c5d4488f806e024c5c046bd806e024c35e45f1812600dc2f84857806e024c616447f812600dc23f484f812600dc5204347812600dc1a3484d812600dc50f46c7806e024c3634781806e1e020fdc09303f5107601b841c8a5f00dc049852e8ebb024c3ae484b806e024cba5401f8126007a424c037012625aa38fc03701261c7a09bc037012604da423c093006e2882286c03701261432422c093006e4d92139c093006e09ca421c093006e25fa41bc037012646721acc03701260d62314c037012618a2174c093006e0ba2415c0932be90596049816487ff024c1ff4305806e024c18242fb806e0bea40fc03701264062047c093006e023a075c093006e03aa0afc0370126057a196c037065901de0498076835f024c01b81ae9027024ca12480b806e32c2401c03701262f623e9c0371e8d1f2e04989a08f8b024c7d147a581264faa3a8c09329611d3601b809324d51d2e01b8c248e8f024c01b8ff287cf00dc04983e68e8b024c01b8b9e8e7f024c01b92848e77024c01b93b28e6700dc04992628e4300dc8d946f9812600dcb6846eb812600dc63346a7812600dca0a4637806e024c7a1461f812600dc5cd461d806e46ba30ac093175d18460498037225d173604980371f391626049937c8aef00dc04985768aeb024c4944573812600dc7124509806e024c7854505806e3e6a280c037251113fe01b8093142113f601b8093141913b604980371fd50a4e01b829289bb024c01b8bec89b300dc45744d3812600dc8b5425981260962253c09322191216049899088d3024c8ae4467806e406a226c0371f4d112e0498fb6887b00dc80a4433806e024c7fa4431806e42ca207c03701263c8a1f4c037012641721e2c037117d002e01b800a874f00dc45d439d806e32621cdc0371171) (ReplayFast.packedGroup 6 0x1d9c99b8b1d0ede217442f8b8d165e19b41ed81f91056160454241a38032105c21a8ae313562bb40d182ab07222bac5de8ae710fe4dfc5f787b10d423b7c3b3816d0ede1e1c42f8ae1109a0b1c5c64391805a10d40d18b1f05562bb4420858b1159068e21f8019886a2b8c4d581a315c20064575839115da22d42538a9b20da398c884884c894f2bb46e48ef28723068c570843515c6006457586db003a26ac41e8ad107223bcc3d882290f924d1c38a91ed03322b9c25f8a3111b10e460168ae9107a2b440d18ae1086a2b8c36d8a9b09aa28145428a6d0422304c6578a5280330e4426f8f01094e2bb421a8ae30b162b9c7d680191535162e0168ae90f1210942fd876b0ece21d42c5924f07b6178c309924b14a5137e253839115da10d426f8ae70f1234443b344df9ede2bb200ccef31c46317483e84070031129e1c8829105562a6c1508df915da00b426a8a85244222b43c4887507b6107c9d04391886a2b8c2538a85107a2b445168a9b0f4e0e440f989e1195e27f21c8c4a7150a28b454d81a315c210d4571883d15a20e440168ae90db600744d5888909be15a419b8de702ca20ca516c2ab2575129e1c884d5153622247794391963e1b1451641a3886a2b8c0d18391153613545428219107a2b445d58aeb094e2e5c5738c3b13c229b25d5c78f1755129e5758b970e0e11dc24f8d9f155d0e4600e802d15d20aac7118c5d07b6061c8c88a15072212845ce84a70e0d068e21a801d005a2ba40d18a9b1de60aac7118c5d07b6061c00c9191142a41f41c8806d173a3b8c253cc571509068e5768435094e2bac14281a3175717ec10c96d50942421a253c02d15d210d457189ab00022a1473188b510520b042538ae70f0e30ec74a8a6c93fb294c6098a6c886b20ec5d48aed2d322bb421a8aeb005a27f454d8c4d175320fc56849fd9de62c7c3e388ac886b1c2c4d58ba915363bcc711937f1cca1ec43e383db0d3e21fc573885f10c210d43bb877913f92ea619b842f0f4e26ac6b286a10d3e473c42486ea974f1c7c38a4b9f838e03e409041a389aa2a120a6c41907ba0cbc7028d611bce0d3400883c1018e068c0a6883311fe16e41cd4b9da5661284383835b0bd52dbe02380d496331f8c0c880e9127e28b24e4c749163104a609489c890870a1c87b45ffa19e12dc81485ff0f6a210a516ca8509aa2a6a511c5c110652856b4a8c62925b3d8c90080f500e1083e19791ce83cb0aa415181e50026149c8e1820e8abf157c49649ed95a2294c4048e5c93b31dec0d244cd899a164a3fecbd1139101de88c82c100ed1e9e016838915d11d7e073885f07b653a2391c6db17722132376c61b142a4472361c0f905811aee21182fe8c9b20ec576461990762b8a2d8d36906720dc2086c3a50e92043226ac41909a9163e0518cbe89ab0f740168ae9072a114c198834d02ee47fc63f83bf2db253fa267c91f0639132e0e98a5289572b844c58aaf0dba1bd422e8ad10b7e186c255426993560b240c686ef0b92113413444158dc60e6a195c671065631b4542432b805a2ba4338883d15da4bac42e81e915c21dbc2a78ae70ba630ec4188a6d107e2b8c212957c86174bac0168ae907ee0e2416385c91356063418588310b9e11340ef91c7107a2bb2185c9ab058e0fdc10983f307b607e415985d72d2e2a12159c4810dda00dc41942699ca6174a0facfed261237cc3fc41f195c200c457c41d5820a0dcc0d68ce0830b175c74b80d0812b1ab451688aa80fb31b456640518e5e30343b793e700a21e9c04a878f2322075406f893b030a105c41d807c830b07543978c0d00a202548c887910f1e4f9c3b7883b030907563978c0d012a1e1c24f8d890ebe07c20c2c1850f4e037c49d807d2546204204ac0510f4e127c6c5872f240a186c30c870503f20cac606876f03aa4d2c49d80bf0dca07d404a80df0d7609a41e983db10be2c4c5118a9084d31cbc9028619093e01446c5832b181a07549a5893b0f4e025406f943f107600849f3861b0dca1934676409583ea1cbc902861b093e01446c58c0d065607549a5893b0dca1e9c6c4935503e202546fd858b07aa20ec18541f583ea014424f8d8b0f4e1cbc606832b03aa4d2c49d92050c361b949f3876f10764a7c0f880df00de50fc35d92cb0c9a2a844ec8f5a83e30144397849f0e0a132c0f882690e5107d639792050c36127c0288d8b181a0cac0ea934b12761b943d393e70ede20ec159806f287e1aec965864d03e90ace3978c0d093e0cac0ea934b240a186474e8095283d075602887a7093e362c39793e7065630343b787990f52025441d84cf03aa3c040c283d303eb2a840fa8f5a830b06240c2893a83eb0acc5ce41d58e5e30343cc883b240a186402887a9012a127c6c587a70c364f9c195876f03ea075449d868f1d9a037c15784d5082a2a847ad87fd1af247545478a83149217d45b244cf8e5e30343cc883b0f52134402887a7093e362c902861b27ce0cac382876f082e01f449d80df09963624267807b0a7607040ea44cfa892470c267407d8ca619ec03e409583224a6c49d40518e5e481430d849f0e0a303402884d10f521e1c04a821903e620eca4b84cf899e17ac94d917e899f1b942c783d685b71a3c780937303a902563978c0d00a21e1c3d48799240a186c9f3876f093e3e3407485eb0ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c542801906720cdc19d8a9b009a105c1b5805b1bbe34640fc8df9194e1bca02dc0bf01ce3304529404d950a100c01689ab00b61bcc37881f923ee377c9c580bf01ce0954529820b03a60494481890906de233423d804c80b7100c9f68ae713561dbc3ba883b182e2b945718df902a604d4151886516aa3cd410d8569068e29b200ccaed001e2a149f68ae71356016c3b78ae5003203fc54d883b182e2b8c6fc82a3276a2d5420b821b166903fe3b788330832379c65f80af01fe1bd4230815908a6115c1ed87f702e905663b9877503a222fc3ae83c703ce0dba07fccbf015e03cc6f384190b9207e40ef816508b60dbc0ac875d01fe074483a416581020d8c7fc80bc82b3002c46d40ff815e16fc40581050be60e743ae82ff0b32277a02dcaed001e2a149f68ae7106617244d586f30de207e4230805b1536106465f91f70b6202bc1b7800b120624bc46d820b0be63d54066cdbd0915016e6ef80bf01ce294c11583c8809321d41ed90c8801f2bb430c815915d600b457484d515360e5457689ab15ca003c0088ae711ba012420b84390876490479a8569065e38ac93d91ff047a016c066883302ca0f22066c6e10e1e0dbc3fc859f0319016e05780ff106610c438787f880932bb426a8a9b02b22bac572801115ce003c46e89ab0092033402d83ef07e2088c3c78ae10db61bc4379889f068620cc23082e90b820f2641e8ad085d31b6c37982010de211fc3a2836f00160bfc46d818d0d3a36f202dc32f019a00b45748395069a0ba41e48ac1018e1d14570878f00b6424a1e4c02d15d2135454d83950332424c8648ae108ee4d62174c02d15d2135454d839502da381459c8ac104eb21d40ccc3d1054637e2066c4d505d22a6a024caed005a2ba426a8a9b02b22bac572801115ce003c1ca88dd13560f6c9cb853f00921ec41148cd9191e1fe43fd81990b320c643a682ff120a24c48f9832f1c4e083470286db0de21184245404989aa2a6c203939716a2054443584d515363bcc1ed8b4f0eca0aa41e685270a561554009802d15d20e54197834d219202fc4c880cc80231f2445087890091003e572815915d6135454d8aed0ede003c557801115ce1f244508049998e4e5c2038b7f1db900460168ae909aa2a6c1ca89ab0022012420b843908763a7c920845108a64be479a83130fe6072c2b4832f1c4e38ac17f8433069a028c7df404980222b9457583c9065e00b457484d515362bac9cb853f080a0e544d5834b00922b046fc827480930b24702818d0f4a1b6c100804887931dbc43a83c900b7135402d8a9a87931dbc5ad43b98e2217f2008c76f15ca2bac26a8a9b07b6004411182e982a608a2111c3db09aa2a6c43a805b87a21d9426a8a9b1c46155c0f292a280230fc41f783db005a2ba41ca876f15ca2bac26a8a9b082e0cbc7158b531c6e0042024c44d1065004621c843b1e6a15a44d58011034a0bfc0d581cb19161fdc36a40118ee62b844468ba4801f1dbc5758aed1356003c1ed83ef198e2b9c2d080110db2112422790ab0be249ec2a7880e80231dbc71b8aea801f00b4574839515ca2bac57682230022016c2a8859b0a9e4d3c5bb86d109e213ac0e584b70af21ac44ae896312a2233c1438049001e0c44228825f05ee081c7ab877e844700b4574839509c21dbc4d5924103a2105c22c830f05d6088c57385a1185203bc36c81ad02fe0d344178333066a2e9a111c7c911422274413850b0abe16b2008c02d15d22b9457584d515362bb44d5822305d22b9c3e488a107922274a87801085d314bcba087a4844700b4574839515ca2bac26a8a9b15da26ac5608b1f11422b9cba085a1042e01740d2896f12b22d2c3c2867505d2436467f4159805a2ba41ca8aed13560fcc1118c6d10be19bc33684ab02b2480c59885a1034a2d2c7ab91f308aa2d220accc6d0cda19bc1f9885f1356228c164821300ba063444d883d128e1b6c10086ef11122b42008c02d15d21c2c270839513561a3c1dc8ad102b2433c25b882d1062170438c834b00220b2445744ab8c322bb2111c7cf15ca006426a8a9b155e2cbc3b782230c3200b457487cf15ca2abc73589ab18da19b4570916300ba251c10b8925042624cc0c6839516622b9c597865300321b6c2558a6d27c61d3c529861b141a0804377888915a21afc6324889901653c44198809866a0e6a255cae1155e17240168ae9072a081c5d88a0d0916183c25542238682127c156870704461ad444b89dc8f9f21643868c6c894f080440584a68b17399417f45818e2e1c6c37084c08a5f121c36d85a1171e4d64103820904021f3c278852f08964fda2acc1e507a50fe61fc877923b50f9e3da83e68a872d941bb882f10620ce419d89f1047e0ef424244df87ae1da40ab8e76894f0ef442e885f0cde0b1c182443580322b921c8c0bf01ce08ac52941a38d06287a00cc1a30722006421a8a9b09aa2a1444686c4886b223458f439195d6068c00c839115c210d454d82ab29921f7c5c389dd0ece1564037876f1632217c59783db262a2a1221ac7a7005a2ba40d18019082e10d45718543066e2a14abe8373043229b441e8c1310110e463d3802d15d2068c00c8417086a2b8c36d83911536150c542883d15a20cdc502837314da20241088c12872300b421a8ae30f4e068c00c841703ba26ac15594c90fbe) (ReplayFast.packedGroup 6 0x3c20f8be7166603fc489815997de0cdc15e8005081d050607f801915d61354542800f083e21e44898b331aca2f9c5f78f0102822b840ac8a5327f608bc536415990f235947808b33083e26ac0e98cb708ae0f7c1f0884f031a336c505414189aa2a144d5873d21964fd45578a5303a62ddc22b8b4305da0bfa07fc01915d6003c20f888100760f841ef83db0ca6107c43c89ab1e021a843658b3308ae213c0c685510a9a254c5709359141500ee20f928b1ac9003e007803b15d600663d389ab07c6217c070855117ad003e0a0800f150a2bb441e8ad10722003c542801915c200ec575814115da2a6c41d8ae3107a2b4407f83db256621842508cb881ff00b457489ab06be0d8c10f8a6d01fe0ec20a0c03b15d61e9c016800f150a00645708aed13562b04386932910c221741ed83f5028202fc1af8363043e0ec408c81590ba6153c0c6821311da034405380a3107a134c8248ad0828320f42d240ff827a2abc02dc61b216d00ee0078a8500322b8401d8a9b00b6335c29f83db005a2ba44d5838901c30cdc20c8cbf077e0f042298451057202ac45f405b95da016c529810113fe29b202dcd7115ce016c536821f027e2b9202dc419245500ee576800f150a0064570803311422b9c016840315d20e2401d8a53020229b418d805b03f2097c11b861880b7100c1b180e3179e0ca201dc02d15d20064570800f150a100c2638ac107122bb401988a115ce0ecc42c89ab0232074c02d803b0586115c20b83d32d02377c6ab835e80b7074c08c802d15d20e242298f81082e29b41e9821f26b500ee01d866b0cce15d201dc1d320ea1b646b485990b3e15d40be85d91a522e7c2308c4905fd006602d8019158200b4574803b14a6074c1d0800f150a2bb44d58aeb0e1a4ca45048d3110c2217407f805d129e02a4185900480b700b4574803b14a6074c1d0800f150a016c1ed8403140e114a02dc859003200b4574803b14a6074c1d0800f150a2bb44d5805b0ede03fc9a88cc710ea2b9c3298d6919ce1b645728aaf0d1e16543fb845908ae107420b8a9b0aea24a41e981530552388c0be82290026079426681c880b70064560802d15d200ec52981d30742003c5428aed1356016c57380e103f232441b180bf024204a43788489090205042e785b50b96339c98481ab107e1ac4571896311ba0a1a0a0c8330baa078c056866b09fe20aa094c82d238103865768b8d0c31016e4ca8cc680770064560800f150a2bb401d805b23b62bac0708a9b08061e9c09483a514da0504573816591420e020a0c02d15d226ac18d8cd91ba23e2422c819f05ee105c0e8892908620a4410282cc82532b041af835d017e038c0fc86f3105a2b940a085d481c300ec0168ae900b60e2419b8419197e114c22883c1077e16c40e880ab0572066a02dcaed001e2a143b7803b00322b0402d882d105e03848df8ae50ca61c3460b876715360a449d240ff8ede14fc3bd877315d62b9c66b8cc680b72bb400c81590f4e0064560803b0232003c5428aed13563c644198337136a0ce454d80ff084204a402d81d124ee19ac74b86d909020e7414941298ede1df43ba8aeb15ce100c66340ff9e32114c97c81d100b7084c41b88ed030900ee0168ae90712003c00c804715d62a141ed8aed01fe194c43a876f0076016c8c58ae480772bb4575800f07b6194c43988a115ce21d43b780191582199c33589ab0aea063401d83150dbe0a6201dc91511f626ac01d86f109021d2a01dc82f083232fc8ec803a81ff00645608aed025203fc78c8159907a173a094c17d025103fe00c800f008e046457689ab01fe15d410988ed0252163c0684129907a072207fc0191582003c1ed8aed058e0b2c02d80bf1f5e175202dca8529d229b44ea8618808f046456089ab1ca60fd41fb885d0ef6084c47680470ba6501c2ec4047950a0464698885d008e29b41d283f513560fdc3bd805d129e084c476818d15ce216423b848709022abc054804f0e9e071402d81dd000a03442d2861706a2132428b405b90ba1dec22691c50a1a1752023c3f513560fdc3bd805d129e084c46487a7004607f41344023a00a02a4025844f04c90066373800f150a006421a8023008e039c02d83db0c9a0d8c57181f9044a2ec44878ca880b7003c542804701ce00b4574801915d6008c53686e715da26ac430885f0ca61dbc572911d27ea17ac5578ad121d205ac09e8ae2808f006457587a7004629b421a800f150a17244d58a5303a6282402d886113d2114c329866f0cda0c4410981a511da0354023825b155e04a43078ad107d227b202dc01915d61e9c0118a6d03a6282421a800f150a172457689ab07b60fdc3268ae30db603fc329866d10b6084c5c686f1126607e402d83631216122a07fc1d3141234c46738cdb0db2084c02e856f11da253c5b785a28047006457587a70b92003c54289ab0c9a2b8c36d80231a62217443091930ef60f6c1fb8213031a017447688b3129e013452981d319ce035436c80a90ade139c60f87c31811013607394e88047003c542801915d6193457182550f4e2bb4329866f0cda013423b805b0bd602fc0738a5303a604945048022809b4d643b8877d0099016e01684e108ee56ea026c9ab0cde19b40d289210db609543d393590dea216c0fc91b71826132a00ccaed1e1e00b4574838915da)) (q (ReplayFast.packedGroup 6 0x331c450934302a200443e481952c3d05463c488a10f9221c40a88cd682bb05749fa43059d4a113c5808aef15aa0e0c197883322be38bc6e38a2b0dba1dec1de8304889f3a9493e8af715a63afc7178dc7145618d42a28c710d46077c36843c38ef606721aacb011bd62bda174c6dd0dbe0c1215ac91506de0aec4c5426b896e22ea106c02d071209aa0b4c02d11ad035e385832f1026161c419405582d2113c15487c90f0e1d9402a843b002615fc446940480ab00b40b482e9089e1f243c392c70eca079441e80d721521c1c3a0874300aa0ad41e98355256610041ad85572346083431040d782d20ba4008844f0f921e1c963876503ca20f401880051dd6155450a83d301ae0f6c05e80f308fe21841e1447f82d2004441e8031000a023444542e982d2004423f883d0f921e1c3b2851d0dce00c400288790fde0e2417488190e1a18d447386051e222db42e942e9805a113c3e4878702d24b1c3b281e5002220f40188d930032189c44682e907a628042aa92b289973654af741698f921e1c3b2844f0062132c3a0870302d242a2265c7c90f0e1d9441e883b1baa147422794051142132c0188005099a18d42de957f15b913360188005111616f432c95ec899700c400286050cb212ae5eb8f1488ff1f243c387650a3a20f4255847f08a9131e5b6940289571f243c38765090e1d0401885530afe11c429b4487907a00b455c8031000a2b6c46185bd107631c457f447f889e1e1c3e488a1280911560168031000a2b6c2de88c316263bec31a444f8f0e566221cc329161110d60188005159a1c3489d442d826a13621f4c76703ca1d921e4c0d701790f1e3e1828712f50f0e0468adc873307040de865127ae02f2141cbe922dd096e56e946f0bf1032e2e985d5019620da0c7c02d160d05769f98561009a304c9fd92b3266904ee30d920482732c5c0108b1114c2000c1c4813915f204ec549832f02ba02fc0728399069e0d345fb8a7b03f20f6c43a8df904b62c2a0aecb1700422c4453090c114422c5c53090c11bf2184c85e923b16822c2a09dc13915f24fd49f98403009a039c0d186790d0237e434184771306578cba88d1903f220545bd944b02ce493c37a84df107e355209cc1390806131a09cc00307122a4c1978139017e41041e14139805a1e646c98613218248ec34086830932068c08580bd02ba063c09d813928ee0a0c26243c3817e03945e788750bc22dca010c02d0fde00821c8c73d10e50e0632c800486ef1a7c424435d806200121a8c1d112a90c0e46086570c7507ce0f98302868f01548d1434396b2210a195c32f0fa50ca62c68e2e85171b4436985a105150c2e22f894485eb2b4c8eb8ab085d3178c75d85650aae1d92171c5650aae1da2033ca6b155a019c56c42cd8b26004a15ed2b308590a66012802706a50a4e5b38aa48007000c58a41238c7e1b2c31e40d3804e1fbc1048201040e25d406988111786048a069c0d310661b6c58196091785034e2db85050b861714491839d074e23bc1498aa907ba46dc1a681d303a2034a149c695178621f4b0487bd0601096e20282a304b509a60fc908684cb0e548e8425b864a0b8a0bfd0910da606340bf83f1069908be36889df257e0632113d0031089088e2f5822709421bfcb6a420d9de638443c38b9d0ab21d920efc1a525c10776977821283930b047b040198f0e1d9c6c9800f8eca3754a024005801e0064542800506f106ae2428335144500160078005184103fe2a787c4800b00b457480ff15c606ac0078019150a399498988b505fe0e5434d81c9000a00248af825711c50726007869b005a2ba407f8ae303561b6c00c8a851cca4c4c45a82ff05820e544d581c50392490443f818d0e264afc66d832f1c56580c057c0af081d0726212800e838b1b6c1ca937b163a082419a887b0dea0e7422e8c088357003c623800f03561a6c0168ae900322a1473280ff15c64c4c45a82d511ee0b0448f8903072a21ec3d9832f06f238ac5b091ff047a0c741068457069e074c86241ab9842003a07fc00f084a003c5f38ba8808f371c848818c8033003c212800f1cca011c5298019110221fc5f781ab01fe2baa0d5c1d3005a2ba41d0800f13564a341fa845705da1be40cfd34f1c9903fe0e9802d15d20e841a0885908ae114c176884f0586247c493894907fa01640be81810db21fd462d85a2808f006454d8341001e21e40168ae9023210940238859080603fc0268a6d1cca30842fb8a0b1e0103fe0168ae90712006400789ab158239946108c4110fe2fbc07f816b0baa19ac365866712be2ca20b5c16b11d20614068817d24790616053902282d723cc16090c505ea0dda07fc83101fd05062ea8d2901ff16ec2074047805a2ba41c4800f084a0d044d58aeb14ce0504560870d24220cac99b804710c20fd407f8c20828300b4574800f084a299c08c801915364fd49f985612566013453688810d4217dc50540ff8df23a1c44d404795d61c340238860803300b4574838901fe0064575800f083e244c5998d6517ce05040b5815882eb107c280844f11fa069415c83c282d71ec420f89ab03a632dc22b86d907be0f8418782ed109e1654218818d15ce166c3cc8aaf0e8220920a0c00f0282359459980ff12262b0420f89ab15c205ac0e98cb708ae0f7c1f0884f031a12249a78e5682d7) (q (ReplayFast.packedGroup 6 0x27dc54046b19b9e004a34ec6e1108d0e360088a8a820b04141c6438587120e1426342e9905a0ba20afc32f02bd1a2e10695268d0f08348c7467f905e27c21f4d2c707d118ae315868a8cfb18ac343401b8c56006a0b3c62b02cd14f6315853c8a7718ac29d45378c5614da327c62b0d81001632780048c97192c002416382c60012158c2b10009190632080048cef19dc002467b8cf6001233cc67f0009191632280048c8f191c002415582aa0012321c6430009056e0ad800482c3058400246518cf20012326c67d0009192635b80048a6714cc002463f8d66001229ac535000914b6296800485d320bc17440758cbe01d21c1c6db114903b600480ec811f023c1a6420f8706083a03fc82f00fd18ee3d682928c73197c4b346278fd20daa1cac395140518968ba80b08c43496405544c58e861312111c73d044518662a38a3e870f0e1c5cf4605804a28ca2fbc029106d009e013882a8be701b4ba84243810e090a288c60f0a21079615581e48b9f1a048a345cb8f26581a020c0110081170e1c4818e8b6353cc00145a79d4a11fa279c46f09e50f26324800483371944002410b83ce066a069c10b079100b601680d28b4b00b43ea459b805a2cb22ccc02d1185163e016960a8ab300b45124365805a0d92020c02d008114be016966c8a1b00b4396450b805a2e12281c02d2a69137601694dc899b00b49c543b1805a0ec2263c02d14ed11fe01689be88e700b44564435805a18921d6c02d07590e660168b0c870300b4454436b805a2c4a1abc02d15710c2e0168626860b00b456d4283805a2b2a136c02d151d069e0168a5c834300b44204151805a1d6a058c02d15fd02b60168752815700b457a4089805a1d6202aca9f180a2a72018c02d16262b2c3348011000600c43478695000a01543d88a2f03425a9202ac031005a00440018695000a1a3c02a8b13159619a44df8c6d17ae2184547829307ea25941ab88531a0e2bd497486f905ca0a0c00993a902c247ec1cc4055805a230c018c0111842000a008c7ef0f920154008836b107620f404480ab10f22064018870d000a1fbc05880ad15ba2c0456684550ab21d3c02785a6816300a44d18cd5134d02b60568abf1162137456140ad94863cdc3498b6310c2174c1fb83f509121b1c0ef8b7681570544018800510f2308c0558af715ba18145808acd086a29e419e8da30d46197493b9039073e12f427640ab98461c3405680ab15aa2b143488a42815b131c56140ab8e1a21841fa83f718462f5c42e88190ef61b6c0c6883311f6229c31a863d034e02c2044c83b107a0dac00880550f9200c400287ef0156116c77587650a3a11cc0a880890cb200c444580050fde270c5808455015a15643a7826c811300c4002808915ba1814182408980620014185808915aa1a44182430b8062001479b8ad3060b16f431a40898062001443c86db10c20fdc1fa8c2310ba02243bd897904260e2401b850a815700b441e883b06d6004402a87c9006200143f7850d01560c142668031000a11fc61183b3258e02841c0850315ee2b7430292ff0da61b6c2de86350c721bd40e8830a8a0738bc4308c6d29a62a0c74983c2870300c4002888b070202b2182c031000a0154008883b107a14342e487ef060a140c2c7838118da14ba2c7c55915b9140e0168b131186297477d8ce6860b00b4055803100220c14266cb130a063bec4304305815600c40028055002220ec41e87ef099a222c2de84d507021814182438180620e0226ac659152113360558031000a0154008883b107a14341b587c9099a013c30d87650e9e13542aa8a1a89ab14dc8f38a10899b11546368a831b2a29fa055c031000a0154008883b107a14341b587c90fde02ac26a80e70dda013460983db03f213344308455a30a1152266c0310ca613342f58f3708ee2ec226ac031000a1f24008805506d620f441d850d0fde02ac26a83410b9214bc44586590ab300c400285bd0c0a31aa297c52f0c0a54022a9c51f0c7914be29789a715a6161c52883a103a6339c4308cdb0d2e1a4c1fb83f50426063436c88ed0582077c06a854d89ce307a297c69119ce263c52a86db09bb13740cec19d1c5d13560168adb09aa35b452e44d5805a1bb46ca8ab8815700b401880050a1a17240558b1315ea2b6c4618a771df600b44df84d509ba464c523852f097a368a297c213126616f427f8c7109162ec226ec77b1c5d13562de90390c7102ae01880050a1a308c055888b0cb202b635185bd15ee29e432d86571b46023436d839f097a20cc05684ed09ba06a497c87c48157308c01880050a1a135457b8add0c0a29e436986db0b7a368c5d1808d2e0a1b441cf81d10c6a18e425e80ab0a8213b226ac02d0062001443083db0a5e135496380812c15135625584d48a5f20e492d450d93662c045778ad50cb216f4348885d10c21df43bd83f7031a067431c90390c39142e4198b530a0a137e11e8e27180a15ec3e144d996021964b8444d599ce0f2a25bc0d91c7111fea6c8031000a59f45da436b907a0daa227c833102e2d842e2836f23610dae2278e7702da1dbc00880550062001441d8e2f13862bdc56e860516024d642de83890db622ec5c68833097a078c19d836f011a36f41b58b1d031911566d18adc889f00b40088b130ede00c477d885c82a3229c22a40118f12) (ReplayFast.packedGroup 6 0xa4c1ed8cb686b71cf40c790930f1e088c5d5840319ae188c5cd87fc80d71e6439e96d5044621d4035806d06b63b8a446cbc314c12226517937490a721cc424cbf708e517961cf8a7a86cf126c2f2436587120d94444800286cb0e241b2820d070a4fec18288531ace0d721b2c20d070a039c2048df90bd6223466b849501e60dec1b08211017a050c1ed884906ca0a4c1b383c0911b301c10644098812272a444c20d070a4fec1bd88491111222e1828c4d0525222643c88111102214e1c485989093100c8bb48478ca244742398503275e158c69a48418db61ed45d94839835a4cb241bc69705fd1aee21086ba905701bc6fc85e7032221d2407cbc3101d209e2488d888ceb19d41248956901f194443c847317920b86437887305c20f243258b7f2a75202e29983c88a7b155c29e42718e8609c2400cac311621bca3ffc52d0ed51fe629a87648fef000414947f38a5a5b123bfc5f50a5a4b1400283c903761dfa3f4c83f0b311f6e6ca8d588e2f389c38b86e107351c5e71387170e2a08fc38f42c5848a0b123eace6b03491f4e3dd89fa8beb1f6c2fa47cf8d1e0f223e4c7ad0ec90dde74383768f871d94ab087ad8a5a01ba3d3c6d51bc61c323cec161145e0fa23c9c6f10dee1b7c16380268f0b00440c7477f80264e8cb1e475b9c5e0daa25cc4b910651d66717835c8ea714b41e4474d8f624c0a396c5c7079117d629987648823056c002430d8b7a495c2588bd525563fb44f3411f823e0b2c109413b82761044186893b093e1d2438281f9163602fc5e28a8a827704ec3a4849f163617d2208c0510e3204ec3a6872d0ea624ec37281112a2e595434784110c9517d62fa818e8ea7014438c874d0e5a127c3a989c902220b6cb2a47538ca61dbc088885d28de59523a6c749093e2c6a396c35d0e321d3461e872c8e9b014457d472d8e5a1c640f2813b065e2b5c52c80fd0e970ee4419472d8276063cb3981e482771d2409d47198e924f9a389ce7301791c360b1864a86430b3c19081b88c871a3c32545a58c4617aa069d3f30932184c9f992c30ac218aca9f81890432034a2bfc35f06c6087c1d845398e7216946b844718b322202173c64302c621d4605939681771d0c6f180bb02b6058c2388701098a15841e440bb8e86192c0cd86790c9a11c429c82e700de15fc19280ba8df74e4c438864d272d1b5624c87008d9f1cc474046c787b60fcc43a836a8d83058c05e46bf82c60012359c4a1296a1bf411087d68c4f1e7404041f387ae3ec40f946179cca18265f782fe8b8f192431f80128b2b19ac4c94585879257a400245499aa225ccb1f864a8a3735442aa90e92bba192cb6a8ee9030e376a277c61b17e5130e22984bf83a2072c45544b3a13205143044435897a3dc21fec08d14a10ed63138a5e8707195c21a40eb9852072c67f86530b42277c1ae8f9310f2368c25980eb1006211417b92f68417130c06888f11279079641d80f7951203dc5438a8b00222a340f287b5097e30220f2c51b10622a2c0088a8d01ee2a1c2cd84ef10b22a24749899706ba082c1c186f3262e1bc440084770b2a151c152845708b2324420b83b507b629f42ba93b507a20f4c0b6865b02fa01bc0f28b391a52159c3408a80854b151c0e586cf0d9a0bfc15286348707082c28d8a8b00222a3407b8a870b3613bc42c8a891d26265c1ae87730eea0e0c0e881a5042e24ac0e581d110620bfc42b960d0ffe0ff436786cd21c10e0e5458011151a03dc54387750ee61dbc28d859b09de21644cb835d08ae116420b83b507b629f42ba93b50cb605f443a8d291bf22a02105c51b1516004454680f7150e2a24749899706ba0c64189820b0ee61fcc3fb8351268e30242a482d5120e0cec038845d070515261ae86970dad082e18d831306321bcc37881e30416240c16081cb0d2e36f4369865b004d0ffe34883fe89831edc3da8857058224c406693590eea1fc411740c59ed219542e98481067a130411d893d126e0314143875d262d12fe54484bf0a91146e07b8e9306ba20cc2de85488477130449c893d073a08ec1434515906617142db881706e208f41b7892f089e2e3437a87730eba122c0e8865b23a5113e1b8823d23ee113a277c0f7150e2a2c0088a8d15220d7426a8d3081ef0e3407b441d8e021c1c3a489e4806b16847ab87f90ffe0c4c01a84b5083a1a5c16a88c909de0d440e990d72e2113be36c934f086b196c3a640358b421ffc18991f11eae13bc27590d7246a30a436c86970d26196c01a441d8b421b5c7c9835081ef0d7407b8a7f151236542a440f7883a2a3407b843514c601142cd8ce9151110d61ae86b3009e1d2452481d3107a2a0c59f8da32d661b5a07bc41d008a0d742cd80f7009e29240e98125017e20f45418435189e194c49d441d86ba1acc28d80f70e9220f45418b3f1b46171c2568a810a2a186c2ca8c85149103de546859b09c21b9c544899706ba298c18d861715062cfc6d1808d0d4612f435f861b1492074c91589e901f6339c2c280f70dae424420e810f0cb224342ba46bf950616f459f8a81086a19547b48d6f0ba649dc37d81190d6f41347bb46178c2e0b6228dc83d06ba2a34359851b14c62a0c59f8da3095a144c2ca8b3d1ba21b446b7876f151613544b58a808a370d743a490950a36157481e8a810b8e1522359c477093e)))) (q (q (ReplayFast.packedGroup 6 0x1a04021835b0bcd060e4e28b1080a7006c66b86810e9a14fc20183db003a0d94029835d27da06d42e7818303b2239c22884530632074c0e581d12e9e29441fe82e9101a16f4aff41b58036100c02993ed06ca00741ed8cd7036a02b4ba988e706ba074c22c842308322a546b48c290d260e0a0dac53f107a06d20f3c1e7056907669258a5a836b239c1d48f8908a2114c18c81d306a248d4526906114a1060e20c81d8815b106455140538036100c40883db003a014c3fe80ac80a7014c00d8cd70806204434083db003a14b41e4868f110202b2029c01b080620441ed801d00a6492c446405386ca007400d840319ae14fc1ed88e71022014c056d24b14c1014e61086a11542114422981d102e9010e05685e680370d9402980430036039c30d8363009a060c0da86531bf208542f4883b092220f41ae82892bde086e04680f3017a050c61341b5836a006a0c1c01b009a010c073822306c6578c3628267030619446fc86830d02219c239827716d62f0cb5741978b5e2cf43ef87688037065c39e8df90036086a0ecca4b1ada2a62022c6db0089006e02181970e7a37e43288365068202fc00d93ed10760a2441e88e70d160ea4b4786870db60cdc022c4190a29006e02181970d8a219c2fd80810bba178405f873d0ca2014c1b284730036225c26481d9008a5b4c28b41d990222f0c60c8a60832f060c021936d01d221d43b7909306ca065c41e85eb08ee0d8c41d81f90dee26bc52a8ad327022bbc07e85428307158c021c0530086102c0c180e70c36496c0fc95490bd211dca2941838306010c20593ed00a6094c43a85eb0936086c3d54183808620f40c1804280d729641158ad68087010c026925b00d6578c0ec86510f46099e20b92bb1021076602181b5a23a014a021c04300d6094c02180530776014c02181d906da3bc42f385eb09ea0d8c1af83b104ce1ca40d0412d800a3544325404380a606d41678651025a010c424443b80e20dc2021c5e10ca2173c0d18043099a02043a784c90a2216a429d8474825b044441f812c882316f45e186a523f9102639287ec83b710240ecc47310e506d616786530ca206d4408872503b506d61678651036a177434080530346010c04084cd0e9e07640d041b5836a0442167c0e902262044167840997ee21d2167c80f02210a2e39286d083b31f7441385a90a75044e4298c16815b16142a485e280a70d940ec811327da37e4029883d01ce10243288653107610440ec8df9022602b4144c153045227ba029c28b022620f4029411383b237e405687970d8a0adc39e86810d061944329836508e6044c073827705124fcc87496f324b50a264088bc3138e2af457c8adf15521c942de9705066e3e4c84c82e91ea109de9da82a30be62deca2581670a6e2222089c1d90512076405681131bf21e5c2fd808108b602fc36284730e7a19443298365112e20fc408812503b72f0c90c86d2822737e43cb85fb0102006e328864f1bf21a0c362847304ee076c39e8897022610fc00d81c284ef28bc76e93030a620a7400940ad84ee20f40ec827727da02b40738df908121a042d986830ca2194c1b282cf10761046afb95ef23ae3f02167c5f31a324d9c4fa843b1122224c0b3853d0b2612b460a40ad815a0a2e0ec82898e7a094e10d8df8815b09dc41e827700a707649f680530ca2194c05683a905161a4445c40ada7da1cf43418df90ca2068c4328043010220ec26680ad04a60a2416783d725760c8621d816684ef07646fc865104ee039c4248d19082e1e8a13bc1d90e7a37e413b85e1043509de0ec865104ee0c84424421b86c6085410d43218e7a1a046fc81a30e4d09de0ec8651109202fc0ec83650ca21cf420880530ca6068c190808108b62344092c8e70d2a1a5c349827715f2298458181d316ee048409280f509ce22560388c048437086c1b14727a96a086e10d858e8e4b1a4434a8ade864328846fc81a30642010c04084cd0e6e0a243938725170611d2208cda702210766208889503b24fd42818411212621d43b7878906ca22549fa808506ba11dc41d88a326b22acc57e8ad50d2203aa451cab115a63654577442ba96a013421548958822158e43a86c50f1211ca208c411107a158a227caa308320cdc2274563882221d49f6840b06ba228c07385030ac62252451cad70d223aba1d4c3a915451e8e5e18b0a88232c2c3d1806b10ea21cc2398bf70a0643a420847cf8f9e3b52424cb0b0ffb20445e147a380d621cc43a84730ede1e8c5fb847721d220fc1c884118822204476a8bc30f9d10466d3841087232be49ac8b0280d70e4403584728f4717ac074884886cf039c1b3474d99ae100c3d184a108fb25dc2f5435b8a5a161200ec7fd031e1b141ad80ab08e611f400e8df90d0621ac4eb84c724b620ec16880b10db61d34680401d81ce4304182801d19ae0d9c1ab835d113f20ec6ca80b0803b447443a936d00d2039c026925b044a007492e85ea88fb1ff40c786c508e60d7441e81a7060a16f42cc8b5e83b34db407485e7107a0c2a0cbc403182e054c9b687970f2a0af40ec80e90762065ca5a821102ae11f42f5883d09220c2a3fec18f27da1e2400187fd113a039c60b90c111151ff69f68003031e1e241b281a70ffa22766d38650912f1e242fd86c510d637e413184cd0086163a3fecc1710ea) (ReplayFast.packedGroup 6 0x1b6c1ae84ad1a9a069c30d89ad1efa08ac68b84c71bf21a0c340886b03f2013c15181971342146428982810bc2468a06bc02d000e006c0f2859b025e035c569883b15aa161c9c88ad9134e13841ae85c9019b0e541978b531066205c0d586570cb618bc3188213060624cc10080cd0de906ae36986d10882167c25f41918bf212f42608839039630ba06bc01b000e07942cd835d011a014c611819115de1a8c2de953d16a6487408180d70e7620ca0c8c00700a6006c611802d025e0d7404685bd0bf206441ae85bd09c2066441986db2cfe040c30d846b173208aa0ccc32f03c90646003835d0b7a006c0f2945919f904be00d802d000e4e440f2835d03621a4434b869315a6269c270835d10762b542c380c9865e205c41985c504762252016c00706ba00b41ab889f060901c625e921d0206130421640558ee632d2016c01b0b36001c9c8802d00aa26bc5588ad304a62bca02ac01b000e4e442cd802d03ca014c611835d00aa2ab456c8ad51f2630a41ca832f10822d4c25f405586ba16f46d1945d065e20cc36d80eb1565014e41d80068087074432d8c4e805b006c0039391076607941ae81b10d221a5c34989a7155a2b4c1ca883b0b0e2b5401a88570f6e245c16a8297065e205c41985c50a0a01c410081ee800f0324029800715f2006c51485b115262aa41ee834d017e000c63f81110086183c2f3802d0ca1010e00d8a290b622a4c55483dd069a02fc001826518fe04443f794fd04aa2b7c0168fd907ba271c2e488590ca2179c30d8a6103a6404c6438191236e106c34c8b22800f369c62a80c9000e194486384910c1e179c02980430b9e20fc32594e301721f8c0aa81b70542076c30693030c4612b43d881f7045a2ccc02a40078036166c02980c909c206641678bc31b1a53ecae982f710f635943558a991b4616f47f6915f000e04bc18641998036014c32880db1841039629a882681b71a3c59f96891ffa192a029c0c900a6044406d85cf272e03946fc8b0b054627bc5bd8a2e81cb014c06d80c90b9e4e5c863887508ee1dbc41f839081b7006c0298af902221fbc54980c901b62c2c3928adf0006368c2de89c709c238d4197861b045609943298c4f051607442b681df0a8218d206dcadf0006271c00d8a930b92216432880db01ca29840e9832f01fa099464e81908263220420b827480a7369c0294007800e1194284412f8db606aa029c0c90036194409280e5025e183c86380530bcd04be06480db1841039630d84ef0bce4e5c07281da824b194458f84730f1221d41ad939681b7194400d868f0c96056c0ed8405272e126c16d40c98036036c09281311526000c2d88a2915522be408883dd069a31fc132802d138e2a4c2e488590ca206640978a610d1e074c06481908263369c09841998ca243047ca90e90b09049606d801b10b206640f38a930b6204e40018abd03a6076408887ef15f2271c1978265107e2c0c36d8b53051e04940bf86c309a5049608c869705fe25440d287830192196c5c08124851f195c66d41e798421a540ccc0db0036194409786490b8e06640988b0a8333194458f82a908e622243c4852d2731064636990910ce904c606d801b0ca23154097c1b50c960f2430986e512d9036e00d82e901b604bc0988a930b6228a45548af907ba00b46d04131825e036c3fe412f825e0664585412f8ca2036c174801b26861e2443a83db032210346ed82d305ba079c2f585e3017e0c2c0978131169e201c14783971a7229f42cd83528333036c328804306160ba40cc85eb21d21f3a0ccc01b0b36194402185df01ca2fdc76a8651167e5a24198804881b70ba406d86511bf20b340cc8abd15be36544ed8b0286cb166461041998ca237e42028bc3082e0662166cb0b113a036e174801b12fa1e2443a9397080e0d6c32782cd157a2b7c3928d950b7a2c0c3e3881b258e1ae471a90e901b617aa166c35b1786363420b87b11de61ae416685e70bd60c2c874855b2d5a206c15483cd09b602f42c986b0859b3bcc06d830b03161b949aa91390bc6070c874855b2d5a206c15484db05990d6e296879d0009091639b82450e510d460ad812d0bd6178c072830a85d3044444e81111b4e11cc0888c5505c10b3e54186a51ea506460c88187056b17ac874800484572c7c27789ad2731079e874876a836b43ac1e440538dca04b200ec191030e04b42f5401b86ca006c66b868100a60d9c0da93ed27ea100c00e939f083209da00ec36500360f6c2018cd70d021d3402981b527da0d9c9fa835d0a7e1144229801d134e2ab45698ad9153221440e88eff1c8a0c641e083bf031a05240f3401d80360f6c00e8cd70d021d340298367036a4fb4201822b0f2a0d746d182b51f120d749fa86910b7a039c28190e92de620ec60887a0856b20eca2e427786ba1a444cd8aa3152a094e2ff80ea84574fd456b8aa106ba16f40ddc3372a9220ca0dac01b19ae1a0402993f50e9a14fc20183db06ca20440da86c508e606ec111cbc308a2271c57c8aa915be0cdc18b83bf0b7a1c94259883305720ba20ddc7950d0214b41e48005037628bc3b241b58036100c40887a30036335c340805327ea039c3a6853f08060f6c1b28847036a17ac3cf851b07921a3c61089c701c22aa20ecc5970d261b5a0bac8e708a2114c90c802b03a607440ba8a4a836b)) (q (ReplayFast.packedGroup 6 0xb66238bef1af2166c097802d239e210a097ca9717822a02092c737060d048e92b8ad88243001c56341158526045c3aa872f00f503c65548117175a045454940eb865e429440b86e30736040c1dc40dba67a220206bc457269a114a060c56d0ade3dc2056c52d0acd0276582818f1e062b1c5788a8b14e6160c1ca91bd040e441c240882f0dbe18141a7407f8712379a035c5b50125014e2db803503f60bec229866102ee175201ac5b71e1900b61c482950d5e5cb200ecb390f91006e01b82d4800f006c003802d04da007429c8035093e063c3c79087055a07e4263837f07320ab4263831b00a201268d580b0806b00b4243801d800e007401a878f18c2364c239401d805a000c02482931992006c01680490526001c01a8c6108e61e3c328801d212637c423e849900a601ac03dc52f098d01ae3c78743098a2eb46f182b12de6192c6ea93c10b8d014e4458002809300d401680031b4e049201ac18f005b006c02481e50b36001c035802d093e014401a80530f1e421c15681f918fe51e2029c0070036166c02481e500d600b401a813b093e2a8419883dd069a02fc2f4861b01e100d639c8d710f3237e416e8970805b01ac00d804903ca166c003803500fe0274056883d29f600441ae80c107ba31fc01680c9069a07e45d6908702a211dc12a805315662ab434885bd1b46413406b883280a70d742d0807b09e213ac56a84b500a627ca060ca75153d02b60f2835d066220f454f8a951b2a3fda03fc03500920044035801b03ca0d742cd85c913762a8c19883dd069a0d2c41d8afd015a01fa01ac06b003601240f2835d0b36172404e80c115422ad41ee8331069a00b4a7d8afb006a1ed442b80531dde23ac89640d78dc61212060c049107a006c02481e50b3601aca7d809d06ba001c2e48b050e7235c43cc83db13c61d0c7e095ef0d2236540218f93153e106459b407b81ae0d72035c01b0092166c003807b00d6001c0249391018204ec028835d0dce216406d86531bf20adc41e8afb15ae1a4402197050d461b44582859f136e29cc96e87a50f6e336206dc007093e006c02481e50b36048a035c007018213e443390cb093e40f42f5861b017e01aa060c007003601242cd807b156a006c2cd8049013a4e4413f835d0d2236544d980eb15f9027641d804880f713e40f2807b074637e203dc78f025d01c66c292d68093001c17487991b26012403d800705d2006c0388da7013901c6024807b000e0ba400d8071013b2aa4a7e8c7f0e8607e48074071803601c403d80490ca2001c174879910ea03046f8886f0b36036c04e868f0c92171c31f8d651daa28bc2d681d7104a1d0c5328d7910222d8204ecdf107b6192c1e48187013a32243068613098a20441cb924b1495036e54f960929fe35940a186428183166ca7d80db1aca2a7c54a8a9920e6433c3de87508093001c17487991b26051403d82e90fde01c400d859b000e21640248131138e2af4581813903a607641978b530182048421180f91c55048616a80790a4a1c5a060c0c101ea0482098cda7028901263cc8725032e01240d1879911023634098937f082e1ec42029397080e3b8c73e87430d6901260cb872509f22c0c4d98ab315aa39946c681310b7a3fb486784b1272e21ac16a84a1028e01220cbc725032e2bea0d1cabd1b2a2b7a0cbcad71b4a2ad20a3c3331011051603d800705d21e6400d859b0ca204be43a93970942048e197804880f7006c549807b14fa332403d800705d2006c3cc80710ca221d41ed8123093e16944b84123952629f420f924b14923d4c3478b3f0c960f2430990c129c606dc04e860c80f7006c4e6801b024a2a2a038c00705d242740fc807100f6007463f8b5c80f7001c39587990daa4274268805100364e5c43a8df903461b3c16b82d1107e1ad45bd8dfd289601ea038c00705d21e646bd84d100362a4c0388a7d083e2f0c00ec72b0f321b5484e84d100a2194443a954d05ba00740c3882b16d61f1c3258603013e1ca2038c00700a2006c9cb88751bf21a0c2ed85e10d9e0b641d6834680a7074c6b4838308b100b60a39742800f01c40298007005a02ac1ae8d5901621b6c2de81688193106c8954071805a006c00381e506ba17242cd805300e22a74577833107ba0d3454e8c7f066226bc9c0807f819247fc0c2807e81930f741988817106631fc1a694ff077e171431981450c62078467383a711de4ffa02ac6db006a1edc02a4071800e20f403840558b42015442080c880e300b400d8d7900a6166c00381e506ba169c0978011032e01c41ee8c7f024608042de850515aa246409a8419226d048e2d3801100e20f741a6835d024620cc4c2858680e30d742e48a9904ee2a7c3488da3011a138436d8070832f2b6457e80ad0d46204a097c01b000e07940168d790b360d742e4812e82ff0f14472412390661b748af82650b4e0d742e4861d078a23a448e812307ba415c1a68637164a44b2091c8330dba169c8af83a712021874132801106ba2a6413b86911b46010c90e84e102fe11ac0a58122825f53ec56b85bd10661b74348808d15422d7c081909907ba0caa06bc69104a500b6003883d0059032625f86d90dae196c0d28836809f1a5c34980c8805b006c2cd8007005a035c182883b031e02ac058859900360794197835d1b46006c0f29391163e) (q (ReplayFast.packedGroup 6 0x741bd8385016e220404ec68f013902de3c48cd72daa19e465d401d805a000c2858881005a000c00b80bb016e0a4c055801d0162142c003828308fe1e24347869f0d420274b6a86530cf201bc15b81c310520b040c684890ba6162450c41db8afa0f1a0c5c6db1772095c0fb82d50866051c1048a1282bf19341ad414d813a192c097c67900dd036e1ed8fb0805b02ec00b87ef000e216401689c7159e2be41c480db16061b6c097881115522c743f389e1047a070c0a6815f1e32062a0e1c1d107c2114a0c5c0270f8a2e320afc6db089a1c844b48b8d0dea12243c1412f8db60e244e387ef10b202dc549832f038a4dec4da8257106604bc3a28467089a1f142a586bb147a08ba097c389065e0dc411e8b6106e62d4c0af937b038a1b6c4da88330e8a119c44c87c5269e23d439988b681b702ec00b8041003a0784a7e402d802e1fbc00381db005a079c40880db0b3635e40a28c471cca2fbc097818b038620cc2c4837083ef1b6c45a82571066119c17f41ed8d3e1a84137807911f2249406b81d30d9643142ea41e78176005c212878910fe22043d8868f0ff24b1c38686790f8500b600381db002e02ec3c487ef0e161f1c3b3829103c2204441f802c83c302ec00b87890f8e1d9429687f90f3a26c496387c3272e0f4c5f886790e19076e6108007002e1fbc00e80bb016e036c408812f0316311c3c4868f066e0274b6a867900de0adc0ed40ed81da07f45c741db8d421a7c98982c1123e1a6c1c4957d063a115c0e9815883871c3c03f418b953a266c1c486db2626220434f86a10c2e2c7416a844b02ee20cc2c491c682ef20c44698036825f2a7c1c483371aca1a8409740db958a10941c48a972a4235944f08c4d1052398c2be81590582036a05bc7890f3a100c60b83d70cf21934b4a401d802e02ec3c487c70bea46843fc87670a5a335cb6a86790c82191400e87c305420b4414e843f06c6004c06c80b70316070a05dc0bb031d005633380148177289c58580170fde10942e18be701762a846238bef1cca0cdc73381590582210cabe80db83a6247c06b40bb802e2c2c2128be715ae036c41f8afb02ee2a2c19780bb2afa29ca0bbc00703b62b1a05dc1770f3202ec3a18de30b8e0b9c7d883db10d6018c0968f8e83b7005c06d8799182e194c33c864d00de08847f7823281b7036c0c741d9929a168a06dc0db1615075e0e8817d01521164229894905d60b020d1c5bb0b72063427f8937089a2e3c07640db81b630820cbc58906d1036e57880071802036c2cd8ac7034626dc545819715f5068e2cd89b71516068c57d40db9802001c5638859002e1fbc6238341136e2bc443d86a10d3e1a6c2e18afb0f7e0bfc58e844b01b604640b5814081b72c7434f86a1050e253c03c896f14b253e466d80a90f0637a204ec64d0ea5005e04e80db0222005c2858884802f036c088887f013a044434a801708e6107c0eb8292832b20fc18240db8222027406d8c210221036e1cc87b30fd202c204ec473002e02740ec87b1000e00342cd878f10de194c5d2819507b6036c0888c1d1b1a2ccc0bb95211546266c53e840d038a0adc16982dd1106237c3f5863b05ca10c48ef41d98f1e21bc5d281950ece1d941698b7f00dd0716682973e813b044404e8c46832f1b6c38a825710fe4c4c12c8467038a5cfc78c8468813b001c08880db032e166c6119037205a07643d9809d15dd07660cb811101b640b40039037002e166c611847315e62bf42b981a31aca2a8c0ebc8630cf219349cb8e7483471efc3de86a110f6095c9208b1d0865065e06d801708e604440038197034640dc6c641a3a442194c5ac81a281b7005c2398111000e036c006828d0e5e1cc41cb81cb0f6236340bb8fe31545072e3c787670eca2794a869086812716d46ff809281b7044406d8c46834748840cb86531cca332434a8f6922761a2418040db907e036a0a2c5a7132d036e06d8111028a12a462181110f761ee40d187750ee61fc45bc87d3097e06de22586d88347044400b8473250e369c1c481971842027459f4197a44219e43268cd71ce905160038111022720fc6208abe81b720fc08881b101b5005e00b818e806749dc0c686672141005e0889657022600cc23981112b962a845e188810d1e0b84326867900de2f3c3678017072d044e0198b05022604448ee8e651d0e0bfc48b84732b962a8409d8bc3151621c4437864d19ad044e0038033160a044456384730b8647747328e8705fe381c3b789b715e2572c550805311021a3c17086530aca395c0378489056e07ec2614033907e00ca04ec3951d0e39948ee825705fe10cc233973e80670ecc2398111024205142db809d272600cc3298196813b04840a285b702220ecc23981130ca602740c3819795162d5c2ea8bc3019e10a41288ad6830f100c438409d8226381c2b2809c828b11cc0a28177a7261bec33c8bce828b11cc08986790c9a4e5c438809d8226194c09080070ede027403782df272e0d8c05f8ccf15ad044e09084730226305c43b83db15e2166c0888a8b0e162b5c60e8b710d360a640318379065e07b4081820704020d62089c121000e1dbc7038113013b044404e82551516166c5788ad70b6a2c1478c90a3072a07d46ff85cc8227100c089413b86620f7489b8c7e827316dc330973a82634834097d1cf0dd5) (ReplayFast.packedGroup 6 0x1a4c41b401d803a0c14006835d000e0a0c2db859916be069c019804500a620ec0588b3b022a0d5a022c01d001a0d7400382830b6e0c142cc8b5f034e100c022810107320e14263831b00a604fc41d81f9009100ce00e8305001a001c141859908fe02ac03f84c700a600441cc80cf01621b6c21a8033060a123c058403386760ce404e836f0eea00ca04ec33b06720dbc3798205006501fe00e80ab060a00341ae8007050616dc2cc8b5f034e033c05886db02d20074006835d000e0a0c32a85b708062dd4a744053803a063a022c00d000e059200ec00d107a00341ae80530b6e0074022878f107601fc32a85d308ee25fc843851d043e0e145c895ee80ff00341ae80530b6e0074022878f06820ecc2018c1725520a240a9813f0ca608a400982190baa1d942988527014202fc28e806f0afe05b408c80d111d223ec7b64053801a20f4003800d003a011441d8ac500220e2456489a306ba21e440c8abf1b46023434886a3097a0ffc716966b0e7e043454b8a6908060c6c18f813e808b02ec04e80cf001a0d7409085b700a6007437383410ba611dc02287ef0f3209c41c295ef0d22368c6b784e320a6030430c404592360e240228ad7154230541ff807e813b033c090801d001a0d742018d7107123da405f8ddf03f2087c57d8b05235a29ca022c5b70baa174c48d809d08320cdc6f38185008a20ca04eca9915461a4422091d720a6040a029c00d06ba1954090401d801a0274008835d000e02dc00e89af15e62b0c9c08a9d0b6e19541c483371ed220cc0c285d31dfe0cf422080f1008b11840f5817e803b02dc006809d0682001c0648045001a0d742db80110ba60cf42ea891b10f2014c41f80c50882007436d80a4803b0e2424085b7153e01fc65f841903860c5400e80a307be17da062caa31bd62bf2052c5b70ba612042ea891b006a20cc19b817711fe250c052855280a70e2419e85b70ba6246c029870b0db603142278441026a0acc16a4053871216dc2e98481067a175448d8b63022e11040818a9910a2106402941039ada368c04680430206082a08bc5b7154606c456c8337209a12e2064c0b7001a02741ae80070caa0116008834106ba268c5648a9707120cdc0228f32816f003404e801106820d7400380b715e62b0c41e80c881e320bc231843a819319542db85d31ed20bd456984e10d2235b40219053002a1ada05bc00d107a02dc006809d00220d742db80c908060d0443c85d5017e377c1af81f906f6033c062c5b70ba612042ea891b006a2d8c07886e9022e049c56c84410eea03142f88714824f16dc3488d6d1b4635bc0218ba3209a0ffc068934711de1fc40ec41178b6e2d8c57e8ad508821dd43488da302f200ca078c33d0de62e34417858715fa47640218441108a0cb2067c83b0019032605b800d0caa0d7205bc00d013a21e400380b70176206400883891592268c1ae8abf0d220ef467f808d020620ec56288b1032210b205bc007001a027443c86530176206405b40bb907a003205bcc170ede100c9b68007001a0d7455f869116be293c0718ddf03f220ec400409d801a027445080b706ba001c5638aa10b6e06ea05bd3a70806061c5fb953f031207ca04ecaf1001a0d7458281210b6e246c04e83b30caa11042e188bd067a0cdc029c053237e476417f409d801a0d745828121123600d42db85c315423da419e8655080602fc2e984411bbe12040f981430c7a147c4a38943050e05dc8df91d8803b0cdc06489f90782052412040178caa1a542db89130aee00542e986350962450c22f898c801b033c05d809d001a005c00380b7159e2a4c2db86550ba611dc84390a903f21d043a1806303960f6c00e40cf802e02ec04e8c37070a00343c487ef000e02dc5678a7b0b6e19542e9833d08ee421c6bd90a903f22c0c3a08237157a098412f84e509d20c4438d81db0da102de6d3800c813b003400b800710b202dc04e80cf1992000a067d47f07662f0c5678af90b6e19541c483370baa174c419831509121b6c0c281c3160617dc41f83df044502de2cd87ef1b4e271c5678af9152616dc7b48655065e033c063808f0ba613f41f784890f8a063430e86f2813b003404e8da7000502760068b5d001a005c05d8789000e100c60b8653013a02dc56785b719ce175453080bf1bbe53a4af183d7102a0624171867c816f308404ec01701761e2460b8653080600343f7800710b202744e38acf15f216dc39286930d2e0e242e985d516c620fc24480bf1606377c1af81d703f22e343e28b1d26a2099c0e995e3074a298204ec695001900764038ba4801b02ec00e8017000e027400680b704da166c001829307ba05bc3a18bad03f2368205bc007002e02ec3c4801d013a003405b83970e862eb46f1821d024e1c042498b4d098a0ac40a6868f1aca03c205bc59b1af2204400b87ef000e2aa44cd8a97238e0dcc5f38a99107e2a7cabe8b53184200b634f86a10b1207b2006c789001a045c3a08ec90a5a5434b6a81cf025d007601680030a160074440409d802e02ec3c4815f0176005c3c4879d016e0274a5c8bf0813b4e5c1ea82a3025e21d200ec02d003a09b4197859b0a16000c05d80170fde1a3c2cc86a1013a20fc05b82930a5e0f741df845116660bc415c884f099d02de3c4879d272e43ec0a6401d805a142c00180170176))))) (q (q (q (ReplayFast.packedGroup 6 0x45e1c081158ede16343e387670eca041c39a8dd520560c1a083c7670496208c17c8326820719ec02740f1800e573a067c85f10ba06048b1818d04261a6c8678147094e1bcc520834e819b010458540c99baa1d92063c9bb267a187a051cad900ff16f435292570d5a2f54258884280bf001c2f68bc2807f001c5488997150e2a4c051825500fe1dc4698865310be00fc2128c21151659f443f868f0f620f24325801d0a5a14d40ad816307d2017c037403f9a621dc442f81811d0e1aa433180c7034a1aac01f40c79a62198c7438771058e0b0c37987fb105a20bc36e920d007e0b544a0843d1222147c50e837106ea21ec79d40a3800e2a4c5438a9114c601fc3b88d311ba21b24610407f800e2a1c549899715222a3403f881d2db6308443f8bef266e1a3c3d880a310ba217c329967d0c96056c5458e7707d1028e3d880350e161dbc2c6877b031a22cc3e082e5239e35e43e1867b00390276217813080ff2a4c385807e812b1a546e3407f800e399454884d50d2a36345e188610962210c2249042806b001c01a80ab06d601fc1cc877124220a0a01fc2ff0fa62fe48994035800e01fc0648035159a353c1ae8659007d00d6003807f019200d44d78af729162a1c5798aef07f24c9c5ab886103d20d14109809d06ba025204ec5b7013902560038af315ee21744d781a507ce24e457c8a3512262ef48ee92cf05e6445c8558580806b01fc01a859b012900d603f80c70192166c0038b0f138600d41ae80a28193001c0648acd15862a0403f8ac9134634c433686590cde0d74567916323ba0694107858a819301fc0648a87000e2bdca458af3264e480c0f480cd10762be2066d1dd12263a1c96740c98b36032403f8095812a031a064c59b000e01fc58789c3018e00d41ae80c8806b095c2db86551ed204e401a844116ae174c0a78747090233c48b3839b07ca23fc4a18170819320fc03540c7800e2a44a478a8c8147001c6118be1162e2c049a3887f190221f436d81ad0af2065a03fc00700fe00c40c7406b800e2c5c73289c328de01ac56e407f8b36001c03f8acd1502268c5638011111e2b3a03fc007018e01fcb818af680ff001c03f809386ba004421c407f818e01fc04a800713862c5c58093131cca07140c5407f818e024c8b1883f188601fc41f8c43105e028a04ad163012a59dc03fc07f014502564178831012901fe41686df00fd024e0649677107e001c58b946f01262b7203fc6dd012e01fa064c32f018f001c1c68a91132e2a1c54992110cd2244c3be886116b20fdc68d884d205e2a0a04ac2571066458c9938094818b16fc2e080c180ba063449a836f09162e8205dc011161102de0ad8e770f39029636d8bb9172a2132051c25722c64c9cab9818d089a20cc04ac3350bee09ec37a408f97aa0252039c3c90a6a1c32038c0071611018e52584fb1531014e24185d8809f171c00e40498ca6192a022ca551ada2b4a00ec80b0c9605840094015951a49f457e400d95b21a945648123023a3dc467082f70af606a4421400b8b6e39e2003c00d00161e14005800d06ba001c141801d03ca195400a804905260f740224049802a00341ae800700160a0c32a804f008b00341ae800700160a0c2db8049003a07942e9804500c5013e024800d003a079400580150f1e1b1c1f783b306ba001c14185b7065e166c32a8e05073211fc37388590ba6175423b8349009e02c40298357090611e40d282170f4a181448e86e3047a07bc14b807310ae323a029c0490f1e1c0400e800d06ba001c3a4841d076e220c2ab89f524be19f200ac18f0017002c00a800d06ba16dc02487390ca635c41ed8799003a079403181f91fe10056006800b00220482005c01d001a07942cd835d011e16dc32a85d308ee0cf47d481c500e259dc06780490dce21e4005908703f20d2c1f7801500a6195422083ef1ed2031c19e8b53086210cc6b786d91c4e112420740538caa11042db85d31ed2031c7d480a3130e014c86b81a4802b003400e81e500e2166c024835d011e16dc32a85d308ee1b9c06796770016421c0fc834b07de0f6c63f878f1ed2031c19e81c510f22bf45518b5325520054713881f0ad2054c009401583b6005436986d10ae212fa005c5b70caa174c7b480c7067a0714582844115f6002c419408f819e001c562801d001a07942cd807106ba2d4c047834d062e387402186910d4635b482681c8811f0124003800d06ba00740f280cf0b3601c4b3b8ac516a62b1c56483db07de424c32981ab0d223872038c01d03320032029c8f505fe041c593404f80920074006878f0fb201c48434049809200343c280490156033c006835d000e00740f2839901620a0c32a859b050616dc1978e05026a1b6c23f808f10965ce45ab85d307ba1d742fb84fd122a08f4973400b8dc21b8c1ce800b10ae24d486b88030919012600e800d000e014c008859b03ca0d740a2883b009216dc027953d15e62bbc32a833d08822d4c5ab82d5013b205c20a8832809f01242db809c80932b0c4588ac515920cbc0248055106603342de804e8147195422085d30d22368c8eb9053002a111a04eccfd105e00d4132915f0dba01fe3028129069d014e006835d024200740f2832f15e216dc41986df0dba00d413286051ed1012610483ef00c5011623b8268803b003441e801c8067) (ReplayFast.packedGroup 6 0x824100402d819207dc3f780210dce0324016807d01b6070c0c542038062063a016c0c9005a07de06781bf18da2a4a016c7ef00420324373807d01b603fc3f7812704aa00b2093cc41018100b6989814302a617bc0e18881065e0dc40168e2a81b7008437387ef0cd248445e6891310c22d64165922d15124ca498982c1113623a42a7934f0ba617640e9940680fb2a0409d89a3158a01f45978e6b116a0fcc9898e650cda0b0444d88e914120b240e98d3a8193008406d826d000602c40648cd1098d03260fb82930342053c38c818f0e861e1c85486d50942032206dc0210fde036c09380cf15260fcc430866f0cda033c5978a7b138e1b9c101889a82af053c0ab412781b60e5c0938021029e055c0388145828a223c545415780321ec43e6887d10fe1a3c34a8417003a051c05b92a2824f00d4b3e8b2910c1045e33d806e81b706840a780210e86036c549814301be055c8548a8a81bf050c53e967d00765a6a06dc021029e1d0c06d80cf01fe22d49898e6500f2247408b820b00e21e1c06f40db80421b9c3f780db138e0cbc1f991f307f631b442f82c90cda226a06dc021029e049c06d8157841e128424c80c901be1dbc3d48e2f0411037e10784a1093203243a1971f064a01bc6d3820881931d0c3c380c9098a378c517815701be235206dc74318421a3c34a80db0f52056c33d864a81b7378c36a870903f2087406d420f8e86127c30790cb04621ea44e4904500de286c13c838a841742a4038420982b619ec09642018e021c143b787a903f238bc33d820081b7058c06d82078cf619dc03740db8bd61e9c05f85c701b60d4a100c5eb017e2f12010c01301560084100839906ba4e3c0a6420180261e14010c013015600840a6826d16620e62010c013004207ee18280030a162f9a010c83f004104963e389b10eca03246ea81248043004c05580b10042063c1368003029a11fc0fd868f0d2a02dcb08864a83f7399445a8beb05fe458c97487d483ef00040a64007800e1d6a069c00701a507be00383b483db001c31541eb800e456a018c007006107a6003845483cf001c26c41e1800e0d5203ec00700f9076e003859c83b3001c12e41d7800e08e20e5c0070c01072600389c0838b001c1e741c3800e17b2084c007021107060039574837f001c4dc41bb800e18920d6c0072ed506ae00393248353001c6a74199800e0f2a0cbc0072b21064600384128317001c2864187800e51ba0c2c00725f505fe00384dc82f3001cb304171800e531a0b7c0072aa105a60038d3c82cb001cae6415f800e3aca0a9c0071385053e0038380829b001c1b54143800e2a4209fc00714bd04ee0038acc8273001c58740ff800e2c02067c007162d03160038aba8183001c56e40af800e1a32052c0070f5d024e0038af6811b001c53c4035800e2a9a010c00704da1fdc1b540158efa2762009c00700262bdc01a8af3004200541ae80cd135e2a1c9018c1b049224040008659107a167402bc08d189e3c9c613403580260054008802128b254f401a835d1ea22b4a01ac83d002b001c0098af729a62be409c8a868027001c010801306ba005458086591a622bf4008802e802b001c00981e506ba008401a85c90db6015c6118015161e5ce402a883d0b3a010c6d185bd0d2212f44198191066a3f2406040158042015c611801303ca0d7460d86db244600049748213042e247400a88310a0a080411e8e2706e207bc17b829680af001c0498013800e008401a85c9002604446e58c2300ae2c0457e92e90002458c73587711a624e3c8ee915b0ca62bec052804f28d2167425880cf028620b406240a585ca2e544704057800e00840098c231b96044436d8bb91cca1d5c8b18e6b1099004e010801315122c0c003813f1601004e0038021006a17246118057162e2a4c0008e6b25d231b45858aa90ca6196405b80050c9614d429980a50b8e004c0df81c118ba1c4a052c007162e000455483f305520f6420b8b3680af001c36d80571522488c02cce652d9e1c8a02bc00726c21b6c5dc87ef014a399417f8057015e2b7409d85bf0b8203fc1ce4057a6c21b6c5dc8e650582247c17f895100ae01641f881d1236e1e0c68540afa6c21b6c5dc8e6505fe23ac2e480af07de08249bd89a922d20cd486e9350815f4d8436d8bb91cca0bfc0d292bf19b617bc36d8bb919fa20c4212887f015e274a0a4ce67047e14a20a3c6770f160d6a052c6db24460cbc1fd80a482872f54892413b8db620cc8af8335000e2c5c4e18add04b62f542424015802a1dc45be40bb800e02ea015d361240e1b6c911813b005610a499b885501ad04ee36d8bb926c21c8c03c83f7124a49bc430412f825e0fb44ce412fa0da1b6c5dc884d085e266207fc0070db6270c1998201137a09941a58b8d0dea05f407f403f86122f6c0c64021907600fc0978020822f001c55395cd027503363bb866310b900fe003803f025e2c5c5888117157a39ac0668007162e2be48b189c714f6081c904898b0426051c7d04117825e2c4427080cd000e04bc4e38af916222c5c01f80350b9229ec10391631cd648241098933022e382a09fc3f302732ca463641318bea12ea097c03f024604a60a2888e819303244104127902205141394123907e03c2090c007154e573419883dd166635948478c1d05da213c48f91ff0639)) (q (ReplayFast.packedGroup 6 0x43e0078051029200040a19635001e014440881570dda01044738be7021d055eb1a814f001e045498641498b1a45c20a1c83f001d04be9088a4e821f2b7c569885120da398c9749109085e473c0d28608821712f4242810f053d0156622817a801f042c007805502ae04fa085c00f06ba015441e810a823f2f74000410b8cb206642558ce6817706c456c8d4d14b50156007835d017603fc02a810b018a36540a1410b80021d540b74055817603fc0a4813902a6003c1ae8093021603140e48da900a9042e01a835d023e042c09d411f80021bb40b7410b8b6e078205dc0010292003c1ae810b02f2047c0a881e702b22cac1c9876f025e172c96287010aaa02ea0acc00106ba034c2658fc0823f05240bc810b001e0d7402d8159072657dc32c8bb5019a20f462295ef0956309c0ce811f20721b8420a405b8002039c02d418b937605ee35e8ac882f30524007817506b9042e0008149001e0d740ba821f13120e4c3b7870708ee269408541758cb2413a0b2c8a302ca05d49c78afc82eb36540ed4165a71e2ada0a4c00f002205240384159801e079c1ae4149801e0044097c00f06ba1964a9c410b82f2434454b40e1a802000206fc6bd149d00e6008858d0eb1003e00780ff019e059406f8001001e00e40b78c3700e1003e00780e1020b271c55486151621038600781bb001e204401c86e7177a2a8c4dd8104801f04bc0078aa9037e2f5a007c039025e053c1c98c470ede1ec4085810d01c219a44308ded001e1d9a086cc3b0001042e01c812f029e311c3d883930ede1d0408580e10cd221840838dec8217000408580390dce30dc08688e71542107c082412f800200e40978b031552204419b8bff2afa29844c48a7a825f042c408814f00721b9c43f87b100322a844db81048217025454f40f78276005c0674077960a01dc56340e1958a221cb494099800201bc05785cb039e192c27b8507013102eea8682ef094501e6000849f21960df407b8d5d130100e601c8079006a033c0c38d6480f301e405d8aa8818f0cfc1b740bb95f22c0c36d8bd7257e0f8c4e38bb501c101e605d8aef2ba62ef4ae989af153a01e40639532820b2ef45eb8079018f4c3497c8551113502ee05d89b3153e58241f1845310be01e400a850108a102561f1803b17ad01e620f9336807300e4408807915f22a741f1928d184101e601c881100f202545818acf15521b6c1f1833711964cdc4da9223077e0f040858efe812b00e44088079018e04144d980951589041601c80bb818e308c05d40c790222a7c4cd80c720fe2d1499b920b0e4500e62f78038812b0f8c5eb93370ce241b46b28b33183a27ac22840798bde00e40978c2300f2041454f8aa914ca2a748a1907f1cca02544264079984601e40a48b0303e229ec69786db066e4ba4884907f1a022d840d2857b0d4d0526611814915de3a545374149a0da02ec2c892e92212398c19b91cf0d3e22aa03ccc23153e2aa45328a9d00b341fc02c403982a603fc01a80cf0126059436d833726262f0c43f8bef1cc628647b1807904de0564496891d1202118401c82bb0de904be12a80c707c62ed400083e310222f5c32993f5261a15440ba4105820a332457c410598462ed41f583ed020a2c0c08886db066e1fbc97481491066084c10b850512f2137a082c12f0d2a164207bc677228d03c633b85c70ea5011e37c82c1008d031e0f58a9f13362aa454e87ef005502ee83680ba811f0d0400040139d0e023a000c00103ca2a4c06387e0800300040638013024e20ec06740c7907e004a000c17b0002031c1f9859b178e3074104400180020442063c8790b36000406340eb9d0e07da009c01301e20d740a68c3101ed004e2cd80f101ee0d74009820f02a603fc09d85b7065e2d4c10e80c10d46075407582d48027166c00980f101ee0d74000820f02a603fc09c832f043a030403885bd03160a1408280c5055a023210ec83d01e1083e07880f702f70fcc5da835c8253198c332818d0c6e5a0a077c0ef169605ec0d240f180020444078814d08fe18a413640f18002044410781290002070c078420f80022a2440e8bbd15190826743820884172b6427d8a5a80eb256c03a40538ce2014a104d2031cd608068ee82ff221606920fbc6a9019a22aa082c237026e20cc3da810506e9062e34e8f5082af0d740a2cd6d028720f40604123907a0442090c23d1c4e0dd407c885681e303fc06fcbbd0271032633b84a10a5a157c2b340018b36000205dd1091cc61c8a010cafb136e2b5c55a813d14e5000601080bb000100863f780210dce00041ae8011071a03244db8ad70cb21a442de8e2f1b8e28ac31a85451135032641e8000805b03040e1811c80030004001826d08fe0534285861e8003000401680cf18622a4a016cda7000300040fb802d01be048a03ec7c7020d00060008021005a1cac064812301be2a4ca7e83f323e601f40c540df804200b400080c90289000600081f7000200b406f80f1107e00b206fc83f02522a0468d8a828003008401684d1098a037c0678a9300820fcc42f876f1b0a00041048aa881bf008401684d1098a19ec12a87ef01be050c090815b18aa192a06fc021005a1344262867b00a220fc06f815706a1037e06f80011f49062e0fc8b8a81b7196434a887d0962244c1a140c9823627947e6407d8e56) (q (ReplayFast.packedGroup 6 0x53c007865910c20f6c92d95e307a206e440a944b05f9008e01a87ef00d2008c02c815f181d008e08c8af914f6179401140698002003c02180e700d24fd428190e90792001434780b72dbd01a600086530cf619dc017806f016e17ca021c0350fde046400784e1018e271c57c8a7b0bca4ba4011811300d2196456f872523260a2c2de80430c6a15ac0ef4023a5d2271c0df8acf0212464c4309329002a0634463894b00461bbc0fe844d0ba5031e6d380c6820f0fdc39140698002039c86093f30ca6126c01792b303da52d40348189127e0892063c14f006a003c0898059022a1cd40ab80c680b301640af810680b3308c5348ac300b22b12089c00101ce186c88e85e90cf619dc248806f296a08540b185f2806b044c067805f0069044e0008035074a1fbc08c81130cb2218402483db22ee2b3a089c113006a05bc32c814f0fde04640078e2f036201243b7816d824a05b20b7c001074a45dc0acc3db1769044e00080350fde046437681130287271c35e8ace82271fbc32c8119022601262db8142806b00d4049808f019e054c08c800f076601240628e650712070c4408be710fe2fbc0c3816b00c604ec8a081410aa24be4335857516510126000808f019e003c08c86ed02760e240e18c211cca2f9c43f8bef0d1e05ac0388141016e012201ac11902b205bc0ba8acf1616466c02083f7006905d60d8815f801e05540aec001016e05720aac00f016e05541eb8fb107a6105c5f8844310fe066c0de87b102bd05be00083a5001e45dc1ed92b3028e163442f416d98462b0c55588b1158a5b6c9748b891cca4d8442686f91b8d055e000800f016e057400780b702ae0f5c7d883d317e2110c0cd81bd0ec6057e29a8761020a1f0a0acc0010dda06c4000800f016e05640aec2ab127e4acc3c587fe82b3000400780b70dda0e940aa8fb107a62fc422181b3033606f429a84b682270004376825513462b0c1c4802b02262b120abc001001e4acc2d5800f016e1e2c2968821297a066a0aac001001e0f6c95988612a261e2c329835a81bb03744dd41498c4e00020a1c5d300521af2099d38f06b904b6000885f26821bca094c3a103ad043e000855d0ab6140a083c669005d04165078000801f0e2400740e58742295205ec39f011901de3b28767020e14b429981332809018e0ae800080770e3c09f4035811e308c5818af9037e0a9c56786db244626d42ec957303b9004e3a08e1e801f003c41d8013019e00d4007883f189a0302009c00f1076003c01d80130222204405e8c471cca2f9c41f87d3157e269c00f401380c6004c007807722e200040318013001e1cac0bc876f03fe027e0a78a450fad02560008731043e2e4c4e7403b812a00ec4088bc30209025601d8e2f0002003c03184d10e5605e4009876f03fe053c3eb403b807602548b8403b812a2c2c550953910b600ea04ac001013e018c4088105012a1dbc8c880e90cf617ac37f91a6812b00040078063002607fc0bd85f50136126441f887f1842135c3d8868f0ece024439486fd099a025416981ab0c95027e000800f00c6004c395817900ee134403780e90cf617ac24c812d04324c549988f06813b082c588409b8002073c4c081170bd501de39581790f8e046c7e690a9013e026c41f8c510e51018e03b835d00c60ca203bc0630b1a02745508085022201dc1bb8d64818f065c42e409d8fde018c5508b0b00ef0274007406380c605d403b40638286004403b801300c6271c5548af9157a2b7c5eb83e3261a16f43be8315018e1b7423d84af219e18b423640c78cca198c0c680c70251018e008807702861fbc408800f0e1604740318a9881bb2eec04240bd801e1c2c588806315450276385806280ef0d7403b809d0ede003c41f862104fa1114b1a409d80ee004c8278653001e20fc31081c906ba05ec000811128f6140c3d8815f0949025600087f90eca14b43b3809500de064415080b906c502563fc815529d60ac203bc077001e0d7441f815680ef003c1ae80130e6e01dc41f814880ef00043e380771cee1e34074867b0bd64974b56846f013e285a03bc001107e1f1c3b287670ff2448c1228a170102091c4cf809e80c70cdc04e4013801e20ec007806300a2043c0a1809516163114a9c8ac70ce6004c6b28ad7292a1ab43578076812b003c0318051012a050c005815910ba1dbc290847702dd0256000800f00c61cbc2e58051107e204462280950ede0e4a04ac001001e018c39785210e061274249821900de0374158816d017a4094009c00f00c601440878aa900262a8a031c06306ba043c0ba4063821e06ec08780630c421dc404a40638726000408780e50286018c073861b2022413a031c811021e060cb8e811d134e018a072c001001e043c072883f033218848278653223a0ec41d4971d0ee2308442f868f07b60f2432584cd06be14b4ac980b883330004007883f021e1bb41d4971d2c6a06649864013952e2a64a499319002502560878aa3021e025458841c9872606163b881848147028c58841bb9bda537a022ce2f0ee201120d8d511005d018e3088062833333943b8961c82f701b433b877e801b003458841799c2a00020b7c5d32e0d04b6158812c82b3197c5678a97168e2afa087c00f1076003c39a810f028605261c9876f2c6a20440a7800f285e1f1c411830f1de9) (ReplayFast.packedGroup 6 0x34e005801302720c6c1c480d3107a0122073c9d526b2151c06840d386ba033c0e18c210d9a115a00dc00b011602340098389012604e40a987730eea03440e18421084620ec07f86db046e034c6808c0501821ed425e801b1d59034e36d81cb1a010346005801302720c6c0a9800f07663e248f4815680ab0154029408b80a6002c02a8067011602b641d80fe8117014c00580c10b7a004c049813902a61b6c09a826b1066031419c833b03c204ec34284850cfd019e029883d00ab002c024405380160d740678c21030e004c005813906ba033c0e18bbd107e03fa026c1e3004d00965798afd0efa2132010c6ab01d5002e0298e2f004a014c026800b0cb20084009811900aa311443087770ef202b401a883b0221014e029885d00ce014c010883f00260d74088802510c20b2c6228e8712260fdc1004067804220fc009835d022200945648d1b15b1014e009835d022200940268c412cc5013641f8020805b0614a454025804a38bc0098025004220ec0888bc31b1a352c3f8933c804b039c0078025007217ac01684a10dfe05d201cc6770cf605d4063806e805b039c2f385eb0412126409281e702561b02012c013004a003c089835d01ce008441f802d02c2008c42f885d07b6194c10785eb2bc643a40dc808b079100b60cc8207056900960108013001e01ac0f6804d07b6050c016886102e2194c32c80230a5a058400240238ede04c40b84021802604640108023004a196400580391c5e015462288610eee1de40298067015b04642ea817d00ba084c4a388ed0c720342033cabf158a17c409b405394d229c40d78a6a8073014c0118038804b0d7401081a080470084011802500a6004c02d815101ce196471788610ede0f6c36a81e70436004c717865910c20b2c56c89a715aa019c06685f080a7004c010802501ba004c00783b30cb2076c7178c2700ae218434885bd02e6240416586350a8a0922012c35d0341008e07380210026003c0f5802d02f607840d580770ede05c40a18165021e14b433b80ad092a1afa010c0130246369c009835d0222595c007802100a6093c0cb801306ba044401285ef18421a3c039865301a6399434f802281a7004c034cac91b562b12029c025004200e6007806b020202240ff81e507b6060c42f88610ede1c1ca8684972a224adc06c40258042004c0f580e700b6034c86081510cf6194c42e876f039d00860108039107a19640098119022206a434a8f691102371c0c589131c5e0094213877903ed00e601080130bde0d7408881a90cd2244c5ac802382320e24212887f02d60502010c013001e039c03190c12476008c2b0876f02e2050c0ba883d2bc60a6a009c013002201c4009801106ba1fbc08c80530042311435e8ac68043004c41d803900b6004c008806900a60082047c08f0f2500062bf800081a7034c00042119caa0002107d25b0001082e61b800082d7023c0b5410182020002026c04d000108265ce800083ff1d5400041f1963600020f6c323000107ae4c4800083d3163c00041e7a62a00020f2cc7300010786376800083bb0d8400041d5939e0002040c0810001036606c800081ab023c06a41cf8a1e00020e4c1ff000106eeb0b800083670af40004027811e009a0d5cc13000106662f98000832f38a4000419184c600020c4c5030001060e608800082f753a40004175a96a00020b7c4cd000105b6671800082d34c3c0004157811e15d20a1d2b3000104968bb800082134ad40004107a2ca0002074c0e90001039e073800081ef0d8c00040e386be0002068c08f01a103862008000818f0884000409f84320002044c21f000101de108800080d70e940004053907a004a01cc013002201c401c8012805b1d7c00040238002039c6ad90c08027004c3f7802300a601ac07f80cf107e00b2035c00101ee016c06981e880a7003c0118069002602240a780cf038601c443f87b100ed004e007802300d2004c029872b02f2027c3b78e2f0111014e000801300a62af4011806914f6271c3f78119160604f456f806b0d7a034c567406b80a6271c5818013157a003c011806914f604f456f814f011201ac0df886107b62c2c05ec14f016e473403b829b0b8e1d8c0cd40539b4e0004009800f004601a4029872b1c2a027c044c0010f0e1ea4200815b01c64c5473740538342023c0118069071217bc00986e70fde04640a7806b084a2fbc43f87b101122b1c53989b7156a4ca49088e652616226c0b5805281131e1c03b406b8002003c03480e727e64fd4359867b0f5101a600083a501c1017e0008787239a172c59040359aea2afa009c023001e016c3f781190026050c011800f1b4e004e000814f0eaa00d43c3815d016e004c03b80d9132228ba01ac0010e822d3470a92b300de056c07193150c0d008e047802300be04ec0498035017a033c0a98119001e0ecc73281c317ce2fbc43f806b02d6050441f866b1652199c0b48b1d0ae9017e000802300be039c067800f03862f0c5f3887f01821ec49f993f521d219ec33b8071170e1f0c959842a80bf003c08980230093017c0674043958a1aac083403f8cbe198c4d18a6915862b1483f96bb007d008e3f78119001e053c021802300d2196471780490ede16340b68ace80d3008c021814f001e01a432c885d005e1dbc0924069800200d402180890046)))) (q (q (ReplayFast.packedGroup 6 0xcc1d8802310ba194c0058043001e002c325801d07925a044d8852d02d20292011c0290016009400483b10026003c3b7802313620584016886107b606e473d893f054601cc071819b03261eb2014c00b0012009401494df005e06040198af10b1a083412a8ac70ce20eac04785d1006a298456f8b111c1e07d41fa85cc806b002c106803e8053002c01280090066037401a8029013a009c42f8bdb07ea00845674035801e004c01a80250012002c019804110ba194c03980438d1e0444b318869025d01060078013006a0094004802302c200b443083db1cf60f4c039819b037a14b429a8105015d00d603b82c4801300d40048013107e0094009870b001601140514009801e004c01280050012217c1ed800f00160ec40b795e3102a0a6c3b6852d03650026009800b001e09540128005107e044406e885d10be194c1ed84a9001213840c4830b03b206d473d80828013217c1fa885d03024ba42e48213011e3f7400440058ede008c4d88161000a19dc33d8143057e01ba002c01d000a2fc429681ba807f163442f802f0302021433883f50426241c2128af100162744aeb4025804a00d66018012804b1fbc0058025006a3b9c4738055006a004c012800f02ba053c08a885d02aa06fa01ac013004a010401f8027107e00d201fc01302be0102012c00f00261f1cab0800b004a0ec4026800b0762003c3b292c703d20894040852b0211009600d80130fde1c2c06d80408037003c00d8024806720fc0094029804e182a009c00b002600a41ae883d008a02ea009c0290022004a014c029002751642c6801300162bc41d8812c805300a4009800b1dce308c00581d70222074c7328a0917f600ac9898e8715f900ae0cf8046805300a4019802b0016009c5278acf09f62afa015c01300163b9c6118029006600ac5678a7b15f22c0c5308adf037e462466793290db60934b828cdb00ca120405384ec806700a40098c23006600fc42e88610596009c5678043158500fe01f886c80ab002c32c802700aa037a019c0130016308c2f780290fde00ac5678a7b15f22c0c53081bf23261b6c67381d319b64ca40d186d916c615bc0ef402b8052004c02c40298fde003c0098029004a00ac019404d8f1606ca015c00b1846003c32c885d10c210241ed841115f21b6c1e14025828e02dc0a1802507ad00a600780150cb2004c007885d10c21dbc1ed92a703720096af1816e802b051c05b81431f620f5c02782a3022d004e009801506ba00942c68834804b00541ae8025004f16dc32f800f076621842e983f707ea00a405a885d0a9e0174124894712023db422f8074804b004c00a801106ba095400589a3149e2b243058ac311622b141d080cd1a621bcc3329223034a009c0f18120802b004c12a80150b1a516401587ef158e2bc4a6f802510b900ae00a94590b1a004c12a885d1846217c578802b004b06041d5809724461bcc0268832802b005461180130352484400581d703524c6c6108425005a4ca4350869f10fe074c51c8024802b004c12a87ef002a308c015865f0b6e232c42e82cb0d7a02d486893290186153c44d80cb06724712015c00b149e2b3c561802b158901566fb8ace802b1fbc007801304aa002c05b815d184608340aa8acf15f22c0c53081bf23261b6cab9932910c2074c109821707b605dc49283d316a6105c06b400990ba217c0c085c90016488c04786f300ce084c013830b12660024270848a8027004c00a87590341004e41e801300aa2bc4a61811080ab005442e865910be0f6c329800f009e3ec415488150eda08443238072802700540098e2f00a9019e42e865301650156a2c85ef002a172412a885d18462bc442f81810de6488c95f8027049240cc0f18832802700540078e2f0025005600580150eee1de43b88a55135e2bbc02a8ad300ce0d742de80fb0d46039411a80fd0e2212f43a5833906761f2c24283130399019e3b88aef0fde28d202ac0150ee22bbc3f7883d1b564c6a00ac58d002a0d7400889bb15fa2bcc3bd86db107a067456c402b874200aa00ac01500a7002c106403395aa01fc58140159846014c00a8da7160500562e4800b1b4e2be4530877d0ef61b6c32c886107ee005410988ed1296074c67380d501521b642a6803280a7163412a800b00362bf4579931b025226ec015401b801e002c0c88147016e050c03783d301d219ecb6540138322051c05b814300de3ec4081400b8016014c03380c11aea033c056806700160304029805500360e24009813902a6046446e806b011a06b409e8ce90f6a0344062406b8016006c035808b020e01c202ac00b00aa02b4005806701821dbc045808d00a6006c1c480130272054c08c813d026e03143db87b519d2034602d804b0276231434282c08117006c005800f00d602240ff81eb03ca1c1c0c1813b08ee543424b8561017e03642eb82430b6e1cb40e0401b80160e2400981390126022c046801b035a37442b880d3018203ac43c835d01ce0404085813b0cba1a140688205044d042e009800b0272022c04683890126006c0d68dd10ae20c6c06980c101d60d742de80e702023e241ed8457041e07e437b90030549040643c842108462112073c00b00260e24045808d003604e46e881ad0ae2034c060809302a608dc5c680e71d5a30140fe84230676042a075cc41019d) (q (ReplayFast.packedGroup 5 0x65c0f781f902920772004c053001a2c2c004800d17e9004e005800f0e56005c26881790762050c03780e901c500360028009001a0064088400d800a002441f870b001e007c0098021001a046c395820b0f8e0244854805f09e61ca2010c00b11ce2f6c0104013800a002400f883f0016239c5ed8013013a008698c8020803f20fc00c801f0016239cb938e8726324774732802b03a2080200fc00f0016007c1d88027004a03840748000804b46440ea806f0e3a032200fc0950ede072200cc72b04161e1c0a7807c8013002400c8b0a80130024b2b8019801204440d08da700120014005800f00523084347801911ce00cc0128417177a007c5f78e8714ae00b417f40338a5a1e443f992b70336148c0b1401980162bf452d89bb003100a603480050016003c01482a90066050c00092a701d24642019c7910ffd00be534800b149e518c6808e270e361b841cd80f50e2100a6007804f0ca621743b78005001601e407880392572026a012c14307a60f440ad969480130684004800500520092016c00b038e108c1c3845307b602fc00040298016003c01488cb07b610dc00040298f0e473410580b7017a013c2e3819b0aae050a004c009004b0094585402780da031c084402595f6002c4738a5900334c4c45a81d31cca2824015401781121d0c086879b0f5203a40ba4009834200143c3820b0016003c1d988e700122b145678a4f14d24c4c1d89463084a05b49c28c21238e018443f933726162d14347803d105e0cec3d880f301f2580c1f4826f05aa0bfc38f8901006e0694555814b08b614fc4b081050131002600287870416002c0078d93002a093c0cb801302b20022009c14f1b920062004c55903f2052407b40058016002409f80050276004c1ae883d1ed219541d780c0802700240388009019e001409d800b027e004c09c83a102a607140e18e8723ba399417f887f08ae0c643fa81b680271fbc0078009000a04ec005813f0742033c0e280171cca02dc00980ff004a105c1e9814301c214b440d402590fe312c37540138012033c002813b001604fc0e28bfb1cca0e8404981530db64d8409382c1050e0bfc2f7891f127a004c04680ed08ce165478c818d26a22752009c2550386035a002c025107600240388009019e009400981390126002c09f8153001e20fc0e180c10fca03f419c833b10fe04746ff882f106217f43e98005073a117437840258012004c012801b80360d72012c0ff004704e4067801d83862ef200dc00b028a04fa009c00900e20024008804900350026004883b0025002600481b1004a002400e802715864e3c564401d8052002c0098009004a) (ReplayFast.packedGroup 4 0xf6c0028001017e02d4563400f801a003c004835d000a002c008820d0026000405f968107a6105c4fa8569107a311405a8ac5149e2b244028bdb005a03347ea823f1155004e004801100160834002800d06ba003c1ed81431196218442f853f0f222b144d18a4f159219943bc821301de00bc044811f0e0e2aaca868497005a1c5c95b80a0801b002400c800b002e0034009835c802f003c0028017003e003400e401f801e0014004800b0762009c1ae800102de03a404f801f03e60c8405c401f86ba0f441e982af0172021c0b3401d800a003c1ed814310c212845a68653031100660048011107a0d740058013817600241ae800b041a03345ed931911ce09244808013031a0014016865903a6110451d40138016003c1d98a510cb2015a006c83d00130024005813f001a04ec009883f0182061c66f4013801203fc011800b001204fc006813b007603fc0678153000a003c0e19313184200b443f8bef05aa0bfc03887b1050a082c1f492c7011a4e14abe8b45007a20bc19d803701e6580c3c0845b146d003600480cf001604fc0a98005001a0144062803b0026070c09c8e8717de00b416a883f018203f43f29151006d003600480cf01fe003400e8138801b0024002800b001e005c1d8807101fe003c00b808d046e002c142824f1b26))) (q (ReplayFast.packedGroup 3 0xd72001c0030002001c00840038026000400780b100060d746ac8d6d1b2a069c02d83568007003400084c7070a02c4001850b0f662da2009c001001e1dbc08f8357016200443ed835c8023000400680b10006142c5de400f801a002c002800102fe04cc0554007800e0d72006c00b00020e62005c0010f0a0004001800b18820652005c0010f0a000400183650002000c6d380010016080c0008015031d002e000800b006200340008293000201ea006c00d000200140d38bff0525003600082930006107c0318470801700040c74009800211fa002c14d0003002441d800100360022000c00906ba0034007800b0fa2) (q (ReplayFast.packedGroup 2 0xc141801125be0d72003c00b001a00040588007001e1dbc00984c7070a054418d8237063e1c0a003c001000a13840018283000e00441ae865f10ba0004008883d098e0e140008009001a00143bb8779060a0d7405885991ada371c10988c9009633a2003c0050002003c00182830e9207c423b80112622) (ReplayFast.packedGroup 0 0x620ec00081fb107e000e0008005000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471393 : (runProg 6 (evenMask 217) (s2471393,get4 s2471393 0) p2471393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h48 h52 h53 h58 h59 h61 h64 h91 h96 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471393 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z854,Z3974,Z854,Z854⟩,Z1513,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 Z308 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z4052,Z995,Z995⟩,Z1701,Z2372⟩,⟨⟨Z487,Z3446,Z487,Z487⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1836,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1378 27),(R u71 Z1991 71),(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z35,Z2906,Z35,Z35⟩,⟨Z889,Z3994,Z889,Z889⟩,(R u32 (R u27 Z1539 27) 32),(R Z2270 u112 112)⟩,⟨⟨Z368,Z3292,Z368,Z368⟩,⟨Z1037,(R Z4085 u53 53),Z1037,Z1037⟩,Z1736,(R u48 Z2392 48)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3546,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1193,(R (R Z1876 u5 5) u53 53),Z2630⟩,⟨⟨(R u7 Z695 7),Z3916,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1394 32),(R u48 Z2028 48),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 (R Z3050 u91 91) 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z4012,Z921,Z921⟩,(R (R Z1583 u91 91) u96 96),Z2304⟩,⟨⟨Z424,Z3327,Z424,Z424⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1768,(R Z2429 u112 112)⟩,⟨⟨Z579,Z3663,Z579,Z579⟩,Z1269,(R u6 Z1909 6),Z2685⟩,⟨⟨(R u71 Z732 71),Z3934,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2080 57),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4031,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1649 1),Z2336⟩,⟨⟨Z457,Z3385,Z457,Z457⟩,⟨(R u70 Z1103 70),Z4133,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1799,(R u57 Z2502 57)⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1949 70),Z2736⟩,⟨⟨(R u1 Z798 1),Z3956,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1484 32),Z2161,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2892,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3978,Z863,Z863⟩,Z1525,(R u123 Z2215 123)⟩,⟨⟨(R u71 Z312 71),(R u123 Z3242 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z4057,Z1000,Z1000⟩,Z1710,(R Z2378 u112 112)⟩,⟨⟨Z501,Z3495,Z501,Z501⟩,⟨(R u71 Z1155 71),(R Z4160 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1840,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 (R u27 Z1382 27) 32),(R u71 Z1999 71),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2910,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3998,Z896,Z896⟩,(R u32 Z1544 32),(R Z2275 u112 112)⟩,⟨⟨(R u1 Z377 1),(R (R Z3313 u96 96) u112 112),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1045,Z4089,Z1045,Z1045⟩,Z1744,Z2396⟩,⟨⟨Z562,Z3602,Z562,Z562⟩,(R Z1213 u96 96),Z1883,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z703 7),Z3920,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,Z2043,Z2801⟩⟩,⟨⟨⟨Z162,(R u123 Z3085 123),Z162,Z162⟩,⟨Z937,Z4016,Z937,Z937⟩,(R u32 Z1590 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z433,Z3353,Z433,Z433⟩,⟨(R u6 Z1076 6),Z4119,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1774,(R u48 Z2437 48)⟩,⟨⟨Z599,Z3689,Z599,Z599⟩,Z1286,(R u6 Z1920 6),Z2689⟩,⟨⟨(R u48 Z746 48),Z3938,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1456,Z2117,Z2834⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3199,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z4037,Z980,Z980⟩,(R u1 Z1656 1),(R u48 Z2341 48)⟩,⟨⟨Z466,Z3412,Z466,Z466⟩,⟨(R u7 Z1116 7),Z4137,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1812,Z2547⟩,⟨⟨(R Z630 u69 69),Z3810,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1333 27),Z1958,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3960,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1488,(R (R Z2167 u105 105) u122 122),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2898,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3982,Z873,Z873⟩,(R Z1530 u96 96),Z2252⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3246,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z4061,Z1004,Z1004⟩,Z1721,(R u48 Z2383 48)⟩,⟨⟨(R Z521 u91 91),Z3501,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u32 Z1168 32),Z4164,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1846,Z2610⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1386 32),(R u71 Z2004 71),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z4004,Z902,Z902⟩,Z1549,Z2283⟩,⟨⟨(R u1 Z385 1),Z3317,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),Z4106,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1749,Z2408⟩,⟨⟨Z569,Z3633,Z569,Z569⟩,(R u57 Z1223 57),Z1890,Z2677⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1426 u91 91) u96 96),(R Z2062 u112 112),Z2806⟩⟩,⟨⟨⟨Z188,Z3095,Z188,Z188⟩,⟨(R Z949 u91 91),Z4022,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z442,Z3372,Z442,Z442⟩,⟨(R u70 Z1089 70),Z4123,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1780,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z607,Z3699,Z607,Z607⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1925 6),Z2693⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3944,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R (R Z1476 u89 89) u125 125),Z2135,Z2838⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3206 u122 122) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z985,Z4042,Z985,Z985⟩,(R u65 Z1673 65),Z2346⟩,⟨⟨Z473,Z3420,Z473,Z473⟩,⟨(R u7 Z1126 7),(R Z4148 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3817,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u7 Z1968 7),Z2764⟩,⟨⟨(R u65 Z821 65),Z3966,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1493 32),Z2181,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2902,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3988,Z880,Z880⟩,(R u32 (R u27 Z1535 27) 32),Z2263⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u123 Z3256 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1031,Z4080,Z1031,Z1031⟩,Z1727,(R u48 Z2387 48)⟩,⟨⟨Z527,Z3521,Z527,Z527⟩,(R u32 Z1178 32),Z1850,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z686,Z3908,Z686,Z686⟩,Z1390,(R u48 Z2019 48),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 (R u121 Z3028 121) 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z909 27),Z4008,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1575,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4110,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1757,Z2422⟩,⟨⟨Z575,Z3644,Z575,Z575⟩,(R u57 (R u27 Z1231 27) 57),(R Z1901 u69 69),Z2681⟩,⟨⟨(R u71 Z726 71),(R Z3930 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1434,(R u57 Z2072 57),Z2814⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3158,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,(R Z4027 u53 53),Z954,Z954⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u48 Z2332 48)⟩,⟨⟨Z450,Z3378,Z450,Z450⟩,⟨(R u70 Z1097 70),Z4128,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1795,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z613,Z3749,Z613,Z613⟩,Z1309,(R u70 Z1941 70),Z2697⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3948,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2843⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3211,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z4046,Z989,Z989⟩,Z1695,Z2361⟩,⟨⟨(R u27 Z480 27),Z3427,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1829,Z2579⟩,⟨⟨(R u6 Z647 6),Z3824,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u7 Z1976 7),Z2768⟩,⟨⟨Z845,(R Z3970 u53 53),Z845,Z845⟩,Z1499,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2886,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z856,Z3975,Z856,Z856⟩,Z1514,Z2201⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z997,Z4053,Z997,Z997⟩,Z1704,Z2374⟩,⟨⟨(R u27 Z490 27),Z3488,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1150 71),Z4157,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1837,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1379 27),(R u71 Z1993 71),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2907,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3995,Z892,Z892⟩,(R u32 (R u27 Z1540 27) 32),(R Z2271 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3295,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4086,Z1039,Z1039⟩,Z1741,Z2393⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3547,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1196,Z1879,(R u123 Z2637 123)⟩,⟨⟨(R u7 Z697 7),Z3917,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,Z2034,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z4013,Z925,Z925⟩,(R (R Z1585 u91 91) u96 96),Z2306⟩,⟨⟨Z425,Z3328,Z425,Z425⟩,⟨(R u6 Z1071 6),Z4116,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1769,(R Z2430 u112 112)⟩,⟨⟨Z580,Z3665,Z580,Z580⟩,Z1274,(R u6 Z1912 6),Z2686⟩,⟨⟨Z735,Z3935,Z735,Z735⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2081 57),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4032,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨Z459,Z3386,Z459,Z459⟩,⟨Z1105,Z4134,Z1105,Z1105⟩,Z1800,(R u57 Z2503 57)⟩,⟨⟨Z625,Z3757,Z625,Z625⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1950 70),Z2742⟩,⟨⟨(R u1 Z800 1),Z3957,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1485 32),(R (R Z2164 u105 105) u122 122),Z2853⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2893,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3979,Z866,Z866⟩,Z1526,(R u123 Z2216 123)⟩,⟨⟨(R u71 Z313 71),(R u123 Z3243 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,(R Z4058 u53 53),Z1001,Z1001⟩,Z1715,(R Z2379 u112 112)⟩,⟨⟨Z504,Z3496,Z504,Z504⟩,⟨(R u71 Z1156 71),(R Z4161 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1841,Z2594⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1383 27),(R u71 Z2000 71),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2911,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z4001,Z897,Z897⟩,(R u27 Z1545 27),Z2276⟩,⟨⟨(R u1 Z379 1),(R (R Z3314 u96 96) u112 112),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z4102,Z1048,Z1048⟩,Z1745,Z2398⟩,⟨⟨Z563,Z3603,Z563,Z563⟩,(R Z1214 u96 96),Z1884,Z2674⟩,⟨⟨(R u7 Z704 7),Z3921,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,Z2049,Z2802⟩⟩,⟨⟨⟨Z163,(R u123 Z3086 123),Z163,Z163⟩,⟨(R Z945 u91 91),Z4018,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u32 Z1595 32),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z434,Z3355,Z434,Z434⟩,⟨(R u6 Z1077 6),Z4120,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1775,(R u48 Z2439 48)⟩,⟨⟨(R Z601 u5 5),Z3690,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1921 6),Z2690⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3940,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1457,Z2122,Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3200,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z4038,Z981,Z981⟩,(R u1 Z1659 1),(R u48 Z2342 48)⟩,⟨⟨Z468,Z3413,Z468,Z468⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2548⟩,⟨⟨(R Z631 u69 69),Z3811,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1334 27),(R u7 Z1962 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3961,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,(R (R Z2168 u105 105) u122 122),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2899,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3983,Z875,Z875⟩,(R Z1531 u96 96),Z2253⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3247,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1005,Z4062,Z1005,Z1005⟩,Z1722,(R u48 Z2384 48)⟩,⟨⟨(R Z524 u91 91),Z3505,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u32 Z1172 32),Z4165,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1847,Z2613⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1387 32),Z2005,Z2786⟩⟩,⟨⟨⟨Z88,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z88,Z88⟩,⟨(R u27 Z903 27),(R Z4005 u53 53),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1550,Z2289⟩,⟨⟨(R u1 Z386 1),Z3318,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z4107,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1751,Z2419⟩,⟨⟨Z570,Z3635,Z570,Z570⟩,(R u57 Z1225 57),Z1892,Z2678⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R Z2063 u112 112),Z2811⟩⟩,⟨⟨⟨Z189,Z3096,Z189,Z189⟩,⟨(R Z950 u91 91),Z4023,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2329⟩,⟨⟨Z443,Z3373,Z443,Z443⟩,⟨(R u70 Z1091 70),Z4125,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z609,Z3703,Z609,Z609⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1935 70),Z2694⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3945,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2839⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3207 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,(R Z4043 u53 53),Z986,Z986⟩,(R u65 Z1679 65),Z2348⟩,⟨⟨Z474,Z3422,Z474,Z474⟩,⟨(R u7 Z1127 7),Z4149,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1826,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3818,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u7 Z1971 7),Z2765⟩,⟨⟨(R u65 Z824 65),Z3967,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1494 32),Z2183,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2903,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3991,Z882,Z882⟩,(R u32 Z1536 32),Z2264⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3257,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,Z1730,(R u48 Z2388 48)⟩,⟨⟨Z528,Z3522,Z528,Z528⟩,(R u32 Z1181 32),Z1851,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),Z3911,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R u48 Z2022 48),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 (R u121 Z3036 121) 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z4009,Z911,Z911⟩,Z1576,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u65 Z405 65),Z3323,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4111,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1758,Z2424⟩,⟨⟨Z576,Z3645,Z576,Z576⟩,(R u57 (R u27 Z1232 27) 57),(R Z1902 u69 69),Z2682⟩,⟨⟨(R u71 Z727 71),Z3931,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R u57 Z2074 57),Z2815⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z957,Z4028,Z957,Z957⟩,Z1640,(R u48 Z2333 48)⟩,⟨⟨Z451,Z3380,Z451,Z451⟩,⟨(R u70 Z1099 70),Z4129,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1796,(R u57 Z2490 57)⟩,⟨⟨Z616,Z3750,Z616,Z616⟩,Z1312,(R u70 Z1944 70),Z2698⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3951,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1481,Z2154,Z2844⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3231,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z4047,Z990,Z990⟩,Z1696,Z2362⟩,⟨⟨Z481,Z3441,Z481,Z481⟩,⟨(R u71 Z1142 71),(R Z4153 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1830,Z2580⟩,⟨⟨(R u6 Z648 6),Z3825,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u7 Z1977 7),Z2770⟩,⟨⟨Z847,Z3971,Z847,Z847⟩,Z1500,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2887,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3976,Z858,Z858⟩,Z1516,(R u123 Z2202 123)⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z4054,Z998,Z998⟩,Z1705,(R Z2376 u112 112)⟩,⟨⟨(R u27 Z493 27),Z3489,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1152 71),(R Z4158 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1838,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3897,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 (R u27 Z1380 27) 32),(R u71 Z1994 71),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2908,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3996,Z894,Z894⟩,(R u32 (R u27 Z1541 27) 32),(R Z2272 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3301,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4087,Z1041,Z1041⟩,Z1742,Z2394⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3550,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1202,Z1880,(R u123 Z2638 123)⟩,⟨⟨(R u7 Z700 7),Z3918,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,Z2038,Z2797⟩⟩,⟨⟨⟨Z141,(R u123 Z3083 123),Z141,Z141⟩,⟨Z928,Z4014,Z928,Z928⟩,(R Z1586 u91 91),Z2311⟩,⟨⟨Z428,Z3351,Z428,Z428⟩,⟨(R u6 Z1073 6),Z4117,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1772,(R Z2431 u112 112)⟩,⟨⟨Z590,Z3666,Z590,Z590⟩,Z1275,(R u6 Z1915 6),Z2687⟩,⟨⟨Z739,Z3936,Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2083 57),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4034,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z460,Z3388,Z460,Z460⟩,⟨Z1110,(R Z4135 u53 53),Z1110,Z1110⟩,Z1803,(R Z2511 u53 53)⟩,⟨⟨(R Z627 u69 69),Z3767,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u70 Z1951 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3958,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R Z2165 u105 105),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2896,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3980,Z868,Z868⟩,(R Z1528 u96 96),(R Z2218 u105 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 Z3244 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z4059,Z1002,Z1002⟩,Z1716,(R Z2381 u112 112)⟩,⟨⟨Z507,Z3498,Z507,Z507⟩,⟨Z1158,Z4162,Z1158,Z1158⟩,Z1842,Z2606⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1384 27),(R u71 Z2002 71),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4002,Z898,Z898⟩,(R u27 Z1546 27),Z2278⟩,⟨⟨(R u1 Z382 1),(R (R Z3315 u96 96) u112 112),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z4103,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2399⟩,⟨⟨Z567,Z3613,Z567,Z567⟩,(R Z1215 u96 96),Z1886,Z2675⟩,⟨⟨(R u7 Z706 7),Z3922,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1423 u91 91) u96 96),(R Z2059 u112 112),Z2803⟩⟩,⟨⟨⟨Z164,(R u123 Z3087 123),Z164,Z164⟩,⟨Z947,Z4020,Z947,Z947⟩,(R u32 Z1598 32),(R Z2326 u125 125)⟩,⟨⟨Z437,Z3357,Z437,Z437⟩,⟨(R Z1079 u150 150),Z4121,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1777,(R u48 Z2444 48)⟩,⟨⟨(R Z602 u5 5),Z3692,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1923 6),Z2691⟩,⟨⟨(R u32 Z751 32),Z3941,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1462,Z2124,Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3204,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,Z4039,Z982,Z982⟩,(R Z1661 u161 161),(R u48 Z2343 48)⟩,⟨⟨Z469,Z3415,Z469,Z469⟩,⟨(R u7 Z1120 7),Z4139,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2551⟩,⟨⟨Z633,Z3813,Z633,Z633⟩,(R u27 Z1336 27),(R u7 Z1965 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3962,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,(R Z2169 u122 122),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2900,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3984,Z876,Z876⟩,(R Z1533 u96 96),Z2257⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u123 Z3254 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4078,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1724,(R u48 Z2385 48)⟩,⟨⟨(R Z525 u91 91),Z3517,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u32 Z1174 32),Z4166,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1848,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1388 32),Z2011,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 (R u121 Z3026 121) 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,(R Z4006 u53 53),Z905,Z905⟩,(R u27 Z1552 27),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z391 u137 137),Z3319,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1056 u69 69),(R Z4108 u53 53),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1752,Z2420⟩,⟨⟨Z573,Z3641,Z573,Z573⟩,(R u57 Z1226 57),Z1895,Z2679⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1429,(R u57 Z2067 57),Z2812⟩⟩,⟨⟨⟨Z190,Z3097,Z190,Z190⟩,⟨Z951,Z4025,Z951,Z951⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u48 Z2330 48)⟩,⟨⟨Z446,Z3375,Z446,Z446⟩,⟨(R u70 Z1093 70),Z4126,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1784,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z610,Z3706,Z610,Z610⟩,Z1306,(R u70 Z1938 70),Z2695⟩,⟨⟨(R Z787 u112 112),Z3946,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1478 u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2840⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3209 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z4044,Z987,Z987⟩,(R (R Z1687 u105 105) u113 113),Z2354⟩,⟨⟨(R u27 Z477 27),Z3424,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1827,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3821,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u7 Z1973 7),Z2766⟩,⟨⟨(R u65 Z830 65),Z3968,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1496 32),Z2185,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2904,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3992,Z884,Z884⟩,(R u32 Z1537 32),Z2265⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3261 u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4083,Z1034,Z1034⟩,Z1731,(R u48 Z2389 48)⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,Z1186,Z1852,(R u123 Z2625 123)⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1392 32),Z2023,Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 (R u121 Z3037 121) 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z913 27),Z4010,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1581 u91 91) u96 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3324,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1065 6),Z4112,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,Z2425⟩,⟨⟨Z577,Z3651,Z577,Z577⟩,(R u57 Z1234 57),(R Z1903 u69 69),Z2683⟩,⟨⟨(R u71 Z729 71),Z3932,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1449 u157 157),(R u57 Z2076 57),Z2823⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z4029,Z963,Z963⟩,(R u1 Z1644 1),Z2334⟩,⟨⟨Z453,Z3382,Z453,Z453⟩,⟨(R u70 Z1100 70),Z4130,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1797,(R u57 Z2496 57)⟩,⟨⟨Z618,Z3752,Z618,Z618⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1946 70),Z2699⟩,⟨⟨Z792,Z3952,Z792,Z792⟩,(R u32 Z1482 32),Z2156,Z2845⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4049,Z992,Z992⟩,Z1698,Z2363⟩,⟨⟨(R u27 Z484 27),Z3443,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1144 71),Z4154,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1833,Z2583⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 (R u27 Z1376 27) 32),(R u7 Z1978 7),Z2771⟩,⟨⟨Z849,Z3972,Z849,Z849⟩,Z1506,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2890,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3977,Z860,Z860⟩,Z1517,(R u123 Z2204 123)⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z4056,Z999,Z999⟩,Z1707,(R Z2377 u112 112)⟩,⟨⟨Z496,Z3491,Z496,Z496⟩,⟨(R u71 Z1153 71),(R Z4159 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1839,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3898,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u27 Z1381 27) 32),(R u71 Z1997 71),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2909,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3997,Z895,Z895⟩,(R u32 Z1543 32),(R Z2274 u112 112)⟩,⟨⟨(R u1 Z376 1),(R Z3311 u112 112),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4088,Z1043,Z1043⟩,Z1743,Z2395⟩,⟨⟨Z561,Z3598,Z561,Z561⟩,(R Z1210 u96 96),Z1881,(R u123 Z2640 123)⟩,⟨⟨(R u7 Z701 7),Z3919,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,Z2040,Z2800⟩⟩,⟨⟨⟨Z161,(R u123 Z3084 123),Z161,Z161⟩,⟨Z931,Z4015,Z931,Z931⟩,(R u32 Z1589 32),Z2317⟩,⟨⟨Z431,Z3352,Z431,Z431⟩,⟨(R u6 Z1074 6),(R Z4118 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1773,(R Z2433 u112 112)⟩,⟨⟨Z596,Z3670,Z596,Z596⟩,Z1277,(R u6 Z1918 6),Z2688⟩,⟨⟨(R u32 Z745 32),Z3937,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1454 u61 61) u157 157),Z2086,Z2833⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3198,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z4036,Z979,Z979⟩,(R u1 Z1655 1),(R u48 Z2340 48)⟩,⟨⟨Z463,Z3390,Z463,Z463⟩,⟨(R u7 Z1113 7),Z4136,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1806,Z2541⟩,⟨⟨(R Z628 u69 69),Z3773,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1328 27),Z1952,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3959,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,(R (R Z2166 u105 105) u122 122),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2897,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3981,Z872,Z872⟩,(R Z1529 u96 96),Z2251⟩,⟨⟨Z315,Z3245,Z315,Z315⟩,⟨Z1003,Z4060,Z1003,Z1003⟩,Z1720,Z2382⟩,⟨⟨Z513,Z3500,Z513,Z513⟩,⟨Z1163,Z4163,Z1163,Z1163⟩,Z1843,Z2607⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1385 27),(R u71 Z2003 71),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z900 27),Z4003,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1547 27),Z2281⟩,⟨⟨(R u1 Z383 1),(R (R Z3316 u96 96) u112 112),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z4104,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1748,Z2401⟩,⟨⟨Z568,Z3632,Z568,Z568⟩,(R u57 (R u27 Z1220 27) 57),Z1889,Z2676⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1424 u91 91) u96 96),(R Z2061 u112 112),Z2805⟩⟩,⟨⟨⟨Z187,(R u123 Z3088 123),Z187,Z187⟩,⟨(R Z948 u91 91),Z4021,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u32 Z1601 32),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z440,Z3359,Z440,Z440⟩,⟨(R u70 Z1086 70),Z4122,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1778,(R u48 Z2450 48)⟩,⟨⟨(R Z604 u5 5),Z3696,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1924 6),Z2692⟩,⟨⟨(R u48 Z752 48),Z3942,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1468,Z2126,Z2837⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z4041,Z984,Z984⟩,(R u65 Z1670 65),(R u48 Z2345 48)⟩,⟨⟨Z472,Z3417,Z472,Z472⟩,⟨(R u7 Z1124 7),Z4147,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2560⟩,⟨⟨(R u6 Z635 6),Z3816,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1339 27),(R u7 Z1967 7),Z2753⟩,⟨⟨(R Z814 u145 145),Z3965,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1492 32),Z2170,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2901,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3987,Z878,Z878⟩,Z1534,Z2258⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u123 Z3255 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4079,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1725,(R u48 Z2386 48)⟩,⟨⟨(R Z526 u91 91),Z3519,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1176,Z4167,Z1176,Z1176⟩,Z1849,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z682,Z3907,Z682,Z682⟩,Z1389,(R u48 Z2016 48),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 (R u121 Z3027 121) 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z907 27),Z4007,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1553 27),(R Z2298 u173 173)⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4109,Z1057,Z1057⟩,Z1754,Z2421⟩,⟨⟨Z574,Z3642,Z574,Z574⟩,(R u57 (R u27 Z1229 27) 57),(R Z1900 u69 69),Z2680⟩,⟨⟨(R u71 Z723 71),(R Z3929 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,(R u57 Z2070 57),Z2813⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3104 u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z4026,Z952,Z952⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u48 Z2331 48)⟩,⟨⟨Z448,Z3376,Z448,Z448⟩,⟨(R u70 Z1095 70),(R Z4127 u53 53),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1794,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z612,Z3746,Z612,Z612⟩,Z1307,(R u70 Z1940 70),Z2696⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3947,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2841⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3210 u122 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z4045,Z988,Z988⟩,Z1693,Z2360⟩,⟨⟨Z478,Z3425,Z478,Z478⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1828,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u7 Z1974 7),Z2767⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3969 u53 53),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1497 32),Z2188,Z2875⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3993,Z886,Z886⟩,(R u32 Z1538 32),Z2269⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3291,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z4084,Z1035,Z1035⟩,Z1733,(R u48 Z2390 48)⟩,⟨⟨Z538,Z3545,Z538,Z538⟩,Z1190,(R (R Z1875 u5 5) u53 53),(R u123 Z2629 123)⟩,⟨⟨(R u7 Z694 7),Z3915,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1393 32),(R u48 Z2025 48),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 (R u121 Z3039 121) 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z916 27),Z4011,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1582 u91 91) u96 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z421,Z3325,Z421,Z421⟩,⟨(R u6 Z1067 6),Z4113,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1763,Z2427⟩,⟨⟨Z578,Z3661,Z578,Z578⟩,(R u57 Z1235 57),Z1905,Z2684⟩,⟨⟨(R u71 Z730 71),Z3933,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2078 57),Z2824⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4030,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1647 1),Z2335⟩,⟨⟨Z454,Z3384,Z454,Z454⟩,⟨(R u70 Z1102 70),Z4131,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1798,(R u57 Z2497 57)⟩,⟨⟨Z619,Z3754,Z619,Z619⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1947 70),Z2729⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1483 32),Z2158,Z2846⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z4051,Z994,Z994⟩,Z1699,Z2365⟩,⟨⟨(R u27 Z486 27),Z3445,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1146 71),Z4155,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1834,Z2586⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1377 27),(R u71 Z1988 71),(R Z2775 u53 53)⟩,⟨⟨Z852,Z3973,Z852,Z852⟩,Z1512,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471393 ok2471393)
