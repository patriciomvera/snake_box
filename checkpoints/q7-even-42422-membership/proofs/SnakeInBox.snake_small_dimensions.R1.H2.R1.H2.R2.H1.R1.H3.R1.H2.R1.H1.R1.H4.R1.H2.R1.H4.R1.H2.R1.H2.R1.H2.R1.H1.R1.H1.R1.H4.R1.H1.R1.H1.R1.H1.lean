import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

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
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 193520556818524) (lf 57349) (lf 57349)) (node (lf 1269787) (lf 1153060609606975708) (lf 1269787) (lf 1269787)) (node (lf 97318524493969) (lf 3375457) (lf 97318524493969) (lf 97318524493969)) (lf 119310502109321)) (node (node (lf 7379454313395251101828) (lf 7047274569) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 14966841503) (lf 3326211) (lf 14966841503) (lf 14966841503)) (node (lf 12819292311) (lf 3375485) (lf 12819292311) (lf 12819292311)) (lf 61029271330891)) (node (node (lf 7527046286980976582794) (lf 69826438324271) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 56628003266567) (lf 3195173) (lf 56628003266567) (lf 56628003266567)) (lf 68723839311901) (lf 1753300)) (node (node (lf 15944596496389) (lf 134705476960436) (lf 15944596496389) (lf 15944596496389)) (node (lf 1417261) (lf 3178821) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 51133398229021))) (node (node (node (lf 9463472261) (lf 17248821457) (lf 9463472261) (lf 9463472261)) (node (lf 102814874558603) (lf 14093884496544902529086) (lf 102814874558603) (lf 102814874558603)) (node (lf 8855301943827497320616) (lf 3424615) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 50033081278475)) (node (node (lf 10403029131) (lf 8255283307) (lf 10403029131) (lf 10403029131)) (node (lf 15100780689) (lf 3244301) (lf 15100780689) (lf 15100780689)) (node (lf 31339638497305) (lf 1376296) (lf 31339638497305) (lf 31339638497305)) (lf 114912858300559)) (node (node (lf 43432789794823) (lf 140203907735727) (lf 43432789794823) (lf 43432789794823)) (node (lf 1035927981128999046) (lf 3260715) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823350956063) (lf 14295802005)) (node (node (lf 117108525703317) (lf 7986913385) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390292621) (lf 3490121) (lf 97318390292621) (lf 97318390292621)) (lf 125907840311429) (lf 123709890928797))) (node (node (node (lf 4764917767) (lf 7315693637) (lf 4764917767) (lf 4764917767)) (node (lf 51131384569869) (lf 9445881521099734106334) (lf 51131384569869) (lf 51131384569869)) (node (lf 7852204085) (lf 3441009) (lf 7852204085) (lf 7852204085)) (lf 42336231399437)) (node (node (lf 42334217674763) (lf 1126030764498567338) (lf 42334217674763) (lf 42334217674763)) (node (lf 29139809902597) (lf 3293461) (lf 29139809902597) (lf 29139809902597)) (lf 864792845495894168) (lf 8781650092566125265038)) (node (node (lf 113811198697611) (lf 1657386792662171752) (lf 113811198697611) (lf 113811198697611)) (node (lf 101716705222821) (lf 3277107) (lf 101716705222821) (lf 101716705222821)) (lf 106115691307167) (lf 16577716439)) (node (node (lf 30238650327047) (lf 69827243630683) (lf 30238650327047) (lf 30238650327047)) (node (lf 61026049777679) (lf 3539279) (lf 61026049777679) (lf 61026049777679)) (lf 12027664488512367419398) (lf 53332690001999))) (node (node (node (lf 110510650499207) (lf 7449927751) (lf 110510650499207) (lf 110510650499207)) (node (lf 34636696870927) (lf 1157564759124345056) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228325431) (lf 3342711) (lf 4228325431) (lf 4228325431)) (lf 121509793849541)) (node (node (lf 112709673787531) (lf 68726792233005) (lf 112709673787531) (lf 112709673787531)) (node (lf 125905424130181) (lf 3277083) (lf 125905424130181) (lf 125905424130181)) (lf 16845889723) (lf 123709085556881)) (node (node (lf 79724190736521) (lf 2007157) (lf 79724190736521) (lf 79724190736521)) (node (lf 10994520702001000833034) (lf 3244349) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 1441187619047702584) (lf 6376104027)) (node (node (lf 1253401) (lf 68727731888189) (lf 1253401) (lf 1253401)) (node (lf 131404458746027) (lf 3539287) (lf 131404458746027) (lf 131404458746027)) (lf 1035945575865442438) (lf 105785658223678075989245982)))) (node (node (node (node (lf 1106053) (lf 23623114844) (lf 1106053) (lf 1106053)) (node (lf 50029725442059) (lf 2089087) (lf 50029725442059) (lf 50029725442059)) (node (lf 132503030849681) (lf 3490145) (lf 132503030849681) (lf 132503030849681)) (lf 936859236700815496)) (node (node (lf 1138699) (lf 62129454227529) (lf 1138699) (lf 1138699)) (node (lf 12953313437) (lf 3449251) (lf 12953313437) (lf 12953313437)) (node (lf 16577388695) (lf 3506557) (lf 16577388695) (lf 16577388695)) (lf 52232104501263)) (node (node (lf 17043571204107) (lf 61029808201775) (lf 17043571204107) (lf 17043571204107)) (node (lf 100617059377319) (lf 3326245) (lf 100617059377319) (lf 100617059377319)) (lf 68723570745373) (lf 6241820693)) (node (node (lf 46730922074117) (lf 8523800631) (lf 46730922074117) (lf 46730922074117)) (node (lf 59926403964941) (lf 3293509) (lf 59926403964941) (lf 59926403964941)) (lf 55531042021381) (lf 53332555767837))) (node (node (node (lf 10000375941) (lf 876647) (lf 10000375941) (lf 10000375941)) (node (lf 102265051635850) (lf 141304358985975) (lf 102265051635850) (lf 102265051635850)) (node (lf 450613) (lf 3506539) (lf 450613) (lf 450613)) (lf 12175328519691929477130)) (node (node (lf 11476787339) (lf 7449960523) (lf 11476787339) (lf 11476787339)) (node (lf 15101075609) (lf 3244303) (lf 15101075609) (lf 15101075609)) (node (lf 4362543145) (lf 1638472) (lf 4362543145) (lf 4362543145)) (lf 113813078204559)) (node (node (lf 81605370723245044522893318) (lf 131407411798191) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 57728185999399) (lf 3457325) (lf 57728185999399) (lf 57728185999399)) (lf 34638307647519) (lf 6376054855)) (node (node (lf 810733705035423876) (lf 206716105818216) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 96768634470564) (lf 3293515) (lf 96768634470564) (lf 96768634470564)) (lf 1026937276964839556) (lf 139103053717709))) (node (node (node (lf 10134560903) (lf 6778560549) (lf 10134560903) (lf 10134560903)) (node (lf 10478164998020038606860) (lf 9445881518900173848766) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3557072917) (lf 3539313) (lf 3557072917) (lf 3557072917)) (lf 59929625468997)) (node (node (lf 24740957921293) (lf 68726792478797) (lf 24740957921293) (lf 24740957921293)) (node (lf 55528357404677) (lf 3227927) (lf 55528357404677) (lf 55528357404677)) (lf 4094124075) (lf 132505178595533)) (node (node (lf 113811198828687) (lf 202317723713640) (lf 113811198828687) (lf 113811198828687)) (node (lf 828759099802173604) (lf 3424565) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551866543) (lf 16577650839)) (node (node (lf 10256777044238889312262) (lf 13946306040904549089338) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11142328842320922066958) (lf 3277139) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 118211393167559) (lf 53332689936415))) (node (node (node (lf 84122371432581) (lf 6912794663) (lf 84122371432581) (lf 84122371432581)) (node (lf 52231030431767) (lf 1157564758318907584) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228309031) (lf 3449251) (lf 4228309031) (lf 4228309031)) (lf 114912724033677)) (node (node (lf 86321394720901) (lf 110016824868412175078228012) (lf 86321394720901) (lf 86321394720901)) (node (lf 810742502202318980) (lf 3391773) (lf 810742502202318980) (lf 810742502202318980)) (lf 1126004372998013082) (lf 132505178546321)) (node (node (lf 97316511015049) (lf 7852564565) (lf 97316511015049) (lf 97316511015049)) (node (lf 10994736881380318601226) (lf 3244351) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 175926223011896) (lf 6376087627)) (node (node (lf 1261038683667218452) (lf 68726792364093) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 131403384938639) (lf 3490139) (lf 131403384938639) (lf 131403384938639)) (lf 180324806475844) (lf 140202833862863)))) (node (node (node (node (lf 1089541) (lf 15101321425) (lf 1089541) (lf 1089541)) (node (lf 50031738740763) (lf 69827243663455) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751766673) (lf 3195235) (lf 106114751766673) (lf 106114751766673)) (lf 1663051)) (node (node (lf 5033271307) (lf 57731139051561) (lf 5033271307) (lf 5033271307)) (node (lf 15100797081) (lf 3358983) (lf 15100797081) (lf 15100797081)) (node (lf 35737953558553) (lf 3408255) (lf 35737953558553) (lf 35737953558553)) (lf 12322848423038629232654)) (node (node (lf 25839664226311) (lf 110621361574202983892762670) (lf 25839664226311) (lf 25839664226311)) (node (lf 127005875314855) (lf 3309863) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244527) (lf 12544308438262509764628)) (node (node (lf 46732801187861) (lf 13798732086115580952630) (lf 46732801187861) (lf 46732801187861)) (node (lf 59927477723149) (lf 3227975) (lf 59927477723149) (lf 59927477723149)) (lf 117111747322053) (lf 68725718556749))) (node (node (node (lf 13221666949) (lf 1925351) (lf 13221666949) (lf 13221666949)) (node (lf 33537051025429) (lf 141304358953183) (lf 33537051025429) (lf 33537051025429)) (node (lf 1499317) (lf 3309933) (lf 1499317) (lf 1499317)) (lf 129206375243915)) (node (node (lf 13624500363) (lf 7181262891) (lf 13624500363) (lf 13624500363)) (node (lf 1008911880251736216) (lf 3440913) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 106115288719513) (lf 1966192) (lf 106115288719513) (lf 106115288719513)) (lf 131406606491847)) (node (node (lf 87420906365063) (lf 140203773255855) (lf 87420906365063) (lf 87420906365063)) (node (lf 1333122667058085924) (lf 3408175) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 96114251527134608856891438) (lf 5839052823)) (node (node (lf 954862087519248516) (lf 206716105719864) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 96768634421388) (lf 3440973) (lf 96768634421388) (lf 96768634421388)) (lf 43435608825863) (lf 1135030266232471756))) (node (node (node (lf 11208351879) (lf 15369543845) (lf 11208351879) (lf 11208351879)) (node (lf 10537361549) (lf 141304359002305) (lf 10537361549) (lf 10537361549)) (node (lf 12416622757) (lf 3309941) (lf 12416622757) (lf 12416622757)) (lf 12249124504285601153092)) (node (node (lf 42333143932933) (lf 62129722662989) (lf 42333143932933) (lf 42333143932933)) (node (lf 10773348923201055662084) (lf 3375385) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 4228341787) (lf 114912858284177)) (node (node (lf 7600842271574514024582) (lf 132507191877809) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 828759099802157192) (lf 3424567) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551833759) (lf 119311441666201)) (node (node (lf 118208171548823) (lf 140204578791611) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524510375) (lf 3424597) (lf 97318524510375) (lf 97318524510375)) (lf 118210990497927) (lf 69825364451359))) (node (node (node (lf 110511187370117) (lf 16040911015) (lf 110511187370117) (lf 110511187370117)) (node (lf 10551960982613777399830) (lf 3195139) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7986405415) (lf 3162491) (lf 7986405415) (lf 7986405415)) (lf 8117504253868195217548)) (node (node (lf 112710479126669) (lf 62129856929839) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 3522845) (lf 1368103) (lf 1368103)) (lf 33539064438813) (lf 8855446076609906966672)) (node (node (lf 97316510998665) (lf 68727329169461) (lf 97316510998665) (lf 97316510998665)) (node (lf 102815948431499) (lf 3350935) (lf 102815948431499) (lf 102815948431499)) (lf 17248559295) (lf 6107521051)) (node (node (lf 10268893333) (lf 14020088513050138345532) (lf 10268893333) (lf 10268893333)) (node (lf 8781505959783715651726) (lf 3277149) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 180326886875204) (lf 122609976598687)))) (node (node (node (node (lf 2483200005) (lf 15101305041) (lf 2483200005) (lf 2483200005)) (node (lf 10404369013426366930954) (lf 69826975227967) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 132504104607913) (lf 3342691) (lf 132504104607913) (lf 132504104607913)) (lf 58829979623499)) (node (node (lf 5033385995) (lf 7047028777) (lf 5033385995) (lf 5033385995)) (node (lf 10537345169) (lf 3490055) (lf 10537345169) (lf 10537345169)) (node (lf 3825655833) (lf 1179664) (lf 3825655833) (lf 3825655833)) (lf 100949364644899552838074382)) (node (node (lf 43433863553039) (lf 140203907735783) (lf 43433863553039) (lf 43433863553039)) (node (lf 127005338427527) (lf 3457321) (lf 127005338427527) (lf 127005338427527)) (lf 35738356211743) (lf 14564368533)) (node (node (lf 10182981059645284720644) (lf 139654554501334) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11068532865973856059404) (lf 3375433) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 117111478853765) (lf 105180088500219139439820828))) (node (node (node (lf 1543626759) (lf 7852597349) (lf 1543626759) (lf 1543626759)) (node (lf 51131384569883) (lf 140204578889967) (lf 51131384569883) (lf 51131384569883)) (node (lf 1482805) (lf 3309935) (lf 1482805) (lf 1482805)) (lf 128656686538890)) (node (node (lf 24740152582155) (lf 16040943787) (lf 24740152582155) (lf 24740152582155)) (node (lf 1351717) (lf 3178773) (lf 1351717) (lf 1351717)) (lf 101716973658265) (lf 8781650092566125297862)) (node (node (lf 113810124972175) (lf 9372026984762365821102) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716168335525) (lf 3522863) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117051) (lf 14564384967)) (node (node (lf 47830836387863) (lf 69827377979483) (lf 47830836387863) (lf 47830836387863)) (node (lf 61027123585067) (lf 3359055) (lf 61027123585067) (lf 61027123585067)) (lf 56630687948871) (lf 1826911))) (node (node (node (lf 13356032135) (lf 7986815079) (lf 13356032135) (lf 13356032135)) (node (lf 1302559) (lf 141304224686305) (lf 1302559) (lf 1302559)) (node (lf 16443154597) (lf 3228023) (lf 16443154597) (lf 16443154597)) (lf 100344827939107644646129676)) (node (node (lf 81000834017446539126980612) (lf 62129722466349) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119098552453) (lf 3490073) (lf 95119098552453) (lf 95119098552453)) (lf 8254873627) (lf 123709085556937)) (node (node (lf 149534722342924) (lf 132507124760752) (lf 149534722342924) (lf 149534722342924)) (node (lf 58827026571307) (lf 3391803) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588751548574) (lf 123709622395033)) (node (node (lf 819742003801809030) (lf 2072701) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 97318524477583) (lf 3359063) (lf 97318524477583) (lf 97318524477583)) (lf 127007486173319) (lf 69825364353055))) (node (node (node (lf 110512261177481) (lf 1108016365720617126) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819095707) (lf 3260675) (lf 12819095707) (lf 12819095707)) (node (lf 12416639143) (lf 3244411) (lf 12416639143) (lf 12416639143)) (lf 990906280989720716)) (node (node (lf 112711552835717) (lf 69826572574799) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239321546759) (lf 3473695) (lf 30239321546759) (lf 30239321546759)) (lf 35738221977629) (lf 745557)) (node (node (lf 14026940553) (lf 139104664330421) (lf 14026940553) (lf 14026940553)) (node (lf 129205167055019) (lf 3473729) (lf 129205167055019) (lf 129205167055019)) (lf 1613893) (lf 53332555817037)) (node (node (lf 14563877013) (lf 139105067245789) (lf 14563877013) (lf 14563877013)) (node (lf 106114751783085) (lf 3244383) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013063) (lf 1144037465621446814))))) (node (node (node (node (node (lf 90117) (lf 193520556818524) (lf 90117) (lf 90117)) (node (lf 17044376608779) (lf 140754468946140) (lf 17044376608779) (lf 17044376608779)) (node (lf 132503030849705) (lf 3408225) (lf 132503030849705) (lf 132503030849705)) (lf 119311039013001)) (node (node (lf 7379454317793297612932) (lf 7047274537) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8191210140077751713934) (lf 3350935) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16577454263) (lf 3391869) (lf 16577454263) (lf 16577454263)) (lf 52232104534031)) (node (node (lf 7527046286980775231620) (lf 61030076637231) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 56628540137479) (lf 3227941) (lf 56628540137479) (lf 56628540137479)) (lf 33538661785629) (lf 1744981)) (node (node (lf 29139004497941) (lf 2023543) (lf 29139004497941) (lf 29139004497941)) (node (lf 59926403964965) (lf 3195205) (lf 59926403964965) (lf 59926403964965)) (lf 46734143692805) (lf 68725718605853))) (node (node (node (lf 10000343173) (lf 9445746397716005191888) (lf 10000343173) (lf 10000343173)) (node (lf 102815008776331) (lf 14093884496544902398014) (lf 102815008776331) (lf 102815008776331)) (node (lf 8855301943827497320592) (lf 3178857) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829174300683)) (node (node (lf 11476770955) (lf 7315742795) (lf 11476770955) (lf 11476770955)) (node (lf 15101075613) (lf 3293453) (lf 15101075613) (lf 15101075613)) (node (lf 3825639465) (lf 1409068) (lf 3825639465) (lf 3825639465)) (lf 131405666967751)) (node (node (lf 43433863536647) (lf 132507191861423) (lf 43433863536647) (lf 43433863536647)) (node (lf 1035927981531652230) (lf 3309867) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 34638576082975) (lf 16443416725)) (node (node (lf 99516339626117) (lf 7986913337) (lf 99516339626117) (lf 99516339626117)) (node (lf 95119232770189) (lf 3539273) (lf 95119232770189) (lf 95119232770189)) (lf 954875284611965060) (lf 139103322218701))) (node (node (node (lf 4765048839) (lf 7315693605) (lf 4765048839) (lf 4765048839)) (node (lf 10478020865789331144716) (lf 9445881521099734106302) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074917) (lf 3457393) (lf 4094074917) (lf 4094074917)) (lf 59929625469003)) (node (node (lf 15944059559941) (lf 68727060930667) (lf 15944059559941) (lf 15944059559941)) (node (lf 55528894308389) (lf 3326229) (lf 55528894308389) (lf 55528894308389)) (lf 864792845361676440) (lf 8781650092016033906830)) (node (node (lf 96217938911367) (lf 1657386792662171752) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318121808009) (lf 3309875) (lf 97318121808009) (lf 97318121808009)) (lf 140200686117039) (lf 14967038103)) (node (node (lf 47830836371463) (lf 69827243499579) (lf 47830836371463) (lf 47830836371463)) (node (lf 61027123585039) (lf 3162451) (lf 61027123585039) (lf 61027123585039)) (lf 12027736546106405347334) (lf 69825498701911))) (node (node (node (lf 92919001325703) (lf 7449927719) (lf 92919001325703) (lf 92919001325703)) (node (lf 52228882915343) (lf 1157564759124345024) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825655847) (lf 3375481) (lf 3825655847) (lf 3825655847)) (lf 112713566560397)) (node (node (lf 95118293049483) (lf 110016824881924623630630988) (lf 95118293049483) (lf 95118293049483)) (node (lf 99517413499013) (lf 3293467) (lf 99517413499013) (lf 99517413499013)) (lf 12550758555) (lf 132505178579089)) (node (node (lf 9731956877) (lf 8389566565) (lf 9731956877) (lf 9731956877)) (node (lf 10994736881380318609451) (lf 3309885) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1441187619047702584) (lf 6241869899)) (node (node (lf 31337759301653) (lf 68727329366109) (lf 31337759301653) (lf 31337759301653)) (node (lf 131403384971407) (lf 3359067) (lf 131403384971407) (lf 131403384971407)) (lf 1646665) (lf 123710025162959)))) (node (node (node (node (lf 1138821) (lf 141302345490653) (lf 1138821) (lf 1138821)) (node (lf 50031738724379) (lf 69827243729007) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766697) (lf 3514795) (lf 106114751766697) (lf 106114751766697)) (lf 972888033719779464)) (node (node (lf 1006739467) (lf 62129454227497) (lf 1006739467) (lf 1006739467)) (node (lf 15100797085) (lf 3482023) (lf 15100797085) (lf 15100797085)) (node (lf 9076653869361651826838) (lf 3539325) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61028197523471)) (node (node (lf 25839664226315) (lf 69826438094895) (lf 25839664226315) (lf 25839664226315)) (node (lf 96218610196615) (lf 3211559) (lf 96218610196615) (lf 96218610196615)) (lf 95509714830349899919687724) (lf 7852433477)) (node (node (lf 46732801155093) (lf 7986798679) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538124849165) (lf 3342661) (lf 33538124849165) (lf 33538124849165)) (lf 11953940561512800755716) (lf 68725987057741))) (node (node (node (lf 11074117765) (lf 194620672491620) (lf 11074117765) (lf 11074117765)) (node (lf 102265185853578) (lf 141304358985967) (lf 102265185853578) (lf 102265185853578)) (node (lf 483381) (lf 3178861) (lf 483381) (lf 483381)) (lf 12175328519692063694858)) (node (node (lf 13624270987) (lf 7449960491) (lf 13624270987) (lf 13624270987)) (node (lf 15101075601) (lf 3326223) (lf 15101075601) (lf 15101075601)) (node (lf 4362543129) (lf 1671244) (lf 4362543129) (lf 4362543129)) (lf 131406606491851)) (node (node (lf 87420906365067) (lf 140203773452495) (lf 87420906365067) (lf 87420906365067)) (node (lf 57728185999397) (lf 3506477) (lf 57728185999397) (lf 57728185999397)) (lf 69823216672815) (lf 7986733143)) (node (node (lf 954848893111279748) (lf 1693418338862825528) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 792728653582860428) (lf 3342667) (lf 792728653582860428) (lf 792728653582860428)) (lf 1630279) (lf 121510330736797))) (node (node (node (lf 11208302727) (lf 107598678076773038304034852) (lf 11208302727) (lf 11208302727)) (node (lf 85837127663780156267462668) (lf 9408965512754617893054) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7852171301) (lf 3178869) (lf 7852171301) (lf 7852171301)) (lf 51132458639373)) (node (node (lf 42333143965709) (lf 68726792478765) (lf 42333143965709) (lf 42333143965709)) (node (lf 55528894275589) (lf 3277079) (lf 55528894275589) (lf 55528894275589)) (lf 4094124059) (lf 114912858316945)) (node (node (lf 6420178585566483398790) (lf 202317723697256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 792726454291169416) (lf 3506485) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551866527) (lf 9076798002144061472918)) (node (node (lf 10256777044239291965446) (lf 140204713140459) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11142328850567594852366) (lf 3293523) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 127007486189767) (lf 69825498701855))) (node (node (node (lf 92918464454789) (lf 108203214782563847118569510) (lf 92918464454789) (lf 92918464454789)) (node (lf 52231030431759) (lf 1157563658807279808) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228309015) (lf 3473785) (lf 4228309015) (lf 4228309015)) (lf 121510062301325)) (node (node (lf 95117487743109) (lf 1957999) (lf 95117487743109) (lf 95117487743109)) (node (lf 1026915284316102788) (lf 3440925) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738222026797) (lf 132506252353681)) (node (node (lf 11879456911) (lf 7852433461) (lf 11879456911) (lf 11879456911)) (node (lf 102816082665643) (lf 3277119) (lf 102816082665643) (lf 102816082665643)) (lf 12953575609) (lf 8255168603)) (node (node (lf 1261038683667218452) (lf 14020088513050675347548) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 7010555477762724118670) (lf 3539291) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1477237857281687620) (lf 123710025097375)))) (node (node (node (node (lf 1409392645) (lf 17248821471) (lf 1409392645) (lf 1409392645)) (node (lf 50031738707979) (lf 69827243663423) (lf 50031738707979) (lf 50031738707979)) (node (lf 132504104607917) (lf 3228003) (lf 132504104607917) (lf 132504104607917)) (lf 50033081294923)) (node (node (lf 2885804043) (lf 7584161865) (lf 2885804043) (lf 2885804043)) (node (lf 12953313425) (lf 3383707) (lf 12953313425) (lf 12953313425)) (node (lf 4362543159) (lf 3441023) (lf 4362543159) (lf 4362543159)) (lf 12322920480632667160590)) (node (node (lf 43431850270727) (lf 140203907735787) (lf 43431850270727) (lf 43431850270727)) (node (lf 127004935774343) (lf 3326247) (lf 127004935774343) (lf 127004935774343)) (lf 35738356244511) (lf 14832836821)) (node (node (lf 46732801122309) (lf 140204310323415) (lf 46732801122309) (lf 46732801122309)) (node (lf 11068316684945203691532) (lf 3260743) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 125907840344261) (lf 51132995575837))) (node (node (node (lf 13221798021) (lf 15705358564) (lf 13221798021) (lf 13221798021)) (node (lf 51129237069845) (lf 141304358887647) (lf 51129237069845) (lf 51129237069845)) (node (lf 1532085) (lf 3211631) (lf 1532085) (lf 1532085)) (lf 129206509461643)) (node (node (lf 7453250302387237781643) (lf 109412288176133265261412394) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1008911880251736208) (lf 3457297) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 101717107875993) (lf 2064508) (lf 101717107875993) (lf 101717107875993)) (lf 122609439662223)) (node (node (lf 96216999387271) (lf 9372026984762366017742) (lf 96216999387271) (lf 96216999387271)) (node (lf 1333122668064743462) (lf 3440943) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 96114251522628260181950494) (lf 7986667543)) (node (node (lf 1237015) (lf 206715971502136) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 3457357) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 1008927826794610844))) (node (node (node (lf 13355835527) (lf 134155788124324) (lf 13355835527) (lf 13355835527)) (node (lf 10537312397) (lf 141304358904033) (lf 10537312397) (lf 10537312397)) (node (lf 12416622741) (lf 3342709) (lf 12416622741) (lf 12416622741)) (lf 12249052438445024641036)) (node (node (lf 42334217674757) (lf 62129722662957) (lf 42334217674757) (lf 42334217674757)) (node (lf 10773348927599102173188) (lf 3408153) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8254906427) (lf 132506252353743)) (node (node (lf 1187857) (lf 141303419117745) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 3473719) (lf 1400875) (lf 1400875)) (lf 140200551768223) (lf 123709622493385)) (node (node (lf 118209782161559) (lf 139654890217658) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015240155307) (lf 3473749) (lf 105015240155307) (lf 105015240155307)) (lf 127007083520135) (lf 69825364418639))) (node (node (node (lf 110512261111941) (lf 16577781959) (lf 110512261111941) (lf 110512261111941)) (node (lf 10551960982613777399822) (lf 3219847) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7986405399) (lf 3187075) (lf 7986405399) (lf 7986405399)) (lf 936861435992506508)) (node (node (lf 112711552868493) (lf 69826572574823) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239724216359) (lf 3359007) (lf 30239724216359) (lf 30239724216359)) (lf 68723570860077) (lf 8855446076609906933904)) (node (node (lf 11879456909) (lf 13724936101521842143284) (lf 11879456909) (lf 11879456909)) (node (lf 129205167038635) (lf 3375425) (lf 129205167038635) (lf 129205167038635)) (lf 17248559289) (lf 8255135771)) (node (node (lf 14563877015) (lf 14020088509751603462204) (lf 14563877015) (lf 14563877015)) (node (lf 8781505959783715618958) (lf 3293533) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 114912455614661) (lf 140202699579551)))) (node (node (node (node (lf 4630683653) (lf 17248821469) (lf 4630683653) (lf 4630683653)) (node (lf 10404369013426501148682) (lf 69826975096895) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 132503030800529) (lf 3424613) (lf 132503030800529) (lf 132503030800529)) (lf 50032947060747)) (node (node (lf 5033517067) (lf 108807456308923179341512744) (lf 5033517067) (lf 5033517067)) (node (lf 12953297049) (lf 3358987) (lf 12953297049) (lf 12953297049)) (node (lf 35737953542185) (lf 1245208) (lf 35737953542185) (lf 35737953542185)) (lf 114912858300615)) (node (node (lf 25840603750411) (lf 132507192058063) (lf 25840603750411) (lf 25840603750411)) (node (lf 819750800968704134) (lf 3506473) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823350956087) (lf 14832804037)) (node (node (lf 10182981059645553156100) (lf 139654554501302) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 90673421238057828838834188) (lf 3408201) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 125907571875973) (lf 105181121517887267174711324))) (node (node (node (lf 2617368583) (lf 7047258181) (lf 2617368583) (lf 2617368583)) (node (lf 33537050976269) (lf 140204578824415) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094107701) (lf 3342703) (lf 4094107701) (lf 4094107701)) (lf 1679437)) (node (node (lf 42332338626571) (lf 16846250187) (lf 42332338626571) (lf 42332338626571)) (node (lf 29140078370853) (lf 3195157) (lf 29140078370853) (lf 29140078370853)) (lf 106115288604825) (lf 8191291231262545068174)) (node (node (lf 113811198713999) (lf 9372026984762097385646) (lf 113811198713999) (lf 113811198713999)) (node (lf 92919941079177) (lf 3162419) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372719) (lf 16577667287)) (node (node (lf 30238247673863) (lf 69827377979451) (lf 30238247673863) (lf 30238247673863)) (node (lf 61026049810447) (lf 3408207) (lf 61026049810447) (lf 61026049810447)) (lf 47834057990151) (lf 53332690034767))) (node (node (node (lf 7305658333200028598407) (lf 7047274567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 17044242358287) (lf 141304224686273) (lf 17044242358287) (lf 17044242358287)) (node (lf 16443154581) (lf 3252619) (lf 16443154581) (lf 16443154581)) (lf 12249124504285601103884)) (node (node (lf 81000834017453136196747268) (lf 68726792429645) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125905692598437) (lf 3522841) (lf 125905692598437) (lf 125905692598437)) (lf 94905178124558541550600218) (lf 132505178579145)) (node (node (lf 149534722342924) (lf 1153054011731607728) (lf 149534722342924) (lf 149534722342924)) (node (lf 32438747488267) (lf 3506491) (lf 32438747488267) (lf 32438747488267)) (lf 1581121) (lf 1008925627905638552)) (node (node (lf 963870386419859607) (lf 68727732084845) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015105904807) (lf 3424599) (lf 105015105904807) (lf 105015105904807)) (lf 963883583378350214) (lf 105785658228184424664186958))) (node (node (node (lf 110512261243017) (lf 7584161895) (lf 110512261243017) (lf 110512261243017)) (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (node (lf 12416639127) (lf 3277179) (lf 12416639127) (lf 12416639127)) (lf 1695823)) (node (node (lf 112711552966797) (lf 69826572574767) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540153895) (lf 3490079) (lf 56628540153895) (lf 56628540153895)) (lf 68723839311925) (lf 745559)) (node (node (lf 14027202705) (lf 134705544077493) (lf 14027202705) (lf 14027202705)) (node (lf 129204361715851) (lf 3506497) (lf 129204361715851) (lf 129204361715851)) (lf 46734412161093) (lf 68725987057755)) (node (node (lf 12416393353) (lf 141304224719069) (lf 12416393353) (lf 12416393353)) (node (lf 97318524526737) (lf 3293535) (lf 97318524526737) (lf 97318524526737)) (lf 114912455614601) (lf 1144036915261587614))))) (node (node (node (node (node (lf 90119) (lf 193520556818524) (lf 90119) (lf 90119)) (node (lf 32437673631771) (lf 139105000128732) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783057) (lf 3440993) (lf 106114751783057) (lf 106114751783057)) (lf 972891882211819716)) (node (node (lf 7379454317793767399558) (lf 57731273269289) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10671595673) (lf 3416479) (lf 10671595673) (lf 10671595673)) (node (lf 12282290327) (lf 3416479) (lf 12282290327) (lf 12282290327)) (lf 61028197556239)) (node (node (lf 7527046286980976582788) (lf 69826438291535) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10847144912192706764806) (lf 3260709) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 68723570810925) (lf 6241820741)) (node (node (lf 46731190542357) (lf 8523800679) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538124898317) (lf 3227973) (lf 33538124898317) (lf 33538124898317)) (lf 46734412128261) (lf 53332555767885))) (node (node (node (lf 11074084997) (lf 843877) (lf 11074084997) (lf 11074084997)) (node (lf 86871888846986) (lf 14093884496544365527102) (lf 86871888846986) (lf 86871888846986)) (node (lf 8855301943827497287824) (lf 3391851) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829979607051)) (node (node (lf 13624254603) (lf 7315742763) (lf 13624254603) (lf 13624254603)) (node (lf 12953264273) (lf 3326221) (lf 12953264273) (lf 12953264273)) (node (lf 3825639449) (lf 1425454) (lf 3825639449) (lf 3825639449)) (lf 122609439695047)) (node (node (lf 43433863667727) (lf 140203773485263) (lf 43433863667727) (lf 43433863667727)) (node (lf 1384489) (lf 3326251) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 9003002018649834291348)) (node (node (lf 117108525670533) (lf 7986815033) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318390243469) (lf 3244363) (lf 97318390243469) (lf 97318390243469)) (lf 1026932878649892996) (lf 123709890863261))) (node (node (node (lf 9666409167489918418951) (lf 7852564549) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 10478164980977407000588) (lf 9445881521099733975230) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074901) (lf 3482023) (lf 4094074901) (lf 4094074901)) (lf 51132458688525)) (node (node (lf 24740152582149) (lf 62129722712141) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528088969221) (lf 3162391) (lf 55528088969221) (lf 55528088969221)) (lf 1531963) (lf 114912858317001)) (node (node (lf 113810124955783) (lf 1657386792662171752) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716168319113) (lf 3326259) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117023) (lf 16577650887)) (node (node (lf 47832447049751) (lf 13946306041455445753914) (lf 47832447049751) (lf 47832447049751)) (node (lf 11142112669538808283150) (lf 3195219) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12027736550504451858438) (lf 53332690001951))) (node (node (node (lf 110511187370119) (lf 7986798663) (lf 110511187370119) (lf 110511187370119)) (node (lf 34636696838159) (lf 1157564759124213952) (lf 34636696838159) (lf 34636696838159)) (node (lf 3825655831) (lf 3408249) (lf 3825655831) (lf 3825655831)) (lf 121509793849485)) (node (node (lf 112710479093899) (lf 110016824881924623630630956) (lf 112710479093899) (lf 112710479093899)) (node (lf 125906229502117) (lf 3326235) (lf 125906229502117) (lf 125906229502117)) (lf 16845856939) (lf 132506252353737)) (node (node (lf 97316511015053) (lf 8389566549) (lf 97316511015053) (lf 97316511015053)) (node (lf 10994736874783114616842) (lf 3326269) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 175926223028284) (lf 8255152219)) (node (node (lf 1261038683667218452) (lf 68727329366077) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 105015105872015) (lf 3391835) (lf 105015105872015) (lf 105015105872015)) (lf 57729259987013) (lf 140202833862871)))) (node (node (node (node (lf 1138823) (lf 15101321437) (lf 1138823) (lf 1138823)) (node (lf 32437673615371) (lf 69827243728991) (lf 32437673615371) (lf 32437673615371)) (node (lf 97318390276241) (lf 3539297) (lf 97318390276241) (lf 97318390276241)) (lf 972891882211819656)) (node (node (lf 1812045835) (lf 7047258185) (lf 1812045835) (lf 1812045835)) (node (lf 10671562897) (lf 3514795) (lf 10671562897) (lf 10671562897)) (node (lf 1515577) (lf 3359103) (lf 1515577) (lf 1515577)) (lf 61029271330831)) (node (node (lf 43431850270731) (lf 110621361578709332567834670) (lf 43431850270731) (lf 43431850270731)) (node (lf 127005338443943) (lf 3227943) (lf 127005338443943) (lf 127005338443943)) (lf 95509714816837451367415836) (lf 5704818709)) (node (node (lf 29139004465157) (lf 7986667575) (lf 29139004465157) (lf 29139004465157)) (node (lf 59927477723173) (lf 3162439) (lf 59927477723173) (lf 59927477723173)) (lf 11953940565910847266820) (lf 53332555702301))) (node (node (node (lf 13221601413) (lf 1892581) (lf 13221601413) (lf 13221601413)) (node (lf 1286173) (lf 141304358985951) (lf 1286173) (lf 1286173)) (node (lf 483383) (lf 3244397) (lf 483383) (lf 483383)) (lf 129206509478091)) (node (node (lf 11476885643) (lf 8255266891) (lf 11476885643) (lf 11476885643)) (node (lf 864778000343957648) (lf 3375377) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 3825541145) (lf 1687630) (lf 3825541145) (lf 3825541145)) (lf 122609439694991)) (node (node (lf 96216999387275) (lf 140203773452463) (lf 96216999387275) (lf 96216999387275)) (node (lf 1333096278779019300) (lf 3522861) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 69823216672799) (lf 6376054807)) (node (node (lf 954862087519273109) (lf 206716105818168) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 96768634470540) (lf 3375437) (lf 96768634470540) (lf 96768634470540)) (lf 47834058006599) (lf 139103053717661))) (node (node (node (lf 13355786375) (lf 16443547845) (lf 13355786375) (lf 13355786375)) (node (lf 10478164998020038557708) (lf 141304359002353) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 7852171285) (lf 3195253) (lf 7852171285) (lf 7852171285)) (lf 59928551661581)) (node (node (lf 42334217707533) (lf 59930564993069) (lf 42334217707533) (lf 42334217707533)) (node (lf 10773132750418941878276) (lf 3293463) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 8254890043) (lf 123709085573321)) (node (node (lf 7600770206283894702214) (lf 141303419363537) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 828755251310133384) (lf 3522869) (lf 828755251310133384) (lf 828755251310133384)) (lf 105015642808479) (lf 123709622509769)) (node (node (lf 87421443301511) (lf 140204713140411) (lf 87421443301511) (lf 87421443301511)) (node (lf 11142328850567594819598) (lf 3342675) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 113812943986823) (lf 69825364451407))) (node (node (node (lf 110510650499205) (lf 16577847527) (lf 110510650499205) (lf 110510650499205)) (node (lf 10551816850382935736334) (lf 3162371) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7986470967) (lf 3506553) (lf 7986470967) (lf 7986470967)) (lf 121509793800333)) (node (node (lf 112709673787525) (lf 69826572574827) (lf 112709673787525) (lf 112709673787525)) (node (lf 1026919682362613892) (lf 3473693) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738222026781) (lf 8855446076609906966728)) (node (node (lf 14026940559) (lf 68727329300565) (lf 14026940559) (lf 14026940559)) (node (lf 96218878664843) (lf 3309887) (lf 96218878664843) (lf 96218878664843)) (lf 141300197744825) (lf 6376087579)) (node (node (lf 153935386189846) (lf 14020088513050675347516) (lf 153935386189846) (lf 153935386189846)) (node (lf 8781505959783715651750) (lf 3195229) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477237857281687620) (lf 140202833862815)))) (node (node (node (node (lf 2483134469) (lf 141302345474265) (lf 2483134469) (lf 2483134469)) (node (lf 10404224882845128286218) (lf 69827243532351) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 132503030833297) (lf 3260771) (lf 132503030833297) (lf 132503030833297)) (lf 58829174317131)) (node (node (lf 5033287691) (lf 7584161833) (lf 5033287691) (lf 5033287691)) (node (lf 15100797073) (lf 3424519) (lf 15100797073) (lf 15100797073)) (node (lf 31339772715033) (lf 3506559) (lf 31339772715033) (lf 31339772715033)) (lf 12322920488879339945998)) (node (node (lf 25840603766799) (lf 132507192090831) (lf 25840603766799) (lf 25840603766799)) (node (lf 100617059360903) (lf 3408169) (lf 100617059360903) (lf 100617059360903)) (lf 69823350956091) (lf 14564368581)) (node (node (lf 10182836931263069331460) (lf 140204310323383) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11068532865973856059428) (lf 3293511) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 112713432342661) (lf 68725718556701))) (node (node (node (lf 7231862348606289805445) (lf 1876069) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33537051025421) (lf 141304358887615) (lf 33537051025421) (lf 33537051025421)) (node (lf 1532087) (lf 3244399) (lf 1532087) (lf 1532087)) (lf 128656686547147)) (node (node (lf 1155085) (lf 16846282987) (lf 1155085) (lf 1155085)) (node (lf 1008911880251703440) (lf 3490065) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 106115288703145) (lf 2080894) (lf 106115288703145) (lf 106115288703145)) (lf 131405532684431)) (node (node (lf 113809185431687) (lf 9372026984762366017710) (lf 113809185431687) (lf 113809185431687)) (node (lf 1333122668064743460) (lf 3457327) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 106115691405487) (lf 12618104422856248573974)) (node (node (lf 17044108140551) (lf 2056315) (lf 17044108140551) (lf 17044108140551)) (node (lf 61026049810471) (lf 3490125) (lf 61026049810471) (lf 61026049810471)) (lf 47833655336967) (lf 1135030266232471708))) (node (node (node (lf 11208417415) (lf 1892455) (lf 11208417415) (lf 11208417415)) (node (lf 14832345229) (lf 141304358904001) (lf 14832345229) (lf 14832345229)) (node (lf 16443187381) (lf 3162487) (lf 16443187381) (lf 16443187381)) (lf 12249124496039062568972)) (node (node (lf 42334217805837) (lf 68727060930637) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773348927599370608644) (lf 3424537) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 3959775259) (lf 123709085573265)) (node (node (lf 149534722342924) (lf 140753663541456) (lf 149534722342924) (lf 149534722342924)) (node (lf 32438747504683) (lf 3506487) (lf 32438747504683) (lf 32438747504683)) (lf 7084410014100092207262) (lf 123709622493337)) (node (node (lf 100615985488007) (lf 138555311341754) (lf 100615985488007) (lf 100615985488007)) (node (lf 97318524510351) (lf 3490133) (lf 97318524510351) (lf 97318524510351)) (lf 127008023109831) (lf 52232641437727))) (node (node (node (lf 92919001391241) (lf 16577781927) (lf 92919001391241) (lf 92919001391241)) (node (lf 10551960982613777367054) (lf 3227907) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 93696104730989123407757334) (lf 3195259) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 990906280989769868)) (node (node (lf 95118293049477) (lf 62129856897103) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841275035655) (lf 3408159) (lf 25841275035655) (lf 25841275035655)) (lf 68723570860061) (lf 8855446076609772716176)) (node (node (lf 14026940557) (lf 139104664461525) (lf 14026940557) (lf 14026940557)) (node (lf 129204227498123) (lf 3408193) (lf 129204227498123) (lf 129204227498123)) (lf 17248559281) (lf 104576584825608357357895706)) (node (node (lf 10268876937) (lf 141304224768245) (lf 10268876937) (lf 10268876937)) (node (lf 8781505959233624260750) (lf 3342685) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119310502125765) (lf 140202699514015)))) (node (node (node (node (lf 4630814725) (lf 15101272273) (lf 4630814725) (lf 4630814725)) (node (lf 87421711769739) (lf 69826438225983) (lf 87421711769739) (lf 87421711769739)) (node (lf 132504104607889) (lf 3457381) (lf 132504104607889) (lf 132504104607889)) (lf 58829040082955)) (node (node (lf 80396297311661228071944203) (lf 1925227) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15100780697) (lf 3457291) (lf 15100780697) (lf 15100780697)) (node (lf 35737953542169) (lf 1277980) (lf 35737953542169) (lf 35737953542169)) (lf 122609573945547)) (node (node (lf 43432789794827) (lf 132507192058031) (lf 43432789794827) (lf 43432789794827)) (node (lf 1035927981531660455) (lf 3522857) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738356146207) (lf 16443482325)) (node (node (lf 86321931657349) (lf 139654554370230) (lf 86321931657349) (lf 86321931657349)) (node (lf 11068532865973856010252) (lf 3424585) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 125908377247941) (lf 123709890928845))) (node (node (node (lf 4764852231) (lf 7047258149) (lf 4764852231) (lf 4764852231)) (node (lf 51129237020685) (lf 140204578824383) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639461) (lf 3375473) (lf 3825639461) (lf 3825639461)) (lf 51132458688581)) (node (node (lf 24740957888523) (lf 16846250155) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741763391493) (lf 3227925) (lf 24741763391493) (lf 24741763391493)) (lf 864792845495992488) (lf 8781587041621250719886)) (node (node (lf 96217938911371) (lf 9372022478413690945710) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716705222823) (lf 3195187) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372703) (lf 14564384919)) (node (node (lf 47830433718279) (lf 68727732002907) (lf 47830433718279) (lf 47830433718279)) (node (lf 34637770711055) (lf 3457359) (lf 34637770711055) (lf 34637770711055)) (lf 56630151012359) (lf 69825498701915))) (node (node (node (lf 84122371432583) (lf 7047274535) (lf 84122371432583) (lf 84122371432583)) (node (lf 34636696870935) (lf 141304224555201) (lf 34636696870935) (lf 34636696870935)) (node (lf 1098979476296204436) (lf 3277175) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 114912724082885)) (node (node (lf 86321394720907) (lf 68726792429613) (lf 86321394720907) (lf 86321394720907)) (node (lf 99517145063557) (lf 3162395) (lf 99517145063557) (lf 99517145063557)) (lf 12819325099) (lf 114912724066449)) (node (node (lf 18253750286) (lf 1153054011731607728) (lf 18253750286) (lf 18253750286)) (node (lf 58827831894059) (lf 3522875) (lf 58827831894059) (lf 58827831894059)) (lf 35738356260921) (lf 977398781112287384)) (node (node (lf 963870386017198214) (lf 68727732084797) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 96218744414351) (lf 3473751) (lf 96218744414351) (lf 96218744414351)) (lf 1035941177416278150) (lf 105784551419033653416149022))) (node (node (node (lf 6198790635083801870468) (lf 62129454243913) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 14966579351) (lf 3293443) (lf 14966579351) (lf 14966579351)) (node (lf 16577405111) (lf 3309947) (lf 16577405111) (lf 16577405111)) (lf 52232104534087)) (node (node (lf 6346382602072256233604) (lf 62129856700463) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56627600613383) (lf 3522847) (lf 56627600613383) (lf 56627600613383)) (lf 35738221912093) (lf 185823505596500)) (node (node (lf 7674638247921714299016) (lf 138554908639412) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1053944578930204810) (lf 3522881) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 55530505183301) (lf 53332555816989)) (node (node (lf 14564139161) (lf 1153060609606975708) (lf 14564139161) (lf 14564139161)) (node (lf 132503030849709) (lf 3318163) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013061) (lf 1843297))))) (node (node (node (node (node (lf 141837671120900) (lf 23623114846) (lf 141837671120900) (lf 141837671120900)) (node (lf 50029859676187) (lf 140754468896988) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607919) (lf 3473761) (lf 132504104607919) (lf 132504104607919)) (lf 7969930299079227113608)) (node (node (lf 7379454317793767399556) (lf 7584161893) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10671595665) (lf 3424517) (lf 10671595665) (lf 10671595665)) (node (lf 16577388711) (lf 3473789) (lf 16577388711) (lf 16577388711)) (lf 61029271330887)) (node (node (lf 1171471) (lf 69826438291503) (lf 1171471) (lf 1171471)) (node (lf 10847144912193109417990) (lf 3309861) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 68723570810909) (lf 7852499029)) (node (node (lf 29138736029701) (lf 8523800663) (lf 29138736029701) (lf 29138736029701)) (node (lf 59927477723179) (lf 3260741) (lf 59927477723179) (lf 59927477723179)) (lf 55530505150469) (lf 68725987057749))) (node (node (node (lf 13221568645) (lf 876645) (lf 13221568645) (lf 13221568645)) (node (lf 102265185861787) (lf 14093884494345342271550) (lf 102265185861787) (lf 102265185861787)) (node (lf 8855301943827363070096) (lf 3457387) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175328513094859710474)) (node (node (lf 10403045515) (lf 8255299691) (lf 10403045515) (lf 10403045515)) (node (lf 15100747921) (lf 3211535) (lf 15100747921) (lf 15100747921)) (node (lf 35737953443865) (lf 1572928) (lf 35737953443865) (lf 35737953443865)) (lf 131405532717255)) (node (node (lf 81605370723237347941498886) (lf 140203773485231) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 57727112241189) (lf 3391789) (lf 57727112241189) (lf 57727112241189)) (lf 69823216705567) (lf 1761367)) (node (node (lf 117110136283269) (lf 7852597305) (lf 117110136283269) (lf 117110136283269)) (node (lf 792728653582860428) (lf 3260747) (lf 792728653582860428) (lf 792728653582860428)) (lf 1026937276696404100) (lf 139103322218653))) (node (node (node (lf 9597689991) (lf 7852564517) (lf 9597689991) (lf 9597689991)) (node (lf 10478164998020038606868) (lf 9445881521099197104318) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7852236853) (lf 3506545) (lf 7852236853) (lf 7852236853)) (lf 59928551710733)) (node (node (lf 42332338626565) (lf 62129722712109) (lf 42332338626565) (lf 42332338626565)) (node (lf 29140078338053) (lf 3211543) (lf 29140078338053) (lf 29140078338053)) (lf 4228358203) (lf 123709085573325)) (node (node (lf 113811198697607) (lf 202317723713644) (lf 113811198697607) (lf 113811198697607)) (node (lf 6789194545579406164104) (lf 3391797) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911243935) (lf 14430036119)) (node (node (lf 47832446984199) (lf 13946297033705294348346) (lf 47832446984199) (lf 47832446984199)) (node (lf 11142328850567594852390) (lf 3227987) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12027736550504854511622) (lf 69825498701903))) (node (node (node (lf 110512261111943) (lf 7986798631) (lf 110512261111943) (lf 110512261111943)) (node (lf 52228882882575) (lf 9482770506746634698944) (lf 52228882882575) (lf 52228882882575)) (node (lf 7986421815) (lf 3424633) (lf 7986421815) (lf 7986421815)) (lf 121510062301381)) (node (node (lf 112711552835723) (lf 110016382146554406048989228) (lf 112711552835723) (lf 112711552835723)) (node (lf 125905692565637) (lf 3375389) (lf 125905692565637) (lf 125905692565637)) (lf 16845856923) (lf 123709085524113)) (node (node (lf 9731956873) (lf 8389566517) (lf 9731956873) (lf 9731956873)) (node (lf 10994736881380184383498) (lf 3211583) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 175926223028280) (lf 6241869851)) (node (node (lf 153933305790484) (lf 68727329235005) (lf 153933305790484) (lf 153933305790484)) (node (lf 131404458746023) (lf 3473755) (lf 131404458746023) (lf 131404458746023)) (lf 1477237857281687620) (lf 123710025162911)))) (node (node (node (node (lf 9262121092) (lf 15101321433) (lf 9262121092) (lf 9262121092)) (node (lf 50029859659787) (lf 69827243728959) (lf 50029859659787) (lf 50029859659787)) (node (lf 132503030833321) (lf 3162467) (lf 132503030833321) (lf 132503030833321)) (lf 972891882211803272)) (node (node (lf 2885787659) (lf 7047258153) (lf 2885787659) (lf 2885787659)) (node (lf 12953313433) (lf 3547567) (lf 12953313433) (lf 12953313433)) (node (lf 35737953558569) (lf 3383707) (lf 35737953558569) (lf 35737953558569)) (lf 12322920488879339946054)) (node (node (lf 17043571204103) (lf 110620845065368920025317422) (lf 17043571204103) (lf 17043571204103)) (node (lf 100616656707719) (lf 3260711) (lf 100616656707719) (lf 100616656707719)) (lf 1564735) (lf 7852433429)) (node (node (lf 46731190509573) (lf 69826975162455) (lf 46731190509573) (lf 46731190509573)) (node (lf 59926403915789) (lf 3211591) (lf 59926403915789) (lf 59926403915789)) (lf 11953940565911115702276) (lf 68725987057693))) (node (node (node (lf 11074183301) (lf 1925349) (lf 11074183301) (lf 11074183301)) (node (lf 15944730714125) (lf 141304358985919) (lf 15944730714125) (lf 15944730714125)) (node (lf 168229171806260) (lf 3260781) (lf 168229171806260) (lf 168229171806260)) (lf 113813212455051)) (node (node (lf 13624369291) (lf 8255266859) (lf 13624369291) (lf 13624369291)) (node (lf 1008893188419813520) (lf 3408145) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 106115288719529) (lf 1835104) (lf 106115288719529) (lf 106115288719529)) (lf 131405532717199)) (node (node (lf 113809185431691) (lf 131407143362735) (lf 113809185431691) (lf 113809185431691)) (node (lf 10920940896786378440740) (lf 3359023) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 69823216607263) (lf 7986667591)) (node (node (lf 954862087250813060) (lf 1693418338862825528) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 95119165653132) (lf 3391821) (lf 95119165653132) (lf 95119165653132)) (lf 56630151028807) (lf 139103053652125))) (node (node (node (lf 10134610055) (lf 16443547813) (lf 10134610055) (lf 10134610055)) (node (lf 10537361557) (lf 141304359002337) (lf 10537361557) (lf 10537361557)) (node (lf 93091568025198314593222676) (lf 3277173) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 59929625468941)) (node (node (lf 24740957888517) (lf 68727060930661) (lf 24740957888517) (lf 24740957888517)) (node (lf 10773348927599370633253) (lf 3326231) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 4228341803) (lf 132505178595529)) (node (node (lf 7600842263877932630150) (lf 141303419363505) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 828759099802173576) (lf 3359031) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551833775) (lf 123709622509721)) (node (node (lf 100615985504407) (lf 139105067163835) (lf 100615985504407) (lf 100615985504407)) (node (lf 91277957943849737030778894) (lf 3391829) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 127008023060679) (lf 52232909873183))) (node (node (node (lf 92919001325701) (lf 16040911047) (lf 92919001325701) (lf 92919001325701)) (node (lf 10551960965571011592206) (lf 3187075) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3691307031) (lf 3539321) (lf 3691307031) (lf 3691307031)) (lf 990906280989769924)) (node (node (lf 95118293082253) (lf 62129856929871) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026919682631049348) (lf 3490077) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 68723839311931) (lf 8265082710607389065360)) (node (node (lf 9731940489) (lf 68727329300533) (lf 9731940489) (lf 9731940489)) (node (lf 129204361732267) (lf 3326271) (lf 129204361732267) (lf 129204361732267)) (lf 12953575601) (lf 8255135819)) (node (node (lf 153935386189844) (lf 14020088513050675216444) (lf 153935386189844) (lf 153935386189844)) (node (lf 8781442908838841073806) (lf 3244381) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 180326886875206) (lf 140202699579599)))) (node (node (node (node (lf 4630618117) (lf 15101305049) (lf 4630618117) (lf 4630618117)) (node (lf 10404368998033204142090) (lf 69826975227999) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106114751733905) (lf 3309923) (lf 106114751733905) (lf 106114751733905)) (lf 43435877294091)) (node (node (lf 2885902347) (lf 62129453998121) (lf 2885902347) (lf 2885902347)) (node (lf 15101075615) (lf 3457287) (lf 15101075615) (lf 15101075615)) (node (lf 3825655849) (lf 3539327) (lf 3825655849) (lf 3825655849)) (lf 12322920488879339913230)) (node (node (lf 43432789811215) (lf 132507192090799) (lf 43432789811215) (lf 43432789811215)) (node (lf 127005875364007) (lf 3424553) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211759) (lf 16443449557)) (node (node (lf 10182981046451145187332) (lf 140204310192311) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11068532857727317475340) (lf 3342663) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 125908377215173) (lf 68725718491165))) (node (node (node (lf 1105927) (lf 7315726437) (lf 1105927) (lf 1105927)) (node (lf 51129237069837) (lf 141304358756543) (lf 51129237069837) (lf 51129237069837)) (node (lf 12483739828) (lf 3285391) (lf 12483739828) (lf 12483739828)) (lf 128656552321162)) (node (node (lf 15944059559947) (lf 16040943819) (lf 15944059559947) (lf 15944059559947)) (node (lf 1008911880117485712) (lf 3522833) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 106115288703129) (lf 131406606491791)) (node (node (lf 96217938927759) (lf 8855513644349823500462) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318121824421) (lf 3506479) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405471) (lf 14967054551)) (node (node (lf 30238650343447) (lf 69827377979499) (lf 30238650343447) (lf 30238650343447)) (node (lf 34637770743823) (lf 3539277) (lf 34637770743823) (lf 34637770743823)) (lf 56629748359175) (lf 1135030266232406172))) (node (node (node (lf 13355901063) (lf 7449944167) (lf 13355901063) (lf 13355901063)) (node (lf 990878240020267148) (lf 141304358772929) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12148056213) (lf 3211639) (lf 12148056213) (lf 12148056213)) (lf 12249124504285601153036)) (node (node (lf 80999653353768227677749252) (lf 68727060930605) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517413531813) (lf 3473689) (lf 99517413531813) (lf 99517413531813)) (lf 8254873643) (lf 132505178595473)) (node (node (lf 149534722342924) (lf 140753663541424) (lf 149534722342924) (lf 149534722342924)) (node (lf 25841543503883) (lf 3359035) (lf 25841543503883) (lf 25841543503883)) (lf 9371810785588751548590) (lf 119311307448473)) (node (node (lf 118208171532423) (lf 139654822969530) (lf 118208171532423) (lf 118208171532423)) (node (lf 131403519221931) (lf 3539285) (lf 131403519221931) (lf 131403519221931)) (lf 118211393151111) (lf 69825364418591))) (node (node (node (lf 110511187435657) (lf 15503777959) (lf 110511187435657) (lf 110511187435657)) (node (lf 10671579279) (lf 3252619) (lf 10671579279) (lf 10671579279)) (node (lf 12819308727) (lf 3219847) (lf 12819308727) (lf 12819308727)) (lf 990904631520952460)) (node (node (lf 112710479093893) (lf 62129856897071) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628003282983) (lf 3440927) (lf 56628003282983) (lf 56628003282983)) (lf 35738221977645) (lf 712789)) (node (node (lf 11879456905) (lf 139104664461493) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649227) (lf 3440961) (lf 102816082649227) (lf 102816082649227)) (lf 1153027620231119024) (lf 1810525)) (node (node (lf 12416393365) (lf 141304224768221) (lf 12416393365) (lf 12416393365)) (node (lf 97318524526761) (lf 3211615) (lf 97318524526761) (lf 97318524526761)) (lf 110514274869385) (lf 1008928926440472734)))) (node (node (node (node (lf 9592613182896179609605) (lf 17248821465) (lf 9592613182896179609605) (lf 9592613182896179609605)) (node (lf 102815008792731) (lf 14093884496544902529118) (lf 102815008792731) (lf 102815008792731)) (node (lf 7084346957107568115856) (lf 3539301) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979639883)) (node (node (lf 9597722763) (lf 7449976939) (lf 9597722763) (lf 9597722763)) (node (lf 12953297041) (lf 3178765) (lf 12953297041) (lf 12953297041)) (node (lf 4362543157) (lf 1294366) (lf 4362543157) (lf 4362543157)) (lf 131405666967755)) (node (node (lf 25840603750407) (lf 140203907735759) (lf 25840603750407) (lf 25840603750407)) (node (lf 1035923583082487942) (lf 3244331) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823350956079) (lf 16443416773)) (node (node (lf 99516339658901) (lf 135805122822326) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390292645) (lf 3457353) (lf 97318390292645) (lf 97318390292645)) (lf 117111747289221) (lf 139103322218709))) (node (node (node (lf 2617434119) (lf 7852630117) (lf 2617434119) (lf 2617434119)) (node (lf 51131384569877) (lf 140204578693311) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825639445) (lf 3408241) (lf 3825639445) (lf 3825639445)) (lf 59928551710789)) (node (node (lf 42333143932939) (lf 15772246187) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528357437477) (lf 3277077) (lf 55528357437477) (lf 55528357437477)) (lf 864792845495992472) (lf 8781650092566125297806)) (node (node (lf 113810124955787) (lf 1974385) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716168335497) (lf 3227955) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117047) (lf 14967038151)) (node (node (lf 47832447000599) (lf 68727731871803) (lf 47832447000599) (lf 47832447000599)) (node (lf 61027123585063) (lf 3490127) (lf 61027123585063) (lf 61027123585063)) (lf 12027736550504854519879) (lf 53332690034719))) (node (node (node (lf 92918464454791) (lf 7986864231) (lf 92918464454791) (lf 92918464454791)) (node (lf 52228882915351) (lf 141303419248833) (lf 52228882915351) (lf 52228882915351)) (node (lf 1499191) (lf 3309943) (lf 1499191) (lf 1499191)) (lf 114912724082829)) (node (node (lf 95117487743115) (lf 59930162339885) (lf 95117487743115) (lf 95117487743115)) (node (lf 125906229469349) (lf 3244315) (lf 125906229469349) (lf 125906229469349)) (lf 12819325083) (lf 132506252353741)) (node (node (lf 18253750284) (lf 140753663295664) (lf 18253750284) (lf 18253750284)) (node (lf 58827026554891) (lf 3178813) (lf 58827026554891) (lf 58827026554891)) (lf 1441187619047702584) (lf 1008925627771322520)) (node (node (lf 963870386419851398) (lf 68727732019261) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 131403384971431) (lf 3490135) (lf 131403384971431) (lf 131403384971431)) (lf 1035945575462789254) (lf 105785658228184424664186910))) (node (node (node (lf 7379382255801213173892) (lf 62129454243881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 14966579343) (lf 3318163) (lf 14966579343) (lf 14966579343)) (node (lf 12819292327) (lf 3342715) (lf 12819292327) (lf 12819292327)) (lf 61028197556295)) (node (node (lf 7526974222789667537028) (lf 69826438324303) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 30239724199943) (lf 3178789) (lf 30239724199943) (lf 30239724199943)) (lf 68723839311917) (lf 1761493)) (node (node (lf 1220629) (lf 138554908508340) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422538) (lf 3547567) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 42336097181701) (lf 68725718605901)) (node (node (lf 7969822186296669536392) (lf 140754468946164) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783081) (lf 3342687) (lf 106114751783081) (lf 106114751783081)) (lf 114912455598217) (lf 193520556818524))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x326c1428c9f1c6237345bd8a8d181236144044bef97de1e6a718ccb3045e3274100801302fe02d4265844504ae06543d78abd195629dc0668b610a1938be62d8bc69c5b06f40f64197845e3274100817f016a065c6c2c77704ad065e009808d045e156c7078153032e078415a8259195e38b426584451b0a08542178adf092229dc53a8007037636c44044e2d8ab6383c0a9819703c20ad412c8caf045e023470c8df69c4b1bdc396819b087e07b20cbc197045e327464d8285193e004c0468e0f195e08040bf80b5099611146c28257032a10bc3bb8ab90a3229bc4048a6d15ba300400382191526043c0e087bf15e609d20cbc22f193a326c1428c9f002602347078caf1b9a2dcc5bd8a93151a2bcc60488090f0e1d9c7148e25032e1bf40038ab90f8a043c0e18a6f04ea2b7426882189c571f144024e0f845e3274100817f016a383c12b4b999772323c5cc4e258ece1c245368e2514e937fe6ff819a9c531d9c3848bc3178e38965378a7715722b7c7124e279aa224841f94e25843210ac0cd4dc592323712707c22f193a32641438c9f053e329c14c8c9b1c1e32ba711ccb1196a329449089589ad3328c6b48ca09c4324844ad4e1f978e387662d8ade98e331cc6384e0f8eee08bc04680131c1e132c2228d85085e14642488e1b8ace38666d188089b0b11142658d849c2f201470acda30acd384e6058b7a9c1f08bc3bb808d0026383a374c6e91951384659d842e9c1f20246048a8d16f615a42b28491093a1344706c42f1b0b2cec59f8a6f14ee2ae456f8d850335382e226870f03362ae45378b3b178610bc10886fc9bcf0574087825b000e07b45368a79087e29bc53d8ab91682379a704cabf1c0f34240034afb951a2bea702c7ef123e1ae2701c519038209d2700c6fd157231cc5e14dcd9b9a15a42b286f9042210fc23081971bff10bc55c8c73167537f648e8917106537362b48565087e13446e64dfb80f632826fccc7717ed37de2b48565092212742688dbd042937d66cd85649be715a46f8cd9d129537be0d981ec9bdb15946f5cd9b02b937a66ea85629bcf10bc6f2c19b09b21c3c4f74de3901237860ae8ddf980e37766228ab29bb705746ecc5691b37366c5594dd7981a15946eaca8f16f9374e17a81ed1ba30ccc6e7cad71633311458c4dcd843235cc0ca4db59b6a20226e5ca6f17861bf2690cc091a4227c26e4c8d91b8f251c6c088049b8b244c4194dc3879630046e0cc8f165d36fe035800e9b7b10bc6ddcadf1b73316c59f4db78dfe1ec26dacd81129536ce6228c429b6307b46d7cd95180936b6656891f196136ae22689f29b5335e44f94da78ac636964018da396f636866058c089b3f15946cecc431b3731145bc4d9983da365e5bb8d9598d22b526c9c7e5148a292445a89d49b2331246c7c3331b1b2a3c58e4d8b991e32326c4c9bb0ee6086456f8a77167e2f1c217818b0df9361e6428c829b0b1be410c4d8380da32a26c0cc43188a301a6bfca45196935f638987370e0135ee034800e9af3320c6428b749aef01d46504d758b6217a26b9cadd18e62ae26b8c897129535be2ca860e9adb14042b24d6b88fa11dc5224d6985b20ec26b3c309086d35963f4893102761b543604d63874e328a6a5c8eb11f2352c1f84d518a9235426b0ccc10c7202c41fa4d5f8f3e1c026aec7e91262291a6adc4fd1a920b5459d8d5998e62bfa6abc549139a29126aac9271396290a6a9ca41149227346a8c54f086d28fe51f8a3b07e5353e0c081851a1535362bf857b1a17001c68586fc9a9704ec6564d4989f213b42174d47826604b40074d45820e04ec13987d91959350e2178b3d167e29cc53b8b0b163e350c1e383cb060a099c4338a269a870d9c41488af060a289413383cc9a830d6c08d83ca9a7f103c4af4d3d8836257a69dc927125a20ca69cc963136534de1cc8d3595da2ca66228b288ba7183c30685930b2a20cc2e9800e9a671b64678860f0c1a208c2c8873f0e0134c64f989b3190632146324d2f90de20ca696c543194934ae6018d29990a2eba693c13b02f934964d989ad10f62642691caef1a43302c6444d1f8dae347640087c91959346e4ad8cb09a33231c68bcc17105534561aa83ca9a271e3c6778ce7178631cc6254d1190c60c12687c83f108e0e72686c00714fe29f2685cbc91a1330dc53c4d07930634165208cb4895f12bc25a84369a07144c2b14d01922e329267fcc0319fb32145744cfb95e6323c6004cf9924232d267bc893136533d644a89b299e7183430785910b261c042e785950ba220cc0078631016533c63a687530e0133be3be87890df933b614a8c9899d71e3c404417b82f63262667c809100e1e246674ce9825e04d40b1800f0b2a19c2673c70712e5339606f836d0755338e43d888710553386316867499bf144c3df821104e2337613980390391336e391845b1301336644989a899af32841868ca499ab2344462882a99a71b142ca86b919a318bc0074ccf8f761f0437e4ccd891a12a41a6c34d1941332e44985e6999317242cb87008d3719dc34d8678998f328465182db0761331636e85930cf1330e47788f5105533060558638997f19e4350867687ab0ebc1d883d506fd32f635c86c1015618da65dc8d9129532e636086c30d9618da65bc9491296217c44f882a88cf26cc4d484671321) (ReplayFast.packedGroup 6 0x22f44ea4d75892610fc0098d749d5f1f1c5134e5b8be217bc38685b11c1135d66518cb1081e257c36d86c9195232b44048c051cb62a242178b9d16762d045378a7b157229e40cc80070e1a35d274ac91d122e20cc16d8e9506913aa62898285193d396e2778c09151a2dec2b285111cb63aa2756c5ef007a0572755c43f0026065455c8a6f167632746578cb319361ddc1428493193e10bc289880909de375a754c5110a2a329471d8cb49d4f329c2548ca09d4b20944884ea39b162dca750c15d1d3f377c4024e099c12066274ec6c90c5a19ca74dce4d1559347665384ab1a393a662178e7995062d1268ece79194e3a1468e4e9587be0eaa749c27104e600e40038a6d14e229bc5398ab9158e066437b81c89aaf2bcc1394d1d9a3a326464d84a9194201d464f8777091a32bc0bf8e950f523a4c3808cb10e863a5c28785210a3a32d46528e7f1aad3a5e11d8e6a9d2b32846578c9f1d2a328c2068c9b00ea08b421f848d002605fc65587b3017e1bfc3818713033207fc55c8a6f14da001c01b81df090a0d3a74acc9b00ea08ec246817f01aa32ac3d48e930e0232c43a18e91180e30245458a8d18862dec2b2850f0a42147465a8d5719491d0e39b874303fd355e6ab81ff0ea21cec6548a49112623ac4a44d578e92074c5228a491aae27e469d843705be1172748c7771011347664c84a9194208b46578e910f6e1ed431d8c991942328c2068c9b00ea327c3bb843f091a08bc009817f016a1bfc3818713033207fc55c8abd036629bc53b8b3b154203640458e9508be14640ef826d009e2bcc0be8a930d96300468e4e95885e144c1368af3152630044044e91847608b465780bd1d221ed2749c41b0dc6257a748cc9b00ea327c21f848d045e004c0bf86ff0e061c4c0cc81ff157229bc5368007006e077c22f8bc29d1f38040cc4e8d991e2ee26fbc4151bed3a2e0038a9f19bf31cc5364bc383322ae45378a6d158a2cec5e18007085e144c66f8e4f0ac93a1e6478b7299bf144c7438cdf0df93a2639681c89d0f1f140e182709ce31f2c2908e7110093a1664d828d19313a0e4048e819b02251a73fcd81101139f65458c43129539ee47c89489cf3329c73bc4ab1cdd39d61b78ca49ce71aec6564e7199f609c2737cc991cdb327414c8c9a9af701746bd4287993a32641438c9e826304c40074dbf80be36fa735ce190ac939a626b83949c1b2cbc6478c3c845f08bc64e81970546383272fc895128533866708cac9cb7100c6524e5782ba0f2c729cdc11559383672b8ca7032e08bc64e808d0402004c0bf80b51cb6327c12b87770f4e1e8465987010e4e12ac72984d10a4214647058e0d09f615a46bc8e5e9ca7329c1178013011a395c72d8c9f0956394c73485669ccf257c6584e539cae396c64f8ca71ca612ac7338e389cd3132c2228e0d036e3662733cca704b636642b34e6592aa32c2731c1ed1cc331b456ccc0b15b1397e4f789f30ee622844e4821918fa2b8e5fe8ae29cbb045c0ae4e5b832e08bc1458c9c9cb31b946544e57832e08bc64e8e55853a326a729c197045e394664e82a11931393e5b98e4d991e2bca725ca931559392616d82d71a21391e24684ad0aee328416b82149c3f086470f86fc9c8b32841848ca49c8723ac48f86951959390632685f09c7f0bd41e24e3d94ea001a71dc92112ad38e60ae8e0f9b36157a0cbce0f045e02d40cb8c9d02fe080412b87771c6f378c6574de595162acc0ae4d11842a15dc2578981139a27fa10ac5390a7e10da0cbc215045e32740bf80b50402065c65382570eee32bc7078809180a2a2456a8289193e0a6c64d808d0026096c0f6843f1bc908561178c9d02fe02d41008197194e095c3bb8caf1c1e20246038a8b15660a2464f821504c6057266ac3cb1a220f1256ec2d7076108561178c9d02fe02d410082570eee32bc7078809180e2a2c559821502b9150e52d895e842b134426c842b045e32740bf80b50402065c653821504ae1ddc6578e0f1012301c5458c43180a2a245ce8ad518022a4c64687af1956033465187ad0e021c9c1448c9f0536326c0468013021e045412d8117000e329465681ed15ba29c453e83f9091a29bc5398a7f15722e3c60b819b0e1a38d46548e371962335465a8a510a8615da66aca25144623cc4d28cd5129538de1fc8a5b0d9e248c4ad4e358be217a442d85c69c6722844e44e1d800e08646c2ce1d14e908561178c9d032e329c1448c9f1c1e32bc0468013016a361410a84cb088a3792718c915123620ca6f2cadd14de2ae40cd86f90432202456f8c0714ee2a2c53a8ab31bc9361664e820102fe3612714cde1100d0856659822f193a065c6538289193e0a6c64d8e0f195e0234009821495cb2a0c5724de7836e379c13a4df7923e256a6f3c46103d908564048add14de2ae46018c05180e2a145448a8b19062b5455982151bce10a40cd86f904322b7c53b8a751bcb001c6e6c10f02b92b765368007021e378a10bcab31516301c4044215885637920cbce0f02a632bc117808d0026156c0cb8dcd03c20ad412c82171bee32cc1178c9d011a08040bf80b50996111412b82150f5e2b746558a6f019a38965af850c842f2ddc5bd8a89151a2b5460488090e121d9c71482170dfa2b744038a6f157238926e6c0b502fe08041178c9d195e383c0cb808d0026)) (q (ReplayFast.packedGroup 6 0x3b74653828d02a601ec77b8c9f087e08bc0098195157229bc5628b3b1d2e2b7455e80051de6359e5798a93155a057256ec08b157901ee1468c9b050a327411e8e37051a02d403d8c9b050a32740648ca3016e08ec11e8caf1dba32ac0098809180a2a245ce8ca7087e32bc70c856508c2396c6528153091a12a465083f715ba32b4089800714f229ec5a0842f098a0d441a782d71acd2b7665384a919423294230810702fe123464d828504b210fc33d8ef914de2ae40cc87030e1a2b742178b3d14e62a9c094803d0bd232a475b870095bb0fdc2878515196a24c456e8e409df30fdc2878a6d1676001c21780370a2a32d43fa8931149239041f883f305ae0db41b78875001e20cc2d080349def08b41594ef384da09cc2328e88968b045408b8b449ddf15942758493085d2d166568ca50d92248c1fe895a94ef2d1437e8a83179901ee6538caf14ee0a3476e84ab00f53ad65a0842e9d2b163c0cd8eef170d396e08885111a1138ee2078e949787100c71d407b9956329c21f8c9b1cb6327c75a8cb109523284031807b00de32a40078089157a08f411d8e6b08c2224c5e14abd887e08bc0098195157a2ae47798a6f08ca11845368007021e057477ace9b04d93bce21f80130192065455c8a6f14da2cec0038e97085e043c2758dec9d6b326c655843f002602d47798ca309523284031806f001e022455e823d04763ad255ec01301b62af40ca4ef3887e08bc00980b5019202e40ca8ab914de29b459d80071d2e00dc087815d155a2a4c57982730f923a9e7788cac9cb7326c6538013016a3a9c1428c9d019208f411d8ca31d6a32c464d806300de003c044807b195210fc4048c0515122e744498e5b0be232b42bc862f0ced3ad664d806300de003c044843f081e124c4048c0718122a2c5468ab316f63bc46568eb512ad3bc63648cd08533103c1b68917123a0a62777ca7b157d3bb644b85f099a319e433a802719a13bae08985b102ba17a4774cea915613b766578ca7051a004c06580bb09563b72773ca4919693b7621f8195157229bc5368007193a326c1428c9f1dce327c21f8edc9dcf043c6f04d099a1210ba772c0ad07590a3665384ab0519349e2008d269dc723ac47c8e410aa632d2770c6cb027205f276fc87d10553b7640488070e121de43e28edb9c02066a76cc22309d104c609581309daf24a46524afd951e2bf2540c00715062a0276ac5e90bde20ec2c7492b925632d2769ca73171d3b4643888329d9f153421b4ecd885e20ac5a08ecb986e3052764c41b19ca245c48e8d1c9d0f3a1c5974ec78b1e17c275dca8b173d347e1b683f09a13001c6848b40861b0fc4652429990660b6c1d5428d94ee329c68f8c99193632bc2548ca100ea10fc2468013016a0a346558ebb193e0a6464e823d047620247358c05180e3a5c290851d15122a2c59d8b3d168232946338c4314de29cc53d84011572315c60a834f03320c3437b870f1d8a338c449889d195233144194ec59d8a2522146cc9b00ea12341468c9f0532327411e823b01aa328c206835105ae0b6416d8e6b0a1e148428e8cb5194a34ec6a38e409d8b26a442f84669d8723f44a44a43948632d2760ca7d17fa305a55ecabd18b62a825e1c22f002608f411d8809178630143868e6d95122e742f84ce199c232aa68fccb11932329c68f8cab0dc639b469ecd3d194139b62548ca69a3f32c464c848d195e08bc00980b51d76327c736823d017e035465184151a3e12a4650834f12ae0d4443882db10663a4e45c83ac9a3f105464d843f00ea32844ab895f091e1b5c65687c919f2347c7494cf98a42147467c4ebf95f22ef66228bbc9a3f2bcc5498c011a3d33a6097813519d2003c35485950c113af63e482729d770a3464d4eb9980a3aa66348b9c9d2f1184289842e94ef329c2558a769c830fdc1f983f106120dac21b4d758b1e337e0038cdf1701347616d883294ef32bc6538d1d02a61ddc21f848d002605fc64d8ea714ee27646ba8cb10926390411680c9019602dc65587a90e021c9c74b8eb71952224c7544eb780f61d440ff81d105653aa64048c05180e2a245458b9d18ce2acc62189491296227c756800714da29c453c8a6f14e629ec55c8c2b18ae2d040cc88e9085e1c3c412851513223362720c49319361ddc21f848d045e004c0bf8c9d032a1eb43d78ab919561c0453780bb101229b459d8c01180a301c003842f15262a245458af3173a310c7548e41195201ec3a881ff050a06cc64f810f04d939064498e411295355e5498d569aeb1ddc21f8013092635d406480cb047602dc6518cab081e257c4ab86c9195a20246038c0915162a345598b7b1d6b1594758842f168229ec53c80071d67044c0ae4eb18a22145467cccf919493aae3648cac9aeb004c05a8c9d032a1eb43d78ab9195629bc0668b3b194610bc20784c512ae0ec41d682d705b622e44c0883313fe24644eb4a77995e1ddc21f801319663aac11680c9047602dc3db8ca3092635d44048c03180e30245428a8b151a320c6218b7b1ada3ac42178b3b167e2d045378a7714f62ae463c8c1503321be438789f313de22844e48ce314262522758ccb30eee10fc26989ef13e220fc4d389490a1e23ac6598777098a144c28884d30a2a327c65289ef196a0fdc3878199157229bc6078cc3195a1fd40a48a4707e2) (ReplayFast.packedGroup 6 0x3e366568f6f010a069407d8cab004202d415087030b4a20d44288f8d0516327c64c811712ae23ac65483a906a60a8c14e8f3902ae329c0438cb5155a33e45e18a93194a2cbc1e54f8d881e3dfa7b7c085034a362437f8cf10dca208c14582530e4a165c7b787fb1b8a25527b7ce3112a93d766cd8156810b0a740424e55951e2ada042ca53196a297c6538f6f034a0084007804d009603ec05a80850542326464d8f891caa1b947ae8cad1f0e1fac64f85210ace2de45458ab302aa045465283fd12460fbc35e836f0c6d3d761508c9914be329c7c48a531eba32d272ac085054232645298cb51ede0694010800f009a03ec65580b51b121c0c65480870516094c40f88131042327c3928f871ef2169465688eb106a3ce268ec917123a34741d441a5834a208472a454d8a9a329272ace551f1a0a8c6534f8d8542069437281e1010e3e341a28f91881e0ec27c7c1191bb53e360d286e5054207840438c9915ba1b4c656828b193e3e3471d8f8119493e3620789569f0314747098e5c834b3e0420781a512bd2576207895c9f1701cc033800e8bb701342ed4f85886210d423b8e4106fd3d961f78ca4834b3e040d28f789d27147c7c141a5834a0a8464c8f81195a3a4c5298cb514be329c7b281a119363e247ae4e93881e3a4a7b2c1a51f023dbc6c486391ee63e147b28025001e019c2d2881f0e4906967c0840f1ede06944ac8e311f0b0b6c7b241a5810a3dbc0bf81a10e3206943908c9b001e19e40268f871f0a2b761518adc9f13297c56e4f8590263e127c3c6bb0d8222dc31b4f8590460a8c14587e9194e327c65a85211f0707bc6cb85669f030a847b78f7d1f0206840d28721010e3d9c0074f81810a0a847be8c991ede36243928027001e012c7c080651f0632b47c28a5310460a8c14587b9194e327c08b8e5d155a2a4c5798257040208ac13984df09c6147467c83f587ea32927c2ccad19360a8464c86ff196a3e14411828b0ff53e1652f8ca709563d767868f5c9f07165c7b78027001e01340428e310d82204c4aa4f8185423dfe14e80869efb33c43aa8086810b36247b78047001e009c01187250eaa33c4150881f010a103c40e895e9edf0a84071829d001a002c03e8f6f081e02a41d64e1d84ea09cc0da8e1c9b0b36140034a7598b629d27bdc1b7036a34227bac96313e53dbe006800b1b1201fc03e8f7506ea3dbc41982db0b2e214a7b7c0e30016003403f807d1ede33c43728f7910de181439082569ef3103c4ac4f75881e1b946788f6f01c602cc7ba85910b2e17dc7bb86351066246c4ae881319793dde45b89589eeb103c30283ab12b20b6c43788b710653dce36f86749ee3165c2fb8e310d793dbe05680e3001a002c150829d00fa103c1d64f6d90f220ca6c4c29d1b1129163f68a5314893be653d8ef89ed73294772c1190a3e37b274dce9b04e5362638b871f1dca103c20a80870dca36247b4c07d1ecf01343024d899b121c8c00580251ecb095c1d7828b09c608aa043c08700120212772cd890e463b927b1c1cb1ec31bf45638f3798ee2f12797c5af1e5d3b064158ec1000d3cbe4c288811e5e26b2772c2571dca3cda751c5631d463d0a7afc7d91ebb0a2c64f4f5b8232147c71c4f598efe26e44f74f578f9a1f4c37e4f55943626b279cc1170fb23cea79bc257051608ac27183ac9b131c5c38f802101c603bc007804b053a362479c83a107463cdc1a480869ea7297c5298ca71ea332d42558f4a9e6f013479b4f4b8a3e3cf279ccd89053a0084071800f009a011c02580ef0e2e1c7c79c8f4b19493d3e44685f092fb213c22c8a5912f93ce61fe83ef123a245c419884f06923ce27a6c45905d93d2e14e8c9b01de326405a82a30516329c64f851d1e9312ac79e4d89853a0084071800f009a011c07787170e3e3ce41a28d88962729fc2f48a7d0afe001a541ca8316253d1e21781cb1e8b2cf463b8ac69e87289451389b713723d064c389851e2d3cee0ab8aad15262ee434b86950b5e3c962d68f189b13103c1518f3b193603bc64c8ca708aa123405a822d0516327c7a0843708be0ea47a18ca51c8224841b788eb19f224744918cb5106632b479287d9022e32cc0ab8aad15622a4c5448af31772323456a827504e61a5451281ef037202646c44f438a3a3cf27a0c455086a12fa79fc36b07d53cf6709815e9e77115423b84be9e73021c79bc6e50c093cd628e82729e6722f44eb4f319356219c1834bad8c261dfc793865317c6323c5d64f2f8bde3cb675d8c6a9e57323c6314f298d2a392e0ac8e4b17713c9e4dc877f0ee93c964ba8a59140d3c8e2178367167e3c8662d8b1e9e3f0ff46584f1d860e10bc5858c7716793c6e010800e80df018c037800e9e33184c30a8f178dfa20ac765cecb17913c563f68a469e2723f44a24f11948e32d2787c5010ad13c3672e85211c272ad470985669e1702d40668f098762328a783c86910ba17ba782c8e10a0a0e72781c2f30a560f32780c89106693bfe1aa852507953bf61ab83ca9df7357c4e58993106527f64ba89fc9df330544154ef7982620aa779c7eb19593b762d68696896f12dc21b4eb78c26185c6a64e9785e221e272dc7a90e0138de3e5852104e52b762558ca6958b12ac64d4abd80ca01c4007428d94fe2b0203dcca7095601ea0cac5c7000e2e3c63b8a7080f7))) (q (q (ReplayFast.packedGroup 6 0x297c653850114a632d41c087030dca32a42ed8ca506de20d416d885312c23cbc47289f31902320c5498a8517722dd45cd8c650ac60b3c4d689b3130e286c50c85e51e321a3a472c7970a0223244158c1514f62d045e48f5711ca145428d842f030607bc5698ad7150a2a2c5748b9f049a193416748e58ac63a8c5ba8b77150a2a246418c670fbf27bc50589ac8bb7242c28f856316ee2a245ce8f9f0bb6236c46488e51d45176e2b18b75150a320c4f889f312c63a8c3e98f9886df37f41b78c990dd63de21b7cdfd1a3a1b9437f867b0bb6021448b840f02a61f7c5d8807f0096011c1f983ef1f220dac1b782d7086e20cc7cbc48310f12ec604286e5122e34740a987df004a3e425d6c00b1f2d1b96537867b081e1bfc67886e500ce29f630285e110de2562537c1fb1a3a326c7c48917081e0c940428c9d14b232cc52f8ca70a02294c65a83810e06009c53786e500f2165c64c8f8f194a37f44ac4a6f8af232ac2808ca90b4a20d41678b9d15122ddc2b442cf8f2e3e7c2f485b10b5a3c647cc8fa1119220ac6078c15182e29bc53d8a7f15fe2f2453e8f570dfa3e8c4f78967059e3e943298bad176208245448007150e060400f4fa581a202fc0034fa39902320c6438a93150a2a2c5f18ad317661dd40f7822f0ca53e8632889f1176631146434f99936e26e478b4d1d83f6208468e4ba1951a2e827b5c9a70be136ee2178dbb04353476207895900de07ec52f8ca714a632d40428c9d14b232cc28080751932245c65580cb1ea232941b6840f1a393d4628f81191e7737d40ab4917810a32740fd8a591966297c653850114a632d436f8917193601bc03a80e719323de414c8f6a922f1b7c207895903f63e240f086df0cf6021464e8a591966297c653850114a632d447589170cf219d401385910b3a184445b8dfd0c723294006851f00fe158c5b982951526327c5dc8f39824a3cce3ec8694922f19ec07380f319323d6c6528dfd122e167431c866e9bf31b4c69f48e590563b2c7ab42a18a3e28920fdc2a1081e255c7cc86df1956021464e86eb1932032c3698cad05423ccc654840f0e0623ac7a8883505b607ec6528bc3196a3ce464f829107621f7e0108f9701fd07ee1508f5105b620bc4168f9911d61b7c6558085193a1bac64c80cb0da632b47998ca9081e0ecc08c893d02ae28245568a93165e1f7c0fd829105520d2464f8ca705e214741e647df993a3264065811902ae2ac45448b9d15aa2abc5428baf15d22ab45498bb915361c0c41a8f3b05b61ff41c0893f19363e8465382ad04b237e447286930ed21f7c39684ab03d923962d785ad0cfa20ac3ef8c0f0eda1d845378657049230ac28088e49bf31c0c30a86930b5a1f7c3b086570ca623242bc8cb312ea214a3efc6fd0fbe37e45e24fa1906a1c0c14b8c9f0faa1f3c37e8bc914f630547cf8f1910561a4c2d88fa10caa23246598975140d3e867928d4d06be02727cfc5af110217ba7a8cf990dbe32ac0428c9d0dd632643698cad05423ccc6548dc51bfa3d446524f9d91b63e6e2be865a9e431bf41b38f21178d3d46065811902ae2ac45448b9d196a23ac3818f5119360a447cd4f51819604640ab8ab115122e7465a88eb0e063d4465382971f37327c4ae8f389f3334fc1504f97801a01fa799c40f1e653e3637e8bc9186e06d453c800697331a5c5cc85ee9e4b081c1018d4c9b1315f47a7865b1a522e6a6acc6951e4a1a5a62ac0f30cf128066ac8c548ff7280465942a19942021464e8703054232b46c48c990ff63e5c3728ca9010e0a441548c9f194e045c0ae8ab115122c5c4ab83fd194a14742548899066638e47c682f30faa1f3c53b8d489f2f1fec4aa4f958a023e4e25485689f1b045c0ae8ab115122e7458b8aad15262bcc28e8f35040e3dfc37e8bcb14fe2d0c2548e3906660bcc6a44f7f8b5a17ba7b4c67919551fee6c487fb194e0aa420980871e671b944af47fb9b123df464c82a11942021464e87fb193e0a4464d8087094e1b9441187ed1ed232cc2808f0f16f22a2c5598f7f0b223cca7bfccb5195a3dcc7bf893d07fa257a7bfc9171eb632927b9c86f0c093da665a8a071942326c25380871932327438f8f690e3e008433c895f19560ff40658f4b19491fee64c8cad010a327412c811719f23dbc65987fb10461b7c65580cb13fb12a479e47fb8dfe1fec51d89fd1b893dbe28084a91c713a1e1f98ca49b1305dc375895e95bb29b4003495d8afa3d3a35bce8707950a8636982a102ee257a150c6d3010a3df441187eb12ba0a8435b895492bb0ab4209895e85431b4c7be88230552329c1508add1ee2255435886048a8f039c3178f7285431b4c7be8823194206943f48cb50fd6327c2908c990da6021464e82a1001e01342a38cb31ada2de45458ab312ba3624799ccab1d9f032c0af4d898da63dcc56ec6ab12a9257664c80b501fe2d140aa45478a42280c503871f12ea38c44ad86bd09520ff445d8567194a18dc5bc81150cf22a2c05a8ab302a90a860138025004219e465580cb02be2acc5458b791ada32cc50183af09ca3cca0d2c00b001a0202042c2a1010a3dbc0d286d31a7e3dfa0d2c28b0349094e65285471d9d06960d28c9f04a60a8464c8cad022e3e340d28d89010a02d439287551efa326c56e815715662a2c5bc82a3103a329c4ae8cf90acd) (ReplayFast.packedGroup 6 0x2de40a986ff1abe32cc65a83b1193e02146538a5f055234fc04343b182be2acc5458b79052e329c787829115890e9e2098ca7082a32641fe8ca500da1e8464e86ff1abe32cc03a840f010e32841488c9f0a3a04547b740858a4235b203ac06d0e361c4c7b3807481030ae419a407580da1e7465587a1193a020464c80cb0dfe357c659871b0e261c743bb8075195a206c4af89550826329c28083fd194a247c7188cb50c0a214c28f86b50d4e0e7c1d280251ada003c5ba80b3150a0804574824880eb01b43ce8cab0f4232740408c9901961bfc6af8cb30e361c4c33d8085074e329c2098074874f14040af8ab315162de42b484a9095607ea042c081193201b43ce8cab0f42327406586ff1abe32cc38d871314be294c6538cb50a023d4465283fd010907ee6fd8c9a810b19ec37f8a7c810301b420a881b12bd01d64ad8f730bc21812036c703010a32740fd8a5f14b2294c6538cb3196a140403a8ca1095201b465680810dd6105440f8295054e327c64d87d90a42158c5ba8a8519060e9c65483b10a8e32ac3cb83ee8a8f164462a43b1994212a428083b087e306e40f643ef91b63dd21d8cea311d625621d3c4a90ac62ddc5448c67173a2b5444c81ef136605fc4b0872502c315e42f8408182c201b40fd8a5f194e01d465084a9010a327452c8cb30a0232641d3856919562de436f8a8b156602040d2c0b502bd020664c8cad0cf219d40138591034a020431c804b1f1e22dc45f8ca507fa0fba0b0c1fb14be329c03a8ca10952021464e8a591966140408383b10dbe05846ed8c9882c3011c0b08c550cea009c055800e876307ec52f8ca700ea32842548085193a2964659850119560e9c0b3c16719310e9e065836f9bb2057a167cb7d0be22a3c5d1406d810a32740fd8a5f194e294c65a8a591966140403a8ca1095201b408386d3059e011c0078027004219e465583b1082a0ff464c8ca50196055428f8e0e80db01b4652892306de1b4c4ac406d86de0b3c0fd8a5f194e01d465084a9010a327452c8cb30a02294c65a851f0ac22de45458ab3074e32ac1f8806d1932032c3698155022a327c3f58f87009a003c1d8c025076101b636986ff10263e1c026800f00da23921f8c3a703f6297c6538075194212a40428c9d14b232cc2808a53196a147c1b782cf0da61c0c010800f009a3e1c3dc85e512b10eae4b08724874f07ec52f8ca700ea32842548085193a2964659850114a632d428f856116ee2a2458b836f059e1b4c372804d074e02d40798a5f194e32842548a59196614045298cb50a3e15845bc8a8b15661b4c64c8f7d02aa045464f8291010e164430243a78cf216446548899066a0ae41d8436f859e1b4c0fd8a5f194e01d465084a9010a327452c8cb30a02294c65a841507fa253c64c8ca50a3e158c5bc8a8b15660dbc65586e5009a0e9a1b7c63b0196055408a8c9f0fd63e1c35f804d0c6e003c45f802500420eba167c1fb14be329c03a8ca10952021464e8a59196614045298cb5001600342a38cab059e329428f856116f22a2c559836f0756105464c807d01960a440aa8115193d0dbe083812f06de32621d5c1fb14be294c03a8547059e32943698ca1010a32741d5895903f6297c6538075194212a45298cb50a8e0b3c652851f010a327452c8cb30a0215845bb8a8918ce2dd45428c8316e62a4c6468cab0f2e003400586d30e061bfc4758e3112361a9c41a85df1ee23d0c67883f110a625844f78a0d13590fc60fd808512fa0b9439281f503510eae52f8ca70952294c65a851f14b232cc280856116ee2a2458b8b73152632343698703074e23ac71888351e861ee435d80a501620eac15c8851066a22646548cf10c090e9e40986c086df032c0aa42cf801a002c36983fd124605041b683f107de11fc190882d106221dc65e86bd0fd602942ac843305da0e9a03ac085193a07ec52c8cb314be329c2808a53196a1c0c20782cf195a01d464c836f193601bc2a385db195629ce0658a6f9bea057a472c5df123625621f9ce5502bd0dbe3818085193a07ec52f8ca7059e32b403a8c990da6103c5298cb506de32ac2a386e5006e012c023804d14de2394287851f194a248c1f948e59f1229646598a5f194e14042b18b7715122b540f781ed03022392537c6791ef2167471848e59f12297c6538a59196614042b18b7915162acc5ba8a85190607843698a53196a1c0c05a8a6f000e2e6c64f88e50fd62b1c35d86c114e6198c71885e5178a0b6c429872d0dfa25844dc876113dd2e6e084815494df02d47c48a5f194e296465985010ac62dd45428ae903c21c0c5388a7914e629ec5638bc911ca06e437e897b8f06245e103824891cb1b4c2078a53196a29646598a5f194e1c0c64f87eb0d761b043318e310bca0b6c429872d069225ec0e5845f097d1b9678d8ef0855b096415645e591d638c441a8ea28bb7143c290851f193e329409f89231a3d0dbe0428c9d03f60b3c656870300ea32640658f53194a248c3698f7880eb297c6538a59196614045298cb500ea36fc64d80890a8e3e246558797052a327c290856316e62dd45bb8a93150a2a245f18ae919062b540f781ed030606040dc81b7036a001c53c8a7b16822f2421786fd040a26ec3e88f270492191c4f842cf94de07ec68e8c9b1f12021464e8a591966245c6558797064a)) (q (ReplayFast.packedGroup 6 0x5de0bb8c9880fb0c940f0815300f901fe0a981e10bc601fa210c3250ab60ecc1c0893f08410bb619282ec85d70c941c082ea87630c942ad81e1076119863308caa8cc7198c655465f8cbe32aa350c6a1195918ce3198cac8c6318c465546378c7618da6b0c67b1ac2329231cc67b0c7118d633d863b0c6918be655862f1959197632e8caa82070e04116863b020503f6116838102a603f20a6c67b02a609640a6414b876609640a9814a829f0ecc33d8153029d0a0e1418c9e8d7f1afc65645a98c7616a20d8c22d036106be0f081ae835708b40f081aa8b4f178c2d3475f8ffa07842f1875e83af075c64f41d1993e074464d43a18742328a1d2c3a5194503d665180f5193903be0778c9c81e732ac64c80f3194510366518ca1081a32621fbcca519460fdc65044139946329c2098cb08823329c64c841119450fe66518ca707f2329207ccca301f232aa075cc9901d6328a1fdcca319320fec6524151876619ec12c815088470ecc49f855b02a60e04211441f8766156c19281530702107a212c3b3064a054c49f855b084905f60be8c9881ef32ac07b8c9c8d9732ac64c86cb19591b1e6558caf0d8e32b2073ccab01ce328a070ccab01c23262076ccab01da326236ecca919321b7465546e1995632bc3708c988db732c465486db19551b7e6558cb10dbe32ba371ccb119321b8c65546678cce32aa3d7c7af193919963328caa8cdb19b4655479f995e1e7c65947ad99661eb464e47a7993a32cc3d38cae9abf32cc6af8cae8f5732ac3d58c9c8f5332ac3d48cb28f3b32ac3ce8cae9017202c657466b8cd632aa12ac25519391e8e6558caf0f4632ca3d9c22d0c761ff43d947b58ffa276411687b48f4b32ac64e87a5195d1ede4ec822d0ffa18ec3db481b903632ba3f7ccb50fde32b23f1ccad0fc632ba3f2ccb50fca32ba3f9ccb50fe6327a34ec69d195920364068cae901f203c65747f78ffa096433d87f68ff31ff450482590ff11fc664f87f119591fd66568cb50fea327a51bca37196909ee13d8c9e85030a0464f427f84fe327a409c813195d1fb66578cb50fda327a779ccaf1de6327a3f3cc9f0fce32ba411c823195d33966528c9919ca328a4acc9591961255e4ab8cb094cf27643fe855b127e28245334a6393b2156c504893f14c529964ec8a090ab61ff45324407994a329c2038cb087ff0ffc6534405994e32642028ca4852f329c64f8297195d10666538cb10832328220eccb11932107465342ab993232bc1558ca690231af440886c2925324a4497883281df32640778ca29efb27cc4f88967137610ba7bcc4ab10123dd64d88a47980a29066348c668907291c2418a409ee3235c46c87af99661ebc65547558f96201a1ffcca107fe32923a7c7550e9e1c023acc75919353dbe4e58925148d292652487ef0e0129263608a490e8a1c027b3c44903313d5e08b815a9ea7046477f4e4b9c961a5a79fc987130a171479bc6fd1e6e2e3a184c1cf061212cc2454ef192ca258c7a04ab582123bc253dc0c90a12055453d8a8d956a0ccc5468b1a9e5f25940c28a7e9e4f091c0f28a8595d232145694a7f83de39844d94a7b82aa2abc5428ae9049209341038205030a060c37e8bc9179629ec53f8a791686001c17c842e9e3714247844ef1816e080c0aa809d155a323c54d4b3985ee0bd476046bb8c5e1aea547ca8f1671389e2908dfb822e1f6413a4df58c5a1aea68fc5c90d7534764a48bb982b62ec66238b9b98162ad2562c249048e030c05b81831a112a4e54489a8951727c44f989bb13722a264b28967140129f604f8f1a94ef1e743804a31849209142838185140329dc217497d8f162012364c43709c613741b88353069215dc1a782d9074636fc7c5806f001e32646548047009a012443c86c9195e297c14b8a571962327c65a8893022a14bc47d89491c1a0f2a4afc1150f631f2c71446c98d920a0c3a08a3113391b2664c87fd1306327c15781150d9232c4449815d1c522ac45598ab50f962a245458a8d196a319c6038c4714a23364404894b13c632ca364c7fd1306296c52a8959196a26743e5852f0dfe201c0d78c0104ae2a4c3d88c8d0d92289c4858cac92b70dac29a83ec832f30046028a9315122bcc56a826f032e079a4aac0470152003a48fc34f0692009417748e587320e741aa835905760afc76647eb8b22164c38088330e8221e233cc66f0bee1af225bc4a90acd12c674f815e80eb12c425b406d80da206403a45e5804203fa2a3c2d708b9130e6528e271969130679f8ca48763130c21884c0810f2a3c56d407580da01d440d8d3e80eb021c64c82ab00e90e9e10282031a110a560dc8f8c80eb151c65083b119360e9c03a8ca900da1e8464e86ff1abe32cc1c08ca7052a256c44c8a09094e140448f8dc5124232b441a8ca51f262ddc5448ad5162e2e7463381ef066a0ccc7cf89b11efe060c0c082d505e628044c84295994e32d437f806d1abe32cc65083b11936129c3d08c9d0a02151c0438c99074e01d4654879d19561ddc38188990bca0a5464f45e58a42158c5ba8b77150a2a246418ad518ce0fbc1f889b1130a3e644f888c912b620ac4758c151d4629ec3e885db97921bf22a3c81b00d90ff67cc89f08763021c153c2a71931021e1d3808714a6257a043c06d0f3a32ac03a87a1193a032c0af8ab31516) (q (ReplayFast.packedGroup 6 0x32ba0fcc1f9193507f60fe8c9a8bf317e465445fd8bfa32a23a8cc9b0ea232a23a6ccaf0e9a32a2678cca919e232ba301c603195118063008ca88beb17d46544753995e1d4c654475b83c21ff43ad40fb993a32ac07d8ca281e3327465580f119310e8e1d18ca281c7328c0718c9c81bf328c06f8c9881d332740748c9882cb059464c417382e6326206ecc9d01ba3262072ccab01ca32724a8c95119611b466548c990da232b2366ccaf195a1b3465445fb8bf632a2362ccab19521b1465646d9995632bc36c8ca88dcf32bc65486e71931254e6578e5919611b3e6588ca90d9e32b249fccb11d5632aa369ccb1195e1b4c65646eb996232bc3758c988dab32bc65686d519311ba665886e919311b5e6588c990dae32b2378c953196119ee3fe81530c7619ec49f86f08513329c64f828919390a4e64f8c990526329a147cca7193e0a3c64d4291993e326c1488cae9ca33a1464f428b993e32741458cae850b327464f82851935205e40b8cae8547327465382a3195d0a6e64e8c9b0536329a14fcc9d19320a7c65342a59932326c1528ca68553326c65382a9195d33b66578ced193d207640e8cae83ef07dc64d41f583ea326a0b7c16f1931058e0b18c9884a3094464e429d993a326c14e8cae854f32bc1538c9a9a8f3944657416d82da32620bac1751931206640c8cae82f305e464c4a2d945a32d2517ca2f196925364a68cb093ef27dc65949fb93f632ca40ac815195d28ae5158cb4946728cc65a4a4f996a32bc5278cb294a3329c65a8a51196529366588cb5149a32ca52dccb11966296c6534a55996232d452a8ca694a732c465a8a53195d29666588caf14b232ca410c821195d207e40f8cae94bb329c6598a5d195d15ce2b98ca694bf329c6578a5f1961295e6538caf14ae32d22bac575194d266650489988ebb178c0f0875c94d7276449f855b0ffa29aa174c32507020ba2177c38105dd04161c0822d02a618ec08240ff845a18ec0a980fe933732946a38c98884f0e041928153127e156c2134101845a0e0431d815302010ace11687fd04b2054c2ad82b2856b07843fe855b02a6096415a42af845a1ff40f0825902a60aba15bc22d0ffa054c0f0855b056d24ce33d893f141224ca2efc5e30bbd178633d85e08bbb19ec2f185dc926f28244cd43b3876624fc33d893692770ecc33d8a09127e24ea49ac3b3127e282449a4d3b996a34ec65245a58c76178c2d246bd8d7a32b21f6c3ed1949174e65485d3195532f631d8cbd195927564ec89d4998319ec660493d876619ec504893c92730ecc33d8a09127e24e265ccc99197232b24ebca0913ad292e5258cb49abb32d46528cad1aba32ba114c22d0451089e1168259044d089612c822d044906a611681e103510ac63fe822d03c2156c12c82b09aa732cc65a8d53194935566528cb31aaa32d212bc25719390de61bc8ca486fb0e041be437386e6328a73ace7519450f8e1f18ca487af0f5c652439f873e328a1f0c3e119490f4e1e98ca486eb0dd4651436d99460db4652437786ee32921bdc37b19490dc61b88ca286ff0ecc1bf4a05940a32ca4ffc9ff19650fa61f48ca487cf0f9c65243dd87ba32921efc3df19490f6e1ed8ca486730ce4650433b8676328219fc33f19410f461e88ca4861732941858ca086430c941904337866e32821ecc3d919490c6618c8ca486270c4c650432387660c8a18bc31719490c461888ca0861f0c3c6504315862a329218fc3b3064a0c7a19ec33d19410c7619283b306390c6e1d983250635077e12c81de83b7078412c81da83bb07840ee41d983c209640ec41ad83c208b40d64d51996a3544652497f93b225fa25fc1e10ab612fa25ec3250ab612f21b5cca506d6328a29fcca70a7e32d22a4ccb50a9232922acc55b141209642ac4539994e14e465a43e587ca329229acca50a6a329a29dcca70a76329213cc279193d28d651a8cb48ae315c4653456f8ade329a2b6c56d194d15ae2b58ca68aaf0ecc2ad8a090aad15561d9855b04b215522a9ccb5193e154c652454d8a9a327a2a5ccb50a96327a2a2cca7193e151465a4d2d994e34b465a4541994e327c2a08ca48a7b329c29e8c9e8a6f329c29b8c9e855b08b42ad81e102a60ab235cc6b919591b063608cac8d871b0c6564d65995e32d464c8ca51aca32b22d0c5a11955164e65585931951334e6558cad19a632a22cec59d195517ce2f98ca88b2332ac2c88ca88b3f167c65546698cd232aa2ccc5991951165665585951951165e2cb8ca88b37166c65445a38c76178c2d145ff8bfe32a2530c9d90ffa282449f8a6094d324fc3fe8a090ab629a26a2cc991a8a32926a5cc991a9632921a8c351194107fe0ff8c9a8c17182c65446098c1232a2307c60f195118363068ca88c0b181465443d587aa328a1d4c3a919450ebe1d78ca2940f281c6594a03940632ca1d6c3ad194515de2bb8ca6810707842f1832501051bb63fe867b0c7624fc2f186ec8de71ff40a9867b127e178c37946ef8ffa054c31d85e30cf61bba37ac7fd127e178c31d81530de917de2fb8ca880cf32a40338ca080f332a464c807919410d161a28ca080e332a40388c9a80ef32a464c80771935360e6c18c9880d332640348c9a80e732a40398ca082e305c464c4343868632820fdc1fb195101ae650806b1931017e64c805f1941) (ReplayFast.packedGroup 6 0xd2a7afca4d13fe272c1bf8bc29e9b22044d84f45911a25ca78fc985143d3c564eb89fe9df725cc4d64ee18a2a3b82771c807181a2dfc56d81ef02fe1172770c51b0a423d1a59ecc77167a10ba76cc1c91e8a10ba718cb7b1bfb36844034df99c32158a67fc43108661b5c1a8834f05be335c419837b061a143c2ac828709fa1f1c4038c0d16fe2df42b18cb589563942659c7c7100d32c622b83509957202467f824c80d732ac4ab8e670dd21b8c2198ca9147632c416f885300d6168c38d89d70ff532c66548caf85be0d42656c65b0cae15f478c4cab92ee32966548956994712ac4038a47136532865268bc2993f17947324c9d88b61c8c0d74811995e20446564929995a24a46524483890632d264dcf7119391d3e64d874f195d29266568cb31ede32d23feccb5149232b2184cc9b194232941848c9e8d7732ac35d8cac864b0c947a6406d9962328c0368cae832f1ff40cb4d1f99623e246574ca9996237f46524bad99523e2c65047eb993a3d7c65746e5995a347c6544679995632b43728cb08c7732a46558679195917966568e31196108b665587eb1951054e11681530c7617922f1ccad0c763e1a0f0c1e102a6178c5d64dc5996a37146584a45996a32bc6588a45193d094e1298c9e8a8f32842a38ca2994f3b6464f495b994a329c4ad8ca2898313046514d3f9962328469f8ca2993332c46518ca1195a37e46574c559956326462a8ca29daf328c7c28ca0957b327c6578f1519691b266508ca30d92329a48fcca9157a326a1c0c381123e328203acc9b00ea329a037cc9b00de32826faccab1bea32b2764cf73195129de6558a77195d3ac66598caf1df632d2755cf7719610a666518ca519620a646504ea7993232846588ca31d92329271dcca3194a32c471d8ca09c83328c6528e4119412d166558ca3168a32c267cccf9196133466568cd119553a766558ea7196136fe64c8dbf194135ee64c8d7b19351d0e3a18c9a8ab73ac4658407b8ffa156c03d4e85995a32c474e8caa9cb732b464f8cab1dc23262674ccad195632646748ca89a4f32b46508c991a4e32925e1ccb1194a32d45e18ca09c93328c6508c9f1dc63292723ccab1cb632ca098cc990262327a6fbccb5195a32c464c8df7194538166588cb51c0a32b2721cca7196a32cc6508e491945364e6538cb51c8e328a6b7ccab1ade32a210acca7042a32d24ecccb513b2364c6574e21996a390c6584db7996a32947108cb09a2332cc6538cb51a2232822a1ccb11966150c6534d6b9ad632d2680c7fd0c7627646db44c3898632c2495c92b195924be656892f194924b665a892d19492466658891919692476658891d194928f676b8cac924b32b44928cb4924f32944938cb4947734046584915995a24546584913996a244c65849d193a232d24e7c9cf196528e651d8cb4945328f465a49cb9966272c65a41a383463272504ca391969264e4c98cb4932b265465a49f9945232d210fcc9d043e327a127c24f193925d64ba8cb292ef25dc65949f593f232ca4e9c9f5196507c60f88c9a87d70fac6524997932e32d20eac1d5193d25e64bc8cb284b3276450489d284570964115419d9936067464e41a19936068464e419f993a067c64d41d383a6326a0e6cc9b039a327a0e7cc9b039e327a259cca10966326a0f9c1f319351ad635a8cac8d631ac465646a38d4632b22e7c5cf1951172e65485cb195917562ea8cac926332b46528931196928fe65a8a3f1949273665a89cd1965154665a8551193d153e65a854f194912ee64d8ca70976328225ccc9b09723282679cca919e632aa173c2e719450b6e65182db19410b861708ca085cb0b9465142df85be3282171c2e319450d061a08ca08c0f181c6544349869232821a5c34b19410d1e1a38ca085af328416b8ca285b3328c16c8ca0869f0d3c65042dd85ba328225acca1096a329a257cca1095e329a6bbcc9b1aee326269eccb11a7a3262339c673195519de33b8caa8ba3174465445d98bb232b2030cca900c23262032cca900ca326a031cc9b00c6328202ecc9b00ba3262110c2211939088e1118c9e843b327410e8c9e8d531aa465646b38d6632b2096cca5025a326265fccad197e32aa099cca50266326209accad026a3262097ccad025e32620a3ccad028e32920a0cca5028232b2095cc990256327a09ecca5027a327a0a1cca50286327a0a2ccad028a327a13bc277193d04fe64f813f195904de64f8ca5026e326213ec27d193d1e8665787a119391d5e654875719352676504899c8fd332bc65a87e91959172665685c9195118b6656862d19551a9e3538cac8d4b1a9465646ab8d5632b2356c6ad19591abe3578cac8d3f1a7c6564cc9995a3324654469b995a1a6c65545cd9952173465645d78bae32b209dccad194a04ec64c491b995a246c6584dad9b5a32d2491ccad1962248c6524149995a32940a48c9e827332b464c8139193d248665a8ca5124232c20b5c16b193105a60b48c98880332946508401193110566518c99082a32c2205cca3194e102c6504e5999463c7c6524403994a32c42018ca0883732c4650841b1931253e4a78cb08813329465884091931105e6538c99082e3282207cca31962103c65046758cea32aa337c66f195519c63388caa998b32a464c8cc5195534ce6558caf1a6632a23accca90eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x12e42b38ee103d9199e2ff8a5900d629e4526900905be25dc416882f086210cc28f8667201a3fcc8058348a01b147c16f8977105e10cc1a8900b891a3cf406487af1f8140262f28ca9200f1f1c802c1191c51400e4bb82df2003164c4294fff8db62562777c0f7001d29e6504806b0bfe296452684391ffe256449f87c7100e38a46068113021a2dfc5be8ab702be03140038eef14f13ffe504806b0bfe29645268fcf016a25647fdc93f1f93057c3e38fec9ebf13f47f24a098bfe01ac52c8a4d087228247e4806b0bfe293416b8f5f06a13f262ff8a4d14b201ac21c8a0905ae3f247e783a900960084051800e9f930b5c03585ff149a3f242ab85471ebf3c2c2468f4b1ebd3fbe7a481fa9fd704645bf8ab702b5199e21986669f7f30344044a39951e325a504cfef019a3fd2333c2d71f9e0ea4051837e8bff3fec7df8e6700d610c45e189571b5a371448c8feb12ee0b7c42989ff0cce1c6c51c8a090dde1c042fe85ff0be63f2c3a5805506453fee7df8ffb1fd53ff64b989ae9ff7206473345a3804e168a7f5ca0712ee3f427dfcfeb1f7e399c28f84331ff60b5c7e783a912ae028c45c837e9ff701ac36f80cd1ff62acc6228b790aca159c27e84ab05393fee3698ff98232056a7f5cff91fd624744ab4feb88663fac4194ff99476255a7fbcddd02b53bbe61b8b411ddd3fd66228ab302bd3f6e16b8fda9f7f3efc21989570bca24547f54ff380960c8a7f8c7ad0e013fbe5bc8c07100e20243e187bd0f0a1bf45e58bfd16863bbe77785150a3610ba777ceef0acd3f9e3678e669f7f1f1c7f38fbf1fdb2acc6228c07100d3efe03584331cce255c36d8fbf019a056c08c8ca914763fae4bb8f149f7f10cc16b8fcf07523efc05188b906fe3d7a7f3c7c700d6201c6068b7f156e3f9c0d28fce9fcf01ac3e388071802323c6468c0d16fe3f9c3778e669fcf01ac55b80e90f5e281c5018977136a3f9c5128fe991d6255a7f3c51f19493f96255828481d303240af406b80d603a469e455788aa11641a440e981d235dc6df8a59149a12ac7f285570a3e14844918ea70f8e201c6068b7f050e2df460bc4fd0ad1155e0748d7714b212ac2b38b7b1816302440380e91aee296403c84ab0ace2ddc6348ad503da06cc5ce8b73191e2cbc5268f831fca23ac6df808900d610c421987b90f8e1f2c3e187bd1246179409c8557106a25dc16f8853050615e40b78287015e3f3c0c081851ce61bf42d58bcb179217b45fe8c371102305c53c882b000e0d6401f8039079d3f96035895881d303a47e54ee38f721f1c3e581390d7d03a60358d3d00d610c452c8a4d01d2017c6bb833b067e12ac4ac88710646248c65487c712ee3b8a7f1c7c70f9604e47e94fdf8e6e32f2074c06b01d225627e9c7b90f8e1b02074ca4d01d2147c52c82f100d610c4475887106460024006805102fa3f4c07880ef050e39bc3e584ab0ace2dcc5bd8c8f18162cbc6468c09079a0f1c5128a27100604941ac87650f0a179441a8f409fa7293428f8a591fa6116416b82df09fa20cc2f28565116a1f1c5bd8a0518161ddc60488029fa701ac0be88eb149a147c52c843306a2123422a856716e62dec6478c0b165e30241e383530752040c7e988330bca22d43e38a050eee200a7e9c82f10a619b47e040e994b201ac18589591fa60fa4654817d05be03741a882b10971037606e80e9001d3f6e73a83a89faf18b435f4fd380d604dc72884ab14b20a1c0be8959147632a44bb82df06a23dc47af80e119ff13f40bcc78d1f9901ae37586e302f23f4c3c68809181a2dfc5be806b149a25347e58fd71fb612341a882d705ba13f400785650a3e266c67f406b82f201ac7e542a192160a827eec45508b20d1a035c06b1fb610c45e18fdd064501ae7ed806b1fbe3f8c007406b9fae12343758fd30dc61e344048c0d16fe2df427e85650a3e01aa7f1c1791fae12347f0c2dd06a13f7e06f8fce9fbb21c44ab4fdb9fae0c2c25586eb1fa61b8c3c68809181a2dfc5be81751f9e13f47288fd98a3a15927ebc6eb1fa61b8c3c68809181a2dfc5be856909fa05d47e74fd58f8e147c70a4fd38dd61b5c73b82870f92201c6068b7f16fa159c2908a4d02f23f541a884551fa61eb45034fd382f23f541a884551f9610c437486e3086627fc4ab88b510e23f4c78a88531786168c00483229c2b38544034fd58866116416f89571fa737144ff88b51e293f466e289569f9f0b5c7844fcd9012368e6d185689bf312ac6fc4fcb869611441a74fc988a6115c1a44fc799ae0d227e2ca591ccd3f0e4c188789f83275c5024fbf85ae3ee47848fbd81460ea27ddc2d706a13ee65d683509f6f1ba47334fb5995225627d9c92312b13ec62e686c09f5f1ddc3c68a59140d3eb64158c2d18b6304a7d5c985144d3ea636b89589f4f214c4194fa5949a3e8e49089569f43300c6038c85188a2ebc6218f88995b196c2bd8cac9f2306cc02d8f8b8b5617ba7c4c8c5128222a432b4f87916630fc6428c249f0b2bb45d9cc4517653dde6338c6919253dce5a08d489ebf10cc22a845107523c240518f5f086239d47b78f71069600845d6800f009a011c7b989ff140a29647bb88530e36168c3364f77995220cc4ac88790cd626743a086ef0c6e1b0a7b9c43313ad3dc666b830b1066003c01688529edf03ac6df800f0616) (ReplayFast.packedGroup 6 0x3c2407ac0e301ea003a82dc30b20b541761b583a3095e0d1a82dc4af069d41660719042a0af03d46b45055930e2802829c3ed07d632a416d8d63069629f60238a7ca0a30e044278348a09f027c1f54b6f96e22dba826c6770db6412e38f85a69f2f12bc29d85769daf0c2c65488331dae011c029834f08fb11f443c4ed79eca3b5c7cb904987460d22823ce7510654116073904386da0eb2820c0f91ad140fe2578348864b213c192503d85da115c12b822b05113d867b081c89f2f3c241d682d705b20b6c1b58e7506da10dc00788331c8a0d3c4aa804d1f2d40e66638ca8a06f1d2c38046c985b640dc3648437207625644ab86db2072295281dc30f0622003c1ba8832a0730d3c81c837f001e20c445f80490cee169c37f89990ae2122a81cc1e105351b2621a837106e6003c41983130d9140de2b98956a06b0d3c1a4802512ab0fb44aa8e869ef721b41a78049091539e608b8694996f05545578ab3190a31145748af9049a092413a81830302080c7bd4c438aa60fd25bec2d709720d3256ac8950357057c0bccbb1129101ae1498ced1ca201ac0d58ad5112a129c0bc878d101230346038c0916fe31146058b7d188631b42b3894b11a226c465b846d1832352673c8d4882f3129c0bc50338dfa0b545e58bc997fa2c1a56ac29319da394403584a7035604c40b7817501e6038427e8569001e2ddc5bc8b7b18d231146058ad5162e2e746218c09112a2f226a5c8fb1a953e460f683330366333e178805a97932f24661c1ed06660bc47c84bc9929223ac40387b91986305461b8bc9199e3ec2661c94b1292231c46988eb198620ac2e688f3204540c627e9016a05b173430641ab852639440358ced1dbe06aa633c8db108a27ca175cb7f16fa3e4a0d5c2931ca201ac25382eb02e633b40ba80b508720ec40d580f301c213f40078569006e2ddc5bd8c6918162b5458b8c671812409c4ac84fd0ad22dec6058c0916ee31a46338b73191e32345ba8c85164e23ac81685e519521f1c150851f1006289c7d5877d0f12262447288a11e82343c41b89b2a05b25dc8005027913207b40f78335136226cc2398733030a0afc6898f6320431ef440141ab99da0a4c0ba8173076206ac4ac4ecb8b9a1af2671c1751ccd09f61bf83a880d70bac0b9813102de05d41498ce3181a301c5bf8c4516fa310c810850109fa01ac06f80f3001e3b2c8169027050209f43fa903106163a1c358805aa063147c2b3902f891a0d42816c00f08663f2c185805911fa25241d4837f112620bc815c6090c1a1c542d450279ce601647e54ecb875222fc31b4ce399da20240b78ced1ca205cc0ba82930f1a03cc27e902116ea2ddc6428c69164e319c0988fcb19c633ac2ff4cff9b5a1b02671c439095633fc007831300b23b2c4498ce30c12183439b87150eb53b2e25589b1204e26ca671d00d112618242c98663106639cc44e8ce31d96333a813d027101140a6331860899ff038467f80dea04f02d43c680f31a1e344c3958806a0430bac0b9816f20420a4a812c9b913e1408e3fa86c0a0430d44808c48d0ad10bae7288ced052602d415c82eb0a023b7c16b902111ae4042810c29302ea33b4728817305d63b7c16f85010f1e20246068b7f16fa407c80d8fb4a03f37144ac501d8fea1afa80dc51f0ac9406605286bea02f129c7e64edf894e0ee6280878f1f990bae7288ced05260bac1dc8edf112a129c47589491892310c5bf8c4516fa301c2b484fd01e640363c688089fe7225c19a8949162e31a46204edf87723944676829308b210cc76f88090eee281c5028a2b116a275a76fc2d709fa3034333cb7f16fa40221dcc29319da0bac22c82b902e604c47288175016a10e4219866705ae0b7c27e8ff3201a03840079011118e234c8078c85164e0e4c1a99017181a301c5bf8c4516fa310c2b485650922143c267842f061a2d041dc8c371292305476f501789fa202440387770f72281c5029017145e224c255830d045215a41418b7900ae31143608c431d85405e3e38ee31fc6405631690138bb220ca808c39d164e3214807cb75201140363c688d910120e74601900b990a2c9a7f9c29319da3944098817305d6199c16b84fd1fe6402625585689fe70b5c1498ced057205cc0b78175016a2dd46428b27073a2364070800f05be11647e5831300b220cc304866d140e281453489ca8ccf225425382b90cce13f4609c569163b2ddc6348b1706692ade1ab8b388ccf0ae407983a30f1a20246068c0716fe311458e8b7d18860cbc2b3894905e20efc7b242eb82e605d44ac8ced1ca20a4c0b985ff094e05d417581ab0763293473342eb857202d40798e6709fa0bac5268569106a2dd45bb8c8518d22c9c633839d072622944718c2d18b6304c4158985110626c20d5c5ff0952199c4bb81ab10a633fc17241ab92ee00b44288ab71ca20ec422e872103552ade0828fbd01fd29e66f584b694132acc0f78c4515ad199e2f28fd5195117fe50485ff14f201ac52c8a4d201225dc16f900310a615e433389230f8e201c6068c0716fe31145be8adb173e2adc1a88eeb0bd216b47f94ab78bfe29640358a79149a4024801866712461f1c4038c07188a2e7c6068b7f156e2b6c5be82df12ee214c2d085791dd638a40af85e9022e02d42d68ff3069238ec02580e900fe0a127f9c439091a)) (q (ReplayFast.packedGroup 6 0x440e415889b181e31cc611510185ee0bcc76650ff8b56182287ec78b101143ee69683ec970f30dc5c350f99e062392859c117021e42cc3154e9793063a5a87bc7370eb543d64b28f98a1e71cdc3fc50f199ae3a1c7b2853506f943be4da89f0a1db03ac0074bcb97961bf2875c96713e543a63f486c0a1cf0fc40f790e5836a353a871c6570c2e185476050e18932437e0db81eca1bb2a244f950db820e3a1a7becf7d09ea141c21750d99de6435e0a286c0a1ab0c4c1a54bc9911e34e2560c2d517922b02536c1ed07e207bc0db81b5000e29b45388c7318ee2ae462b8991135a259c4b2819aa1a712bc66b895aa1a3195c32d86150c2e15f42bf8ec09813212460450cf99fa2aba298cb670a61433636989231a352cb65bf8b2ca1970e64864d00b155d431e3eb8274a18b0bdc1994b15962a0e72861cc8f165e2ade55b83ca95e72bcc597827307960f341018359167143063f38700a17f184c30b8e1ea17b1c3400d819aa1771dc43b4826ea17313cc85bc35507313c1615d8f0496872d0c21750b58c0a183c02685e0a1672a045d550b1819a42be74f907ca15b3a7c85450ab8b921812854c0cd02bd429639b90999a0a3b9c27089d4975f1b6c8484b9f822a38a2593cc03180e32146228baf173e17bc2d785ad19592c5619a8b27190a2c5284bc495066538466398e1095bb31cc56e50918b221812717c62b0dfa38bc5d2507f87e6303283ec11502b52ade1e68359156d3cde09f86be8a7b06c40ff45378a6e14f26dcc42f1b722d8229ec53d086d2ace3028ab30c19302641d8334973b0bc41964ab3804e16a2071c7cb0a5e045413940558eee038c83e805520fe426428f8ab30ace12ac4af82849567038c84b805520fa1ddc84c851f214a2ddc5bc8b7b18d231146058b9d156630240ae88070216046408887610f8642446a687851e6e38d2852cf0905720b6c44c84a9163b2c7425b508196ee2c5e6348b16a0ff015483e908106a6038c3bb878d211a41fc84cca4d1fa23c2450382db05ce0c9283fc1190a3e242c1e5908b165e09046478b3b955a056a02ad07d2102038c3bb80b50746028c8318a03140a293428f907b13fa17fc852878d127e03e44ac800f117241fc84c837f109a0d2c26284dd09c619bc028805516761aac08a8282a14b147c1d180b501ea42641a58351214a0c3c21b50a58a3e10d42628b3b022a12fc14250999e92018a84bd07d2102038c3bb90a5016a028c8318a03140a293428f907b0d9e425c4ac878d20fe4264426860913fa2eb2852d07d21021ddc852878d0db619d47b48593117e02c42c8906306fe10cc853c9811409429683e90810eee3c248528a03140e418c272884f08b2002c056843705da095c81d8723035e07d40fb834ea14b41f4840835301c6293428f90a50d9e04644858e56a14b038c83e8a4d0a3e3c2484083530eee256447588b91cae04642f2884f140a13944eb50a38c1a183c43788511065426605a80f520f617326fec7b91bf941f6826878b0eee41f4846c93f1ed2256485085e4a0fb426482680e30f1e1e2c8408777023241f441788bd11720dcc1ba88bf0cee3c2401985a70e42095c115827b04f20a140ae8e2915661f1c6228a4b16f231ac2558983211a279c4d6507da09a1e2c840877720fa427c33b90a190a23c2284fc0b10c7141f684c904d0f1e1e2c84087771e12427c83e86390ced427e784907d00660dfc2d384e3213b1c8412b509b90a2169a84cd04d0f16038c3bb86db1ed2399c4ac859314ca371284bce67149a147c1a9895911d622e42f285931ed219bc07c80a30d5e1a9c355800f06fe182426e84e300ce012414184b7022a1ada59acc451669425634a90938c2219d2800c2db2001424649f908f8bca2562846c5690aca12ac28e8284a117147c3e390899c621592843c2b91ac54206071877707520eb401580b5209a42041928a07149a421628f89fca1030eb41d480e3209a0b6c8428fd10a3e02d40ad907b156642046228c070ea93f465268fd0a10b0b6c82680e3022a04642f290810a3e29344ab508185b617948405083839e07fa840c0b512b224fc3c68cef9e920a1259dd04d016a056c5598c4516f2301c2b285670876124c2178b3b168631cc5fe8b5f1796143467787c3100d41fe2f2907b823240f63e386c99fda056a071c777207a296c50380e307520eb401583250d91038e3bb903d14b6280c50380e320c6002c05183251e1140f63bb878b0f1e41341d68f0901c641ec83e837f105e22fc33b8033207941f600580b1015a19d433b82570db6214439085a6a0f710cc271837306e2095c14d802f035e0bb42ce8f690cee18e449f46c981c61b241d482db1b8a401c2f2504d8f161e3c07d40e38d92038c3c5878f01f63c2416d85e5023203ec78482db0bca37143e38e2881c71ddc52d8543140e280c831800b014602c40718f090f1a0b6c82646c9a0ee41ec3bb878b0f1e415c07d8f0905ae1b2283dd0770f161e3c83cc0fb075941de52d895681c7418c05680e304ae327414d50759cea0c2c1b583e1095e0d2416b82db086e3dec419463d8c7a17a2839c459109e0bba837c53520dd41c631b86bca0df14ec21b506d895e15da835cbad069541a66968e86a0cf3d9474384dd06f9419666d8256a0c722f4272837ea0c339d41d6505fa0be0b6482c800ea0bf) (ReplayFast.packedGroup 6 0x176c68b82c51c0d460612d81e4a2ff19d435f87e314ed455e53b91278e02167c7b4509b8c5a175c2ec8a770e0220cc2ce8f68a0eb3e5c36086bf0b9a1724317800f14ee414e2ca8f689f2f1f8c53b8f838e023dee2c88f689def16543398f690d523b5e3da87130c0d3a4e3318e4998ea183a721c6bd1c7b198c63a8606991f039c07c800e990b40a435e4c778066426a634c6a90d5a31a4669860898eb1d5c3a8870098d301442e68c6918e7164c3044c698c5a20cc306860910f2164462dc73b0e01316633986750b221ed2626c17d1b060184007862f0ce617dc35e4c459b7e003c44b8d82986f051c74380590d8130be7e78e40985318bc613c6750d7e1af439f9168984b2254256894b1892311c60ec0871caa307218bc319062e003c17184369843225425683351636307e56c8b9b183b36840f6815d04ce201a60dc40f1dad30662058e4298231abc7bd4c0f87f241d20b6c16702d9302e2558e9297fb20c48ab4bfb81be39225b8c3ff1f2d2d965b88b6495572dc45554aa596e22a92561cb7115852c265b88b08964b2dc45924acf96e22b3a5e5cbfd17952fce5fe8bfa97db2ff45f94ba997fa2ea25cacbfd17292e265fe8b8895472ff45514acd97fa2b325f5cc37185d2e9e61b8ba6972730dc5c94b05986e2c12590cc3716412c3e61b8b0e97d3316c77b4b5198b62d42217cc5b085d2f9e62d8e3c97cb316c62c4b9198b62e425c2cc5b17092c0e62d8b02961b316c5864bd798ee2f5a5a7cc77169d001e63b800697c731dc63a4be198ee31325eacc7717d92e0e63b8b82960331dc5804abb98ee2aea5c6cc7317a92dfe6398b8c89b72dfc26d444f96fe113a578cb7f15e11dd660587748e6b302c39a4b5998162d62022cc0b00892ed66058bb4977f302c5df4aef98162bba5eecc4517b9212e622884a813b311404e4a91988a2a42435cc6910d52f666348bd896bb31a45ae4b5398d22d4a59fcc69167d2a5e6348a96950f31a4543401f98d2007a459cc8511652f4e6428bd28e2332143884b4d990a2d3254dcc8515352f366478bcc96b7323c5ad4b49991e2d2254ecc8f15392a566478a9494e3323c53848b3984a22ca5efcc2911652f7661388b290d73084435484b983a212a5edcc1f10952f6660d884a905730644154bd7982220aa5eacc0f10551dd65f4877497a72f943ba4bd197ce1dd25e7cbeb0ee92f365f187748e6b2f7c39a4bc797ba1cd25e2cbe10e692d765ed873496b72f6439a4711979e1c425accbd50e212d5e5e9871096ab2f5c3884b5397a21c4237ecbcd0df92d465e386fc969f2f1437e44db96ba136a5a6cb5909b52d2e5ad84da96932d5c26d447596aa11d25a3cb5308e92cfe5a88474953b2d3c23a444f969a113a54dcb47089d2a665a5844e952f2d24227442f967e10ba04eca9d01392a5654d809c808b2a640224a91952e0112543ca95008929c65488044803f2a1c00f400794e2001a12ac40f1f9e0b5c1d480a308660dfc41884310bfe296c7339063140619ac257817504aa03fc004815306460d1a6a1c52f1a853b5e0068ed69a2329446884e4394a2390a7bec4ab1f053dee3168f7c99d320b4893463b8d8a18ea0b6c16d19d1364e2558d929edf100c829431186223dea7a9c90b1ea539262008f6e9a8b23f47244c159a8a04da301c603182942ce04a90b2a1a70fdc86950a58e7642927edc3f71fb541462ab90509f2f10d47cb517d9cb241627d7c7971f5d37de36b8df69f8f10047e34f35822a3cd23f5c7c70fd535062918d409ab7110c6ad4cf5895233d2184c54d0611256e1fc895aa2f739647334c558dc631528bcc4031ccd34f65268d3ca2ef104c2a14ce587f633927b3c0191ecd45d62a0830ca2e706fc0f65171923e174a8b7c143001d45b63a886049ddf0394777516b81921e3c89451698f561c028b3c54102923a1a8b2c13f001d458e38987b4a2c300142e3515f8c5e1af28aec2f31ec5456e4b389aca2b30bcc19951578fca264c84c5155974a18a28a9cddf20f945463ab8baea29f1644380514d808e052a7c6c3f11f1a07b28a5c0470296002c03e50b789e242da8a4ce8701520df28a3c1b90f8a09d28a2c1c304e9450e4c38a26a2830bbc1a54a75800e29d463c513f840644b289ec7390c113cae7a089b0965f3cac5975139947244e256dd135100608141018c0d16fe2b6c896513b99e2181a89ccf411e863ddc4d85137857a2c5289ac24904e639345734c8d8a5e200c5a08c01130a241c579cc8f19192ba65698ad1190a323c5748af32267060412651318b6217ba897c7c9100d44b60f681ef036e06d40c181811a113ade32b8eb70cb544ae4c489b0991b32345134f7d8d5a4262641ca770ce130560308d830c02003c070867096831f2c3c78803180630346428b7f19062b6c4f989f112c625944db8f991056305461b8b411efa12641f850b18f9642c253dc4ad07e229ea894c21702bd449e66b8349069e0e0416e8954a24b045c891c7c91c51445608b87c922292b2662d8ac8a2433a7c7ab511f87da02a40a6511d819a446e0af8ddf9bbe1d5288cc141001d445e031830b069d44563c59113900a44466ef815a94730d644db8901144a28e41e5510f8b2a1822886c4ad0665442e4c289b09da720ac2e28ed3182144262e28305220f2e545fe8b10a207216c881510590ba))) (q (q (ReplayFast.packedGroup 6 0x41c261925b053e49be29787cb1006303457e8275036e06d48a382730a123234102820723ca497654484a50306113c1c78adaa4b71e3c14f525382761b8c261852f0f96496c73792532471496e255856724a72dec6d088030eee491e33a86af12b148ce37184c3203f29947334a339c0e1e1c3bd85da89871b8c51984c31cce294c919901f01da03848f58131247625646e289130b26490631c866ea47736b43fa8fb0a467130c91986e3203e03c407991eb00c2399c526878f02c60ac492087c9247549066d691f0a47f0af41ce501f8dc6130c5198cc5203d450628e91470bb63be41ac890307953a5e7e591409c43226492089b098ab0ccc74b89b0898728cc91986e30986315407985791cce294c5268e21196a394492d9247247e04c2923c17d050e14043c788091bf2303460380871d7607b40f785e90be211ac0c085ad0b6222640e58dbf158e02240034e218dc628cc26180f31c4148fe0198f088987130c67686e3247e0ec4261923301e213f43c79252898748cc91f80f123d6038405a86e3248e130c7338a530f1e293291fd2330dc648fc7338a53149a13fc929878f050d496e51986e31b5a04e43fa8e5b0d820134668523f8dc628cc710c6750c22491c92e87c9100e301c5de8959124204947104def972a317a51ac5950ce618e43da88310dfe1c4c2f086069467496c67686e3247e496c9239233196a03cc3bb8809181a021c4ac8e671b8a244c51a8a33214237ba936c2d91ac549ae9048d62a4d30a1c2f781ef03da17c42d685b1030211cc933c58f24cb072c5678b8aa4c719cc31c926181620eb292fc4350641496e923923f01e61ddc91986e3249624846e2925b24bb294c733525b8f92200c6068dd524ae331a92cc5130a323a646308990a4af147425b5255827240726f7ce510ce618e466080af1bde0a0a91fd233249a48fc3bb8ced24a748cc928ccb51f99493e6ea8568a49b13fc27e87aea4971b8c4ac52498b263712923c6e3248b36b44ac5243914e27c2920c1ed066611bc17b8990a47f1ddc91986e3247e294c526880909fe30346ea8fd91c4548fe3718e66a477399c5298959124248ec401523d9b42200a91dcc0d246f375491c44c3806e13f47338a53149a1f244018c03181a301c67e900b1baa3aec124824d040608147c9805f246e48e4490813306163a1c7b284c320ce143c1a98439097222742b1834709260ae475a839b11ba3e7c77c523989fa3f6291bcdf90302060c28c8d08a46b0af419a52338dc648c652a8e6695d344d4574922f840648b6102912ca457235c4a352298fca1c02913cba91645489629a84c09e3f34349118d1713723c7a911ca81175618a22decbe90b7a2f9a910cd2d1a760c3290fcd2d1a763a1a90ec59119e21c0490dc7e51045486644a8e7aa42f3a1c90acc0f07d5484e028804f09154846306920f801e1744380520d912617c28e0c0472381482e1f5830d10e224ca776c0611dda017a904c8bf0c71481e44981aaa40b172437287370c0d480e47b88f11a2d474e5288a07140615dc4e5821512ee20ca610c895184204548e987c51c51472e52891caa403273450151ff94a247f66968576a3f71e243be86fca3f3224c8f65055936626a424c9054a3ef1b142c9866ea3eb12ec88b51f3828e01948f8c6c50b9a390a8f7c009001a03f28f6d1db100d47ae07680e1001d47a60a3830b1d0d479e4728b2d189124964958925106518ee36286050c1a198c53e863aa3cb200c6068afd23c709cc13a8203040a06dc6844c4d97062e3a0b6c6cb1ed205b42ca91df1899478658b8b3297b3234c15f8bd8a3bf04d4097800ea3bb20148edcd81129147666868a811a2e270437e51d78d8e3e5c612ccf11045308661284ad1842210c60f8c4716362524199889f10c647564888be91869474e44a8115184a12b46108e2902ba46d444f8de310861efc55888f71b2a345c0f78709179547463e58804a39f1c2c2c7475f8b3e1684380875f1066264c3a58ee7090207628c7c6c70cea18bc8cf8f97175a463c83a51cd8aee472e50189cd095d31a636286b90d8218bc5d68c68a3931b1438091c78f523dea8e2c88910fa3be28e1c8c7232f23c44a3519382be057405c80c5021e381a0b6c67519c205b4353862f2326465a8e0c027001d46fe6c18061001e18bc339871b0f6946f66c1800ea37718bc3578dbf02f946e673f8940a36f12b47978ec6a36b04548d9c94923632ec40ae51af9da23da28d6cf6919a221440258348a3571a9c2e4914ea353081c3e889b9048a469e5788bcea34b1f8c355914ea3472a245498bcb18de2d0c25285070306113a5ecc94317b231028d0c6a72051433e061818102aa433c126519f8cea464c8cd519d8a120eb28cdc67519c218bc67885d2a33306144b2871115a6079a768c351069e214476851979ed218342ca85930b2231d43ad9195801e20cc39e887100b5464e35586a7116e3da466885930b22180402488330e02462e436874aa30f461c8c5918f0d72172453b86750cde027c8c8c02d001d463e8c586a919e2334c303518b80a6462a8c3c7e30d5a461a8c6c5910cdd462e678860ca313149c5a5513ba27617342e49187014a003c6788d6ea30f29dc8a7d14f0cdd44ee35e86632275461648f80a50d7e202c31d4b4b840a13d44dd8b4aa307261c4d842c59796) (ReplayFast.packedGroup 6 0x1f2c5b98b7b1c9a3a346c58da11c6e09d41508a2710061dcc4c487770f1219d47b086112517010434c527b9216049429787cb24722dcc7268dc11b1638dc13a83cb079a3bfc1508a270ee61ccc01f835908de271c0e4922f959e31fa84fce6f0dc62b6c91987af0cea184442584c3245e0eb445f909ea45f12ac48581250a5e1f2c2b38b731c9a37047468d8b1c6e09d48a383cb079a3bfc34c82a11f561dcc01f8357244708642e28b9315c12b6e42584c30dc605b47338a6523921ebc2e482b100ee1d440be86070b2a477a425cadb05562b6c26186e3109602d407880f3054e488c7e287d909fa1484255856316ee49ec5208b7519fa4a2c4bd92909097130c2908adb0dc6351c42587d9054e12ac9498fc50a02158c5ba8b7316ee33f47268d9524f64a249178121023a381c5f38aa103de03640c2897b0bb54a4e3718adb054e12ac261884b0fb2351c29084fd0ac62dcc5bb8e4d1b1636549448fc52516232c46e9293245f48bc13952938fb21484090811d1c0e343493989051a2d4a2e3ec85210956158c5ba8b7316ee361c7268d9524e24a6c945928d823a426e10182729097212c56d86e30276248c0be8d1b22fe206c409862f0c5a334484d8cb8a4471b8c4258fb2a3772b3c630484b95b6212c1555135a26a08141018b7721133654896484b8986422448581250fb214bc91180b501e203cc8f584fd247200dc5ba8b7316f2402c7268dc11b1609cc13a83cb1dfe0f341508fab144e1dcc101873306b211bc8dd8f6103922b1c5f1800717ae271c2c1888d0592343c46e884aa37748e45bb8d95095646ec9448a75138d488e8448adb09861b8c6a38fc5054e12ac09287d90a5e14042b18b731c9a3a34911508995b6422494b4ec7895614042b18b771b2a3aa45209289136626c44b28963130a3a8c4808ec6a113130c56d86e3211202d4078923916ee0a9c6ca84ab07e23f148ddd23916ea33f427e897b2525422656d86e31f8a130c2978adb054e12ac2b38b771b2a42249448b1716e637048dd928c9d8f345c5c48ec6a51b14bc255856709fa2dd46c3928d25371e0c81252998fa21f5c29785010ac62dcc5bb8a41136626c44c48a0d1de22a24102835d16914a5e07986e31cce25642f2881b252b42847b45293a4722ddc5208b7519fa13f4255928d2523232c46e8f4d030a1e541264f4d97963d047a68d16a377232c46e91baa51f26cc77889b0a3771b8c56d84c30a5e256473388eb103619d48dd889906662adc08d8b38a51b48e45bb8d9516ea361c80584fd24e24a1c945c4ab1f1a4a260c081eea50f0d5c05e8398a4e325943ca89f2a113351c56dd0890dc62b6c8f582a524e200dc07880f3016a130c3e588071806301467e927b24fe150a942c9732507163c940cb8918a149fe3c7850904920934103927d8406353a93dc1b90b5a261c5ae5271a1122b6c8f5803701e203cc05a86e3054a3ecc646c4c30dc6150c29787cb0f1e14246468803119623746018c0119fa362c126824903020614101924795023d0c483882aa1132b6c07880f309861f2c2908b4189fa422256dc6e315b6150c923927115b61b8c15284c30f96201c6038ebb249632a441a88eb1802362c60680871b1a0a7c7cf927724f2149c2968eb51df22d0473385731c763c2444c84ad01012d0628488cb168149e65129273136e3be293bc4a524eb060c0f75273944e28947a18989137606149398eb495b71b8c56d817d09861f2c2909233100e30346038dd5010e3aec93a84b71aed49d625582b103de1ebc0bf8f690cea095c2bc80af0be222646df5247a4e204943719247098549c63718fb30dc649c42a184c30a5e49c414f82a50f961e3c4018c0d1802021c6c5924b11d617945138a25106a26244c289b713763d0c41581851d3249ce25281eea4e31b8c7d986e315b605f49199271181a375492b8d7700be0ac43d78cd0a4e348cc26186e315b605f43e59271100539de91c8e770acd49c626185210dc61ddc7b48e9d0af200dc02e805f09563df444c925716ee365458b8ea914820fc419983350bda26cc17b88470892171c6738bab97c22e3a56dc4c30dc6041c5d58adb24e2491e3e59247100d49c6096899b0dc60eb47848e750066497631c8672a48f30346038c0115fa2ef4911cd8b24452b6e5d5810709861b8c8ef813b002214bc923829f15b6296c68d91e59e120b9c2f24adb89860a943e5925b1006303457e827304ea080c0da91e517ce12942838aa101b22b6a923c4c30dc62eac8ef813b0f96491c3bb8803181a375492b9040a4a7375492b4baba4e2494c26186e30a862eac284829e97571f2c0838807181a2bf46038bbd1802362c911899b00220a940438c031b0e33f492e85270a5a0a7c3c78bab04de091c12481b5030602f46844bab8a5a149c1038203225a12945d5525d95fa1f2c1398275228e06d40db829f0f1e081c10291e524ba2a2a911c90b0a5e1a5c34a8a2504e616bc2d8861101321dc445686730cea18a4911871b174a00445f488350b4d49c692984c30dc6148408387cb100e30346038dd515fa2ef471b820124e2266c00892730ac612ac24f84931cde081c101820517573a645a18bab1a1a16c434b869111fe18a2939c4fd249a095c0188f68a4e31f2c4038c0d1baa3f5491c8e76a4a71b8c929854324a60a948ef80110276)) (q (ReplayFast.packedGroup 6 0x34345fb8c7915fe2e0495f8b7516ee2dec8058ea914823684404877b0f0e1f843958729257a223468b8359072a0b4c21e915aa57b4af42f352bf8aca15a42308511093e2d0a95ec58f104e258c42489a918ca402c6c3839513da0d544e452bb800e2b745c78b810b8e20944c291cf13514ae60038b0aa56f2f244d992b59a2e2e248e752b39082163a958d03912b14abe2d68f16a55b18c400752ab92b20d44954c2db0bc94a860b692a12462257c0b68959224a248a951c7770cdd4a860b692a125461d546068dd50a42159c25b848d095641044af9045222e003a951c755181a375429092330ace13dc275849325463ad2950c16d2542388a953c787254b1f145e552a3981a39548c952a1822a0ec494f80551bc54a7e08a84ff249737ac7ec52338eaa14846eb4ea78c5e1afa646c72f1321130e5948b7882db05b4676816d0dc63a9c14982871ca2130c9258e6714ca323407680e101e647ac919816f00d60ba44ac8a3b1952174c2c9860910a6174465ac9750eb53236261816d0dc63a9c149924b026e32d4143817d191a01846c18777001e2564822884b09fa1f1c945cda50ad1492e261816d196a147c92580f32516159a925c4c30a3e05b465a8e510ace2dd45b98b7716f633f46c58d951b424a2c05a80f123d613f48128ea700c200dc26186e302da3944810924b11d62b6c3e38a271312261c7b181ec95b7173456d528b82da0a1c5bd8da116ee36545b98d8b1d1a130c28f86e302da32d47288ea720424a7c0308d8303da07bc007818512b223ac42587c71006289c3bb8989130e19d47b1861102464a2a94fc6e302da130c753817d1cb604c43e3859510064a763bb8f689d4f05b47538ceca52f362c7a1526983960c1c8a1cb0f1595407e06791329d4f05b414984c302da394465a8ea7203e03c407991eb09fa00dc919856916ee2dec6ca8b17148236848a1523382da04dc8f580f301c203b40788e511b7e0c2c03582531d0e0fac51d837d086a12fc1a7501f89863a9c07880f309fa406c5bd8da116ee290458b8d9523d600dc0b68cb5203e450e93b9026a03f3a9c05a80f101e613f4261901b16ea33f4812816d196a2ddc6ca928916f636848108a4116e6362c6e0900b1faa147c8f58037249623ac2f288352466220480f87c32285407e5e58f4d203e2c1c1ac842905a60e4a919c9b1230626244c2901ea0431df48105025830a1e24126501f9e9a2f2c1ac8b11060a0f1a753c6e302da32d42618e51203e04dc0be8287252e40943e38807181a301c60280871d7629040f7818524663a9c44c85f1194626c442292689d4f04dc2ff8dbf04a63a9c720529782da0a1c65a84c309fa40943e38da39b46201a812c6e31f66407e3718e67098605b480f9297050e29948125297996a3f52812c6e312b205b4261851f1ca232d42f28835198e409493fcb77096d409644c8d95162e290493b928903de06144d9897318a60cd458482d4a03f05b437184c3196a0a1c28f8e510ace3f545b98b7716f6396c6e08d8b1b2a29046d081ed24ee3df40c2924b203e23ac2f28835204a200c51387770efa26244c38cd1006e3d8a812c7c30f7a2f2c7a68b1118a220a41ac897307960f1c4d689b3007211c444c83049d3b1dec8124a359376288a425c62f0bca164c339416d82da0aac0b6884b0dc628d47338e9d01c247ac030881f25213bde4828faa9d3b05b4371884b146a399c40d8c8c946b130c290816d109628d407880f323d613f491c803716e62ddc7268dc11d1a362c74e87d9024a242c13a8273144e3eac1e683cb1dfe1ccc103820306b21a5c2e28f3f1da62e3c5cb8969000e2b3c1648ef708de072277bc4ab036e061454b8b3c9d3b1b8c8f580611cce333e2e6881f0c1928d60b682a70dc6212c0b68d471f8a14042618521095628d42b180611b062dcc5bb800f1c9a36540448ccf0fb204949168272999f1b8c733806110363a7251ac6e3109605b40be8e671036207c2a1cf690cea35bc2c880ab242105b642584c30dc61f2c2a18e671dee296c0b680b501e203b407991eb0f1e266c284803700c20a944018c03180a33f4126824924fe06040c1820504061c9c0dc89871a1a2d0c5ae845f093214b459f85ab03b6333a0b6cef70dc6212c2a18e6714b6130c3e58c8d02da1ddc152829f1006303460080871b1628d403080791b06003c2568959011244b4475852724df26ec5124a3582fa266c099812d14693bde42585431dee03c407091eb056249ba949c2f11ec94a464ac8a3b0ba549be03086e312b228ec84fcc750ba53bde26186e31096150c7338a65191a1ebc72382b100ee1d44721c17d1ade266a646c6e3198a3ed22a1ce43054a390c2a191eb006e03c407980b51919390e371884b0a8603c407984c30562390c80f927a9c871b8c8f5806101da477c2e68e4315b731cc2f2454395b60a9477b84c310962b6c0b6890b024a1b8c2a1852f0f961e3c4018c0d151e427c8dfc3ad235f0d4c1e5509f8a5e1f2c3c78803181a2bf413a81b5228e300c67e926f019e49fa77bcadb053d05b6371816d1cce0a7c52d91bf02fa3aae77b91de95b7130c42586e315b6427c158807702fa407c93d8eab24ae242c29787cb16e64a446c591429d5725647558e470ea20eb478488b921453aae4ac867501563aac2e981fd235d4a4648581250a5e) (q (ReplayFast.packedGroup 6 0x26242358a26a39b05b4164893f2612032408c815b1bba301c6758a5b051e032408c815b156237746038ceb14822c5c6ca88072252401c3b087c10eee1e248e68bcb095a317c710504992ce4122519c5ad0b6228ca986c17f04ad4c269848288a61705745588d95162e3aa474a829aa6130b2449f912502d94c1e254836ea60b1f1c52692e6a60704640ad8ddd16f2301c2b48565100e202424f84930a221f04980ce9923f54bfe3e481170d91499e2379266a5cf1f1c5e152c18a121e3c4048c03181a301c67e8d871caa3aec8128249203e055c7cf8113021a2a045c58ed50b5a1bf43b989ef13e2258c465882aa543057c5588d95162e3aa474a52658efa17bc2f885ad23f6372c74c8b81256642da8e6d0070a8a473274ac899095a17c40f7833518121c3400d82bb1d2948069008074a093128c4d94cdf86b23be2164d2a10592412466f92e70512399c256889914aa296c3e38807181a301c60280871d76290494481ed0bde460c5e489b1236e01044c492649aeb046495e4cdf9f6605b482492c100aa337c16492a125ce0a2473384ad1132296c95e8809225204440858c0d180a030c6c6808714822b7419a927717922bfc16a4cdfa5820b240b6904911324a8405a80fb191e00dc96d92ff051e12b466f8d1b124232a43e38835100e303460380871caa3aec0f7928902ae17c4386810d1ae9337e256889914aa296c3e38807181a301c60280871caa3aec520928902ae2f248db810d19bd4bfe960816d016a4b6c7d952fd8b42003a97dc7f10e014bb644c92bd02220464085889922d64bb46068c07180a395475d8a4102be17bc2f880c50af24aec7b4872722d14bb644c8809100e1ddc3bd87870f863da437e8579150217c406283f3174541261648e670ae64b9c0b682c9258248c49509049256201544048c0d010e0a2493b8c011b16256497688eb03c241041d6800f117200dc97e92fb06fe030c05b87c7098a34345a189890a56289a824c0b5191e4bf42a091790616050c2b9904907d54bf60b680551012303472a8157023234fc2b992fb92b24aac2f2804b05b60d22976c95925da4aaa97cc5790ce54bde4b389bb136e3b32973c2c925cd4bd64658d16a5e7134410d52f1a0160e728b3c92322cd4bbe3c3877b0df94bb61a8834f10e224f445b86730cea1c6c63b52c182da0b2495092c11ccd4bae0f784990396079a974c7870ef61f0c37e52e7a5420a3a970c0c905114b5601b800ea583296c8b58288a1b721148e742c9a54205b4164889921b64b8c96092bd25c2041c08c92d500aa1fd44048cff180e16ac972cebb0bdd4b8e2548899016a03ec0af91291562377458b8ea914822de460383350bde26cc2b488070886211c3948d12a5c3436c164816d11324b0495e8e2325ab022c25488991e120ae419a8b1b16322e845cd8da118d617bc2f88ead100e1ca400b92d4a5bb22645bb8b7916f62c5c7548a411bba368419a85ef0be23ab4403801d0e524b5634492baa1b70b240b692a121b64b7405a92d4a5bf2e1c2ed52dd895222640af91291e7a2ac46ee85170a222c5c7548c07066a17bc2f8880705761ca4382876114014b5696a84a911324b0495e8f5f020e04645d18dad0fea17bc2d586c0a5ab12a428f92d5016a3cf286dc2c9095205b444c92a125ae154c4908d1b149a13fc7c98b7716f22c5c6ee833302ba0bc486d52d78952226496a80b502be4b5c79e8ab109fa13dc275851b162e3aa47778b3d066600dc5858f07060d4b56254889925824af405c80c51ebe2e8c6068c6f0bde17c44038729007a1f1c95d4f5f9b1a375419a838b0ad10b260b682c9016a3d7c07d80e7191e4b5496dc05522514b56185895919520b6c1a582b700dd3d7e4ac92d502da0b2405a8f5f076236b427f811902b637745bc8c070aca15a440488070a2e144424f877b0f0e1f045004f5fa5aa05b416492a10a3e02d45378f5f1e794b5616492d512b14b6618581431d0d4b5e0af912914de2ac46ee85150a363aa45bc8c070be215a44038705093e1f0c3de8a00a5ab05b405a92d392423f2449152c7a0fe201a164c16d258e25644758e67059224844918ca914ca1f1c41a8807181a301c6ea8e551d7638a40af8f9f0116044c06480c51a1a381c3d78d170cea3da4308884d259e0e441c28a05136a2f72967c5650ad2145428d849f1d690b260b68959258e399c95082c914ca4b3c92686751ed222dc80385e50c5e1abc35585a10b3a2134380800f140a075c4eb84e725a3138414152cf8a3e406c8458a6f16ee2de45bd80c9017203147548ddd1b421ebc0ae88071ed204443e18579000e2e3c71a52cd89fa0a12164c16d12b24b1c95083b11b5a371408c8835257a38a46f188810f821eec3c382c90bb64b2e4658ef8a59302e468652c792b205b481c92c591d601544048c0d151e4b1428f83ad1e120d4c16d83cb02321792962ccc71b894b0e45d8cdb14094af60ae92bd1bc54b060af9129257b2ac43bb915b9d52432e0b08f6897ef3ad458282d2859313fc5fb80c502be29bc55785170a22402c1cc839d06b20b1c1648ecc97ef13fc8658bf7022205746f18ab11bba1dec3c38ea916f24afc5c48bcb0b6a3b52865c10b21952fde27f8d0d1c0e4afc5bd8da11012201c3bd878717ee1f042ed50cb81720d5c865815a97ef13fc0038be715ba) (ReplayFast.packedGroup 6 0x7bc9c98aad1802055440180b525394e4e6e08d8b156e06247a1539196662ac455b80c502a94de62f285930db64e14777884b0ce6247c9bc538f94ca0454144538d8f0e200a9c5c4ad1b2a2c5c52081ef03da45745408e070dfa2b2c4b29389839626244d6515d857a06248ae832ca70b1b6c0328adaa6ef1724380453782da401c16486db12b217949b9937d016a4ddc9c48eef0a121ddc2f2883511d605b40aa8aaf155a2ac46ee8cfd201637046ca8c071dfe4e1440187cb0f7a1f0c93b90cf204a09245a88dcb15be2bfc29b53898db6019c56d5385859217942c986db03f639229bbc2c90db6399c532895926fa468405a85e526e61ddc41a88eb02da041c08a811102164ddc9c28803180630346008cfd010e362c9c391690a124c2693b9025203e3d0c7039308a70f1fc43725385816a1ddc53287b90f7a1f0c73986e50b9a45a4284938115d636548db937f002206cc00780a1270715c41415381a04a407c685537fa36e06040f3537d8bca164c36d884b0ce64dee5d693798d4e18229bbc16d26eb045414753738b2647dc7b491a1a3424dc63178baca6df14442b2536d86d60eb29b5c2531c814da628d8566a6cf030c68653659e12214492e536386a60eb29b0ca8f237d4d7e4dc929b107e27ba94ac5e5127e4a529aec0c926b713f41b753598f5e281a9abc5650ad2146c28a849b1d314d563179066a6a7426c31448e387260e741ac88e2a4eb128493a534d927e3eca5bec51516f94ba610e80b296fb12745a14a33900e4ba4404453785a6086c1ab8392859305b4164893f146614dc5be889909524b8c9a6532b87460d2a5bed32b02da28cc164893f16fa1f2408b8807181a39540ab80b518354d1e1b6806e96fb4d1c9958537146605b4822933f18360c2c0a182b716f94d46260843696fb01bc1a58b7d07464d3e12983eaa68f14dc0b68a33059224fc07d9347113212a49a6d34b16360cd415c8f08a6972e845cd8da1269317bc0ae8689100d4d1e51980fb2656306a9a2cacd03914d0e0038d0d158e2d0c0e489bb130e288a9a0c01701b5306e1d68f09267e39d41b582d705b6306a99fd041208a003a995c16d14660b24995893ea67b124c28b85668a97152c2a88436a0b7410482283ad001e0dac82d533985ae0d1a29dcd2d0a763c5422c8436a66f39540ae453782da0b2449f91250a6d48567e78e8ba0b23c2482b83ad05b6003c73a836b1837306c21b40db9d16036a8a1cfe90d2d32364d88c8d0bdd2a868a181c88a6f28cc164893f15420a3c99b80b5075a3c2415c8537242a2264256933916360cd299dd2b9060d4ce6550828f059228cc49f9337016a0eb47848537242a12b41448ad91b4207bc11e88088a6f0ae4147816d023214dc44c84ad02ba0cd458b8ab08a6f296c12a82db0a6e15dc25784e5140627fc3d48980a66f2a841478a3314b605b499b8541051215dc24692151132057c5588d95162e3aa493b81ef25120cd42f881851092163c16a8b09171548568229215208245ba99bcaa1051e28cc52d82c9127e05b402a811902ae2abc5568ab11bba33f46e08d951d52301c40087c70f821eec2a282890aee49dc24681ef03da4a240c28b511b961bf45b08b811daa16c43438a811ec610b4235846f0a160f3c04b8248a66b26ec4f75331801e01bc16c8350a42b15049988c8f0616485496c533394aa255a997c48d0aed4c2629585251d694bae42085f0a36f2a0470386fd159606149754aa194660b2449f816d264e02d49958541051e4c244038e29180e30140838113021a3aec520932f15022f9c5c58aa101b64cc444c84ad179246da998d039185d4cbe0618288a6131f1c984532d960e0b52995c055265304646f15327a2521e3c1444a33859224fc0b6912514654c9698284f709d63ad4991c493262f14642b353058ad2159424f8493239b144c75a4a3382da4734164893f262e12ac51992f525ce057c0ae80b9018a044c7039305100e30346ea80870ace15a40f6846b263b13dc2758eb4a60b1a2498288991ebe2e8c2f752f5895604647c78e291bc6057427b84eb0f821eec5588ddd1b2a2de40f785670e12145c5004a33895613fc97a8569017203145bd8da1100e28cc404531782da0b2449f91cd262e4c74973932182be032414252e7956237745208c07100e1ee43e38553149a24849738ee7113212a498fc98313614c760b6931ba2d60a12519c7bb0f821e1c51992ef0bb62a045c3811326333b54774cee902b94bd627f912902be29bc3bd8787155e2ac46ee900b1d522de46038f9f0ad2201c24f84930f824bbc5e58e99099e0e6446e92f4a62f05b48e682c9127e4c4c1425315823238a46f1815d0ec21f046ee8b7926214c4e06484fd26054c4627f878717964afa984ca551f4547368e6816d059224fc98480c925fd4b068e98fd1905a3f428e6c16d26120324164893f239a0a3c960889902be12b45588d95162e3aa40f781ed25120cd41998f9f0be217bc0c282bf008611bc987c3070b1e2e2458852c1859224fc8e6854102da4c24064828f2582296c9738807181a30040438e551b16055c089810d26224c3c5e15311859224fc0b6930901920a3c6068e5502ae04340898087180e3aec9608a5b239a15042bb848d03de4a240c28a8117163b52987d2770d1615dc24684af03da4a242628e071d6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e08c88eb016a032406287a50cea184445b893d10aa1fac51386991312010c95cd2b90609461e9dc80490dbe399c52c8a5312b223ac9df816d230e32a451d8593278d4f2605a80c90f4a3da29e3c81b278b3da49e1c66f014a18e28c3c4ff1f262de46ee8b77162e2dcc6e084a90a3e04647a983cd07963c0c17a83572712055419a80c5111e2ada89dd187227641d29e0c7e30e014efe0b680490dbe25649e093bf26994f0605a80c90f4a467a9dfc049276e4ee452c84ff277b294c9ddc51f14de05b29dcc0490dbe297c7334ed98a5e1f6408c8155155a2ac47268dc11b162c5c6fd8f53079a3c0c1e58a270e6600fc1ab9389066a128c2568ed8a76f01249dac6df1ccd4ece8928553061a0fb408382f1151b2a340ae53b19f262de45bd8ddd1b420b2440387c124c74bbc4044fff817204340ad42c982be057405c80c502262a02024c04924c624841648ffea047052481153af829240729d5c107022a4072931c2c90db6498c4ac4c1f983e05743fa810719fd06f66e581bd15b94e8e13b8256a6b71f84981cb5117f1498e0b682c90db601247338a55149a36b448989191b8a164c9ad9263016a03ec2809302a6b713fc9ad84ab1f1d4d6e27f935b0ce618e400692c509523e3a9adc4ff023202d40ad8ddd16f23e4c7ec92c523de0a1292ec47f064114de3bb924d2515069627e8da280930b2436d80491cce497452d816d0a6e25643e38ca91476164c9ad8807181a39549c181a50ce6411431c53838f8e201c6068e551baa12ac71485670ad2057c089810d0a36145427b80c51a114d6e164804924ba1b6c4ac8ca90b26399c0b68a5b1c92247c0fd84a9208a4d6c7b4924d0f5e03241b7535b816a4d6c0725365861a01441f6525da70614dc3e3816d05921b6c0248e6714ca25644758ca9147620d42c993a3100e300c6068c07180233f40438e55177a362c9d593af275a497407d9364a4bb1b6c3e393ab0f1e49729d7c6db2562039c5d6525da4ee1b6c25681ef03da06040c28f4308d64eb492e80b5191e055c01b810d1c0e3ad427a84d104914eb6005800d00f94eae304860f0b561ce4347875b0c221c4c33753a385921b6c4ac8ca90b2623ac0b6880727460a3a9d4c5952233051c88c53a7894e0dba9d2c5ab0c0d4e0e16486db12b214dc3e3880705921b6c0248e6714ca14dc9c18ca90b2605b43e388eb05124e8e6038bbd181a395408b8e790c224c2433953838a6e05b416486db1cce29944ac878f0a121f1c4028c031b0e23740648cfd049209346008d8b181a39544758157022e0a3c80f902503063d0c2688117022604347038ae11d6a086c4c489b9143d4b160fd860f0c121d442f052958f721f2c0a486be8a6f4d34024c04902da14dc02a82c90db645dc4ac851f252a1f1c83d8805016a30346ea84b725894a5602482c90db614dc8bb816d12b217942c9938f0c0a31d415b80fb0f5e4a52984c0b502b50126024853702da015476bc1190f8e3a82742c3351b1a3032071c62d0db63a1433780fb191e173435e8a7d1dad012616485370db625642f2859302da0124733805514ca46dc31786a70c12181448f8bad095a4c244018c0d15fa021c72a81ef02aa08bc05a80e327054c2616485370db625648db862f0bca164c3538609175a247c25686050d5e1aac7338a6502da23ac02480550f961ef43e19309016a4e0e7b487130f6a0a22984c155155e2ab45588cfd1b82365478181ed03660a249c182010452131451851b78bca164c36d91f70ce6323c2e68adb270a181453e871321ee4e8a024c16d0216044408a810705921b6c29b8e6700aa256447585e5106a164c98493a30c5e1a9c304891f175a299425680491a1a381c8db8803181a30040438d8b03de0a2493981830a4a14ac5a151b78f7a1f0c8db4049822a041c008800f00924e0c100828901862a160c08245150a07ba8dbcadd15022e0437e858b12ca0a245aaca810dfa06148db808716a94e8e3398e730b9a323a9d0c52f144d4e7e77c939d038a3ad29cecef91f323ad44c48a22a7370cd419982bf16714e6657d8c94a6eb259c76641999c222ae40cc4a118f861ef43e585090f1e2abc5568cfd1b0e3704126824911ba4dd44838a111df227bc4b285daa7130af415d8d0891bb258c46e89f2a2bb041c08a92fb0d8142165a8818f17cd14de0b682c90db6399c4ac853714b6401c28f88eb0db617942c990850f5e4de49b98f69095612dc05a8eef16e62ddc5bc8b7b006e362c6ca8b17148237746d081ed03de055408a810b22ba289c51288031312261c38487651ec545763de87c322ba2a0470386fd15961c3c9c45085819213f484293979eba406a9c7c5c90d4e391c8fb5085820e045484285e50db64df49b991a1270e391a842c0c921094e2e54091fb10114e0659a8af8a613164c35892fb0d56181438991f68a6f05b480382c90db625642f288350a6e399c532816d271e03243c78509261205545578aad1bba33f46c38dc1180e092412691d10f1e23ac40193759e063bfc284878f0f7a1f0c54489ef142a2adc001818d1b754c26284878f019223ac08a811102164dd49c08803180630346008cfd010e362c98453818a121e3c3de87c327162bac9c053959c0e3a3c5708965266a086a9c7c5e50b2620d453288eb0db64e3c9bc84ad05121f2c29793911b2a) (ReplayFast.packedGroup 6 0x20220b2c0490de2253c85093e1149a05940b980b522a60734968815b1bba2de4603901b100e13f47e981451ddd4b460838fd3258d073605a91530a3e4fdc0ad8ddd16f2301c80d8567100e13f425587b91dde07340a285d90bae4b429fbc5ab016a454c08393710f5e3bbc2ec85d700ae4b443dc86a525f6201c3378c0d180e15e42ce8dd51d76179c419901b267a2234440889d09ee13ac76652d18f5e02d48a986bf0c5a20cc3808975140a275c10fc21f25a14dc628f8c8589fa29ba0b2d3e121420124378894f02ca107c8a78c69190a29f430686090e6e1c54380514f80921bc42e4931f1c8e453a642cc8526e21af29fac51f09fe29ba9f3caff05a54f86850804902e613fc94f80b522521e3c7f2836ea69b0d644658398a63f173477785c90b9601244a786f102ca1994331862d0c5e20cc38080fd0cf235bc01581718e2e214a0b2c16502e247ac2e68c84a14315d4024508d92024c7a768c83510653a7e4b2871094230afc1ce48e786ae3432344c78f14223a7a0b6c8831df1012602486df1cce3b4402486df0d12239c3d28f6902da25648508ca882db0124529908d121605b452f86890dbe239c3d286750c224f843ec8521269a12ac2b38b731d1a39e2883d1070b894d3602488e70539306e3ac81fb0c19239e0b68ed10092297c5298a5927c2423494886890dbe256460d816d1da2012452f8a5314b24f848469291195220d447585010fb2148425484b71d462dd45b989650f2a361c6c589ef13e63bdc4db8fad11cd4a4628081170fb214844858d6d16e639346e08d8b1c4e09cc1e583cd0542289c01f846f040a081c10189b7130e0d9c58f8ac917ce2d440e48795219d423602492910f4a1a248465291a5224d329dece1105f22b72948c16d0092297c9f0811514a6148452c8d6d1da21b7c344929112b22ddc58b8b731b8223ac2f283cb06a6358c15c82db09524fea948c68927ce4fda344c16d0092297c9f08a5314b23b4436f80b501f6039c6479291277a4fd44ac8501260e045c3ec852111d632a441a940309561a242b18ea30e0a44d2a01c06f0616500616d834aa7fb01b4380480b94ee202c2eb86c0a52305b49f093f5022e012452987d9277a297c52c8ed101f6140405a85210dbe25644758ca9106a164c94887590956158c751879522694fd69a693bd8092297c52c8ed101f6140405a93bca7db045479d53e180920a2c9fa93ed27c2012452c8a5f1da21b7c28094011ed215e49fe8c1b277322649dc53fd80921b7c9fe54018092297c52c850127c212ac0b680b506dd1a2628084ab0ac62dcc5bb8b791b1636547548ddd1f3e17a40ab868924f1155e2ab897ea7ff11dc25f53fd8b263ed29fccb1706654a467688c8f01ce012436f9291009a18129fad3ed0092297c9f084ab02da294c768851f0ace2dcc6e093f501f64fe484653f58092297c0b693e10956294c9f68a590a024fd47ad908d9da242329fdc89906694fe608c91bf921646fa9fbc0490dbe467c4ac53f58092297c0b693e10956294c28f856716f2377405a8ff9009202d47688c8f006e297c52c850102da4f842558a530a3e159c5bc8ddd16ee36545b98d8b16ea33f436f8c0b251205540f681850216381c9f9895911d6179441a9272a7e71cb42ed878327e31db412453ef800e0d6c59e53ed8092206a9f5c9b727d322944f853e78092205453b86df0b9225649f2c5e527c7164c30253e180920a429dbc5c90b2645b29dac59d27893b460248ed114a64ed2768ced1276d06ee54081bb1d314f7e4d889b3142e25944b1939c9a73223469c4ed180921b7c7688958a7b7045c2908f3aa77312ac1678568a30f045c1484ed191d6461c0b68ed12772012452c84ff0dbe4f6c05a80c9017203143d286750c224f7c0ae8aad1bba3a345bc8693259e16c470353df822e0a2a9edc04902da0dbc5378d1f19f20a429eac00f00de4f2617083509da3012436f8ed112b14eee08381151de61afa885c2f106953b469dc804914b213fc491901b16ea179441a88eb230e1b7c0b68ed11102442c05a80c9017203149e487a50b4219d4308862f001e00dc540882b263f0d6446589b71165442e02493b914b213fc9dd89229da34ee40248a5909fe248c80d8b791bba2ddc5208b731b82147c2f2883511d64f540b686df1da24c7c05a80c9017203149e487a50b4219d4317800f006e2a049ed83cb06b2442c41553db822a0a2a98fd3d52772012452c84ff1246406c5bb8ea916f237747688a4102da0554083811510360a2c0248ef31246179448d91870dbe4f6c2bc85a10b3a4f7c31786a70e02003c0eb881f263e1d2a9efcef327bb39cc2d585eca7b7012436f816d0cde3da431791ef0cf2003c9ecc2e1235b0d2c1a8847906453b4649189150bca01240b686df091a347c9eb80b501924f243d291ad1da14f5e0aa811505214f5602486df1f8a461c024889902da4ee425484ff1f262ddc75486df06de05849e45355a6aa1afa9e9c9b713e14f4608a852f02aa4e445568d951b824a2455b53cd8eee1e942848a8aa78f07ec1a753bf97ce380c2175187a77e05b49dc80490dbe25647338a5314b213fc8c393c71952164c9e653cf99e2183a9e6ccf10c1e2eb440d8f69014a19ba9e3c8eb0a3e406c08c8b7316f237047468d8b1bba0f341e58357278e05529e5c74d0bc1)) (q (ReplayFast.packedGroup 6 0x5947328913213d1b262a692a1056e1b228f1c275036a478a950cdad0db642160b28e648d9315340b286db0d9234fc27e81fb28261e3c05a901b16ea33f4126824916f636845bc8ddd1b0e402c81088030f961f0c0aa81110216421456f821b08560d549ca801907251b262a68049083e323c15986c88a9b02d4024841308324e142a692a1270a153405a80490832104c993811902aa37746038ab11d522c5c6ca8aaf20164992a0bc7f31dcd499693a8899095a17c42f781ef25120ccc60485ad030a163c1799265170220043dd8dca8a9b4c9c2a681650db650743d780e5282e5024924d2491cc950769c280490832104c993816523de48eca0b941b8db639946e289190b261824a0cc60f0e721782a0bc0b520f64c9aa0ac1ed03ce10fc0c08e9916861bf42dd8d0ca64f059449f93272815313662685c6a64f012420c9385082602d4a0a92a10092106420980b5282a057c6ee8c07127e15340b29327100d50569c2854d0092106420980b5282a47bc88d8288a82b059491d9413927e39942f28593271e1822a08c28f0f923aa458b88990bde20042d685b10eee1e243be91fb140e2584a088f6122b3125c8ac541184ea09bc29484d1040608cc11c8e992712128c54b540f89ce08a2a06c5ab0d714c9e3e187bd016a057c6ee8c07156229047548aaf201622642f888090af21ddc3c491fb0cde176c3178b87140e03f44b080111366163c2518497108242dc74c5151927e17949c793b722a21c022a6d3850092106420980b50a9a057c6ee8c07156236545578cfd264e4a84284878f12f64094124824d1002081410181830f8a44b45e5849516854c9e05a9326a81736b47325385a70a449414754099cca19bc4898638a727027c0a55385927e05947328dad12be0a3a8f8c7f30e011b260a291f08d1315bc141454d8d1204542a687c9016a1b222a6c689022a1b6c02484190826059405a854d095a05545568ab11b2a29040f78bc91cca4de64758dad0f9614bc9c9454d8a9a059436d93791cc9153602484130d12045436d841902ca02d47328dad0a9a056a344c689051147c6032938523e11a2605a86890232056ca03cddd180e33aa0a7c09f029d1a26024841323de1064147923b0d114ec64c18a4113611a2636d81651cca17942c9860f0c121ce43ad8713235515362848aaf0d12402c9a64165816a01240b2840708063964204854d14b213fc9835397961e0c1a923c9b711fe289291dc02100f9153602481650812101c2a68e59080602d491d8a4d0f8e491c9c18285022e1484996c15b1b37366c25b52d180ca1d44933c5d10c19491e25481a4a47701240b28409080e153472c84030c7713fc9d8454d809205942048e590806101c05a854d14b218ec8c2c4ff1eba3e4a31dc165016a1534024894f0de2100c204863b10163bbc01b8899080e396452c84ff0952294c8c2852102123e4c5bb8b1714820cd433c82bd0576381c55f819b1efa0a728c2c0b502ca1534024894f0de2100c204863b0516202e0248403113210242038e5914b213fc2548a530de2253c7878b7516ee2de467e8d95162e3aa45208ddd066a0ccc0aa82bd057e00ec08386792306453c77986c10b56202a8a7c97b0212342a405c0490806226420384a90522460c0f692670bd919e64b289b28c7744ec53e8021230a01f42e6880b19e218ea2a6c04902ca102472c8403080e1bc44a7923b149a4b5c8a786790f5e03dc77780e50c76051c36086bd0e6e198c31687010c121fe438b804b05d2214c4198879133a10d42a6837d07e90ba617484331f8119e602481651cb248ec20486f1080e100c52692d7229e253c8f786790d7a050453e910f01f919e602481651cb248ec20486f1080e100c52692d7229e1994331862f0cf2182291dc04902ca101c72c84ff08122ebe20180b5260d0e9615c885282cb012405a8165081e03cc20980fb074a04645d78a591f8712a47ae8f0e975f0e940b280f3016a4b440b280f30092104c07d83a5023202d40ad8ddd16f23e5420743a582ca03cc024841301f6323c20786f1129e02d41d28a5314b212a428f85010ac22ddc5bc8d95162e29046ee8155006e045408590d905221734944889924ee34e4686932d06690e960b280f30092104c64783a5081e02d491d8a4d0a3e4b8c25b8b7316f2362c6ee81550b9a293402486f1129e041c8ae8fd30d7a1ea42c88baf0e2e18b43048a0510a6012c4da88331f86288a91dc16501e6012420980fb191e103c37880b50a0229949718f9316f237740aa8107022a48ea0b2c04902ca297c5298a59248e05cc27f80b51ea14c7e2d689870d2e289c5df8c9491cf239c5a15311823213fc9cb52478092491c0b94ec78092106c44c851f1d8d3cae69c8f2aa48f059452f8a5909fe294c28f80b51e764c440b28a5f14b213fc529851f00921bc44a78107022a044408593bb1de618443608291263e12ac605856516ea2dcc5bb908d1b16290469c828b030a060492354059e864fee4838d16a623059452f8a5909fe294c28f80b526223cea9fbcf5d1ad94f860ff81b304d94c460b28a5f14b213fc529851f016a0454088810b052212ac605856516ea2ddc67e8d9503da0a2c0e6c1850302381c9f94165809205cc0b280b5039a4b4683d8a4c839b059408c80b52142056c6ee8b79180e201c3e087bb2622) (ReplayFast.packedGroup 6 0x52c33080470c111496292926e98ab0cd419982f527112ba663a9170948b08142918272865314249a6897b1e2d087e2e8860682cb104c20c840705460a5c154890b0232057c3ec852f095a3ca472b8ab101360d548444161930a2624183414f843e1b7c0b280b500920ca462a87a31cca24846d68dc512264ed457481730232056c5588ea902c249040a780e7148949060b2821f0dbe0ca462a87a31cca36b40728a45a72a281a0a7c9211b5a01240b98119016a056c6ee8b7923de13f40a792390092059410f86df02e602d40ad8ab11b2a0a443f684ab104607b471c875d0366143c39d8283148a0284a0741618092087c36f87a3083222640b093c295d30ca40b2821f0dbe315473289131b8a36b43d18ae898ab01240b98c550652087c36f816525c6399410f80b5009224846e28119106a056c6ee8b79265a49042078f9501f54cb608c815b15623aa46ca8aaf201633f4209841905460a5c1548899095a14244bd83f10be207bc9a68f9f0e1a3c5a962c4ab06dd490627f8fd91fef15a47e1c4ab0521315610f86df02ca31547324ed992c627b262ac04902e6087c36f832925c624646e28593124202d4024811918aa3b642078fc301f53b66024821f0dbe0ca497189191b8a164c0b28c551242046405a84ff083e3b648f780670f4a34ca76cd2c509563d742b44c5588320aa476c93ca91c71f9467890b4865301240b98165043e1b7c1948e650f4602d40248c5511c64cb4a0984fd1406281c07288b51fee32a442692409fef147c7fb532d816a103c72c851f02324cb2574c5932785238e10f86df02ca31541948e650f4602d402489230bca2ba428f88351fee238c20784a9113212dc993ca0716ee2584950ca4113653fde145829d022a30c62558f5d0acd238e28f821f016a13f42b28b7516ee2de48058d951bba4f5c27e8049083e12ac944815524ee04440858d0d160e30c416988e298ab059410f86df1cca23ac05a8049082610642038c55023205645568ab11c9a37046ca8f5305460a5c15487d90a5e09cc256912d012e395a62ac049080e10642098165043e1b7c73288eb016a17941548835095a0a8c9e8829695d3059410f86df1cca179457492a08653087c36f8165065239925a2cb1714823152194c04902e60ca45a2821f016a012476c8ff71cb203ec08c851f27ed3fde76c80b523de13fc9ed828a968b0ca4475821f02ca02d402489230bca20d45748ed90a3e3fdc20780fb0952226425b850116ea2ddc5bc8cfd1b2a29046ee867902aa3a8c5a2932705213fde05a91ef09fe406c1458b79022a3fda76cc41323de0a8a574c5e5043e1b7c2e6859319e21812194c8eb043e02d40248c8f1dde142457483292826106420388991db20a5aa09c0b500924c1c51ccf5108051cce15d84a306690ca65748eef191e23ac10f86df016a01241948733080624746548593147248ec8c3d18723090ca610f82970fb20ca29e5d23b1473183c9e586088e6714247a843298a12087c05a80490832101c14b81190a5e3b640aa8a391106223c5578aad105633f48058e4d1b82362c4bd8dfb1ea63c0c1e583cd21f22adc7a18a270e662a2474c83830652063c54d4ae99dde323c28488eb043e02d449185e5106a2ba49c2c51f20362dd45b98cfd2016362c9a6938527233d0c5128a271f561e544dd8989105609340c88e98a70b142480d8b791bba2ddc6ca8b7519fa4f5c993c51f1efa12ac94481ed02aa06149f991398222042c7034ae9843e1b7c02485e5254220d44918eef191e23ac05a82a9083212b444c8f2f264e0a5c2568509022a14bc89c878315d14c9e77782a9095a22647978835191e142405a8297095a045429787d70fa205549c88aaf1482402c9a68f4ca5433bbc6478593279e29f401080fd0c5e47dc53b90858fc61b9210fc049043e05ca5d7c1d700b51b263bb8a06843f087c0b280b50d922ebc4908e651ff70124203893f0db6057c97f92e6975f2ebc10f8eef02ca02d48428ffb1cc9421602484071cb2100c4a8892319524b5c9c1859300ca3922364c049043e101c72c84030c761b225d7c049043e396420384fd175d2b6e4908e648d93248c842454d93de26ac4c28f98843f05942a686c915b603ec10f92a1264e1ebc05a811902b637746038b791562290499e92ff100e1f049c284f709d6281c74c896118c23f94a04c9b3135a22044c85395809225446e2884d28114e167f28568a64f153410f8adb262a03ea950c54d016a087c08c815b1bba2de45568d8b15b603ec0b2890b2541087e10f92e39b5a421649f9084843f2b6c05a80fb0a9a4fd43d7893f1dde05948a98a07140639940a289150bca25d497d870113ae075c10f4adb8a9a01249718adb2626103a971c165127e502c2a68165127e2b6c69f80b526e12b6e364854d0092107c97146c98a9a059405a80490db61b2407d8eef083e019c73288eb15b604640ad8aad1bba3a346c58b79254237142c986090b56174434991690c2219ba950c51f0f8e406c51284ff249a427e4da8a028d93012484f840f23de02d4364907b0db60594a0d8e65175a371405285930cde1ddc994509f816a1534364909f0232056c5588d95094e4e9c894823f03dd427e36481190092153405a815b1bba2de40b2909f083e13f48f781fb2036506a84fc6c9016a1b6c83d80e7123e))) (q (q (ReplayFast.packedGroup 6 0x3da4976c5931952399296ec9231cc946f6024884b080e100c2048e590c7646de4258923127e0204732412382460bd41e650278306353c70389c31d69212e02490270836105420e884b010246dc28f87c7096e2dcc6c582a1136a280c3e384a90a6d46de254851f12161f1c27f856116e62ddc5bd8d8b148236841508a27137226dc77889b30952223c9c68ea2a2a313ac5a150f58eee3a3484a5027a00e212a809ce8d1802201a653cca7086d2d562d58696919718bc6bd484b9196053c49f86750c22020464f8b551096012420e841509fe147c20d84a9113215845ba8b7716f642345208da1251e1ef43bd8802993f24fc0a78f69140e213464f4fc18866275c5014f55822205725aac8cb127e02040a780491ed219d4732862f0bca164c2d0800f006e2d547aa840f09fe4fd480d80b9018a2dec5408da114653d5628f8fc096ab232c0a7893f1ed217948098592941b0afc19a48cb810228344258049083a1054926851f083612a42b08b7716f6365458b8a411b42226446587af0a6e1f2c19a833305760bd48138e509197012420d841d09521054926856116ee2904040884b113226c44c4918316ea361c3bb86791516232c79587bd0a6d212e49f8e65127e053c2f2884b0b2619cc3538609150b01848de4a0d941a391c39387af0eee01245428b5521ea10625aac809180a29046038ebb181a395444c85ef1d5a378c89485f10216030c95d4a85927e020473285c90e4e24fc0a788eb0bca454442585930ce6181435586af0e7a0adc49f814f0b2619cc308808125ba012420980c9150a1f2c8574a85819212b42c988350d12080411484e7150a27fc4b08f551006300c6068c0519fa363472a8a41048a05541d281850222042c5aa888323b22f4a7aac0c9095a1ef45aa8155155a2ac46e08a411eaa2ada5aac11102162a045aa8b8b0b15283650690f58a3e18c2506ca0d202724fc0248419029e4bb42094a0d8eee24fc04090131cca147c024808125ba12dc5bd8da116ee290458b8d9516e6362c6e08b751b0e107c254893f029e23ac2f2884b236e20d42c986a70c12200c48f87c30f9607b41d2888321ea262450689a113de27ac27d84ef1d322d0c4158acd114a072c08883caa1eb26b487a8a20a5fb072c7b18ac70312001a1d2c9b3066a25841d252dd927e053c9be8e64a02724fc04090131cc94ab65d48d16a027012420c84130eee24fc0a785e5109620d42c986730d4e1824302891f0e2612b43da901310063034600808703de0a2408a9378a0271f2c1444f6d9eda1c042cf859d2026003a93fd2fb0d7d309e33993a9184d457e0a3800ea2bb4b9460350a18ba201843064c29825e30a27e9c9b9040e2f4a771c7cb022a3a8262cc12f0c5e309e62c8c2681c7172c2e6800f0b2a038c41982e70f6a27ee38e88528de318bc339822d8e361c02040c0490de2253c0a790a114ca02042018e5908124b5c254822d27064d747868284845b47242e4831d133a14dc7b48ce10b2a164c419800f0632051c11686c0933b1f2c0a48fd2863b05048af4081a1420124040831d083612a47ea431d8102428428f80490de2053c9ca863121250206024814f0de2253c8508a65063a267420a841b095222640408f6919c219d4317851f13f63db425b8b771dc63f8e2d08b45968a20ca771c0490de2253c4ce814f2142299418e8415083612a444c80811ed2338433a862f0a3e27ec7b68fe3096e2dec6d0880316ee29044d98707136226147548b170e4e1bfc2bc85a7001e20d401b83350bda0aec2e38bab975625ca65cd2fb027232e24fdc89909521c042cf859d001e20cc2ec8b4524fd02063bb89fb1c8e493480d8b7716f62c5c6d088031dc63f8c330862d0baa20cc0408852933b0c74850851f14ca0124378894f029e18c44ce840f1f8312a453c84b702164b724cec6750c5e33847b4851f083e267437f8f6d22ba3f04007803121ae38a43e593a31fa5435e27e90a781923cea7e0ce290f9605147e94f6d8baa175c6d2d2fd10652676380859f0b3a1c7c00788330626176443c899d086a3f02318c0490eee20246068dd50aca12dc926840e863b428428f8a6500921bc44a7814f238e369433a861121ae1f1c4859395082a106c3808727063a495c0928b731c9a37047468d8b04e609d41e583cd1dfe1a641508ef70ee600fc45785c5138e2f8c5c7431da38e19d47b485950b26435c3808131255a242c3e3851f096e2dcc6c582a1144e26d44c190a70c6218e4007883100c2075c18e805a8c630034318831b1ed9429e21890a6a55b173c2e892ad10654e5648587c70a3e41ec08c869517822a3c6ea83cb0aca12dc1c2840ea1af3da42c985950cea471c28f91c90c5e172400792d10956159c5b98b7716f239346ca8ddd22da4e540f78155045e38dc97d90d6a2db17248ef80610d821cdc3064da5a142147c024877722da1f1c9e8840f1b4a12da9e8d16d0f8e42843bb924d2797369480d516da142299472387af0eee01240a786f1238e147c4a793cb081e105425b8b7b1b4247442e492fb0d72198415b916ca79717243bb924d20362de45bd8ddd1b424f2c7f18802a79717248ae93c3819205529cac11922ba18b42e58832a2bb04648ae532d955e2ac484692e394824a3a937c9851df149064dd89b9140145c64dc8a22a113172436086b90156) (ReplayFast.packedGroup 6 0x14436f814f00921064203816d02ca316c08c8f690af23fec44c8ee99dd217c27fdc0510dbe053c52f8defa43a3da262dc05114be1b7c0a780491b5a1fa4411856f1ed23b9c38a8c5a82cb01441518051009237bc20980c902c937be0b68049080e10640288a5f08261b7c0a782a9193e37bc44c82970cea18441518115095a03240aa8aaf265a3f4e3c18f378fa23f4a6f7c05114be29ee0a791d682db0124203841900a2104c3bb87a30f4a29dc3938def023203242848297055205548678aaf156233f48058d95049209344bd934d0406061453d85db111e05b26f7c0511bde297c49f4def80a21e8c53b87270092104c3d28777080e1064154829706530324284852f022a433c0aa8aaf155a33f48058d871b82093446e8185156e241c19449518aa6505a371c5c71bde2642364cbe112e518c6387844d1d1d020600d8e0880a30144040814f009218c45268951083a1054371841b1cca1b246e24e958302381a364c89909523a5427e856916ee2dec5208da1136620244b086c899ff1eec3be8800983f145c17983cc92a301440408631149a24fc0248951183e33fc2078e59113212a408c934b14f238a4636850f0f7226c44c18ee699ff307c3188081149a25447328051127e012467f8f3708063fec44c84a91ebe44945d18c0d25ce4d2279bd12525ea0a126bac4f71d6933fe60f8631010229344a88e65127e4c4c0648ffa983f01440408631149a24fc02484130832101c08c930b010218c4526893f0092101c08c80510832307c209495180a202043188a4d127e053c02489511242371467f8d75081e4c4c74a4cff81023714490804912a218c4526893f00a2053c209841919fe3a563d78a07109a3da267fc119183f03240ae8aaf155a2ac46ee900b1c9a365458b8ea9180e4994a08493f927e502a318c051029e0124318841d082a1b8c8a0841a8c6301440248631183e33fc2078e59023205745588a411bba2de4603889909523e4c40489e7136533fe024863b262a100a60fc63100a201242098419080e046474a8f368c63014489e8081029e012449f8e6514aa33fc27f914122b6100c25586310ad219d47b48ce116f22dec3178f6d1bba307a67fc051127e02040a78049081e396444c92bd020e04549d587f50c5a18bc67f85ab1eda17bc7b48ea90eee458e6028808a2b7020489e893f1cca2954028814f00924504201929f263518c60408a550eee18c440485110a2e30346ea8e550ad23d5424f91291d6a031405c8e06a28313fc44c91411f261ddc8ad8b76a27b02040248dad227a107420a841b09fe458c25390170ad21e3c5bd8da1100e1f241435163a27a458c737516b9c623e4a8b1c049227a107420a841b0f1e450627f8e191f2544f689e8081124236b4028804912a2053c98a840f1aeb22646ba513d810224846d6811900a201242098419227a3a560ae8ab11b2a2c5c754916b1d2944f602484131e6f45ac14d46db92ca119a028c08100a2248436d8f37149a399279bc04900a2101c04089210812396420186db029e18ec613862d0c5e3cdc7b485910b2a164c7b68701001e20cc18c899310f13cde040804900a2101c2048e5909fe100c49086db1f2618ec0a78c270c5a18bc5748b791bba12a45bb8d9503da0adc5208b170cc214dc8b487b90b92408c67f860504ce0f6439d815510f2031405c883314da220c1d24c598e7e1d14682405181020144526804918b21b6c0a78e651b8a33142c98e4702ee4222344c7470e7a1812028c6890092316420d841500a23cdc2548287024a14743e4925716e62ddc5bd8e4d1b8229046d08e6f10062f243c3877b2282242417b83cca247242477c5089a27a183a79bc6890092316420a84ff083601443c78f370f92494279bc4ff1f262dec6d08eab8f1e200a702c0b7271531660408c59149a014408c86db029e39946e280e38b26038c7b44da38956368a62cc051023238a4024868900a21f0498a840f095204646f1815d1f1e4bbc6ee84fb09de2de4425d33d1d311eae2558fcc82d32a0493140e38eee378a028c6890db602046d680511cca29340408dad0db6053c62c80e31ed216442ca870122da003a071c049083612a420a80e30f7214da071c0810db6012407191690b92381467f866102d21822071c14f0db602046d68c590092038c67f85cd0f6a003c3898d831add038e0b48eaa80a302046d686db1cca29340408dad0db6053c07186751ed2338431785910b2a164c7b68701001e20cc3f7899310f2014467f40e381021b6c0a780e30fde1c042c887130aa319cc352860481c702046d686db029e212c0718bad18d217242e69169001e458c6b740e3829e1b6c0408dad10961a24024841f01c645a43d590890b92381467f86610c5a05143048605001e009439d8f37106621e418d84350aa227545254f3790a625fc21983d481c702046d686db01c61ae433087b50e261812425c62f0de2422479b46898092107442581190d11246678887411485244e179832e8d13212c024841d0832020452a86db029e39946e289131232164c33986391982002c00680af283601f463a8605216a1d1c39f91230d11212e0408a550db6502a040c0491096100c2048081236e1f1c8de84071cb212a496b88991ff6201c7af8c0c8103053c36d8049109646dc3e384071cb2100c04084a90a6e)) (q (ReplayFast.packedGroup 6 0x202c50188bb140e3f044c04bf1811a0594028804914a629645f88403081e13fc7724bf197e2023462d80510dbe053c07480491ed215e452c8a5302ca327c72c84ff27720a7264fc1190a3e29e262dc0510dbe053c07480490cea184452c8a53011a05945f88c5b0806103c08c851f121613fc1458fd90fb22dcc7268dc11d1a362c71383cd0d323bdc513803f08de0c14397910698b72fc402886df029e03a402486750c222964529808d02ca12a46058e5909fe0a2c08b85210fb23e4c5b98b7716f239346ca8ddd04e60a740aa822f03dd302e08c851f12160a2c92b87d916e639346e08e8d1b163cd409183cb0d32289c15085251dee025c39789b924452fc60288a5914a602340b28049227a014452c81650092294c046880b1cb203248c380c90a024e9a405c5011f262de46ee8b77148236545b98d8b1b8212a408c851f1216450460f81230522055405b80c31c0e1e665658bc903da49cc39681ca811b498c0b280e9011a302c64f8049081e13fc02886df0806202c62d8fd916f237745bb8d9516e637047268b751b0e147408a829d127e399425581ef07e207b44758155036a06dc1e580c5017208bc1c48e0704e62a2c5f887d10e121e62931c16501d202346058c9f0092103c02884031016316c28e811521ad429e3a78822a11b21dc1a64c5b85220a2c06484fd095615a45ba8b7716f2402c6ca8ea9148237749a681ef251234e40aa8185021604446868add1a2e2e04440858f0bda21944d84c0b81d202344058049081e100c0b280510dbe053c5298a590cea147c27f861118b6045480d8b7516e62ddc5bc908d1c9a36545208ddd21ae0a7468f8c0b03da34e40aa81b5018a02e41178d0d04e6345c3e88881251d316e02886df029e03a4024867519c23da43178f6d02ca02342018a530a3e253c2078ef305221b0468f81070ace2de46ee815501920a2a405c051029e463a046c08d1246202c02886df1cc929ee0288a7a90170594853808d1246012472c84a901d2014436f814f14a6296433a8f6919c2148427f8f930c5e15e45bb8c5b1b2a2c5c7548a411016226419a867923060af415d829d1efa066c0f689b10bda2ae40da898516fe171a853c08d124603a402886df029e3bcc0a486c10d7e18b43178f2b9eda3da23f3c03f08de3d8a046c165095203a4028814f0092107c3f3851d214e02348eb88991e5612da928d063075d3cae02881150dbe2dcc5bb8b791b822c5c6ee8333066a055417a801501b6023c928408da14e05943f3851d022a014436f814f01d2012420f86750c5e33847b484a9129e294c52c925718b62dcc5bb8b79113239346e08b171482377419983350cf2055417a801501b6023c04683cb04e624043e88f2aa14f03a48538c9f01d205940a78051214e475c44c87e7022a1b7c33a8611095214042b48b7516ee2de458b8a411bba0ccc0aa82f5016e030c703893f1fc719e48c18fe2a14f1f9c08a816500a21b7c0a780e9009219d4317861119c23da4254894f14a6296492b8b7516ee2de458b8a411bba316c44c9183066619e40aa82f5016e030c7038fe39fa6176a62dcf6d1f2e33c483a85d3008e334a3f3c0510fce0a2a5a2cb4516ed1f9e02886df01d2053c0248165083e19d41488ef31ed233843178f6d0fce475c41187150eba1c9c64f8899095214047c98b771b2a2c5c520927503da4a241999159066a2f2401f8c5a8fcf014477984a90dbe01244a78a5921b23c3c669800f16ee22647f140e982ca014402487a501d21f9c08b90a70806103c28e90d6a4a346f41e550a781d21f9c08b805102ca1e943d18049214e396406491849c67361c67e897b0492093410282030c6234344f989ef18fa38ca853c04902ca03a428e80510f461e943f391410a023e4c5bc8ddd16e637045ba8d87022e456c3bb86df02aa02dc0618e6511d637141e683cb106a2ce445793e88fcf03a402881650f4a1e8c28080490fce100c20781150a3a429a3f3d15b236e03a40288a770e4e05943d287a30a0201242548f9316ea2ddc67e8b1714821f9c72c80c911320cd433c9185057a043c8a751b780a246dc53b47e782ca01443d287a30a023e4c5bc8ddd16ee290458b8d9516e639342548a7701d2456c39381150a3a46dc44c833322b219e40aa82f5016e030c6868e0718be2b2c2ed820704e609b43e88e21039103a60b280510f4a1e8c28080490fce0a44255856916f237740748403081e04649e140e98092059402887a30f4a140414884ab0ad22de46ee925101d239623a4c749050549460b284a90fce01443d287a3237714047c747e7a2b624fc8ad87e700a21e94024840f080605943d185010eee1b7c80d8b751b0e23748dd91bd91d639928ddc50101924e123f3c05122b61b7c96e816500a21e943d185011f262ddc5208b171b2a12a453b915b0e4e46dc44c833322b20bd43f3829103da38848dd81ca8fcf059402887a50f4614047c98b77162e29dc8ad91b70952226419a82b9148219e48ac8b751b0e1c9c3bb8a8b108615344b0805114ee1f9c8db8b771d521b7c73285e510a616842bc86610bda16ac7399165828a45928dbc05119e2172402886df27ca39928adc0511035450620f9290a27b100c20780c926213fee0aa8335016e030c4218b38901701440248e590192202a62dc2d502db072c5668b0682cb) (q (ReplayFast.packedGroup 6 0xdb444a828f133220b41498297062e3a1c64f921e862f0bc418b8315016a3c2264fc8eb125e1f1c8f649998a820fe473a802904fe20cc4cc8e8705e20b9478480b505260a3c44a8315895a327c19942e586da0dac17282e7086e0c5400749999cea20cc1b6836b005209fc1fc854111d60f7c7eb84371f823c2415c82e7109e003c0ea89991e2a0a244ff8a3f1f65266644a8a51129231246c68ff7091626641444ff7891a0cd27ebc8eb10660b947848fc1816a329e44a81ab052500a613f83f90a8200a4653836d001e303c96c499993321d047d9c2290505329e01483f90a820fac8ba8e4519ae0c2c0078547106622d47ed8ca68a8f0b6c1d4402987f20b641d4854105b23ccc0108fb31c8a3d6c014836b1cea0f7c21b883312ee151a7d9c3f920ba0faa799c3f91e1109fe0a1813d001e09fc7994f5b99ae0fe41a54f3385b20fe478483a900420f7482e4ee991263ee276bd1f91f7109fe09b8149020e150476b889511d623e4528828f02ba12b413f8ab127623b9a76bd1b1112a25222a3d36b095e151a763c9310fd238867eb93548f6f12ac3db8c9f066a057c6ee8b9b188e38845bc85689c430e344a54c9f96362e6c0af4adb8fd230923dbc7b716362c5c5cd8b7702aa045456d891d8a4212da3dbc4ab066a1edc15f82bd022a147420f81551a362ab447590c28f6f12ac56d8f0d25b91eb60db81b51e3914963de87c3179508b602487770a4a08b453287b71012303472a8cb71cb224744918ca91d9e1eb48be87010e4e388416d8bad193d38864048c0d010e37542558de3096e07bc0f687ab022611147704cb78092033489447b7845a299429287770f6e396465b87ad22fa31d4380891f12b2183c9688ca90b36003a680ce591f6532de02480cb123a248c3e384b0993f0ea44cec3df0695247672c89588f6f01243bb87b70f8e42b23dbc92300921ddc4ac84030f6e1eb438085c9133a42b23dbc4a909fa3f32116c5250092101c52d8d010f6e08247d9840712b2247411690b48f6f012452d87b705351b7e09e916e8a4b1ddc2928ed700921ddc28f8c0b0dbe3864630c4b70ace103c0fd848d2555302e2558e1a8dbf1ddc85882850a3e13f4735452580921ddc52d87b70dbe0a2448581190f8e14bc4028c0d180e300457e8bbd1b1637ec1398e790d2e149451387310082184c30b898524451b7e36f87771012303472a804917e32564854841296972c646354a7b9a522e242c6865a947325945e5493f9a2e2e242c646df8092296c3db877711d6179441a86df0f9604542978805181a300457e8e551b1609cc5128a270a4a26dc4dc898517d22b7c10c87998176055a36fc7b705110e162e680670c190b3e2bc860e84131c4c3ad414f892e0bcc4c48b3e81d3129c19a408d8a1203242978155196e2e6c1aa8b4a80a3030c899404980a21b7c0a78049011a107420a8409083612a4074889904123da42bc8ced1a8e147427e82cf0abd0826024808d083603a444c841d0952102420a80510eee1e8c3d28a77249a1c9c1c287991f260a9c5ba8b7316ee33f46ca8b1714823cbc93a833322b2388480f82f518ae31845408b3d169e4fbc1048511137e2d223ccc8990952147c485856116ea2ddc6c38a4111ba19e451c4385870a24fc02887a50092023420e8a77054e03a420d87270f4610549268777113212a4204851f0ac22dd45b98b771b0e362c6ca8b1714822374763833322b226c494c8a1705ea0bdc9e692cb0f3128e6751880b8fb233b21c2c049011a10240288a5914a6107420a84ff083612a428f85610dbe053c8ad8f690af22ddc75480e902cb22642f840e9811a01446a38049011a107402886df01d2059420a84fd083612a4204814f0cea3da43088ced0a3a157c5b98e8d243a03a40b28a7b00920234204812512163cca0b2c0e90092023420e8409082a01443bb87a30f4a4934676923916ea2dcc67e8d871b8223740b240bd817a080c1244165a36e0124204805119da049420e851d082a49343d2877708361b7c153901f237a2ada074c049011a1074204805114a6147c20d84a9082a296427f856116e63a344a786df029e456c33a8f690c221654074890b02ee33b440f860d0fb204942d5869881d3477c83a408d80a21b7c024816501d202345f88a391016100c2078119070a302c145829d0a3a12ac71c84ff1cca281c4268dc4870b0124405840f080628e40288165011a0a74485851f023212ac7ad8f3d070a395a405ca391016014436f808d01d2053c44c8f690af20a2c08b8ee8947302340288165009228e4201840f023203240ad8ddd16f2316e27e92391fed28e6046880b00a21b7c074814f0092226451c8e591ed204642bc8ee8947301240b2808d00a21b7c5f88a39083e2b6a51cc4a926ba327c72c480b8092059404680510dbe2fc44058403081e28e4074828b053a316c255851d0232242c3ec856716e639346e08d8b1c4e09cc77f83cd07960a8477b81b5036e0d5c3b98ee5860a08645718b1094732fc407480510dbe053c51c92491ed128e6024880b081e03240b284fd1472023262dd21d1815202e40580510dbe2fc49768c0b80a21b7c074814f1ed1202e02886df02ca2fc404680e9029e01247b486750c22316c28f880b096e0a2c6058b730fb2280c6c589b50541316e0a780510dbe37ba405c5930b22) (ReplayFast.packedGroup 6 0x229c4d68d3912ca4e749cf92ec97bb26dc4648bdca70b4d2441589b717bb185447f8bdca6ff24047a152f787de27c497b89f2a6fb23ac485937ca6f322647db4b538406081c6868e071a2e15f42f385ad1a9e176c4b48b52a6e7295420e8957054a371441a93790dae248409288eb083a29547db8a31105201249b98c0d180e30140438bbd1d76450c34a8d590c2e18543c2857b10562a040c48b531ed607ba9bcc41d24614cb638789b2946310743e587c924e629549be482990520a92482c78d100520a64148825083a01249bc8a5b14aa1e2c3e589851006300c6038c01180a33f45de8d8b14824dfc482932d144e287c4418881220614b429389b900f21ba434b810704ca09840be8b5b016a28c414f537f9b1626147d488eb2742248a9bec6d71a354de69bc80490f1610749be8fb71012301c75d92311f3e1b5a9bed37d00921e2c3e58803180230145209355265b362c4c287cb120a3abc50f852d0a4e26e454985b926594df64408fb6a6f310749aa87c926f224144c28807180230146c58a4126fa3aba9bcc41d26aa1f247db937f14061ddc9bc537f883a4d547db85af1452220c7f487c91cce255c3748921024a2e629beca1f0a1e26d42bb89ff091a25844d653799002301c75d8f9e9453273425785771452255a9b9c8010f1a0a7a7bacf75100d4d5636b8e66a69726d44ff534991b62324415532d83722d6a8a1cbbd22854c6e2788248a6170924985824ca28716c409091428f3304243cc5315822a0572989c52716854c46220843b13e54c2e21f83a6a5eb0f34706ce0d12914bb62d692e7930e2d6a970c79711aa252c32b92dd976a311a96bc5210a3e04da727c26d1c9e35b2968c7c1100d43b606f90eca5971f1c6ebcdd71009239e1aa88e6a57b135404b8d08a56720246958652a53f14740928272a5331f1440352958116342a948c2470aca2bbc5bd4cfb99f62012939c7cb0f9236b2932c861066a0cc423180430b8e23f418352638ec21c1437e524d916218ac9138368a4930124084810f1a1a482e063815ea36f224c65d51878212381a8b7cdd51fb1456e46c8946a2831484537513d933610247435107948624644cf50f1820e032c861cbb9129542d669683ff0aed42c647d88f902910c5e2fe8674805300a414b41a79312289a014c1a7080a0ffc0148317051d417609e800e862f225497084ad02be0c5489492c7062e2ac4396876108de00fc7b18d95207b1c240f7500391a63fde445894a9f8323b446389469e8f1e244044f1d91da231c4a2499988de00fc7a3474983da3c1c237803f1e3911763968f6284ef1d043a441a784ee0a4c014828901920a3c2a08297034e022409e845d1f92057c5588ddd1b2a301c403880920421ee43e1878d050618bc0d9899900024dfa4cccddd180e20243c49021100e1f0c2ed8b870f1a2e6c6238ab11d5236540f684ad1332224c90692b3129526666ee8c0710121e343629295133224a2653cbe71551117609e8541052e29442bb8ed1091a150414181b3062d069e13b829300520a240648541052e069c21a845d09ca329c7e08fc914a235fc788886d07c63f5e3a4899e9f8300a414480c91da31ee49634d1990f63462653c1a708ba13942a08ca7126229443fa8f10994f05240d3845d06f210d41478541052e09dc149802905120324653880710121ee43c68789050614940d98ed11daf12b418b4ed19dae481c47588ed11e643c47688d169daf2eb436285d30e7a07743ad80570b221822653c29300520a244fac0c920fd19ae2e6800e88bb069c21a8541052e09dc14980290512032414784e908ba27344e7866b22ea482c47583eb1252481c18589f5001e25242cd8c471b42329a4fac89311d6335c1858833001e166c1708ca7180e36cc4a388d910a61b144fa9372994f201c40487b90f1a0a0c362868903b926666ee8c0710121ddc3c687e78d8a4dca335c107207a05220d3c29300520a2406481a708ba12bc33588931dd22eb41a78e45061610dc16e800e8cd71504149829700520a2406481a708ba12bc2bb8a510cd639141858437001e0b7476b814922ea23ac0d5466b87d60fb408388eb1a3911761478541194e2254475831505e20fb20d3c02906fa20bc45e81a70ae6280c4ff845507031c744c041a78a820a5c149802905120324147857714a2069c2568895258e44a418b83150f7a1f0c3c487e6834f15042bb8a5100520df445f88b9105e0a5c13b828f034e10dc7228380834f4b64007843105ba3b5c0a481a725f60a0c361874703b9069e4bc81a708b909de14482770cd626648ba80ad04513b5e3e388f91dad26662a082970cd609dc1498029051203244758ca7240e12bc2bb8a5113322eb40af9129015a37743c683eb180e391440384370f8e400c4944999869e0d447228871086e0b7c22c8833116a3f02335c27704020a4c01482890192150414b843309c6088c27383eb22ea23ac438866b240e329c5d6830b001e26647e0ca05193f1ddc894499986a20b84019892913021bfc38b85e10c1519ae475829300520a2406482970ae62664185833f0672003c9038a030eee20246018c0719fa36cc122894702fe23647238595211219ac01a499991d60a240648ca6862f057c0f6827f9b2a2ac2014c27f07f20c5c8ba88eb00523f041d64317805209fc1fc854106d6))))) (q (q (q (ReplayFast.packedGroup 6 0x435688887548f33061c0cb8799215f29545e14fa9880e012405a80cd24291e663e5804904961e2c7504197830e12c412580491f5242bc52d8a5512fa303472a81570f32031c14d8c0d15fa021c6018d87095a065c0f781b5045e343413993130316259c2228f591f1942be857824b030e101c258829b1f52012473389570d9e23ac4908755095a30346038e55010e2bf45de81570f3207b40f78e79018e06d411786131a1a09cc7c6818b262542be0c384070496012473389570dde248a7d4c4070f9643520c3c24b0092061c06693b11bc52b0e606885b9caa4c520c3c24b00922b0c0c386f90f0a3ea42bd8157155e2ac46ee8d291d52301c329865b0bd217c440088a3106e216c3e48d1717522e548b0862a9f53012456181870f0a092c857939f14aa3ea2561d39f0f8a2b0c400911104952b0e3938a55049601243bb878b272a281c0ad8ab10e0236544bc821507e2123425684190aed061e5619395049601240ab8aaf155a2ac46ee900b1c9a37046ca8c071bce20043bc93b10bb61bf458781871d32148c1aa827304ea0f2c1e284cb041a06d4431830507260af47034187894a07bc222818708920e4c1ab8f8c95874e549cf8a550962092c3df87c924e6176c37e8ac30832255a5a3c1b70a5212645a34ac395862e4c52a93151562365458b8ea9279a12b40f781ed217a06d471a8828a79b295425081ef08920cd444c8828a1bf125486f53c386660cb441e82bb1d99387e04b84d51c3d4ec620980548fbf23ac48587dea73f377c83e824aa72b12c414d538d8d9e4aaa9b9c78d22254c4e2969312a30f043c8c353339246329636789589463101c65244b194621f2c12584b100914c6e37b857b1c6949360b28eb9100912c6065878d096149062bf85f0a47b0db41d441b188ae06c21b9c37309d147f604d924ca287171c2be85eaa24308141364e2b8f922012671c7bf10092d4e102931a946328c4125804901961e345a99121228610642038ce3155e2ac46ee8cfd162e3aa460388011c561efc44c81650af638048fe514394aa450c6d68956a3fb15ec065833506663d9c17a8f250489450e890824b00921bbc918512194aa092c02480cb0f1a450c73386cf0f9244828a1ca5504960124065878d19c6377460388011f531f244144b5394aa28c4125804901961e345a988010f7e1f143e491430832338c5578ab119fa3aa441480490196128c24b81650af615fc37e8fa91d320814122514380921e345a9880121ab49cc9994fa9887e3a3a5a9c24b0092032c6068e5516a6338e83e840696a7303472a824b0092032c83e848d14aa47f2518c2af049524f6122890584be079a414cdad0fbf1b3c73247b39cea0c32125ca3126e60a7c91e87df14b6092c4c4852d144626d4671424b809210749b9829f0fbe296c9c68fa9054a28c44828c0d010e49049448c051482301c6018d2919fa48f43c68829127a338c4da824b12c2281c3d9870321aa2d4c36b8d1b11d6248c2978a2496a729048c18ebb1a5201248a18cad11be233478c8b5317a63d3286ac9a112ae23ac50f424b809226b44d98987111a399c4ab86d711d6450c6568a25119a149c4158e991502060c28182030495338e02489ff14061c743d9493d94b6107467189ff070225841d48f091366037c0758899001e399c4ab8bfb1b7e1b5c45c90d51279338e9be8a5b083a338c1d6538d816a035478483ad07024df627288bd13ad0e064ff8a0308b2213c1c052418fbe296c20e8fb69f530a9424687df14b610747d4850f0aed3ea625284ad09320124518829f120a303457e87df14b63ea40f1818104e209d41d3811f02421b5c8bc4fa9893212945189373053e01243c6923d0fbe24146018cfd181a2bf47d4842f16c22d0c0438a5b2482079c10384a509322414601878d037206d41d38bcb0b0a1c444b089a313fe26d45115241848e091406a850a9f53123452d841d098a0814293827103c6091c12284f1099a02d42bb8a251e120eb49be8e750a751f7e5189373053e48f4024878d10521f7c4828c03181a301467e8afd151e29041528499094a3ea49a48e99040a149c27a824703c609c27d4c0491b0e126492084a5095a123420e92f709ea3a649ca938d13d6258c4d1882b143e23ac47f8fa8a71b13d44dc89b713ba4e3441553958dd201e44ac92ab069e0d4447582f105b632a4297812507994e36446857d20aa061474f524191c2142497b523d80921e34505d23d19291f7e518882926e60a7c20e87df00921e344828c03181a30146c38afd1482282c41a83ef12c6236c28389ad136627ac4ac8987131220ec50792411952179474f8125046209ca505cd8719fa012450593b1271a26b44c4895911d628947a189bb1d32141c0c892f7049a193474f538d92ca3cdc7a14a0b9b0e01249a4882b136e27ac4b28a0b0dfa261c50f8f3791d62562505c6191e6d1f7e024878d0dd21b5c4048c03180e30046028d871b16290469c87df269220ac9c289b70c2a23fc9f584c9143e27ac79b898713122a223efcd391b16361c9d8939f0fbe282c5118989272a3a6427a89ee941726ec505938c8fbf141c4b387dea76314b42938e990a0e259c4f793a9941e26b29cfca25144e3d0c4dd89890af63a640c88e9ea72b26844b189651416261c6c588ff1e324f7c778821117994e366c58a23144e) (ReplayFast.packedGroup 6 0x17942cd8da91b5a14bc47582a30956159c5b98b7716f237045208ddd07960d4c9848ea305ce0eba751c8eb079a0f2c2cd883500222adc1ac82e1220a26cc4b08852875733b4367800b012617942cd8da907560a2a6d4c91f0eb2183a1d5c1710b920eac3804c39812617942cd800b00922eb41708c3902023a8a61cc40f271a214c22a897e921f214c01a897703591ede4c389ac8757012406580930bca166c41a81710d62248c6d688eb0b92004400586cf0e061d4c3078297175a01b425384fd0a3e157c5ba8b73201634a46c38dc1156e04440858add17ce2e045d2858d075629646af8822875713f43cb88e1269a196494d862a812705c42e4801100161b3c024822d19e2507c38085990c1e01c45d6802300da23840498ef3052e129c27f828b0756206c73243ab80921e5c4118725283625846d4409380921b3c307806d019a1c0ca1384a709fe024c5298569230a2dd45bb9187021e33f46c38d9507e2453c2ed87a107563d62049c6cf284e13fc2538049019a23843818d1b083e50a43dc87e90a42157c5ba8b7316f2402c6c58ddd07320e740aa8093057e043c6868c390f6e3d0c44188ab121d50a641182ad0f41509e52f8e64a84b35e44f85423843616345c28adea83f33c436781710b92360c959c91b0c1d06ee5e488e11e0a4d341cc90b9251e0d5c441882b037607b2751c03510a6116c4bf41718d9e50440b88cf0845b296473241cd8a3e032c280818502aa3a8c088810b039905c63679411001601241168dad124617942cd860900e22eb46c1802504f605c4959810702ba2ac46ee8a4116f2214c4b084ad1bc638a44d6941d1436159a959c0490016178a13dc1870a3a14120b8c73702e21c02116c6cf282208b46c1827b0c12507c360422d8d9e4acca0880110016012411686c10d7a1cdc31b8c750e0222ec10490b30e2e2eb45f8878b14094ace01880230c1109ee367813912b239942b6841a845b1b3ca118011001609ec3048071175a504c732804917e21e2c3c6822d149909ee367942328421ae4308804904f650442bc859b0b3220cc45d89591cca31d4380873b256650941168a55149a292c3c5850f181508b611693a2a84b002c004814b0ada100aa11c021005a1822a10c1070f7238a2a0fc73712371664380427b8d9e50440248831123609ec30485991fbe1c02959c78d01964aca13dc6cf2822002c0388bad1b06008c010827b19e1506e7878a5884f7246c024941328361ddc3c693a304ae09ec360541d8f1a0a22a0dc91b00222fc60248809181a39546848bf0a82f104c4ac4d09901230346ea80871caa129c0f781ed0ace15a46f1815f088a11ac263803901763422a09c2b5030d504630680270c09503e5268828a81707b4133815ca7eb4ec40c353e98ada20a29f2c4a70acd4f7e27e8564a7a310547f35065909e41929e6c49b09f2158a9d8ce31096d14162828186a73f1e14402539582362a025f0cbe118ad493607783ac991b3e7c64652158d1e1a5401e85c4a2e325cc5e58845107e184c328513d8b9a42ce304860d0e2a1d6c39b85e28adb061c2b68a4d173b1484282c505096d15b60c384b10ada13fc5ce87c90dae49cc859507784d207b25cec4b1030e15b483b91710df212c40c3856d0a0213bc27d8a6500921e2c2548803181a021c6c68dd524ae12dc490850f0a322d0c14681ef0336004400c8b9d227945c60c3856d09de13ec53280490f1612a48b88803181a30140438dd5148212dc28c83f1151226cc4d6888324b145c6258818720ee15b60248187095215b42b45161840a2f2c63e89c8a23b012451289f111d62384859c41512b142be5a193891a1a034c1ce50778a0239ba258c187095212c452687998a42159c282cb7b1b421d52258c18709520124258850504d6159c2b6cb7b1b4243f2282c049266e303487e44f389f62d0a258c0490f16061c4028c0d1caa375425b8f930a32144c27d8eb52416092e8c38ea0832f02ec68641878496061c08a8117080e248c652824b030e04542588d2d0f96143c2828109021e01243cc878b12fa30046c58197223a49342be857f0ada34344db8b1109e605845114fa9957e42f23ccc24b030e045408b8923080e41da258c24b030e045408b8923080e41dc1258187022a101c08b8923009212c446488db194a255c2b6c505049601243c581870212043c52a87cb100a301c6008c051d76362c5208899249a17bc824857b0afe343468b931310c23d0a258c24b030e045408b8923080e041c74382f10a0a0124258819714aa3294279c78b0f9620146028a41181a3634084810f113249342be857f1a1a2c1c82482d5066112c61258187022a101c08b8923020e0c341a985050212043c2588049019a0a6c0af8aaf1562402c6ca90df072e0e6427993888a0b092c0c38115022e248c2038109021e12c40248fa9215e1f2c0cb8a5b0f1625f46018c011a52361c6c589590d9e15b48f490b311c2196c3cc857f0a5a149c6868b430a0a43aa859c40701ea48522b6c117022a248c20389590d9e296c8578fa90092143c2b6906f0f32238490a82d701ea0c2c1a447999f3a0424087865b0cae15ec2bf8f431a1a22a468b90b3130a45c20cbc1870496045408b8923080e255a0c3c187080e065c3cc8a5b16e2458469689211fa228a48835161830e065c258824b1f52)) (q (ReplayFast.packedGroup 6 0x329428f84b716e62ddc6e088eb0952147c367807d1cce00840248d95162e07348ef84b10ada12dc1438b7b0f1a36840498089001e2a1489e44b18042179441a86cf00fa399c47584a90a3e012452c8d470a0235b43cb8b7519fa361c282808901be33b425883f105e62a2c4648b3901a244ca282c00f150a333a0e6c6cf00fa399c28f850514b212dc5bc8ddd16ea33f402485e5106a23ac48d84a905161e5c0658501049a07340f6450580aa30e2258c3c7065a0d4c8434093900640840f781ed0f86353c17a8039079901f62098093082a01246d6807d0d9e12c4065815f1bba2de48a88e64896336b420a86cf053a0a142588e648127104c03e80490a3e024c282827d850a147c3c68c3882e305c402442598d9e17249fe827c812701f414e84150d9e01f414881150826147c02480cb1eba318203ec413082a00843678049094e024c12c8dad0bca245428f807d129e032c2b3891b16f23bcc6ee8155020e39cc678860d275a18da4a7c28b1237147c487c4a70ace1ede5bc8ddd262901f62e6807d04f91d5e4c3872d144d09f66788cc90c1d09660498413094e105401086cf0092399452c8a530a3e159c5bc8ddd04fa1d5c2e685c9001e01f467887010c1e1c8438d859710660dd431988c1277609640aa84e7016a032c12b4757882a024c3678cf10c1a18149d6806d23821c043f186c084fb1b3c024882d0b9633c40b8c60d00da2aca049c093082a012420984a70d9e05c413e80c7225109f620a86cf17e105c620a804908261e2c3c287791cca293428f85671e7a2ddc5bc8b7b018e2b92049c4150092104c2538dad129e147c2b38f3d16ee2de406380bb148237740ae81111c0e34243bb878b0f0a1de450385db12c21eda010c6cf009200440b885cb0042243c65b878d1a02024c13e8757082a104c06584a717e23cf428f8dac8eaf243c3678049004232dc3c68f4b016a44a4075427d801600245d6840f05b246b2049c6cf02e2172c4878d010016002448f8e490126103c8d640938016247c3678093005a183c3ab8e49121e340448d941722ee104c2f2891510a625fc219827c9237243c0108cb700921e343678809181a37546808c39095215a42809104812705c42e4891b012545467ca8a4c812732dc024890f0d9e3d2c20a80cb0042104c2078e591c92002c48f878d0126140461c91058a3e503a724c00b123e1b3c0198e48996f243c010800b00121b3c07a8f4b081e32dc48f819d1eb21794732856d05093d662cd82e7006932de48786cf001203d47a5840f1cb200847ac882904f632da7acc90f0d9e002407a8f4b081e00842b68cb69e9747944ac4cb78512243c7a584a70d9e0a1c0108049001203d40088cb70eee1e2c3c287791eb239648828e65149a147c2b38f3d16ee2de45bd8ae5817636546ee8da103da0574403872d15c9441672c800b0bca253c173925114053d664ac805512453d2e2079056996f0a2401086cf050e243c0088bf11b5a3a744914bf192b22fc42074cb5894e15a2572c1111a15243e01081710b92002c0dd890f050e2b9465a8071175a0a2402480cd0e021c0c85c940e996b1b3c0b885c925661b3c0b8890f03760a1c0108049019a2b942e48285051217d465b8785196a29342558f5912b242e47a58402a17312ac9638ed7274e3cf4292846b1f7313dc8a84f599e96248a65ace671cca248c2f2841f05c232d44294ea38956159a74ec51f181530e670c84b6876f0edc2b24ae5809206ec48780210f160a145728288921f06ec010817100160024367818718721f2c29093f5175a3a7406e841b121e05f274ec021030e30e429087cb27ea1b3c02480cd22a632ae491808c987305c42e4800b0d9e30e448f891b1c9130e60108187009220a4526878b15cb13fc3d543298a3a4fb2022c1b505ea047c02241bb804230e40dd82b1030d06ee36781bb1b5a32ac73241bb8d9e0ca46c181710b92246c307802118723a8c14984fd00920354008875b09561c0c7338409083615a45728b7516ee23848058d871b2a290474e81ba9d471b3c194829302e2172461c80210e021c0c0248a6515ca248c204895895cb12ac27e80d50f1a406c5ba8b7716f633f48058a411b42092412688032042060c3e185250dfa31445728da911be23344b98f41135936a694390b7043532ae0108c39065205c42e480110d9e29546d68a4d0956495438086110092238427e80d50f1a1c0c4ac84090ad22dd45bd8cfd201634a46c38da1049242e4943865907de200c3b6942298730ca472883291872106c204802104f64fa261cc0210d9e0ca46c1817100163944487817d005a00ac30781fd1f7215b468d8dad04f6248a487c6b512b10eae5ba82b925e10ca602480210f1a03548944093806a05fc655408d88062562010c1710b92002c3678049012636b449185e5106a166c6d483ab0a5e507c08a8ea30042183c3a98f590202243c3cb8c3906521f5c046490f94b2357c487884f140d3d66751941f07561b3c00580930bca166c6d48f59055a45da7acc0930bca0b9c2cd88530d9e248c48a8835001636a41d58dad0a5e507c75180210c1e1d4c02480cb022a25fc61c8433095a0dfc1d48155082637745bc8f0e80430124065811511d600440058bad004a00840aa8aad1b822adc78482ad08253a8e04989230756507c08a86cf0016) (ReplayFast.packedGroup 6 0x505c9f6804906e20aa40db91e1022a14a477a9314a3c30fe41b58f09086e0ae416b8897092a0cd46e781e486e30dc41a99423086e0dac26e81150a524784784941f08154786294835300920ae41cf9429091a50bc25d82f3112a0f148f0832ea85f14a40db826d15ee36540f254298a5215dc52b82a911f606dc1e5938104d9508e024908728460fe478482b905c6115c228800f28520aa424a81e515ae2c64a16c895066950a60db8759285150ae52b8576a85306cc0db806503fd508e1a981150a52507a1b8c35306da0dc408a8529086e421ca0fc2f3078a2cdc57d826d036e0aa2a0bc7a314ba281c50184e5086e11644bc89771e120fe4831800b016219d433b85a70db14fd622f93ed0f46297481a904b940e280c0719063001602c433a86770db2213482540e394ba1e8c5018a07075a0ebc2058325001600cc33b8f691176038a81ac3f9206a0eb29f6c4f50a0e2d0a81ace7506da0fe43d18a5d1e12281c5b88325006619dc7b480e38c721b1a03ac0c3019202dc06580b500ea4fb407183f726da4cfc7e783ad086e00dc22f8d0d19f6303c82d4cfb89da13e45a140e3a7da08d412080e3206a33ec79a53ed81c64fb408a90350a3a15945b98b7b1c9a36841398237100940d608a80cb0092032481a807501c602d42058fcf075a0d4c9fa821514a20abc25d8576a7eb23ec29783cb166e2bec6d093f504e54fb606580c900ea02d41fb93ed0566485a9fac23723a14fb606580b5019201d4159905b87ee3f3c988905b208225568378954a7d3221c4a5503581c61e3c4028c0d1caa4c5481a53d38ce6164c49250358196038c3c78805181a375472a807501924f4c2808d6d010a15a4287848d206a3974498503587ee4c4481a53d3819601d406480b527a60abc1fb8fcf262241bc1f6836d00de416a9e9c0750192032c05a93d2a7af123425784bb098a44b29e9c3f7242f485c9c6d36d095d485e1fb8fcf20de4c4490b83aca717230c9e951558b7a455290bc3f707c60db49c582d9242e003a9c5c3f706914c461fb830b267d30be1fb8c2ea48b09cc235826ea487227c9214ea598f63ad4220931113de227c4e44e8587ba358a125c3f71f9d01d607180cb0092030c06480b7248a01d43c7938d100a30346038e551b1a36cc1258743262a4e2c56e8a8115fe3a1447688f310553a1602487431a5a0fe40ae81071d0e0bc444a8c2186660cc421e82d48e87222c467894a84971e3c4028c0d1baa14046b685690a32144c24d824b1d6901d606580c9248a012407180c3016e02d483893d7184223ec7528b9d2392012444a83f926da3c2482282b900ea201c2568e8480eb01d43a14ea5a0e223cc47688951c52043c54093c68e871bfc3628751123e172430391850b2a06c43a14c21a7ae032c9228049016a308475286c5239217243f791510d714f5e07181171c513a9606580e30186032405b8ea5021e38a2752c049112e47b456e8be7185630d44038c0d180e39546d993151296227c75288e8a78f20ac9ddc807180e36cc75d92eb1295457e35e831d22bd4e363c7880523ba301c43f888b1b66251c461882b15024e2e0878ea0a48b032c02480e311d641c28b1c8a506cd038e06580490186032405b80b50f921f143e5916311d6253c4928115106a4e2c0718897248a05740ca8aad1562370458b83cd06620ccc2308523087a0b545828eb481c71b14071538b8f921f2c492938b0d8a4dee2c986730c5e4dea9c5c049129e23ac3e28893129231246238e551b423d549c5531982ba2ac45cd8b17188e0cc4199894b087a210c16a52af88d20c128b1c0b50196032457480c3016e458c957419590d2010c0ca51638f961f143df804911264c643c491631012378c9068c07180a461c3858db31482317476253198092176c8c3815d15623aa4520920d0092224c2ed8bcb170e381c62f858f0b6e4c264228466a55f02d406580c901862ba43e287bf00924abc3c491632567224c2f752af8bb62e1c8c39318a2c73aa48b15251887e15a2922c897262a479655891539d5217ba574c7c90f721b14378862f0c5a454c57451858d8a1b04303814719a5454e3e487b90de218b431787cb0092454c6108c68a2a71f244fdc5cd0b92172c7b6800f0e0220cc34d82e713f51bc636286b90b9a172433986750b2a1bc400751518d8a4416317862d15d1421e2058fcea10b07241365071912a47b2829c24d0492081c10182050bb606440c78eb5167214a41e6493d830a24f2816c8f90fb21a5a7a5c8fd079a25241788893278d3a3e20783b09c93248472c8d1a9b5f1c3400d8e8e9a13092413682430f263d840008e8e999f1f540e44cc9918e23bc4a24a1191a6284265bc5af255d318607686dd20a52fc625681ef1b5e201a0bdc17302f63da2572c72b10be3c5a559c5ef1509253e3e587c9126118ce35f86c10c6619aa48dc6c1122b096497d4715801a173483845058732130c2b444b18f16238432d42e985d2214a12cc60d0e2a1822049c6cf00fa4914367807d1cce01240498a5f22ee15b43c582932252073606582888127024c01086cf039a1d6413e8259054d09f6007891f20590966367807d039a329428f809318c22de46ee8259016a4f5a12cc7590d9e179412c860510a2165c6b18701016202a484241cd8d9e01f47338093009215b413e409380fa))) (q (q (ReplayFast.packedGroup 6 0x10dca1d8f1093b31b646bf89d914ee37ba4ecd43b13b10ece024943f076622e41d6543f9dce3c44a1c8a77132e10dca1dc4e5075950e636c8deea82f012447588fd0fd231a42e48a77231d4d860658049016a032403a80e3008a0aa405b80c3282e012408a840b26c2251aa18c6d9231e3e5ca18543585e20d3aa0bc88710f6505a890c0b5019602dc06480c300ea038c024852f11f650d446788c310f62fa44158b1f1502448415453998fae06e4513939904e950d6065804911f614bc03a8115018602dca1a86f70df6261c3eb8a27192e2bf413a8295055150d60658049110e21ec47d852f016a032403a80e3016e030c11a943515b22beca1d943924e2321ca1ecdb3128d50ee065852f016a032403a80e3016e030c11a81151922361c1fe93f5055150e6024888710f63e647a18a210fa226947c682a8a86b325464492711f3227b44d08a20a7eb1e0c11b8795052a09b21fed27107f92056065804900ea295c47d852f016a02dc06480c301c601144d1811527ea0d4c1e58b371736397436c918f1f2e29dc40a85c90c0a18343308bad01521b929fac0cb00ea02d406480e3008a4fd2764cec90ce618b4419541791862fa44158b1f1502448608a81b502ba395c55683671c9a44829b0d361189146d66248afd010e30fc6c3927125360a5413691b5045e12640f251b598922bf461f8d8704da09d411b87d71515268e02489a314ae224c8a9c8fb2369412e42d8c4893470454071904b134605745588b9b1d52311c0248893241a25244a585ef0af223ac47d88cf0b5619cc90190e90c5e343401b814a9347012447e840b1345412e024840b0d8e23f44d1c2a927ea0d4c4d14ffb85b20d1a4eac8c3128d26f64498ec2934704540ae8e571562143c2918d950aee123489640e38f46297482580e2808b032c024823500ea030c06480b7112a268c4de82a9008a3fec4ea50fb836a431e0c181e49ff7252498a874311ee2ac458b8ef493ab012444a82a9095a0fe46968ffb15622c5c19982f113aa25243a188eb11ea20ac87d8e8715020db401b814c93ab12b419982f113a93fee69683f914ae397436387e912623b9c61b89d5090e21d419049d587f234b44988a5713a930862ca8670808b12b452b8c491caa363472e833305e201141fc8d2d126227566ae90fb12b639d44ea4045895a312404383f11caa39746c68333032a0cd461f8d87188e3cbc08a804505ee2ce47fd82c512c61e0c4f949bd80ea26f425682a8937b032c02488c3112a26f473e8c86937b032c02488c3046a30843c189bd13e1308611a80cb0092230c44a8c2112ce27b44538943188229048244fe398be2642610c0cb0092230c41380751346225406180c918423f8c4a18c49010e3634a1a82a89fc7295c024889511d623bc47887e9055234b477383f113062b6463689b0984308d40658049118649c44138075112a030c06480b71796176c5838e0705aa0cd458d8b1715b231044a182a9248606d48a949a38196012444a82350186032405b8c21187e312461e8d8715fa36346c58fe3104e230c4db88ed24e24a6c4f68967277a268c86353bd943e28843eb9416a18f0ccc19a82d515fe4ef456e8dcb0a4e043c01f90c6a86b12b4a1a8335160a0b527f1cc21188229046248e55187e30f406582350186032405b8fe2a83f2f9c5408ba5283e1bf27f1c0491cba22540ae9315021e461c5f38d0d163e2e941b286271fc6125c25183a716864c4c4dd8b48a86b12b47979434a86f33c4a19519b8d8e172453b919aa8671b643064c218196012444a8c212857230c47689429843032c0249219112a030c05b8c2117ce2a046868e07174a189ca1584ad1e5e50cc41588f3130a250ca1b91831356176c4ed89670fa23f4c9898c91144950de6328c6f1fa6021ca1ac3f10bb550ce0658743009150be58b8a41066605844d5542b80ea0aa2610c0cb016e03240618075016a3082038c59500e2181aa0fc6271fa5505e5e59312a3330b54584882aa2a708f40f250758d8e050483a4c21821e00dc024889522a6486436387431292057447588f311f62abc558882b1a2e41d489d8d95162e2c245d48b890282334461086270b16247c3bb803f1fa64664256931987e22f2a8a9c0490e86252447988ed10562c24540810f02ba4c64558804322a505e647c81791cb944361fc836b1ac53bd65c68b3915fe30821b8c8c31d8108d603a80cb0186032405a823504760dc408782a9036a50ac88683f91dea34b452b8577091a07946f28ad69deb443407184f50a0e01240da810f112a12b477a81e51c223ad456b8ad115fe36cc58c8e4d283e09b41378a1d128540d644a8a891355038e81a941701c5443617a81b5285e443456b84ad03c9443658c910ca85f2254024542b86e2032c0648075046a0aa40da810f006e08ec205942f28560572a18c7a314ee1e742e4897f18d24004492542b955a2ac47268d9504da0794287852f091a50aaa17c40b267d50a60ae94239762252aa0fc8cf1186308417e8ef89deb070417c84970a5a262423a8b3595f609b21b8c075055202dc0618d0d016a032c064807506e2038c9f684f517ce2c7c11a81b71dea0454294826d15f22cd48f082f327eb102c1d651e1878a0f3445583669deb02d4064837107f20eb21b8c0b50196032403a80b7018634349fa823b046a) (ReplayFast.packedGroup 6 0x1b647cb8759009230bc3bb87a314ee140439385c900e2003c31786bb0ce61ae408381410b2623ac28e892507964e2ca0f836712ca4cd25acc0cb0092011405a80b70192030c03a8af715322de46ee8e5d046a1b647cb8c1319162dcc6e08e4d0eb200dc0878c2f0eee1e8c53b85010e4e1724038800f0c5e1aec33986b90282164c475851d079a0bfc492803f27162d641368205060130be36c919f19a244ea54cc2350db22a647038037185e15a42b385010a421e8c5278dee985f1d6425481fb185e35b428e8c9587ee4cfa4e8c9d11181324616d8832985f1b643d18c2b8c1e19d42ca800f015e02c40558cf298271d6436c8e551baa397460984a903f6466c3064c138ad2159c28085210f46293c8eb4b31836a079257bc2ad008928d636c913a93b3144c28c8eb4932b1f6473c42358092224c11a84ab13b22e8c6248c6f241a17bc4a4894b19ee2104430889f256908d60248893046a1e8c4ec8ba3189225244a588eb132a227c51a8037021e05745588ddd162e2de454c8b0f17262fac4748841108617ac2d585b10b6a1b1c18e8cd124ca2bd600782d90b752a669918f73260928d644f804915ba30ac4748a15908248324ecce551baa057408791871a1a4c149918cfa932b1e8c0248ec311f61b1c3f48a4f214d16ee1fb8fcf26da10dc72284b3068d08d6024889306ca14044ca83f70b7608d47844995912612a47c98b7716f22c5c6ee8db3066605743a189491296218c0878370846b14040248893057208d42548c12846b1d3c11a45bb8a0214840428b791b6625244a5942b11e6233c68b8d0d021e37b211ac3f705b20b5c16d8d511a760ecc007836d046a0fb463b8e4506720cec37f872103bf077c0ff43b39aa234ec72083f726ca39d41b58833086e2654259921286cb140408a924a860725244a588cf240508d616b82db1aa234ec72080ab1e41011603a8045055105e63c187951795011603a89d914ae032c06480b501c6011406180b706061c9c4c387d7037229dc0bc8d0d021e0d9457b827504de14b411791b515a208d45ad43658e4e29dc5ae82358b7616d48c74179860601d44ec8a570fae261c06580b50192038c0bc8af715f6365464a83f1094a359c9898a3482f30c0c0dc807513b2295c3eb80cb009202d406480e3008a05e4988840b046a08dc11e826f04e2041c08b850f0a4e4c4c9128c2f07d6359c4b384af12520db453f82db1dd108d618181b900ea276452b87d7130e1bec0658049016a0324071823506ca08bc1028d6703d22b4c56c8d8718da4e2c4d6928f12c63b22181c07513b2295c0658049016a03240718179008a08d406180b706061be43ca8965030a0ecc5838a15036e2a649c589ef13e626ec4678d671686345c168887b153631949474a99830a322c5788087236a091a50ac049030a25943ca81e715a633f46c38247271627cc10288cf1ace345c43d8f2e8767102c6868037267d0c0e57a807513b2295c06180b706061f4410383b31a1a043c313c1b504dd0ece05a80cb019201d407189d914ae0c0c4dc82070fa2285457a8235018602dc1b281b5036e2f9c5d2862704e6149c98983b312ce2bbc64489ee8c4f26e410387d10092045c9c682651922289447688f30c4e345c5e68c8126bd0d9603a89d914ae08d413885272626359c0c18f268607285457a807513b2295c0bc80b5019603240718045046a012406180b7052a2f2c2ed918723460c0c6458af1010e091c0f282051acd0c0e2ed8e0717962c8c583829527160d945988d6703ca2b64181852d26262a2c54488cf05a22a628d1c22f03064c4c1364d67893212945a14303810e2b649c58d67151627cc4f88989093211d44b183031f31359e4678d1711e621ec8d14a1595ea01d44ec8a570196012405a80c901c6011411a80c3016e1e0c11b823d052a2f2c2ed8b07230e4fd4137852d142a149c9898a89094a07945698d87153627b446782d095eb01d44ec8a57019602d406480e3046a030c05b8af526c2359c9c6cd870092045c0879187283e176c3c1938aa6c32bdc6ca8af519fa1e540c2824703ce06dc8dac1e724ee06d41d35121893244b2790c673103219da764c87b1a2d276605a80cb019201d4071804502f2102c9c68179019201d406580b501c601144ec4b99836a09d25acc8cf1516321c6d98b35910e2502598c527040a2cd48c44ac592ca4b7c8e749d9881615dc843906e93471f542d68b98902b256c25790b4876709740da82950f062b120bcc0b50196032403a80e3008a012406180b7102a27641d98179016a0324065807501c601142058fcf009202dc0618235102a27641d988fb0a5e268c36c81150552463c7cb877714ee1e74393874d0b9225fc63490012242233c4618f2112ca061476485790e222d645988c89266a0c061e583cd06ce2c7c5f4830117cd3c8602488c3119e23ec29791a3151e3c841e6803f052a507c3e88c911e85468e6378c971e861f445e58f41160e288416889db1376468c24c89aa9e4314bc57e8a8f04ea09b41e587d1040a3c82890c075019602d406480e3008a02dc0618235102a0aa402489d9076623ec2978115236a250a1d9c9a308163f3c10a83b293b302d406580c900ea038c02280b70186268c8909417102a4d8428783b38db2102c7e79431076620346f743b381c60ecc4ec899510da)) (q (ReplayFast.packedGroup 6 0x10cc21a84e70442280c5028575109e0ad41eb86ff0e3e1c5c0ff8325097a002401281de83ff0d041fb82d90686045428e800f03fe00dc0d980571a1a09b43058af9112636cc4a481f392962344901419f808a093c1008023006207cc5018a050aea29a422c884f056a10dc1eb87170456002c192834107ee0d0c08a851d03fe06cc244848104da2be47268db31802067c4758337149507ce011839f057200c4115800b014e07cc44a8325140e15d453484a9084a28ac51783f505e20cbc58d8b17173636846208b771296159c327880504d605720f9c22b0016029c0e98701008a093c10080230062102c1a083f706860b5c15a81150a3a10dc0f98a070e2e07fc0d98489090209b457c8e4d1b6630040cf88eb11f63b9c19bc7b9100d07ce20583f70a3a0cdc16d80b513a61a7453481f5106627e451581b303e621e4136872515f239342d28db31802172c47e819e83a7008c1cf80310dfe0f4420582db05ae0ad41eb8437140e074c0fa43d1857222541928a070aea29a45158a2f095210941fa82f1065e2c6c58b8da1188217f20fac40b06820cdc53489f9145e122a011c0b5075e008c0bfc4e30d41008e02280311e1602d41d7825702fe008c5018a0709ca22f44b0845b0e4610dc1e881f5053a12ac64e800b06fe0fdc44a8a7e87a30a6c1fc8c13193907d615a81f703ea07c445e84e506a61c044eb899707a214741ea43d187a60f4424543d5932e0454212834d05e211fc1e28b371b82368461e819f11d623f43f78ee6833f0f544a34023816a011412b83af06a600c478585750046281427288bd0bba19ec15a8a69033e07dc0fc81f1034228b44fc8a2f086e122c38082f107a21d2c08a851d078a16ac2e48b370f9223f45df86968cf7275c52745dd8aea05fc2ee829d149e14847be45dd89ca15d415a8a690dea067c0fb81f903e2068451689f9145628bc21b848b0e020f443a5906310ee016405880a90bba1afa011c045016a15d412b817f0062031c05d896119b620d44268023112602b414e81f50cf626cc67a8ccd07ee0bc408a851d25ea0f149018b371a1a2e6c7aa467b98d631b46d98da10bfb252c1eac64f101102b62558a7e80471c8c056829d1042207c64e80230c1d02b615a81f903ea182c307867b26ed00c602280b50f5e00c405683d5140628142fe83af1e120d4c1b584e3022a095c2ba8cdb0a3a164c7b486770db21b1430887c911fa39e41e58a8f178117f63d783d5140a280c21a884f09ba0f5c12b86ff0b22471c26f84e30442472433b86d9075a18e43fb8575106222dc534899f14950f5621987af139a139427383ad075e095c01783d509ba1a6c50344dd909e336a1eac6d9053a471c0d740ad806201143d780b507aa080411580af015a19d433b83ad075e1b6436285f30bfa16442c987c9022e1c041eb8a07140a0ae42ba869d14d220cc51689f914561d2c43c81b305e20cdc13784a9112a2be458c832e87af11644c043d5806201143d780b504ae0f542c8859319b6281c50284dd0cea1b642f985fd0d3a0f5c380469d917a1a744e5469b94d215d21ebc83313ae264c5288a2d056a0f5a26eccdb140a281c0ce88330e02275c4c985cf14a228b452782b518ea0f5e0f8874a87ab02d402287af04ae00c47b486770db21b1430887c9022e06741ea80b1075a0ebc15c86c308ae281c50284370aea275c15a8a2d13f228bc0fb8c7503e20684245870105e20cdc3a584a9112a16ac1978691177e2c6a1eac0450f5e02d412b8677033a00c47b486390d89067641792c2806301143d780b5006213747b48677033a1b0c5038a051176275c5288a2d13f2293c379869b0c5e08ac12b82b503f207c40d09036833b02d402287af09ba19dc01883af1e1202c445f822b06fe0f5412b83f907ae0f4c1e88d61016a3da402286c70d360ad40fa819d03e2016c00746c3909e336c12b869f815e08aa26ec031008a1ebc05a84dd109a1c7c66d85a704ae002c11544dd8af200c444980450f5e02d45038a0509ba0eb41d7885118ee1c8412b8575045602bc0538675104229a43798a2d145628bc4e586c3106616ac43b85e707ea216c5d144dd808a1ebc5028a070af200c405a86a104ae1c8463b8f0909ba1a7c33a46a1815a08aa34fc353112615d441082b514d2067c0fb81f903e228b44fc8a2f086e122c38082f107a21d2c08a851d0b560f142f38ba1166d137645e865d0162275c31c8f6d07aa28b451586c0806301143d780b50d42095c26e80310e4231dc2d383af109a139450244dd816a01143d786a104ae3da433b84dd26b2281441089cd09ca1a76534857507591376449896119b6213c1d78f0906a60dac27284dd022a280c410857514d20ad4379851d084a07dc0fa869d0d3e0d3452582f113060f1459789a88d4310cc44980450f5e02d410084e709be138c5018a05075a0ebc4b0884f1302336c38f87171ed219dc2ba88210de61a84316869f14d20ad434e8833149621d44c183f51352045428e842518de0d041a18afd27c1304e005906296b316c42d7933a932b23e44ca4af7893a15a254cc107022e045449783f719ae3d949a3834e84fb36744a34235914601d69568628808b032c02280b5016e0324061807515ee2a645bc8ddd1cba08d46098c8b16e637045ba87590db22d646178009001a09f2617cbe7163e) (q (ReplayFast.packedGroup 6 0x103c02a83ad100a0d4c6e1417180fa05c401181870a5e04542d281fb21aa0124066840f194a16fc2f2860910a23c2a0b8c02300921f2c485866b20f639e43228ee280fb008c4a981710bba01f448587d90a5e045433586970b56169460d466b822a17f699b8bc08bbb297c2c5c4191ccd05c603e890b0fb2008c024852f022a4c5472b8aad034239346e08e8d04e609d409183cd1cf21a5c26a82f70c261cc4911407d804614bc151807d096e2de46ee8049022a162c049407d804601f452c82a30a5e045414e8ea316e62de46e08ddd0bba33c44a9804902aa137405a840f02e2329416d88eb235e358a2eec52f00460a8c03e8a59009204542e485dd09ba4ff22eec52f0046012408a84dd0b7f17342e5840f194a4aa48d645a59bd63a8a03ec023009214bc08a847116f237742d28155019a01f22d2c953009234fc2c5c0cd02a9137606684ff1e7512f664c807d80fa3f9a251c9870fae289a245c98908c626c2240c8931291008e4af852f022a23ec01183cb1b822dcc59b8b9b090112263ca8e9e89030554022847185461166751829c8317221c46989428047008c4af8115031611c444988950db21d640fd8c1b0c1e16ac2c88459155a3a34816937688b3045422c44718316257c47d81151292312472a845982aa011414e419f8f4a463a0c5c18b08b20d541ac847122a60454297819f10f6221c1c18d1710562b8c68682ff1d32122456b8ad11bba39342404489894a07b20ffc26d03fe09d2240c15504da09d402281fe88e311641ac818b11f614bc08a83cd166e37045cd8c3d08e2250c1c4815488e323ec08a852f079a2cdc57d8b3303ea067c449887b110e2f5c68b8b8f1a1a06d46fd85bf150d116e127943688b3116c4af88fb0a5e04542388b3708b20f32238cb9b08e111664af845b022a1164556847188e2055222cc45b08b2045429788fb03ea062c0cf895f1c9a11c40aa8aaf156233f46ca848109aa0a8c29781f709120bfc1a191b4891334346a78d6703dd12060fa826d04e606d43e88a810dfa0a8c3ca893c88e30114151445b822a14bc47d818b0046067c2558ea316e62ddc5bc8e4d1b8236546ee83cd02aa011406d803f04da08bc0f24459822a14bc01180311862008c018895f0f46062c52e80e31406323c07d89b5006e045429788fb03ea067c0aa8aad156239346e08d8b1b2a07dc1e68a211a9e219c23881ef095a4ae20c5c8fb0a5e0454047818b079a0f5659b8b9b02b5062e047811503162cea127c5cd191e466a0c5c08f06b6025c1af8357000a008c0cf895f11f614bc08a8e4d1b1609b4139875708de1f4412793ef169e25ac0c58bd7110e0f540e48acb159a2c3c18284a305520f449508b7687ab10e438188351302221c4b584a5136631bc6358dd51b663a8c4a188cf05cb1e8c52e8a068317067c00281150a5e025c726826d08de257c011835706be0d6c0478d8b04e61f4412793ef11f61d5c5a78be316022e0c412885d05ee219c1688a21138e062c0e48acd02b637745bc83d10551062e4b59207094a062c549858b18ca3a7c4f08a9a849f11bc47d8757158e2c2c0e4815511f62ac46ee8b9b162e29045bc8c471d46093c18284ad112a0cd44a1884317d220ac6168e99209223a2127c85d10ce2a4c51087a314ba427a011c19f11f614bc08a802302b62ab45cd8e4d1b82311c1e583cd1292251c43d8895110e231446c8bd710562c2c1278005012e0b94182402392be23ec011904b128d0f462b285672646132421d8b428047033402288d50f4e008a1cfc7b71d450e0e42e81b5036e343495c888b1a2d0d0e0c2818314010cde78385ef17ae2e3c2e3431f8c5a19ba176c66f0c0a029433542e588de09b2127c3cd07962a04180803f09aa09b2110c94725ba196a0ffc7d1043107de10387d104e507d64c3939883bf118c23781e4833f23ec2978115262a2ab45cd8e4d1b82311c1e583cd033e09b44a388a503bd07c60c787930489077e23780011292217441b8bd716162254182419f833e1f443eb88fb022a14bc98a8aad1b820f341e58b9b188e2abc67e8ab1000613544a4894710ba20dc4528be91df22b7c58f85db04320d9c061818f070e0e0c1268705003d074e4588367244e18aa0cfc8fb022a14bc98a8aad1b820f341e58b9b188e362c726800304e613545128949128e067c3b988af106e3be45f48c7b163e271c46b83668343023c04b8e9b02b5067e42e88671292029e5138d8b1879008e02280b50046067c14e82a3014e095c26e8a07140a293c9be81d2814f01140cf82a3053a12ac01180b5040206845038a051042204c52784e70456275c29080af014e22d42b386bf16e6045c3f58d56834312ac0bf83ad03a6280c273822b00160c941fb851d0ace2de46ee81a083a712ac15c8a4f0a42159c5bb8b79162e3774a1681a1875a4c541fb419f808a02d40cf83ad034205fc12b41a1816a01140cf83ad0046115c26e802f140e281434e84e5086e074c15a8a69034207dc0f889f9145e0b6c81d848a83a7275c52841a188ae00bc176882d09ca10dc15a8a6903ee07e40f881a1145a27e4517848b0e020b943a58059063d067e0118045016a067c12b845709ba00bc5038a050aea29a415a89f9139a28bc0fb81f1034210dc0fa848b0e0210941ec81d2833f008c01880c701760114100824f033e) (ReplayFast.packedGroup 6 0x18542d684d51a9a0d9c58f8ac916a210bc5f381c903120b04063801e82b3242c06681591e52392c5578aad1562395430b86130c2a16c42d685af201634a46e08e8d1a9a3d4c78193890326224446f90f9195a2f6c3bb896113ce281a0c9cab71ab220ac00f81931d31068608a81a101760f541e541c18046012403e852f022a07fc022817102ba2abc5568ab119fa39346e08ea903ee0704216842b040a291413687d70fb2137468484ed055113761028049036a0bfc11985db172638d42be8d4d1a820e1e48093fa84671e4c0c282448383045429781ff0046012403e815d155a39340fb8ab11d5237045578d2902e201142c584dd03820e1c3eb823304da06d40db8b4305ff2e541e842338fae1ee46ca80490a5e080c12f86a1168608cc2ee857d1e4a0bfc54383cd0b6e240468b45dd80921b0c32d42338466079a1c3c27304ea080c0db81b90d422d0a0e0c02303fe05c426e858b022a14bc024807d02ba2ab472681f71bba2de45588ea91b822abc6948cfd008a17741c3827304ea080c23281c5038211bc3508d4d079a0f145918901120e0d9c68b88df0cb608e42af82a8870f012475485dd0a5e07dc3dc87d70e421d5c12f846f049209141e28daf0cb6194c1c3809b03a51d5e0248ea90bba14bc0fb826d04061d5c32b865b0af63c942ed82ff174e0f34480862a8eaf012410186a116461b0c7928daf05fe09341e2838723c11b0e024865311461b0a390c0490f2e296415493df19311b0e36986110c562e9436182ff079a2a1c475940c8d872e447548e348d432ea45e587930af6196c32988a30c55177629781f716863a6475a8ba9159a2c3c59085dd0fae2f2c3c9857b0cb6194c451862b000a080c84245dd8a5e07dc1398275040617741e691e11202241c315882b0afa237c32a45dd807e3c1c18244dd822a14bc0ff802300fa05745568e4d03ee37043ec890b1bf609cc1e686a108de13722c5c1150a5e07fc011807d02ba2ab472681f70852162c3ec890b1bf6137435082728b1714bc01181ff02e204540ae8ddd16f2177464c858b08c6106423845dd94be127c2b3458b804607fc0b8842909ba04540ae8ddd16f214bc2c5847127be10622c5d0d714bd137603e811502ba2ab47468dc11c9a14bc3ec890b1bf61a5c1e680410b5e0c142d68aa088e31b4c7334463893a13dc2af42cd972a0b341e8d31b17950b3610787670ee234342bf865283ff04543d881ff00021c8448389010d86008c03e811502ba37745bc852f0da6162c024815d1bba2de472a8a5914be159c2b2932309ba127c2778e991d6a20ac9a48b050afa22344b182cd17b507fe3618023022a05746ee8b79155a3704726852f03fe0f14231847103420d5c04b87cb0fae326413683d114bd11c60ff81150a5e05746ee8b790bba1f2c23845dd88c60454297802302ba2ab46e083c50e4224043618ddd16f239341398e2909aa1b4c2ee858b853a3a8c2c545dd8092296452f856709ba127c79144638d86008c08a815d1bba2de44c48b4708c638a414e44638f961b4c99e85dc83ff1c8448389010d86008c024807d022a05745588ea9155a39342978757104210b4237846303fe031c6c24821860a4ae4585857f1e9e2f5a3abc3b5120e2404011804900fa04540ae8ab11d522ab4726852f017620842318757060a1f5c585827517ae1cc42be888d0bcd118e011811502ba2ab4726852f08de118c13a87cb0da63cf42ee48218c361fde1078a948e431b0c011804900fa04540ae8ddd16f22ac47548aad1b163704726852f1cae0f34390800503420d5c04b87cb0fae32641368a5f08de0f461e88ea326891c8639087d70fa21fdc13687eb1c3e2b7c2bd8b910bd2010c71a47f7807e353437a846f0ead1fae13684d503fd1d5e1828b0b16222d3c5ca931a8e4309cc13a84d50e422b7c10c87238ee62892390c03f08de2c345f383050afe1bd642e88690bd51b0e011804900fa04540ae8aad1d1a3704726852f0fb2242c6fd8e790d2e09cc72b83cd0c2e184c2d885af09aa11bc77246a1809201140ab8aad1d1a1a5c2d685b1040635342d78e790c2a2ac47548d95036e3d3c93b8ecc8d3b3434591469b92a61772335c79711c227c213dc503073901f603e8045022a056c6ee8b79004605c44a9827b0fb219ac0498d3f0bba021452c466b84f60454297807d008a056c5568e4d03ee37745bc8dc1155e34a40b88023247219aa33dc70b135119ae52f87d90fae254c024852f0bba509c3ef85e507960f3441a835706b20bdc59c8d1717522f2c31587930b0a194a13dc1150a5e01f4022815b155a39340fb8d8b1b822abc8058ab1004605c44a9804904e609d4522820304f6297c33d866b0bba1f7c1e583591e060f34513803f05ee4e2487c88df16723d040c78585003d19ae011807d02e209ec335467b804601f40b8827b14be254c2df827b00fa0454022815b155a39342978a4503ee362c6e08171004614242818a5f12a614bc2ee87df1e060f2c5128e9906b231fc4e3466b94be254c2dfc4131ccd09ee08a807d008a056c5568e4d148a14bc13a81f71bba2de46c58dc102e2008c0428f3b0ace296427c84650fbe3a641e58a2518fe22bc4e34171808a008c02481150f964dca03ec17100fa008c13d4171804601f43e5852f022a05c4367890b25fe169602480b5019a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x33f48058d291b6609241ce83990cb6195c4a38207040622ac42491fd0c562ea4901432781aa0c9c5db8d2915e22cb461f8b53073a0e644a3894b089222ac41e88571d990c9e06a865b0cae1c3400d83270aca15a4289843f1d3206642538bf7073a402c61f8947129622a441d885710550c9e5ba8b7716f233f48058b171b662d4c1ce839912962fdc458832710fe0cac9e14e0381aa10a428c856516ea2dcc5bc8cfd201634a47268db304920e7432d8657128e080c00c870d0d021a148f18e031c112fde00d844910922fda70ed257030d37c63bc86130cad374630a89030d29373e2bd8cb69b9b0934124821b1b762b7c0c88b509b87471475a4d85a3ca42a26c0c78d1cd5355e2b38b77194a365475481ed0e6217ba684c36d01ce358a679d14907d9128615d84a099c726d43fd4cdb85e612546e890de8943128493a8dcf066933364a58d81100d14e64e685391485329644b8b7716f22dec6ca8b171d5236cc6d081ed066a0ccc2f789491296201c01f8843113e1a1c19b4c659d02201a618c7e9104530be6d9894898271b1c3384be39b3a25225dcc9491b3a159a5d3c49326d12e460af80c51c0d2e0e47988ed09fa2e0c40488070f12149450e8d170aca36745894b8391e623b46068c071baa36cc9678b131df12d1e6068c071caa36cc7e08b3b1626345c599815f018a4b2259dc8f30ecd2cce72a8dcc965f23cc4a44b1391a64fa2586cc690d7e173477788369603045c47c8ac9977248aa550c9b1135a221c9ba4a99830e0562517c7630ee20912516c10f02ad274e1ff9365001e027c1d6495f85ae0b6c8378a2c906f1b140a086a91842003a25dc8930bb90e5e1cb839908860b4a0e0c2a90536061c0e0878f12be12ec46b850919d6300c6068cfd2016361c72a8249049a0e74938815b0406112400c810f1c111fae69a839c89771fac20584bb106e1fac205923c8fd70a6c15481c10f1e12ec4e98809181a39543f549d385b60aa40e0818710660b6420584bb222e003c73a82d720de0b6c205857714c2488404f9060906f01bc1a841c1906e102c14d82a90976274c3bb878d145e070452885771406085416b90870752039c8314a2f906e0aa414d89d30f1a102c8fa933e93a70aa425d89d3223627e2516c9291c8127e652890b493a70aa44afc21720f920de1548187053620dc1ff895da0fa37745cd8c07188e4a64404893d8f121df43d04837a0fe20da483c82b1203262474c485d86d2216e592882a906f0aa40c3929905361d544048807106e1d843c48b9b188e1e8452884bb216920de25d907d23fd2086004800d01fd1fae54c81568f63080c31447a1a386176c5e5875711a6480c3b7cef90ecf21ec4a447579296251c44392028e431dec67146c39a1a15fc90646a1830e297a2eed42302bd162e08b8bb91cf513764768d1687ab1dbc4f543d18d9a0d7e2e4860c82b3297c0ac42ff8f421c020f8cbb1128d071637287008343195432b87050b19064e44a8df1096d056620389531ccd007e15e857f003d01f608a852f004607040ae895f155a37040d08193038a056436982ff00fa07c478142ff8da607c477f407d804601f40e0895f02b2071402481150a5e06840c980cd02ba2ac47548d95155a39345578d2905520a8c93a81d316850836956862a83e323aca1341598046012408a852f00fa07044af81a103261f640ac41c5822a14bc53c81c0834329e452f4193832601f40e08023009204540ae8ddd16f22ac47548aad1b8239345578d2919fa257c29781a1053a01140fb81d3164607140f880051c7e0bd416691e10856132426a8d08838b0a74369852f0fae09d452281c516860bfc1af85be83e314bc024829d03a62c8c0fb820d059a07c41028b4305fe0aa41afc49b0abd0bfe27c82a883e309b40e48f61158e07c400342cd885a0bcc8f0420d8a5e074c0fb820304da08345a78f61171e3c0c71a8901120e15f468b420d8af61e4c98d85f10ca62e3c44288910c3a2f5a0e9c1f7172a074c1e887d704e609d410187311625074e0fb80050d421f5c8a241a1832601f40e08023009204540ae8ab11d5236545568dc11c9a14bc0d087d70fa208340e98ae305fe2f2c71f81b50fd60b0e0c281e683a708340d087d10fae008c03e81c10326012408a815d15623aa45568dc1155e34a429781d31cae0f3417a82f71a9a0f5445288b10caa031c0ca85e8841b06843e887d7032601f40e08023009204540ae8ab11d522c5c5568dc10a5e001417f81d31cae0f346a0835f05ee345c448820d1e062d0a106c4a105860cd20e9c02300fa012408a815d15623aa4480890712ba345a0d0c19300fa07040118049022a05745588ea9162e2ab47268aaf1a5214bc1398275036e06d40dc81a11202241c26e81d3017608341668b431a2e12841618f0089bb06e40da8ea9018e15fc16683d59a2e07fe44885f083a734345408d17172e22448a141a18a5e045403e81c1004601240ae8aad1c9a09d40dc81b5036e09cc0c98ab11d5236545578d291cae068426a81d303fe1d9c1ea82cd0cae2c8c8b143d5818e08bc95e84a103dd07fe13981d309aa09d40dc81b505fe35345918367114a195402280c71c39074e26a877103a5064e03e81c10046012408a815d155a3a346e08e4d156214bc3ec890b1bf6048c73c869704e6395c0d08f030c26) (ReplayFast.packedGroup 6 0x40dc4a188d711861034256910fa1f207ba862c8eb009203cc46b90339126250a780c2a71262147402485510f46293c4498ea309564c9a58eca411366258450346ab8d96477c0b18e9e866314746b64027a0662c74365802700be011c198805d095a15440248897009a00dc47586ab1bea20cc41a90c5220a14742b38b7316ee2de46e08d95162e36cc4a1816f0aa2012444b8335057223ac780851d112e351c9448ab7118e046c9cd510591d624c4290856716e62ddc5bc8d8b1b2a2c5c6d98a27144a437c199894310ce228483bc307150620aa355c6cb06621aac9e0879d02de19d258ecb1d20670cc46764b1d8d96009c02680470f7237d4419883500be0cc402e84ad0aa2012444b88eb218a05dc0b78d47163a13f465a8d8316ea2dcc5bb8b79030a060467e8dc11b2a2c5c5208db320ee07b419a89430e5a097c13388c7071e2adc12489310ec23d3258ec833106a012444b8b1d12621f443eb85210ace2ddc6ca8b1703de49d49448335030a40ca58ecf090a3a0ae458e50f986660cd417b844900324662210c049112e23ac21089310fa21f5c290856716ee2de46ca8a411b6607bc4a188c7265a3d32862c3310555429e98187da86631544024802700be225c01b800d11d6429c86287c50f961efc4a789251c0620d46248c41188e36347548da11dda2acc40487050bb62e1c5c9858f0b8e007417b8330a18b009c024855111d62edc02f50a78092154447580270526017402f8897006e003425391ed1292355c6248c41188e021c7548da103da07bc7768ab310121cc4134846b0e1a1d847b14027a3d61b2c0138cd0a13f0a7c81dc78f2371009e81d80270c5e012462288eb0eee42168ed8808a0770aac8f586cb19a2009c3178d7b1b7e129c024800f004a31148f588eb0f461e94280856916f236cc4a188d71e0305dc784402782ce009c6bb82a70d9647ac33a87770aa2012444b88eb0d963c02013c6cb23d619d43bb8551004e20246038ebb20764be42f8503b8aa240de44980489e0325246208c471d5236842f787ff0b561ee4739402782ce1b2c8f586750aa21e749e08e730b56009a765cd9d1285009e8f586750f4a1e8c02482ab19da140444991eb004e003c04486730af212ac2f68ba3010e3754681912c804f009c3394d97808e01347394d9188020d2a35ac9490d62179a359c78f11ae224c8dc46b19742311a301c0490eee391c40488d71d01154636585510d66180c2e686b50d6247ac33a81c50ce5360e2538cb51907365c0f7496d912a12b46c889428e2722bc4e446038d661b2c64191df12da096484887130c05320e6c1910e92db25b43804a0b82fa0ac420b496d8d661b2c73993c11e024bec3dc855111d61c9c3f787370c0a42842c991eb1252282c670860d00f212b43bb8049100630346c680870c1a01e40f7896d15e321fc862496d9802362c3068079150a0224641896c94171acc3658e7315e2282c3bb86cb0e6e183403c93c11e021ee44018c0d010e12b40f74a0b9e02154447586b30d9639cc3dc93c125f61c9c3f787370c0a183403c8a850b2624a4024893510aa2bc4641808912da1ddc9e087b9141525b63bb896d181a200a4b6c52f009228946c68895095a25b43f58335108600648ec4c838eee01244018c0d180a021c5208895095a26cc38781ee95e31b2c3598e730e6e4284578496d8a5e225425689430fd6312461e8c41010e36346c58a4103de0cd451289b300321c3c42391d88d671544365862d0d5e18bc3538a850c12174c12c85950b26465438045519e021b2c64186b30aa23b2c316862f12da2a1436085d304b243da765c5510d661b2c35e85cd15e347ac33a496d8b9a47ac2e5862d198a20ca2a8c6b319063c043658ecb15e225b481b855089bf02cc11384df086a0c841fa50378e6e0822578c6b30d961b0435f85c90c5a18bc3808a850e26174a359c6cb23be360c07685950c121acc35486f092e325c414a490595e2021c482824699071b2c89d86cb1b06018454291df23d618bc35e85c90bee320a765c6cb01da47ac33291df1d95374e47888f71d99027604e8af904d91fae0da8dd2819f0af406787eb203d409e10391609f2f1e1c4f989eb099a27227b9cbcb24053d8674c8c529ea729445034f29840e1df41244f278302409a792c24707220912791cb51131e2fa2790cf77144d3c0e9378eb49e0301dc3658c751e020d7e2c8835f0e013c0603b86cb0c1d25b62c886610e02172435e41c58b2219840e246318c624a4410289c918f22d444b68be88db7345c77c8bcb18ba1b6a77fc509187e311c6c38da124e2237440192a51a2d3b9688286bc9d3f24943578b418b4219ca465c7cb0a42225c4658e5723a223b44798c0d1baa3a7c9e348cb8d9604ec3bb8b4107f603cc33a88cb02f93b8e43e8d168757100405a91eb01e60c2c27e834707561592764c40d02f93a7e9ab8567279a13b474f4e9b928e25243a188c31d353a7e2478e989d3721fc4154e6b9d0225f272bc89723b9392e45883570c5138fe3c78db49c3f1e1c2ed4e0991ae235407983ac9c07225c4a44bb7912e47b2596c97310932f2c628432b89fe1e2c945432781aa0c9c1268aed19fa2ecc5948db316ea196c32b839d0732251c4a585650ad22124458843d099e215c28c8ecc864f0354193842d0a32380c2b28b7516f2)) (q (ReplayFast.packedGroup 6 0xd0401a8453035a1bfc8ab4ec98d960a043f48bf902fa396c01386bf0c5a43a47b68ea78bae29dc0bd4e5b804e1b2c0978ea697f3009c36581671d4e36fa1d5c6cb060241048ef43838092252c4a4883f24062e248e785f085031b2c14083ab17f203cc2068e5b05620e0c2a880270d96059c6df862f0d7e1af43dc87ef0b56201c8b48c070ce23aec2bc85e89cb7009c36592551cb6330e3178dbe97f315441d5828100922fe4158889309fa330a71fc8d71c7d330e2558da30f5615a43c4877d16ee4d6c520872b13612fe65fc804907561544143851d198640dc359c6b31295330e2a883ab17f20a1c28e8ec9198603c402480270d961f7464d8c2919c215e47b686c123be05ac0198351091a159c5bb8ea924193b263dc8d9f89563852661c0f1004e1b2c6614bf987560a0401386cb17f20ac40788d27198730a46df4bf98802009c36592550fea154c3178c371b7e47ac69343ab8502012401385510d9635dc7288e6f17f2330c693813b080247ac8f4830b0a1e354471084b91fba28fc51b83ab11ae27fa661d23916f22dec6d98da1253220248e187890efa176c5e591c51292252c469920297f335dc231c6cb01e610341c1c3011ad2477a140c0490aa21b2c1408d771ca21f2c1c180f3218a23ec8fc43839ca21f2c7378b8323f10a0601385510d96012414083830d7e1b043178dbf0602118c69384011c4224be02c91ea88c723ec23187cb0f7a1f0c14384fd20362de45bd8db31b423f044a48f47125d0e0e2a880490272477c09d816702d64b5c3e584631c2a0b64817428180921ee44038c0d18022bf45478d8b0502041c09c91df02764b5c71b8275002223ec8f68a2518ca0f341e588a1012e0e0a140c7b90aa2009c365804917f20c042318d27080247ac1858e8701e20ac41404463900e23ec28f846323d92fe62a880490f72201c6038ebb004e1b2c6df862f0d7a16ac95940278aa201244498026925f47142ed4463981a301c6ea8db308c615942b391c309d612446e1430181e63b22013c027060224ac47580491ca23c0415347dd8092326c7b4430186020a7c013892b125e23ac024851f12921ace6ce8ea28d57235c27f8d9f12850c06013892b125e2154475855100920c04355851f09fa15945b98b791b82362c6d9894311a6231c5eb8b8f19861086024851f09fa15945bc8db31286231c4698b8d17022ddc5208ea91b2a12ac94489b3239e17b2180c0f30842009c495892f10aa23ac2a886cb00920aac28f86b30cce14045ba8b7316ee2de467e8d871b82362c6ca8ea91b66250ca1588cf171a2fa468b8b8117f22e5466185ed0af23da43bb8a770e4e49e473b858f239e1be40c289ef0fba4a440f389bb04ce080c1804e77802e44ca661cbab0b8e1ca43978a269757010c01e83cc8d6701243d18f6909563a8c7be857916ee2de40c281831b2a3aa45208db303da17b48c18cf7128601042e3883f17551aae21082aa8ccf147c6b6442191d615443658049129231046238ea91b4220242f88579084203cc94e4421809223ac4a48027125647b43e586670525009e47585510092108414386ab1ca2009c66180f2804f1acc2a884211ca2009c14386ab009223ac72d8e77112e129c4a48c49188e021c6ea8da103de32d411f88089cef1034661c4810ccf13f43338c488d67108467646ab852610862a880490842224c73b82a5053e1aac25688eb129247b46248c41188e1f143e587bf010e29046d0892524ea26cc6758f47106a2cb2355c6b3084239dc20b86aa8d67108414f82a50aa239dc024802711d647ac079817302c6330c3594f018f9647b2359c049112623ac024894923da1acc62387cb1b4220243bb91cb23a5330e44984ad1292312462080871b1a3aa46614e9f85ee0cba66fc3cd07960bdc66f4e7788420aaa355c5510092009c47586cb02fa1aac4a7c7cb23f110862108551009223ac4498e7701e603c48f68949129e48dc6244e778aa201244498421004e23ac3658e77218a47b44a487cb189224946ea9257081a331a73bc5510092224c21088eb23da25244a78c490a3a375473b4421804e154436580491d3e3c043d190530cea18b4357862f106624d40be88351a4e4314153817b112e12b42d0842125aa4412829cd471d3e23ac2a8804901e6414c27e85210aca2de46d98e02a2771c3c12650539a8e3a7c02480ed1e021e8c01385510d96414c49a882f116a0c7c2d3871f0ff605cc89d5143840e1d94124513b905e03b48ef80f323d61b2c74b881300b237d2829c0f309fa1484024856516f236cc5bb8a411b2a2dd467e91eb006e02d44758551125220d415388930956250c94489b31362231c4c28ef91a2e313c6868203017a090c0c18ce69e03351c74f88eb00923c0407988d7206709f40424f019d3e148401388eb0aa21b2c02485011e0240cc44b808516e62ddc5bc8dc11d5236cc4a1942b119e43148298b74a18b04ec1fd817ca0a733f42a88049112e23ac3658935105e18b467086730eee1e7453b85790b4e4f04393801120a6041c9ee5053879a0f2c17b8b391df2023c8295033804e1b2c0248d27081a24d40be88b924da477a780ce9f11d6154402488d7010a2de46d990329d3f009c47585510d9624944988835054e351c780833116ee2de46ca8b171b66431489d817d1d3e477a89dc5510092) (ReplayFast.packedGroup 6 0x402c58b8db307320ccc4a1835305e20ed47b2431f8e5a09ca0b5c16b067a0c7c155433d82d60a7a18fc16b082e009c365831f067a0eac09d8d27069a03b40709067105e3a5a1d5c33d02d60eac024855111260a4c46b8421213d0eae1d580490aa205ac18f829311260d042288949188e368474885d888a30eac024855102d60c7c152829311260cf41a088f111ee10844698ef918ba11444038c03180e301467e8db31d7629042ec87771c8e1c9c23384630706081c0c08f248bb3105c8e5834e88c731742f884670e16176a228cc5d0f8a1efc2ed8f47180e301475d8a410be21c2c233442191ee224c1a08ccd12961f143df8c41188e3aa45208da11e8e2d3c5e58c5724064c242f843ab809215440b5831f054a0a4c449833d0682105c1d588f111ee1144528842088a3235c3c78ccd12961efc77f4421809215440b5831f0526224c1a0841708421fbc72391cb08a247ac18991d288a305ac18f8293054a1b2c50586ad0ce910860b58417004e10848ef813508a20c8c43a8539095e3f8421b445188fe121c7734421804e1b2c21043ab85e201242a88893004e1b2c8fc89490f721f143df8c49188e021c6d088091e8e47ec5e583ab25ea041c210c17d125e1b021d5c5290a4609a474c8d67218d0d363658d27061647aa1a0c8fb1e010cf60b5831f082e0eaa18fc0270aa21b2c0248dbf025e18bc72d86bd0f7216ac187c89305df4574403428185a60e720edc9ed0eca27220d4c1b503d905ee09c851d027505ae2a886cb00920a046768d4708c614840d4848d02f6041c8ef813b02c6059c0b588fb0ace2dd45b98b771b0e39346e08a4103ee0f341e582f1091a076c7b480330695076e02487770f4614049f58893251d05ee0d4848d050233b423185210092351c15380270d96076c17788110d8218b431793c1101a36fc180856716ea402c0bd817d016a03b48f5830f10660c4c74b430f88a20d2c429830f08aa12fa177c1db03520a046a382a705de05cc0bb8341063e3a9c2a885df0dfe1f8c72d800f006a114c0d6431f85de16ac14084631a8e0a9c2a8885506790bbe0ed82810d960bbc2ec85d523d629dc0be8cc318250bbe0ed86cb004e0a040d4848d19da118c29080491a8e0a9c1778833063e2fe435f830102fa02d407691eb0cca159c02c85d716ea0d2c380900b08a10c7e40686a50cdd0bbe01385510d9620bc31686bf0fc620342ef8c130012013402c8e9701e5076e0d48281063e0bbc0ed431f8af206a4246828119da118c29080491a8e0a9c01385510d96022431786bd0b560c7a19ec0491126103420088fb0841076e3658027054e33b46df8f6d10221b0433193c10fc605f42cf833d001e016c23d81da85df0a0401385510d9620bc418862d0d7e1af49e087e30b3e177c026805906023a5c0b9917e835301241408b41069a0bbc2a881a911263b220d4cd47054e009c36580ed23d605cc1a7835100b2213c42882df10221b040d486652782203c3924ec98092118c1408ced0a421b2c5a0834d06020bbc41780271a4e05f447d86ab1d9245fc2ce862f27823db4360434d96820a0467684630a4201246a382a7004e1544365816f1b7e2fe4044862f101a1af460985ab0af212ac18fc8930bda2e8c0438dd5225a13b42b142ef96820a0423180490aa21b2c1a682ef1a4e23ec449831e99c7009c3658e5b0d7e1b0480a800e85df1b2c18082a719da009c8f5817305de0d3c41980590c5a204218fc34d0092118c1408ced0a421b2c5a083011a8e13f42b28b731b160a9c01385510d561e8c7be91eb02e60bbc419862d063e1afc2d387b910261c7c6718a2485df17641a883130d82016c17787e30862076a7bec7a322fe3da4670862f0b4e3db438f86c11026281a1a6c04908c60a0467685210d962d041808d4709fa15945bc8db316e637042a8801101da349c0be88fb1efa40bc178834ca05f01241e683c7023e046c1ac8d0d1dc61aac4a187a311a6338468b885510653b8e4448ee29efb118c02488fb050233b42908d4709fa15945bc8db3006648ac764c7a302f52d061408ced08c614840248d47020e477c09d816702d623ec1a882d924722dcc6e094350799118e14080270d961fa45fc8ec923be058c0b58f7d08c61ae431693c90fd22fe4013883306a200cc5a08a770f46206c5fe4b418d963da2231cec902c6477c36586a916823df4764816b02c604ec8ef82811a8e1fa45fc846309fa33b401386cb205e1e8c81b8d79066140be365867100660d427bec28119da3b2409d851d02d6058c09a91df1a8e1fa45fc846309fa0a9c01385510d9612342af8b7516ee361c520902f206e414c7be508d90ee0d2a7bec48d0fd2012433a8ce10d5220cc8ab89930e9633dc40f90a512c23df2829c47b03b140de3f480490eee29dc3d1881b11ae2ff44f88833136a18b462c86b8a05f20b49ec4ec985021fa472d8d4717f2118c02482a719da009c36590e90d7e18b47b68ec9016a03b48f581730cca176402c85d71d8e20cc380923916ea402c1a7845106953df65278a0688a313f415c8451109e0e740d4872511ae207c5034ec985021fa472d86cb004e1afc31690e91eda351c5fc82a70aa205f4764800f1efa40bc17088330baa455a817d08d0bbe1d140bd87a3103642627bec7e91cb6003c365817d004e1afc31690e91eda))) (q (q (ReplayFast.packedGroup 6 0x1cc40da8336863705cc0bf86cb00ba05ac4038c0d1baa01a425492570ad2070e73784fd218905fe02e800b00121544024817302d6225c365817f03860e344008c0d180e021c75d831b068204ec202817d054a3344559829f21be17c472392750e4e20046068afd112e333472b8841113e23cc68b8ef9172a3ad42e38205007a189a18dc6cb00ba0c6c3f78e47224d0c6e2a8802702d6012444b8173100230145208c071d7636cc6668e570636260c0248897136212b4152431b913e294400880090092225c7738d050a7e34b410a89cb063623dc2108a071c8e1c9c1c1846718ae4bac5eb442192ee25e441987010baa21e21c6c1730aa205fc0e180491012301c75d8db3181a36343df87c502d6225c3658db51292227c15285f10bde15e442088611a2e20ac5f48b9517962a0c616926511d20e3438689050fb90d3677c8c5d08cd070e0e182a486831f2c47d8bb683871ddc2a8817300ba0024024816b112e1b2c0e18341069a04ec668817c83871ddc0bf855102e601740058009004e1b2c52881c30fde10846708f6d0ebd1086365929c83871c042cf929c82ff05cc92d817300920174008855102d6225c14f82a5101230346038c05010e3aec52085f10bde12b45e48f2f03da0fc40e1405d8aa201240b9816b112e05fc210805d0f1e0a4c1528809095a30346038c051e5e021c75d8a4103da4a241f8920d0bde2f240e1c9b1036a163c4328c4c80bb108414981730aa205ac02486cb004e108402e91df19c6070c3dc88970b3a0bbc2d586bd0c5a18bc3fc8833001e1d04025887883871fbc72387011ea61c7c7b440839ed21c7c503405d8842477c01386cb0a6e020c52887fd00ba15bc0be40838842477c0b9816b0aa21b2c024805d0b3a0a4a02ec05d0af21b2c8ef8173004e01240e187b9010600343178cd10d7a1cfc7234083801e3bb475c880680bb1b2c29b882f0842477c2a8804902e605ac44b80270ce63da43178e47001e175c3608cb90fde1674025805d069a0d048338083244a15c429d8f088b3b05f41a682a48a6f16743d48f68884305fc8ef80270d96108400685a119c61b0441785d71eda14dc2d38e471ed1169e67581728a6f1b2c7b487770a6e391a2d0c1730f72201c210800d009205fc0b58551112e1b2c6038ebb21961544024816b112e05cc6038db312921ee43bb85371c8e1fc43f7852111f6385c25388ca8a6f05ac0248551112e05cc6038db3129630346ea86cb11ae140480b8d7b1ca20cc48624421a3be154401386cb001e18bc72d86bd0e7e177c41686730b4e1c6c33a417f804e1b2c0bf8c29001d05fe365829f050e39bc2a8804902d6225c0b984a71aae147401391df0a1e020c8628521001a0e941fa817f19c61b0441785ab1eda17bc3ee8ea91882252a0bfc0490f721fbc66685370e0205fc84e87dc874b0bc402c83330d8237f458d408382ee020c0258e86869b225c1a08405094e14846ab41c3a3be009c3658e5b038505ce0b98d468387003c02686c082e70a9c365802703860d341558501009215440b58897094e32d45bb8b17148205cc3ce8a7727821afc360862d0cc217541d28832863f0fec78441738aa20aac0b584a700920d342808cb516ee36541da8897162e0ccc19a8b791b662dcc7268b7519fa0c7c67681730a4250ac210897b03ee0054045803b283d10861a68049055614040b58cb516f236cc2a8889702e650ac25392e316ed0ed60c281ee82e71b2c01381c302e61fa48748e5b0d7e18b4795431f99da0aac1a6850102d60a9c166c4a7196a06e46cc41c3869a0aac280804902e615440b588970d96041c09c91df027605ec198801116ea2dcc5bc8cfd2016361c7268dc11b660eac1da88fb11ee108437d81c3063e081410182cd150231fc41589c9119e27c218fc31f1c9d0b361028203046e2a04686882b119e284416641c385ea070c2da8a90859b31f459189c9059a27b44b78b428843012409d86cb02d6154444b8173069a0aac28081070272477c0bd833116ea33f45b98dc116f236cc1da88f711f60eac7268d8708421e0c3ca8179214e31f468b8a45139211464678ed88843012409d86cb02d6154444b8173069a0aac28081070272477c0bd833116ea33f45b98dc116f236cc1da88f711f60eac5bb8b171b2a361c00884210406114446b88cf1de911461018207040a14044f989f10c62129c896442182760124365816b0aa2225c0b9834d05561404083813923be05ec1988b7519fa2dcc6e08b791b660ed447d8e4d1b0e09cc948842113e627c4387876b214d1086155813900920d3409d833116ea33f4280824902f64a445b98e4d020e09cc365816b0aa2225c0b991df1b822de46d983b511f60eac6c3801111ae233c9018aa317e603643ed808f0ed60f145a489ef089a44021dac049075600444a183cb079a233c17b8b3922ae345c101808f0e4e05e412443ab91e2230c4a1434d855605ac02487a302e6154444b80270d9612a467086751ed218bc7b6834d0d8243a49e08ef30a4212dc2ce8b44869b05ac25480490aa2225c013813923be04ec2d08b4524ad05ce2a8804902d6225c01380b501da47ac07991df055613f40b782a702e6129c19e8cb50942360c5ba8b77030a06048058d95162e3aa45208a111f2233d42d58973250617b219ec4a711ae32d45ba8b7716f2) (ReplayFast.packedGroup 6 0x20945e58c5f00fa119a220c28f0552061c14d8045038222548998441129544ce1f98c4888830a3c1548187053601140e0889502be2e6c6238949051e0aa414d80450382061c3be878922664a642ed815f1736311c5588a411796317c62888d3118e3be444a878f11e6217c2205133808a41fa893c5c90b9a323c8e44ec5840a090a220cec5136211044b95119821e042468651058d8a1aea875c9830a71432e3bb8c9b1b69431e4498db49b8f1f2447e8dc69dcb1b1418e800f028e3b92852c0652149430e4a488eb075a4d9407a50a58b9a1b143064bef96a22fba84fce8701520fb284ec5910ce142663ca89e31e8226a224bc4f50a0e279475a8497131226aa83ac4430499414e46a8d70a06f23ec842502f800e2a046868aa71056480c47a81289f5f1e3c6758db52252303460388cf118602dc0618e551b663aec75689491f5e17ba358c6b10bdd408e39485daa02b04f47f0c36d07d53f7e00e85f09f5f21847604f9b816e4d9a7cbcb930b8d020667e8d291b0e093432d927113e611340404f91a6fe50127bed20b227108366948d870cae3e744f588ad04193dbe394935a9dfb025477e4f53915a271a795ce8d0d293a0e3c688d91d053c963cb88d50cae185c7038d0d1d6a4fb48754b5596aa181a77fc9b31362112c4c38a1b1d3247ec3ff4eed8292248c8ba4d0b8c26185c6854ee9819623548614ed982ba2ec47014e6b91aa39aa470c8fb1291235e47588fb1e210c9647088d7009103e607c83249d9322644048c071d7617bc6028a4113621cbc6068d8d2252378c19980b7018604640ca469d8d3a0da2763c62b1d4f0b4c5818ba49d3f225491a4e959012301c6d98c0d1b1a22542568de312920f04199434396a60924126820706853a4e36688229d230d5428883ca85772f2c5968c5f05763a7c4c84e5b85ee220c1994e4f919a185432b4d599ab237f63ea849b8f9e2f2a0b5c503093615a4261816a9b9f1eec4024a09823212747c7815d088a28226d5ce45086d366602985e09af739647b7834b06da2eb249dc3df0616358c05a817301e90ba644c82e8820b09140c28249088a2802080c1010016041249cc93b106224e26abc501272118c608e8630867b13fc19e44df801a137a69ac045229d338e37c8f96961b1b1458646038c0629da176c6c505d9330e3e9931e997339644ab4c4d912e355a616c6c71d8d28a65268a2898531e0c8d446a38d4646aa609cd6f242120de0298836921f14744874ac5908a2b125fcd41b14bd2d5e0739074969300248b643a187424caa5a2c00d2805238e47187e8968329449004b398d8e469259bc6d92439197e32f8e9295f723f470144218f261082335c5090cd52ace08b902c8e731ce47ef47df91f61f7a295c7d325d9053e295814e954722549bc4a91912a3ba2405c7c7101529c641793b492eb04649d5496f8a424962497c6c52341241627f8f92919701147ab453994a214e2427c187284d00c6018804890231064918480f92624eba3fec93120451fc620391668d370fe4912406b80d60a1a273cfaf009106c60c3869a805f00bc0d843d7909e0f5a115c4e704551d9627d8daa83ff15f40ff475f9b3a1c7a3a0c8eb11fa1c961b6830c8e3f252c4a488d511fa009a1c6c8fb07191c6e28f8e168d9723544a34631817e185c34a86930ca61f3c6e746278a4217b647c8bb88bbf23148cb45d98a3a159a2ebc9c90bab3be463d45b59186490c4a345a790fe23d44a445a18a3a049413a459f91aa009a2cec27d0ac9154620686d7255508e628e812511fa1f241e68b371b822bec6d08b73253e201411c85648a7f0b5c1d9453b849a092404c8d4e8a6f23447cd44218af606145ab438d91d623e488c8f64868342dc69a8b52864f23643c684fd064d0c6e08f81b505ea29c213dc0cf142216320e1c50302e7060c126416b857609ea02ece991d6a1bf4517861b1d29009e01387b90aa205cc0e1831b00ba05ac02480f323d600dc44b8ccd100e231c4698c0d180e021c6c68ebb054a0ba625683f1066e0cca013c55102e60c6c02e80f102d6012407980ed23be47ac44b80270d96338c35f86c1105e198c33285d70e0238fc4ba82e912ea3d4a18dc16b0952017407980f109fa01242a8816b02e6070c05a88970ad22dd45bb8b7916f633f48058a411b6636847948a11129625244048807118e1e2457289b0859b129c65a82cd1949070e02e80ed23be05cc0b580270aa21b2c0e180488273235c014405d8aa201240b9816b004e1b2c02e8139038739441498897094e355c0e1831b05de201c2d58c0d2046021c6c68dd503de07b41998cb5088a1cc401f8ee08637129c3dc86c10b5617bc5d180871b1a37540f781ed066632d4222872d098e26620e1c4a70a3e14443fa86c10b560bbc2f78ba3010e36346ea81ef03da0ccc65a844502ff1cb44cc40698f0e2f2a02ec16b02fe12a402e817f0d9615440b9804902d60c6c1a08069112e0e340e18b7b1b4220243bb90ca8387159c2b4851d03850e3618d87b90d96009c0b9805d02fe002c5d18ea91baa30142b3880902f61ddc3608f6919c23db21a0c1730f8a1ee4024816b0aa2225c01386cb094e32942b3817b04d21b040f685ab25ca2b5a18dc55102e605fc024816b112e33348f68807113e303460380871b1a3aec18d84a705de17c40f683331082)) (q (ReplayFast.packedGroup 6 0x43261ce90c902b548de5d391cf246b15942b48515093e3a622f5c5b10bd5007e069801ea46333f469482490ca61dc410d5227944a217c5115225891e159a312c10702b604ea109c6f912e6312c5c68add1c222704312821317a546c602491ed11f2009c4038c051482301c75d8c0d1caa17bc7148ead241a057c04580172575423608c91b11d85384e28f8e131ff1002600482d9211a46b287ac8fd0f92049428e85d91c2e43d45b94b7d9d063ee45be515b91f2456a0cbc0c7032d488e1858067069d488647789d4a43b12742488e98a42723f41e54af7a4222bdc74c521189224c5a902cb3d24032d9c29951ff9aa239028fac7470505476e8768bfb06160e8c1f551a9919e46a28ecc5690ace14048e78519050d473e27784fb1d3146d641588f51d352a96008815d0dba01e4098830081b32a9406c8eb31501215e4a5894710ae46d282ec2d920b9471e47a91b591de3be28d5cd290cae19448d591af9a52361c328884513d546ae063858c907720ec41c83d50ca146a66018c071b0e36cc4f58839129546967418b7d09e713bc27951a39fb620ca8d0c42d0a36467e4e38a2096fb3a0c2b28b7d0ad1417e1fb905ea3370fdc66389289c4b3844712519988620c847ed519586da4ba2831c15f018e134a648c0b120c52b06560819a86eb0eb47848375192145fe1b68f6506760ea28bac60d1deb183c2e58ef512b145b64948f64a2cf21fc19988631291458e43f88f712913fde4688ff6a27b0c347b286c110ee4972859c333107a0cb2821c3fb20853bd62f2892310a246b2741c49126d13726069923e9877147c5dc46698cd2182a07cc3ad01f20ea25adc1d70e95080610084e8826b2e245e581350b192a9e3c68dc894f723ec9ad493f819a23642ee482791f21f1c8ee47f991ea23bc68b473991f2045c8d889468ce3102c8b68079069e335c185883321da418230ec2db05b20b5c837892912be0f744e9461981ca18bc8b486708ae7057c06284d3a2720572191c7c712f909ee3cb824d17ee196a113c127005a089c0e0829f004e03543cb83250a120c8c2698c3f19fa402c6948d8712f62d4c05e839924e219ac8fe88af0cb20da413d8b891645134e0938325005a105e44a894a8647049c0168227053e0aac44a8bea844f1b4420e9162837b034c0608d0c805b0a7c20b80790da200b48ef817d004e049c08180a501120a4c155822722c623643c680d5038220246018c0d180e30046028cfd1a52021c6d98a4116a6196c32b8579240a183c304875b0b56172c381832309a6060c0de858d1712359c89641bd904e20d44438845106624a44a081bd0c65134e5a981c1049a28bc284829503d212346b389f917961f2c973432381aa2d4c0008181203e140c0f781e7093206e402e4227804e049c20b86d100f200b48ef829322c623640be8103014a0224155878d01aa07045f58e831012221c47588fb11e2480c60186bf0fde2ea45c48cfd1a521c0432d86570e0616343158135830228ba097c48710ea0c8a016c079024e1b4401381c1002206ec01680330056349c14982ab0c1e42243c688d901aa1d6c5f58e8310121c0c443920314f6300a016c12703760aac0e0841700f2009c09386d1025e04ec6938293005a04d20dec9b31352126442f8e9918761fe4488413591b203543c681c11012300c69486570c22481432d8c051482301c6d98011001642cc1a8860f0b5612342b984af0eb608243818717026a3e844a089b31362217c422893e826b236406a878d1012300c69486570cb6361c600888710f616345c08b8d0c3222b430e8dcb037a19ac3e287fb16b6261c4e6412f80121ce2093c6d1004e07042088293053e0aac8b18127044e134c0be91df026a04bc16c8739869646b441885cb10e2504412c87390eb504be20882270da20704013829f05560a4c8b1812709a605f4097878d101230145208c071b66459c25688950e3e26cc5288961075a418c4ff44d38f1a20246038db3181a36340438079150a12b444a80891b6a177c72d81ef11a2060477a42278556009c36881c102c605bc11341278556009c14f878d0da20a4c0e08809181a2bf40438c010276049c862822781be44f487641278276009c3c6816f00f22a14256808906da0fc40f681ef225a06d40c084c5040a353c00387bf154e089c09380b304e618442698bcca2db01e416d8350a2cf23ec14982ab0f9641c28b1c6a11ccd45861e684cf07910aee15d8429165945765de8db30d2a251c3088c9b0ce942564038c65180e326c5de9094977f2efc6234ce392ca338a68ac5231a290a9630987cf0d2907060e082a4a14b42941b44edd8faa3b728abc98d1361454e4f989f112ce258c77c8eb5040a134c139514f980e2ef434b514995062c948a483cf00860c128a4c09b06cd2f664678b348b1322544e38c7917ce2fa45a889690b122f628a2c367214b2c9463f4ddf930a26245a18b95195a17125f5c2a9004e2d063e488fd23d90aa63c688d91b690a6e3e491ec851f429464741c1851e0aa414d8045038244a2233ca7d0c0d11061ac88f107950706154829b051e01140e0907f25310706154829b0f1e110414780450eee057c0e083f91bbe34b45288b410aed0706154828f053601140e081870efa1e242ed815f15622254899894b0f1e11044a4889f0f1a2fac4748a41107e) (q (ReplayFast.packedGroup 6 0x5dc62c860687a701243d183251ae2206c2c98d3b0cc229dc3d18777054e2ff465a8d7910662dd41e98d8721de230226fc7a31c6625c43bb8a770f4a4ab418f832500921b8478d82a7196a2dd45bc8d871b6627c44f989b512c235c495a812d10364af433085931a762ff426f837b10654af600687e50ce602c495d8f6517fa120c19052bb90a634ea95accf1004e1b8453b8a852566181c339881b18b2249c31c52b3950a16544cd817ca55b0124013831f11f2148444a86aa92e301243d18e330f4a3c6c15389711b7e01e467283251be712ac4498df2a557021429087d911f22bcc5b949719c661b8420082a70f46009c3d28f1b0eee05f4083899b00223c241928d9107d20f946bc80850a421f645ba8b7319fa361c72680bd13e64a6c13a897123c535e640d87a314ee1ddc48c89b5095627c46bc85689c671e947198aed1bba3cca928c7a51e6701140af4e338f4a01143d18f1b14ee1c9c3bb928b049209344bd8f33031f063c5e58e3304c229ba719c15b1e76377428c8b7924a22d0a0c7c7a50f461ddc02282492556361c024897b049a4a2c53b872703220614387818f13e627bc46192ad1c6627240878c79085e146479d52ad8f461e9402280851feb3fd45bc52ab808a2abc5ba8d6d04c2056a954c93114693cce78d80450492080c4bd824d2516070493e8185021e176c5e58b2118fa3ccc0aa8aaf2016361c192839913e20da49f58712a4fb0924126897b24f93c6e284850107f23c6a0b0c04500fa12b47978c3f1892310467e8fd31caa021c520928b0bb62d345879187007605840c081df1525153625692ad128650ac2a68333162e2ddc954454d895a0c949558c97191631bc79782971e1e14045ba8b770a9a33f458b89db12ce014419a82d515fe2e344c282fb1442145470852ad98924aae6ea92a99e1e0a5a842c8eb210a0122953c6c50ce942ae3628a770e9a42aa8b0cfc116762c4c4154fb391da23cc77c487999ae21e20e8c553050a07447d94ed587f636fc1b68ce506763d9253dd02f129109fe0e0827f1012378c6018c0d180e33f472a80871d7607bc0f3846514f600a4022825b048929ee01c8115023244e4085815f15962a0405a80cb03962e2c39386f70e623b5213fc1c10efa1e2413f8e2902ba2ab45588dc11b2a07bc0f384650e5a47ec5418e99254e4aa47b1803f22c223f453d52a9838206d414a826906b635041e288f7066e0c12953c1c1055e00a213fc7890efa07049538029008a042414a815f04fe079a953c78d0f121df40e081192272044408585db15021c9c5c592a703ce2b5c6ca8ddd1d7630140af8807016a1ca476aced523914a9e393878d0f121cb43988807181a301c72a8ebb02be3b5405a91c8a297234446c82d49db7112400c8eda9c0342f43868e00a167147470d4e6385ea0cca5a6c04502a9235e52789cb1a0a120c4cf459f894e313224ad27507a3437c74c4337866e070447e88fb046e0eec1558045022a05545588a41162e36545568e4d155e33f447b88f1095a225479783f106660cd41df82f507a21e0c4bd928b0a0e2f2488043d1a14e426c1624337838223f447d859f046e0eec1558045022a05545588ea9162e36543f483370f461b1c4118cf111fa1b1c47d87e911e223ac44b85f10bde16ac35c90e90c5e052c01b84ad18120ba219bc23711fa0eec1558045038223c41e88897066d0f462cf823707760aac0e08cf111fa1b3447d87e911d63a4c2e483d1229643a219bc11502aa2ac47548d95095a0fc418a81ff0fd60cda1ddc8fd0776009c3c68809180e3aec6d98c0d1b1a021c47e83bb004e070411b88f1095a22547fb82a90fd60ba409343bb83820abc11bc59f038223ec47e88eb0a8a1fd446b8ee7136a260c1498297112a23ec47e8e950efa1e2411b880726b61cb42568e63136108de6018c0d1caa021c6c6815f02ba49d485980b70186090411b83c30776044424a8d0d169a2d0a2cfc1c111f623f452b8a510f1e225474a859f1b6942ce0af815d01860f048599278a54b1ca42f752a18e4238a49538de2a51713d4941c205049149e690188f12232042c088902e9d27357c749526f8aba146c28a833508863ad2652cc071d7630346ea8d8d010e225c2538c4d03de32d41998445098e0efc3a44999912e129c6268ca50bde32d45d184c7010e36340f781ed066611144cc526d96ee2de45bd8ea91b6636842f789490d0e201a811c3250bba252c6da8ccd0172312462087871caa3aa475685ef1722408a6c1c4a7196a360c37d8ca49b07225c2538d83196a2ddc6ca8b171d5207b407485f10bde0064386858f0e624b7a7b3c5010f2e35b446a94249ae70c9406a879719fa402c6c3824d04920e7433589f30ee61c3c6d48d731ecd130e19290b7098649927bec4d5012e36ea1dbc049019a0c943c584ff042e056c4048c03181a402c6ea83b7073107363c58f7d1012303472a926d24de07340af526f8f1648fc2488809181a39546ea92651d6a057c06391391bc549b67be84ab030d4996277936ea4b73d540cb815e9efb1e2c92d92651012070491f8c0d1caa37542b285110a2e3ad47be815b01960a12932c1c124b649762808284a4b71e2c08a8de2a4b30fdc88b93309a9723ec2008d4aa1930c9406690c8a47f127c91f525585b2003a925c14912464daa91fc4a50381) (ReplayFast.packedGroup 6 0x385c5bc89e91cf91ce644b873924da32d23aec8fb1875167e25388970b3e2a5c1e183bf15190e2e0548049094e225c1878c4d100e1f0c50e8999129206ac7f98c49266e00541c5808b007a036a39cc4fb09de129c44b830f101227a44a58c491882021c6c68ea90e1b1d24199430f912e301c6528c2e85d33ad49dd8fb2846f37b453781290186329a0c7c843066902a60c782ab031e009c11b81c1095a02a402488970f92201c5f88c07180a3aec520920d1366006c3868845089a4a120c7c237038212b40248897031e1fac98a8cdb155a2ac46e08d95162e3aa40f78335241a3f7c2248c090e1a163c5c08b8915ba38449018d40831f08dc02481c1095a225c0c7811702ba2ac46ca8b171d52437c0f78335066648347cf91311fbe3024386930e831f063c1748d2d015229743d181c10d8e24c43f48ee710461cec3ae871705c90ba611b8049038212b40548897061e0ba42c588f90e720e3c7f942e98092225c0e080a9095a08dc18782a3095a01140af84bb1562231c4698d95162e3aa40d482e8861f0b94018896102be26cc5208ab0831f08dc02481c1095a02a444b9125031e24c46968a51163a30744d889831dce1ee41879071199a218446388d310a130766378c1d18d92c760548049112e070411b84ad031e2944018912902be1ddc58e8ab0846f02a40248029046e009c47e81c1095a225c7f98afb189231046c68ea9148248344d98c09003a30d211bc237052d30d62258bfd8e164a125dbd28112e508de054804900522a5c11b8288960329149c08d14954716bc77c4a97912e2edc7018ed903563104623811102163aa46d085f10bde202400b87291502498a4edc8f91e01274e102852704e521468928d1717d230d448887cb1c524b1c330c0c5223102a605482ab0382198405482a3009212b444b804502be12ec56a83151562230c46788631b2a3aa45208d17251248344d98b8921b5198614b80a983821984054479d9736311c3a146618092225c2568661004e44bc3e48c07180a0bbc5f88ebb148216b42d785f11366006c95b8ac5118623bc3bd91b88cc312b402488971f5e011c1738809100e0e546248c6f082e278c4d943959caa021ca0542e7981a301c72a8ebb02ba057c75685f102124d020c7c7cb2362261c7ba417785e6425a054c2930092225c7d78288808f0c94811877b1b6900963d28045063e0ae43d18a770092063c17388950152206c72e8aaf2016009402383250a120e72023c2db05ae0b649888394804b0c7c3d2804500920b9c44a80a9112633c436c87a30572063c0bb8025008d0e568378d3b243e2ff41ca42e783820c7c15c87a50cc212b417383350d8e2c6c5cd88ca8cc301243d28045063e02a42c58a5710321982054c6c70151198617387a5008a1e8c53b80490152162c2ee81ab1a5a0c9447582db05ae0b645fe8e41072b411c4e940a98f4a0ae43ce87a3278202a40a381070282003c0aa82d9155e0c9428492f085cf1e9402281c105721e74256833516362e6c72e8b4d2782041c054418f83820fe41ff83250a1222542568b1482ef011447c88cb240e2ab47468ab30b561832054c1c105721e8c02480a90976057c44983251562257c58b84ad066902a653b86e50cc242aa023c04911f22c0456a920726220b5c5d6906f1fc1009618f80250f4a01140e08a770e4e1e8c0248107008e0554007807f155e2ab45cd8089028202a467e8e8d188e23e4559899524422cec5ec8ed3233a00044bd915480671e8c18f8a770e4e1e943bb8049031e009c15380330a421f6404292ab11f22dd45b98b771b0e362c51289bb0a024e2c15c854d119e276c2558f431f5626240c28ef9152e3ad2019c7a50f4629dc18f818f054e140415c80490fca206c551803302ee0b9c4288df321110b9e40b881b14ee1e943d185010eee012469d8d7917fa143c4198d6d16ea402c6c3839513e20d4c4da88c118b219846f9860682ef206c3d287a30a0205dc17387a50f4614040248df300f12a8e192803387f600cc0be82e705b634ec76a42e7996a42045514033804e266c17382e3006634ec6a886731e2222ec6604aa385722a8c074418f831e2bb46ee9250831f1e9402287a30a0229dc3938777251625ec124818f049928b60228501095615a45ba8b7919fa3774516927c92e323ac47c90b10d7d153628084ab1e1e2dd45bc8d871b6627cc94d927112c6176c1fe8fb30a9916d67658cb489bf23e40f888ca863f0c7c26f82968a9b21ec4a144df8f460c7c3d28f1b0eee137c2a680c9052238cc3d284df12e2153618f829109be1e8c3d28f1b0eee43bc5ba8b7716f233f46c38b171bba36cc02892b5255a012426f87a3063e1e9478d8777094e15340af889702ba16d43a180b712920ccc01d902e8a9b0524363879d218229dc39387a30f4a1ddc02485c90d821ff444a88eb125220d42a652b59e3601248778b7519fa01445bc8db31bba361c2da92ad274e1d0c05b80d923694ab61fb8f08a1df3c6c8044f7d8f461e943bb80c9052225c4719c569092212747198aaf02bd38ce1928cfd2016361c124839913e21dcc7be497181923fd226fcced063f38cc18f82aa87a734b452b8918863f38cc37087a50f463c6c53b8777009225c4956831f064a137c40d82a7196a2dd45bc8d871b6627c44f98d7107a626d44b08cf12576))))) (q (q (q (ReplayFast.packedGroup 6 0x36a61dcbfd24da159c23581ed15ae37746d9815d0d1a25225fece15100e11ac6d84bf581f62e425eacb6d0a3e159c70a8e1b16ee2de43de87c31b2a37740f6903d1eaa3d8a5c8c14923360dc25b6c51b1d063cf470a8e1b16ee2de43de87c31b2a37740f681ef207a057401c801325292d7e28b85671c2a386c5bb877b0f0e36548b9935a948f13f45234b4b9d663ffc5c8443b892612ac02488930876123414284ed15563a645878afb129231246238e551b422024120815e95f72bec4cc4b0f9126252c6da8c4904820fca57dc893108220fc57d8809100e47ec395872913523cb46654afb9126301c75d85f0955713f400e8a47992a279e1fb91168e0b01244498e991c222fd45af850d22c231046238ea91b42202440387610f361c142f8499991e223dc41546b19466301c6d989491296233c7d943af929206ac8f68c491882311c3e18e551d523684756815d0be220240459263155604a21b8c3f71f9e4daa0cad2ef00261cb40f340a9918628cc4768e80810700ec404880713d24bbc39486b1129500ee6068c071caa3aec0ae815f1d5a17c404580171a1900760248897015212a400e80830076009c1c582a7196a37cc5bb8b791b2a2c5c7548db321be0cd4199894910862bec1b8403b8106007401d80a90952012444b93070ad200c45bb8b79162e36cc19a838f1295020e00e80a90952012444b8195004e189c0ca8049112e02a4254801d004e0ba4370803b0f46293c6a384fd075e03cc04142e98f92201c70a8ccd23da301428c8513113e23d452089b3088e20fc7664195803a00ec05484a90092225c5f88c491292252c44f8a8d02be3cf455885190a262c5c19a91670886210c766401d815212a40248195004e0ba457d8c491baa00742b4473991ce0f2200ec049032a009c05482e915f631045208ea911fa00ec25488971fe626cc9068443108e00745fe459f91fa2ee48f6933d10124b4428887bb07831c1c50042e9832a009c05484a90092225c1748ced071715a45bb8b7916f629046d98da1136626c44a4894b100e202441f870711de1eec57242e9832a009c05480491ca233b42548897189a123c61a830f098e14cc40392d10715065605484a9009206541748897078215a2174c04901520654212803b0952225c39c82e90b3e0f043638ef30f463a8c287851f149e2924411828b18b6280c50389cd0e2e0f5c07c8f0901ce0dfa39cc89721190ba61488195015212a4024889705d20f065bb8b79162e37746d9833302ba0f044a442e9832a02a42548049112e12dc1428ec90482057c0d58ab1077e4fe20cac0a900920ba40ca93a7277202d465a8df31082291c6c181491de626620cac2e9015212a40248897032a0a449368568832b0ba405484a90092225c14893070ad22ddc5bc8b7b162e3aa46ee8da1066a0ccc2f7819502b90ba605480490e72291c4f382e8948f225c5bb8b791d5237746d9868b8bde0574345894885d30ba4145473985d202a42548ef302921ce479e80b513311ce60a482e91de602a439c84a90092225c263848f051613e427e8eb5161e266405a8c8f062a2b5401b8863060d2666363803b0f46012444b86751ed2338431785791eda48343608ea911d631044a442e981521ce42548049112e0c3c6268807098e123c1748c3525a214cc1c5c99916ce1a1c59e84431fe50ba6054873900920c3c40484a907160ba411f8c82871702a40248739061e201c4048761112e12a4626848f098e00ec1c5853316ce2db45ea8bf30f361bdc3f047398e720a424f3c4a9112e13b427c8567091e2cf45b385332432312472a8d8d112e0cd447c856703563acc0ae926f002a022c7034739815212a402488970e7230d493684b7098e123c2998b67167a110c2238335169633d239cc0a90952012444b873916ee2de45bd8b171d5237746d08335066617bc0ae815f032b201c7ef87290116065239cc0a900920a14174c897095212dc24784c709f22cf45b3853305d231246208c471b1a29046d08eff0669123e234846d06662d2c4d842e9912e252425b8a1d174e0ba201dc0a90952012444b803b091e279c39c871f0a3a37a4624473993ce00ec39c86e1091e02a40248a4701e600cc7c98b771d523da42bc920c948f123c05484a900920c9420b924f1891279e01d8ced0e73123c01d802701521ce43e4916a8e730124054803b091e225c39c871f1892375465a8e508e730124054803b004e1ce4728448f8076009c05480490a0231646a388970f92291c666403b815212a40248c6d091e00ec28084ef09f6279c7088ab9053a30ec85e920d174639540438dd502ba07b413293e48f3b045c47788f502ba1e744154c6d8152012462c803a86e3218c02488ef226241da01dc4a9112e4c1c7c98b7716f22c5c6ee8db3066a0ccc0ae84170e86459c00a803b01160dc262cc0a9009214044f3828a987712a444b80ad13ca105c6d98ad703dd279e44b8a47082e36d462089e7148233d2523c9e513d233d45238808986b1f1c47c91ec91d33eb447443af804e13f40798a031ed219d44e58c770c7202c41d74c2f8a4223e45f1cbe30ac92fc672a8dd502be2a5c01884f709d62c768c98eb4952f14649124a8d872200c2247c8970a32123c2b38f3d16ee2de458b8ddd1b660cd4199815d12961d0c8b3801505f204241b848518ace) (ReplayFast.packedGroup 6 0x2aac3988ee0932f16b42f3487d9292252c91088f5119e345a3bec10b052115164a4894b119e2662248cddd1b6610f41818ee31186465a21ecf551f36057a184cfb31d6909fe230894712960e641ce88ab099e10f46e1410b80f601241848893021603240af9129156237745cd877d0f123aa46038c470bde201c39487a08217012403d810b061209fc4498faf0a8909fe0e088931f5e23ec81b92071292124411e8c4904fe1a1e04392768613042c03d804910fa00a2085c07b010601241848893032a423434381110216265c0618491078629ba4cbc8931a1a2a0495f8b9716ee2de45bd8ea91b6636842f78949100e218439485c68d0f05746f18e2915621df43c4935b1d524a92184c07b01060c2425583af0ad20dbc11e8e1886130124449807b01060c2406486872252057c2ee877d0f122ac46ee88d3118e3aa460385ef100e32dc7b746f38092224c5d18c6f199626c44d4858f093e2eda271c14912621fd42a98e87061a335c7228437139a138c7eb8a4a8d0f2e0c53343098092224c519807b003a0fdc53d85530612057c0d58ab11bba23ac7548c0725b217bc4038c8f0d0e3f3c5554309946601ec0248a7b003a0fdc44980b501863f3c9b684370612265c7238aab0de61a2c7b48c070af24b447758e04955724c40a491fe94f700741fb80491126020c5348c350292299c475936b08660b5c7ed8d09192a3c54037830b1fb9299e449894923da312462387c31baa36842b28569174e202428a849f260128ce024807b10fb224c7d7446587ee4dac82e8f0880f701ec144438387ee0d3a03dc28b010601ec1428049112612ac1d7856906de004c5bb8b791d5229046d9838319ed01ee024807b01060a1423288931be612ac46988c70ad20dbc5bb8b79018a02e47548ddd1b663ab453d815c88cb1ebc00e804901f62fd41fb904520c21bcc31c867480f701ec1928049010637cc14240a9815220aa03dc07b05150ebe2558c830ad101ee1d7807b050911764498b7716f22dec5208db31b4225244a583ab1012201c46789e30ef61e1c216cae51351065628f88fb17c501ee024808300f610b428b8511032a38a46f1845d0f761f043c38a091401065628885170092044408583c308ca06541b78c5903dd065624e921d16863ad46868491238a230c63289471892311c72a8da102be06544044491929206ac62080171cd9119656b8d951b662ddc4a489470ad2222443e88c3243a20aa22ec15d1c52378c5588ddd0ef61e1c6ca8ea916f24d6c2b4872d0e5212740f385e91c222ae485e442d9bda0444085856514de2ddc5bd80db1b2a36840098809100e079c0f7877b0f0e119422e407b94ce2f5428f84910aca37b45378b7716f6044403d8d951b42079c4038a330e5a2b3c0e543af81f60124041801d07ee224c14284ab07163c240a48ca7075e0b5c475936a8107020c149808319da020c013801d00922aac27c84fd081a03cc7e790410262351457d8e51112612ac4a48c491882311c6ea8a411b4210b25c8ca03192219da57dc4fd081a410409880f31f9e331c64a936d20c24dac02f830b086e20cc43781d500b52aae0418286885b167c67b408381060a5c04181c1085a01244498aab00522bec2a2850309e2032438284bb240e44a456b88d3047e26640f784991d3115165288545003a102c2bb91cb096a1ddc3d48d11225202d46634afba06e23ec12081aa955701244498faf08590d364498bd92372230c4f2834c948f150421dd2d9192910b60418288815b387c40440838092020c21d850109f21e8c44980ad148e423427e801d085a3252523c8930956291c3458a4f18d61ac6503896119ed10b60a1830b07ee10b488b40ad8092224c21d850101061e8c358829109561d745278a0712c202b467b823b07e631ba358c049087613f400e8c950d620fdc5c884ab15f51a2e6ee8db31d761a2a523c4ab112639ec47c8c4918822ee472a80871d523acc0f68f7f1dc110ee1458083809210ec449808309da13e45238aab186a30ec846926d167a48042b34aab810613e42768049112610ec555808309fa10ec024801d192a0fdc5c88afb816a481c79e88eb0a1e4b62523c0830092224c00e8afb186a423427e8c95148e0fdc2a9830b02862c3e2608c6c95f7020c27c84ed0092224c21d86b115572aac74c8b0f15f625248f68c41188e29046d089b110121cac8fd4aab8eba4cf428b8b771c2a386c520877d0f1226c43cdc72b26b51ac627e801d0292325455583f7061610b625c8c6d04a61302041c049112610ec1428b63010630d461d908d24da159c263920481070124449828516c610ec3588d41010613ac3828b7915ae301c99e81ed1012201c74c872d0ec22ffc3f040839a82020c0248893050a2d8c21d842d0f36131c7124b63888a111c056479b8ace385470d8b7716f21d846ca8ddd03da40f47aa845c885b10a4216933d0a2e2ff42868b771c362d8c6ca8761207a2fb43cd4d418d620a140248893087600745fa84f709d61c145bc8ad70ace2db60f68b5f88d64812382cddd1b66057c1c8894a8d63020c142843b003a2db45ea8bf509ee13ac3824083850a0124449843b003a13fc27784fb0d62329c5af91cf01062d0a653c9310aa60fdc652d2d920bd1ac627d84ef16da473c3588eb498ef111c4d94c6d896612e421b4c598026)) (q (ReplayFast.packedGroup 6 0x18c298867b26221b84382ca5712622052370c01d00c6102c024807b0a6201140e0850709ea224c37086f302ae041c4af93110d371a6c81f46f395622e6c5208c4712822f6446189e5136626a424c8f028dc3012400e807b00c6102c0e0853109ea141c98888eb12b612bc2c086b1820e257c1a44581912601140ab8581156214b450c8a411d6a26a44b18fb28b0323b4449804502ae2ab45588e4d1d5229040fb920d251e126475a8fb312c6160482a467b855e0702298c06305ce0a8c216d12500f50b9e03182e705450fce8f4905e85d3070424c84a5167a14c2173c01d01f629ec024889300f60b9c3aa406380f60124031802705d20fcc21687a31a8e10b444984fd185e293c15384ab0ad22ddc52086b0885b224c3e48807199a47b460688d31baa471c99243f38092224c031802700f6007420680f307e6049428e88fd12923124547936324250fce031801d085a0fca02fcc9500be04cc1804661881a3f3c9b684371c8a12342558d77069d10b600e806301e610349b6842d00f632541588c6d222d10b603180f3003a10340248893004e01ec1d68353085a049428e88fd1c1a484a216c063003a103417490410f5e03cc7e780491126009c03d8d4713361f247378ca312c2281c5028a69145647fa174c04900c6009c03d82e909fe0c942168df3054d0ba6024889300c601ec33082e90ebe0cc2174c06305d200741f9466180c6351c174c04900f6018c013842d0092018c01382e900f5163e13e92388a8b2dd45bc900b1b660e644a3835311d63d9222ec1211a190b0e161941487e703cc370840d07e6017c64a43f3860235a44cd406380f601244498063022a14741f990d70a8a11747518ded0e0a2de22a2cdd5163a3f6222ec04900f6008c4498ba3181a31246378b132386252414e88f72532201c77c87bf08c50fce03d80630a3a01241f984ab075e00c479e43f380f6018c28e804908ba0ca42b2804507e600c222ec04900f6018c449845d006241f45588b9b1d52311c4a4894b11e223dc50a88e888bb01ec031904b0a02012403188930a8a473c99e83f388ba0a72031c049112601ec1f980630cc212ac4288ba3189231bc90685ef162625244a58cf710c2227c3858b8d1702312c2c78973018a13dc1b7466180c601ec33d8a2d0cf6018c024889300f62c4c4a4894b113e198408b88f51df237ac98246618092224c4a58949113e018c589807b0cf619848ea886110be2a345bb8b7916f637545208ddd1b42057c024807b00c60fcc02280c5053a1bcc404870719b12a3602488931292018c589894b113e01ec33d866123aa2184982807b23ca464a330c5210cc119ee03183f30092224c03d84fd09ee13ac58e8ba3181a31246378b131292252c44f8a8d165e19ec08b88f502b63be46ee88499d6a2de4991467b8092224c03d91d510c2217c14e9299100e332c5b187bf0cf621225b1c80919ce336258ec4eb09ee39546ea932316392cbe03183f3009201ec54691330a4213ac27b91611d32124c79e406387e60124449807b0062018c1d9c4ab240e057c428836f1e7a2ac45d18c6f16c636542f789b107e221844b7406387e601ec018801d07ee01244498c950616018c57d811702b62e6c62389491cf623d425c894b113e0ecc41a88e8897312e499c4afb86160fdc0a389e718da0dac2a3916c87e70124449807b075e0fcc27f8325129628b66248e551baa464c98243af912612ac4288ba3189231bc90685ef1292252c67b89b11a721cbc43088c313ca12444f18ef9075e28b47d44851895639540438dd502ba07b41328ea287e721441f9807b022e0124449942900f6045c02488cf118637ac03d81170092224c9828ef911ea46ca57bc1171bd92b3e3ea86da885b224c3e4842d23da333498288ef11ea233c77c43f390a200741fb8049112601ec57b893115f61b1c56785650a1e47a46478033053a01141f984bb1892233c461894919c23da433a91d50c5e21546d24acf80f62de46ee8ace95f7214457b8931003a0fdc024807b085a159428791e9191e29ea216c89316ee2de45bd8a411b6636844a4894b10121c8440388cf11861e1c4f1842c95ef01ec290856516f237749198acf9e660a72428c04900f61404428829d05d3224c3e482e923da333424988ef11ea233c555d1cf1055214628080fb003a214453dc93107ee3254784814705ae47fa428c501009201ec14e852111261f2c42891ed199a124c47988cf239e02a2519c5db1d6a061476246618aca28cc5bc88d3118e36cc3308a679a2e3b8c5974a338a4215945bc8db31f82252c7718661a28219846f649d195ee21062898564871734ec1fb8d51076605341b680ab213e335c722883313a210da1bbc37706f24f544194237915e4292041ccd71ec901ee03d829300f633b4024889300f6009c041823709560e2a3bec46d1d6a2cf477c8b67130a14ca248c967093e33da11bc07b1ca1042e3c7894105de17c446785af0b6239dc760407b82160a5c085807b010601244498237092210f45d18c491292252c47888f7052212ac906935d0d172104474443d9caa375421e92be8923224c2488b7924ca4cf42b492bf093e10f474c8b9b188e151211bc049112601ec041801d0efa12ac1d7935d0ad20dbc0c183f716ee2de405a80b71b2a3aa46ee868b1f9e07b42f78ead046e) (ReplayFast.packedGroup 6 0x345c88c81548d8f44640ae46b1803a1b74013804902fa041c096902d256643fa34dcc071b6630346ea8027009248843a191d923691a2e27f85808cf747cc777465f803a1b140388ee4863b140465a8b791bba36cc18e4621a02a2eb22dbc8f90f8e31922c0c3251ffe3acc2c58e071a1a2a042c08c7b0b6e1dec97787c118ca333440388ef0ff2300c4e4883d201639a22dbcdb51012300c6038d871b6627cc4a388390ff1162e062815e8b0310b46868a8125de1f046328ccd100e1fe460188391b0e27b2216cd2110110c7691085a70e863acc073c15f1f36345a03dc4a7196a07bc11d815e80c74e1c8e44047803a1b140fd865f0c1e164493f401d809201ec03181c101ce007418e842d008e0aac47e812511264c544d18aad15622e6c6e08d951d5229046238d151f3e3c4c66488d310562f5c62b90e11d32264425281ef089a26ba023c063038201244498047063a1e8c073801d00f6009c363811505464c545568ab1173637046ca8ea9188e49dc90685ef0af2160468a894511a6231c3378f690c5e03f400890e11d3220ac2db88690e7116060248063004e224c03d801d262a2ac475485ef0b5648342bc831d008e10b415187e90d8e1e8c07388eb0d821ae4317814b23de32fa216c31d003a018c03d807d05550c76024801d00f6224c5a0804911260c7403d80e7003a009c08a942923662e7c98a88d3118e23dc3df87c515623be47548a4108c50c7603d8049003a23ec4a7401d80c60c74155831d004e0074031804700f601243e4912f180a2904216837f11d647e21bfc89313f212341bf84ae885b012403d831d004e44bc6038db3112639ea18ec01d00c6011c03d8049085a1e8c52e82a3008a0c74449858b0b01160e3d882428a6307dc9a9431d803a018c216804714ba0c746968d5d139a12bc4fc431d808e10b43d186c70092018c0e08a5d0546039c03d804502be2ac4754920d0af2224c2f785ab1b2a49dc5cd8c4714822ab47268b1303563c744758a67140e3da418e896123de003c4d48011142e286488c91e2885b01ec892804900c60704073804700f6007444982e714a224c485a848d095e30741bfd0eb13610b9e5a38754808f018c02382ab00c607040248893008e009c073832500f644bc6018c0719fa361c6d98ebb128244c417385090f1e407c05e88dd069b34343fc42e780c60a7a085ce87105e20b449940478092039c031807b064a011c15180450975011e449804681cf018c0e0807b003a012420580e7004e03cc1738125053e23f408580e3198e44bc7e787c9181a301c6008afd151e2ef46c586970d2a16bc1818a51042a34442bb87a923950c0e522852f03ee289413a8f53115a06dc8a48c7e8217039c013804905ce23f403d8063053e04940e083030556224c3e48eab0f1e40ec6018c07180a233c4618cfd177a36cc75d8a411dba1a5c34a85af069a1b6c310810a8607039c03182ab00c60704024889301ce009c03d87d905ce14bc14f88fd024a3aac81d8c03181a301c60088cf11862bf45de8ebb1b163d0c1398f3922620614244858304063c7a173c0e701e6018c00e840b242e416a0b3c99b02ce3fea073c07b00920b9c181803101ce23f490340e780c6012403d82e700460c0c528801d08164c545568dc1022a0dfc3d186c705ca1fa48e58a03104615dc4e687170a1e3064073437f8092018c0e0807b05ce4c545588ea900460c0c906857914a200742058ddd180e2024157877701f62e4483c4303809201ec17393151736311c4de82e700c610b4151807b008a0124011842d0fd2018c52b86c703824c545cd8c47156229047548aad1c9a2abc6c381151126481c25d8303075617bc47588f7119e2e542d58ef90d7243a4317814b182200dc4c185c7135226c437d872913c6279424c8a451d49039e78483a9191e039c1a9837f078a18b41788d97068d10b6024807b262a2e6c6238ddd180e0454390880710121f143c392a10bb60c0c44491c524062752173c06300f600741738031085a045c0ab8ddd180e44bc3d18a5d0a6216068e590b48a63012403d82e7006210b408b815715623aa490688931736311c5568e8d11f2265481685af1282228c345442d803a018c64a840b2622051c34d42e78dc20b9c216853100f60114024811700c607040ab8aaf19fa25ec5588a411d52365400e858114ae42d4449920d091a3dfc9448ac51365160608b81c1008a055c5588d95155a393447c87d91bce1602216c42d05cd1606449804502ae2abc5568ab1173633f47268d951d522904623897b24ee17bc5ec894111864a3c379897b1d6a3be484c85b70b6649f2173c67b003a018c988870500f60b9c022801d00c64c44205858102ae041c34dc95f0d35136e4dd82050a4e462426d8aef192e25ec12184a31a9d16062c08049112601ec17380450dc2007403181c1155e2ac45cd8cfd1482311c4bd8bd91282230c64a928f006e126484c805126151606024807b05ce1b8400e80632622102c0e088eb12b612bc35888ed112601140ab8aaf155a2ac467e8e4d1b2a29044bd9277251e1604379c527040a09b40f182428cf701ec17380630cf51b8600e80632622070403d80490a62011428384f50cf61b8408b815715622e6c5208c4711261bcc52b90b5091a12bc4d9895b13ca23ac4a046f391f21bca370c01d00f6))) (q (q (ReplayFast.packedGroup 6 0x10c2045c01d0be619dc0248171003a1b7444a804f0eee1bc40e884ad225220246da8de3224a022c6068c070226021c6c68db303de0cd44a48013108623bc81741d18092007436e8895009e42340e08049009e225400e86dd0eee209c29e855303a2041c0298de1100a1ee41dc8a6b1dce1d1443985e08773154c723874512a227dc52541d1838212a4024804f112a1ddc41387a918860dac14283b91c8e1fcc0e847a980b221dc2f083210fe610d40e846f18092013c0b88895003a1b7441386f1095a3a544048de3224a0db46068107276639540438dd5232a01ee03d83f88de301240b88895009e1bc4385ce7f1d851bc6024804f02e2225400e86dd104e17e42fd84318a7a04f4218453d809e007457481171d4110c61b6800d0016310c8ca88770bc20c8437f8747086211e429e417182e216ac00e86730cea16442ca85f7241e1ddc027804906e223f43788301020e04ac3e4914f10091bc63bb8809180e2ef46d986f082e3007436e85f302e2013c33b877726520fdc7e791ff00a63252378c04f009202241b888fd0232063c34987bb04690dc60068c94842f04641b88091042e056a1b8ce7f046b01244a4894710f6221c11a418f91fa046434b41718b56013c024801d0f8e23e40c7817100f20c0408390130d2d05c6027804911f21f1c2d58170831f013c02488f90f8e16ac00e86dd02e3201c6038bbd15661a5c083811906e1013e024801d004e1b140b88895009e02d464785cd031e019438586f111d6252462491ed1caa1ee40ad81071ce51bc600e85cd0de11c2e00e86c51c79063e02780b5009205c444a8027095a2b5418a912902be177444f8863209a2ac44748b17031d1bc6013801d0d8a1ae4a1086bc809f01240b88895003a1b14027823d124a164c94e9084847b0124013889511d625246238da118923634043801d0d8a071431786a70de2183463a91ed101212b456a87bd0f8607bc19a823d0e123b6a378c049112a25246238da1188229046248d8d010e007448f81ab095a41c440481ef066a26cc8c187bd0e0e08f476d404f82e200743858737009e31d43d48171003a013c63a84ad004e1bc4024889515d2307471491ed199a3dd44d98115113e217c41f91d4809f1c2c39b862f0c5a1bc4438801d0d8a16442ca85930e02003c41987ef13261b04027874a90e31c2c39b862f0de201240b88895004e00743628f690c0e1ddc48f91291d2a12b43fe8db5183a2ba401889b117924774461882d90be4752385c6f1003a1b1438546f182e21bc439b8049112a009c00e882d18ea12b43d487cb004621c23d4c027003a1b1402487a91ed21ddc6be8e9502921b02416c049112a009c41687cb0046197c25688719e02201c7148ccd183a3dd447688f3181a043c4d989891b1a20fc41ed077066520b600e86c50c0a1ea600e86c50b22165497d91650d811cde317862d003a27ea378c049004e007436286f10ce616442ca92fb0046457c00e937682e3007436281710e6e02d464780670b9a1abc3bd878f98e624923bdc01d0b9a009c3628c690d7a1ee43fa81471fda41f239bc171003a1b1439b937b12491cde0b8801d0e6e1e3c317875f175a1dec444478f803a1b1437887ef1afa1ea239bc171003a1b143d8870b8de21fbc38083138b2219ca0b8c01d0d8a009c0b88c8f00ce173418986af1ce61c2c39b8701003a0962385c01d0d8a0e12357c01d0d8a40a2189c14700fa05120b8c01d0d8a05c40e2862d0c5e1d7c3d886a70d5e2eb412c86090eb616542c982b78e7a003c419831300b5071600e86c5004e4a9c33985910b2a164c494807d25f645940e241718e1600740b8875f0f620adc3bd90f318d11dee00e86c50b9217d41048f68856f007438581710c5e2eb431687b10ebe1b1401382b7105a102c78482db05b220cc8b2877a856f05249b582b7210d05c600e86c5004e1bc433986750b2216543da92fb224e05c48af470b803a1b1407d870b107a24942c987e70ce645a4317878e907b1c2c07d801d10e218bc3af87b1175a20f4444c01d0d8a31a412c87ef0eb521c607d801d0d8a1bc440ac7ef22d21ea684e87008e171c2c013804900461ea4444802700921c2c01180fb10e2007436288150c5e2eb441e825921ee31a241ec01d0d8a17242fa883c90e31ec44384889804e012438580230ebe21c607d87a9102b00743628675184e1eba385c0fb003a1b1440a87f50e0a1c2c316862f10662eb42c99089107b45a47b4470b803a1b1438547b1803a1b143d8481580922fd414280fb003a1b1440a82890956147c4168e1b0eee0c5c6708f690c5e1a9c35789350b22165430088710eb6003c39e805a905b007436284ab0a3e386c70a87770f7231a42fa8f68902b2fd414280fb0512007436284ab0a3e386c3bb838519a230aa3d8c62d0c5e2eb42e947a992520b6c00e859307ee1b143f38d0922d21e3e5d690888ef7172c48d475f803a454218bc01d062e19da056c325128e31946248c470f7e1f1472a8da1232602b212fc501003a1b7401387b90f9e1f54411877724fa023c6a7929104be07923a1c3251d0233aa35bc6b70ac91ce67618bbf0d251c2e9e986f08e0b00742e5892b18d11bce2968eb48dc30fec079801d1c85167627f83250b391b6e192852109fe15945ba900b073a0af45088b791b663774355942b11e6) (ReplayFast.packedGroup 6 0x17f409588950956007436e804f07f604dc2f6817d061a0db4542412b803a1b740278079081a0c0409581310b2a0b6493586728bfb3944030c061003a2ba42fdc8070bf230321c5c38b23fd17e60278117266d17de43d8887105501ee99191cf02e2473c4208e9880c3013c0248061112a423403d4487888e389203dc04900c222540278487095a30d42a98013181a31246378807101225242d3894b13661f043dd88ef0e0e20fc78b4013895a012444a804f1caa021c6c68dd51d6605740af81ef0666041c086801305e2036c03d8e86890f012444a804f038212a424391ed100e385447788f5181a1214927454f895212dc2b4846d098e14cc4c88be516d1121e0e084a90092225402787c7090e25245dc8c49188237545208569098e26c44d9846d0a7b111c9024487838212a40248895009e23bc47a8487181a31246378809129626cc41f89e311d1121e027868d266d12160248c07180a36cc520894b136620fc1b8c4c711d2279427d877d135501860278049003a01841b888fd0232024403490050f821eec0c78ddd1736301c62382419d86251c43d88870642176c7a38288831f013c03490050f761f040248091200e102c08c88fd003a3acc7fc8aa50482301c6d98ec3128e21ec44383211da6421c2ed92210e06331c6884069809e046402488fd031e1f043dd8485155a37745cd8e8d180e311c34988091d86251c451887b110e01a2242c04f0092063c3dd8091023223f400e8eb31ff22a941208c07177a36cc24386928483013c3e08e05051102460278119009223f400e84ab1faa024412087c10f7612146068c4918de2024761894710f6221c058832118ba176c3838d24890b013c04882410f8212ac08c804911fa007472a8087151e37547598ff9267a3a8c2b48aa50a220ee45c98e070b8a023c43483c887730ee475a4241a00a013a048c4ab009e046402488fd003a063c3dd84850a7a20242a78947189239546ea8eb31ff215a40488241154a036a2a7c049009e14f440484ab1146153c6ee8b9b16f2311c2b48ec313d221ec44388e88a9f04640ae453d809223f46068c071caa36cc7fc8487812208d2242c04f009212ac08c88fd039e1a4c43d888717823a3472a80871baa30f46008ff9267a3a8c2b489471012090428881d1087738941dcc44503dd063e809818e86e30184027843b06e21f1c1dc443b87ee291a1dcc3f709563854287843a86e30fdc2a992d9003a0dc45d6800f04960b64370936a80c3013c03080af842e02bc60683b9086b013c33e88068773012402788fd042e02bc6248947181a2f04045888710f6046400e86950f821eec19085db10121e24142432197263be42e288a50086057472983c8842f0124045888710f6013c47e853d06421f043dd8217077231244a388a300d323a40348d16877302bc0274321809223f40c78bc11d1a395461e8c011ff220140488763046902c600e933d0a2e2dcc6e08bab0796229476940af82324cda045c04f211a0122030c01d03f6092c9b5813d02862bd2017c04f009200742d5808b0c220ee401786dd015e1f244038c07177a1a3c34888fd11f2041c1fd817d150a018405887411eca153c43b832087b323f428e8bb8815f00bc02483b9112a022c30885ab009e394425680af11fa25246248c3d1882311c6ea8e8d1482368434789b30f821eec14983c1896e32d499e88090a22111c1e040af8772022c0178e51095a007436e8049112a013c1fd8137052605f454285ed01620c32017c5f70092013c2d5808b0c220ee444a81cf005e12b461a86f127660fe402780490b56184444a81cf0aa61bc405785fd1ac2310c4188d98815f154c02483d900b221dc19085e1090e121439f89510506292c53580af139618e20e7c8fd02321ce2017c3b9038212a402488950116013c00e85ed005e073c2fd870b00a602ac007891f0b2a18e44189418839f073c2fc920907d9073e00e805910ee0c842f08435039e1bfc3a8873f050a1ea4055891f18251ea6186828306da08a2017c049009e0ee444a81c1095217b4045802f0bf61c2c02985fd0bc220c466045fd8c2216ac02787450e7e358445d85fd14951c2e1fa86f186da48222fdc3d900b221dc19085e1086a073c39f8285050602bc114402f8116012402783b9112a070425485ed005e3a1c1f688bf198117b628785ed0aa517e6058813d1ec900be00e85f90bf6016443b83210bc211e484186ff050a00bc684926a8773022c027801d07721b7403c840d0602014c055800f05b249aa1dcc08b0c2216ac027804907720fdc2fb808b003a1bc45d6813d22fd1bc61fb8fcf26d6014c055800f05b21b86742834a8bfb01243e388f920261a3a2fbc08b0c2216ac027801d15d2045c2fe86908a7b012402783b991fa04642fe869283a34cf402488c324ca20ac74c91cf02e3127c2b4408b82e2022c0e883b888630fc44c843b980922254027801d0ce619d42fa85f70eee1c2c37041d183a2022c0b8804f0092449444a8c35095a007433986750b221ddc8f88e951b6a20246f183b9119e303460381131186021c6c68db303da0ccc2d3846f20ed07460458171038212a40e8801d00ee070402780490ce617d472890f50dc10746045801d0ce616442ca920f02e2012444a804f211a01240278171112a022c33a8777104e007433985f70bea)) (q (ReplayFast.packedGroup 6 0x2ca0e8c4ab03a10bae00e82390b22059c16185f3185600360068c128473059c161801d0472182a161c04900261ddc64d90cb1012221c6068c071caa36cc2c58fff1d660d344a342398b56059c11c81cf0c2219da0e7c119009223f400981cf0d2621ec4438bc11d1a395461e858b1ffe3acc8e18ec0847301240098167005e19dc09c855304721fcc3a38745056e085e31c8cc1042d0ade49388bb149508e611c8241056e21bc2f0800d0c710ade2a98d6084830c2c66b85e0847320c449388bf0bc20c2c0a18c4282734e0c09c85b6842f087414141d18d1613fc6ec4167803a1b140b381d100e62eb430091650c5e4e1c30c41d18262063e00e86c5005e16442ca85930bea4bec3ad91651bea1aec15b4167803a1b143d8816700e645949c39169254d059e00e86c506be183a098c01d0d8a42248b48047803a1b147b4402f9ca200bc0248013026202d414281d1008e04c4142802f002600740fd86c50ebe1fd410b866d02ce23ac0c742178ebe004c0988047050a47bc024802f0382108c00e81fb042e1f9c49242178fea1c1400e86c5203a459401591ac826300bc024801302620a1406481d19ff237745cd8c07188e201c40487c1127904c6023802f002600740fd86c50ebe1fd4098806302ce23ac4928593031f422430141678026032400e86c518d225d42e4815b280e391a098c7f50ebe00743628131254e24949db9168826300743628c690d7e17248b291691841011e01780490026070428f8131008e02d46428284826341ec84583910b6d018e00e92a6808f012401788fb0026070428f859d003a1b143af828521ae041c031402f9ca200bc0098049008e21ec4438285019204c4403880919fe1f043c485db238e3be44639133128d04c600989f51ca1022e5d3923480d3145474c40478092004c0348949008e3122034c02f0092004c03487c10f761a3414280c902b637745cd8c07188e20245898789238e176a034c013100e3034023ce55264100be0248013003a07ec362875f029200bc03480471252164c30485cd271e1d0c7774047803a011a034c01d11d6011e63a8046809f00743f38928805f0074362880f0292071435f831325f5004e027802f016a03cc97f8049009e00bc05a80f300d222540958c8f006e022c76b8ad5062a30d423788eb11de23d489485dd20ee154c009904d107e31bc67a802882573fe45d88ec2811701a4024802f01e6225405a81ab00d207042548049005e03cc44a80b5009e23bc47a88f901161f04346815b156237745cd8a4116f2311c25b85690a9e252c1b8883f1355022e04581c0815f3a1c1868319208d022e024804f11ea23bc03484a9112a201c70a8c0d090a0baa034c02f01e603ec04581c1055e022c0e0802f01e603ec05a804f0092007404888fd02323fe40348ddd173640146038c470f821eec7a38ec3128e176c43d88870641022e01780f3016a013c97f8049005e03cc6478037016a013c00e809111fa04647fc8aad1bba2e6c10b808b1b823a345bc8c07188e21ec443933d128e074421a88e90d2a22943e0910907910246647801d00ce0c2c1fb81431f960fdc129932b07d500be0278049005e23ac0578091025604c402787c9024a00bc4758049100e301c5de9005053e007436e86950c22102c49c90870cea19cc2c885930f6a3442098c091005e013c024812b038223ac00e8293031e01a408c8ddd173640146038c470f821eec120412b805e23ac0278049026202be44a829b012207042568049112a00bc475804f052641c44a491b30f821eec6248c41021a044c0438a4103da07bc4d8847325f9024601788eb009e012404880af112a12a44a48c491882311c6ea8a411b4204ac92b8e5123da26cc3e087bb078104ae017801d01221b741fd9043075a2a141f1817c815f0244017804f015e04ac3e4851d1b3e04ac024802f012202bc00e86dd081a01e40278e6f04720bc41a7848d21e904ae048812a815f007436e807906020fa44cd82d91b21024601788eb009e01240488895095225245dc8c491baa15a42fc908d098e012401788eb112a25246208a41009e30d4247853d1365024602780910f9217ea048c04f02620244057413187ee00bc00e8f09075a41148308c9505ae0b6c1ef83e306d62eb49118833086e21bc23d805a80e3007425284991ace3a645ca882b0b8a187c31181b5058500d6002912c805f013c09887c9009200d40e0912f181a301c60280871b6629040178895095a41c42d38f75186a33344d9883f238e3174030d0df086100be024804f026200d48978c07177a01843e4801d0dba00bc03c8301020e0a7c03888fd23da319434a887b110e184445182590cea1ed44744071803a1b7403c830108224c444ad84af02cd00d602781310f9201840248035225e12ac70a8c07180a14746d98a4100be2254838869b0b4e33d466688ef107e23a202fc01d0dba017a01ac131009e012401a889509520f64030801d00ee1b7401783fb02fa266c63a8070806b018400e80770262013c3e486dd005e01242068301020e00d428e88071c2a3034603848d151e36cc7a541f9948a3a6201ac01d0dba01dc2068301025a266c959807105b207e401a413180c20a4c2fe8061009e01240958895026223f483889490f821eec6248c41188e37545208da1078233d2098c04900c2) (q (ReplayFast.packedGroup 6 0x3034603887b110e231c0438bbd0d2a1a5c2d582590c1a1d6c3938ed300e200d2070c027009223f409280130f92147407092390b1e13f45ba8b7316f21adc67e8e8d1b660d5c1c486951e5208d2070c027009223f409280130f92007436e80f12129011e0158057004e1f2400e80790dba1004072813102ce042c0c780ed01c247ac4cd830b20d2487c49385930ba642241048046831f007402b86dd080200ac07280790262282c09692b3020e009c3e4912f180e2ef4339861121fe1a42085c02b00ae009c3e480e5003a01e4200813102ce44bc6038bbd0026063c07691eb003a01e4200899b0616009c02492231d2e15ac085418f880200ac00e80790d61059e00984fd1b4504c60248027225e301c6d98c0d1baa1f2400e86dd002603c414f817d1b464c8c0838b1309ee13ac75a91c722b9039602b802b004e1f240098049038239bc27e8807181a301c6ea8db3260a2c4c8e3894918ca21ec4638ef880af00ac0c78056815b3afc34a405780ae00ac009804903a202b4022895c815b0074362802b00fa02b4072862f175a059c098860882cf00743178bad0f62164c2fa8925111103963d7801d02cd02b6015807d0026007402480ad11d6073c015807d033a0074362807d01ca31a42e491690ce907460158057022a01f4009801d03821d7c28e90d703a21ebc0b3c167016a3bbc3bd91f712490746009804909fe3f645bc8b7b1b66368494c872110121e1c3d041678f5e018a02bc02b00ae1f2410b4057809200ac009805705ce0abc498801d02ce073e31787b1175a22242fa8131826217347774167926200740b380e5033b02d43bd8eee80af00ac02b818f8f92201c01581171bc1015e0e0802b05661d7c00e80571262059c33d80e482cf2c3463485c922d1039600e86c51029015e015802f80260b9c024402b805e004c024802b004e015c14984ab01ca13f46d185690f821eec5bc8b7b1b6636847a387a081cb00ac1434057803a00ac03c86dd004e00bc0098049080204dc149828702fa12ac27e80b501da03848f58da30ad201ac185819d0f8e15141298e87064a249c69d8e470ba6011e538875a8057004c02b80c902ce063c02b8167039e011c00e87f501ca24bc01586a918d1039600e86c500260324072810722ca056c2ca8ddd180e4a8c40440e58fea007436280130092407473988eb01ca24920e7c013019241fc4038f4720421f0c15b41af803a1b1435f86a31ce5059e0098057009200bc0b3804700ae00743628149005606bc407402b803a1b1401780130c5a18bc49786630f6203f45d6891b21121d6c01585cb0e2e3e9a0d7c01300ae03247688149003a1b1400980490d7e39cc4b8892901cb1d0c9c740478026015c06480e5008e063e10b8ff90f821eec6ee82b7180e3d1a023c01300ae03240238c9f00c5011e00e804681cb004c02b8049005e03940b3c167005205a6255935c82cf004c06480491f921424a038580828b08a413b40e58026015c0648ed1003a0394023c62f0f622eb402340e58292007436280e5101d011e00e86c5005e063c0239089041104e600e86c501cb071435f40c5803a1b143168a3d0d7d015e0248013003a031405a8eef006e015c072821711fa04647fc812b0f821eec5568b9b10f6221c6e08c472386345c7698bd71752073c58586291c960c4c77e40e5803a019c36285cd028a04e202bc01d018a3bbc03380e5016a00bc009830b0286059c16182171f921ee42a9819d035e015c0ea821d04a21d6c38b816926b228144e68a2b06fa310a0b4c16903a223ac1ff906884a3007433485d2843b154c4188927133e310c45e8a4a835f0944141419d80ce174418c41678286007403386c50b9a04e635789151ce503160248013005e059c16180c5035e085c3dc87c10f7604e43e388fd02d20c5c15b87030eb61cf439d819d0c72330410e82830512152c211825708a632c20cec8b71176292c0ce827904ad0ade02480130bb61e845d885728273059c10b87b9018a06bc1618139062d085e0248013100e30346038e551b66162c7ff8eb3162634343fc8c651a3247b209cc049002600bc0b381390aa603140d782c3056e0bac3ad873d042d0bae38c8639043a095a15bc553005e20c449382b7117e1cec3ad899f0e3239149d183f483a301240e88012818b01240098167005e00745d68089018a23f408c8e2902ba46cc6f187c10f762ac45cd887b110e365462387a1238608d438481cf03ce08e60208ed2818b00745d6821d005e01240098167058603141928029095608e498681ee84732b5c6ca8ddd16ee057c1c88568818b00745d6813d0092004c01781390aa6087404482390f724b1c6668e2918ca031443d8887022623bc760423980920a0c14481b3095607b456b8d951bba36cc602815d128e1a3440341af805e012400981670586007411c85910b2a164c17588fd06be401c8f881690e020dc441989930e96075c007821d04ae0a240d7845308ae108c1a843718092272c1b88423140a0f5c4c0845506a10dc65288a0282d301240098325245631946248c470f8239546d0858b1ffe3acc0b4435f803a16ac2f99093039d0c4e95783c885d7007411c85930b2a1644024801302ce00bc09c85531a760bac306865d0e020c64007813d043a0c4c13b887910650c661858143175d0c4e09e821d06f6) (ReplayFast.packedGroup 6 0xc40648427064a05544a1810711d60cf2018c049002a225401384a900260a44006801d0db23bcc411802f149e140465a8b77162e0cd415c8047033a1ff42128f08805f005401380130522007436c8ef3104601240068a6302ce00bc06484fd196a2de46ee8155020e04e431688330b9650cc360886d23922d6c668402f82ce004c779801d0db2011c0ce91c919c2334486c883303ae462a00ac013003a1b643d8807114ee4e1c09f9165175a35ba006c0130546004c145800d0952012400a80f1005e03ec05a8895022e34740ad88ef11ea37745cd8b79188e4c8c25b85692006144c27b8ecc805f00740098cf1002a007477785cd00261b640179091278100be009801d002a3bbc2e6943301ee1e9436c8d970cc60bb200ac0130546015c017800d0952012444a8627002a004c3d2801d0db20392017c01500261e9400e86d91ef64f0200ac01305460054009801d005e015c6788030811f012444a852111f23b2c25b4031801a012444a80130f4a007436c88231a8e0a7408b8131236623e4527402f802a004c00e8d4700ae33c408b800d0092225400987a5003a1b64411829d0062293c8d9815d0f3a37745bc807a802b004c151800d004e004c3d2801d0db2051c145882300922254254802f0046495c08a8a4f16ee2de458b8ddd1b660cd40aa83ab002a023c05c939a811f004c3d2801d0db2051c013802f05160454024800d053a495c5bc8ddd02aa22542548b77162e0cd400a8e6316e6370428e804701b64eb404783cb11d606748a686c0833b007400986d90b9a33420a3c01d002633c2017c00d09520124013889500261e9400e86d9005e109c0ce893119e2208c527890516ee2c5c19982f1185a051c41b8cd31ed10676024800d004e00bc21380570952225400987a5003a1b642908063096e18b45bb8cf1162e059c199892910660bc471085cb028e33448c24047802600741279432805f004c3d2801d0db2018c317873719e250cc0b38f6912524704360400d80260a8c02b804700261e9400e800d005e02d407880fb1dde019c0ce81170262056c6ee8b791d4614845278d32833b007400986d92782173467885910c0d042e009802700fa1fa2017c0130f4a00340388d47003a1b6401780e58fca3e0a006c057008e004c3d2801d0db2003405a80f101f63bbc033810b0b9a0394634807d0f1d042e00e80130db2045c098815b1bba2de4751852102fd039600e806700261b642e681470d5e39ca006c04700ae003428e8ea316f237740098d47262a015a006c04700ae004c3d2801d0db2351c00680e5022e042c0c7c13102ff293c6124167803a004c36c85931ed104c602484ab09fe15a45bc8ddd1b66162c7598fff16260d34915410b808e015c024801d00261b643ec852111f245745bc8ea281cb004c00e819e801b004c00e8cf1001900be02b81170092011c00e87d90a4223e40178ea303ea21ec4438b7316f23a346c58ddd156626545128eb3115a3b4a006c0131a8e1e940388057022e0fdc02480470956007436c88230062293c0068bad02ba0db46ee8b9b16f2311c9918ea30ad24884287851309f6430c75a80e190f6221c77c400d803a004c36c8f69185616440064031809214845318ea300623d72038c013003a463a02bc0130515011e009829c805f46cc024402b8522004e024801300562254023802f0f92015c256912f20e2085c7ba89db199a303447588fd11de23d44c1832511a636346ea8ef900e21014696853914a2355467980c585e20cca038cda3152e4c7202bc047005e1f24009802b038212a402b81a51cdd015e023802f0f92015c6068806805f011c024801300562254013802f095a30744d980c5181a312403892991012400c2508d12818b39546c6839502be0cd41c78ccc80e301240158895005e12b40238013004e30744d98c0d1892201c94c880912961efc383832517dd00be01380470092004c0158895038212a402b8c4918de400c4a4894b118e01c401791d510be26c2038c02b008e1edc92b4057805612a402380131baa15a44828bf0808f0124009802b112a011c25680571c7e01c40138c35018a00a447e907112921f043dd8c491882311c6c68a411b4226cc4d88f4717960aec62f8825057e244c4c840c580e2009c02b802b008e12b40248013112a059c27e87bb196a2ddc5bc8b7b148236cc6d089b1200625246648f4715c901c602480130056011c44a80571c7e12b40648ad526ba0eec0144057850e015c0238289042e1eec3e0802b095a01240098895018a18ec6068c6f101233d43838bee80af011c0138057051201240158e95095a004c44a80710ec203146248c6f2006470c4a48cf513621c1c57240c59caa3d7c0af4071805612b402490711c520f0c70a40578056011c013804900262254144842700ae02d496393a71dae0c5427b84eb02fd015e0a4801d0d8a011c015801300ae154c3fa880f0ffa24c4743830d018a30dc31785cb24be0df202bc02b003a1b140248013112a432c256823d00c618b4317906705e20e94199800f162e165462087dd1295011e01581c1095201240098895008e0a1427e856916f237746d990030b4e332441582c91ca1011e01581c10952004c013935d050900ae01580130092007402b80270dba01e43e48047024a23f407081c1053e44bc14d8c651602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323c53e80370b9a012c35e8f650c220d4c55a8d4f03ce2b5c5688db316322a74a15833505f60b1202bc01d0026015c05740f781e200bc00e8013015e33c402387b9001a009c0318045002a0fe40e084ad0db2081c3c189b9009a13d407b8c8f14fa173402586bd1eca18441a98bcd156a2b4489640f7803a004c02b40f1805e007400980af19e2011c9e085910fc629dc3dc80150382009c0068049112a12b4031813f008a0fe479786d9119e230c3378f690c221ab4647803700963d941a980fb11e63ecc68b8f9902be176c0bc8aad040e2f32057c0150382009c0068049005e22542568063027e01141fc8f2f003a004c36c80af11d624a441a859319e2011c0788c8f14fa00dc6cb804b0c221994411857107d60d4c55a80fb12da250c61f8c49187a058467e8fd31caa021c6c581791a9e2d3407b81df27da090a07dc049004e00bc00a81c1001a2ad444a84ad027e0114797801d118604c426d81391e822f2c5a785db1a9e2c4468b8b8f1c0e17040ce819f15d6324c07d419f802a070401784ad00922254520886b05f640d20cec049002a0704013802f095a22540068b4d219e2ac44f1942e827f0fc473091828273081c3e8897b0f0626e48d341318092230c00a81c1005e12b400688951e5e141c4f289df02623d049de8f77135504c64ef89e9001a009c0228049005e225400a81c1040e1f445e68c2918c60604703849681e3009c00a801d00261b640128f68815f02bc06dc0db003a004c36c8c8f14fa3ec2057c0db003a004c5ab8063002a0fe401386d9004a475c7b48cd10ae2164c8e080ae81b70074009845a80c70054018c013052d00be00e801319e2007400986d90f6200bc53b87e30b921b946348031038a4f8c4924031803a004c36c866d08cd00be3d8801d00261b64017918d278100be013800d005e032402487b1002a007400986d910460a5c2b8857514ae297403e83250a12018c0268031175a29f404480a30d7e44141f588eb125216ac17888350262250c43d80db027204fc5738aed15de362c5948c8907320e7493882c701e23d0442e89bb277904fe00a81c1001a060428480270192407c121879504c2098c12d8f43192e021c0f34139802a07040068181009221ec01380c9064a1424026807d02aa433c5578aad0f2a33f48058d871b16090c1cc839d040a0b1c42e80f1936e27b44d093bc81b7012401383250262250c43d800d0a12032406d9119160e345c4db80f115da2bbc5948c89073a27b44b382d281e3009c88c8b07001a03241928509009a04e4169839d1652321c93880f08273003400a81c112ce060c4f68243049a320413082630f2a4a5a06dc00d004e00540e080c9064a14240268155155e2ac46ee8d8724e20a545438e0701b6176a098c00d004e00540e080c9064a14240268c3f189230f46d98cfd1b0e39546c5927102aa03c40c080fb848603de13082631e8503c6013810f001a00540e08d35052a036e3eb8987178d00c601380150026007436c82971046295c3d8807d006102e610282030d3901c61378a1d04d901364bd8d23253500c6009801d23ee24a451a402f806201c200ac027001a00bc05c801523de036c91d8013009a036c00e93c10b221f8c53b86d9123e18bc33740db8026013400e93c10b2233c436c860e802b02e40068027002a004c00e8cf1055a036a072c4ed09f22cf205cc01d0026013402bd3c10b221f8c53b86d91ed10136009801d19e200bc0068027002a011400e8013009a29dc3d185c90a023e4c156943316f2247c6ee8155020e4412026c04d009200bc44a8015004e003400e80130db2208c1568a4f0a023e4c5bc8db300ae036c192894311d602e4317891f1469036e00e828e80af00540068027009a004c00e86d91046293c2808045009200bc7c98b7516f236cc6ee900b055a225402b8427064a0e644a1835311d641f400e80130db2197c2e688372279015e00e80130db2011c0328cd0809b01240178895001a009c00a8045003a004c36c807d009a29dc3d180330b921b6c64786651b2e50ca026c015004e01f4006801d00261b64156805701b618bc331891f009a181a06dc01d017247dc49440b9803a004c36c86bf14fa28d202bc01d00c6059c31689291066172c32f402f80260074678801d00261b643d8802f0fc64f0453b918c809f042484d402f805e1ec400e80130db2013c53b866d0b92119c372404f805e009c006803123de13f400a80450092007400986d910460ab40fd804f0e0a293c19280572472108c5ba900b073a0ae48d64057803a07ec00992a8809f00540138013003a01f40278a348063007400986d9070a323a017c015004e003400e80130db201c453b85c9055a306a00ac013003a33c400e80130db200540178a770cca17249c38a7d286500be017802700260a4400e8ef30952005405a800d006213f48f7856924762de4a198ddd02aa041c0d7804d8d4e28d2018c0131de6007436c8047191e01346cb86630c0900be00a801d00261b643d8802f14ee19b42e48467270d00be00e80130db23bcc3d88015035e459453e8d6e802b004c0248027001a005444a84a9005e1e8c2808f9316ea2ddc8058b17066a0ae418f842515e2456478480c9064a2392017c049002a22540098ef3004e003400e86d90522208c0178a4f0a0232d45bc8ddd1b66) (ReplayFast.packedGroup 6 0x1647c98b791b6600cc19284168067003404780590a023e4c5bb8b170952012c013801d00261b64079803318c233144cd8d3b00960fec0798049112a007400986d902fa2a14199836d2525016600685010096009c00a801d00261b6403c840100be0c94071892d1a76164c30790890c121d642f08059095604cc1a5856902fa0ae45ba80b525e1038e02f83250096100400685010026038c05a91eb02660c2c1538f6509560d4c28240e38096100400e8079011e004c36c817d006631844cd405f8096017a047c0630097009c00a801d00261b64047806514ae012c3d18a0313962cdc9e240d99a5a447c834404b804e023c0328d2d038200340228015022e012402583250a12232c5578aad173633f48058d871c9a311c4bd839924e248ac910841716260d4c47588f507fe471c9b2830d1056176c0a68b2503721f54044826f040a0da2025c0490026009c047806514ae0034022801d0db20fe406c8ad500964c444968d3b0b26400447185570e3a1d4c41140d9804e023c03283f9009234b40e0800d008a005408b88eb11de23d40258895095a2d3418a8f2f0bba2ab455882f1119e39346ca9069213e471c41583f1029a2a0c2ed8037060e081c3e7924480cb00340228015003a004c4658aaf1bba2e6c67e8d8716f2311c06c87a3149e019427e82ad0ad212a40fd8d3280cb004c00a800d008a232c5578cfd1b0e37745bc8b9b188e036452787a3155a3a3408b801d0db20ab43ac88230f722cdc7b4866f191e184403293a50d2103660248015001a14044bd807b1ada48849828c7f0a26272422891c70ece20aa047c013052e004c01387ed002a003400e86d90056023c27e8f7d031d023e00980270fda007436c808f01231e8c0bf408f805612ac024800d002a14042b48b791bba36cc7599221011e2f644a4887b01cd023e0248015001a00ac18e809111d623d40478049002a003401584ab0a0215a45bc8db32442377475981070dbe056c00880b701b23e6c415888710f9023e013824b23fd009e00980e3055603e400680f701e200543ec804911f2148425593df16e62ddc5bc8e4d1b162c5c6d98fab0316009c04788c71a2e012444a800d002a4a343998e9f08ba478a013c049002a23e407b85210fb2003407c93df16e6362c51289b501c6004c01387a3003a1b6403c840101fa05f48f580ed061636448398a0481fb003400a80f70fb203c429080f927be2dcc726928d16ee365425580e3245a305207cc0e30026009c3d1801d0db203cc1fd86751ed2498495940f181e2038e00a80f70fb2004c01387a3009223e4006801d0db2045c02280f903822b540718d1d09be232c43d8887118e2abc5568d171df233f47268e8d1752265430885310cde19d4293852d0b2a3ad407e8183011228bc03a40e3802629743d1801d01c603ee64780671a6503e600a87d9009223e4006852111962ab46ee8b9b1b162de46238a270ace26944a440f7802633b401380490052003401584ab26ba009c024801511f203e456a809101ed03e60138049005200ac2558015016a03e42b48b791b66486407b40f9816a12ac024800d002a009c47c80f7112a2ee48d9851b02263e6c67d40f780261e8c00e86d90cea00541fb86f1075903c600982a6804f005402488f9001a004c01382a700c61f6405785210a0212ac2b18b7316ee39346c58d95144a036e4dd800d002a018c3ec928d225902be00982aa80c7004c6764027804e018a053c985120d009e01381c1002a1f640068045022e012426f88cb119e230c5578aad173633f47268e8d188e265459d8d171df22ea429885270a5a3ad4283818312f6160a031c02b0062015e0068015009223e428084ab0ad22de46ee8db31d66488459d8bd901cd012e00e9311005f256c25783f7069e0d2403982d712a9009e0068045002a009608b852127ed00560098015004a009c14b810b00ad009e024802f002a003401381c1004a0cdc256889500263cbc0258297008a04545a68aaf15622e6c67e8d95162e311c1f8833515e2250c1d588431a2e43e45e58179040e0912025c049005e005400680270382009419b889501920c94284896d12860bcc17b91e6808f01f414b4025808e004c01287a3002a297401781c1004e003400e804b1252059c8f7923b1a65012e0238013002a00bc0e08027001a0074025802500261e8c00e801514ba475a02bc0130f46005452e801d0db23092023c013004a1e8c00a8a5d005e007436c83f905ca03e45018e7506d633c44eb8c30804b00540e0802f004e003400e8013008e1fa4498802501b6012e8f7923b14690096009801d002a295c14b87e9004e1b6401281471045011e00a81c1004e00bc256800d00922254797804701920c942849137162a0afc031813f009a176c8c38fb302aa2ec44a140478026007405787e314ee2ce4017801d002602bc67880470f72018c00a83f90092009c44a800d0db203c407b80fb00ae323c53e80370b9a012c35e8f651d0e18441a9850f156a04e409888f3130a029c4a1413991da50ac4db8f868263003400a81c1004e01240178895095a04fc6a78f2f17962c440228d17058a258c19a942f16362bac5588ad9048646045a640fb802a0704013800d009200bc44a84ad00c604fc79780f7179600740098cf1008e0fe436c850727da4c4c4c481b700ae)) (q (ReplayFast.packedGroup 6 0x15fc32a4065801a13fc06680650ab629ba03ac00d098a019403782230c6a02ca032c00d09fe0c94066807f00b20dbc5378011155e48fc230900b1c224f9c1ce405b8096003406684ff00b5018e006804b019a13fc02b895712b2016c1a88063061a143c5374063801a052409e86ef00de347c1b7405f80be018c65482e105be1b7c9a7406387da3d9412982dd0dbd017e1a4805b891a0dba02cd0a90019015e006804b064a033427f835307322cac5cd90a8804f0fdc16b82d9004e094c36f93508097004c1fb8fcf26da10dc78480279c8a094c1fb82db05b21b7c9b583eb1a7624a41b68e75004e24ca024d08707ee01249b583ad1e120db4607925480930fdc36f82d9221a358c25783dd0691009e007886f03aa0c441a2805a802700341fb8fcf2496004c37792b08027004c1fb8a592072255a009c3f70026009c4ac8ca91c760b6c022d10d095d009e013801307ee45e45328e22804f004c013402b801a1e5c145402787ee0054125806d004e25fc0158fb4806300c40ab4033801a15f469c8f2d1e9d00c60068aaf156234a46ca8cad1c5a4342009c00d002a092c92586ef00da009c1fb897f005632a4009895680570b6c42940138496094c1fb894d0025009e2d1800c802b092c00a801d87ee32a416d899d1ac5005612983f700274b64232400d8056004c1558049004e00ac0098297004600cc00a8049004e0034009801d005600c452e829711962ab474681250f4623f436c86110d2a1ee461240338056004c0188a5d0f46007436c8b370cdd00c601580130556009c0248031112a423400a4031809200ac0e08015004e23f4006801d0096102c019877700b200c40928063008a232c02f8aaf155a2ac45cd887b110e33f46e08d95188e4a2c910882b1df22a0c5928065175a022402b9213079214a475a8305094a43ea032c02b003a004c36c804b0066016453b874d081618346b785cf0ba20dd40074063805602ba02fc027002a0034024804502550166009801d14ee1d3436c8c8f0cda019c10f405786a60d9c8ce84d50491012e015801305560124013801511fa003408c80c9159100ce01580130556009c018802b003a004c024802314ae03ec009802b14ae0074a1c4031806200ae00a8049004e23f4009802b006622542548ced024a147492b8b7316ee370458b8c1f2426012c748835718a9012e00e80130db2012c02b8a4f00561e8c02c405780ae012401988950056009c00a88fd064a250c03192531891015e0068501009200cc44a804b004e005447e8065024a147492b86b716e62ddc5bc8e4d1b8229046d9808f079a250c1d582f7119e20ac5928acf002a009c092800d148a4a341b34033809600cc00e802b00f2017a019c0270092005447e800d0026140403281250a3a0cc45ba8b7316f2361c7268dc11b66023c0198a770e4e015c19286ab0882062c938887b1e2d015e009801d006629dc3a68065009200340138331002a049447e851d16ee36545ba8cfd0a021adc01582a7103612ac02b81a904bd00ce0328049001a009c1988b731c9a023c5bc8db31d1a37045ba8d87002a23f409285010a3a1adc00e802b00f2004c36c8033064a1aac2208357031649c443d8ef9028e18342d580750bb61f5434c408f801a009c00a82070f9e4a7a019c033004e012400a8065024a23f428e800d06622dcc6e083cd05e22de46d98b751b0e140435b8353003a00ac03c804b0026103415380570f721f3c3ea808f10f6221c1a78fcb097e117c055881f1c1235ac938809081570074015807900261b6418080f30a8502462ed89b51df227b41ae8a88811f00ac0138049002a23f4704894280af004c01582a7081a009c024801500ca049447e851d001a0cc45b98dc1079a0bc45bc8db316ee29047268b750a021adc00e807904e6291413a928d040e06e4237803f1512353c02b887b06960c1415c8b0b15362cf202bc0270092005447e894307562a4c467836710ce216a025c0270092005447e800d0a3e012c02b80650fb2049492b8b731c9a37046c581f7251a2914091921309460a847d588af0b1245144e3404b804e147c024801511fa003402b8033009613f42b08b7316f239346e08d8b1b66062c03287d9024a07dc68a82a11f5611042ea89c680cb004c0158cec8097004c02b87a3006600740158079004e147c024801511fa003436c80f30602018c33a8107054e1f6430880ab0ace07d40a88b7516e600dc7268dc11d1a362c2d08a45251a07dc90983cd0d324e841508fab036e350c6a788af25723b4c79f84f912d6012a02bc0270a3e0034280802b006615845bb8d9516e6362c726801500260a9c40580db0541012e1658a9a806700ac00984ab054d00ae0158033009500ae009802b00ca1fb400e86d90121012e00680152376009a019c013005601947e1402b804e0124015889509521d72015c015004e01f4009802b016a3f0c709402b801a012400a80270232147c01580130f4601f447e801d0db219d4148861109563a8c709875d16e62de406180b710f6221c6e08e8d1bba36cc1e686930d2a3acc4a392b90e5202c2015c02700fa015c01540278026012c155801d004e004c0198a4f0096023c0b787a31a65023e00980330f4600740138a4f2871017e0098a4f0f46007436c8cf1166e183a02cc0f31bdd00ce024800d0a02) (ReplayFast.packedGroup 6 0x32114c7910019087e2bd800c843b1e1400642178c860032106c63f0019082e323800c8413184c00641f58f0200320f9c77f0019079e3bc800c8183030400640bf817e00320ebc61b0019075630b800c817702ec00641d18afa00320e7c6150019034e069800c81a3034400641c58b0e0032063c0c7001906be2bf800c834b161400640d581aa00320cfc78b001906763c6800c832b237c006418f91a200320c5c8c9001905fe466800c82f32314006417191b200320b3c65900190586328800c82a3194c00641478cb6003209ec797001904e665e800c8267195c00641319a9a0032094ccbb0019042e2d4800c81e7236c00640e391aa0032047c00d009602d4145810101e6296464c80e3021604647fc8aaf156237746948d9514822de499e82910956282496281ed076a07bc27680e519f608fc74c8c5718a6023c8b89408821729645e140e380960a2c0798a5901c6147c07e40e3801a012c145810101e6296464c840f016a042c08c8ff91c26242c79d8aaf155a124c24f8cc309da34a46e08d8b1d6a0f2c590835307520b641c080ff136a02245108367130a038c4528cac8217012c14580f314b203f60068101081e255c07dc00d0202103c654854706da0f7c0a983a081c700343c9878102ae2ab45588e8d1b163aa40718bcb19f626247f48a2081f31f3439140e3801a16b43e980e281ef294c5e140f3809602d41458501258a0a42078c00d0f2e2a2c46493491a2e3a644dd820b147227ba076c00d0efe1e444f086fd12022882071c63d0d2102de0c18da901230b4c5818ade80970034018804b01c60a22025c297006300340258031012202c4603900d009600c404880b118d6301c5bc80b7001a224c40488070ef21e147f28cf713621d74223859f0f35039e0578cf70a22121a05bc04b006202dc04840b1801a37746d980b124b6177c46892031dc6252205bc00d112602dc06481951746303462487790f0a201c761894b26b619243948cca81230034018809101c71e344048c0d1caa3b3a064c0b71f7d024600680910062012c064851f0a2e14442ae80e309fe13dc8548e9916862ac46ee8c531482301c40488070ef21e145e5872b136226b44468ce681c7003420780551012303472a925b168613ec526809481b7003427584f721522cf475a88e7155a2c2c89c8dc119a90326677800d0062012c06680c380aa302c14240918062012c048800d0a22145c05b8ba3181a202440387790f0a015400680cd02be0dbc557849f20162d0c75a8bcb160a1ca42f785e9111a15fc324828081230a14018804b1816024402ac40f00a902ce0068aad1d1a2abc694882b0c2a374432a86570d261ca493140b1801a37746d9925b1296177c7714031801a00c402588930166145c288828b018613e405840c3801a032c449843d1892252c4a488d113323a6424f836e816f00346ea8e5524b64afa059c00d0062224c025828b015613e427680af092602c67678e991736311c4a5894911a22662057c00d1126159c5dc8b791bba36cc92d81f2815729cc006405f801a032c095403180622964025805f0da6326414584fd0522024428f8dad0459024602c84ab1c1d017e006804b00be033414584fd1ff202ac28b8511052212ac04840ab8232435a02fc00d00622964025840f0516032c02f80959fa201fa048c00d156236545568e8d155e33f4065811924ee0ed40f68e99167a2b1c04786fd0396184c3c085b127e21a42047c00d15623aa47cf8aad1d1a3dfc396888d1ba220aa03fccc7075a3c2441988bd0701017e7fc8aad1b82046428f91be806300c402f8290806300c4148405b801a15f42bd8f1680af00343228647151500c602b800d0956012c1b7815f1e7a13ec2778ab10a3e145c7548a531d32326408c8f9f00564d240184057801a032c145404b801a012c066805700b600f601e807594b60a5c1ff800d12ae248c3779178807b003419281c1019a0a5c3c590fd1b12300c6068c071a52361c72a80871d7612c432b81570afe025403a8113007a00e42f781ed1102269c1ea820c80eb003432b809517ce2aa40948f9f21c5018e68b8b8d159a312c0e5842908e63ff202fc00d0956033427f836e80b744cc8db4057801a012c02b840300b22e6c62391b680af016c02b805f001a012c44982a90509017e02d829080af003402b85ff00b6012c066805f05224b4c031406589ee05c2031c00d222e094c67489590dde05241868e871c8a0ddc21b405f80b6012c2468c6d098a0a4402f892112461f1c70a88070a36303472a8dd5169635d4808405f801a012c02b805b052231b424685ff04a603344ab8959149a1bbc0a4830d1d0e0d4c1bc8cd7106620d4966800d0ad22dd45bb8b7b201629046d083991012201c46687790f0a1f0c7a6405b801a012c02c8b9b188e46dc02b804b00b237746038b7900b6248449184ab00b23774603935d19660a2a02dc00d12ae29645268809100e2df43c2852480af015c025800d09fe0c94066805906de29bc5578b9b2016311c13f4057801a012c27f8325019a015c15c839d16562e6c02c4057801a012c06684ff00ae017c1858e4500c632a44918a3b07d220d402d835100ea10dc21c806500de02240068ca9106a248c27f8325019a0dbc8548a6f08c22abc2ad8eb5201634a45908b0507320e741b482d30c2a))) (q (q (ReplayFast.packedGroup 6 0x221c6ee81791df22de499e83df1d6a13b42888f3a87bf127c27c856887a71b34779838d149e0dcc148850f1d462de46ee815b020e0cfc360438d8a3e3fd4751829086e7293c16f416980a604ac065816907ee0f4c1c68223004e18841a5422387ee39141858cd707be08e441983a9116a466416c8437001e088c1b943d387ee143c1e98252871b0fdc96c838d004e119a1c6c3f706f60e3416b923d17590e3666b83f706f60e348cc82d71f9e11541d4836d1ee105a6095805302d10f9e96281fa82d305a4148423987ee0f9a029c12b0196014c83e83291bba2e6c27c84ed16f2311c99181f187ae3a642fb81d99292252c0c7899880a704ac06581d9119637745cd8b79188e4c8c0f88239149e118402988eb1a7625244a3883510f605e44158ef91a924c12230c3f70a1e35447f78ea308b70b5c19c84b880a70fdc22d83ed1d0e427c73a836b029a2eb41d5922300a63f2c663843708fa20ca22dc3f71c8a335c1bd910705ae272c7e783a910660db44bb8f708473232c5cd8c47155a362c7468e4d0a42137c47c8e2715662cec0c78179094608e20f8c4fd02e22c4c42b930483b304ac06581d907ee07c4494893105b614847f7834b07cf0f7c2a341f187ee1b3406581f1149e0b7c2878d5107a73fbc1c1c2d706960ce61fb83db075107c606585211fde14840f883f701960ce41c18e4519ae0f941ed85590a8e13841d4883311820b6431986a506e90ce629083f7091a11dc2b3855916f20dac6ee86251eca0ce41d441f187ee032c8f481f1071a427c92a8346871b0fdc66b837b195e468a1bdce4507ee10dc04f936c83e30fdc246856716f237743128e411d0e0c3416b845506da39d47b88fce813f0fdc21b8e4106d6027c1d482d901fd076606584fd03b207c452787e90d9a0b7c28790d7020e43a419fc5c919e23a4a16fc7e90d9a116a0f8c4fd019645020ecd141126104ae0958296834b23f40f88ff88257118409583ff067e41bc2b581a507ce24a416f8348834b04ac52e833f0ad614d40d2846107a60ffc0ec817100b22e6c623834f20a2251c0398bad1e2a0dec1c641d9a0de29745b886cd03820c2c66b83e503b224dc23d8a03140e25dc4bc8833278222ec35f433f825629745b881a508c20f4c1ff81c10aee12bc0b880591736311c4a388eb23d20764366846508ce335c19f893708f6280c50389cf19e220cc426860e88f720346af88170b921d2a233d09f20d511961c0833909ca0fb21e9c93107a511860d281710256137c4658b9b188e251c47583d394ba42d425789cd07a6357c50141a582560ffc52e83e10aee12bc1b58547034a1174494910d0c3a0fb20d2c12b07fe29741f08577095e06949b643e1a0de0b5c1ff83a907b60f8401741a587920704065811708ba143c837843902ae1f6408b88f9155e2ab47268e8d1b16478c0fb8273156626545138001030208140e78f3f014e08d40d289690e2111761ff8577095e0dac1d482d90672413c07f43c996e20ffc69690b5095e0dac4e685471a76434c883412b838229740658023022a41f45578aad15622e6c8058e4d1482311c1eb812b079205c45898757216e252c4a3899917e621ec47e8ef9189e1174287821508723a640db849904ea09b43b687db0dee263477d445d91fa1fa436688eb08b7292467881390b923a4a1e4ca5d075b102c7e78f09075a08541c084e520d904ae065907d1736311c1eb8ab11b2a2ab47468dc1022a008c52e83ab02024e4c205845b11fa04ac152887b110e345c22e83a906a6028c1e48bad2215117620581c11832364c381931888b7102c52e86cd0fd2116c5d680a3014a151c49286be88b7102c0f08577095e27346bf8f11025e500449241e1881608542b58fba82a707840a9400da192003222bcd730019114641d800c8443088400644419fee003221ed063001907360e6800c886b3d9c0064431a35e0032213d14b0019065e0cb800c837b06f4006427b84f60032212d2310019108e258800c8843377c006401f803e003220bcaa7001910168d5800c87eb4e7c0064323864600321f7d15b00190a96152800c87d3490400643e3927e00321eecdc900190aa6154800c83ff07fc00643d98a6e00321ebc5df00190f56210800c8787342c00643c19ab2003202ec05d00190206040800c8777393c00643ab904200321d2cf2500190406080800c872b414c00643918c6200321c7c6cb00190e26774800c864f0c9c006437d9cd600321bccdf1001908ce119800c86ef37440064375a05600321b8cd810019074e0e9800c83430684006435f8cd600321aec6c300190cae195800c869b361400643458e2a003219ed41d00190c7e5ee800c863b45c40064319a15e003218bd38500190c4e905800c862343f400643019f3a003217dd2f700190bde4be800c85db4d2400642eba5c20032173cecf00190b96878800c85c346dc00642dd964e0032165cf0500190b2675b800c858f42fc00642c5a1a20032161d0ad00190aee88a800c856f18dc00640ff81fe0032081c10300190abe633800c855b3e2400642a19f4200320a9c15300190a6e376800c851f1bbc00642818bc6003213fcf19001909e6785800c84ef0fbc006426f8c820032131c64d0019032e065800c819b0334006425f8c920032128c64f0019093e322800c847b192c00642358f26) (ReplayFast.packedGroup 6 0xbf41514321911e28320acc159083e07041908e95084e09441e4833c884f22541f184ad15aa057c2ee88f11562063c6ca8b17221d107e0ac804706420bf414483bf804629441df80b5019a0eb21fcc21d0bb50f2608a93151bc638a45cd81e7043a1f146238bcb0ead0efe011811502b644a46ee8b9b0eee079c10e8c07188e4a641eb87a11796102c3ab818f2396345c42a91d282b30564023832105fa0cde0e084ad112a00a460e9125136626c44b08983066e294469689311dce1fbc7f88a06866f07042568895183a26c43aa87cb1e0226144c48c0d199a23b45998d8d031e20f2190c0470545056602382a302b20bf60c3828882b3011c1518029016602d406680d902b20b0e52883c882b31d546038bbd132a082c2db40d9a3360ffc1f083f2816700a415192ff0166294469690b5126212bc4e689191fe2472a059c2a3223600a2024c8951361011e065808b008e012406580d9058612a417e8337092e04647fc8aad1562370458b8e5b02b223ac6e28c1f106a3e3c0658ff9155a3a3408c84f909da3ad474c8ef90166073c1bb86930e520c820acc0cb0092011c52780d905860bf40ac833789522254148831515aa0efc79e42fd80920b0c06c80cb0a3a366c83e42c3852e012406c822d12a645dc0e084ad008e293c06581151cce05545568ab1173637047468d95162e0fc472d82c3109e23ac6e28d15054a20d41da8bcb04fe31f468b89c502fe0d645ef42c3949e36b42b782de845b070425680cb112a0cdc0af8ab11736365458b8c47128a063c0b88179221d02e612480bd07764e2405c839282b3254c73240d9808e0364490822c81b30364024815905fa0a4444a84a901960c5456a93a71e7a177443188ef09f213b423482c285fb22544658ddd17362de462384b707be4c8c22089490a26085e8e38eb482b3036402484a9008e032c1b9850f1e7903660238049019607040ac8d2d095a2254014815f062a2ab45588b9b05e23a346ca8b17188e0fc419a8373022e0bf40fa82350bb603644758d3b128a20d40bc82171df221a434940d98196057c5cd8c471796107c1fc82b901b200a220fc171057e1fe44a242fd8092056444a81c1095a032c0af8ab1162e0cd45578cfd05fa060c83a42fd808e032c02481c102b200a40af8aaf19fa34a45588d95112a12b458b83351a5a0dcc20f8315149e0fe40ac80291a5a0dcc08b82b90382032c0af8b9b188e2ab474682f109b6206440e84df11d634ec4a2883502f23c241d48a07075648ec1b6884d001e182c00885ab084e1a4c57f8b0703aa2e3417e8d0c89bf0fe406cc0d907563c2226dc3f903823c241d483ab24760db48c893ce883f12b40b88b5302660754896437392620dca023c0cb0116011a029c51f1871011e0248053008e032c2548e130a3e12dc5bc8db309b6024c20f8a590d9a399a26dc89511c1011e023805289a306747e644cf8f96148470b4053871a0124029895314b20564254935d22f512c672c8fe680a70124065805304720a4406593a709f213b4254889515aa3cf42ee88f311da146c161c18f1d9908e625485211e79014e44a80cb0382297401484ad15aa0c541f1815f0bba23ac47988ed05e20fe4558818f17ae2e344ad8d95162e2c2c57f833505720ea4784836d1cea03fc78a801112c2109c87d942e80930e340298953009208e406582c31d1e13f424b8ff9065237741488b792011125e52c88288587012411c80cb00a601f414884ab1c2629649b88c98845b254c11642398092014c11c81b1052e067406588091fd6303211cca5b08323f9a024c053090e067420180490bfe125c52680fd0f8e12c412982c3047112c61598486847308e4129936b06f61b7c16c8d7a892f014c5e18053090e0674024840308ee1f1c4028c0d1caa17fc46582530586255c11ccca904720b6c6bd448792a6121652c917881fb100c999404980a6100c52d8477038206c414b819d1012300c6068c011caa362c07e8a3112ae2f0c41a88eb009212140bf80fb198d12160ce8cfd00a2032c812815708f7032c0ce8cfd0492044c0868d0d17ce2b7468b8adf170226142c68eaf09a21092024ca5b08060a5c5e187c712ae23ac5188835033a20246028a411802362c6018d290a82032c2bb80fb091a12bc02484c50776140c05389ad143e25849a540fd80a6296c5e180530806296c23b81b1052e067406581c11012300c694813306f230046c58c0d1caa33f407e8157033a0144065824903aa044c342853b17ce261c56f92f31d5d03f60e08a5b08060a5c2a08577091a12bc26280fd08f6140c9b6447b833a032c4048c031a5204cc0ea837908f6303223ec83912e511ee0438e550196055c0f781ed022606046a78d0d037e2d0a23bc9230d9e346a233c6cd15b511962bb84af2396273448c8d5e87a7070493b850b07a62d84001820303aa2e14119858d02a10f4e0e0850b225a2d8424c842e871b032c04541a590f6221c68b41698446009e013834a825713f41ef85650ad2124c90284d1099e34dc12440538196014c045c19d2251017e27e817100be33f48058d2904920e6409984d50ee247f202fcb75187e022c8b04053819604ac029816900be0f4c475838d124a0a4441a84ab034a3fd422ad33d07be159c2888eb4834b10f45cd8c4707ae1dba02fc0cb00be04647fc81a510f6)) (q (ReplayFast.packedGroup 6 0x4814235846d008e0a146ee8c070a062ac45208d95100e07a44d889ad0f8220e43878b2c89cb248452684a90806255a243c0650a2a146c5a183e5181a395402c447d98a61bf44c389b108fa26b221ec027281e0dcc1fac0e9004e056402380fd050a033485c821d22510dce074802702b2148467c8a4d1972056428985190a42009c06683b916f237741b943b9819a009c0ac8065168614dc6068e5506e7056c08b940e8643143c290837281d3009c243804714b20a740ac828b095203a47518f3d16f203346ee8e5d096103a60138487008e254c3d38a59053a056414584a90a1e148428c851306e613947248e5d19e2376c0668aaf155a2ac441184f71a523a346ca8b170f7248a475a8b4307e20c843818b8717262f2c15282090d2221842e28ef9000205fc0d0402782b2011c01380e9189239546ea83b91d464c5414243b982b2009c0748c491baa021c72a80470a3a0a14288933d095610f41dc856881d3011c0ac80e9004e14941fa8531050a2b0c29bd2990093201c40487bf009114d60b884eb162614d2298c4ab1d46302c70a8b7703ce08746ca8bcb0e5a07b21fac531004e03a40ac80470a3a0a1428885170a3a14945f984ab07ea368c2b48b7716f22dec6ca8a411bba368421e83e510123ad40f387e10e5a1cac0f4844d13590fd625585110a2e147429285371c4a11142238a0907e914963ab818f083e480c3b343f597e61494403880903ce1f84396872b07e914de288851702e22c4c27b85359ba6251a298c047004e01f40ac80e90a3e0a1415ac47f1d45009e02382b5004e0a12282c505031e107c3fc87668a07079c6e743e5900e20243dd87c1009308745e540278a620f9415a80e902b2011c0138c491882311c6ea8a411b420122013c5310a060ad40748159004e22541898441129625240ae815f02f202ec128902f1ef23acc4164027808e0ad41f280268a63011c1f282b501d20564298828482d30fdc0b4936a8a6312ac23f8ba71d4615a428a853088ff2de45bd8db31b4211fa298ce25088a111c29884971882311c5208da1135a286c403453188c21496606808703dd140e02383e5056a03a40ac8ab11bba29045bc8c070a060124142450d9296251c43d888711de20aa024c4ab1d46201c2b4880903ce087428686fd0f821cac0248ca68a1b131c5b28b6f0a1a10a429945039736311c6ee8c0701d211fe24b8461900e202410e852487cb03347fa82b502b2011c1f2845b9d460a121f2c2b5008e0a1406682b501d20564255856909ee13ac1f2815e87f32024695813287eb26b473081e887cb05c45588ddd173636546038c47100e251c50e8b6c871711ac0f642b581d21184063838b230e0ad45bd8da125320fe215ac38b022e041c1fa804708c2033405a82b502b2159c25b8537091a07ec8cd84c508fd0e2e0ae83f5008e118406680b5056a03a40ac8aad1bba39345bc8c07096e159429b81fb07ee132c663875504e634ec1c587c91aa2116c1f284b887eb0fd45bd8da116f236cc023815901d20ad423080cd0a42143c05a838b112a252c128880887eb056428985190a42143c23080cd018e011c1fa8117021e461c88c853513b24c1458884a9112a140c22384430a610fd6023815901d2118406683f502b914c66248c411b1a2904798832e871714d4125838a87eb144c28c85210a1e2ac46ee8b9b14822de46038c47253214c43e483f5100a079c1288bcb0a0b252c4a388870ff11186230815e88ff116c1fb85050ab211fc1a743f99012079c1fc445b87ee14d422d91fe8a732dec6d0929916f236cc3e591d1092e0fd40f38bca8a6f4c8c2b38565093e3892281d30508862254254853112962524637841f1b1a218c19744dd93b213dc982446181d205640238aaf155a37745cd900b1a5239345bc8c07188e4c8c94c85030ace12dc2b2849f09ba3894265875508c214d408b8ebc8a6b24c428244dd82e22c4c09484eb128e21ec75a84dd1df1140e07481591bba2de49918b9b188e2ac452080470a1e1484289850325fe14c21c5c3f707162d1482f438b9a760e2a298c9310a0a12a444a84410ad225244a58e25088e05e441689aa8a0b0fdc1f945038a2614846ee8c0725322de49918b9b188e2abc694900b02e22c4c094894710f6137477c91d5042e4c1226ec8a9115604cc1cc81e7043a13dc50042b581d20ad40ac43a382be0e7e2558ab11bba36545bc8c071d4648442b488072532202428987bf04d208745e581e9088a2d0a074c047051603a40238159053a08e628e839e81d3011c3d38159074608e4527828b09ca0a7444a84a902ba50a46ed8ab11bba2e6c0c78179162e2de4623916701d212dc9088ef90886473211cc04702b20e8c14588950952148411c84b703262ee40638b79031e05e44798ddd0d8e345a1d1c047053a1374023828b0f4e293c27283a302b9139608b84668747056425584dd149e011c3d38ddd17362de46238ea3242215a4287851306e6085c1fb905f20b2415c5038a030616019c64e822b04ae0d2c16d83a31a760fb210bc171162613dc10b894689bb011c26e828b008e031c0ac829d09bf14847518b791bba36cc36384979676125a26ec04709ba0a2a013c3f720be0c2c033802689bb011c0ac829d09b714847a44497883e252c4a3888709b9107e0c781791a2d05660238159067b) (q (ReplayFast.packedGroup 6 0x14047a880c301e204f414884ab00ce158c5ba8b7316f233f46948d871b163774126805104ee061400a8bad02ae02240898a81171616340a881470d063bdc1764015881e00541c1825280cf009c14884ab12a6103c280813d0196143c28a851b002a01cc5d6806700da1b7c044836d21820fac1868e45067623ac14c80a1050606cc0ee86890e4e15e40a18ad319fa109449d8dbc8287032c1da81e50302060c74c842f1d6a1bf456f8e0704121f34212811317761a5200ac95322f6093c40f89530c1e18342078ca91476428c2cd8597002a0d2c36f90c101fe090405091f481e3009c28080cb274e4f6c14840e98186254c00680f101d201f4680411992a63402078c0c3001a03a4078829c821b3ad40d48e0681e312ac78640e98516030e01380e901860162074c00d004e29940cf80e91cb212c41918c03181a301c6008cfd1b0e37546c581190196140412481cd01e2145428d8fe9028604349f5831e821b009c0cf83231806361c13b8cfd019609346008d8b1a52043437c820908f6006c0a8410d821a009c0cf83231806361c13b80cb19fa09241268c011b1637346dd86f7031a11ea0a1c0cb0286009a078c19f0a0209dc3e38a651dee158c91f849301e23fa44c38eae823304640d881cd801a009c53280e909621f1c1918c011b16148477b8c07177a30346ea8e551806361c72c819f0ac6124c7f482fb1cf2082c7ab41b1801a009c53280e909621f1c1918c011b1604642908ef7022e303457e8e37180e300c0cf84ef09f606c405d80c7277e2b7c58f821906c21bec37c89b904120c7c9ce80f381e610c20d8c027001a050e8888322823300340138a6501d212c408c8323181a37540a181b1039a044c0cb91a4839b009c255800d14ca03a42588119064630145208c07177a1f1c72c895711d632a441a81cc846f0c2c82f41cd8d2a1a5c10481cf22064a3a0d8c00d004e299407481b10961050e0fd8e5920be0c2c0a18b45097232a49b541b1a0fe0c8a08cc323181a375472a84a9096e0c4c2b48ba70a2a13ec21e8eb481d30034013819f039a147c2b38e1716f22dec3de87c31bba368407e831309a6176a006c02701d200340e083b712a6046414b81b1153212b41928509027a032c08a8b4d155e2ac467e900b1b0e3654124934d06be49c41f89026823329542df400d81d2032c0138501076e294c4a983e5001a0464490812b16ea2414196412b864a04f467e900b1b0e25ec05e928b07320d7c11b8712823314047ec8b791bba0caa006c02707ca0c941db8a5301d204f4065800d1242154c0958abd16ea26d46c3835e801b0edc1f28a5301d2009c22d88290196130c19285011ff20464557800d1e7633f4694851704f5116e1928501027a032c4828b7516f233f48058d871bba09241ee835f02aa44e43b98ae11b510f961db80e907ea0f9422cc95314a639221fac95314a634fa1f2c0270a02032c7c98b791bba3fe404943b781d20cf601380cb05c7030c0af40e9867a009c074828b053a12ac171839389fe11ac2b4432d8806346a195c0cd20f90b8e4a98a531c92294c2558f81097903a601380e9019a0edc49080c302b60b8c08b86cf011a0334061815b095227f4135832a85c703a40668027064a030c0ad8107076e24840cf855305c61b3c3fa86bf0c220fe2171c0cd09fe0c94061815b020e067c31d8403061a0d4c1cc8b2b176a368409986831009030e6ee80c281d303a42438027033e0b8c08b87c91d410b8e0748e591242154c65280e90aa6396449080270952067c89488091bc6031c6068c05020e044c6c68dd514823a1c0cb8f9317920bc458384fb05aa0cb2074c0e90d9e36b4049824f881e25620acc2e31e1103a601381191bca030e6038310808f1d3490d402781d2009c0ac8047049e0e4c06183e512a60a744878e8e87cb056407480c30a3a0f943e493b107e9030e1f2839301d20564023828b0186145c28883f5095211645048e251f1d1166023828487eb03a41c98027049e293420780551fa201fc1dcc0b52251030e07483e50232056453c8047004e0a2c1c98159018603a21c9c24f02b203a402380cd072614741f28ff9065237742758b79267a0ee422c43e5804e093ca074393819a093c0ac80e9004e011c145940f1ff237745bc8c07267a0f947dc92be849f05640748027008e01f428f828b07260fd408c890b0f8e116c25484b70e36384c5b9824f1e55116e02a85a522250fd61c9802701d2024c013804701d201f414581590a3e030a1c9c15901d2011c03e8fe501d2056428f80cd1e790dce1ce839302fe0d547a0919e81fb087440440e9804e03f472c8fa501fa009c1b980e902b20fd425484870f8e385221ec15d021a044c70343f5808e03f4013917d1cb20dcc0748159175a417c18592230696123416d856719522dec4ac8da119661b3a07ec373004e056406680fd09ca3cf207ec0e907ea1f1c07e837302b2011c718845a87eb0fd407ec0cd01d2009c0ac8b9d25fe03f21b9c027087a0dcc281ca4d124232e21b9c027087a121c023917d01d205643e38cb3181a0dcc6ea850286e7011c0ac80e906e610f401384870a2a146c6598c0d010e1574712844503de0a12281c5691b4612342549258890f3964999443d887a11ae5bc8ddd00b110f602c815901d210f4243806506e6009c2728569098e) (ReplayFast.packedGroup 6 0x33406580d8804f057c054800b0142008c03d8073002a009c0718aaf155a2ac45cd8cfd201634a46c38e4d188e252c4a38b3b092e221c47588ed1f662e244158b0901e2000c08481a10132026c0eb8071072e06e40178233179500be11b802e81e32e545d4800b110e3654054802b00e6009c07180f1021e44642e181110266051c315801b137227ac4d381ee81e320ac5ca8ba901e200042e1810b022307cc1148f410bb606e43eb8b5c821704cc31587d1137242ec3b889eb036e09cc4b385271d3103c65c48ba91a1a06840da90bb0c55028603d80a900560054013800b01c6028406680cb08160a8c1888c0d180e39546d9894711d64c5469683f28143057c013802b00f6002c03980a905c60a8c09e87e90d9a038c5578b9b19fa34a46238133028e252c4a38611115221ec44381a511d61afc35c91d5175217340a580890c561bec37c813480f702a4039800b00f6136c06384de80f701ec065802700e602a403d80a10472005406680b5005602dc078810702b903c63f486cd07ee24c435f86c123fe17242e6843305ae0bfc34f8d6304ae0db40d1800e816f031c05d84ab156237746ca8b7926463a8c2b4851309f60432050c31110a2303203dc02b00e6002c05482391262009c1d186cd0fd2028408386bf0c22057c25580e3155e2ac46ee8d291b2a2de4099807b016d0286039800b015208e4255802b004e038c0ad8ab11bba2e6c6ca8b79188e01ec4a5894710f6221c8ea80a1016f07cc11483f10df902a605b80cb01520a22074cdb30a4902a605b80cb004e002c07180e90516067c23f8db5246e21ec44380a881d302dc065828b00e612ac05b80c7004e002c071819f18160c446da8c0d180e221c72a80871baa36cc2b4894709de13ec0ae81ed24f22d7a05bc02700e602dc07480f102bd03a6255850106dd02de01380b7033e0a2a05bc289016e002c01380e910f6221c089828a816f0a24074800b110e21ec0158073004e12ac05b882b17ae30cc0af80e31bba2e6c5bc8c470ad2251c8e7933d122102de00580b7004d03a6013800b01c6252c6238da1022102de14580e306220fe460388a9287902860ad8aaf173634a462381331152251a015c02b00e6009c00580b701d20aec050813d054503a606591250545028608b80e30576056c5578aad15622e6c72a82a319fa34a47268d95188e4a2c1c481332442251c286888704121a048e38c7b0142259c6f38e98816f00ac013800b016e311c6d080e8816f141405b80f19bba301c074c311052d00ae00580270056045c074815c8057009c00580f1062200ac03984ab0016009c0aa810b0a0a02dc6ee8b790ad203a4280814282ab01cc255800b004e038c4a58c49188239546ea8a41016e15a475184ef09f62d0c23689b08287009c00580f102230c44145410b8016221c43d80730956009c0718c3f189231046948e551baa290405b85691d462c8c68b87f909de13fc27d81cf168604cc99e846d01760d8445989dd135902de75980b681e330346038e551b663acc28280b7832e057a039c027021601cc00581c1004e038c078829d0196140405b8521010a3cec5ba810f0212020205bc073004e002c0e08015016e03c414e83650a02032c366875903f6038c3f4893102220bac17286110d7d0446071887b110e183c2bc8221028e47545d98c87248503c605b80730016070401380e31b6a0c4443d88871806303460381131b0e37546d9807b128e2e2c4158111114e22a44b28404816f01cc00581c1004e03c407480f911960a72039c027016e01ca089c311181a375491b80a8822327cc4f584ef09f6229c415884b23a901ce148800b0382009c0718db50622300c6068d871baa04444d380728223070492e89f28217067c09e829c81d3038c6ee8b9b16f2311c07440f9833e38aa078c0e3181a301c6ea8db301d301ec28640c384121f344dc80f917a102de09e82848143038c6248c8b128e27ac47c89c880e749742b44015804e002c07188951296312462080871b1a290400a84ad066a0ccc8248bc9136625942ee80bb018e033406582d515fe2c1c56e828d007e066c0f5405181960a8a00ac0150196009c00581c1018e0a140718895129631246ea8e5503263e4c27d89d9230e057200ac00b004e038c44a85dc801b067c6da400b801a002c00a8051052d019e4db89b90c550146006800b002a0cf4144401580fa2a62005c0c312a6014400a8cab002a002c061800d00fa3f0c28f807d004e0c9427f80cd0ac22dd467e900b1b0e0e74033813d08ae407c12682492536237405b406780fa0a2a028c027001613fc06680c312a6003400a93db1f86009c27f856916ea33c46948027064a13fc066828b027a0f9c1678146802b002c2548393004d002e00580c312a6340400580150186019c2558c99004e03a4280813d12a6003428f866716ea2dcc5bb8b7919fa361c6c58d951bba09dc40f80cb004e04f4126818500a200841c2800f0112055408891391a1a3e449f981ec80db0e14207917480cf103c4a9875903f6306c1c28ef4802b002c061895301263402005c02701d2140409e80cb0186254c00680f1081e005429087d9022e002c25591350ac5002e29080cb1ea21d640fd8c1b0c1e019c2b1848d24b20d3c1a8800b04820b6c37f810a80cf032c08b8f5c802b003407480cb004e))))) (q (q (q (ReplayFast.packedGroup 6 0xc545588d95162e3aa486f81ef03da0cd40b28f07036a112418390bd15762c2a02cc04f095a002c44c805902be0c545588ddd1b2a2c5c7548b7921be49dc944833503fe1d246ad8d0280b3013c256800d080e1a84866811702ae2ab45588e551c9a3a346ca8fa3251249dc08b87d901ce149c8f1404f801a002c201804f030e02ac05785ff016224841d88d51051e47a482f839f00b102c6027800d030e12ac3cc40af815600340c384ab00160c440cf8033180630346028e55010e37540ab81ed016606dc13280af016237e40c58881155502ae0068187095606744048c03181a33f472a808702ae07b4944825b223206dc67d8248809f00340558a59009e0a8c26d8bc2809f00340558a5901ea2f0c255800d0a424d7464c81170fb2055c5568ab11c9a365471381f7009e439a07ac00d015629645e1800d015629642018471022e055c5568e4d0fb2274c005800d015629642018471022e055c5588d95155a39343ec8de724ee3aa47468e551bba2d0c07380f50a1e37ec0fb804f036a06e45e581311ed60f5207ac00d015629642018471022e055c72a8aad1c9a3a345588d95265e039a076c1f51795039e08b87d91bce49dc5a183b525120fc48968bcb23c6080c0ea81f5054a284c5e740b38a2613bc2b140ab801a03dc00580ab054612ac0198521011a045c3ec8157155e2ab45588ddd1a5239346c58d9516f209cc77b83f11bce158c26591cf09f620ac02188ff01d9023600689230da60232058cd95148207b44d981b712ce384455c8112815f12ac00581ed036e0fc40f78d291b0e04cc0a38765035e38040eb810c8157003409e80890da602ac255850126ba326452985210ac62dd45bb8cfd1b2a4a2c89f824881571a848bc4089827a002c08b8157155e2ac467e8d291b2a3aa4945830124ee3e7c87080439d6a3a6477c82ed0063073c099400d8086032c006828b0062010c0058893015635c46da8c41047a3aa40b2400d80860224045800b0062003444980ab032650a41358ccc8157002c018804304a2098c4048eb902c900c60068043016a002c0188089015602c4603808b101209441e440ab808602d4005800d0062022404591250016010c05a800d0062022406580cd0281022e065829c81130034021800b112621445d18c490115003602180cb0512070400684ad0112002c02180cb018e02ec44993150fd62ac47038d95162e3aa455f81ef066a483422490bc801b022402180cb001a02d4005810f0095022602180cb001a022400680290016010c06580cd11260a8c1618755180e36cc75d808ba41a098c4a540438086022c254800b11264c1c2ee815f1e7a063c0bc8ab11736131c58b8c4722ce0ccc19a882b08d2110c74c407b931201ec8d0408b8086022c055800b015e224c1f182850086002c0588b79267a31ac055800d0956039c1b740ab8016224c0588b7907be4cf41738b9b188e076474c851109da02aa057c08b0086002c449832920fa045428e80b1155a2e6c0578af91b82311c249849f1292076447b8a831d32132c264826d078a00fc182408b8116002c059804b0086224c0af81ab07c62e6c47583f701ea311c96c850f0aa63d2473d8afa811702cc021800b1126057c2ee8ab11bba063c0bc8a4116f20f7c085808b0521042e255836f1e9226c4276877c8167002c44980b3026a4bfc08585dd02e2050657d905e826b02cc14e810b8086002c0af8ddd16f24c8c5cd8c47112617740bc818f0356042c09a800b02be2ac47548893035621842f7410b8016057c5cd8c4715623aa408584970002000c1ae41359df2475405493048217010c290810b02f2063c59d84971df244640ad8f3b1bba13e427688488167010c00588930765010e02182890086022c14b4043838202cc213800d0166010c087c3bf054502ce00680430166022619b82a28087002c0e0815f15623aa490681d1112617bc1f48b9b188e3654044822d062a437c783804320ee0c1c0bc8b0b128a001c45588a91569022600581c11126057c5588ea90bde16ac90681d11b2a2ab47468aaf1a520034087807d14a204d40b8817904be0eb4205815307560efc9c981e10aee119424684af239623ac262880d103244b40448391050104d608a807d0016057c5588d9524ee3aa4906821f03a2224c2f78b9b188e2ab47268aaf1a5225141e48f13133204d46f381f8826b1ca485381f50ed204ca087c00b02be2ac4754920d03a2224c1f48b9b188e2ab47468e4d155e34a400683ff0bba0f8c0bc825f041a0b0c5339129132a446452e810f0a1e074a088c3390691043e22e8577233612bc25a837b12b50036006810f01960a2c071800b112604440e0894b18923754991810f018e50a488c918709e64c12088c00b075e044400682a28227002c6ca8ea9148207bc1f4867903350036071800b11260032088c0cb021f038c085c4bb00150426694842503aa0542078c24d17ee051a041c36d01050366253912902be3cf410e81e7156237746ca8c0703da201c396826926b502a627c84ed00e33a6475a882b238e01c2050c46116f9026e12983f726d6088c260407b94421dac51340738ace15a428d8cfa80e305e44a3406d84a605a2017c4a70f3100ae27f839c804f1b3c036402391e63ecc379939c802b0504392400b815200ac00a800b00f602840118027016a) (ReplayFast.packedGroup 6 0x7b41f491311efe07fc16a846f02d90166256800b1132001c065815f062a2ac417982f51b2a2c5c754927703da4a2419a81ff0bde0b54398816c80a3001c012800b001a023a012c297000f00340038025262a37745bc8e1d00a2016403781c080b3002c0128899000e4c545588b170e6603348ac8ea91b2a2abc8058cfd155a045425683e91cc60d341f881ef0be2396c473821f00fa0e9c02c824904be239203ec19b1c022ae45bf8add0b8e07543fb4059819a13c402e8ab522590146028805900df0a7401280070016226498a8ab1162e12a419982f5066a045428e8e39088645647548aad1c9a33ec566806f1fbe0e9a037c51d022a3cd4744826c80b3001c012800b262a2ac458b889909520cd408a851d1c72110c8ac8ea91b2a0fa40f785f103fe087c6ad8ac080a3001c012800b11324c545588b1722b23aa46ca8aad022a070425683e91cc601442f881ff0bde396c1f881ef066a087c22482d515fe2dfc56e8dcb1c22171c0ea835b04222a52012c007001a009402c818701920ca4066805480b3001c03780cd20fa37745bc80251fb2001c03780cd00fa003452981c108320a8c2388059102101be003807d001a294c64c806f004a001c28e8af680df0034003807d14a6326420781c1054620440658059811220648e592c0804b001c08a800d004a033402c80551bc5013e526804e80b3009406580cd018e02ec05a800700fa003452982a31932013c27784fb1cba3e045568ab1092639346e08ea9239e3ad459080591c0d013e2078094804b001c08a800d004a061c0ad8ddd16f2301c99e853710123ee402a4025800e01f4006802500de013c14e406f800e0454012815b15623aa45568dc11c9a01f40068a5319320a74006840f000e070428e811500fa002c28084f909da09547e8807f075601bc21b845f19f6039475a8e99159a2c2c59080590116000c0d791e10dea0c1202cc0070a3a045400585b100b216843e787d50dfa087c2f4408b8382147408a83a7013d01be2078fd100fe273404583811f7a01ba04fcf35199e09b2045c40f1fa227341c091ac80b3001401f91e0804b001c08a807d001a002c0ab8aad15623a346ca8ea9004a013c15184ab0a3a13ac27b81ef07e207b40db81b51d6a2d0c74c80db172606bc1f481891e9e38d4440882b12060f02027ca5309fa142420c83b1145220645014025800e01f40068a531932009415184ab1f010096006800700fa294c64c840f022a055c5588d95155a39345578cfd24ee02241d88255004a12ac28e84ed225a07bc1f881ed2512478c101823f036e1f3c0824025842a15dc40c91ca800f001c0e0804f0952002c44c800d004a033472c80cb053a09e415c833516362c5c5cd8da116ee0574403826b096d013e0068025000e013c0668e590196033413c905f05b614fa027c0070382003401280cd016a032c019804f2466001c0e08755181a375472a800d09de13ec02c9249174e2d0a02cc007038213ec277800b0eaa30046c58c071d76303457e8c031b0e1f2c0cf8521004a032c06380bb1c6e09d49df8adf04321bec37c8771137203cc5119227273a26240c5934313d601044d085ee809f001c0458025800e07040058025113212a40af8ab11bba2c5c7548a4116f2301c199891d009e14dc94c89b11e0e4c8c7f14025801a0164650800703820094919804e804b001c0e08059004a00340278755181a027c083811712462c7420181c122fa00cc82f806f06160e847b2409fa1aa013a02cc2e3009f001c14e8025804a001c15981c0804b001c0e0800d0016009444c84a902be2abc5588ddd19fa402c6948b171d522de419a8f95123a013c02c84fd0e660af42af85130a3244c40e084fd01720e9c11a819904850166006800703820094005815f1bba2de448e892109523e54027889915622c5c19982f1066a3aa45568e4d1cb201642af850f0a32427c743814d006e027c0d782c10dea4e5c4ec409f801a001c0e080250016057c6ee8b79123a248472c889909522ac458b833305e22ab47268ea9066a3e5402780590abe143c84f8e87029a00dc1f683530a32045c5578cfd011a1124121820316b217ba046c51913b20e9c70381d5152901660068e5905e20ae40058899000e070478483a907560db407f814d00223a1c287805901ca356c585882503a217ac1834059822e002c23782f904da09d410382030faa04c40b2404f97f2070449186d31c921fa427e855f0a1e2924773874f0272208c3a28d5e804b0034201802514b23e8c0068025009e045c00381c114b2148486b800d000e070420185ff00b212cc201895724b203ec14c4059801a100c21b836b26da0ea407d838109c2027a027ca59009d0096006802501ed013e2018470804b001c04680250381001e0069413001a013c0668e59019602d40038a590f4e45f45038a0304f208ac8324007809e00340668e5900a2001c05b8a531cba4332019ce590bfe3a2a003c5210956031c05d800b006601646ca8ea9000e07bc0f681171f3e1f6411781b504e6065c5408af91a2e2ef418b88b111fe39e202cc52116ee3a8a003c4ab0196031c05d800b1b2a3aa40f783f103da08bc0da8e07000e2afc5c78e3504c608f41378131217a1f444dc87650eea3222027c00d009e01640c392ff005e036202cc04f095a002c44c805902be)) (q (ReplayFast.packedGroup 6 0x43e00386d4821b001c373410b800e1b42084c0070dd5041600386e88203001c36b40ff800e05d207ec0071ac903ee0038d2681ef001c6bb40f5800e36fa079c007080103ae003841a81cf001c14940e5800e266a035c00700d5037e0038e6e81b7001c14f40d9800e102206bc0071bed033600384148197001c20e40c9800e34f2063c0071f8d030e0038bfa8177001c09d40b9800e04da05bc007050d02c600380d6815f001c09640ab800e037a050c0071829027e00380ea812b001c0be4093800e3392047c0071b7e0db41fd83eb06763392031c21f0be100060038063050e001c03180011ca1022e0038e508003022c0008a65011e024c3e385011b45024e003841526a9023e003808b000214040cf8063011e37e4728408f800e018c04580011ca2145428d80e30a02067c2558ceb085a30144db89b9141e2904947887b1541022e0038ced00c7018c000808b000e39bc0cf85211815022e00080630f96067c4028c0d1baa0212044c4ab1b4d018e0038d47000e0a9c00380010a02018c20a86eb0a4212ac2b18b7516e62ddc67e8d871b163654520808900ae2264045895911d6179425182db00b23c22011c881027a09dc011408b800e04f46c58e4d0fb24a3488e89bb2259015e6c38cfd027a460c02889b313622a2c4b3898503160bb474c928f2516015c7e94089800e000403184150dd601f49e88119103e024c013c00700f2009a03ec501027a1484255856316ea361c13b8b7714822dcc6c587d91dee01f48c183fd03164a3c1048fd280fb001c29085010956158c5b98d8b0fb23bdc09e8b751b0e09dc5bb8d9519fa44744db8b8d1846226c03e895911d6355c7a18263030a122203ec13d21be0bea031c06300eb001c6a34063800e0a9c00085010a4212ac2b18b7516ee361c6ca806301c60004280813d0a4212ac2b18b771482460c2a64063827a038c13b887b00470fc41fe4001800e0a7c0038293000e00ec0c380e30002067c0e091d11806361c4f9842d137626e44db8c05148230046c58c071b6636843e5927104ee259c778806311f223cc0118a13024e0bec0dc88930932122c23a406381c625047a1887b134e14b45504059800e04f405a90ed006e49f2000c00700020a7a02ac1b903d10006003803b0002061c149403d800e02d48768037058900060038293000e038c01e88fb007607046758c071b6625046008d8b177a303457e8c031a5213d4283819f0f964e840008893024d00063e5852f024a451c81691e3000203442104051893244aa025c0bf1a1900fe003807906960b6c1ba403d800e0a7c003829309ea141c01e804b000e070409e84ad0076061c8e887cb112a301c7ba80511d762624093803f1d69014607187d911f2250461e8c411b66362c52080c3144a26dc947404b800e1044025906f0ad60b5c6728dbf068e0c2c1ed90ed1ac5012e003803b030e29843e584110aee12bc1b58d4b06f900f627a8507007900fe071889703fe3ecc81d403d8a5a3ad409e803b030e1f2c071837d1b6a221c7d9403b800e0aaa015c325005500e627f8cb4804b04240d7821f0331004e1dd89c8801b0f44415400b848a078c1364007800e00ec0288fe5004a002c00680cd002600ec89481e702be377460380fd100e2de4032933d06222ac45208ea906de13ac7dc8e991796314c394872b007217ba01dc0250016004c00680cd02be37746038311156229047548b17155e34a400381c1007622642568e5b03fe059476b8177069a398c10f87311ec6072c03181e715960eec7cb403b80160034003804b02020a22006c013001600f40068899095200ec01f823d02ca2e8c72a8d8d1baa057419983bd096d00fe01e800d0952002c44c8013004a20246f18c39181a0ef46c7403b807a003401d84a900162264028801302be3cf49838ab10a22145c01f400d80260094003800d0016012c02a83b880a30e34012403d8026001c0e0803d00b20a2201ec0070016012c05a800d0026009420992da80733d144d640138016009400380390026033401e8899260e057c25492c709d613dc5588f3d1482123c4d88a1b240900f601c8013019a009400580070096040401e815f1bba2de460380a1050900f60068039080600f42ff8025000e002c1d8828f09c500f600980cd00a1004e01280390016001c0068e59007a02d40098899095209e415c833516362e846d08165047a202201dc4a900162264012819f062230e4606803b091e37542798f92807b009401c800b007a226498384a902be44a479e8ab1033e0674263848f007f2c5c7128443066900f60068e59004a00e4005800700a217fc925828f1f920ec201cc00b000e00340e08039019a00f40af889915620d3476b83151d521cc401f8f0708de49a201cc00d004a00e406582fc807300340038541080e0094005805105fa296c2bb848d00ea00e44908e49051e05243fa8eed0fe20054773836b08f221d40a2899e8073002c44c8025033a07044048c03181a301c6028e55010e3aec520815724ee07b494483b503fe17bc4d89183136600e42398865165a01be3de821280a30b8c012c06f00a20094254935d000e0a2a037c00700de01441488059051501be003828b001a396402880250952002c44c80070196057c5588ddd1b2a2c5c7548b79066a0ccc5fc90cd0522002c44c800724ee) (q (ReplayFast.packedGroup 6 0x2e54252844503d206e413281b50b8a40b2017d1f90059003600080a1005e00ec0b583ef189237540068565005e00ec27e807480af075402b416b805e01d406a803b001a04640988ea300be12ac5bb8b7903ea08d46ca8db32632125a017c001005e02860848484805f00bc042c2d701e6030c7e7402f80ea02840b5806d0fb223e4017803b001a02b4042813082ef2d0c2178bcb18f2087c11a8f5302c1021644988f90956158c0428b7716f226146ca8ea91b664a2489889410197343420f40a182d6000403687d911f200bc01d800d01e6043403c8075019604c42b1807d16ea2dcc5bc8cfd1c9a362c6d984a31f56289c51289411312063c0bc8be91df231e40bb842b040a270c0508a33016a02520bbc04d138e081c050416b805e00ec0068075021e04c408c84ab0ac62dd45bb8b7919fa3aa45208db31676008c4498df32306016a011c079029a056c04f8022819f029c060c1d10be1016e0bc85f104c6097c48b805a805f00bc47c803b001a046403a80cb0fb213b427c856717722dcc5bc887b110e362c6d981a700e102b60ea928d023a02b204bd12d15ae3aec89883e91a19023e27684f9014d021679089b080db02e4129808f00d9020e16c80e480fb01e4079804d01ca02bc16c8a91029211e425f404d80f203cc04a815b02ca4ffc911402f8076003403a810f09da13e4098802f02b6027c2558ea316ee2de45208db30046224c4a4894b136223b40c780a680470c2c0798022805f02ec079919b029a331c83080f5010620ca011c5cd007d003601d852102310006000800d010a13fc011851f005e067c965402f809a00ba034c8811df100be00680850046147c485800109fe0c940178b7516e6361c6c589f311ba25947a187d9023100be0008023010a13fc80d402380d2003401187c7033e00bc000808509fe0c943ff8c03180234a46c38d8b13e227cc46e92471dee259417d8d171f3214ac0e381bd058901a603480850a42022a034c00d00461f1c0cf802f0002021427f832505ee10b46018c05136e26e46c38a41033e37e4255851b251e220417d40398a3601a2011c131010a01d4000802f09fe008c08c402f8002021427f8039033e01f480b802f011501f6042803900fa0414532917880fb003401c87c711f20df201cc07d00ea04c409e800101aa021427f800d064a00e4067816b16ea375467e900b1b0e0924126802b07324a6c4f984d5012e1c3c15f93eb06d22c7c2de842f16a23c8c3e981bf178901f60868085001a03cc06580c1023201d403e8130819712ac09840c1801a23e40008085071e31246ea84ff0ad1026606083570731021601d8091001a00ec3e3819f0ffe301c6d98001064a23e44a08893001a00ec3e3819f03821ffc6038db300020c9447c89411806361c6948cfd010a27cc9c580db1072067c06a901f204a108c2c68b89034902160bb800080af047434a404d827a01d2017c7cb0a42375a006c00100ae0034026819f010a13fc0179017011500be01780de8123061c0734085801a036a026c075001b0004284813d009a0214048808500ae0004006809916ea00e4045408581ce0036026813d0002142400687cb030e4f2c17b80991805013608c817d027a000428480d5064a032c042852116ea2dcc0268cfd201634a46c380991b1602f4126934d028e04cc4f982af0e1e18ac7178ba90fae3e42065c13d0002142406a8057064a07040b680cb14be433444c84ad009a34c466d813f06822a220bec00d0231026609e80010a120354192900b1a52361c1cc813325360d7c4dd91fc801b0004192800d206623ec0c5400d80ae000409e850901aa0c940e0816d1ae201340678c3f1892311c67e900b1a52361c043824d017a2d4c1658a11026627cc9c5870f052a38bc00687d7131e16cc39a40678f96200c8b78c0c80af019c05b806700ae067c0c4817d0a4237e406f406780ae067c0c4817d00ce024670c901a80cf019c02b8189000203540cf817d064a022c40483f9085a300c4dc89bb19fa402c6948d8723fa0934124901f08460abc1cd87650132024410d406780ae062400080d5033e05f419287cb009a4f2c17b8c0319fa402c6948d87049a02f45a9842302660d7c3b2801b055e47f40338ea70735015e08c8075031205f4000832501aa04f4026805720362dd467e900b1a52361c12680bd00564d3409989f30eca211c00c8ec680af06240be80010316063409880238a42000419284ab0ac62dd45bb8d871b2a29040118056831b248c05d80f3021e01e423b802101f6040c4099018831704f400080d500bd062606d802d038205f4000832501aa04f401d842d10120fe44db89b91376300c6028cfd1a522904124824d060202640c1862b174a10bc5f4888100a105f6000817b89fe05de28480da82eb0c6c1018d0c82df00240ad81350129001e003866082db001c1134127800e049a016c007005905a6003904282cb001c8ed4163800e49320afc0070ce105760038d4a82b7001c8764157800e1c7a0aac00717d5054e0038550829b001c862414b800e05ea0a4c0071b2105160038a848287001c7db4141800e428209dc007169104de0038c44826b001c8ef4131800e0a9a096c00702c504660038cec81df001c0774117800e103208ac00707f501de003807680f3001c03c4113800e05ba06ec00701b9) (ReplayFast.packedGroup 6 0x23840144051800e22540e084ad007606744048c05148226c44c280511366460c6038ebb181a021c60180010f96019c94481ff24ea07b41da8b2d036a084a033c03b0f96001c44a81c1095a06744048c05148226c44c280511366460c6038db3177a300c67e8001024e23e44a0818f083e2e5490a820b04fe40944b58233040a009a02fc0971685009e6dc850a801b001c0288e6121bd001e00680b7001a022c013819d001a039c74e8006804f0464006c00d000e009c063808f018e009c02f80eb001a001c000810100cd023e06f800124f604c2033ce6714b2037c27e819d00cd009e06380df018e04c43e5800d000e009c48580f0804f017c07581011e6e031c000805f02621f2c01388071802362c00393a1131214bc51284a3181a37546018d2901ee03ac006811102a620d42468c6d0ac6131427c808f1142033a063c00d018e001c29787cb1b3d0446080908e818f000402f80eb02123f12013c00100be03ac0068007020a399c4ac8a5911d649cc063802701be03c6092852f000206744028c0d180e300457e8bbd1b16168452281f71e721a5c25193a1144a11cc02081c9245e3d4a013c07902a607f401340c78002017c00680eb020a399c52c895900f20ac4077905702c6331c1ba88b91a5d017e02f80df001a017c003852f056a01d202fc05f018e1f2c09840c780be003400388fb0a5e031c09840cf938205da063c19d23a2133c8ee8c01134a2bca03dc11b2135017e00680070956033c03d805f018e1f2c086407b91f614bc7518b791b6602845b98d8b09462dd48058cfd000205c406a84fd12860e6443d83591a2e3be463d807b068607d411a8bca819f224c3ae40c780be1f443ec8007001a23ec2978ea316e6362c2518b771b2a3704255803f05e20f3408d811f04ce353c0f4403f80f2045c1a582d9026a00fc057c095015717340ad405f800e003447d852f1d462de46d98b731b16370472684ab1f5600749d08a251312017a050c18f1669017e00388fb001a14bc3ae83d7110e20ac5418b25060a0f341e3811b09ae0d9a006c00d00b7024401d40339d762b5a006c0db000e23ec01d87cb082e003200ec11f1731003601d87cb000e23ec0e088071802362c9d08c07177a30345478afd0002261400681251e720c0c816400d80761f2c00388fb0382201c6008d8b2742261429784a3144a30145208c071d76300c67e819d005a016c44991b9099a05e406784a518ed001e019808b006602dc006800101e6001c048805f0bfe00cc00e819d09fa37e43e38807180633f40ce802f0072314c28d8515168634a406a83bb09fa40946028a41000212ac23e86fb06f20c740ca80a71359007612980b901e64dac055822301ea0fac1d0801c806700cc06f805f001a44bc6068dd5000e02442908ea2806700cc00680070122148402f87c7033a035427e8805180630346008cfd201634a46ea8d8b16a602f42b184fd01aa093421f83bb1dee124c74c8eb510562c840ca836901e20e6a019c001001a001c04880a101de00ca055c0f3015602bc1b6829926da36ac7b240a1800e0034048819d0562133c2468083a4b202ac0b4405f800e04046554007800e017c05b406d80023a6423e405f801a001c02f85210a723a8c06f405f81b6001e003800d00be23e43e3841680bf00340ce800701aa0004036805f005101b6006819d000e03540b8832723a207040168c03180e301467e8d291b6629045a983d9005e224c4a08051061100be06a81c2804703cc1a580830129001e00380b7000e037c0178521056a0032003c02f001a0284003806d033a1f1c4028c011b16301c6d98c0d1baa2bf447c85211bf23abc77b84a30ac626244d2849f1282063c0bc841f014e2b341028cdd1ce1001e050800d005e0dc4006802f033a008c4048c071b66224c00380c70901001e050800d033a00bc29091d11bf230346ea8563091a279c0ad800681430284036c08500d9031e50c8f790115028601784f909da00340ce80010f9614848e88c03180e30046948bbd1b16028447c80571d5e3bdc2518a25131233ec74c8b9518fe031c34792150b6234340d780d102a1031e1048f52814330046c58c071d7636cc0178521001a1f2c07980bb0046224c05088eb11da044457d815b198e41844198cd71eca0db41b5800f18da0b640634111980e3aec0678f788143224c513894102f2033a011c10b004500be06d80a10002044400680290f9607044038c011b16301c75d8bbd181a2bf46018cfd033a00bc2518a27144a261402d805702fa47e40b5417d840a270c13890e5048d05ae006800100521f2c08881c1100e301c6018cfd1d7602846008d8b005e128c513898500b628944da819d0b6e063c0bc83e1014e057c0c184af048e0dac100405b833a00b4449805b237100be006819d0142000408880290f9607044038c071b6630340438c0319fa149c296802f02d616dc59d818f00e105ae252818302bb07a412e82468143044405080da822303cc47c815d017641bc4af84b50221028600680a1000200a43e588071802362c0798a25136a47e41f0815f095e0dac9b684e901560892050c50f0142057607988eb11f2057400a91e9017639d407a815b12be331c7ad88328143003400080290a5a149c3e581c1100e301c6d98bbd181a021c01785b71676125c8fc818f00e2)))) (q (q (ReplayFast.packedGroup 6 0x1640238ff312922ee46248c410a32021c6ea8ea9251232d40ff8d5a80b305c427e85b4808f00ec011889509522ee401d8023112a12a44a48c491b1a011c0a283350572024a023c03b0046225402c83211292312461e8e8d09520314083812d01ca011c40681590309011e0008cf1021a011c38088230b321ee45aa40c5821a225404a815b018a05fc40b92671abd05fe0008a03147e05fa062cd8d0189008e000805900460424064411f8076147444989491892375401ccea30261008e03a8023112600ec4a48c41148231246ea8087187e33f402c83df264604c42558ea30ad24a2467b89b10a2633ec01a8e99074e343462980bf046625cc41281d112de1cbc35a4023807601e4011851d031205c403a813118b6035427e84ab16ea2dcc5bb8b79201637046ca8db3250e42dc1ce80390142250c15c81a510f60d441a58ef905e211e41e684bf023e10e46868eb5030206dc0f24189800200ec011851d00ea04c47518b7316f239346d981890f721fa4914929f0b421c0c10381b9179614920c4c05900ff0434678807f1045008e01d8075026212ac011817109fa09f42b44141814a0ada011c03b026201e40868085009a04b48308cc70046335c419407f80f2043440b8d5f0c1a05042e7815b00fd06160008d51021a33c4411879f035a3d6469d8d531d623c420bfc10d1849016608c805902d5029e280813d1e5e158c0bf8b7516ee034405f8d871b2a27c489689bf1f19016601d80a701c6016444c8941189237547ca8074814f029c0b5c1091ccd00ae00084ff064a04f491c80d516ea0d0467e900b1b0e09344bd934d00560d7c46e876500320b4c4e48c7115fd029e01d80a702d604248bc417f8956158c5ba8b7719fa34a46ca8a41000e00d40bf89b08257000427f812a82d7038c01d8059112625046208a411d5231246ea8087187e361c694816a82ff0b144c582c880bf038c01d8893128231047548c491baa021c61f8d871a52017c098417d854a2a220bbc001228600c44e4405f81c6140409e89f312ce224c2558563016600d41f4851900bd05ae000889301c601d40988501027a12ac4f88563016600d424883e9136a143c28c8d5d00bf017c05f83a480b3043402c814f02d6399a0b9c00109fe12a428e856116ea402c04c83dd16e637046c38cfd027a03541af88dd0682450c9a68ab71392047c53a416b807614740888c491baa0cc49f2829c829f000401d80750a023e4c5ba8b791b66044422c812b81aa04aa088c0e31cbd016608680590156399c01d8075019f000427f83250a3a04f491c80d5086a1aac5ba8341110e21ec67e900b22864d342eb40ab800200ec1fa80a780ea0cc45bc8db3071d0166000810d007601d4280807b026212ac02180d50ad204ac5ba4043807604c425580e3021a01d409e850100f2029c03e8941187e312461e8c4719fa34a46c38dd51d1a27cc13b89f10ac602cc4b3851900861f543e78a888087000474c8c7f0086025408382a50d2a073c4e44043827a02d402c8043131606e42dc873480fb01e403e82d71f96030c7428094814f000403c810d01fa02ac07d407b800236da037c4a709fa03542af8b7516e62ddc8058e4d162e007c01c807b003a01bc9cd401f8302007a039c35506b20d5c8808195063101be44888851d8101b62538e1480a707d410481328083201c75c81fe80730d640bf8398805305c46b8400d89f205ca003c4ed2505000606780b7005200340ce800700a6033c04580390002033c05b4001801a00a40038899095200040ce88091ef2300c6068c07180a26244c28987010e3aec520928903da0ed493b81ff0bde26cc596804100dd00e6067808b001a033c05b819d0052001c818800d0052029c06780b7033a20246028a41181a37540438c031a52300400384a90002302c80b807307be3a0c28a8039090e314c3e3811103de0614118806d063a08249d48bcc8223001c01484a90dee1bec03640f18d0e3032053c0cf016e033c0458029001a0674003889508fe0ad47bc8db507be14540c78179014d033e0038029173a003202dc10501e1003603a8119029e003402d8131000e226401480d524ae2dd48058dd509fa04fc2548b77148233f40569183000204441a184a1136607d4596405b8002016c52c8109019d04fe0ca82bf1a1e07445ed40ad846a44ec4d9400d80b603640148521000e053c44c800114b2042425481311a36433447587d9027e003405681630ac62dcc5bb8d8b1b2a3aa451281ef22623c9a0b1c4ed012e33ea0a7c1190052016c084800114b2001c48e8b731b82362c06784fd01aa2ddc5208b1716ea402c67e80f1095204c4088814f2306398c1a181f5046a1bf45e585db02c620940ca88e482c731f41c380290a42001c000837319be0af49ca414f800e00a448e8b77022213f406a8b731b162dd48058cfd0a42220c44787df094623941a1817f03ea08d478b4111836e053a078c0d91ccd033e0668e6680b7046402d8130806305e401840c781aa2d4c05e885c8123060c4b9408f817605340ad809f0b9a0d14417837480b7001c01484a9123a2ddc520805b19ea2de46d98d95000211047d98c4f00cf0ed493b897280b7001c014852100a322542548bb8805300ec04880290076001c44a82a901b500a602d80db000e2254000803b033a20246038db300a2) (ReplayFast.packedGroup 6 0x12c0c3800301c6067c6da80011a5a00ac4498023008a057a025c2b1000500fe0018001033e20246038db3181a37546018d871a52038c28e89471c3636d490883d724ca23dc24e8eb51d323be463f8451139246a200fc0ef0056045c78440038002000c084801f14a646f2001c0030261001647791c7000900ee5c68c4b226226cc008803b12e6339c10f85e70cfe054201dc429089641dc19740299f2a36741ca40038232000c03a40199c4a11142238a7e801b00641694009851a034c0de819b16610016000851318f627644b381db13e5000e01d8003095a225400f8009000a23dc026925716ea2dcc5bb8cfd162e398c02a803f00520354006403f8002000c44a84ad003e00243f48005009a495c5bb8a4100aa2c5c7318d9516ea34a467e88f711d613b427c8501149e0b7c0258b43167a3a6401f8c571332063c02f86fb0df2264402e89ab108a059a02fc4ad076a4c62025c0010a3a117c0db82f30aaa2cfc4e68d06801b012c006405580020152006c51d095a00341268249000e2d0c1038203036e0bcc6a7898d167d012e0008b950b86012c02ac777027a293c233404b849a09240c081748053000c44a800524ae2ddc58b8b791b6636545ba8cfd003e23c42208525095a398c00890f9076a0fc4076824c800b000400f80030012043c3f484ad11d6001428780390052305a01cc0bb0d7e045400a8043056d001600f8003001212b444a93e516ee365458b8029000a13b427c833310c61eb4023402980022de46d98b750fd203f40958029149e0cfa002c001021e007c47580bb01fa16ac2568895022a0ccc1788f6506da00140a2808e801312b447e88ef11ea00e427c80090a32276467d91c7031e110461f8c491a52021c6c6803f00a6012c11a823f00aa2f2a025cc09028d00fe11d8b310021002644a819327ca063c20f8b7516e62ddc67e8e4d1b2a2c5c004403991ea23bc47e84ad112a32d45ba8b7316ee2de467e8e4d1b2a2c5c6d984410a0a252c8e3800913b2060c01f8039048500fe128815c801312b40048011007e3434101928d046637f201fc1810666077c83b401181a2012a004c4ad024206d41da83f1093609d2001c03b0022000c28e8ea316ea402c0b880d509fa42dc04c8b771b2a12ac8964003800600440268073000201e408b805f026a043c3f4801f11d600fc00489cb027101ce0018011009a147421a89b5007d017e000810f003e23ac05790e8807f000408b8079021e1fa400f88eb007e017c40f838502de183202fc0011a0a120c43a812f0276267a026c51d1d462de46d98b771482365400f88f111ee12ac4498157129633dc0c78b8d1896019a008c0010956000c08787e9003e23ac05d80fd0d7e00440b884fd182e37cc5ba80790b92172c09580fb11ae0502008c001003e23ac05d808523fd001600088930956158c5bb8ea91482179c4d881d110be47540bc8df28007007c001803b01aa05c447a88ef11fa12ac27e8c1700b22dd45bb8b7919fa402c6ca8db307322c4c28280c7046a4c62001c03b003e23f400880030002293c03c810d01e600140ad807f025a0c2c406804d147e3f743fd400580f200ac07986e10129000e255801f11de23f4449805f09da13e4039818f00fa14644ec816312962c840018005017e047461e8363011901f644986b280e723d447788fd0ff2471c5f480971d6a276458f80bf040604740ea81b706c6027202fc893002212ac00f88f51be6063c20f91c70ad2313c5ba8b7719fa36547548a41251244c467b8d0d017e080c056809104850046255801f11fa03cc071813d0a02017c086807d0022258c698401180be01e4280813d01c612ac47e80f311ea23bc3fc91c7171a2e2463d8aff002227642b18b7516e633f46948d871c9a49c44f88073000e05da039c0b501a202542c6810702c21a048f140118a0204f4255843912ce060c02689f301ca322c00882d1089d017e280813d01c612ac4498d3112c6259c8e389d9014d016610381f500a63e141244033876a00cc0314051826e0532021c001124e1eca01cc25d03c900ae00082d905b60b5c0728d3b23fd008e079812d02c9007e08c802b0072226401d84a90046010c06680d9026201d428e801e808700ac01c8899007625246248dd5008614749f281308087008c0158039113200ec4a48c491baa12a408a8c1700e900e608c802301d6045c0b8802b112625146248dd5007603cc28e80388057046400080230056293c03a803b026212ac021805100b6033428e84fd0abe2dd45b98cfd2016370402c81250246307c68a83cb079a0d5c0399389030600bc54d896109cd0166000940e80a3010c01d81310046225402880590229010e01d802301d603cc08b81710b1d00ae03a803b0056008c2808f9316f236cc08880cd01b20c940b98118805700ac03a4019803207ba015c023022e03cc01d802b0231008e08c80750002008c5298a4f0076010c067833116f236cc088811f0155010e0008023149e294c0718043112625046208ea900be3e2c07e4043800200ec0118a4f0a02294c0628043026204ac80740c58002008c0a78a4e8047008c08c406f97c225ca023c4a903d9007e06a84fd00de157c5ba8b7316ee37548058dc11b2a007c09f81ed04ce2ada011c16b0046011c028c03b0a3a0142023c075026200ec01188950952)) (q (ReplayFast.packedGroup 6 0x25944ec8b43160a0024006839a8027000c0088187095644bc6068dd50026176400a4013800600040088187225e30346ea80871806361c69484ab0016067c19284ff085a27cc0598df912ce259428c842f168631e40048379002500260018011030e12ac00580d5001100560008ca10023002c008801501b6000c0b8819d02aa431c6e388950059005600880db0006002c00a889505510056001800100220054016800b02e2067406a83f91012301c6d98c031a5200c40ea801712821a1447a87c9028e33f45a9802f181a2bf4043912d1bce0ba474c91e3038a20aa00bc003001603540ce8809180633f45a9802f181a021c443887b1df2448475a40158006000400580d5033a05c44048c031a52051c67e8b53005e30145208c071b6630340438d870022224c0d791b9055a23ac1bf850906be3ca405e89c918f210bc5f3849900690046001800b064e0044449888710f612ac44a8015181a301c6ea8db324223a8c2ec85690a26137410b8ef9113a005a00ac00300222254449800b064e44bc29b81a5113a005c00a8524802f00040858079017624c407d834501b90056001800b1892311c6ea8da124223f644038fb90f8a0122008c003001605c40948db5199a3124623821d03ce1f146ea8da100921bf49088fb913a1002e0008003001600442568015030e15b406680d702861f24897889919463dd41778c0d180e01042d780871d7600740f7806318ae113436440158002005406d8019024e007c00b8d2c803f000c000800b095a225400a801101b6006409387c91eea260c0ce8809181a021c0d48c071b662ef46018a5124ea437c0f783f1076a06041e183a7003e23ac47a8a43132226d462b8bd3169d007e4a0868f031e05e44328ed28033000c0058895095a00440ce8033101230346038c05010e3aec52092750bde07fc4d889b310ca01bc00e4015801612b402580ef0032005400f8003112a147485981931c2a2ee410e81e7031e1f147b9401f821605340b481448033000c025800b112a12b40088c4d059a144c28c8018802f000c0ce87c91002301c5de8125181a2bf45228377001636cc04391630882125441540158006012c00584a700221f24897806d181a144c28c80871baa10ec65a40118006002c0cf8015030e038c4048c0d180e30140438db3148212b444a8bc91362250442f8011002e05b48e38c5d003b00042568060802f0004001819f101230145209049095a26cc6038ebb181a021c600801d07d217c41f890df03de29b47008e0b0f7e075c4df8bcc8023000c0c380e3033e20246038db3112a25046028a41095a26c442f8c0d010e06a45e48c0319fa005c0b687f911de0044415928b0929005e000885f181a021c25681a9112a301c75d83f121be005c37185ee802f301c75d81ff112e44c416e80110ff10056001800b094e0054066856d062230346ea80b3002e050c00ec003062230145208c071d763034043889921be07bc33c83e9209237fa00bcedf00050056001800b094e067c071803f202e202470d8db5022a140427784fb180e0c3c287851913b221fc44580ef1d3236cc77c8e9b00e2227447580bb021600541a280508017000c0008017003e061c52880db033a008c4048c03180e301467e8ebb14820074016889307d201341d680b502b600dc078804f1a1a046c101800b0492148c2948026809f063c4498c51083e013c4d889b300ab262c4b986f900ad013e0008a51075a044c02a400b8006063c0ce8809180e3aec44983e9180a29046068afd180633f48a391e30f7e013c02b8499074e002a02bc893136226cc4328b2d043e332a02ac001022e12346c98350809f00040bc818f11263be4231404d8006007c0c3801d005a036c022c19d218d00760018001003e005c06d819d030e20246038bbd181a021c0118a51022e1f2447e8057003a143c9eb8576803b000c00f8187002e036c0ce802311fa1f244048c07177a049434b8057008a0a9434a8377181a2bf45228db3010e300c6948cfd228e00746a7804d1282063c10583d304990136443887b1da501160018809180e3aec44985af0b6246e41f480ca80470004161401f8006005c00f851d0956012c077802118163a8c70a821d03ce2de43e28bcb01d10086000804e803f045c015804b01de3c2200bc02301b6008c077801f022e00fc022810500f202540838017004204d200bc003095614740cf87c901f237e46068c07180a13bc27d8afd177a29048a3929f0b420ddc0db8e11085e3a642798a9f18f2005c4f282ed194621644d640178002000c07c8c031b0e34a40cf8ce317960b1c1bc820f02c2005c0584045803e00fc02281010002007c01f80451b5a093a022c003000212ac0cf8809180a290469c8c07177a303457e851d1bf213ec27781250f920ddc8a385a1036e2cf474c8c5710565024484817c8047000c00f819f0096061c0718023008a23f4863810a808b0004001818719d6301c6d98bbd181a2bf46018d8701c6067c5ec8941112621ec0b681250f920ddc1528a451df2345c63d8ce313922f2c21691470a0e14a475a40238006007c025818719d6301c6d98bbd1806361c071819f004623f4863816c80470004001818701c62f644a0889310f605b403c81250f920ddc15286971df2345c2d58c7b0c1a0964671875b0e4e2f2a00fc01f0006) (q (ReplayFast.packedGroup 6 0x294051800f006e0c32001c325180a29046018d871a52000c0998009115a001a005c0050032011c0184005802200fc6068c071baa36cc00280450042006c91f81f10056005a002c03f181a37540208c071b66002c0198011000a005c011801f091a0132005c04100a6010c022817b001600e40174005800a0052005c5350015014e032800a8003000400291d480a300140dd40038846000a027c7650015013600281528097002c193800280933ca40014009801236ba023c56d0005011699e800a80873f640054041a4ae002a01fc809000500f600083b0807700040028930807300140804037800228da01ac00501f500ce00480f68063000400280d6805f0004064402d800a02ea015c4ed001500a627e800a804f12a40054025833a000a011c501001500862b2800a803f158c005401b8ace002a008c51d0015003e35f80058012001406f40078002002c37d89f313e2259c4e48c7918f610bc013849322ad00160058003001e067427e80051c32004a002c0030012000400580050022041400780d509fa0674064800d064a03e43e480591806303467e8d291b0e2bf412680bd000e0eec211835f0eca020400d89c902424efc63c40118006002c004800f01aa13f40ce88091806303467e8dd5049a004c0089239267a0f7c95f856515c6144401240139f26002a008c0030016003c06a84fd033a20246018cfd0492361c00884d906be004a008c003001600040ce800f01aa20246018d29077613f467e824d049230145208c07177a30346ea8005002210a424f8191089a158c4d9888d1102009c5eb8d1716d630cc299890d04c20f02008c003001206744048c03003e022c001800b033a20246068dd5001e13f42b180d5180634a41dd851913b22cf40138c570021007e001800b0002003c06a819d1a520eec6c384931d3231fc009832506be014c4e4401380020014650400f8006004c004808b0012003c06f4011800230145208c071d763232007c003001600040078c051482301c75d8bbd181a375457e87c9000a033400f81250a3a4a7c2d09257148a0ddc0118255149a050c00885630042056c01b802908be11cc21b89ad139a25844ff40298016002427c8cfb1d6a0e9c5668027035e265c0e4401180160ddc24f84931d6a009c060837722460042013c88d00d1008e001800b0f92003c6068afd003e14749468c07177a04941bb8a451baa2a3c6018d870a0209dc2b1849f09263ad45908ef906ce24241e788690d2d007e000800f181a3754002850300163e5400cc00900022484066802b003231b42a4836b1e124d940ad40198012020a009c19d002d00160048003000a067406f40058012022c005800502e2003c6068c071baa36cc9918065128e14345898e99238e13ac98240058012037c006800b000a003c6068c071baa36cc00f80130031007e00584a90b4e4c8c22080a90ad100660048077001200ac06185ba800b002406f80090116000c005819d1012301c6d98c0d1baa0014009c0131fb1001600580030f9206744048c071b660b846028a411d7630346c68c031a52224c08a80050032063c0bc801d0952395c2d3803b0a0900760008009022a03dc01585bb025a056c18584b9068e35445874019808a000a002c0030012002c3e4819d1012301c6d982e1181a375457e8c031b0e34a4449829b0052140407180f704ee250447a88ef000a00f42b180950926041c8a940178012037a007ce2b00050036004808a80170704004c00901ce002405b800f001a140427e800b002b000452680d68017000c000819d1012301c6d98c0d1baa003427c84ed09fa002400787f50016129c18780170216154c4988038801f000c0ce800b101230346ea800f09fa32d2007c001000606744048c051482301c75d8c0d010e003c00584a7019a003428084ed09f229340a18899008e3de44d981ff08e63d84033400f8006067400584a71012405c70d8c0d180e13b427c80871b66169c220838b00e1002e00480e7001212ac005800f002a02dc0018001033a13f428084ed09f220246068c071baa36cc00b81011d1d005e1eb8455267a3a6407081d8802b002405b80030002003c005819d09fa14044048c0d180e37546d980131d1e03fc010401391fa02844a4933d10f602a2006c00d0005004634b83771545002e004800b001e13f405b400d833a1eac001400b8006000407980090172154c021800b001a004414d893125b23a1c0ad8cd7198e20ca008c003000200ac007809301ea002c004800d112603cc05c8553095602dc04a819d0a0213b427c80b502b6027c03588091ef20a8496c809b180e301469d84371d76290441a845f19ee3ad47088ef918960152007c003001212ac26880b6801b00040798553017224849b581650495002e00080f30012154c05c8043005601e41a8814902ca11e41858cd7097e20cc2298f590126003a004c003002200242b6800b000236b40808e648017000c00880090ada061c00584ab0f9244bc70a8da3181a301c289851d09ee021c6c68ebb00b6226438640098002000c00487c50f7e002c00881870026040406484ff064a067c4048df91806144c28c8d8721b900260008003001600440c380130202032427f8325033e36b407584ab100602246018c0d0a1e144c28c851d0296402c6c38087061a09dc4f9835312ce) (ReplayFast.packedGroup 2 0x2e00940068005000600fc000804b002d00066038db3181a007444a8441129625240bc800110c6009c6c74003802e00fc6068dd51806361c67e800b000a036401c803b005a00a406a8b53002601241268033006a00f4192835f009e000c028807b0206))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700175 : (runProg 6 (evenMask 217) (s700175,get4 s700175 0) p700175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h4 h24 h40 h44 h60 h64 h80 h94 h109 h116 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z2457 u16 16) u40 40) u44 44),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z618,(R Z3207 u94 94),Z618,Z618⟩,⟨Z1233,Z3758,Z1233,Z1233⟩,Z1859⟩,⟨⟨Z190,(R u60 Z2636 60),Z190,Z190⟩,⟨(R u80 Z760 80),Z3327,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u89 Z1379 89),Z3873,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z1991⟩,⟨⟨Z297,Z2802,Z297,Z297⟩,⟨Z955,Z3489,Z955,Z955⟩,Z1516,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z470,(R (R Z2996 u121 121) u124 124),Z470,Z470⟩,⟨Z1095,Z3632,Z1095,Z1095⟩,Z1726,Z2338⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u80 Z2481 80),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z652,(R Z3233 u64 64),Z652,Z652⟩,⟨Z1249,Z3787,Z1249,Z1249⟩,Z1886⟩,⟨⟨(R u65 Z225 65),(R u49 Z2686 49),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u80 Z818 80),Z3375,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1408,Z3901,Z1408,Z1408⟩,Z2007⟩,⟨⟨Z318,Z2822,Z318,Z318⟩,⟨(R Z986 u81 81),Z3522,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1563,(R u105 Z2152 105)⟩,⟨⟨Z498,(R u60 Z3054 60),Z498,Z498⟩,⟨Z1124,Z3658,Z1124,Z1124⟩,Z1757,Z2368⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2528 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z691,Z3258,Z691,Z691⟩,⟨(R u25 Z1292 25),Z3828,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1931⟩,⟨⟨Z257,(R Z2731 u118 118),Z257,Z257⟩,⟨Z897,Z3418,Z897,Z897⟩,(R Z1445 u124 124),Z2028⟩,⟨⟨Z342,(R (R Z2861 u40 40) u64 64),Z342,Z342⟩,⟨Z1026,Z3559,Z1026,Z1026⟩,Z1587,(R u105 Z2208 105)⟩,⟨⟨Z529,Z3119,Z529,Z529⟩,⟨Z1167,Z3688,Z1167,Z1167⟩,(R Z1787 u33 33),Z2387⟩⟩,⟨⟨⟨Z174,(R u49 Z2587 49),Z174,Z174⟩,⟨Z738,(R Z3311 u124 124),Z738,Z738⟩,⟨(R u25 Z1342 25),Z3857,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1955⟩,⟨⟨Z277,Z2754,Z277,Z277⟩,⟨Z925,Z3446,Z925,Z925⟩,(R u89 Z1486 89),Z2071⟩,⟨⟨Z380,Z2946,Z380,Z380⟩,⟨(R Z1063 u17 17),Z3601,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R (R Z1628 u24 24) u64 64),(R u41 Z2277 41)⟩,⟨⟨Z565,Z3168,Z565,Z565⟩,⟨Z1189,Z3724,Z1189,Z1189⟩,(R Z1817 u97 97),Z2408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z627,Z3211,Z627,Z627⟩,⟨Z1237,Z3762,Z1237,Z1237⟩,(R Z1867 u116 116)⟩,⟨⟨Z194,Z2640,Z194,Z194⟩,⟨(R u80 Z806 80),Z3333,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u89 Z1383 89),Z3878,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1995⟩,⟨⟨Z302,Z2806,Z302,Z302⟩,⟨Z967,Z3496,Z967,Z967⟩,Z1520,(R u41 Z2124 41)⟩,⟨⟨Z474,(R u60 Z3006 60),Z474,Z474⟩,⟨Z1105,Z3639,Z1105,Z1105⟩,Z1732,Z2342⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2495 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3238,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,⟨(R u25 Z1256 25),Z3808,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R Z1896 u33 33)⟩,⟨⟨(R u65 Z232 65),(R u49 Z2693 49),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u80 Z822 80),Z3385,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u60 Z1412 60),Z3907,(R u60 Z1412 60),(R u60 Z1412 60)⟩,Z2016⟩,⟨⟨Z326,Z2829,Z326,Z326⟩,⟨Z998,Z3531,Z998,Z998⟩,Z1570,(R u41 Z2181 41)⟩,⟨⟨(R Z506 u73 73),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R (R Z1143 u94 94) u118 118),Z3668,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R Z1763 u97 97),Z2372⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u49 Z2532 49),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z695 u16 16),Z3262,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u25 Z1296 25),Z3832,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1941⟩,⟨⟨Z261,Z2742,Z261,Z261⟩,⟨Z902,Z3425,Z902,Z902⟩,(R u25 Z1452 25),Z2059⟩,⟨⟨Z346,(R (R (R Z2865 u24 24) u40 40) u64 64),Z346,Z346⟩,⟨(R Z1037 u116 116),Z3566,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1594,(R u105 Z2212 105)⟩,⟨⟨(R Z536 u9 9),(R Z3131 u57 57),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1171 u24 24),Z3703,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1796,Z2391⟩⟩,⟨⟨⟨Z178,(R u49 Z2591 49),Z178,Z178⟩,⟨Z743,(R Z3315 u124 124),Z743,Z743⟩,⟨(R u25 Z1352 25),Z3861,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z1963⟩,⟨⟨Z284,Z2759,Z284,Z284⟩,⟨(R Z930 u81 81),Z3452,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1497 u94 94),Z2075⟩,⟨⟨Z385,(R u60 Z2960 60),Z385,Z385⟩,⟨(R Z1068 u17 17),Z3609,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u41 Z2287 41)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3178,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1193,Z3739,Z1193,Z1193⟩,(R (R (R Z1840 u4 4) u40 40) u44 44),Z2416⟩⟩⟩,⟨⟨⟨⟨Z35,(R u80 Z2470 80),Z35,Z35⟩,⟨Z634,Z3225,Z634,Z634⟩,⟨Z1241,Z3767,Z1241,Z1241⟩,Z1871⟩,⟨⟨(R u1 Z201 1),Z2644,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u80 Z810 80),Z3340,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1400,Z3882,Z1400,Z1400⟩,(R Z1999 u40 40)⟩,⟨⟨Z306,Z2813,Z306,Z306⟩,⟨Z971,Z3505,Z971,Z971⟩,Z1555,(R Z2143 u44 44)⟩,⟨⟨Z478,(R Z3025 u57 57),Z478,Z478⟩,⟨Z1115,Z3645,Z1115,Z1115⟩,Z1749,Z2346⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2511 113),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z677,Z3243,Z677,Z677⟩,⟨(R u89 Z1272 89),Z3816,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1907⟩,⟨⟨(R u65 Z239 65),(R u49 Z2700 49),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u80 Z826 80),Z3394,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1426,Z3911,Z1426,Z1426⟩,Z2020⟩,⟨⟨Z331,Z2833,Z331,Z331⟩,⟨(R (R Z1012 u4 4) u24 24),Z3538,(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,Z1575,(R u41 Z2185 41)⟩,⟨⟨(R Z510 u73 73),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R (R Z1147 u94 94) u118 118),Z3674,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1772,(R Z2376 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u113 Z2558 113),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u80 Z699 80),Z3294,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u89 Z1316 89),Z3848,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1945 u40 40)⟩,⟨⟨Z265,Z2746,Z265,Z265⟩,⟨(R Z906 u17 17),Z3432,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u25 Z1459 25),Z2063⟩,⟨⟨Z352,Z2876,Z352,Z352⟩,⟨(R Z1041 u116 116),Z3575,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1598,Z2258⟩,⟨⟨Z545,Z3146,Z545,Z545⟩,⟨Z1175,Z3710,Z1175,Z1175⟩,Z1800,Z2398⟩⟩,⟨⟨⟨Z182,(R u113 Z2614 113),Z182,Z182⟩,⟨(R Z747 u16 16),Z3319,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u25 Z1356 25),Z3865,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z1972⟩,⟨⟨Z288,Z2791,Z288,Z288⟩,⟨Z936,Z3458,Z936,Z936⟩,Z1508,Z2080⟩,⟨⟨Z391,Z2965,Z391,Z391⟩,⟨Z1076,Z3613,Z1076,Z1076⟩,(R u80 Z1642 80),(R u41 Z2294 41)⟩,⟨⟨(R u80 Z592 80),(R Z3182 u64 64),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1198,Z3746,Z1198,Z1198⟩,(R (R (R Z1844 u4 4) u40 40) u44 44),Z2426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u80 Z2476 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z643 u9 9),Z3229,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1245,Z3774,Z1245,Z1245⟩,Z1879⟩,⟨⟨(R u1 Z212 1),(R u60 Z2648 60),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u80 Z814 80),Z3347,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u60 Z1404 60),Z3893,(R u60 Z1404 60),(R u60 Z1404 60)⟩,Z2003⟩,⟨⟨Z310,Z2818,Z310,Z310⟩,⟨Z981,Z3512,Z981,Z981⟩,Z1559,(R u105 Z2147 105)⟩,⟨⟨(R Z483 u9 9),(R (R Z3046 u121 121) u124 124),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1119 u24 24),Z3652,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1753,Z2351⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2524 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z681,Z3248,Z681,Z681⟩,⟨Z1288,Z3824,Z1288,Z1288⟩,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨Z250,(R u113 Z2720 113),Z250,Z250⟩,⟨Z883,Z3412,Z883,Z883⟩,Z1434,Z2024⟩,⟨⟨Z335,Z2837,Z335,Z335⟩,⟨Z1017,Z3543,Z1017,Z1017⟩,Z1583,(R u105 Z2198 105)⟩,⟨⟨Z519,Z3108,Z519,Z519⟩,⟨Z1163,Z3680,Z1163,Z1163⟩,Z1782,Z2382⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2577 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z724,Z3304,Z724,Z724⟩,⟨(R u89 Z1323 89),Z3853,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1949⟩,⟨⟨Z270,Z2750,Z270,Z270⟩,⟨Z921,Z3437,Z921,Z921⟩,(R u25 Z1466 25),Z2067⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R (R Z2889 u116 116) u118 118),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1046,Z3591,Z1046,Z1046⟩,Z1602,Z2267⟩,⟨⟨(R Z559 u73 73),Z3158,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1180,Z3716,Z1180,Z1180⟩,Z1810,Z2402⟩⟩,⟨⟨⟨Z186,(R Z2626 u116 116),Z186,Z186⟩,⟨(R u80 Z753 80),Z3323,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u89 Z1369 89),Z3869,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R Z1976 u118 118)⟩,⟨⟨Z292,Z2795,Z292,Z292⟩,⟨Z944,Z3464,Z944,Z944⟩,Z1512,(R u41 Z2086 41)⟩,⟨⟨(R u80 Z397 80),Z2991,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1083,Z3617,Z1083,Z1083⟩,Z1712,Z2331⟩,⟨⟨(R u80 Z604 80),Z3190,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1229,Z3753,Z1229,Z1229⟩,Z1849,(R Z2431 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z2458 u16 16) u44 44) u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z620,(R (R Z3208 u94 94) u118 118),Z620,Z620⟩,⟨Z1234,Z3759,Z1234,Z1234⟩,Z1862⟩,⟨⟨Z191,(R u60 Z2637 60),Z191,Z191⟩,⟨Z776,Z3328,Z776,Z776⟩,⟨(R u89 Z1380 89),Z3874,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z1992⟩,⟨⟨Z298,Z2803,Z298,Z298⟩,⟨Z956,Z3491,Z956,Z956⟩,Z1517,Z2117⟩,⟨⟨Z471,Z2999,Z471,Z471⟩,⟨Z1102,Z3633,Z1102,Z1102⟩,Z1727,Z2339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2482,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z658,(R Z3234 u64 64),Z658,Z658⟩,⟨Z1251,Z3793,Z1251,Z1251⟩,Z1887⟩,⟨⟨(R u65 Z226 65),(R u49 Z2687 49),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u80 Z819 80),Z3378,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u60 Z1409 60),Z3902,(R u60 Z1409 60),(R u60 Z1409 60)⟩,Z2009⟩,⟨⟨Z319,Z2823,Z319,Z319⟩,⟨(R Z988 u81 81),Z3524,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1567,(R u105 Z2153 105)⟩,⟨⟨Z502,(R u60 Z3056 60),Z502,Z502⟩,⟨Z1127,Z3660,Z1127,Z1127⟩,(R Z1760 u97 97),Z2369⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2529 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z692 u16 16),Z3259,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u25 Z1293 25),Z3829,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1932⟩,⟨⟨Z258,Z2736,Z258,Z258⟩,⟨Z898,Z3420,Z898,Z898⟩,(R Z1446 u124 124),Z2029⟩,⟨⟨Z343,(R (R Z2862 u24 24) u64 64),Z343,Z343⟩,⟨Z1027,Z3560,Z1027,Z1027⟩,Z1588,(R u105 Z2209 105)⟩,⟨⟨Z530,Z3121,Z530,Z530⟩,⟨Z1168,Z3697,Z1168,Z1168⟩,(R Z1788 u33 33),Z2388⟩⟩,⟨⟨⟨Z175,(R u49 Z2588 49),Z175,Z175⟩,⟨Z739,(R Z3312 u124 124),Z739,Z739⟩,⟨(R u25 Z1343 25),Z3858,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1957⟩,⟨⟨Z281,Z2755,Z281,Z281⟩,⟨Z926,Z3447,Z926,Z926⟩,(R u89 Z1490 89),Z2072⟩,⟨⟨(R u80 Z381 80),(R u60 Z2957 60),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1064 u17 17),Z3603,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R (R Z1629 u16 16) u64 64),(R u41 Z2281 41)⟩,⟨⟨Z568,Z3175,Z568,Z568⟩,⟨Z1190,Z3733,Z1190,Z1190⟩,Z1818,Z2413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2464,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z628,Z3222,Z628,Z628⟩,⟨Z1238,Z3763,Z1238,Z1238⟩,(R Z1868 u116 116)⟩,⟨⟨(R u1 Z195 1),Z2641,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z807 80),Z3335,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1392,Z3879,Z1392,Z1392⟩,Z1996⟩,⟨⟨Z303,Z2807,Z303,Z303⟩,⟨Z968,Z3500,Z968,Z968⟩,Z1522,(R u41 Z2125 41)⟩,⟨⟨Z475,(R u60 Z3007 60),Z475,Z475⟩,⟨Z1112,Z3641,Z1112,Z1112⟩,(R Z1735 u33 33),Z2343⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3239,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,⟨(R u25 Z1257 25),Z3810,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R Z1897 u33 33)⟩,⟨⟨(R u65 Z233 65),(R u49 Z2694 49),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u80 Z823 80),Z3390,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u60 Z1413 60),Z3908,(R u60 Z1413 60),(R u60 Z1413 60)⟩,Z2017⟩,⟨⟨Z328,Z2830,Z328,Z328⟩,⟨Z1004,Z3533,Z1004,Z1004⟩,Z1571,(R u41 Z2182 41)⟩,⟨⟨(R Z507 u73 73),(R (R u60 Z3074 60) u64 64),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R Z1144 u118 118),Z3670,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1765,Z2373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2548,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z696,Z3263,Z696,Z696⟩,⟨(R u25 Z1297 25),Z3842,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1942⟩,⟨⟨Z262,Z2743,Z262,Z262⟩,⟨Z903,Z3427,Z903,Z903⟩,(R u25 Z1453 25),Z2060⟩,⟨⟨Z347,(R (R (R Z2866 u24 24) u40 40) u64 64),Z347,Z347⟩,⟨(R Z1038 u116 116),Z3569,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1595,Z2221⟩,⟨⟨(R Z538 u9 9),Z3133,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R Z1172 u24 24),Z3704,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1797,Z2392⟩⟩,⟨⟨⟨Z179,Z2600,Z179,Z179⟩,⟨Z744,(R Z3316 u124 124),Z744,Z744⟩,⟨(R u25 Z1353 25),Z3862,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z1965⟩,⟨⟨Z285,Z2787,Z285,Z285⟩,⟨(R Z932 u81 81),Z3454,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1502,Z2076⟩,⟨⟨(R u80 Z387 80),(R u60 Z2962 60),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1070,Z3610,Z1070,Z1070⟩,(R u80 Z1638 80),(R u41 Z2288 41)⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z3179 u64 64),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1195,Z3741,Z1195,Z1195⟩,(R (R Z1841 u4 4) u40 40),Z2417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u80 Z2471 80),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z638,Z3226,Z638,Z638⟩,⟨Z1242,Z3769,Z1242,Z1242⟩,Z1873⟩,⟨⟨(R u1 Z206 1),(R u60 Z2645 60),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u80 Z811 80),Z3341,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u60 Z1401 60),Z3883,(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R Z2000 u40 40)⟩,⟨⟨Z307,Z2815,Z307,Z307⟩,⟨Z972,Z3506,Z972,Z972⟩,Z1556,(R u105 Z2144 105)⟩,⟨⟨Z479,Z3042,Z479,Z479⟩,⟨(R Z1116 u24 24),Z3647,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1750,Z2347⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z678,Z3245,Z678,Z678⟩,⟨(R u89 Z1273 89),Z3820,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1913⟩,⟨⟨Z244,Z2705,Z244,Z244⟩,⟨(R u80 Z827 80),Z3395,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1428,Z3915,Z1428,Z1428⟩,Z2021⟩,⟨⟨Z332,Z2834,Z332,Z332⟩,⟨(R (R Z1014 u4 4) u24 24),Z3539,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,Z1579,(R u41 Z2186 41)⟩,⟨⟨Z512,(R (R u60 (R Z3078 u44 44) 60) u64 64),Z512,Z512⟩,⟨Z1148,Z3675,Z1148,Z1148⟩,Z1773,(R Z2377 u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2574 u116 116) u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u80 Z708 80),Z3298,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u89 Z1317 89),Z3849,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z1946 u40 40)⟩,⟨⟨Z266,Z2747,Z266,Z266⟩,⟨(R Z907 u17 17),Z3433,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1460 25),Z2064⟩,⟨⟨Z353,Z2886,Z353,Z353⟩,⟨Z1042,Z3577,Z1042,Z1042⟩,Z1599,Z2260⟩,⟨⟨Z548,(R (R Z3154 u109 109) u121 121),Z548,Z548⟩,⟨Z1176,Z3712,Z1176,Z1176⟩,Z1801,Z2399⟩⟩,⟨⟨⟨Z183,(R u113 Z2615 113),Z183,Z183⟩,⟨(R Z748 u16 16),Z3320,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u25 Z1357 25),Z3866,(R u25 Z1357 25),(R u25 Z1357 25)⟩,(R Z1973 u118 118)⟩,⟨⟨Z289,Z2792,Z289,Z289⟩,⟨Z941,Z3460,Z941,Z941⟩,Z1509,Z2081⟩,⟨⟨(R u80 Z393 80),(R Z2971 u57 57),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1077,Z3614,Z1077,Z1077⟩,(R u80 Z1651 80),(R u41 Z2295 41)⟩,⟨⟨(R u80 Z598 80),(R Z3184 u64 64),(R u80 Z598 80),(R u80 Z598 80)⟩,⟨Z1199,Z3747,Z1199,Z1199⟩,Z1845,Z2427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u80 Z2477 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z644 u9 9),Z3230,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1246,Z3778,Z1246,Z1246⟩,Z1880⟩,⟨⟨(R u1 Z213 1),Z2651,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u80 Z815 80),Z3361,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1405,Z3896,Z1405,Z1405⟩,Z2004⟩,⟨⟨Z314,Z2819,Z314,Z314⟩,⟨(R Z983 u81 81),Z3514,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1560,(R u105 Z2148 105)⟩,⟨⟨(R Z484 u9 9),(R (R Z3047 u121 121) u124 124),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1120,Z3653,Z1120,Z1120⟩,Z1754,Z2354⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u49 Z2525 49),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z688,Z3251,Z688,Z688⟩,⟨(R u25 Z1289 25),Z3825,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1924⟩,⟨⟨Z251,(R u113 Z2724 113),Z251,Z251⟩,⟨Z894,Z3413,Z894,Z894⟩,Z1437,Z2025⟩,⟨⟨Z336,Z2838,Z336,Z336⟩,⟨Z1018,Z3553,Z1018,Z1018⟩,Z1584,(R u105 Z2199 105)⟩,⟨⟨Z520,Z3109,Z520,Z520⟩,⟨Z1164,Z3682,Z1164,Z1164⟩,Z1783,Z2384⟩⟩,⟨⟨⟨Z139,(R u49 Z2578 49),Z139,Z139⟩,⟨Z735,Z3305,Z735,Z735⟩,⟨(R u89 Z1324 89),Z3854,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R Z1950 u40 40)⟩,⟨⟨Z272,Z2751,Z272,Z272⟩,⟨Z922,Z3439,Z922,Z922⟩,Z1471,Z2068⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z2890 u118 118),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1056,Z3595,Z1056,Z1056⟩,Z1606,(R Z2272 u124 124)⟩,⟨⟨(R Z561 u73 73),Z3163,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1185,Z3719,Z1185,Z1185⟩,(R Z1813 u97 97),Z2403⟩⟩,⟨⟨⟨Z187,(R u60 Z2633 60),Z187,Z187⟩,⟨(R u80 Z754 80),Z3324,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u89 Z1370 89),Z3870,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1977⟩,⟨⟨Z293,Z2796,Z293,Z293⟩,⟨Z945,Z3465,Z945,Z945⟩,Z1513,(R u41 Z2090 41)⟩,⟨⟨(R u80 Z399 80),Z2992,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1084,Z3618,Z1084,Z1084⟩,Z1723,Z2332⟩,⟨⟨(R u80 Z608 80),Z3196,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1230,Z3755,Z1230,Z1230⟩,Z1851,(R Z2434 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z2459 u16 16) u40 40) u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z621,(R (R Z3209 u94 94) u118 118),Z621,Z621⟩,⟨Z1235,Z3760,Z1235,Z1235⟩,(R Z1865 u116 116)⟩,⟨⟨Z192,Z2638,Z192,Z192⟩,⟨(R u80 Z804 80),Z3331,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u89 Z1381 89),Z3875,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z1993⟩,⟨⟨Z299,Z2804,Z299,Z299⟩,⟨(R Z960 u17 17),Z3493,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1518,(R u41 Z2122 41)⟩,⟨⟨Z472,(R u60 Z3004 60),Z472,Z472⟩,⟨Z1103,Z3635,Z1103,Z1103⟩,Z1730,Z2340⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2490 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z666 u73 73) u109 109),(R Z3235 u64 64),(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,⟨Z1252,Z3803,Z1252,Z1252⟩,Z1891⟩,⟨⟨(R u65 Z227 65),(R u49 Z2688 49),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u80 Z820 80),Z3380,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u60 Z1410 60),Z3903,(R u60 Z1410 60),(R u60 Z1410 60)⟩,Z2014⟩,⟨⟨Z320,Z2827,Z320,Z320⟩,⟨Z989,Z3525,Z989,Z989⟩,Z1568,Z2169⟩,⟨⟨Z503,(R u60 Z3061 60),Z503,Z503⟩,⟨Z1133,Z3665,Z1133,Z1133⟩,(R Z1761 u97 97),Z2370⟩⟩,⟨⟨⟨(R Z113 u4 4),(R u49 Z2530 49),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R Z693 u16 16),Z3260,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u25 Z1294 25),Z3830,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1933⟩,⟨⟨Z259,Z2737,Z259,Z259⟩,⟨Z899,Z3422,Z899,Z899⟩,Z1447,Z2057⟩,⟨⟨Z344,(R (R Z2863 u24 24) u40 40),Z344,Z344⟩,⟨Z1029,Z3561,Z1029,Z1029⟩,Z1589,(R u105 Z2210 105)⟩,⟨⟨Z531,(R Z3128 u57 57),Z531,Z531⟩,⟨(R Z1169 u24 24),Z3699,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1789 u33 33),Z2389⟩⟩,⟨⟨⟨Z176,(R u49 Z2589 49),Z176,Z176⟩,⟨Z741,(R Z3313 u124 124),Z741,Z741⟩,⟨(R u25 Z1344 25),Z3859,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z1959⟩,⟨⟨Z282,Z2756,Z282,Z282⟩,⟨Z927,Z3449,Z927,Z927⟩,(R u89 Z1491 89),Z2073⟩,⟨⟨Z382,(R u60 Z2958 60),Z382,Z382⟩,⟨(R Z1065 u17 17),Z3604,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u41 Z2282 41)⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z3176,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨Z1191,Z3735,Z1191,Z1191⟩,Z1821,Z2414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u80 Z2465 80),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z632,Z3223,Z632,Z632⟩,⟨Z1239,Z3764,Z1239,Z1239⟩,(R Z1869 u116 116)⟩,⟨⟨(R u1 Z199 1),(R u60 Z2642 60),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z808 80),Z3337,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1394,Z3880,Z1394,Z1394⟩,Z1997⟩,⟨⟨Z304,Z2809,Z304,Z304⟩,⟨Z969,Z3501,Z969,Z969⟩,Z1525,(R u41 Z2126 41)⟩,⟨⟨Z476,(R u60 Z3009 60),Z476,Z476⟩,⟨Z1113,Z3642,Z1113,Z1113⟩,(R Z1736 u33 33),Z2344⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2506 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z671,Z3240,Z671,Z671⟩,⟨(R u25 Z1261 25),Z3813,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1900⟩,⟨⟨(R u65 Z237 65),(R u49 Z2698 49),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u80 Z824 80),Z3392,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u60 Z1414 60),Z3909,(R u60 Z1414 60),(R u60 Z1414 60)⟩,Z2018⟩,⟨⟨Z329,Z2831,Z329,Z329⟩,⟨(R (R Z1010 u4 4) u24 24),Z3534,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,Z1572,(R u41 Z2183 41)⟩,⟨⟨(R Z508 u73 73),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1145 u94 94) u118 118),Z3671,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1770,Z2374⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2556 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z697 u16 16),Z3292,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u25 Z1298 25),Z3843,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1943⟩,⟨⟨Z263,Z2744,Z263,Z263⟩,⟨(R Z904 u17 17),Z3428,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u25 Z1454 25),Z2061⟩,⟨⟨Z348,Z2874,Z348,Z348⟩,⟨(R Z1039 u116 116),Z3570,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1596,Z2254⟩,⟨⟨Z543,Z3135,Z543,Z543⟩,⟨(R Z1173 u24 24),Z3706,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1798,Z2396⟩⟩,⟨⟨⟨Z180,(R u113 Z2612 113),Z180,Z180⟩,⟨(R Z745 u16 16),Z3317,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u25 Z1354 25),Z3863,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z1968⟩,⟨⟨Z286,Z2789,Z286,Z286⟩,⟨(R Z933 u81 81),Z3455,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1503,Z2077⟩,⟨⟨(R u80 Z388 80),Z2963,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1071,Z3611,Z1071,Z1071⟩,Z1639,(R u41 Z2289 41)⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),(R Z3180 u64 64),(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1196,Z3743,Z1196,Z1196⟩,(R (R Z1842 u4 4) u44 44),Z2418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2473,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z639 u9 9),Z3227,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1243,Z3771,Z1243,Z1243⟩,Z1874⟩,⟨⟨(R u1 Z207 1),(R u60 Z2646 60),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u80 Z812 80),Z3343,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1402,Z3885,Z1402,Z1402⟩,(R Z2001 u40 40)⟩,⟨⟨Z308,Z2816,Z308,Z308⟩,⟨Z979,Z3509,Z979,Z979⟩,Z1557,(R u105 Z2145 105)⟩,⟨⟨(R Z480 u9 9),Z3043,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1117 u24 24),Z3649,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1751,Z2348⟩⟩,⟨⟨⟨Z87,Z2522,Z87,Z87⟩,⟨Z679,Z3246,Z679,Z679⟩,⟨(R u89 Z1277 89),Z3821,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R (R Z1918 u97 97) u109 109)⟩,⟨⟨Z247,(R u113 Z2718 113),Z247,Z247⟩,⟨(R u80 Z828 80),Z3397,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1431,Z3916,Z1431,Z1431⟩,Z2022⟩,⟨⟨Z333,Z2835,Z333,Z333⟩,⟨(R (R Z1015 u4 4) u24 24),Z3540,(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,Z1581,(R Z2195 u44 44)⟩,⟨⟨Z517,Z3105,Z517,Z517⟩,⟨Z1161,Z3677,Z1161,Z1161⟩,Z1774,(R Z2378 u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 Z712 80),Z3299,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u89 Z1318 89),Z3850,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1947 u40 40)⟩,⟨⟨Z267,Z2748,Z267,Z267⟩,⟨(R Z908 u17 17),Z3434,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1464 25),Z2065⟩,⟨⟨(R (R (R Z374 u4 4) u16 16) u24 24),(R (R Z2887 u116 116) u118 118),(R (R (R Z374 u4 4) u16 16) u24 24),(R (R (R Z374 u4 4) u16 16) u24 24)⟩,⟨Z1044,Z3578,Z1044,Z1044⟩,Z1600,Z2262⟩,⟨⟨Z555,(R (R Z3156 u109 109) u121 121),Z555,Z555⟩,⟨Z1177,Z3713,Z1177,Z1177⟩,Z1808,Z2400⟩⟩,⟨⟨⟨Z184,(R u113 Z2616 113),Z184,Z184⟩,⟨(R Z749 u16 16),Z3321,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1366,Z3867,Z1366,Z1366⟩,(R Z1974 u118 118)⟩,⟨⟨Z290,Z2793,Z290,Z290⟩,⟨Z942,Z3462,Z942,Z942⟩,Z1510,Z2082⟩,⟨⟨(R u80 Z394 80),Z2989,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1078,Z3615,Z1078,Z1078⟩,(R u80 Z1652 80),Z2300⟩,⟨⟨(R u80 Z602 80),Z3185,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1200,Z3749,Z1200,Z1200⟩,Z1846,Z2428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u80 Z2479 80),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z646,Z3231,Z646,Z646⟩,⟨Z1247,Z3780,Z1247,Z1247⟩,Z1881⟩,⟨⟨Z218,Z2681,Z218,Z218⟩,⟨(R u80 Z816 80),Z3366,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1406,Z3897,Z1406,Z1406⟩,Z2005⟩,⟨⟨Z315,Z2820,Z315,Z315⟩,⟨(R Z984 u81 81),Z3515,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1561,(R u105 Z2149 105)⟩,⟨⟨Z496,(R (R Z3048 u121 121) u124 124),Z496,Z496⟩,⟨(R Z1121 u24 24),Z3654,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1755,Z2366⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2526 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z689,Z3252,Z689,Z689⟩,⟨(R u25 Z1290 25),Z3826,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1929⟩,⟨⟨Z255,(R u113 Z2725 113),Z255,Z255⟩,⟨Z895,Z3415,Z895,Z895⟩,(R Z1442 u124 124),Z2026⟩,⟨⟨Z340,Z2839,Z340,Z340⟩,⟨Z1020,Z3555,Z1020,Z1020⟩,Z1585,(R u105 Z2200 105)⟩,⟨⟨Z521,Z3113,Z521,Z521⟩,⟨Z1165,Z3684,Z1165,Z1165⟩,Z1784,Z2385⟩⟩,⟨⟨⟨Z172,(R u49 Z2579 49),Z172,Z172⟩,⟨Z736,Z3306,Z736,Z736⟩,⟨(R Z1340 u94 94),Z3855,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z1951⟩,⟨⟨Z275,Z2752,Z275,Z275⟩,⟨Z923,Z3441,Z923,Z923⟩,(R u89 Z1484 89),Z2069⟩,⟨⟨(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),(R Z2891 u116 116),(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z378 u4 4) u16 16) u24 24) u40 40)⟩,⟨Z1057,Z3596,Z1057,Z1057⟩,Z1607,(R Z2273 u124 124)⟩,⟨⟨(R Z562 u73 73),Z3165,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1186,Z3721,Z1186,Z1186⟩,(R Z1814 u97 97),Z2404⟩⟩,⟨⟨⟨Z188,Z2634,Z188,Z188⟩,⟨(R u80 Z757 80),Z3325,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u89 Z1371 89),Z3871,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1988⟩,⟨⟨Z294,Z2797,Z294,Z294⟩,⟨Z946,Z3467,Z946,Z946⟩,Z1514,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z402,(R (R Z2994 u121 121) u124 124),Z402,Z402⟩,⟨(R Z1093 u81 81),Z3619,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1724,Z2333⟩,⟨⟨(R u80 Z610 80),(R Z3205 u118 118),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1231,Z3756,Z1231,Z1231⟩,Z1855,Z2435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z622,(R (R Z3210 u94 94) u118 118),Z622,Z622⟩,⟨Z1236,Z3761,Z1236,Z1236⟩,Z1866⟩,⟨⟨Z193,(R u60 Z2639 60),Z193,Z193⟩,⟨(R u80 Z805 80),Z3332,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u89 Z1382 89),Z3877,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z1994⟩,⟨⟨Z300,Z2805,Z300,Z300⟩,⟨(R Z962 u17 17),Z3495,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1519,(R u41 Z2123 41)⟩,⟨⟨Z473,(R u60 Z3005 60),Z473,Z473⟩,⟨Z1104,Z3637,Z1104,Z1104⟩,Z1731,Z2341⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2491 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z667 u73 73) u109 109),(R Z3236 u64 64),(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,⟨Z1253,Z3806,Z1253,Z1253⟩,(R Z1894 u33 33)⟩,⟨⟨(R u65 Z231 65),(R u49 Z2692 49),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u80 Z821 80),Z3384,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1411,Z3904,Z1411,Z1411⟩,Z2015⟩,⟨⟨Z323,Z2828,Z323,Z323⟩,⟨Z993,Z3528,Z993,Z993⟩,Z1569,Z2170⟩,⟨⟨Z505,(R u60 Z3067 60),Z505,Z505⟩,⟨(R Z1142 u94 94),Z3666,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R Z1762 u97 97),Z2371⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u49 Z2531 49),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z694 u16 16),Z3261,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u25 Z1295 25),Z3831,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1934⟩,⟨⟨Z260,Z2738,Z260,Z260⟩,⟨Z900,Z3424,Z900,Z900⟩,(R u25 Z1448 25),Z2058⟩,⟨⟨Z345,(R (R (R Z2864 u24 24) u40 40) u64 64),Z345,Z345⟩,⟨Z1036,Z3564,Z1036,Z1036⟩,Z1593,(R u105 Z2211 105)⟩,⟨⟨Z532,(R Z3130 u57 57),Z532,Z532⟩,⟨(R Z1170 u24 24),Z3701,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1791 u33 33),Z2390⟩⟩,⟨⟨⟨Z177,(R u49 Z2590 49),Z177,Z177⟩,⟨Z742,Z3314,Z742,Z742⟩,⟨(R u25 Z1345 25),Z3860,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1961⟩,⟨⟨Z283,Z2757,Z283,Z283⟩,⟨Z928,Z3451,Z928,Z928⟩,(R u89 Z1492 89),Z2074⟩,⟨⟨(R u80 Z384 80),(R u60 Z2959 60),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1067 u17 17),Z3608,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u41 Z2283 41)⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z3177,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1192,Z3738,Z1192,Z1192⟩,(R (R Z1839 u40 40) u44 44),Z2415⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u80 Z2468 80),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z633,Z3224,Z633,Z633⟩,⟨Z1240,Z3765,Z1240,Z1240⟩,(R Z1870 u116 116)⟩,⟨⟨(R u1 Z200 1),(R u60 Z2643 60),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z809 80),Z3339,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1399,Z3881,Z1399,Z1399⟩,(R Z1998 u40 40)⟩,⟨⟨Z305,Z2810,Z305,Z305⟩,⟨Z970,Z3503,Z970,Z970⟩,Z1553,(R u41 Z2127 41)⟩,⟨⟨Z477,Z3016,Z477,Z477⟩,⟨Z1114,Z3644,Z1114,Z1114⟩,(R Z1737 u33 33),Z2345⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2507 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z676,Z3241,Z676,Z676⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3814,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1901⟩,⟨⟨(R u65 Z238 65),(R u49 Z2699 49),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u80 Z825 80),Z3393,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1425,Z3910,Z1425,Z1425⟩,Z2019⟩,⟨⟨Z330,Z2832,Z330,Z330⟩,⟨(R Z1011 u24 24),Z3536,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1573,(R u41 Z2184 41)⟩,⟨⟨(R Z509 u73 73),(R u60 (R Z3076 u44 44) 60),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R (R Z1146 u94 94) u118 118),Z3672,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1771,Z2375⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2557 113),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u80 Z698 80),Z3293,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1314,Z3847,Z1314,Z1314⟩,Z1944⟩,⟨⟨Z264,Z2745,Z264,Z264⟩,⟨(R Z905 u17 17),Z3430,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u25 Z1458 25),Z2062⟩,⟨⟨Z349,Z2875,Z349,Z349⟩,⟨(R Z1040 u116 116),Z3572,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1597,Z2256⟩,⟨⟨Z544,Z3140,Z544,Z544⟩,⟨Z1174,Z3708,Z1174,Z1174⟩,Z1799,Z2397⟩⟩,⟨⟨⟨Z181,(R u113 Z2613 113),Z181,Z181⟩,⟨(R Z746 u16 16),Z3318,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u25 Z1355 25),Z3864,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R Z1971 u118 118)⟩,⟨⟨Z287,Z2790,Z287,Z287⟩,⟨(R Z934 u81 81),Z3456,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1504,Z2078⟩,⟨⟨(R u80 Z390 80),Z2964,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1072,Z3612,Z1072,Z1072⟩,(R u80 Z1640 80),(R u41 Z2293 41)⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),(R Z3181 u64 64),(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1197,Z3745,Z1197,Z1197⟩,(R (R (R Z1843 u4 4) u40 40) u44 44),Z2425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u80 Z2474 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z640 u9 9),Z3228,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1244,Z3773,Z1244,Z1244⟩,Z1875⟩,⟨⟨(R u1 Z211 1),Z2647,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u80 Z813 80),Z3345,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u60 Z1403 60),Z3886,(R u60 Z1403 60),(R u60 Z1403 60)⟩,(R Z2002 u40 40)⟩,⟨⟨Z309,Z2817,Z309,Z309⟩,⟨Z980,Z3510,Z980,Z980⟩,Z1558,(R u105 Z2146 105)⟩,⟨⟨(R Z481 u9 9),Z3044,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1118 u24 24),Z3651,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1752,Z2349⟩⟩,⟨⟨⟨Z88,(R u49 Z2523 49),Z88,Z88⟩,⟨Z680,Z3247,Z680,Z680⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3823,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R (R Z1922 u97 97) u109 109)⟩,⟨⟨Z249,(R u113 Z2719 113),Z249,Z249⟩,⟨(R u80 Z829 80),Z3399,(R u80 Z829 80),(R u80 Z829 80)⟩,Z1432,Z2023⟩,⟨⟨Z334,Z2836,Z334,Z334⟩,⟨Z1016,Z3542,Z1016,Z1016⟩,Z1582,(R u105 Z2197 105)⟩,⟨⟨Z518,Z3107,Z518,Z518⟩,⟨Z1162,Z3679,Z1162,Z1162⟩,Z1775,(R Z2379 u109 109)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2576 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z722 u94 94),Z3300,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u89 Z1322 89),Z3852,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R Z1948 u40 40)⟩,⟨⟨Z268,Z2749,Z268,Z268⟩,⟨Z920,Z3436,Z920,Z920⟩,(R u25 Z1465 25),Z2066⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),(R (R Z2888 u116 116) u118 118),(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨Z1045,Z3589,Z1045,Z1045⟩,Z1601,Z2264⟩,⟨⟨Z556,(R (R Z3157 u109 109) u121 121),Z556,Z556⟩,⟨Z1178,Z3715,Z1178,Z1178⟩,Z1809,Z2401⟩⟩,⟨⟨⟨Z185,(R u113 Z2617 113),Z185,Z185⟩,⟨(R u80 Z752 80),Z3322,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u89 Z1368 89),Z3868,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R Z1975 u118 118)⟩,⟨⟨Z291,Z2794,Z291,Z291⟩,⟨Z943,Z3463,Z943,Z943⟩,Z1511,(R u41 Z2085 41)⟩,⟨⟨(R u80 Z396 80),Z2990,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1082,Z3616,Z1082,Z1082⟩,(R Z1654 u94 94),Z2329⟩,⟨⟨(R u80 Z603 80),Z3187,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1228,Z3752,Z1228,Z1228⟩,Z1848,(R Z2430 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),(R u80 Z2480 80),(R Z61 u4 4),(R Z61 u4 4)⟩,⟨Z647,(R Z3232 u64 64),Z647,Z647⟩,⟨Z1248,Z3783,Z1248,Z1248⟩,Z1885⟩,⟨⟨(R u65 Z221 65),(R u49 Z2682 49),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u80 Z817 80),Z3372,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u60 Z1407 60),Z3898,(R u60 Z1407 60),(R u60 Z1407 60)⟩,Z2006⟩,⟨⟨Z317,Z2821,Z317,Z317⟩,⟨(R Z985 u81 81),Z3521,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1562,(R u105 Z2151 105)⟩,⟨⟨Z497,(R (R Z3049 u121 121) u124 124),Z497,Z497⟩,⟨Z1122,Z3656,Z1122,Z1122⟩,Z1756,Z2367⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2527 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z690,Z3253,Z690,Z690⟩,⟨(R u25 Z1291 25),Z3827,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1930⟩,⟨⟨Z256,(R u113 Z2726 113),Z256,Z256⟩,⟨Z896,Z3417,Z896,Z896⟩,(R Z1443 u124 124),Z2027⟩,⟨⟨Z341,Z2840,Z341,Z341⟩,⟨Z1023,Z3557,Z1023,Z1023⟩,Z1586,(R u105 Z2207 105)⟩,⟨⟨Z522,Z3115,Z522,Z522⟩,⟨Z1166,Z3686,Z1166,Z1166⟩,(R Z1786 u33 33),Z2386⟩⟩,⟨⟨⟨Z173,(R u49 Z2586 49),Z173,Z173⟩,⟨Z737,Z3310,Z737,Z737⟩,⟨Z1341,Z3856,Z1341,Z1341⟩,Z1954⟩,⟨⟨Z276,Z2753,Z276,Z276⟩,⟨Z924,Z3445,Z924,Z924⟩,(R u89 Z1485 89),Z2070⟩,⟨⟨(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),(R (R Z2892 u116 116) u118 118),(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40),(R (R (R (R Z379 u4 4) u16 16) u24 24) u40 40)⟩,⟨Z1058,Z3598,Z1058,Z1058⟩,(R (R Z1627 u16 16) u24 24),(R Z2275 u124 124)⟩,⟨⟨(R Z564 u73 73),Z3167,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1187,Z3722,Z1187,Z1187⟩,(R Z1815 u97 97),Z2405⟩⟩,⟨⟨⟨Z189,Z2635,Z189,Z189⟩,⟨(R u80 Z759 80),Z3326,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u89 Z1378 89),Z3872,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z1989⟩,⟨⟨Z295,Z2801,Z295,Z295⟩,⟨Z953,Z3488,Z953,Z953⟩,Z1515,(R u105 Z2101 105)⟩,⟨⟨Z459,(R (R Z2995 u121 121) u124 124),Z459,Z459⟩,⟨(R Z1094 u81 81),Z3620,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1725,Z2337⟩,⟨⟨Z615,(R (R Z3206 u94 94) u118 118),Z615,Z615⟩,⟨Z1232,Z3757,Z1232,Z1232⟩,Z1857,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
