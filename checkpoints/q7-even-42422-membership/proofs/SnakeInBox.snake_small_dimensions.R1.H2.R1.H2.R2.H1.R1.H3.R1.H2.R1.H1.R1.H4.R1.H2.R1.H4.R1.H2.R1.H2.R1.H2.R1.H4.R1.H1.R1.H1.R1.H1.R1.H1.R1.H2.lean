import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700614 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139103053652125) (lf 90117) (lf 90117)) (node (lf 118207768879239) (lf 3293443) (lf 118207768879239) (lf 118207768879239)) (lf 106114751733905) (lf 40136872591368)) (node (node (lf 40134925950981) (lf 7852564517) (lf 40134925950981) (lf 40134925950981)) (node (lf 51129237020685) (lf 3178821) (lf 51129237020685) (lf 51129237020685)) (lf 66524279136297) (lf 61028197556295)) (node (node (lf 42334217674757) (lf 1076488969238724782) (lf 42334217674757) (lf 42334217674757)) (node (lf 99517413499013) (lf 1294366) (lf 99517413499013) (lf 99517413499013)) (lf 35738221977629) (lf 16443449557)) (node (node (lf 7600770206283894702214) (lf 139105067163835) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 129204361732267) (lf 106115691421873) (lf 136904298930329))) (node (node (node (lf 4630683653) (lf 12913148743045081579550) (lf 4630683653) (lf 4630683653)) (node (lf 396347555212083220) (lf 3178773) (lf 396347555212083220) (lf 396347555212083220)) (lf 3825639461) (lf 1663051)) (node (node (lf 110510650499205) (lf 16577781959) (lf 110510650499205) (lf 110510650499205)) (node (lf 846763051944411276) (lf 3162451) (lf 846763051944411276) (lf 846763051944411276)) (lf 136902151184567) (lf 113813078204559)) (node (node (lf 95118293082253) (lf 139104664330421) (lf 95118293082253) (lf 95118293082253)) (lf 100617059377319) (lf 106115557138605) (lf 5839052823)) (node (node (lf 114908697059465) (lf 16980599029) (lf 114908697059465) (lf 114908697059465)) (lf 32988369076260) (lf 42336097181701) (lf 6107521051))) (node (node (node (lf 2617319431) (lf 14966972575) (lf 2617319431) (lf 2617319431)) (node (lf 7969822186296669536392) (lf 3195173) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443220149) (lf 129207314800843)) (node (node (lf 2885804043) (lf 549499634859982890) (lf 2885804043) (lf 2885804043)) (node (lf 423355409148067854) (lf 3318163) (lf 423355409148067854) (lf 423355409148067854)) (lf 9150418326558640242840) (lf 114912858284177)) (node (node (lf 17043571204103) (lf 16577781943) (lf 17043571204103) (lf 17043571204103)) (lf 252224121671548936) (lf 35738356211759) (lf 66526963769431)) (node (node (lf 46731190509573) (lf 16846348511) (lf 46731190509573) (lf 46731190509573)) (lf 61027123585067) (lf 1630279) (lf 68725987057755))) (node (node (node (lf 11208417415) (lf 141302345474265) (lf 11208417415) (lf 11208417415)) (node (lf 102814874558603) (lf 3227955) (lf 102814874558603) (lf 102814874558603)) (lf 12819308727) (lf 50582702817292)) (node (node (lf 7453250302387237781643) (lf 15705145516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 999903581552459918) (lf 3211639) (lf 999903581552459918) (lf 999903581552459918)) (lf 16845873339) (lf 1794263)) (node (node (lf 96216999387275) (lf 136905775325369) (lf 96216999387275) (lf 96216999387275)) (lf 1400875) (lf 105015911243935) (lf 103972048137830297584173080)) (node (node (lf 117110136283269) (lf 17249018081) (lf 117110136283269) (lf 117110136283269)) (lf 131404458746023) (lf 118210990497927) (lf 105181121517887267174711324)))) (node (node (node (node (lf 1138821) (lf 9298167940976811278492) (lf 1138821) (lf 1138821)) (node (lf 118209782210711) (lf 3178761) (lf 118209782210711) (lf 118209782210711)) (lf 864788446912512144) (lf 13490512069)) (node (node (lf 40134926082057) (lf 7986864231) (lf 40134926082057) (lf 40134926082057)) (node (lf 414347110381682700) (lf 3293509) (lf 414347110381682700) (lf 414347110381682700)) (lf 66524816023605) (lf 52232104501263)) (node (node (lf 81000834017446539126980612) (lf 68727597867061) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 98967590576260) (lf 1572928) (lf 98967590576260) (lf 98967590576260)) (lf 68723839311901) (lf 14832803989)) (node (node (lf 7600842271574514024582) (lf 16846119099) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 102816082649227) (lf 141300197728441) (lf 9150593986187843240088))) (node (node (node (lf 10000343173) (lf 123710025162959) (lf 10000343173) (lf 10000343173)) (node (lf 84122774184073) (lf 3293461) (lf 84122774184073) (lf 84122774184073)) (lf 4094074901) (lf 58829979623499)) (node (node (lf 92919001391241) (lf 16711999657) (lf 92919001391241) (lf 92919001391241)) (node (lf 8117414155484147122316) (lf 3293523) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288703145) (lf 122609439662223)) (node (node (lf 112710479093893) (lf 2023543) (lf 112710479093893) (lf 112710479093893)) (lf 127005875314855) (lf 139101174472877) (lf 14564384967)) (node (node (lf 114910844559501) (lf 16980598973) (lf 114910844559501) (lf 114910844559501)) (lf 32988369027084) (lf 46734412128261) (lf 14832853195))) (node (node (node (lf 4764852231) (lf 53332622934104) (lf 4764852231) (lf 4764852231)) (node (lf 17044376608779) (lf 3326245) (lf 17044376608779) (lf 17044376608779)) (lf 9002857885867424645268) (lf 1053962173263995018)) (node (node (lf 5033517067) (lf 1925291) (lf 5033517067) (lf 5033517067)) (node (lf 3468267126078467915790) (lf 3228003) (lf 3468267126078467915790) (lf 3468267126078467915790)) (lf 4094124059) (lf 123709085556881)) (node (node (lf 43432789811215) (lf 66528440393785) (lf 43432789811215) (lf 43432789811215)) (lf 30789077336072) (lf 34638307647519) (lf 66526426882073)) (node (node (lf 10182981059645553180693) (lf 16846151871) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 495430047025676326) (lf 56630687899719) (lf 68725718605853))) (node (node (node (lf 1122313) (lf 1013431976714764496) (lf 1122313) (lf 1122313)) (node (lf 120407194820747) (lf 3178809) (lf 120407194820747) (lf 120407194820747)) (lf 12819292327) (lf 14832738507)) (node (node (lf 42332338626571) (lf 7449960495) (lf 42332338626571) (lf 42332338626571)) (node (lf 29140078370853) (lf 3309943) (lf 29140078370853) (lf 29140078370853)) (lf 12550758555) (lf 5973385285)) (node (node (lf 113809185431687) (lf 17249018041) (lf 113809185431687) (lf 113809185431687)) (lf 32438613270539) (lf 12819292335) (lf 123709622509721)) (node (node (lf 954862087519248516) (lf 141304224751809) (lf 954862087519248516) (lf 954862087519248516)) (lf 8781505959783715651726) (lf 127007486173319) (lf 139103053766861)))) (node (node (node (node (lf 872488965) (lf 53332690034767) (lf 872488965) (lf 872488965)) (node (lf 13745439023113) (lf 3178765) (lf 13745439023113) (lf 13745439023113)) (lf 483383) (lf 14564270279)) (node (node (lf 84122371432583) (lf 531485236082032678) (lf 84122371432583) (lf 84122371432583)) (node (lf 414364153013239820) (lf 3260743) (lf 414364153013239820) (lf 414364153013239820)) (lf 35737953443865) (lf 495439394686681102)) (node (node (lf 95117487743115) (lf 68727329300533) (lf 95117487743115) (lf 95117487743115)) (node (lf 56628003282983) (lf 1835104) (lf 56628003282983) (lf 56628003282983)) (lf 68723570745373) (lf 1761367)) (node (node (lf 9346788458504) (lf 68727329235005) (lf 9346788458504) (lf 9346788458504)) (lf 1053944578930204810) (lf 9445602264933595545776) (lf 6376104027))) (node (node (node (lf 11074117765) (lf 123710025097375) (lf 11074117765) (lf 11074117765)) (node (lf 119307280507017) (lf 3277079) (lf 119307280507017) (lf 119307280507017)) (lf 7852171285) (lf 50033081278475)) (node (node (lf 7379454313395251101828) (lf 16644882600) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34636696870927) (lf 3277145) (lf 34636696870927) (lf 34636696870927)) (lf 136901614280873) (lf 8781587041621250719886)) (node (node (lf 7527046280383705464964) (lf 1684412239321022518) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1035923583082487942) (lf 139100905971869) (lf 16577716439)) (node (node (lf 7674638247921714299016) (lf 16980549821) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390243469) (lf 11953940565911115702276) (lf 16846151899))) (node (node (node (lf 2582715319200744800263) (lf 6510329944) (lf 2582715319200744800263) (lf 2582715319200744800263)) (node (lf 50031738740763) (lf 3309863) (lf 50031738740763) (lf 50031738740763)) (lf 3825655831) (lf 42336231399437)) (node (node (lf 11476770955) (lf 16846250187) (lf 11476770955) (lf 11476770955)) (node (lf 105014032031887) (lf 3244399) (lf 105014032031887) (lf 105014032031887)) (lf 8254906427) (lf 1008921229322190992)) (node (node (lf 43433863536651) (lf 545000433883217976) (lf 43433863536651) (lf 43433863536651)) (lf 12416524455) (lf 106115691405471) (lf 66526426865737)) (node (node (lf 99516339658901) (lf 1153058960071049406) (lf 99516339658901) (lf 99516339658901)) (lf 105015240155279) (lf 56630151012359) (lf 68725987057741))) (node (node (node (lf 22541666164743) (lf 1153045214430691536) (lf 22541666164743) (lf 22541666164743)) (node (lf 981886983818403978) (lf 3309885) (lf 981886983818403978) (lf 981886983818403978)) (lf 16577388711) (lf 121510062301325)) (node (node (lf 15944059559941) (lf 61030076637231) (lf 15944059559941) (lf 15944059559941)) (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 7852499029)) (node (node (lf 96217938911371) (lf 68727732002907) (lf 96217938911371) (lf 96217938911371)) (lf 58827831894059) (lf 1581121) (lf 123709622493385)) (node (node (lf 47830836387863) (lf 3162371) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 1035945575865442438) (lf 139103322218709)))) (node (node (node (node (lf 1409392645) (lf 53332689936415) (lf 1409392645) (lf 1409392645)) (node (lf 48929945329673) (lf 3293453) (lf 48929945329673) (lf 48929945329673)) (lf 1532087) (lf 114912455598217)) (node (node (lf 110511187370119) (lf 1892519) (lf 110511187370119) (lf 110511187370119)) (node (lf 103914386186381) (lf 3244363) (lf 103914386186381) (lf 103914386186381)) (lf 94298575369917379513745432) (lf 114912858300559)) (node (node (lf 112711552835723) (lf 13724936101521842143284) (lf 112711552835723) (lf 112711552835723)) (lf 56628003266567) (lf 139101174472891) (lf 6376054855)) (node (node (lf 1140949000) (lf 68727664771132) (lf 1140949000) (lf 1140949000)) (lf 24741897609229) (lf 1153027620096901296) (lf 6376087627))) (node (node (node (lf 7231862348606289805445) (lf 14967070879) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 119309428007061) (lf 3244315) (lf 119309428007061) (lf 119309428007061)) (lf 12416622741) (lf 120410416455883)) (node (node (lf 1812045835) (lf 7449960491) (lf 1812045835) (lf 1812045835)) (node (lf 52228882882575) (lf 3342685) (lf 52228882882575) (lf 52228882882575)) (lf 136902151184537) (lf 114912858317001)) (node (node (lf 1171471) (lf 16712130775) (lf 1171471) (lf 1171471)) (lf 31338833174565) (lf 9298010295745849426076) (lf 16577650839)) (node (node (lf 1220629) (lf 17249034463) (lf 1220629) (lf 1220629)) (lf 11611185293) (lf 117111747289221) (lf 16846119067))) (node (node (node (lf 13355786375) (lf 123710025179345) (lf 13355786375) (lf 13355786375)) (node (lf 10404369013426501148682) (lf 3309867) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 7986470967) (lf 414373501882368012)) (node (node (lf 13624270987) (lf 15772262573) (lf 13624270987) (lf 13624270987)) (node (lf 122608365592727) (lf 3277173) (lf 122608365592727) (lf 122608365592727)) (lf 4501284810151336165402) (lf 745559)) (node (node (lf 43433863667727) (lf 136905775554777) (lf 43433863667727) (lf 43433863667727)) (lf 11342749833) (lf 12953575607) (lf 53332287234073)) (node (node (lf 117110136316053) (lf 1126035162746568894) (lf 117110136316053) (lf 117110136316053)) (lf 96218744414351) (lf 118211393167559) (lf 51132995575837))) (node (node (node (lf 22541129293829) (lf 194620672491620) (lf 22541129293829) (lf 22541129293829)) (node (lf 33537051025421) (lf 3277119) (lf 33537051025421) (lf 33537051025421)) (lf 35737953558569) (lf 13758931085)) (node (node (lf 42333143965709) (lf 16040943791) (lf 42333143965709) (lf 42333143965709)) (node (lf 10773348927599370608644) (lf 3342715) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 33539064438813) (lf 7852433429)) (node (node (lf 113810124955783) (lf 1702428286225432634) (lf 113810124955783) (lf 113810124955783)) (lf 10994736881380184383498) (lf 35738289143864) (lf 119311307448473)) (node (node (lf 87421443301511) (lf 3227907) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783057) (lf 48933166964745) (lf 139103322218653))))) (node (node (node (node (node (lf 90119) (lf 9298167940976811344076) (lf 90119) (lf 90119)) (node (lf 118209782161559) (lf 3318163) (lf 118209782161559) (lf 118209782161559)) (lf 864788446912544936) (lf 48383411142664)) (node (node (lf 22541666230281) (lf 6778560549) (lf 22541666230281) (lf 22541666230281)) (node (lf 51131384569877) (lf 3195205) (lf 51131384569877) (lf 51131384569877)) (lf 66524279136281) (lf 43435743043599)) (node (node (lf 42334217805837) (lf 2007157) (lf 42334217805837) (lf 42334217805837)) (node (lf 98967590600869) (lf 1376296) (lf 98967590600869) (lf 98967590600869)) (lf 68723839311925) (lf 14564368533)) (node (node (lf 7600842263877932630150) (lf 139105067032763) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102815948431499) (lf 106115691389105) (lf 136903761928345))) (node (node (node (lf 4630814725) (lf 123710025195727) (lf 4630814725) (lf 4630814725)) (node (lf 3246879172297385738248) (lf 3195157) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3825639445) (lf 50033081294923)) (node (node (lf 92919001325701) (lf 16577781927) (lf 92919001325701) (lf 92919001325701)) (node (lf 990878240020267148) (lf 3195219) (lf 990878240020267148) (lf 990878240020267148)) (lf 101717107875993) (lf 122609439694991)) (node (node (lf 112710479126669) (lf 138555110105300) (lf 112710479126669) (lf 112710479126669)) (lf 96218610196615) (lf 106115557138589) (lf 7986667543)) (node (node (lf 114910844559503) (lf 139105067245789) (lf 114910844559503) (lf 114910844559503)) (lf 24741830492172) (lf 46734143692805) (lf 8255135771))) (node (node (node (lf 4764803079) (lf 8265145767599913156766) (lf 4764803079) (lf 4764803079)) (node (lf 972878684850667656) (lf 3227941) (lf 972878684850667656) (lf 972878684850667656)) (lf 12148056213) (lf 120410416439435)) (node (node (lf 5033287691) (lf 1958123) (lf 5033287691) (lf 5033287691)) (node (lf 423372451913875478) (lf 3342687) (lf 423372451913875478) (lf 423372451913875478)) (lf 1531963) (lf 123709085573265)) (node (node (lf 25839664226311) (lf 16577650871) (lf 25839664226311) (lf 25839664226311)) (lf 30789077352484) (lf 35738356211743) (lf 53332287348761)) (node (node (lf 46732801187861) (lf 16846348479) (lf 46732801187861) (lf 46732801187861)) (lf 61026049810447) (lf 47834058006599) (lf 53332555816989))) (node (node (node (lf 13355901063) (lf 141302345474257) (lf 13355901063) (lf 13355901063)) (node (lf 120407060603019) (lf 3277107) (lf 120407060603019) (lf 120407060603019)) (lf 12416639143) (lf 14027432139)) (node (node (lf 1155085) (lf 16913105068) (lf 1155085) (lf 1155085)) (node (lf 999903581552427150) (lf 3228023) (lf 999903581552427150) (lf 999903581552427150)) (lf 12819325099) (lf 14631485652)) (node (node (lf 113809185431691) (lf 16712114393) (lf 113809185431691) (lf 113809185431691)) (lf 32438747504683) (lf 12819325103) (lf 103972048106303450790821912)) (node (node (lf 954848893111279748) (lf 17249018049) (lf 954848893111279748) (lf 954848893111279748)) (lf 7010555477762724118670) (lf 127007083520135) (lf 123709890977997)))) (node (node (node (node (lf 1138823) (lf 9298154428528259072156) (lf 1138823) (lf 1138823)) (node (lf 963870386017198214) (lf 3211529) (lf 963870386017198214) (lf 963870386017198214)) (lf 864788446778294416) (lf 119311039013063)) (node (node (lf 79790579942186610048679940) (lf 7986798663) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 414364153013288980) (lf 3342661) (lf 414364153013288980) (lf 414364153013288980)) (lf 31339638497305) (lf 61028197523471)) (node (node (lf 81000834017453136196747268) (lf 66528306045013) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1368103) (lf 1638472) (lf 1368103) (lf 1368103)) (lf 33538661785629) (lf 14295802005)) (node (node (lf 1187857) (lf 1135045110511911098) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 141300197728433) (lf 9150562459341049888920))) (node (node (node (lf 11074084997) (lf 15101321431) (lf 11074084997) (lf 11074084997)) (node (lf 101715094462613) (lf 3326229) (lf 101715094462613) (lf 101715094462613)) (lf 7852236853) (lf 50032947060747)) (node (node (lf 110511187435657) (lf 15503794345) (lf 110511187435657) (lf 110511187435657)) (node (lf 990895282651824268) (lf 3342675) (lf 990895282651824268) (lf 990895282651824268)) (lf 106115288703129) (lf 131405532684431)) (node (node (lf 112711552835717) (lf 66528440279127) (lf 112711552835717) (lf 112711552835717)) (lf 100617059360903) (lf 139101174472861) (lf 16577667287)) (node (node (lf 114910844559497) (lf 17249050845) (lf 114910844559497) (lf 114910844559497)) (lf 11879686315) (lf 55530505150469) (lf 16846135515))) (node (node (node (lf 2617434119) (lf 53332622934104) (lf 2617434119) (lf 2617434119)) (node (lf 32437673631771) (lf 3162407) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 1053962173398212746)) (node (node (lf 2730307288387953983499) (lf 16846282987) (lf 2730307288387953983499) (lf 2730307288387953983499)) (node (lf 87421577519247) (lf 3260771) (lf 87421577519247) (lf 87421577519247)) (lf 8254890043) (lf 123709085524113)) (node (node (lf 43433863553039) (lf 66528305946681) (lf 43433863553039) (lf 43433863553039)) (lf 11342766245) (lf 11732417495893935570974) (lf 53332287332425)) (node (node (lf 10182981059645284720644) (lf 16577847487) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 495421800352890894) (lf 47833655336967) (lf 53332555767885))) (node (node (node (lf 13745036271623) (lf 1153045214564942040) (lf 13745036271623) (lf 13745036271623)) (node (lf 120409073901723) (lf 3211577) (lf 120409073901723) (lf 120409073901723)) (lf 12819292311) (lf 121509793849485)) (node (node (lf 24740957888523) (lf 7449927759) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741763391493) (lf 3342711) (lf 24741763391493) (lf 24741763391493)) (lf 16845856939) (lf 7852466261)) (node (node (lf 96217938927759) (lf 16711884985) (lf 96217938927759) (lf 96217938927759)) (lf 58827831877675) (lf 12819292319) (lf 136903762043081)) (node (node (lf 1237015) (lf 141304224555201) (lf 1237015) (lf 1237015)) (lf 8781505959783715618958) (lf 1035945575865450695) (lf 121510733389981)))) (node (node (node (node (lf 1409359877) (lf 53332690034719) (lf 1409359877) (lf 1409359877)) (node (lf 31337759301653) (lf 3195149) (lf 31337759301653) (lf 31337759301653)) (lf 168229171806260) (lf 119310502125705)) (node (node (lf 92918464454791) (lf 1958119) (lf 92918464454791) (lf 92918464454791)) (node (lf 86322065875085) (lf 3293511) (lf 86322065875085) (lf 86322065875085)) (lf 66524816023593) (lf 495447641359466510)) (node (node (lf 112709673787531) (lf 68727329169461) (lf 112709673787531) (lf 112709673787531)) (node (lf 30239321546759) (lf 2031736) (lf 30239321546759) (lf 30239321546759)) (lf 95509714816837451367415836) (lf 6376071255)) (node (node (lf 9346788458504) (lf 68727664967772) (lf 9346788458504) (lf 9346788458504)) (lf 1053944579064422538) (lf 1153027620231151800) (lf 6241869899))) (node (node (node (lf 13221601413) (lf 15101321375) (lf 13221601413) (lf 13221601413)) (node (lf 119309428007063) (lf 3293463) (lf 119309428007063) (lf 119309428007063)) (lf 4279914871868140847124) (lf 58829174300683)) (node (node (lf 7379454317793297612932) (lf 15436677288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 52228882915343) (lf 3293529) (lf 52228882915343) (lf 52228882915343)) (lf 136901614280857) (lf 8781650092566125297806)) (node (node (lf 7527046286980976582794) (lf 13798705064517816729654) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1035927981128999046) (lf 139100905906333) (lf 14967038103)) (node (node (lf 936845489248256140) (lf 139104664395965) (lf 936845489248256140) (lf 936845489248256140)) (lf 12685025453) (lf 117111747322053) (lf 14967070875))) (node (node (node (lf 9597689991) (lf 6510313560) (lf 9597689991) (lf 9597689991)) (node (lf 10404224882845128286218) (lf 3326247) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 7986421815) (lf 51132458688525)) (node (node (lf 13624254603) (lf 16846250155) (lf 13624254603) (lf 13624254603)) (node (lf 122606218076303) (lf 3285391) (lf 122606218076303) (lf 122606218076303)) (lf 3959775259) (lf 1008921229322158224)) (node (node (lf 25840603750407) (lf 66528373047352) (lf 25840603750407) (lf 25840603750407)) (lf 11342766217) (lf 12953575611) (lf 48933972287513)) (node (node (lf 117108525703317) (lf 1153058960070918334) (lf 117108525703317) (lf 117108525703317)) (lf 131404458762415) (lf 12027736550504854519879) (lf 53332555702301))) (node (node (node (lf 40133852209159) (lf 843877) (lf 40133852209159) (lf 40133852209159)) (node (lf 981886983952621706) (lf 3326269) (lf 981886983952621706) (lf 981886983952621706)) (lf 16577388695) (lf 14027432077)) (node (node (lf 24740152582149) (lf 61029808201775) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528357404677) (lf 3244411) (lf 55528357404677) (lf 55528357404677)) (lf 35738222026797) (lf 6241820693)) (node (node (lf 113810124955787) (lf 68727731871803) (lf 113810124955787) (lf 113810124955787)) (lf 58827026554891) (lf 35738356260921) (lf 136904298930389)) (node (node (lf 47830836371463) (lf 3187075) (lf 47830836371463) (lf 47830836371463)) (lf 97318524526737) (lf 1646665) (lf 123709890928797)))) (node (node (node (node (lf 2483134469) (lf 52232909873183) (lf 2483134469) (lf 2483134469)) (node (lf 48932092846101) (lf 3326221) (lf 48932092846101) (lf 48932092846101)) (lf 12483739828) (lf 14564335817)) (node (node (lf 110512261111943) (lf 16577847527) (lf 110512261111943) (lf 110512261111943)) (node (lf 121508719730843) (lf 3260747) (lf 121508719730843) (lf 121508719730843)) (lf 94300641405253634983526424) (lf 131405666967751)) (node (node (lf 86321394720901) (lf 139104933028053) (lf 86321394720901) (lf 86321394720901)) (lf 56628540137479) (lf 103916399599773) (lf 7986733143)) (node (node (lf 97316511015053) (lf 68727262117948) (lf 97316511015053) (lf 97316511015053)) (lf 33538124898317) (lf 1613893) (lf 8255168603))) (node (node (node (lf 1105927) (lf 14967038159) (lf 1105927) (lf 1105927)) (node (lf 828746454143238280) (lf 3293467) (lf 828746454143238280) (lf 828746454143238280)) (lf 16443187381) (lf 129206509478091)) (node (node (lf 2885787659) (lf 8255266891) (lf 2885787659) (lf 2885787659)) (node (lf 52231030431767) (lf 3211615) (lf 52231030431767) (lf 52231030431767)) (lf 136901614182553) (lf 123709085573325)) (node (node (lf 17043571204107) (lf 16712130743) (lf 17043571204107) (lf 17043571204107)) (lf 22542605918217) (lf 1564735) (lf 9076798002144061472918)) (node (node (lf 15944596496389) (lf 17249034431) (lf 15944596496389) (lf 15944596496389)) (lf 6936768500368374268044) (lf 112163609419908) (lf 9224371956933029609626))) (node (node (node (lf 10134610055) (lf 141302345490649) (lf 10134610055) (lf 10134610055)) (node (lf 87421711769739) (lf 3326251) (lf 87421711769739) (lf 87421711769739)) (lf 3691307031) (lf 42336164282380)) (node (node (lf 11476885643) (lf 16980222125) (lf 11476885643) (lf 11476885643)) (node (lf 855771350710796430) (lf 3309941) (lf 855771350710796430) (lf 855771350710796430)) (lf 12819341499) (lf 185823505596500)) (node (node (lf 81605370651179753903570950) (lf 136905775554745) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 12416589993) (lf 106115691307167) (lf 66526963769369)) (node (node (lf 99516339626117) (lf 17249050873) (lf 99516339626117) (lf 99516339626117)) (lf 105015105904783) (lf 127007486189767) (lf 68725718556701))) (node (node (node (lf 40133315338245) (lf 1925351) (lf 40133315338245) (lf 40133315338245)) (node (lf 51129237069837) (lf 3309887) (lf 51129237069837) (lf 51129237069837)) (lf 35737953558553) (lf 8117504253868195217548)) (node (node (lf 42334217707533) (lf 16040911055) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517413531813) (lf 1179664) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860077) (lf 4280059004650550493204)) (node (node (lf 113811198697607) (lf 16980599019) (lf 113811198697607) (lf 113811198697607)) (lf 10994736881380318601226) (lf 4362584124) (lf 136903762026649)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 48933166948361) (lf 139103053717709))))) (node (node (node (node (node (lf 141837671120900) (lf 8265136760400524181660) (lf 141837671120900) (lf 141837671120900)) (node (lf 100615985488007) (lf 3326211) (lf 100615985488007) (lf 100615985488007)) (lf 797232803100295312) (lf 48383411126280)) (node (node (lf 40133852274697) (lf 63778452963364) (lf 40133852274697) (lf 40133852274697)) (node (lf 51131384569869) (lf 3227973) (lf 51131384569869) (lf 51131384569869)) (lf 35737953542185) (lf 52232104534031)) (node (node (lf 80999653353768227677749252) (lf 68727597867109) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 94569275629700) (lf 1409068) (lf 94569275629700) (lf 94569275629700)) (lf 35738221912093) (lf 14832804037)) (node (node (lf 7600842271574581174410) (lf 16846250203) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 129205167038635) (lf 141300197744817) (lf 9150593986187843240136))) (node (node (node (lf 2508919334607006007301) (lf 15101321435) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 396347555212083208) (lf 3227925) (lf 396347555212083208) (lf 396347555212083208)) (lf 7852204085) (lf 58829174317131)) (node (node (lf 110511187370117) (lf 15503777959) (lf 110511187370117) (lf 110511187370117)) (node (lf 990895282651873428) (lf 3227987) (lf 990895282651873428) (lf 990895282651873428)) (lf 136901614297257) (lf 131405532717199)) (node (node (lf 112711552868493) (lf 136355885252788) (lf 112711552868493) (lf 112711552868493)) (lf 127005338443943) (lf 139101174472885) (lf 4353854988144777674774)) (node (node (lf 97316510998665) (lf 139105067245757) (lf 97316510998665) (lf 97316510998665)) (lf 32988369076236) (lf 55530236715013) (lf 4501428942933745811482))) (node (node (node (lf 1543626759) (lf 1843297) (lf 1543626759) (lf 1543626759)) (node (lf 972878684850651272) (lf 3260709) (lf 972878684850651272) (lf 972878684850651272)) (lf 16443154597) (lf 129206509461643)) (node (node (lf 2885902347) (lf 2056427) (lf 2885902347) (lf 2885902347)) (node (lf 423372451913875470) (lf 3162467) (lf 423372451913875470) (lf 423372451913875470)) (lf 4228358203) (lf 123709085556937)) (node (node (lf 43431850270727) (lf 1117028512710705334) (lf 43431850270727) (lf 43431850270727)) (lf 22542538801160) (lf 35738356146207) (lf 66526426882121)) (node (node (lf 10182836931263069331460) (lf 16846282975) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 34637770711055) (lf 56630151028807) (lf 68725718605901))) (node (node (node (lf 13356032135) (lf 141302345441489) (lf 13356032135) (lf 13356032135)) (node (lf 120409073885339) (lf 3309875) (lf 120409073885339) (lf 120409073885339)) (lf 12416639127) (lf 13758980293)) (node (node (lf 15944059559947) (lf 1957999) (lf 15944059559947) (lf 15944059559947)) (node (lf 8191210140077751713934) (lf 3252619) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12819325083) (lf 1744981)) (node (node (lf 87420906365063) (lf 16712114361) (lf 87420906365063) (lf 87420906365063)) (lf 25841543503883) (lf 12819325087) (lf 123709622509769)) (node (node (lf 954862087519273109) (lf 17248821441) (lf 954862087519273109) (lf 954862087519273109)) (lf 8781505959783715651750) (lf 127008023109831) (lf 139103322218715)))) (node (node (node (node (lf 9262121092) (lf 9298167940976408625308) (lf 9262121092) (lf 9262121092)) (node (lf 963870386419851398) (lf 3260681) (lf 963870386419851398) (lf 963870386419851398)) (lf 450613) (lf 14027399367)) (node (node (lf 79791760533807327459983364) (lf 7986798631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 414364153013288972) (lf 3162439) (lf 414364153013288972) (lf 414364153013288972)) (lf 66524279119913) (lf 495447641359466566)) (node (node (lf 81000834017453136398098436) (lf 66528306044981) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 30239724216359) (lf 1671244) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 16443416725)) (node (node (lf 9346855575561) (lf 2072701) (lf 9346855575561) (lf 9346855575561)) (lf 129204361715851) (lf 141300197695665) (lf 9150593986187843141784))) (node (node (node (lf 13221568645) (lf 123710025162911) (lf 13221568645) (lf 13221568645)) (node (lf 119307280507029) (lf 3162391) (lf 119307280507029) (lf 119307280507029)) (lf 3557072917) (lf 58829040082955)) (node (node (lf 110512261177481) (lf 16711753897) (lf 110512261177481) (lf 110512261177481)) (node (lf 1302559) (lf 3178841) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 8781650092566125297862)) (node (node (lf 112711552966797) (lf 66528440279095) (lf 112711552966797) (lf 112711552966797)) (lf 127005875364007) (lf 103915996946589) (lf 14564384919)) (node (node (lf 792713258540826760) (lf 17249050813) (lf 792713258540826760) (lf 792713258540826760)) (lf 103915460059301) (lf 11953868503918762827780) (lf 14832853147))) (node (node (node (lf 4764917767) (lf 53332622934104) (lf 4764917767) (lf 4764917767)) (node (lf 50029859676187) (lf 3211559) (lf 50029859676187) (lf 50029859676187)) (lf 4228325431) (lf 1679437)) (node (node (lf 9597722763) (lf 16040943819) (lf 9597722763) (lf 9597722763)) (node (lf 105014032031895) (lf 3309923) (lf 105014032031895) (lf 105014032031895)) (lf 4228341803) (lf 1008921229322191048)) (node (node (lf 25840603750411) (lf 66528373276760) (lf 25840603750411) (lf 25840603750411)) (lf 101716705222823) (lf 11732412989545260630046) (lf 66526963769429)) (node (node (lf 10182981059645553156100) (lf 16577716415) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 495430047025676302) (lf 56629748359175) (lf 68725987057749))) (node (node (node (lf 22541129293831) (lf 1153045214564942032) (lf 22541129293831) (lf 22541129293831)) (node (lf 981871590655615114) (lf 3309881) (lf 981871590655615114) (lf 981871590655615114)) (lf 16577454263) (lf 13758980237)) (node (node (lf 42333143932939) (lf 7449927727) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528357437477) (lf 3162491) (lf 55528357437477) (lf 55528357437477)) (lf 16845856923) (lf 5973385237)) (node (node (lf 113810124972175) (lf 9445854497302812229816) (lf 113810124972175) (lf 113810124972175)) (lf 58826892337163) (lf 12819226783) (lf 119311441666201)) (node (node (lf 17044108140551) (lf 141303956119745) (lf 17044108140551) (lf 17044108140551)) (lf 8781505959233624260750) (lf 1035941177416278150) (lf 139103053766813)))) (node (node (node (node (lf 2483101701) (lf 53332690001999) (lf 2483101701) (lf 2483101701)) (node (lf 48929945346069) (lf 3244301) (lf 48929945346069) (lf 48929945346069)) (lf 1499317) (lf 13490512009)) (node (node (lf 110510650499207) (lf 2023655) (lf 110510650499207) (lf 110510650499207)) (node (lf 103914386186389) (lf 3342663) (lf 103914386186389) (lf 103914386186389)) (lf 66524816023577) (lf 495447641359433742)) (node (node (lf 95118293049483) (lf 13724936103172250566740) (lf 95118293049483) (lf 95118293049483)) (node (lf 56627600613383) (lf 2064508) (lf 56627600613383) (lf 56627600613383)) (lf 106115557187757) (lf 5973401671)) (node (node (lf 1140965388) (lf 68727664967740) (lf 1140965388) (lf 1140965388)) (lf 1417261) (lf 1153027620231151792) (lf 8255152219))) (node (node (node (lf 11074183301) (lf 14967070927) (lf 11074183301) (lf 11074183301)) (node (lf 101715094446217) (lf 3326231) (lf 101715094446217) (lf 101715094446217)) (lf 12685090997) (lf 12175328519691929477130)) (node (node (lf 1138699) (lf 16644636840) (lf 1138699) (lf 1138699)) (node (lf 52231030431771) (lf 3342681) (lf 52231030431771) (lf 52231030431771)) (lf 106115288604825) (lf 8781650092566125265038)) (node (node (lf 7527046286980775231620) (lf 1684411688424226870) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1035927981531652230) (lf 9298023808194401697964) (lf 16577650887)) (node (node (lf 936845489248256136) (lf 16980353213) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879686285) (lf 112713432342661) (lf 16846119115))) (node (node (node (lf 10134560903) (lf 123710025212113) (lf 10134560903) (lf 10134560903)) (node (lf 10404368998033204142090) (lf 3244331) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 4228309031) (lf 51132458639373)) (node (node (lf 10403045515) (lf 16980467917) (lf 10403045515) (lf 10403045515)) (node (lf 105014031999119) (lf 3178869) (lf 105014031999119) (lf 105014031999119)) (lf 8254873643) (lf 712789)) (node (node (lf 43432789794823) (lf 66528238829624) (lf 43432789794823) (lf 43432789794823)) (lf 97318121808009) (lf 106115691372719) (lf 66526426865689)) (node (node (lf 99516071190661) (lf 1153058959534047422) (lf 99516071190661) (lf 99516071190661)) (lf 131403519221903) (lf 12027736550504451858438) (lf 68725987057693))) (node (node (node (lf 40134925950983) (lf 876645) (lf 40134925950983) (lf 40134925950983)) (node (lf 1286173) (lf 3211583) (lf 1286173) (lf 1286173)) (lf 9076653869361651826838) (lf 14832738501)) (node (node (lf 42332338626565) (lf 13503516619794991923246) (lf 42332338626565) (lf 42332338626565)) (node (lf 10773132750418941878276) (lf 3277179) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 35738222026781) (lf 7852433477)) (node (node (lf 113811198697611) (lf 67627146502203) (lf 113811198697611) (lf 113811198697611)) (lf 10994520702001000833034) (lf 35738289143864) (lf 123709622493337)) (node (node (lf 10256777044238889312262) (lf 3195139) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 106114751783081) (lf 48933166964805) (lf 139103322218701)))) (node (node (node (node (lf 4630618117) (lf 52232641437727) (lf 4630618117) (lf 4630618117)) (node (lf 252215324504653832) (lf 3211535) (lf 252215324504653832) (lf 252215324504653832)) (lf 1482805) (lf 14027399305)) (node (node (lf 84122371432581) (lf 16040911047) (lf 84122371432581) (lf 84122371432581)) (node (lf 103914386137229) (lf 3293515) (lf 103914386137229) (lf 103914386137229)) (lf 106115288719529) (lf 122609573945487)) (node (node (lf 95117487743109) (lf 139104933028021) (lf 95117487743109) (lf 95117487743109)) (lf 10847144912192706764806) (lf 139100906021037) (lf 6376054807)) (node (node (lf 114908697059469) (lf 17249050875) (lf 114908697059469) (lf 114908697059469)) (lf 33538124849165) (lf 46734412161093) (lf 6376087579))) (node (node (node (lf 1006706695) (lf 122609976598687) (lf 1006706695) (lf 1006706695)) (node (lf 972861642219094152) (lf 3326235) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685058213) (lf 113813212455051)) (node (node (lf 5033271307) (lf 8255266859) (lf 5033271307) (lf 5033271307)) (node (lf 52231030431759) (lf 3244383) (lf 52231030431759) (lf 52231030431759)) (lf 7084382990303170461848) (lf 114912858316945)) (node (node (lf 25839664226315) (lf 136905775308983) (lf 25839664226315) (lf 25839664226315)) (lf 31338833174537) (lf 35738356244527) (lf 1777753)) (node (node (lf 29139004497941) (lf 17248936159) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 116561655931012) (lf 1810525))) (node (node (node (lf 11208351879) (lf 141302345490641) (lf 11208351879) (lf 11208351879)) (node (lf 102815008792731) (lf 3162419) (lf 102815008792731) (lf 102815008792731)) (lf 7986405415) (lf 50582702866444)) (node (node (lf 13624369291) (lf 16913350860) (lf 13624369291) (lf 13624369291)) (node (lf 999886538786652302) (lf 3342709) (lf 999886538786652302) (lf 999886538786652302)) (lf 12685107371) (lf 1761493)) (node (node (lf 81605370723245044522893318) (lf 16712130777) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 11879653513) (lf 12953575599) (lf 66526426767385)) (node (node (lf 117108525670533) (lf 17249050849) (lf 117108525670533) (lf 117108525670533)) (lf 131403384971407) (lf 113812943986823) (lf 68725718491165))) (node (node (node (lf 22541666164741) (lf 1917158) (lf 22541666164741) (lf 22541666164741)) (node (lf 51131384569883) (lf 3326271) (lf 51131384569883) (lf 51131384569883)) (lf 66524816023607) (lf 1695823)) (node (node (lf 24740957888517) (lf 16040911023) (lf 24740957888517) (lf 24740957888517)) (node (lf 95119098552453) (lf 1245208) (lf 95119098552453) (lf 95119098552453)) (lf 68723570860061) (lf 14832836821)) (node (node (lf 113811198828687) (lf 16980599003) (lf 113811198828687) (lf 113811198828687)) (lf 102816082665643) (lf 4362584120) (lf 136904298930377)) (node (node (lf 118208171548823) (lf 3260675) (lf 118208171548823) (lf 118208171548823)) (lf 97318390276241) (lf 48383411142724) (lf 121510330736797))))) (node (node (node (node (node (lf 1106053) (lf 9298167940976811344028) (lf 1106053) (lf 1106053)) (node (lf 118208171532423) (lf 3350935) (lf 118208171532423) (lf 118208171532423)) (lf 864788446912544912) (lf 119310502125765)) (node (node (lf 40134926016521) (lf 1892455) (lf 40134926016521) (lf 40134926016521)) (node (lf 270231922305826828) (lf 3260741) (lf 270231922305826828) (lf 270231922305826828)) (lf 35737953542169) (lf 61028197556239)) (node (node (lf 81000833945388945089052676) (lf 68727597867093) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 98967322140804) (lf 1425454) (lf 98967322140804) (lf 98967322140804)) (lf 68723839311917) (lf 16443482325)) (node (node (lf 7600842271574581174406) (lf 16846250171) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 129204227498123) (lf 106115557171377) (lf 8265118743802991411352))) (node (node (node (lf 9463472261) (lf 123710025195679) (lf 9463472261) (lf 9463472261)) (node (lf 396347555212066824) (lf 3277077) (lf 396347555212066824) (lf 396347555212066824)) (lf 4094074917) (lf 43435877294091)) (node (node (lf 110512261111941) (lf 16711999689) (lf 110512261111941) (lf 110512261111941)) (node (lf 990895282651873420) (lf 3277139) (lf 990895282651873420) (lf 990895282651873420)) (lf 136901614297241) (lf 131406606491847)) (node (node (lf 95118293049477) (lf 138554908508340) (lf 95118293049477) (lf 95118293049477)) (lf 100616656707719) (lf 106115557073053) (lf 14967054551)) (node (node (lf 114908697043081) (lf 16980599005) (lf 114908697043081) (lf 114908697043081)) (lf 270240719472721932) (lf 55531042086981) (lf 14967087323))) (node (node (node (lf 2617368583) (lf 53332690051161) (lf 2617368583) (lf 2617368583)) (node (lf 1269787) (lf 3309861) (lf 1269787) (lf 1269787)) (lf 16443154581) (lf 1053955576194228362)) (node (node (lf 5033385995) (lf 1925323) (lf 5033385995) (lf 5033385995)) (node (lf 423372451913842702) (lf 3195235) (lf 423372451913842702) (lf 423372451913842702)) (lf 4094124075) (lf 114912724066449)) (node (node (lf 25840603766799) (lf 2039929) (lf 25840603766799) (lf 25840603766799)) (lf 30789077352456) (lf 34638576082975) (lf 48934106505241)) (node (node (lf 10182981046451145187332) (lf 16846282943) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 279249018239107086) (lf 43435608825863) (lf 51133398229021))) (node (node (node (lf 7305658333200028598407) (lf 9445746397716005191888) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815008776331) (lf 3326259) (lf 102815008776331) (lf 102815008776331)) (lf 16577405111) (lf 112713566560397)) (node (node (lf 24740152582155) (lf 7449960527) (lf 24740152582155) (lf 24740152582155)) (node (lf 1351717) (lf 3277175) (lf 1351717) (lf 1351717)) (lf 16845889723) (lf 6241853525)) (node (node (lf 96216999387271) (lf 17249018073) (lf 96216999387271) (lf 96216999387271)) (lf 58827026571307) (lf 105015642808479) (lf 136904298930391)) (node (node (lf 954862087250813060) (lf 141304224751841) (lf 954862087250813060) (lf 954862087250813060)) (lf 8781442908838841073806) (lf 118211393151111) (lf 123709890977949)))) (node (node (node (node (lf 1089541) (lf 1826911) (lf 1089541) (lf 1089541)) (node (lf 1253401) (lf 3293449) (lf 1253401) (lf 1253401)) (lf 483381) (lf 114912455614601)) (node (node (lf 79791760605869319544422404) (lf 6912794663) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3394471141484863324172) (lf 3211591) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 66524279119897) (lf 423381800648753166)) (node (node (lf 86321394720907) (lf 68727329300565) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841275035655) (lf 1687630) (lf 25841275035655) (lf 25841275035655)) (lf 68723570810909) (lf 9003002018649834291348)) (node (node (lf 9346788458504) (lf 68727732084797) (lf 9346788458504) (lf 9346788458504)) (lf 1053937981860438154) (lf 869299194305118384) (lf 1794139))) (node (node (node (lf 10000375941) (lf 15101321423) (lf 10000375941) (lf 10000375941)) (node (lf 101715094462601) (lf 3211543) (lf 101715094462601) (lf 101715094462601)) (lf 7852171301) (lf 58829979639883)) (node (node (lf 110512261243017) (lf 16644882632) (lf 110512261243017) (lf 110512261243017)) (node (lf 52228882915351) (lf 3211609) (lf 52228882915351) (lf 52228882915351)) (lf 101716973658265) (lf 8191291231262545068174)) (node (node (lf 6346382602072256233604) (lf 66528440148023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 127005338427527) (lf 139100905971885) (lf 14967038151)) (node (node (lf 936828446616682632) (lf 16980549853) (lf 936828446616682632) (lf 936828446616682632)) (lf 11611234469) (lf 11953940565910847266820) (lf 14967070923))) (node (node (node (lf 4765048839) (lf 6510329948) (lf 4765048839) (lf 4765048839)) (node (lf 32437673615371) (lf 3260711) (lf 32437673615371) (lf 32437673615371)) (lf 3825655847) (lf 51132458688581)) (node (node (lf 10403029131) (lf 16040943787) (lf 10403029131) (lf 10403029131)) (node (lf 122606218076311) (lf 3342691) (lf 122606218076311) (lf 122606218076311)) (lf 4228341787) (lf 941365585509941392)) (node (node (lf 43432789794827) (lf 66528373276728) (lf 43432789794827) (lf 43432789794827)) (lf 11879653543) (lf 106115691405487) (lf 53332287332377)) (node (node (lf 86321931657349) (lf 1153058960071049438) (lf 86321931657349) (lf 86321931657349)) (lf 495430047025643534) (lf 47834057990151) (lf 53332555767837))) (node (node (node (lf 40133315338247) (lf 1153045214564909264) (lf 40133315338247) (lf 40133315338247)) (node (lf 981886983952629915) (lf 3178813) (lf 981886983952629915) (lf 981886983952629915)) (lf 12282290327) (lf 14832771277)) (node (node (lf 42334217674763) (lf 7449731119) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528088969221) (lf 3187075) (lf 55528088969221) (lf 55528088969221)) (lf 9224227824150619963546) (lf 6241820741)) (node (node (lf 113811198713999) (lf 2056315) (lf 113811198713999) (lf 113811198713999)) (lf 32438747488267) (lf 7084410014100092207262) (lf 136903762043033)) (node (node (lf 30238650343447) (lf 1157563659344150720) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 1035945575462789254) (lf 123709890928845)))) (node (node (node (node (lf 4630585349) (lf 53332690001951) (lf 4630585349) (lf 4630585349)) (node (lf 31337759285257) (lf 3260685) (lf 31337759285257) (lf 31337759285257)) (lf 1532085) (lf 14027399365)) (node (node (lf 92919001325703) (lf 1892551) (lf 92919001325703) (lf 92919001325703)) (node (lf 121506572230805) (lf 3162443) (lf 121506572230805) (lf 121506572230805)) (lf 66524279021593) (lf 131405666967755)) (node (node (lf 112710479093899) (lf 13724918087123332661300) (lf 112710479093899) (lf 112710479093899)) (lf 30239724199943) (lf 106115557187741) (lf 7986683991)) (node (node (lf 1140965384) (lf 563017031415988284) (lf 1140965384) (lf 1140965384)) (lf 33538124898341) (lf 1153027620231119024) (lf 6241869851))) (node (node (node (lf 13221666949) (lf 122610245034143) (lf 13221666949) (lf 13221666949)) (node (lf 119307280490633) (lf 3162395) (lf 119307280490633) (lf 119307280490633)) (lf 12416622757) (lf 12175328519692063694858)) (node (node (lf 1006739467) (lf 1925227) (lf 1006739467) (lf 1006739467)) (node (lf 34636696838159) (lf 3244381) (lf 34636696838159) (lf 34636696838159)) (lf 136902151184553) (lf 8781650092016033906830)) (node (node (lf 7527046286980976582788) (lf 16712130791) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 1384489) (lf 9298023808194401697948) (lf 14430036119)) (node (node (lf 936845489248239752) (lf 9445872513900345000124) (lf 936845489248239752) (lf 936845489248239752)) (lf 12684992677) (lf 117111478853765) (lf 14698504347))) (node (node (node (lf 11208302727) (lf 141302345490653) (lf 11208302727) (lf 11208302727)) (node (lf 10404369013426366930954) (lf 3260715) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 4228309015) (lf 50582702866500)) (node (node (lf 11476787339) (lf 16980467885) (lf 11476787339) (lf 11476787339)) (node (lf 122606218043535) (lf 3195253) (lf 122606218043535) (lf 122606218043535)) (lf 8254873627) (lf 745557)) (node (node (lf 43433863536647) (lf 16712130805) (lf 43433863536647) (lf 43433863536647)) (lf 11879653541) (lf 106115691372703) (lf 66526963769417)) (node (node (lf 117108257235077) (lf 1153056760510791870) (lf 117108257235077) (lf 117108257235077)) (lf 105015105904807) (lf 12027736550504854511622) (lf 68725718556749))) (node (node (node (lf 13745036271621) (lf 876647) (lf 13745036271621) (lf 13745036271621)) (node (lf 15944730714125) (lf 3244351) (lf 15944730714125) (lf 15944730714125)) (lf 1515577) (lf 121509793800333)) (node (node (lf 24740957921293) (lf 16040943823) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773348927599102173188) (lf 3309947) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 68723839311931) (lf 5704818709)) (node (node (lf 96217938911367) (lf 1702428837122228282) (lf 96217938911367) (lf 96217938911367)) (lf 10994736881380318609451) (lf 35738289143864) (lf 136903762026697)) (node (node (lf 10256777044239291965446) (lf 3219847) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 97318524493969) (lf 40136939708425) (lf 123709890863261)))) (node (node (node (node (lf 2483200005) (lf 12913153249393756520478) (lf 2483200005) (lf 2483200005)) (node (lf 396330512580509704) (lf 3244303) (lf 396330512580509704) (lf 396330512580509704)) (lf 4094107701) (lf 7969930299079227113608)) (node (node (lf 92918464454789) (lf 16040911015) (lf 92918464454789) (lf 92918464454789)) (node (lf 121508719730837) (lf 3342667) (lf 121508719730837) (lf 121508719730837)) (lf 106115288719513) (lf 131405666967695)) (node (node (lf 112709673787525) (lf 136905641074869) (lf 112709673787525) (lf 112709673787525)) (lf 10847144912193109417990) (lf 139100906021021) (lf 7986667591)) (node (node (lf 97316511015049) (lf 141304224768221) (lf 97316511015049) (lf 97316511015049)) (lf 270240719472721932) (lf 55530505183301) (lf 8255135819))) (node (node (node (lf 1543577607) (lf 14967038111) (lf 1543577607) (lf 1543577607)) (node (lf 972878684850667668) (lf 3178789) (lf 972878684850667668) (lf 972878684850667668)) (lf 12685058197) (lf 120410282221707)) (node (node (lf 1812062219) (lf 7181262891) (lf 1812062219) (lf 1812062219)) (node (lf 279240221072211982) (lf 3293535) (lf 279240221072211982) (lf 279240221072211982)) (lf 9150449853405433594024) (lf 123709085573321)) (node (node (lf 43431850270731) (lf 16577781975) (lf 43431850270731) (lf 43431850270731)) (lf 31338833158153) (lf 35738356244511) (lf 53332287348809)) (node (node (lf 46731190542357) (lf 17248936127) (lf 46731190542357) (lf 46731190542357)) (lf 34637770743823) (lf 116561924366468) (lf 53332555817037))) (node (node (node (lf 13355835527) (lf 123709890961617) (lf 13355835527) (lf 13355835527)) (node (lf 120407194837147) (lf 3195187) (lf 120407194837147) (lf 120407194837147)) (lf 4353710855362368028694) (lf 414373501882368012)) (node (node (lf 13624500363) (lf 16913350828) (lf 13624500363) (lf 13624500363)) (node (lf 999903581552459926) (lf 3162487) (lf 999903581552459926) (lf 999903581552459926)) (lf 12685107355) (lf 1794261)) (node (node (lf 87420906365067) (lf 16712130745) (lf 87420906365067) (lf 87420906365067)) (lf 6789194545579406164104) (lf 12953575583) (lf 103971162662587912732344344)) (node (node (lf 117110136348821) (lf 17249050817) (lf 117110136348821) (lf 117110136348821)) (lf 105015105872015) (lf 127008023060679) (lf 105180088500219139439820828))) (node (node (node (lf 40133852209157) (lf 7852564549) (lf 40133852209157) (lf 40133852209157)) (node (lf 33537050976269) (lf 3350935) (lf 33537050976269) (lf 33537050976269)) (lf 31339772715033) (lf 52232104534087)) (node (node (lf 42333143932933) (lf 16040714415) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517145063557) (lf 1277980) (lf 99517145063557) (lf 99517145063557)) (lf 35738221977645) (lf 14564368581)) (node (node (lf 6420178585566483398790) (lf 16980598971) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96218878664843) (lf 4362567736) (lf 123709622395033)) (node (node (lf 100615582834823) (lf 3285391) (lf 100615582834823) (lf 100615582834823)) (lf 106114751766673) (lf 396356904081195016) (lf 139103053717661))))))
set_option maxRecDepth 524288 in
private def p700614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91c57f82a30542145c291841b17aa2f6c3c44bfd83722bfc12382a10a560a8c28b852308362c045ea8afd09e21ef458886fd17fa2f865f08c1393c6303e5898bff8eb6214a5fec557048e119425082df1626203c6074be18372091c5ea8afd162a2c445e28b130eb62f825e2c93b17ad265e0dc80e304ee2bfc12382a109e20a8c3de8b1116122f1420a84190896265c58a87ff0fda1b8c6098bfd03722bfc1238bff0541304e1238b01041215ec29d8c05907e0b7a12ac2550f3a213a4cbcb090372038c13b8aff048e0a8427882a30f7a02e400c898d0a6a0e540828a11142a30344f989fb14ba28944cb409f813e00324cbc99717fb0ad44274997980a104c0e684d70df2265a5e2cb090372038c13b8aff048e0a845c48c0917fa10d429a84db178a06e4071827715fe091c1508b89181210d429a84c308ee2c5458484f105461ef405c85790a8626644cd87a30862095c605c413179328e45728a60978b06e4071827715fe091c1508b89162a2bec15180b9003230340838bc90c9a083c5e28c018dba1b844014bfd961206e4071827715fe091c1508b89162a13c415187bd017200646008bfd0dba1b84401864d020e28444f98a3714ba303460584cf0a86095c20987a30862265a605c27715fe06e40718c0a981b28544fd8a25142227cc51b825304aa103c36b81cc97fb09dc57f81b901c6091c1508b1115f60a8c05c801917fa083c5e28c0d056a30463de884e981f1d6c4264c0d83722bfc605c24717f60a825e2caff17122c5427887bd048e2c0460387a70dc61b945e284cf04a628dc4f98a21178e0732604c52d0a36106a603c2df05c205941054bc589e230145e24bfd962206e4071827715fe091c1508b89162a13c415187bd0172006457e8bc9055a300c39e86fd0dc61e3c5fe82b510992ff65fe8c05884615e2601c23f048a01541064c018372038c13b8aff048e0a8429d8bff97f62c225fec1c5144227cc51b8bc304ad2fee278857a97f312542bc4bf78df2266a5e2c6e5039a28844f98bc497eb20ac4e989d71196262a5f9cb6f17dd2fc6185834697df24f45eb4bed96de2f5a5f5c769047d2f9e0dc8aff048e0a8c150852b0a46145c20d85590c9a127c5f5823f04761bf405588030dc21e1449d8be697d706e457f824705461ef4150852b0a46145c20d8b110ab2127c2398be7162621245f4c73d0eae09140558b0a97cf19345f386fd10061e9c3d589e313a52f9e4f18bd697cb284450a89f313f628dc51281c5038e103c36b825697c71f9c3f986e3041220b416f4bb99772094a050c0a116152f862ab87bd048e2f8416f847317b92f863de8bdf901e21225eec99912de274a5edcaff0372091c15085230a2e106c49d8aff0372091c15085230a2e106c25085570a560a8c4f18bd70dfa1b8c5ecc7a70f56274a5ebc96d0e0e249a5eac55703f6127c16f823f17a71e9c37e8bd18e4e1b8a5e6c1fb179a02440b2823d0e4e0b725e6c1fb179a1c9c16f82dd08c2057c11d8bcf813a00325e6c1fb047e08f4230809d05b6057c0064bcb88ee124c5dd823a979306e4071827715fe091c15084f105461ef405c8019178a27cc51081c5178f10c44cd4bc589e21ef451b82531787135c4cc4bc18c0a2c2a5dfc46108352ef623b8479048a2eee0548b02942f27fc50b4bb9839a2ede51b8aef14412ed6284857a9767119c23089d2897b105c20c84bc97631b8c5cd87f3162a142457f4baf8b2a16642a88557095a106a5d6cbad10de21b43f28b6e975b209c4168b6f173621c25d5c86f10da1eb45b74ba9905e23fc0b786c30d690eee1dd8b048423084410a8604974f141c2bf4ba5926e21f25d1c91b123a1b8c20d8b65105624e42b489d6974326dc48e8b8f16fb158c5be4b9f90562dca5cec9d1126e2cea5c6c97d17192e6e3f887e50dc52e664158b979272274a5c7cb8f16ca24e44e84b2d8d961fe45964b95905e23fc4ea4b938a0a2db417c8a5d17232bbc51f4b8f92361b8c5b28b8d904a27525c5c82f0d86219a5c4c5310a3e106a5c3c23b15f92e1647c897b13a12e0e5b7885912fa274a5b7c76716dd2e0645388a91616021c5814b7f939e275c4bf8b7d8ad2106a5bdc9c9138a0faa5bcc1bb037e2d2a5bbc26305452dd62d0859d169700145a586da96e724e439d4b7190da21c4393882516df1dcc3714b6d8a0213d42094b6b82ce05840064b6986de05341e64b67914e21f25b2c8f911fa21f25b1c90512a92d8601c800c8abb15745834b5f82de06c25aec36107492d6e40c884a96b32b3443c4b5786c60f325aacaef15a92d4e3f186e296a322041d44b4f800a280c5004b4d90a2214c40c87d3161e1af45864b37966e00145a5caa716932b4c4fe4b478fa61f5446acb0d11aa2c525a2c8c31687224c43e4b41893a12a420d4b3f86c60e82258c4b1094a106a59ec61f112e2cee46a887c96731d943b886e2966f1f0c3e786da966b1f544294b3390a621443e78b2296631df43c08b0b15fa02241134b2f8de22462596c77d13ce21c2595c53f1026094416182c5008a07d2594c47303fa2512492c70d088e2492593c75712990c965818325160d2c9635c85b50d5a18f40064b239022205436d4b218eae17f258fc0d90c952c7635686b501b2192258dc6b50d6e1af43244b1992aa25342298934962f18142fe80430bad) (q (ReplayFast.packedGroup 6 0x2c043de842308ee2c44584801903722bf40e28a21145227cc5018a5d15da2b6c5fe81b908ee0a6c57e8bcd18122c145c48b1509e21ef42118b13176e31540dc847705362bf45e68c09160a2e2427887fd161a2c540dc87bd084619346008bbd18ab1b8c3c7899913361be448b8875110225e426a83a0977b2bf43de86fd177a104c2bd84d113312f365e681fb0ad608fc16f86fd10721b8a628c9d313aa226c5944bb78ede09de0fe823e84ab23bc1e74253836606dc0af8bce84a300640dc80e3048e09dc57f825504a60a8c15087e70fe630e4371844b0e222edc580825103722bfc12382a30ff20a8458a84f10f7a266a5f1cc3b1286312a5dbc55717c526b64d68b1484a706e4123827715fe0954129801901c60a8c15087bd0fce1fe43fb87f309e22c5458686e301f61c445828c090896314413b8aff0372038c12382a104a6095415187f7161a03ec5828c0909e22edc5848c55162631645808be318b714ec2bc4c5981c611dc24a8afd05460a843f387f70fe6218458686e3047e03ec1018c5798122c1262ac25513c22eda629c4e109b62742626caf714772b0451d4bf9940e2b725dcc149032d2ede13b8aff0372038c12382a104a6095415187f7161a03ec5828c090fe61f9c37187f909e22edc5848c4d1286312c589853b17f12ede129825504ee2bfc12381b901c62bf415182a10fce1fe43fb87f30dc62c3407d8b051812080c5f5846708c2312a129cb0904aa09dc00c80e304a62edc5dc81b915fe091c15187f30fce1b8c38887f9162a0a8427887bd13c2314a5dcc27715fe09540dc80e3048e0a8c3fc8b15054213c43de80b90032266c4cc84310df2135c5dc4bb78372038c13b8aff048e095457d82a310ae1fcc3f386e3054213c457e8c551602006405c8277176d31565e681fd17d60b7c21a8c4789b6106a129cb09188e09dc57f82550372038c12382a30ff22c543f987e70dc61c4415084f10f7a00641298c4d18a72c4c24a85790a863146128899a989f1cf43ae886f0d962c2a626cb6f127231246258bbf886a136c5df425384ee2bfc0dc80e3048e094c1504c4b9056274c2708bf498932f5c220896c988f09dc57f82550372038c1238afb05461fcc3f386e3054213c458480b900322bf43b4882b10de311c5db8b00988f07f411e81a105b9311623b85789887235c5b34c2d84ae30b436d4c4188ea30fe5818321160d30c65c48531186130f64b689a513a127e64fc80049877154c2ac841a9873145c291841a947b281c51e4c379472095a61aca6f0a252ade55b87e098672b945524c239846205c4274c3192762dfa60dcc1b039930be0448224985b2a945728a3898572bbc5764c299422041a613c7a313312f064568bc0981f2c0c5f7c8ad16152f9e52e8412927b1d3c4294255962224f45f3825484a310c437c81cd144227cc52e8aa10826094436d4be7803209dc0dc80e315fe091c15182a117ce149c58285170a46106c07d8b0d184e2c043de8aff0ffa1fac3718c29181e1ef457f87fd0fd61b8c25089e3182a2fba614c7111845309e13b8aff0372038c12382a30542149c58280fb161a1ff43f586e30a2e148c20d8557180b08246024c25944e304e5a4800484ab09dc57f81b901c6091c15182a109e22c4458482550f7a304c4294c2390a6213c3768813038e308636d8c1f94422bbc550425584aa2c2413b8aff0372038c12382a109e202e400c8bb6983b08f42328244976f2edc2bf857b0dae0944211844d038e306e2098a2118332bbc52e4bb78afe15ec21184cf176d302e0578b0295772bc455d4255961209dc57f81b901c6091c150825504a702e4278857f0af611ec24384cf1816094a609c21b0afd2f9e2998801160a03ec586499783d6089212ac277161206e40718aff048e0a842788bdb1622095457e8277160206e40718aff048e0a8427882a3132e2c343f586e303fa08fc39382df146f14ec2bd4997962224f457e8b010372038c13b8aff048e0a8c3de82a101f62c144cb8c0884ab06e4071827715fe091c15187bd0172006437281c7144227cc51b825497cb1ce439882de97b711dc2bf4bc581c60a8c15087bd162203ec5828c09094e265e0fd8c15047d24f613b8aff0372038c12382a1132e145c291852b15f60a8c3de8b11017200645ed8be7178a1b84401864d020e28445f289f313e2001460981ed083624f4589875b0ab230642cb8477093a305c5814c1988022c0c24b8c1780e2089249ec03b127a12845eb872d0ab2165c23a83f9080222641984bc595fe06e412382a105461ef45888bc50b12278c5898bff13c62c4c0dc8afd17fb2fa44294bb784ae2edc0e24bc583722bfc12382a10a560a8c5f385170a46106c3de8b1117fa2bf460787bd178a305639e8852978b12845e24c0d97ae2c4a5fecaff0372091c15186e30f561e9c15085170a46106c24f855913a611cc49d823f047602ac3c24be795fe06e412382a10a56148c28b82a30f7a2c4437e8be71826106c3de8bc50942303a5e2c7bd178a303a5f3caff0372091c15187fd161a1b945888afd038e2f9c5108813102e2f864f98aa10db52f6e0dc80e304ee2bfc12382a1132e14ac15180b900323034083864d180206e457f8247054214ac32682a30a2e148c20d8b0117aa2bf42ab84f10f7a2c445fe88030f4e0b7c2328be10372) (ReplayFast.packedGroup 6 0x2bfc60cca21055627cc2788a5d1831322e5128ae5142932261408c6e98f3124c589833715fa108c23b80190372038c6408bb715fe0a0442788530e7a1bb4389824518ee02440558bcf18f2204463888b302be2c3458788930d7a18f43584c798c9a2bf400c81b9013a02ac58585bb190a1b8c3c78c7910a532163bd891b0e1d32061518bef0555308e0578b0918462c52635c16d035d308e6358c2298f728a45608ada98df213c429871310261bb463b4c6d82d606b2635c019050209fc588842313ed31a637f8038984b1e6c4cc4c2395fa2bec2118477003206e40718aff038a288415182ab13e613c452e8bef16023066599857a97df137c12d825f179e091411d8b3b83f207f40fd800d0dc6106c37f843d00712cce226853f0825201e29d854516662c0213bc3ef07d60fa4190837d083502be5888c6b015d04260028c7d150102be5888b090212201c13b80ae94d71d5c429427794d61ef423b801915fe1ffc3f6827694d703dc07c8bee944701bc24dc145032d02be00c8b3b09362c443de885316222bf423b81b90e7a1d5c58580af0489126e5888b15066e1ef424d844d176927de429884f0dda072c51089f30e262a844cc879b0db5126e211849b14d627dc5118c81039529a624d8413183229a259dcb110f7a11dc00c8aff16761ff43f582778dc62bf40dc885318461cf413b8b00980b01bc3018049032d2cee2118019038a28844f989f101c62c3407480fb000a2c1458887bd00762bfc57e84770372214c39e8c2316762c025fbc1fb18112cee122823f014607ec0068c0904b60a82403c109161200645818b3b04ea03dc07c880717df2c345f4c8db1609201e58887bd100e214a5e6cc2503952f1663e8a20900f2c44581849316261ef421184770e7a1bb40e58a21144627cc4fb8aa1155e213c38987630db617cc3c78c6d100d2cee2498b1315fa108c23b801903722bfc0e28a2113e627c459d87ff10021fb458686e301d200140368bb716022e5e0a0819696772c443de8853084611e400c81c5144227cc52e8413162a13dc5508aff0f7a1bb459d87fd0fd61b8c38886db12e6266259dc6ed0e7a108c23c8019038a28844f98a5d08262c4426189f115fe124c5898afd08ee09440dc8b0d01d200140f9803b1602091411f8bc503f6096c3d6829b08360034401802b0e0e1122084cc0502112cce41f8b96965722a459d4aed820631a2406c413140e299a084caed16122f3458081090f4e1eac6378be8900b2d144ea404585860b14022800513e227d44f989f7144228bc0e586d503e904260848afb15fa2cac58180a9160209fc3de8477162206e40718b33160a0ff440287fb0dc620345898be90a8a2c1c429873d0eae090458587370d8e187c0d885b516d520165818b1116022bf40548275084611dc128801903722c3440280ed19092cce57e827f084611dc1288019020603ac58687fb0dc62034589847d03e61bb45de480d8ede31ec2bd410996562c0c58082750f7a2c4400c8bf710122034403878f0f4e1eac084847d1626214c2118c7917dd0426588864d0846006459981090936214c509c6ed0e8231da084c251003229a453589f313ee28b45098a230212072c00180b70daa07d415f480d8c9a2bec5818afd01522c04211847704a200640dc86e50dfa072c1208a21144a07ac4f989fb14ba285408480b7101a150c15f480d882614fc15f4809901a1b7c4044bf7962a2c0413f87bd08462c44128801901d62fdc643c5430af5321636e86e50dfa072c1208a2113e627c4002803b041a112c0f94c838986106a595cb2b16013206376885298f31bb439f8c779842072a595cb2b0f561e9c23c827f08462c442bd8b33803214ec29f854508262c1c52e8a6513aa27cc50188ff14422aa458781cb0dda2cca637c53b0a8a2c1c5b289d497ef2fdc0f94b2b89262c4c23c8afd0f7a108c23b8b1118de31dc37187110ede31e459586ed109931fe0028a1118fb2bbc4f84b2b8032072c51089f3145a29745508b2b082531ee29d8545160e24e45c2896d1686268c4e84c79901e2064587893912da268c4e788f7168507ce0e581f3144131de23c842304a2006437287fb03962c3451080ed03e727cc4f88a2d14ba2a8400284130a7e07cc595cb2b0db531be13a8019100e1b940e58a2113e62974637841298eb1c740fa4c6f8a7e2fa613f857a83e7205c0f982c297af08fc601841508e62f5a5e6cafd15f611dc58881b918de2c4c5f48bcc98df2bf457d87bd08ee2c440dc8c6f015230541224c6f98de2f32639c53b13a9094e1298091036d31c644b85ee98df06e423b8afd15f62edc2118b1100321cf43768245039602ac5108b0b13e61cfc55086db0f1e1b8c636c70712da22544594aed980a2bb2635c21b177931a65828c679152235c43e438187022c1a632c8c910f9236646c8b0498c71abc5874aed95da2c443de8c62979f02445e74c638032308a62fcc5f180531865db8afc95db2bb457d4c5582ca003204fc093013d2bb657f8b01161206e40718aed05421eb46308c551625318623b849509262bf45818bcb015207f41228c5f8dfa1b8a62ac1b905421eb412d87bd08ee2c4462a8afd18bb086c4294c5982da1b3262acbb70dc61bf411f824503f22f3a576caed180b086c5e64bfd8ad630125e6cb11177b1ef44294aed95fe))) (q (q (ReplayFast.packedGroup 6 0x188c3128c678db621e46498aa698bb1c3c481899a983f20cc4ea4bf78a1215fa5dbc88f0c052d5628683a896770d941e64b338a2a148420d4a2d83ee24645aa8a2c9597188c3138b750cc12b2653185250a32106c5a088da94c716642ca85511681297656588789453155c2508596944b2b2443c4a1590622c3a501c5c30d2927ee255841a93e7154412e82de91b7155c2cb48ad8a3215442c94281836606dc0af809e838b1fec3f486e2815f0264052800c81532c4458480a9115a02bc23d821b042e0714531423b940628a20e2cb09015e086c4568b110152323410b8197092a2c4c10d847b0846006405b8c5d0de6073451289fb142a236c085410d8bae00145478af113e902be5888b090152108c00c80af16023224580842304a200640e28a2113e628b452e8b33021a08ec0018b3a847704342118019038a28844f98a5d166627c41288bf7183e0012086c0b7031a2fda057c0a916222bf408688ad161a02bc2118477003206e4071823b050122ce19b88b296770afc162845118e92a8604381968477071c15182ab048a08ec12e825f167504364568b11161202a40578069021a11ec10d8aa114c72c04531819694cf299c36d8a071555298e2118019016e050400289f113fa27cc4ff8a1114c62ccc20989f7191a042a550cb09162202bc05488ad021a086c6468b1100d2108c00c8aa1191e2edc0854aa196221254589821b08f601a4211801901ce065c46dc8530de6073451089f313e2297455080050826236c0a18b0f160e27dc29d884111fe275c4ea8937118a21f2591ca630825236e5918850821b01a45868b090846006457e810d1602236c58180970146003405a8c8917ef108c00c81c5144227cc4f88b970009236e03488db176f02dc0cb48db88f2108c00c8bb71912236a5dbc423003203dc0e28a2113e62974599841313ef13cc2bd48db8032042c64581c4821b2bf421180190372038c0868097014600340e3828195fe03dc140827f11b62c12086cafd161211dc00c81b901c62c0c2498b13176e2c140868aff050209fc21188db91b627dc58a4bb795fa108c23b80190372038c07b80e715fe07140e38bb714420a8c15589f304ba097c4f886e3000a1dec01d823f001a07ec016841b08821c3a456cb11161202a40578251003206e407180f901d203ec57f8b05115a2fdc10d8c6f162a14cc1554bf7960a2bfc211847703722bf40e28a2113e627c452e800517ee2c045998141172e307e01f82be97ef08ec5fb82aa915b02a40578b11161203e407180fb160a006407488ad092a086c6378b1516261244604cc67160522b60348aff084611dc0dc8afd038a28844f989f1000a00ec5cb8b01021a071c589800d0926028c58143e99692104a086cbb705460aac12f8c090dc607ec3bd823e815332640868b0901521244581821b042611ec57d80af08462c4407183e9161a22b45808c9f161e1af45af8b0717d232342a28afb161a1af41288019192213cc2098a5d13e6284408380b7057d2d7e1fb8b5e915b1244581821b08f6323457d81b901c62bfc15588ad18b22c1a456c0e315f62c345668b0f09e2108c2bd853d08262994501885310a22aa43798b2287d32c2458880af15f602a40868c9909222c0c24a8b130436084c23d80e3115a2c0464f8b0f07d22c141fe8c1f04fe06b4640816f160d307e211801910a6214437987bf102e2bb661081cc87d32c042118251003203bc1f483f715da2c1a5e2c005178a07321f4c0ef02062c0421182510032307c583816f07d213cc2098a5d13e628840e686f310a50fa647f88a90af621f429d88c907d1307e2118aed8a8a3204279841314c627fc4fe800502a60afa456cb11084600645768b0f115a0ff4582810310a621443798b23183e0732456cb1115da193407188ac98ab099c2774c1b82be3152456c1b7115a1b32576c4230032038c576816d03722bfc0d682ab07ee13c4583857b10a614f43798c1a993f086c64d4a05800a281c5024c99961202a42488b03021a12545898c9916562c3264ec5c70c0532665848b110152124458182170436326264dc81910a1326657d80ad1616214c32a8604992f159c20d4c95882621e45318c9395a62b2a648cafb01c631ac5808c818a8a15ea5fccc7f020d04366408b110152086c0578c8d02192f065fc8412821b2c2458a8491092a085c10d8423192202ec57f8b03162600640dc80e3055613c442987cd039a289451389fb13fe2854522810d07422f0444182f697f3299c5fc8916992300640838c8f942a27ec51281cd0de624f2640cb11162a02a410d8c6f8fa2214a611c56d10820b8a5a4c0051692298a60cc3e9160d07ce239820a838f096c15140a9815e2c246118afb1622071c5818c19162211dc57e8b0d19022c04054842304a200640dc80e3048a08ec3968b2b162611f46448b0103722bfc63782a30556147c37182730dca02d40f94c81815206e40718c81048a2bfc39e8c8d8502214a63cc0a918b30fdc6364c1995f62c440e38b03162206e423b8afd18b22c04211801901c6322421181b91831316632680a901c632041228aff02062c141fe8253035a186c62c4c6f83722bfc15182ab17121ecc3dc847308d6274a566c6bd18d528065008ac11599306657f8c190389071e57d8423003206e40718c79160231bc3798281038e) (ReplayFast.packedGroup 6 0x28457d409d95f6027457e40a39606028c57e41a5834a2bea1aac3551605302e6058b0a81272bec0498b02835706ac57d4405877a062c19b83950809100e19b8571077a0e542014307866e0c1a182c337072a0c12458c337128e22c2598cb1116622c4a333c66716191a6634c8b0e8c8b191458746478cfa193432346498c9a1922325c67d0c9518fe31f8b0c8ccb199458646438c862c3a336c66d161918f6586863d161d198e3318b0c8163062c2f98337016104d61ca82750c9a04d2097c275072a062c0974131872a19340c58130830319f40c582ad030105fe1de82ad031605fa0c1c3bd0cfa062c0c14185877a0ab40c5867d030906b60d68afa85c30b8458042e585ca2c02171c2e3160106be0d78afa836b06d457d46b38d662c3a2dfc64d0b7d07a613a81e883cf083c0f341e384ea083c0f145bd8be616f23b5cb0b0ed62c4a3b3cb110ece2c4a103c207160108261048b0083fb2c040fe8afc97d32c345f48b1487630ec4582452796122c142938afe8a5b2bfc2968b048a672bfc5828533162914a658a8b090a522c12093cb05024e2bfa090c12115fd04965868afb024a2c121fecb0516060ff457d43ef960e2c141f78b0287ff2c2457d83ff16090fc65828b0907e22c1a095cb0502562c3208ecafb023a2c121f9cb0515f60fcc5834189877a19f41568188830f0ef4156867d0316061a203c3bd0ae2062c1ca840688130ef419b818b0ae210220d9c1b315f506c60d88afa836f06dc57d4baf96262c045d78b088cdf19bc5864129961a04a457f46bd961a2bec35e8b0e8d772c3458886bb161d19ce3398b0c82332c3408c8b0482272c340898afa823f2c3408f8afa8d8f2c2c57d86c716191b265868b110d922bea5b7cb1316de2c42400c80115fd19a63348b0c8cd719ac58646778cee2c3233ac67516191fc658887f116291ffe58a87ff15fd1fe657f8b150ff22c425cdcb1517362c4242fc85f16211fa658687e916291f8e58687e316211ff658687fd15fd1fee58687fb16291fbe58687ef1621215e42b8b10935726ac58a486390c62c42338c67116191fd65868b110fea2c523f6cb150fda2bfa3f5cb0d0fd62bfa3fbcb0d15fe1fdc5884803931a211432688029013263413a88450c9a202241dc83b161d20a65878829162120ae4158b10907f20fc5804825904a2c4242ac8551621216642c8b1090872114156867d108520de5808837161d20f6580883d161d21065878841160120e641c8b0085af0b5c5804833962220cc5804a1596222854580482d960220b458848279602209c588487190e22c42434c8691621219e4338b1090df21bc588480b931a09d4326880a8a6b15c44c683950a692eb65808b13162a2eb458843f587ea2c221fccb0915f60fe458349e39626278c58449ed96122c4c4f68b1082432bec0908b04847b14c40e884170dbe1ffc49082a505561c3c06785b7015e003413981f9047934b64ea846d139d200658a8801161934ae4e989d5126e34a6461887c9a4f06640ca8083028e0fd216fc2df04860b8c06a80ae87eb2c0c1fa8b069a4b1dd43b486e29a47021c0418b0b0eff1dfc57e4d2193aa275c4bd8ba49a3f02140cc4d1d92f623dc4ea4d1b8d7e1df44374d198d7e1dfc68bc86f10e220a45cd4d15885a072a689c77d0f022c2c0428afc987b1464292841b127630f2688c1490329343e25684a1083534362ea86db195332a4547432183f60c8425184749a1712bc0e882449a1306fc3aa82269a0f0c441878a009a0b19dc08f8113001a02542f0861e8d5f17643574d03847a2bf2680c9071212299a646c0cd19192d4e3f78b5299ff224c44a89d899fb21ec4584cfb8d8a21b443787e3167133e60db811f183606d2533ca6708250b6e16d82e10e66082a67bc7d1109d33d61be854f07c933ce0428b0b19e322ac43e4cef8eb62142676c3a507520d8c1b382e905da3252675c4930af927ee24f89fa84a7094c5804ce98a761514673c2db1601339628d851d1011338e17d844899c305c4133856105c132866508b068b2b33045a085150aa61652129cbcf0222094a666c599199a165a66fc4a116653376125824907d127f60f889fc95bf2bbc56f4aa7954e1b6a66dc437060d0b7616e8b0099b30b7c5804c0b98162bf266bc1f10e92089266ac2531601334e481870e99a31f24126828c9793104c5e48258999f236c5998a6291b7127446d4ccd8aae2cca55dc6db103e2aec5514ccb8b8a180a664c59f0cc127f636d8aa715a607b44fe8004998f17146514cc5849a09245ba4ca38d26328c34a4b9197222b7a661ccc1093e12ac5998c3b0b2933062cc85970a4230ea4dbc9b7162932fe2848cbd892615fa1f5c3eb160d27c64f880049977002400580b29973002400580b0992f2c1c2b08c96996f16545844cb5894e12cc20d45678ace2c1a659c14b032d029e053809b00190f9e1f38b0699631abc35a88cd0c9132be3ae822687db0fb45834a5d920a266a4ffc9ff14b932b60fb8cab8db628bc654caf11545280643c8a010009329e3ae860494a711141834a07940e294a652c41303ee297c5788a2e9947170c63a4ca186fa0f8a64fc545058932664a7888d063d324e2fa868c99230c7c647c413149a2bc452f423f847e091402a8c8d804e0032645c09701460032644c23f15f920c6418886898eb)) (q (ReplayFast.packedGroup 6 0x2c3c0bc8b0082e72c040b98b0e82d72c04583816b15f51fce58887f315fd246e589891b16291de6585877915f91dee589877b15f91dd657e8775162120be588882f161d176658785d9161519063208b0e8c772c3c31d8b0c8d471a8c58746a58d4a2c3a34bc697161d177658585dd161d179e2f38b0e82df2c3c583816f15f505f65878b0702fa2c020b6cb0f15f605b458041a383462bea1e9c3d3160d0d761ae8b02833f067c57d435b86b62c0a1fbcb0716060fdc57d43fb960a2c241fd8b0288032c2457d8401160516362c68b088b17162c58447e796221f9c57f4639961a18e45874835906a2c3a411cb0f10462c42131c26315fd2dc65bb8afe8cf719ec5864b6b96222bec5c58b0e967b2c545868b3d16152d365898b7116212ce65b98b1290d721ac58849ef96222eac589486d90da2c4211cc23915f908de11b8afc8eff2c2c3bf8b10845b08b457e461b8c362c2a305c60b16151db657e876d16151dbe57e876f16251da6588876915f91d965888765161527ae5858b391621184e3098b0a8f032c4c588878115f91dde589877716151dce5888773162518463088b0a8c0f181c585477196221dc4585477d96162c443be8b128f0f211410785f30f0d1e3642285f3128e083c3c64789841e21144a387888f0b21142f989470f09236646c8b0c87670ecc58249b5936a2c524d7c9af1629269e4d38b14936326c458a49a993522c524d0c9a11629235e58288d716290ebe1d78b04876f0edc582412d95fe2c340968b0482472bfc586812315f506760ce8afa853b0a7457f429985322bfa1dcc3b916090ed61da8b04822b2c1408a8afe82232c140888afa835306a457d429385262bfa08dcaff02362bea0cdc19b15f5043e57f810f15f5045e586811715fd1f9658a87e5162118363068b0a8c2f185c585461d8c3a2c2a360cb0b15f61b0458746bf96222c3c35f8b0a8c1f183c585469d8d3a2c3a35ccb0d16161ae458746c5961a2c443628b0a8d972c4458586cb15f51b465a68afa8d872c4458786c315f519f6422818b0c9a19f4368485b90b62c424b3c967162526764ce8b1490bb2174588486590ca2c424cfc99f162921864308b108b131624584496992d22c4a4f0cb1313c22c424f3cb13162a279c58849dd9622277458a49db9626276c58a49e996262c544f48b0893bf2c244ef8b1493cb2c2458a89eb1621249658489e51621248e4a38924915f26344a389228f17251c2f9820f0f150e564a3898d0ae221144f743098be6251c4574275872a0c2209bc39504ea062c326813692032c1c5b58afa88170e5419b818b0ae2102a099c275072a19340c58132916717cc45945ef8be617ba2f5c5f30cfa17aa2f8c67d0be117b633e85f30bd90ef61de867d12012d965b28b0691c70e544c6864d11c523764c6864d11b9237e4c6839511bd249e4c6892686070cdc1ca83028b7719342f985ba8d631ac45874b8d962a2e3458843e587ca2c1a155c2ab15fd2d9e5898b6716152c763268b1d161d2e965d28b1291c30e5432688e0931726344c54b1f8cfa2c7a58dcafb16362c3a5cccb1317322c425cacb07161e2e54588427184ea09c229bc98d04ea15c429b426f84ea0ab4137426d855a09d41364b7f962a2dfc5834b85960e2e1458a4b8396262c545c18b1085530aa457f42a5854a2bfa150c2a115fd0a8e1518afe854f0a9c57f438b87162c1a1c8c39507210e161c28b0487030e0458243dd87ba2c1a1d5c3ab16090e1e1c38b0486ff2c141bf8b0687130e24583438d871a2c1a1c1c38316090e3e1de8395071d0e4e1de8392973b2c345898b9d16290f861f08b0686a30d4458143d987b22c1a1ebc3d7160d0d4e1a98b0286472c1c1918b0286670cdc199434f869e2c0a197c32f160d0cd61de8334865b0cb4583432986522c0a193c32716050cae1958b0686630ef419b8330869b0d345814945928e2512106c2ad0419082e107820a83cb083c13a81e48a7309d44c683950a712df65be8b068983251c19b820f098112fe4a383370ae212fa28ecb150a3a2c1228acb050a2a2c221becb0706fa2c1228ccb150a322c224c1c983162909961328afe84d709ac58045598ab22c222c1c583161116062c08b088ac7158c58343db87b62c1a2a9c55316110f7e1ef8b0687a30f44583454f960e153c58445559612155458342d985b22c0216ac2d516010b461688b008b0b1614584456f877a15c4156856e8adb2c042b68b068acf159c58045658aca2c022b0cb010ac22c1a2afcb090abe2c022aec55d1611156e5848b010ab62c1a2abcb090aae2c022a8cb090aa22c025cfcb13173e2c42356c6ad161d1ad635a8b0e8d6f1adc5874ba996222bec5838ba9161d19e633c8b0c964b2c345878b25161516ce58685b3161516e62dc8b0c8b6f16dc58545b5961a16d458546098c122c2a30cc619161525b64b68b12848b091457e424184822bf2121c24315f9163e2c78b088b2f165c5844ba196262c1c58a8ba1162116662cc8b088b27164c58445918b222c22059c20f0be60cdc05946cf8cfa17cc326818b0d9d1b36422867d0c9a17cc36646d3908a062c33e85f30da522d619b89470be622d204dcb0b01362c0a056cb0b15f602b458141a7834e2bea0d0c1a115f5029658580a515f908d611a8afc846308c457e40ab96162bec0558afc8143) (ReplayFast.packedGroup 6 0x6841c683e6962b198432e859f18e92c4e28288d68eef1dac3bb86e29617111c38681e695ff038c07d80f710020a9a57eccb70b32153c5a0423d96162bfc57e823d16292c266958b129603349c58442df96162bf416f8b0096232bf46928b1099b7348c5884cd5962a34845894b0f961e347458a4ccf96222c4c5878d1b1615333657e8b1516162c4468c8b0e996b2c3c58a8d17162130f65898d1316212c1e58a8b13187a2c22581cb131a1e2c22190cafd16062c1c1908b00961b2bfc57e8d0b16052bee57d8b0d1a0a2c2a529cb0b19e22c0a19bc33714a532c619b8cda960b2c245828cdf16252b2657e8cb5162528a65898b0114522c22053cb0b014e2c0a4f9cb0916062c545648b008d5f2bfc58489f31601193658786af16150b6e587864d196108fe11f8afc841f083c16d8b00992f325c5804cc39606338c5824c5598aa2c02660cb07161233d45824ca199422c12599cb0916662c1265dccf3160516565848b030b2a2c12129cafb15fa094c5824cb9960a2c245808ccf1605322e5828cc11611307e5808c1f162132165838ce1160131e65828b09199a2c0246dcb091602236c5814a6396122c045318b02815f2c2c0578afc915b2c2458a88ad160131c65808b0d19f22bea4fdcafd13f62c22636cafd19162c0a62fcb051612330c57e483196222c044188b0e96a72c345a98b10908b21143268ce51609251e4a3833719f917ce19b85f3041e32ea0c5c3370be6062c65c4bf3961a2c4467d8b0a97df2bf45808afb17de2bfa156cafd055a317a4c6cb13131a2fcc5884be3931a2c245f18b1098472c4c57e8c85162909de5828b0704ee2c0a604cb0f160e308c580409f95f6027c5814bcf95f62f3c57e4b2b961a2c545818b2b162515c65898b0518122c520e3cb01038e2bfa140cafb16060a0458040a9908a15c40544bfd97fa2c02403c807162531464a38afd18a22c02635c5f318e1318657e8cd515f507ce10781f296bf2c3c5818afb16be2c1a62ccafd160e2c0c57d8c791601315e57d8b0118d62c3a627cb03160e2bec62c8b0098972bec5838c6d16012b365868b0f15f62b345804bd796260ab44c68bd715f931265898c611601071658681c51629306e57d8c1b16012ec65d88b1098072bf41568c0298872c4c5858b0518862c525eacb0115fa2f545844c3b98762c2261ccaff18722c225fac98d17ea2c42618c98d18962c425f2cbe51601307657f8b15160e30c45894c0f95f6313c5884c0d983a2bf25f6c98d16262fb45884c07931a3032600c98d18922c4a5f5cc5715fd2f2e57e8beb16212eee57d820f180e2c0225ec337041e15c425e4bab908a19344c68c0097472bf45e58afa91f723ec58748fd91fa2c1a47bc8f7161d23e647c8b069303260458a497b92f62c5214ac29515fd0a7e14f8afe852f0a5c57f41db83b62bfa0efc1df15fd07760ee8afe926f24dc589425d95fe0974580425f95fe097c580495992b22c4a4abc9571625256e4ad8b12934b269458a49a393462c52165c2cb16010b3e1678b00859b0b3458043e387c62c1a49dc93b162508161028b008a632bfc2988b14923b2c4c48e8b149243248458a491f923e2c4a291cb090a462bfa139c2ad04e5075e0eb8afc839f2bf40e78afe83a72bf40e98afe83a32bfc0e88afc83b3076457e41d583aa2bf2101c20315f92ca657e8b01128e2ca20fccafd03f22c02114c22915f907ee57e81fb1601128e58184a315f91aae3558b0e8d4f1a9c587469b8d362c3a2efc5df1615176e58585db161d17962f28b0e927324e45894b8f962a2c4c5888b8f160d25f64be8b1491ff2c3c47f8b0697172c4c5838b1117462c525bdcb7b160d25fe4bf8b148ad715ac58045698ad22c1a4b0c9611625127e584849f15f912d657e8b09096a2c0a252cb13094a2c0a253cb13094e2bf2255cafd09562c22257cafd095e2c0a259cb1309662bf225dcb13160612ec57e422f845e2bf2256cb13095a2c22250cb1309422c22115c22b15f908ce1198afc89732c4c57e84b9161125764ae8b1292c7258c58948ab961622ac58148a79616229c5894b8197022c4a454cb1311522c0a4b5c96b1625257e4af8b1292cb2594589452f962a14bc5824521960a14845844525962a14945844b8995fe2e2458a452b962a2bfc2958b08936726cc58a429b85362bfa2c3c5871611146e57f851b1609147e58a851f15fd145e57f851716112cb65898b0b162a2bfc57d8b2d1621185630a8b0a8f072c2c589878315f90d661ac8b0286970d2c58143ad875a2c12180c30116090d5e1ab8b028c3f187c5854b77981e2c4a1afc35f16050bee58182fb16090bf658282fd16050bfe17f8b0289532c0c2548b08893b2c2424e8b0296832c0c5a08b0889632c4c2588b0296e72bf45dd8afa896f2c4c58184b7161107fe0ff8afc8bc31784585420184022bf22f1c5e3161517a62f48b0e812b2c2c04a8afa81332c2c04c8afc812f2bf404b8b0281232bf40488afa84c3098457f426784ce2c02134c2691601096e57f825b16010f561ea8b068d431a8458742d385a62c02354c6a9161d0586583816115f5059e583816715f505a6587816915f5058e587816315f51a7e34f8b0e82f72c3c0bd8b0682eb2c1c0ba8b0e82bf2bec0af8b0082e32c1c0b88b0082ef2c1c0bb8b0082cb2bec0b28b0082f3)))) (q (q (ReplayFast.packedGroup 6 0x1f945884e9d8a7630ec16281d11d393ae618683469d6f3a345a98769105221ba75ac4fb167d3ace2d986e29d6325fc4db4dd99baa37644f54eaf8e061b8a756c5c700e6180a6e4c4f91b913aae1f580d707213aa617483489d4f07c440b82c69d4b3a3c7508525187512a625485250a3230ec5a085969ceb39d42544ea38f7a2122750ccb70b2e14644fd4e9f88c20a9c15584e50872106a74ec24705493a6e38886e29d3312d42cc4e979bfa2bf424e8c389d2b25f44e74e938a4a146420d4e91906a1b8a747c599196e12ac61d4e73893e39ca746c87110da208c5884e8b8e7a1d5c4374d478c3e351c6814e898bb20832743c9b712460a92742c77f10e13a0e438886d1d0320944f54e7f85d60ea273ec2a51ada26da73dccb70b2e10d429c8419098139e60dd82908953166465b84a9187539de40c8cee9ceb30e424e8e738ab2165a738c8711cdf21bc3f987e710561b8a736c225044e07bc0f681bd03760fa2565cacb0cb939ae2ce86049cd3399408f81131202399e5e781b49ccb06dc0d98161179d398e17380389cc3157472189d107d6035c27583909cbf073c13a4e5d848a2e1c68d872d0646083272dcdfd13f6153c28b8cb69cb315542a789fb083614942cc4e5790da21c472ac8251621394e40c8cf683030f9406b8180952f2bbc54b4e519baa37645884e4f904620a45888b5310e139360ba800c9c971b7c3c24e4989e214441534e47892e0d1a64ac311061a32526fec5991bfa165a722c9eb0c22208c3564e438aba0f92543cad3150d042608485ae9c83145c139425384a638e26eec8271bb938e60da8e39036d38fe04a80a11836003408881b29c7b149c09081b7036605ac60d802b00520eec70c84e9054138ee1408e2b1c73047460d4e2d9c6a2f3c0da8e2d036d38de08e800c9c6b04440b181b295532aa436d4e339212266a718c82f0d6938be1dd82a108860c1a716c11d02d20032500c65d0c4e18945004e2b836a06cc088809e9c5307bc1124e2798f227ec28a8551196d38966c5858e9c47073c1504e21962208e43f382a49c0738044fd85151c05387e48385ae855b0a845d587ad055938762938cb69c3728540bc86b49c330eec150825b0725385e49489d09c2b020c65d4bc58dee2f12709cb41064a3302708c65d0cc21894313859f0b422802707cc79160a2eba706c8830691382e2938bae9c13149c2cc4e0786fa3062702ce0116062c14701c54f196d38062cc85970aaa2cca6ffc55b0b2d37f62aa8c389bf732246018df98e7225b26fbc083031d37d66e7854f0aaa2c0c61c85989be712b461d4df18cf60a8c6f7c0370b7937b618883469bd706dc0da80cd026a001c0c44de980a606226f3c2ed0751379663586ac9a9335241e64de39bbe2dbc3f38de1904e21b26efc87110de1fcc3f38ddd905a1b8a6edcdd516de37663f38dd7904621b26eac87110de1fcc3f388290dc5374e6e78559187630e46e8c4ad0b31373e2cb8cb7094230e26e6c6f7004207326e5c4fb1b930d8c1d24b5585d22d52532ca650825371e3cc88191b4618dc2d48a05153d249e4b68c8903a6249a6e2c25f19b1370e61d893b1b8330e42c94dbf8f4e1ecc1524dbd83a232226ddc92712d936e607d81989b6f273c4eb84e7131536d637187eb04ca36ce15382a5005e079a6d8c265054d36be0de81bf122d331e66386949b5b009c09a4dab88fe0d1a6d4c1690bdd2f9e5778be693e32bbc4f84da78c421eea6d2c55f13ad368e40c88170c6e30ce36d8c33153136860a381949b3f0d9c31b4d49879e0d9c6a44d9d991207a46cdc243005232226ccc1730d65365e0f482409b2b1e044384d9390461b8a6c5c5511b15364629585989b1f166451488ad0a4a106a6c6c80f126e273a6c5c5570835362617683489b0f0a9c152802f161536164e88d83923a30ea6c0c29519b135fe66c8295170d35f63e887d5025935ee13982a89af31ebc3584445888a09d26bac54f1ae935de35a86b10f5e19226bac555083535ce2ae83ea9ae30f9c1f584e3072135be46984eb072535b63dc8272824f0454093800c99c70b8c6718ce6991b014c6464a7d94fe29f26b5cb410aaa1642655ccab03e935a61c583e49acf015423a4ca98db632a42eb4d6599820bec1d7841b0aaa0f926b1c56d07d9358600986ed1799357e44f83329abb020c0cc4d5b936e273c49c8b9a9ab312442bf4d578eb61d645bb4d558fa6214a6a9c8410d6535462488bf69a9f02241a445e98c7617a443e4d4d892a2dda6a5c8d510f935261b28d069a8f1cdc2f84d45904e2c426a1c733173535060fe8cd89a7f096c1504d3d83fa0b7a69dc59b0cc134e6094800c9a6f04e40cb4d3580d20662699c7570eb6302a698c2ab019e0a92697c25b054908f63bc823c9a570a9412f8b109a4f052c0ca4d258ffe1fb43714d238a0a15fa690c6e10e4e2c7268ec10f0236003268dc435087a0d7a68cc4af1a25345e4a289ce9a2707445c34d0f8f62210a685c7030555341612d82e099fb09cc41a87b70d6d33ee08e890099f30dfc08883ba99eb0c941af8893013e05841bf83e699e70e045294c7d9232001463e8ad499e3170c3464b158cc2167458a4b6d8b82180a5a4cb4916d9179e2f38ba899cb218c0da4ce38f6609c2670c0e30359297e5788a5f0825337e35886b30e5e31aa1c6c353013e) (q (ReplayFast.packedGroup 6 0x3b3c41f81fd19b23f1e14b8b869f8b2c8c7e1ca4505ed3f0609e8fb09f7f15ec2bf844d0a7a12245324fbd800a29327ddcb6312aa2d645448f1a9f73074420d4fb78b86319a7dac81715513ece09d8fb181ce06527d7c63d0d653eb638f89349f5731c404a80a11e5e306c0d94fa99f522d4c3b3882d10dd3ea6438886d104e2dba7d3c1f7063e293c5184e7981fa39e27d2c4e907213b867708c709f472abc3b14fa19de20d227cfc1b71f3b06cc7cdc0a112013d767ae82429f33053c12482c49f2f208c5b74f95812206d27c9c1bb00fe089a7c8c36501d60e927c7c9070fb6266a7c6c9190b622a2456d4f8b84922de27c4c7d5109d3e1e5f08a211a2a0ea27c2c1bd044d3e0e61f835e9f0312442be4f7f800e00240c44f7d979e06da7bdcc130f9a1f045534f798b721b8a7bbca2b15d53dd6419886c9ee7175c5498ae89ee314fc2a18f6f901a2bac49a4f6d8a8a33aa7b2c30d1ec93dae0b68d529ed3141c28288009ecf0224112834708b63d9618889349ec706dc0d98161013d3d862828c809ebf0bac1a44f5d9a0612ac0f44f5b8dc21e127accb5310563d5e3b4886e9eab2a1c5914f53924a39d27a8c82b1e9f20943714f4d924a395a7a5c08703313d2654e8a589e8f153c6504f45944a17444fc4f439c022bf424e8b329e83157479fcb6507d5329e0428ca69e7b017402d84749e772d0c5834d6780ae359a79cc64b10fa1ed43d78cfe805b014c0164f3791da23a45ac4f358f9e1f0c36d4f3382f6026435c85dd1dd93cc6003800b025e1af40b4809303693cbe08f811300193cb60bd832307d5245649c883b13d2275c78a86ad1876268c39484ad12d910ce5548adb14ca245417481bd091610ca795c97d0dc53a4628c8b030a4a30ec583876f1d213ca64bd8ef29e4f23ec47b887c9e4b0e8c1d080eb09f20fa2791c2c5058e092412581ef07d13c864bf8b029e3f01a40db4f1d85da2212568c16902c6003247ac8f5144a2b42748c5190a4a106c49d84b913d22c1c3bd8e9113ad2b1e0418ac69e371bd42d84f198d722f8c3564f1793d2157458385909e2b24e441d89ce9e27021c3ab8f1114d621443e687c1102e2a9a788c199032e039c079814118253c3e4f185949b6308040ff86e3187236c420d4f0d98720aac15381d11e17098420d4e41855639041514f0993da2dbc7774f07904618e46314eef90e23bbc437402d805a0032782c1b3036e05a40b18f0381420032780c75910a53bfe0d981b702c6027a77ec147032d3bee44988b09df324144424ef793da2dbc4374ef5920a264a779c8a910f93bc65548aa716b20bbc6094eef90522d4a776c6b10ccf18e4333812b97de187a08cc11902560032775c00700b6017468c8d6b84ea0d7a5f7c7790eda1b8a5f1c63b14a52c1639586e295e316cc3bc861e95df18ec5b34ae5926a2b7c5404ae38b2e2c1465b4ad782f60fac03286b495a703dc0cc4acf93921aca563c75b092e08940cb82b910a1263620a898c958b24945f14ac185322fba53fc3f51ad529ce53f8a72943729fc50d4a2b94fe28aa524ca7f1491296e53f8a5a946b29fc51a4aa995822aa255fcac1157d2ace5608ab2953b2b0454e4a9395822a4a544cac1151128665608a18941f2b045074a33958228ca54dcad315352a465698a90948b2b4c5224a0d95a6283252bcad314ad293e5698a4e944b2b9451249f595ca27d20c3cae5030d27e657289f895572b945714a8595ca2a12521cae514852a8e5788aa288272bc4209400595e20012552caf115ad2a0e5788a8294832bc45204a6195de2982546caef1519292e5778a4a90f32b3c43c4aa3958e21e2530cac510f11b6e55586da93eb2a9436d441395461b6a0c3ca61082500164fa8004830b061c00581849d3b3a742af4e5993b63352583c9db160d2e764ed8b9c931b1b844c64d5b93b6356a5f1c41517c536d620b8db49717276c5c54c1d93b63072584c9db16112fd63708bf498631b84618438d83560e326b2c3ef1ac92e3e4ed8b8e9743276c5d04b8393b62e0a5f7c29517dd2cc639e8b309c8b39647504e3f8d7e391271ece3f1c71384e1ff8e3c9b470fbc7094d8f8f32368a670c9e91b1d2c4e07d8ce095f7142458946718ce22bea6b5c4191ad533d61fb8cf4993f051c64f4a138eb6284a607c75b181d2e8e24a8ba296d3151c5b44b93884e2e4a774c49312a93af64f28ebc9d6f1aec75b4dd98d7e3762752c9df1d4912a64ef84a89d2f0fd474b4afd87ea2bf271dc3fd1c7538ae1fe8e2a9c070fc47014e0587e23812700c3f11c0137d61fc8df49ba727b46fa4d6193c6374a10cc2191ac116561fd8594975b279c5d64ccd93ca3332190c567064132e61fd8cb89dcf048c5664c0982fa3022660c3f119812d364f08b4c973f1d9c5cf4b8d93ba2e3267cc3f319f13b9608781c6973327845cc4d15803e34520f9c73903e53b8e2ad8c189dc331840898bce9dbf0a8c33d825f163d3b4e24f85571da53b76767825d1a8320fc6a04edb8f62262a76cccb70b3215444fd4da5901e369276bc177001934e60bc800c822f045c69c4ed583a61b8a769c1fb08e93b462768517054d3b3e3fe87eb0dc53b360e782a29d9707ec1714ec985560a9c0e7825b00193b1e0b9800c9d8b089c0dc82aa9d8732343584ec18c7a1ac275fc7a70dc53af67468cb51d77) (ReplayFast.packedGroup 6 0x21c23b3c76710de1cc43998c8917da111c4b65189962221ba5f9cbf30ee221c28c3c0eb04920a325f9cddd17e546162ec8b24a307377c43687711bb9460602d800ca2ff097c4f54e4f9c9e21b28beccd1052245cc4cd4f57905a3d5a8bdd17b05f13b1e0bc8ec687a333641e882dca2f728cc52350d78ada435a8bcc55f21ad45de0d781cf15a145d61a3834906220bb45ac51738df210c463b517180422f328b7c1bb182545b648e9016a2d720448b4c7c31095459e2a0830d079d45964a9892913ad458e27f8b22a2c325fc4fd514f83f63a4a892c97f2249450e41f9143229d31ce4b78c72a2bf20d431c89d707a21aca8aed01713ad456e40a8811229945665648c88a2af1384890515584ba2c0a8a9c365078d45460738a04a29f446c0d7514d8e962aa28a5c485229314f4532514783f233628a2c9071631450e0fe912aa2771ebc89d5141983644fe05581aea27b03945028f35109e214c408874d0db544ee3da89cea04f14b480b4bfd83fa2ff466c8beb204e405a89ccb0d226f405c66c513593162762899c9d50e622742898c30d068544be12e8ac8a25b055c7bcc30f079d3b7e60d81cf05463b7c12f8f78a257067c8898c1aa2530bb41a1512789e62992892c9fb0b25448e0e885230555448612e82a6a23f170434a511d80de050c0cb4fcb907a05b456481fd1f963fb288dc1fd179e446612d82dc9e070254781511781ee3b3a88ac17b0019444e0e78d02a22307e41518c890556137c564510f97d60a82886c1751d81442e0348acca21303dc0ca5107983607e416e5105840e0b8a881c5db10f93c764828f1ca2030e641e550ff86920d1c18790489a7b1db469e50fd92361b8a87dc5c30e8e180a87cc24b0a8e0b1287bc93913ad3a067408bf310562d4a87ac5c50d2943ce5a68b53105643c63b3886ea1df01ec5a750ed9cae21b4438882b0f1543ae48289949d032fcc7408870a1d30ba42468348a1cf050c872c13d182543861038066a03307e40bb901921c1438e39f9054a1c307e40bb90c519ce1b8c149877b047d437e5ae83eca1bb1d5c42850db8ef61b8a86cc1f9170d3c8e16381ed1e45435e41f89d69d73120475c50d589da09c22e5cbe10b9627c2869c5c10d59434623b8b03219f08940f586aea19b1e8465550cb84ba0a92864c77b0ede3b64371825f05b9431e41f86e2a18b20e412f8dc500b60b82479c8f306221a4c1e580c90c693b0e30a8ec2a187340c606820ca18320e46e250bf85c6339c41c829317de340a85ec0cd030542ee4948952a173141c65e50b7920e1d444aa50b5992e339a853d0a714c942ce0f582bea16307e468150af83f2416e35982dd05c618e482d50ad80f6304a855cd19202d42a61b383a48df7241c37d50a786ca2d3a852ca411499428e66e8286a143018c681509f83a6340c16782a2a13b2264199509b8efe16cc8425095a12a20c284cc7f71622426412f817102ee003408b8ecca1331fdc42d8b1104be0b7411681f9212f045c15150958c722c426f0cde11621424e50a886ca1230aac15184df0a69423e2e38c12a11b105429a508b90d2421441681d321122bc4681889703f217c2844c099015e421e08b81c6a10b37744345083883214d2840c5b30cca1ab46c9c8291b253d76399872f1eba16d430f507f97e620b44138b5313d621c283ecd37183141ee8239079902a41ce7ef906920e541c683b907100da01e4502507781ce04fc0ca5075816a2812839d04710221b6a838c199032e039c079906f828a2812744c73d0c3e340c6068e88a0db05f46a9506b8272051c6a950698e9a214a55ec82113ea2af2833c4690665419660c805d07c9418e0bd8e4ca0c3148c25581d10891417e16381eb0485417616e82e320b713941385059952a175282bc1fd048541564068fdea0a70d241a3905185da341a827c39f06760f1a826cbe71442072a825c74d154d412617582e907d107064fa81c113f1411e42788510e823f7a822c1f90669410e41e864ca08314f42bd503f992e09da816d02d055540f60788b4ea07724744ab8b7d170940e608b8ec8a06f121440650358b8a171c5ac82ed06920d14227831ea0670bb41a25031993a32b27c2c48b1f0940be51e8a9ea05b3124767502b992e05c460c50298e961b6a813c1d105414096636800d039e0912811c25b01c140867678ec8a03f206434a8ff30bf2212a80ec47d203715042be5019907e0b8a80bc5650ad6106a80ac2fb06bd404e05e8c7f98fe042a7d6c9531f5a180a7decfbd063d40465248a8a9fcf149c70e8fe70b1d403e591900d88fa402e2a1857ca01315fc2bd848908fa401e29f8b22a00b15045335003839e2e1a800c4cd07493ffe1538b890ad607ec66c4ffd8f9a2aa47df4ffb848a2e1c396820c9ff330fc1f54ff592123fd27bdc5c30b8e3dea7fbc13903213fd624689549fe71a541e585c306ca2cda7f8c36713fd3fbe1388ce69fdb07f441e82e29fd707e40064ed9906e20f43714ea19d423b642ab8e929fd307a400381829fcf11dc2c48b41044e09740dc82a09fcb1c1c4574fe38a72163a7f0c25b18d93f7e3e687c10db53f7638187849fa73f4c5c34fdb86ce0f2a7ecc87f1e353f5e5438aa6873b0d241ce857e9fab3efc0ca813d169d3f4e14982dc9fa30c8c0bb83ea9f9f097420d4fcd85c63f2e27282dc9f93))) (q (q (ReplayFast.packedGroup 6 0x494e0e9877b0489494639e874b0486091436d81d1039e281440680b50986493e00681ff0835493626980c507d1492e0908533054d49262a2815905892f665ec82a316e235b43d989d2a48f1dbc1218245248708041019234a47f205c39f884aa477337491d923f2482490c2b9828aa487337414584f514ca490c5a7524590262aa2921c289016e0b1415f8813102e32aa920c74b10a548fe91d923d90a6213c389874b102631da91dc7c30f9e48f429f923aa47b1f0c3e7857b09ea48ee5328aa9102e1cfc428523989ea48de29f857aa46b07440e792338836003426180b507d148c65e7815f024648c480b81d1038e3b3c41f911aa463096c1708ce7107e08a476781c6a4571e4437786daa4531b244ee8e81244f43b45a65105907e44127a4c8bf0c6e3d241bd52219a5e08fa14cc0e317120a7491082991a6a303290fc80f058d0a662788b890a3e0a6414e852b0a66488490f80e3244e11ac0fd84730e7a13c49148c9b24561b8c5f7877b245f06640ca900900de01ec916c13b182548ae4be883513b2320447f522996222774412897d13a5489e0718d35170d48966a282dca447038c0cc521f81c611dc2318465094611848fa921f244603441c888cf08160faa911c40b07c548865c4852b053a13c40878d1d179e07fc5ed8b86a43f33a42bb521d8a8a15da90bc9d1226625128f7c8350d3a20ec76786e30b7219ea8e2c3811de53cee46c887c935b04e43c4c0f903290f462ae83f50b210e2e1c589ad071614ac7498519238a0f443c489fb03f6090c90d88db80d22b4a3c4c38b0a5647143c491ef07e91e261c5852b1d2647143c480f711b53c5e78b88f91e75236e3c48d5d11b51e262ad816b2436118c23283eb07c6339c4678fa487a30e2c74983d10f12485a900d1dd16ed1e2636f86e10ab620e44be89d312761e249008ea4a42f0e2c2958e93238a485c23281fb2436477446d521b8ab60fe42cb521991aa294a90bc38b0a5614642ad921705c633640b88270a42f0f4439e9215901e21421e8c83307a1484e48d896c87a347141c58e9313ca236c295855b07a211940fd859723df47741fc503594a240d21e8c38b1d26279446d852b0a32156c1718cd902e209c43f283d110d5236e1fa88da87a30e2c29591c502d603dc09c8cdb03250e2e8f788330716470c1fc91c507a203dc2ad843ba3ea0b8a1c5d1c307f247141e880f723de156c4f2859307ea0e2c232843b000e0024419920d0982082c20b86e104e248468fa82e0a41b07f41198673973621aa21dd1ef106647bc2ad89e50b2611941e891c307ea0e2c1fc91c50876002c64289fb0106082c396886b1b721fd221dc465001a05dc0fc820705c213045cd8417087609c43dc89b687a347bc2ad89e50b260e2c8e183f907ea47143fc920d07a2096c90982ab24221194167886b10da1cb410591a10ce548468f787f90ab6470c1fa838b13ca164c90683d104b648448f787f90ab6470c1fa83f9071627942c9920d24260aac1e8825f025220cc171886b10da05f436789eaa4270f4412f825b087213042338465242207746ee86e305c60f5486b5211801a05dc907c83305c50f463fc82a508721304232883307a148362ad89fb241709741529207839e08ac76b8ce6a40b05c400651efa38a470c1fa83f9071647bc2ad89df240a1ef490352098bb622c2903c59313f611dc4bf89b712062d944e88929129d48168e291c307ea0fe41c591ef0ab6277c2c989fb12fe4804901c80f109d48064ea8c5107aa0b8a8ffc4ed18a147f60dc91fb982a09128fcc0cf005e00328fbc069048547d609c8194a3e73fdc17151f1860a11228f7c083092e357407b875b01c603ec4008ec4a3db05f4171493d8f9e24f28f5cd87136d47a650a82e0a3cf1b3c4c0ca1510d50e2e1c5855b13d247848e183f907ea47144c091e7160613b457f8d5c994b116c0258ca4992308945db845b009632428f3c55b23cb27a42c951e381ee347a8f0c4b90b25477e5b2893713a147465a189d09303156c8e291c307f20fd404389e9033236e407b88010b2625944db438b93d2470c1fc83f5238a156c5b385931606128425c838b130213bc8e88d5ca3bb03dc6ae51db91920fb28ecc7310e720b8a863c839218d40ae20c8417001605c41c4902b1abe0f8a50fc195033200f40ae807713f2287a8ebc97f18a9078649081e108911836359860d0d6d47560358077169d474e1f18d5f1dc5474607180f701f60974400841b08720aaa8e7c1b9044d3e9606d8fa4a39b0c1c1dd51c38ab6470a8e5c0f917d147264078cee85cb09c417251c7864a0fc41af88931b4547161f8855b0a52470e4ef8cb6a383020c0cb51bf93ca32da8decb0313d216428ddc1ef03da32428dcc47712a546de3d486489f8f31b47e350e5a23a03e427a90e5033146d688e80fb1b7213cc872c19500f6439459151b3810e18128d8c52719b2451c1159190a35f1bf43c251ad8a7630628d5c07907d146a60fe9112a34f1d345a54ed782e23b5a8d2c13905c144660b99118a34712542be50bd819a42f48d0c00702612f5661c829f17a9467e03c8192a33b01b45a75197a32e29928cdcbef0c221ea435651999d7243fa8cbca890b5d117e186845ea32b0cec1e551938dfa1e228c8c1270541463e1b38878a31b30e42c7518b89220d227cbc86d1f2e) (ReplayFast.packedGroup 6 0x1204246892501121dd41168b110f02021c290927b03f6486c0408075214e02246a28b1124fa21b479287e6a4fb429c42f8f2504be30e4152527b810e148403a808121da1b0c937d04f07f215742cb4e4587f23912876d0ed0fca1f9c2889233810e01d404083a90742038c85383f91e3d14861ff85990a4249e212ac089010e093c19f806908ee091412a81cf03aa075c919927907fe3afc3648103075213c49374ebf90e23afc43752798b32165c26d846b083548ce12789248b0b2ccc2c742558112021c127806908ee091419f8075010209540fe81f91836003405a8b4f246610740e881d9087e3774371826905c249e44f68585090206b453280e3022213e41d452798b3221ac1ff8b9b16a61444137523383f200340fd8d8b0836099c672c83305c109560448087049e01a423b8245067e0954672841d083e12344f6923310e221bc3848ebf8e663afa919c9ed0d9230ec2c9859707fe0ea408181d3187214ac2398dba84ab0224043824f00d211dc122833d067e112c226848113da48cc20d926f0a2e136c0f485970e120fe45b5815904a949be61d8592a46727b40e881d9087e111c2cc859312da49bc1ff8739139a1444371886b04de1f8a672c089010e093c0348477048a0cf419f8075010248cc20a81d103b210fc67286e30e66249443785990d860fe41ff904f82b2429c47783ca99cb021c03a808100d21b84106805b24e61f943f187a719ca21bc2cc85930d860fe41ff853b02b2429c2888103209d339667283f907fe490e8538f24a4670224043824f00d211dc122833f00ea020491981d324861b8c93bc7e724e72094936c92510d548ce23b824503d21c244928c3b1e9a165c2c986c907fe0dbe278826f82060ea2127c33d010e01d4040808900d211dc23c8493090a093c3c08243048a06e41b7826f03ae1c240ec870d246649b42848b4d0d921f74923525d81c606ba919c1fb03f248ca91ac00d04da07e2137c08900d21e0412281b9010e090c03a808124ba105c22381d524de48d4939826f24eb07f437152738a121eb43d988690d921f7492381f904d20032938c96d0e721b8c3d687b310d549be3c0926d93ce49ae4b69267912a22ca91ad2350a121e043ee9247133237740fc8c1b001a0b8405a853b169e299426a89e10ada21bc1e488ef0d85497604480690f0209140dc8087048601d4040923524ba1b0c933926b0fba1424923526b99ba1e049358b4f247348e4532526b83d603b40a7926b101e0b02935c9e710d61ef414452678f0237740fe81fb0836130c5328b4f01da189c932867393ce19ca932c7dd0cb9497691a87811a861f7428492471bba493e4f0886ea48f33741454d438f02279c6ca8d4310dd48d63649234a10b42140fe8b52a46b27847ac8b4c9be3279c3fa8d9486df02240438477049e01a42498781048609140e881cf010201d423c8485248e494c371924d246a0cfc6f8836ea49b098c132924e9be307ac0718d1d024207fc20d84c307520e8c5328573249a2d3c06082be86df1e046f887e706de0a9a6f8c7e70d9221a43d78df086df1e041b7924b17d611cc4f08dbaa4a32094435436f89e20ea41d080ef06c2429c5a7890114ca130c20d846b08de0fb413ec8931165093e242849308f20cfc0438075010202240348477049e09f492392530dc6097c1b79251170e07ec0fc8d1d05420a8c2788b8917d61ef41d483a1133203bc92e525180d202240408075248e494c371825f010e07440e792351836090c67390c9192e1b340d781b5080604821b7c47700d20224040807508f2121413e8493248e494c371878f24a2093c12f80871d9e048c77382a3039e0dba92ec4d507d148d60fd81f92469490641c8acda02e0b821b7c25f10a6498c1b787cd24750dbe3c78aa7182602d40069215220d09f6127848508f20cf419f808700ea0204044806924821f4c3e787c304fa49740929261159a23bc9318f35140a20341b7815107954976282925d24ce4994934ca650476072c14352658a0a4992933c50501d62d3c5329265899a15ea92ed25d01c603ac5668c13154e498e39f925f902a214292ec505073d09f63e187d304fa09ec926839f024a498456688ef07920f2c26780bf17914906040807508f21214920924d048e093c19e833f010e0224034847724be497427a857314ca2d3c05a9263023a00349019106a4c7020403a8b4f017e021c03483c724c30fcc625525da4ba47f68fe8290a4bb02e492e525fa49a14141cf80eb24bb2d3c53284cf0af54906242807524821414146828b01d608644295241849e121423c808700ea0204044806908ee497427a8a6504762d3c8ad80b52482038c08e8289001a06e486c5241959a03b414492410395497623b91fd051538de0888e36a4b707e4165800d023a06b28adc84f22b6214a92cc16b1896339c088811d1fd5495e5c382430e061dbc3715255854207ec5f5523b84be20e47ffcfff1a3a046c88350a786c6429a127d25508ee01a4044808100ea11e42428087092648ec92392530dc61e3c92887bd0f1e214440788171032434c3e58cab15521b6c5328a050a7e093c2bd82bf09e604e40a6812107e606b2869c1230c721af433d859b0bfa3c9c869525588ee01a4044808100ea11e424984852476491c92986e30f1e4952928c73f24a1495691f925110a5)) (q (ReplayFast.packedGroup 6 0xf0435e928b13d20e2c3ab86d087830fe43e981030cc20ea42fd84f10a221b448e1415b84aa0224043824f00d2056c1fc8e691e3e06d40b7816b120220641b7811a82b709540448087049e056c1ff8e2d04a63c7c40c812502420dbe3e9884e82b7041c12a8089010e093c19e833f00ea0204034847713be278c240848d214e48cc9488f2509e2048c0d78139079623bc56881cf048a2e1c155872d235d041e12a810702b61f543de8f7b1422021c127847706de49bc1ff83f901120cfc03a808100d20f042c98c3b229e19ac48e89c7136d0f06749844b204248f20adcf7b1422041c043824f08ee0dbc93783ff07f2022419f8075010201a48a7815b11ca19ac2c984f11d220ea41d089992502038c1e183c1214e25bc62b8451243e2752335c3ff0b0230ec2ac928d035e038c9428c3b123a19ac4db866d159d19ae0e2866b12294a360b68ad102d207547fd415b9422041c043824f08ee0dbc93783ff07f20954044833d067e01d40408069251a0d941b1815aa47b3c9c748415b800a28745a7929314ca11341e7813902b606bc071884f247a0acc14452938846107c949813902da0f3c42782b505154a4e0d780e305214a361e483cb0a7604e42c981af09e2038c1cf514f820e021c127847706de49bc1ff83f9067e01d4040848120431234921501f8b26453c1714f7b820e021c127847706de49bc1ff83f904aa0cf419f807501021f4c0818f7b074619841b2859f169e3cda7bdc10307460ea4330836506ce142c2cf85f7169e429c7bd8b589423041c043824f08ee0dbc93783ff07f2095419e833f00ea02044778a110fa6040c137850b0746384485385c51ef7114c4484a11942214ec127808708ee0dbc93783f911de0cf47bd8139079d3dee127847706de49bc508853b010e0fe40408075067e09541ff81072516022419e8069035e047c7978f7b170e090c38181e9083a038c47783a3251a429a7bdc1eb03f239f640c8dfd82b20b1a508c08100ea0cfc12a8087049e11dc1b7926f07fe041c945808900d2164c2788e9304de28440d790ed03fe3cba508c139010201d419f8255010e093c23b836f24de0ffc083928b0b263a4c127808708ee0dbc93783f911de041c1ff8255067a01d404083cf07960d941b1901f169e29ec225854a820f021c127847706de49bc1ff83f904aa022419e833f00ea02040348dfd024606bc09c8e7d11de0f3c1e5853b089a0d94853859313e2109450881069cfb048c773816315a205a40e78245170e3fec396841908e611ac7678bd91c8137f6043824f08ee0dbc93783ff07f20954044833d067e01d404080692042164c73e8dfd0fa24a04948844b08a64a4c07183a30cc20d941b3859f0bee2d3c5ac8f37112139f629d88ef079e04e40ac81af1b1634740fc8d129bfb093c23b8089010e0dbc93783ff07f240842c9825500d237f46898c3a9bfb11ac6fe819b021e34740fc8063040234947bd8245054a1394139841b1cfa1b7c3c2891c9ef7074c37188e10c82230c3584dfd835e315c02d8ad117f3073c7fd436f810e093c23b836f17f20fe46fe4bf986de11dc043824f01123dec2908255067a0cfc03a808100d22fe435e90210b26166423581a925264a5461d52978c42038294ac1d1224609143968d24a527408412a8089049e11dc156c55f187607441569122a523429c1d083a309f603bc1f45281884a107c4cd502184aa093c19f8075010230e4225928097f3148436688ef024640842c984f107520e841b28bf8a04314ec23583cf187205640fe81f920413fce29588010b260a9c891846b09ca106a722c593224630ea1b7c477010e093c0448f7b0a42095419e833f00ea02041b786bd2516391423b85211fe607ec749928f8abe164a7f9c8ef103205647f9884ea51b11dc225844d1d260f3c2c981590abd4a2e3ea851107520e844cc80eb117a13545a78af714b20dec477897910221e7c42485f90d190dbe23b8087049e3dec290833f02060dbc942c51107510dbe23b8087049e02247bd8521020609543e9833f250a0dbc0fd8e930b2649f4662c5fb0cc10dbe23b8087049e0224290810304aa1f4c19f807501020dbc2cc83f907520e8c2858365198a1984944c59d17994a1623b852102064a1427883a8a50b1cfc23b927d0b253dee12a8089010e093c0348477170e090c39e8f7b250a164a662c289198a1982943c2890cc248fc6625285a4fa4a0e0e88c3aa4fb1b442af4f7b810e11dc0348089049e095493e81a304861cf45c38581087e3dec61c841b09be1b446734f7b80d211dc0448087049e49f42c081a307fe0fe422584190112021c127847700d2090c39e8b870e06095419f807501023dec94086bc9ef723bc21f8f7b03d21b440048ce29ef713c4295829519ce0e8440c815906ca1a547bd8848a50313c41d483a10206429c295842524ff1f444cd410789e214ac1d4899b0fa2041a93ecb870b32165c21f8c3aa4f71f44424526f8112021c2cb859900d23c7c0da90ed24f211ac16a805b087e3fea876cb8704861c0c21f802f03d20a7212ac089049e0cf419f806908ee09541218781090212340448087124a43b41ff8c5ea1db02240348087170e090c4928b1100ea020487686c324de486c2af90a71e4a4302876c089124a2c443c0870321d90956044824f067a0cfc23b82550f02) (ReplayFast.packedGroup 6 0x359498d83bb1e760dfc8e34d6587f612d42c7803b263e1b146b2531f80de3bf26b2c77f1816090c235820d0e661cdc43486750c3d32ee13c92f701f203c407b80e513f22d3c52a8be909fa4c5c65d8d65263d4c6e1f884b505f635d42c74d65828e152445c845b057d32ee07280f1169e03e407b8be9262e09e40f79321197522e61e383cf11720de265dc0e301f203dc2788cbb07e20eec79d931b064a2d946b2531b81ee03e407280f1169e2fa498b81ef04fe4c8a65dc0f901ee4bdc07280f1169e09fc5f4931711b24c6c0f78cbb264711fc041821c997732ec779848304394c860a38549057d4c6e1b0931f028e152498d83cca63f2494701531d929e220417c51c798da471a98dc8ef2633249475b531789fa143c532531589ea1404532531391b23bca988c8931e754c3e1f783eb261b0c9479d530b858a115c160530991563cea97bd2f71f124bea790cf210b254c1e242857ea60b2144427873f1e694c0e0a092fca603147420d52ff8292051c47f52fd80da065a97dc0f7239509ee425827b05814be645f8378a5ef20647938817102603e407880f701ca199497b874b154e48b4609806f032d4bde97b8852821b223c027810ca5ef03e407b9102a5eb1adc33186b4a5e72a9c5548a8718262ba42d885cd10fe2c62978c50917d1440e3ea8be8964b0fc47a046659032203c97786390c7a18ec9788bef015e294c33291030d721ad430f817b16494bc640c880f25de4bc478c8ac715dd4bc640c9184a5df1ae435691858bb63cea332c63b16ce482431e80af0c722fbc31d86b90d6a2bc40bf86e3040221f449f873a82571ae446c887d0bb61ab431c866502553dee35c822d1ef61b8c2ec8201230a187a7bdc6e10c72083403186ac9d3b157c2ae88ef1032157461d841d0abe14ec428884f079e1d043de830d061e3a747bd8f34a5db15741f88cb6a5d71bdc0108c76a5d320cc43552e7913222ca972cef312f62e727dbc5c51f6d4b8e38d888918cd4b8640c88fea4eb0b84171825f24e94b7e3a08848a5bb3b6435986b50c824b6e2ec86e2989b25e462692c09aef002c2ee8d76a5b3176c19952d78fa219820adc0ab02b54b5668e81b2a5a705cc682525584524952968c8230fce21a2967ca1510dd1a9e35386ab259d449e27f9126a59f0b7423582e0a59b0b74170846b04154b2e00380a11a3a315a964caa7150e16ba963c2cb05414b160f68071061e054c02852c395522bda960cf911b92096254bc5af0c6e2a5c54052bfa57e21a43f386e2a57f1fcc434502fa05e18da95ec7e72577097c15152b984b216bc5428a38a56f1ed489d8d2d128935e66bc86b4a56b1f4c3de854f05554ace11282b9032d4ac61878342a55f14142bd52ad890a14042bc514da29a2992955c0071a3a3b32954c195032e03a40368c12a54f073c0048007179e34747fd82ab054210643d68272a54b34740d752a3954a2b82950cccb1f59327603a8c9c865b0cb460c837d083545de05585dd0bb2430c68e9176a53f2b440d7529d89fe299294dc24b15524a6657b8978a5272d545a88916a52329948248b4f02020ea2945c50314c94a160748b4ea50701e407a8198a4fb24244aa527981063bf2714c47f1c5149be9418592985b03142698c2ca47b0bb41d1522d828248b27d1c4131f4548ce146828908522f3290fca5706f546062d08604832301bc0c8514f888607a2810c38509dd28ae000800314553d260648f489ef728d40fa880d04960afa792c6230cb928ae5158a0504920a34144850b03950cfe125833e855f0a24157821e9e3f09345544e91870230626fcc0731cd91236123848c9b4f06dc0da8bf9848a090c066802f23012b3e0da81b3012a3472508cf051a3a02540b481b48cd706cc0878e668a9f1f443e9852a891b25bc6d343c189721664644824500aa49e4235820d088237e219fc4f905190cf625c859684ab05646a4424f975646ba0adc16d0369041e083824f067a0cfc04380750102056c1e0825507fe277c4f18481091a4a4485386bd074223bc82784fb0792152c0c38a7684ab041c12789e307820cf456780690112021c127854f035a04e412a810707960f3c22684771422056c03a80810eae1234853866a959f11dc0348089010e0cf41278255020e0f042a781ad1422056c19f8075010223bc4ef89e30d7a12043ab848d252219aa508c1390a760f3c4778c3b0ab24a32335c58f0a2a14a42938b330faa1b44424815f03f6203c5c3824319b2278c3818f5b04e1153e0ad82550112021c127833f00ea01a423b80e30a9e19ac0928121023a04443e9800d14221cf4121824503f206e49434a11a4fa163a335c0e30782041c127833f00ea02044f18481091a429c1d1454f81c613c41d483c38cd62cca1e0c15b020e09540448087049e0cfc03a808100d211dc1fc83c1078649842ad811124b2163c92d90ec878711dc0348089010e093c0408075067e0954083815b07820f0c1fc854f0b1e14a459987d50cd606b40b789159032213a335c11d022243b40ff800c8a9f093c2ae43c387f2149c090858f035a312c2aa890102ce2fe21e0c3f900d211dc1e083c30d9a05bc0d680e31a3a0e8c1d4836109e2163c2aa854f0836344c03088ff07cd0f0e1fc81230d7a06b4625890102c220640e78245170e1cf43968ea31c821b7c3c28d608783))))) (q (q (q (ReplayFast.packedGroup 6 0x5066257817d142a50640ea822d0886111c00682e3136e0c8c432835f07a61acaa0cc4af02fa2e1c0fc941791fe31ac35b4d2b942a1fe4a089415161a14c46955415992e0b8c17081fb1f9d504e85680f3182542b60ca8199007a42b2a08c1d103a6325c76c9274a81f05040cb803f058d503603c8b4ea8073c6435985dd022e500aa05c7930f420a22a04c8c311b918ce609863313fd501e0ca819900ee48b2a02c9e30b2d4ffe9ff89d0a8071ae40ba86a128034cd400653ff8aba390c1f580d711a60e429fec3f509514fee1d183a5084e0bda9b5c6e1106a4daa9fcc7d317d14fde1bd8a5b10f14fd6428884f0e9a1f0c5534c6592fa27544e887b3126e24ec20d8c6509dd4fce50293049e2f157478b50db8ede436a6c1c5931b0626da9f8c20d27df018c02d86b697af1e045cd870917ad4fb635f886e876f36841db53eba0d242ce25a87bd0f9e1f3429589df0b2614ec61d81d11a620a9463682472166344a9f4c741102e21429f3c7c127cb204c42753e38e7a34cc12193d986be0184700c89906690ede9ec8f0f076e302c9ec8e010eae4f8c2938b350a514f8e25a83f527c50ede9ec84b507ea0edc9f1c55d0b1d4f8646b8a52876f0fd45998c3f076e0d7a9a0c32506114c6e1fa84b506be0bec98d8d7526820c22700c4b527b224947004e5d882a10fc72e53d987ea12d42ae84a90b1e165c2788925075234d417393d906be1f5461f83231ff64f7e0dc8290a7bb34cc42853db87ea155461f858f07c613c45ae53d987ea163c8c684f1187e0ea4173835ea7af1fdc35d93d70e7a2c4430286390b3619ea9ebd1231aea4b444348d9303a6390415180db02ea0f8a9eac27305414f4e1f88527096a4c6c2c78d75115f22bc8304cb187e2149c89182ab1aea073c2c784b513f632c499253d18b26154c61d827303a208fc1504dc1a4ee249412281d103a6073c9b48c3b1b8139c64928e70a79f12d412281cf279d467e07a919ea79f0fd425a8b0d1aea4f2c8c682751f0520a635f88290bb23bec4a38b1ca79b16fc30f426184c20a829e5c52707e2163a9cdc6bf27354f2635f92d0a71f038c07d938ea78f1f9c3f986e2a78b196c32e86ef0b5d4f0e17585a100494f0637a85aea77f1bb414453bd89e233b29ddc7d9037e0a229dccaa90fb2167433053b78b3e196a9dac7530c094ece24384ff0ae939ae3a98e6aa763223c30053af969e29629d6cb79002628229d5c7dd13314ea63ee8290a74f142c1d453a58f7e299a9d1c5dd0bb24e529d0c243048a074c0e786e3040200329cfc4b5204a090c12282011da94e7646188dea737364c434539993ca37629cbc51107494e5696893939daa430a9c8c1d304894e3e29382a6a71b020c5bb538b837e06f4533538991aa2d9a9c3c41503b2300a9c2c0e301f64e0e29982aaa70313c4640537f81c606529bec40516ed4dee3fc8d951bb21aec41188290dc6074c2dd8c22a6f300743025377912e17c2647cc8f06394dd608b82a688b7113c22d821ca6e7051c0ca80111df94dc61e680bb03294dbe27480db04e54da60f386e316224da29b6c495010a32ba9b5c94513b14da61018242a6cf24a44ec535d8f6e09ca9abc0db1ad93ef62e385c51f794bde5cc8f4f13a54b965b292e486530ca407c92f701ee4d749ab536592764c029b1c37d07c94d769ae93618d764d7e4f090f2a6bb4ca4989535b8a7623e41f2535990f622ca9abc32901f203dc9905355890e15fa9a6c9830dc50ca607c832901e203dc072934c941327c4504808ea6a32df41f2534da69a4d442499308a6a707b410e5351a5e215fa9a7c53f0a862c8a9a6cbe90a124d340378c1320114d362849009245a065a9a5cb7d16ca09dc1f7906507020df443e841b1282128c79e53498a8a2ed2847d08f0c010ca697b892506514d1e483899aa68b07b410f534383da0b023e4c483091e2992194c0f901ee2fa43e483291e853c6e4838fd71e354d061d6889307c9280e40e8a02a67f01ac6094d6594ae2c8a194c0f901ee4bdc5f487c9261224940a383fb1aca2ccc24e83b71e760ca41af933d80d2065a6b2c1471ac94cde49d89d313ae3a664658b429acb0fec74c8cbb810a065a3e4c0f919764bdc07880f701ca359499b87c926794cd62da867a8f93125c041892517720d1c417830b0f920fc42ae88ff172a390c4eb8cc1070224a44c5894f0f1e241448493348f93125c0418cd717720d1c08683491a124b141888d071de224143e4899aa67b249499e5337a5ee249407c8d65266e125c99eceb702922a84740c6c51d014cee31c867aa66f32ec99b87c912e2266299bccbb1aca3e3c43b9337081a24247fa894f0e2e4ce65548ae912694cde07c887525ee24946b280f101ee4cdc3888b53266a3d3475b93290d894cde65d8d651f1e21d407880f701ca2aa45538a4718260be40368348a66b020c24b93350692291417c5335892e342499a50818d8a187c77d9080a66b335c55353338b6a029430f533185f2292443c532f8c02180c37485b0a65b0c04006532b8efa1b144f684b910e22d4c3f187669acb4bdc07b80f91ac94ca60a48aa0a64f020c5dc4d65a6423594550532587e20df41dd532396ca275a990c8d916cd35964f681471c0932ee65d80e301f203dc97b8d6500d62e5a981cf270bb63c628e3cf271e313596278930307f6) (q (ReplayFast.packedGroup 6 0x240078f7f02fe1af435686210b7a0bb49a287cf037e35ec5028b4f10f23cdc1b388c09af703ac12482888b7b0224a0c41859002061400481db025235ea0c2c1390309136609c841d283a13640ed81858b7a508c4008185163e048c6c881a30cf5509647783cca8472a8456844d9827202240f1800f09b1507609c841d011211241828009001e00c4139941d09b22002a0ec4d905513a9e5b389db226e21f4449939112fa436c0448b6f267625ac39e81c50f0e2fa4381941d13ae157c2ae8c3b083a112417383050012003c018827328320aa226cce291e463a9c4098aa914ca0d8c27c824b09b150764e48592a83338a41a2830f24854e464e789b726831c9c0e2533b92fe154c4e851d1a26e276c595896d16064d644bf855323a144de49b8d4a9e3f24e44ed8f1f16561d649ac857d0a762d0c872d21513ad3c7e2488b2a987b2d945c64215837a08545328f1f058122b65698be88d4b20cc8ae469991320d7a34bc2fb07f60d361af889906110bfe042808700d20d3434b824705fe12d46c58b491c421b7c13587ad0f6e106c0fd8b87037207a401b802f272203e45c687dd051e13c445642ff8d2e0bfc50a808500de01ec034869907a62d243528b9b283a30f2710cb4907a62c4437182450486075c0fd92351bcb099c20d4b4987a6097c75e46a58d2e091c2848b490d4a1aea5a4c50900d202141a686970d320f4c50a8b4916a6425441886b30d5a2c440bc82d10bde1ee445089d89693091c352c0f90fba0a3234cc0850d2e021c251841b04ba13b42728477069a506460f469785fe2854042808700de01ec34c869708ee12d425d86a5169204e41708c478a7615f25a4c0851bca4d0234bcb49010a01a434b824496931a6417f834d142a0214037807b0ed21e0458886a503f6106c5a4898913b222549b54b49942a14ec6c584e7176a15ec80e8b9b0a021eec87286388d4b336416e853b1b1604e40ca857b203a03945a4469985fe2854042808700d244dc9e3869916221a9466c8d390946311c71046a583f607e4119822d08360a9415186a50a2e2fac00684070062334e700835e8d3301a40429137278e0d3450a8087257e3f540fd841b0d320b8426d941704561a5a34cc1f902e63b1c16a8699204a073c23b84bb054a0a8c270803313b21eec49486e319a6253a89bca1503fa1da47eac2dd22263b1a6f2c7890d751a5e50a808500d20f4c34b93c71d7a34e40e781fb03f20034635c6a508351a5e034808507a6285434b8b9b18d627744354c6b810a285461e82ff00de01ec1168cd9283a362a34bc069010a0f4c50a869716221dd411681e905ba00dc0178139032a03e435d8b5326751a5e034808507a60d3450a824303f607e420d86970dc631ac43487a91bc931ae50a86bb01f2509490848ad8a220fec2c74697942a075c7638fd4869b2854042808700d20d341e988ad0d2e31ac58886e3048609140eb81fb03f23b1c20d800d04ce3f56a1282e098d701a40428087069a1a5c45682ff142a01bc03d86df226e091c13587ad0f6e106c0fd8b87048606e40f48781006e00bc9c887dd01f231ac34f82e31b1614247ea4c6b98d63d329c8c6bb0cf544de50a91370dbe01a40428087069a1a5c45681fb08364e44a1186bb2109508e50a942505c21a7c4349423259d509629d8bb50aa1508e034808503f203e43ee865d0c420f4c44e8a1510c626b46315391810a1e044498308913b22742f746a582e6190c9c882e08d2f0f4c50a93c71d7a097c69c81fb03f2106c3529417045a097c50a8831204a1a5c969939189ce1eea69ccb8722320b740e78d389d7b2c449c886e28d4b138426d87bb0d4a0b82456c069010a0d341e98a1517363af40fd81f9083630f4456942317123b2412e9417005e074c00686e301a6260c3dd48ad93ca22b261ecc3d13ce21aaa11c085142a01a41a683d317360bfc037807b28393af60428a1500d20d341e98b9b05fe01bc03d8b8704861e0475e94231d8e50740e75423810a3af4034834d04862c443c08a1507a62e6c17f806f00f60b74a0e825e9d7b28546c58ebd28431a7c171541da03a507435d80f91faa507e28090e4a83b277443643d383fa1da4121434d942a021c042806908ee128c25a841b069a04e4352869f1d8e4d041e98239039e4b3ca0cc57f0a1227721e9cd030ed22c441358cd909ce136c3dd83d3282d4d0650a81fd046620c495f83d38f122d4a1a6ca15010a3f34119822b010a021c25a8a1500d2340c0fe83d305c2136ca0b93410699505e9e382a4a68312d4695c47717ed0f4e23b8a1504ba2fdc1a6c9dd24190bfe50a8085010e01a40be82ff192e3fb417182e103f607e420d8c8509d209ac0068b110dc6075c12288ff18320d341f642ff82fa2854042808700d212bc17f8b871a260b741718243037210fc22182470ab60f4c3b48b110f6e1eb43dc82690d66506435d87dd18d7142414542ff942a05f404281fd03f20bfca0b43e198d60f4c35b42ff810a07f404384af00d20bfc122941b03b2190c37142ff8c4202140fc8087095e10740be8a1500d21e04588822d0c8618e43db800d05c20bfc29d855b07c20fbc9a0835e87c305f4043806f010a01ec03480fb0cb64edc2cd8039026634ac2838577074a0ea423e82f7147e27c41b48be687a70f841e9835ea837091412181d51fd5) (ReplayFast.packedGroup 6 0x2ac9c8514592be27423f4c6ab0d7a18e43d387e90d664e7489f46ab8d7a2b4408f85b50d564ccc5f786390cf61e9c5a2919a8d571764568811f0b6a1af4350867b02da3b3c0b786a901561aac09585db02c63df48a28f610801451620188b104f52b9e5ac89ff15522b9c8a24fb58a223e3c52e884d1f6a2d62a23ca5d1a91511657886b50d6235e43718733288944fe35e8125227d5116577863d001a17740338899116151060908813102e2064a2283fd19d651043c186c1035e2b440b481cf181a430c5f58bab055551160908813102e20640db81ad0d822b440b481cf28820bf4a2184a3095e2fac20d82a109d20eeaa21cb871ff611bc1af54418fa236c4814d02910a550fe1f9816f035950f63e88813102e206404e8b7301562f3c56888530e961b6c6d8853b0a8a0fcc1bf92e1183136c62be8db10af550ee407881928733c9c4e7543792fe2b22a1acac912d950ce5b289d0a863268c4e7542f8ede3b3aa16c11b013a073c95582ab048e137c5648b8703d60b02a15c9a513a150661fb934596e606b27f9c3fd03613de61fe81b692670c4418689329b6313dc2818db09bf722dc5b34db188f2203213dc9e304f526ce7ef86db0e96212244fc1531ef11cc60918ff284f70cf41fc840107fe12e46d8873113661e0c86d827b26b225f46fd85931d2624ec23a89d113a6227c1de883484f7436c3c1873d09724d6413d8dfb9876247447081e284f707ac4be859309e23a4c295844b08e627444e9880f106a05641de888704f633b24d9cdb1067a100425c89b30486366c64480ab1bf6149429581e91cfb246c9354dfb867a100425c89b3048602ac6d885931876247493549cb974a25b24d9c7311b620cf41fc84b9136637ec74989cb0b2624744b689c3136d37ee25c8db108e611ac4b689b10b25272e749841b0aa6164a4d9c1eb13663a4c2c98dfb18763a4c2c9891d12da24e44e689cb27e2231c5d24dfb9d26164c29d8e7c936711cc235896d1366164a398c33d1b6210046fd87310d920ffc9ac88e08e631e0425c8d4310e221bc3fc87f117361cc46ce932b923a25b26fdc781097202ac3658d43048536c625c8dfb268a1e0c8699429283212e43c180ab0486434ca14873908e6083402d800b000e0cf41ff8db10d964cac09a81aea85325b43868dbaa8334d1486981b909721e0c0558243067a0ffc39c8473041a016ca0c84b91bf6370aa11c7d5101e508aa0ec8bf06ca18d294fc6bd253d4d1619e840107fe4d6446f4db18f020cf425c93c710e206ac0d4824324a636ec6d88ebf88e608326fdc33d08020ffc25c84151d7e164c220843f0a46434c9a287811bf5434e25c87830156091275fc415067a10041ff84b90b023afc0d581a501562f3c8699345055a3c343fe87eb24cf436c93353458a221f549a25267882e1b8c9ac89391686262c4b689cf088e1ccc64450d389721e04438886f10561e9c9c386e29d7f0cf420084b921a61e04121824503b2111c75f896d24ce1b2a869c33d082a160425c941d03a2344c7fd82450402018c02d873d0f06436c6df94271092206486982ad01c606a432e862118c5434e76790d2a84f1ef43e881232245508e42988510f7a1f4440c90d2a83b0cf420a840107fe12e428887d5268a1e0c12182450372111c4b68939041a016ca0cc7d50a220a447c480e3020620649c8c6bd035d4d164cd88531206474639e926a867b12e48e88ea513c60cf21e0c73d10a10cf619e8599087e148c1e0873d166a1e029a0c7cd154d07fe2c781a703fe43b293dc73d24f507fe8c681ff1a3947464f191d0a3e319bc15351d198760cf28a9c33310f6237289bc1d303a2405c93a4f6f861a0c447b74c8792322aa456d402182060a4464381030cc21bdc010857b0afe14fc211904d09220ea47e2c021085a220c7e24f17896e0f441fa8f169e4b1efc79248f18c4a23c434950f384c6043c15350058a8215d422783ce9e3f0c3c1e54eab88f235ee2a0857483870a441468259179228e40e189f4973b1b0435981391a9223a44768f3710f22a744068637061a454a13ec47b1645078e46a8ba511aa078c29d827d1af625f475590db173a15f2755c9db12da11dc0f1853b0afa09f26bdc8d503c6276c6bd896d177e26dc3fa887d1822224c40789ce9af71cf446a89db10fa224c4e7880f10a216f23c3c97b11ee27420f1c9db04fa078c89b896d08ee1e1c56484b113b62fa446a887d1126275c4078b6712d602244ed8d7a9d4f3aac1f24d7b873a0664616c6c921e525ae3ac88508f0f276c89b897f13a2224c6a541e392ba1cf413e89db12d6078c4be897b16de1ddc86d8f1f0f0e2e743728be90afe214427984ff101e275c5b28f270afa2054408900492d72354278827d12d625f486d857f173b1244779496b91aa2d0c5ce45bd904a2dba13ec8d513b644dc0c28b671d26156477989a904f9168e47785c3102a1a5226cc54714c909f613e89d0830b06148e88b66830b21f40c288a883c726dc9a089d2830b1cf443e913713b62d9c4b58893112e4cec9c8896f12fa2dbc86d8ea70dba1c44393917913ae14ec2ae8c3b17d205fe20e808902fe4bd440c88ef02b21a542e381851c520b141e6860510961e5c85385a3185906160ac841d03c6003c791417f883a21f444384d9030a05fc0f1c1e323e105fe0df8089000e))) (q (q (ReplayFast.packedGroup 6 0x17049a1859b0c02020403a93f2a687304433d529f95a203ac5a286bd253e01a4a3093430c7a1ac42e0872f1d9e19ec2cd8600a6874a7ca3080eb1dfe4d0c5e75465803a0ea2a30cad1168a1af47d794610019518e20183b2a8c3016435a545f85560a8c26f935c8ea71d4c0df8226a8a7100c5f450af892215d277fc6bd1dfe4d7a798c82f28a93bfe07588b51c371af470d8401215e3bfc9988f311e5d42be70d86bd02464cc2846c46908e2275a82dcd6f07753b9e43d83089c3703ac70d90af211a3b9c70d8eff168a03ac35e945d1ec205b40d78f2f0226416c9a19449a8a61ad282dc4bb03f2416c41b9256a11b3b9c77f86bd024642340d79457289215ea846ce1b215e03aa773ce1b01d63bfc77384f10a0a3da409182ab211a42be5b9809f26863eba846c1230d7a06bc94f94572346073a773cb450d7a15ec2bf9457092a2dcca2e81af19023cbc0898123108242ba70dceff0d7a20bc9af8faf013e5154a2e85071c36048c3fb8ee7035e4a7c434854502d215dc23b8495254e4aac0e78b1104ca42347fd4eff8d7a04941fe8efea8bb05bc1fb81b49c3720bc35e94551c362ed2a2dcaf928b3241452e8795932a1e544bc4e1b905e3ebc04f8b450d7a515c0d781b51e5e0fdc2a28e1aa8af05b42a2816ea8ab27743fa886c9c37386c50a945380c6416aa28c63910461aca2f4cb450d7a3ebc35986b50bd200327d7cb450d7a058c7d7544f8f223092a26cabd28971c6c4a954498a0e2caa9cec91b03c54d0e407896a9fe704947f9533188023bfa971c3ff1c594ac6283857a9e133c244f688230fc621b2024c04f00920f3a94dc3ff036547be3ac84910112089c6ac828310a5466e25c9256a3271d5c3ac84b903f2495a7f8c31106853ed61e783cd06223fc2780c24d0f2a0a32760c16f07e606c271fc34706920c44216801f2661305e4078c6296d312542bf4b3f80a60164631484d8faa3c023b5ca6b269209ea37cc8bd12f119e61878d07140a25c436d430393c630ec4ea42c590264b8a10ac1ed182d079618181e5007103ae35e80eb042a0b1433681ae8b5b0bb41d042c581d6085435e8b450d62177479781ae842b2d1435e8f030c2a3b02075cb450cf21af40b68ad102de028408f85b501d622dc31d88d511b2231433d82c5042a1444767876b0b5908565bb85b50cf61be43de800f027208544cd8c81109a0f341e78d49061e0c3448890a6909b14ec4f189d513a21aa44ae861e842b16d433d87bd02723ed410a874316d108563de8999133638fc48782ed122244fc59f8aa9102625cc145930b042a213259fd13f15ee2cfc40989732616299259fcb3f12f144fe126929a9c7f23b43de85b513fe2bd456c8e3f1b5e25e426b828a9f6b16d433d8ecf23de17643564e3f8f1e1b5c3bb89170c3e10742ec83030dc61c2401c42c582da19e435e8b4515a202842da80eb0c76047c33d86f90f7a05bc46c88d5116e003c09c875b058a204c42642c58cf21af45a2867b0df21d6c3de82c51c7e213440786ad0bb23b3c2888f8f14ba45a271fc75b0f7a2da2162c75b0f7a0b145b4c81710991be65a98e3f0b5b176430f42c58f7a1d6c426880f0d5a176476785111f6a3e447c789990db627d45028af3063225e42a383ce81d72b442da811f0142003c0b68b450cf21af45b38a5310fa125c44385db0c3e1cf489f863923261b8c38880eb0b5a07bc16281ed169e2ba449a8952858b03ac5b38a5310fa1af433c8b4515a2047c2da85db0142187c89f863923261b8c3888669058a1cf424b895502da19e40b78ad1014216d435e85db0c3e1cf42d681ef092e3db40b6867915a202842da86bd0bb6187c5a2811f227e1a8c39e8895110e05bc09c8b690df2254a8b4caa91e6d2da65b48d0117d20d941e6853b13be275a37cc8e9126a2b84209890b154516b624b822081d719e456880a10b6a1af443e85db0c3e2d9c39e8a53092e06e407586f912a903ae568811f0b6a028401c887d0d7a19e45a28b670bb6187c89f8669058a18e44f586a30e7a2254529800f02de058c0b681391eda390407585ac9da32aa457442c582da19e456880a10b6a1af42ed861f168a047c5b3913f0c7227ac351873d02de04e44099169058a1e5c42642c590262254162853b0a8a33fc4eb8ed11316277a8c9c16d0cf22b4405085b50d7a21f42ed861f168a047c5b3913f0c7227ac33486a30e7a22540b78a53001e058c09c86e50e0600e47b68e4101d616b48b4c81322d116b624b82e706860c341a4807112a625542d6919316d2466c0f886db1a0220345f4841d0605466e11082c1037a205c7b7519393fa464c40b82c08b5b092466e89fd037a0882075c2e71eda125c075824d0492464c40b919b169e281479b8a8b0b5a3be45f489df0606275c20e853b1e45466e24b92b0a3271b6c9588a0481d7125c8c9881710264ac40755193a2d24d0c07581f1058103ae36d8be1155228145408f370b5a3be45f480eb06ca0e8a89fc6ad0cf638fc39391929af3203456e46ab901a2be233cc6bd01561aac33c81ae8fd335e435985dd0bb61ecc006887d1192038233cc6790d5618e435e8f2f0bba20d4631467997de1fa433c919a967b3bec52947e98fd21aac05586bd0c3e1774797867b167a44fc9c8c8c711bd1fa605586bd0fd22fbc8cd8f2f0cee177430f519b8d56) (ReplayFast.packedGroup 6 0x27428b7c3bb0a6e2e728b4cb4518310f7e25d916916e60ff48b78f63035a50fc480816705fa1a641af944316ee30fc1ef83d903aa106c1dd84e11e761b343c08243173208328b7c4bb16e60ff4088811d001a0c8c1dcc3b906bd45a65b983fd24c20444090811d001a0c8c0fc835f170e090c381914e99a707e40fd8b330b1e362c17d8cd299c30cf46704f2393ce1e044b68245123a246c0f44e9591161c7c6334b9d91ae21f24e1cf97196a1f945b7417f936e231447040eb81d607b40bf891d187606120bfc17f0b9a07b4075817f138624ec49c89290d82276c01b8f170fa6040c79389d5060614ec2af8ba50aba107413d88b7118e1acc6e4813915a2003c5bb8b9d10263c8a5cecb9d0cba18dc54c811f030d2e7636086b3027200dc081824906ca032c01b81031b921b04359836515a2003c91e8b9c93873c9c74a41ed806e03ac0bf81ed13b63c9c0c2853b1d2a24e449d89c3174a3c5c87bcafb0af53c5e69290f69d2b276c4e785cd92f62d9a0f6c9db123a246c7938185202e3ebc5bf85e5139e25f43bb417f81d600dc74a817f123a45bc0c2cf2713b6275c5878ba482ff05fc74a80eb03da061479386bc83db00dc7d7816d02061f4c282828d048e3ebc51b82e0830b24ec4ed8e93030a519c3ac855f23c1061649b8185006e03ac74a817f13b6238446188b3116e2c3c18184011e2e14ec2af841d03da3a9218cc59f0b3a45a20f6c7d302063724330865d0b3e16742d081ed03de212c6c78249029a0afa0f6c80d17ce21e451f82f72486054c03981ed0b9a0c64028417f92ba05fa9d2c97f13a505fe01b80eb02fd45be61d8faf202d3a5607589db22de247448d8f2716fe275c61d901712c617925bfc91b123a24e449b893b0dc6349443e88c71342106c13287ba8bcb3c9c4eb89cf16fe25ec4be897f0ade21f4371846b0bc925664ed89591d2a436a8b7c03701d645bc0bf923993b624e449d86e31a4a2e244be89b6a2df276c3ff817f126e24ec5c48185136d05fe0bf878793b650e2075c037101e210441d88350dc61b9448d80eb1f5e34944e083c10f0d442e28f8eb08f0f276c4b6878708ee21445b3857d0afe213c39f85430a7e13fc9d2478792f61e1c5df89b69383276c4e0893b21ef2e244db4faf8fa6141401040eb9e4e03aa790c40109513bfe73c8de70b5d142e28581bd0521386e70685ae93530ba49d3445f901a2c8c36d940b0c5645ba08fc54908fe07bc22f40eb906a20ec371891b006e203c420811f01d61ddc35e893b1d2627344ed895f0b251af64ed933b0bd32c0c4b6418592f621f20bfc97b11c103aea3380ea823f276c692852b136e272479040eb8fa6212a01bc0eb1dfe05fc0c29467242a00dc08f8ad10bd1061677f80370246047c56880eb030a1d5c2f4880f107620d43718f892739061677f9215006e048c09285051c361af45a2811f15a206142498477022635645e78f2f0d661ad431c806324ad248640786b4830b00dc0928d23024505fe0bf8037024a048c0c285051dfe044c79780eb0e7a1d645e781f917b6090a0c2c037023e2b4409181131e5e3bfc5a280eb0d7a512441b817f0eb22f3c8c9417f9dfe1af45a280371e5e044c091811f15a24854a24403781d63bfc5a286bd1f5e00dc0b6910b030a1d640bf4185813a315a0bfc851101e2db435a40379dfe00dc0c2817f21ee21420bfc17f006e3ebc00386bd124106160bf8eff006e3ebc00380eb0d7a1d64490417f82fe3bfc01b8e1b01d6121423c89a90faa06149f3923f0e962aa491c49a99f5e00dc70d8491013a11dc00480070d7a3df495392a50766100c0b7418582fe2cd477f417f9c3600dc5a289a902fe124c4ed818482ff3ebc01b86bd01d62d1477f800702fe26a487b8921813a15f42bf94570a8a248495250f79c3603ac04484910afa0aec11249a98d7a03ac5a28eff1f5e001c01b817f10a124862828ec082ff1cf43ab875913b64e743c6817f0dc620ec49c8f1513ae2dfc4bd897f0ade21f410185e58bca1cea3c6c91d03c51a8641d90f6806f3bfc075803703cb519c429418591aa21f40f189a11b1900dea1180eb1dfe519c7d7800f0f7a00dc13d94690f9e1f0c428881715522a9c5748a871522235443e8887162e2c6443f85b0806f508c0758faf000e2d1435e89df006e05fe41a86e10c7225f435689cf114217ba01bd42301d63bfc7d78b45006e05fc41d89df1c362d1407588d510fa24fc4e789a1135222d40c2417f8f7a1b8c2dc939d0f1a248438740378f7a518470d80eb28463bfca338faf168a1af401b802911aa440c33d81af0d461a840b793f313be21f401480370dba1c4449f81e52676275c4e7843f0872111c29d896f02fd5186a118faf00122d1435e852b05560a9c01b802903ba235433d81af0c721a8c9ae887d0dc6154c276893f13b1508e0758eff28ce3ebc00780091c3651843de87d50f9a1f04a3480890c0a180c428871928462a9c7208a87152206e42d8821f10e607b42eb54698012073c04e827b0556390461c86e10dbe1e1460654678eae1d6413d546190a63bfa9f9c6e3116a4e72490d39d13be240c4908b27187624a44d089d09f5f2b442f48faf00163bfc56880eb0d7a203c4288759179e06ba94fc83b106a43f40f14faf9dfe4a7c70d8ad101d62d1435e800d016a18f47d786b1101e)) (q (ReplayFast.packedGroup 6 0x1c3475844e793ce1e045d68c1b03f23f3468188551bba1c344db84ed09ce339a290c2d5159214847ea81250222048408e8e370fa64fcc60d81f924063f329f9c4b9159211dc2be897f0a3a14ec2a28b0906fa13bc3d9826c9fab0b5456485211faa4fcc4bf85651612203c41f88390dc60dbc9ce540b926e2e729fcc6c118ad4fce25c8ac908ee477e8ef857c9fab0b5456485211faa4fcc40c89db109e1ef44b2910aa3bf25fc4ed853b0a8a477c5ce53f39faa0b5456485210a3a097415082a7039e200460d93f9035d3f5616a8ac90a42147425c8477287e258c12e8fcb1a4a0a9a290c52105aa2b2428d812109723f549f983f324c206b440c81391202213c3de942ca7e711dc4b1825d054208ac0e78c1b274f33a42be4fd58a36048423b8037287e258c12e82a1054e08e4115870910061e9c7ea49638a8a15f2290c2d507bf34ac25c42d580ba0f7c16a827b0a42258c4ed87d50a123afc5da857f27ce214c7c4853f0a861214375881714cd258e29083df05aa09ec4b185090faa4b9c4cc8bb526923e244b7853b11fe203c4ea52e790323e2275fc7d50a12266a4b1c05d07be0b542908f231236255c48e8963139250ec1b78ebe939325ec4be897f16ce21f4371841b25ce225c1018b39139211d2791c1e30fa637f460a896c9bfb22545ce4de58a8a37f2290c781048a090c1ef85211a8627845a6935f10de1c24412880a8a4301741ef82d504f61e0412282430d964d6436481b913c2148428487dd05220a2c4cd89990af615fc07f890312de14ec2a1848512da2e6466e893b00760832290c9e10f02090c29087390e662d0c4b6943110d514863c0824507be19cc41286e303ae379479142d585aa1e0412183d307be01744f088330a4221ac43787bd17361b2c963c5091336240c9354de5912a21f216ac3df05aa306c96393a727e607e40fe81fb001a106c0888267035e3794920880f21b61b8c122870d28160dbc363540b8d9a213c3ea81e2a74f4b1c16a8c1b07be4e9c12282432836111c0ec81fd02221b8c0d781ad107209a41ff82e10a762ed40f193f98d9a310a9d3cbfb07bd4da64ed89b6a58f0f7c9638bfb04854b1e1ef82d5183621046f281f903fa003408881ad229609a432183ab01c1452e86d91038dc6417e0ec82449bcb405c9f982e103f207ec6f2800ca04309a43714ecb9082405c7658845a02e106c26f82e085ab21141d982d49e17213c4c18811102a055c0a88a052051211642289e31c4d211608e81ad02da04e40db82d509e2498400483df00ba0e144c187830d8e0914121941b03ae07f40fd925b05ae1b8c20d8989108a1eec4638646930723bc8b3857b0afe456c8a543858faa4fe216ac11d130606b41c2858f1b160b540ea8b8693070ffc1c2c3df023a49840048bfb048a090ca0d81b903ae07f40fd841b0dc60e144c14ebfa206213a4c1c26b202e26248108b66870b1e3c2618c830e7e1d2c36d8a3d070a1f5428484e385220a2c05c8258870b09ac4c18839248205b41c2901709dd0e164ed898309c60e1463289d311360ef2641cb3508d12fee39e8b3511531cf4234d3f910a50f7e09083df07fe0fcc23481cf048a2e1c86d88a903f6097c88748a9a7024a9a234c3df0766048423481af17f622a46418ec9054e07e46c6c25f24ad320e9298c8321b61e0c5e987ad0fd61b3469c822d0541320e122824303a20a5c0fc81fd03f60034371841b0f520e0c0704bfba4a61e04121824503a22fec15387f9278e218c39c8c0697f709140e8924d27424da478548a987be0ffc1f98545024211a40d7805d115200dc360857d08f212145fd8c830fa251044274c8385560744153824724a6276c5ce8f27126e320c39e90db10a21ee46c64c83848617940f5880f05852fee3de884f10a648fca2088130e7a1d2c692824504861b6c0e8820319062032454c54502b22fea234c3df07e60ffc09081390346306c568854508d222a45fdc81910a21cf482f48a995a2306c3c0824300b6350c0c480d5054e1f9c3b3d3c713c21d9a234c3b307bf04840d6846918362b441ef805b04861cf464d87808ed70a9c123924887bf11a409081ad001a0f7c06a81d10a5a0a82234c121036e06b409c81cf048a2e1c39e876f0f021e0c234853317d607ec3b58c6f006d1dae36688191d9e50b2234c1cf254e4b1a1efc121035a017460d8901001a09ec2a280d7060e2fec1dd43b98fa61daa02ec46911520444006812109762dcc1fe83b91c562fe402d805d0ef62e1c8a7835e877322a42348111001a12ec5b983fd07be1e041dc824287bf3afc13d88a902420f7c2348111001a049425d8b7307fa4e9c9f983b980c20ee29f9cb8704861dec0f453a78976105c20a82fb0ade0d7c5bb8ef300c21b341219257106a259c921c95d130a274a75fc469115204440068121024a12ec5b981f904861cf46aa8780915311a45b983fd1152306c0d648a996ee22a4787846907be12ec5b983fd0a8a490c0d6813915a223bc1e7830b06be0bec75f88190b4615f442782c72492214422786e70f2e012c6554ebf96e612ec929878113c2090c02d8b9d1b761ce475f52439e1e0f7c2a288a9176a2e72234c3df09762dcc1fe800705fa1a641af833508321054238846908de2dcc25d83fd05fa3bcc34c811d1e1e366c5c3925712ce073c4c2916f119e) (ReplayFast.packedGroup 6 0xb2423585331aaa078a235c2d5046e2f3c06d82c9022211aa28ec2d5179e036c1648261022214bc695823708d72fec15042c985aa070c0d081ab04c22f3c088809d00ba1e041648cdf08d633844f3851d0706036c695841b03f6339c6ce846d2425147669591cd066e14744b68307112a45ba695c91d17af37f44b6446b93c211aa4c6c2e318320f8c0fd8d5e88d7070c36482d504c21e041648cdf0fba06ac02e80ab258e31e2164c1c30d921b0c3c082d5034206ac055805d04c22f3c0888091013a09ec16489e108d614243ee899b0ece2ed49a489030a7625b460c83e31276357a235c9e10f02502c4b6891b123a272497b8d9d08d60cdc1c1841a866f26c48e642c98f020b2478581d1066e2fac29989e1127650a244fc80f13c221aa3b3c36106fe23bc2a2815907990cde15391cd10c64f1c3fc8383131a106a164c0db0592074414a91cc8593036c13182470f0232240f58767066e34c45f5846b08de0f8c0ac854505910cde43187f3053649c419b83ba8ecf1e0440789e110d64f1c3f987f90e72499c6dd41c385aa09845e781110386227c3c08bd704c603540d98d2b1912350c3b383b31a6134ae14b8b4c97af2f5c16a8bcf022201740e18cfb04c2227c3c08cdf0a8a027478581d11a56067c06b91cd053e2d32785cc8905420a8c5f58203278d34ae3c081d3249e203c6c988ef02b20f343498361252d337e5e78111013a306c12d925519120b74566c1d31bb9260e16e81d31db1227e0e182d5179e227c12d809d183604444c1880f05c244dc2b5910e93070b540e18bcf0222227c12d809d18360984048898310921cf45668cdf05420744114901719cd337e5f5829f03f63222566c2d5179e096c04e8c1b0222024476481c717d608a42b58ce69307094c3de83b31d91227e5eb805d05aa2f3c0888cfb01561514758898311de056440c889f109e2144373873f1bca4924866869293070b545eb81c3179e044404e803715a20f7c4c1880f159a349449c89a70f0d2b3629982a71e4e037435949838a660b5404e8ad1179e044404880ab109e1ef41538f2701ba337a1efc7d1287a213a0e1cbd705aa02ac02e8261179e0444048809d00d233ec5668d2b033e0f7c814905d0386260c2bd8eb1262a3c2c44e89db202e24747914f0ba4c64ab44068ce99e6a456a4c1c9db1e46246c48e841b03d207ec624902119d1070e81480b50a122cd43ea857b0e7e14ec2a0889d1e16260c42783c51022070c00d8344913b3fb442082e101ba354c44e8c62a0bb0f7c3c08fd4a05313d48204fd593c23d3e419886e87bf2f5c16a8bcf022233ec02e85451d623d3c1ef84f50af53d3e2a292ac9d6311e42be43df97ae0b545e7811119f61514055805d016a01a45918a6514ae3ac401b934914ae0f7c0a9830f11710f7e5198c1301fe168430086050e2a1cf49dc81f507be204c12682c29d6315144778159079a4d241bc88bf0d26203c40c89db1c4b1e044374d2b822233ec05a8e2d04a623bc0ac8545113e0f3c2be830d090a0f349a4857b098e4c545918b4f14ae2fa407f85a106f2189432d4bd787fe0cf41294acd84c2105c20c8acd07fe0cf45998e24959b0b545e783830986105c08880ab00ba02746958479090a20345eb8ce50a3a47340cf9305159a205c4098f3520512b36407841704ce2b32672c5090faa2cd43a5873f0db626643cd930497af105c16a8bcf022233ec130809d17ae4d2460d934904ce15946724bd78f02350c4f38bad1b3a365436e8bd69a570b545e781110a4233ee1f98e648a430e0c4b1857f0afa13c4284853b23ad0f7e4f38cb484c312e416a8cfb00ba2f3c117809d01222b2425984a70a42067c088823504c20f7c23b91df04ce4e9a130c51b04c133ee25c805d05aa02745e78091159212cc2538521070608bc23b8111239a13c45df84df243a285e60d8ce68a430e0c1f9890109ce2efc1838cf889cf32846af8c1885ab0b5429084e7142e1b0c2dd8cfb09721e049a489e1259d33ee2908a170d860b544b48e50942f33ec50b82d50a422b24090851b05560a9c74f81d31d61285e2908cfb0fee139c9e382d509721e0402e8ac9096611dc69588ef142e2784415886e942f4f1c38887f70a361ef426186cb10aa3d3c50b81fd1f99285e2a281590aee44b41e691670a062b2c59180bb14ae285c08283790b42189432b4f4f824204e40d18f4f183615141e6836123993d3e7bf91a89a57146c09083f306fa06b41dd890105ce00d41a1940905420c2c27283e499f70b5425c8d2b09cd1c3646183bc8b770fcc7328cfb0369139e290878113ce16ec437886b0d8619cc27382d51592147425c847723be49840fe88ef1a061c3460d8fcc8e1b1fe437089e70012417409c81a3006a0eec4d38361100e0f322ddc2d50a421e0425385bb000e1c346818733041a20ca386c5bb0a420b5425c8ac908ee075c8ef8ddc8b770b54564851d0a4216ec7a7870d03a53d3e16a85bb09ce2b2428e8521096607a43fc82a71d3e3ac613284ed17321b8a2ddc5210f02340c3998d4317361b2c36485bb18463d3a273c2d50a421e0425c84b308ee048408e8e371d6219cc62384e69d631b7410081e91a05139e16a84b902422b24290851d023a38dc2738781101e1c3468181eb00c2016c6a186c303523794650470d93ce12cc56481e90e12)))) (q (q (ReplayFast.packedGroup 6 0x30e45998e93080a4a5c36280af0c321f740b882e11bba215462e52978d9e2d4c974526da75e0dea82fc0691fee4ab4817c14b03253fde42e8ff705c116161fd85849fd31b8c588905e9c43106c133826b18da3882785c4b504862e1c6a28b110eea2194956855f0b263364171843f04d23fa2666c1fb03f230e481c4c6b896a090c0fc81fb07a628546668f0b1d7a4f1c5868b4918d64092785ca1524da12d41218cd30d7609140dc83d30f7a2e6c384886310164ab43c78511051e42a47c8865d205e4b02666ca15152f249443742d985b212d41e982450d7e20c438486e30f1e090c6698ccd142a4afc28892cf13da2d4c3de81b914a622dc14792b70cc2197452e8f8f018e008c54b42d9896a090c0fc83d325720b643628f0b26ee187a16cc4b5048607ec95c82d9048a334c94b926c891b14443ee902b051e123432e529783f2377416782d703a6075c28881330fba00345ae92970cb90b664f28e9310d60b642c952b9896a090c66983d317364ae443192ad02964b2c95b801503254b2e95c8863255a052c47784b50486334c1e982450e121b8c3d6878f1bba2d4c5cd93c70a221ef40dc81f9051e4adc7c8866103264b044418a091472010452183cf05ee14ec20e82e103d24b1e0048182a57312d41e982450e121b8c3c78ddd0486334c5a98b9b278e14443de81b910de27b414792b7074a198432e8f8f14ba031c26980232571334e0fd84b507f62ccc669855b0b1d4ade25a824303f20f4c1d484f10a223af49e38b0d16923b244138d8b17f20b82956c55b07ea12d42cb52a98ebe2f8455652958a56164a946c557083207ec66c87ad24e14a1e4a189d2a4e3336417180d504e1499e19f828d052209349c5525d8d7e219a927c2a51a620b2291dc9cf26d243f641a90fca4530884113803f03ed48761b1853d07993fc65548c8715d20ba47f88934a3bf07f40fd81f91a4a2e2468e8ec8a3af4aac1518a1703f234728e8c6250cb92f965f289d280a3171c03a8050a387328c40e881b155146d6408884ea3534f1c6ee886aa2df146c12e81d31a060a848afc1f9024d453e61f841aa29b21ac170825f16dd0cb619683ea826f0a240df828d0852299a099c133001204da2fac5f525e523ce43b88f29dbf3b3c76f4fe787f63f9a8a1c49d27b53dee1148f7a913b13fc8da417382e62272887c6b92805441e9de8526a1a3279c9bd50cd8fa64a1a84dd0d1097140660059018a12b467c954507f89564a52836c8ff22bd41ae8a18c609dd7014c7754eed8d723bb282ec081278531964ed8c64a0771b8495b4f1b90fe3c6a5fec83f17f940de20a928ca05714449d550298dba4e1a690c7291a41408607d925c9f5703e49c24fa98a8a4d6a7bac9e125ed3d8e3f6923a9eb31fd49144bf38d8e2fca7a3c3f92385393e35d8e4e9d8718747614f31829641aa791c9db20753c2e362909a9e131aec84a4f079eb2395a6d2c8191b493c161948d10958b1b845624eef8d763cc2616c9e118593a7e0be94109d1b277c99d4e278d7651426d8c51526492fe66468bf894231b045084d6d8d824b2a0adc6c102b5350e2b0902a9a571b247d44ce58d963a12670c9251ee9337e003910697ab1b0c746429b85362f5262fc92518bd2fee47f906c978f1b1483f48a98d763bba3b3c3f11e8d14de35d8f068a431aec784451d87ee3d8a273c6c11e0911b63638faa88d32efc74f438781ba4d7219ec4eb26ad0b5601a914e859313b46b642618a062f1a0e1c59f0c09036e12d925519cd0176164833705aa070c0d081ab015601745e78069067a036c13d881910a21cfc3a58767109e4f9c7ef8aa91b6214ec2a185450a7e0f8c532830b090a0d1a06dc1c305aa02ac164833d0d9a098419b805d13c648c41c385090faa2ed42bf8479090a036a221c8e511de0f7e1bf8c1881b702ac0d081ab179e0444048884f101e110c8ad80db14ca14f44c6433d84c20cdc16482d5038606840558bcf0222017401b833d13c61f444208443048e096c284857f0af6214c145828d133211e424284d10e9603fc826433d85920cdc16a83df04f50986164833705aa070c0d58bcf067a098423483df0ece00da234c2d501560cdc1648bcf038606ac19e826101b606840888443101e11a43668f8924620b52234c0370fa2480a221c2dd05c249541c3c53b17690cf619e8e2684c3017416a826103860b2419b838709e206840558bcf0222110c2348beb089611b41ef80371032213c2bd92631fbe14fc81b857e88db07ec12d846b05ba038423687af21b6249a235c1fb04b6339a234c2c9066e0b540e181a1035602ac5e7809100ba14dc20c84c309b6139c2908479090a20346724443888214b43ea91d110a50e1e0d580ab179e044404e8069239a0eec2cc841d05ce110c1a48479070e1f542848bb51f12266442984d10f361c4c8a64387979e044415082ab04b60f7c337433785920b540e181a1035602ac1308bcf0222027402e838713b60cdc8e68d2b17d2436c366864301c222a4131433793b60e1c16482d5038606ac130805d179e044404e852f0a660cdc791438793b60b545e7838304c2147420d8469070e24ec4b6438785aa2f3c1c3887d1126225c06d80df0592070c0d080ab17d226bc366924b0d6e1f4c901446985aa2f3c06d82c902221cf411b846b136211a4150446b8e7a) (q (ReplayFast.packedGroup 6 0x340455486db15ee28144bc83171fb50e163ea899b12123e3c3a08385102227d45098a3909c50e163ea899b121226647c78f910d2622ec3cf8a13070926e63ea8a1719b2339c007880f027205ac0b688ef1f223e3c4cd89990d264b7c424890911761e7c63b83848d3b02741178a16860704ac20b830302da3b2a181c12b09720c0a33ec3a913520a3c1758bcc870b25e45798af515ee27d454d8a3b0e2a0964346828f020618d2181c4191d261f5427084f10aa2130c20b89e32436266c4cc8f8910a61bac3cd880f102a0c0c5548cff15ee0ef445b8978825710641c2867d0d3a04ac07b91a709e23a4c3ea8ad300d2021c4dc84b90f0646c69ef8244a34f0e1409580f70d3a19f42a891a71a4e0e2a8d3c3ab13732cd4838874120e50eae4f191e082570eac0958551083230e466689b919b1451e0e78ed69373350441c8ecf234e1b8a34ec69d025612d420c8c39075633342a88ce7228e074c66c89b904861c9c86086e2937312d42c98c6d01ae26e42775147854232345c350dd8a221f54148469d870a03dc33e812b0aa2349c0ca81391bfe0b8233ec385075604ac2a8867d01ee1a7425a91470a3243740ca813905c2203c42887572431451e07b85110faa2b4c03491fc938b1cf412246a3901e3e2234ec55102560eac33e869d05c2203c3518f8907151a8e1c28405260a213a34ec3850aa204ac1d5867d01ee47d233ecccd19b2339c41e8ed90d461a740bc8ec71d9e16e408b867a875704ac1c2855107560b8409c80fb03290eae1d58419228e30e41c2812b0aa2203c3d391b124660a946df8bd30dc61c144e28841217a339c0fc92110cfa12e2908c593047e26e4908467da69a01a433e534d829603ec0c952f3a1ce2c8a84ec661132624142d749c5908210648a38c39025615441c283ab0f4e46c491982a51b7e1b8c3828bd3101e2714098823f000e009c25c867d8cfa3a8c3ab861f112e351a4e2c5510256451c20c8c3907561e9c00580cd01a213bc4dc89c515fa42746b1523383a6073c37181310f62484606884eea3631e9c0fe8727107a2eac67382a5217a481c5fc43ab8aa204ac1c29147083230e48e590dd07160eac15082a51a4a07f441e90bd19cd0eae8d891cb101e03ec0e981cf1db223bc0c986950d26010c90882a70f7a349433088490e22005c1d55211a17a04c467380d103fa4d3427751cb85c233640fe8d25054a0a9c0e780cd026146c609c814b05c23fb476c8d25234f074c15251938e821d345545147870a03ec095855106de203c9084dff896a15441fa8dff0b1e13744de8ee28f4f0a9c15087a717563b52556c6230c4e2d2a28ac7d10d26212496f83ab8c46189c8d343858aa214541c28cb70b1e04ac6a083ab236226e4420883909de1b8c1be81d302960a8415280e317a6064c034916e875715441d5812b0faa480c17085510a2a0e142c7812b096a12e41d58139032a03e40cb807900da2a843ea884f101e336459a82330e2644f476386b92666225c45843ab9d4a0e16095855107560e141708cd9228e07f45569193024e34948ab51938272472c0ca50dd93d24782556c12b075615441c28cd9228e4374170813912de0fc41fd84c31f121f544cc8993032e2a840ca88530a1e1bac036807901ca1c4c4f88c13147e2ab45918763061a120448282f90685437628a8ccd024e0a848ab81d30f56200a666c1fd1d9e33321c2d20321ba48cc20c87bd070a049c78650dda326437295bc1271c45437691983ab21ba049c8ab50dda46600341d587b10aa204ac95b81fd0dc6075c28a90dd17de16dc38792030faa268286ec80f0aa24bcc86e91e0a56f003440783f119ce04e40c18ed903ae4cf41e08d02a4670eac3d8880f0a2a04ac2a8803b03f2339c09c805302f2466c8c9923310a206543a080f1227948ce3d882a503a635043715193901e30421d5c515025615441d584ee8257154420b824704ba13b4133826b232604ac7fb84b50b1a12e495b8385240648cc99d52fda5fa304a99dc9d513a6226c79d532591ca2752919c0f90332214c03680790e9a48ca95bc41704ba099c13591931fee12d409592b70faa4ae295bc25d01ee091c133826b232604ac20b8ff7096a4c9495c4ff797de02bc9568ff704861b8c0eb92348257105c2a8825d09da09ac27484df2326099c057858f096a4adc123812b260a3a94992c51105194c163ea8ea4825709741c288530aa2137c2c784b90e9a105c2a8825d09da09ac27484df2326099c057858f096a4adc123812b033201b403c9233a466197406181948257154426f8cb713be105c12e84ed04d613a48c98267015e163c25a92b7048e06640368079246606547c4813f027a203c47f812aa56f2fbc07180f701f247341dd8f3b006a340c1678cfea327097426f85512326163c25a93050971464e2a8825d09be4c9413392b723254c962c991e1096a4c160438a6b0faa1f4c456519384ba09ac13384170b1a464c42987d513bd464e39e91931fee091400681d70dc54ade03480af15a64ada97bc0b100a60b8a979c80f24061f5486e89e8a59703e40cc52b9880a0e2a95bc38510a61d5c4f152ad815e2fbc122529780a6060a7fbc6dd1fed417e5a987ef1fef07f46ce4c5d8eea1fc4435461980d23fdc30c8ce7027201a40c9461983fa07ec11782290462417c2cb859309e2) (ReplayFast.packedGroup 6 0x90c3818bd099ff4f7c6444a0f9d4209ac04689fb0abe4a542c9852901ee3a4c0fd8a0f1a6a495a507c08d13f6157c2c98e9303f61ec449d883913a51ec63dc87b119b11bfe12f81d10fda0a92013c02702611a760e88d13048a07f416690db17de46bc152426b811a27ec90d861908020ffc2af92950b2613c47498525089607ec5079271101e20fc34e88410dc61bfc64482431b3606e438581ab179e069450b824701ba19ec3e9826a8dff1cf438187790dfe2e1c034809d03562f3c0d28a1701ba181466588490cf619546764a0f811a27ec2af85931d26100490d897d1072274c4ea82d7128224ec0b6894707791a765e98c890e12367230cc9e50c32283c6ee869d19fe068c2af82d699ff27947504a0f93ca1dd43f892e88c3320cc30c4447970e111c4db49f398da08c413482dc85b31dfc60582d88c33279404689fb0c324a3a34ecf57173621b230cc9e50c3227cc62e808d13f63a4c2958525136a16040fd92fb1b3a21b416b8cd90efe04e406a8c6d1e16283a30cc9e5011a27ec2af8ea50b264ae42944399800e07a216bc08d13f6407a0ebc7dd0cba189c6098b4f16464c5c719408d83ae02342a88419082e20cc492884505c60b848ff91e085a727b42cb426b82060a3a0ebc08d03ae09ac26f82d316220b5c4928e8f034621ba16bc08d124a0b5a181c4b50b090b5e09c869d05ae15440eb82d309da4cea16bc55103ae137c2c984b5011a09ac58882d310de04e418180f71a861b14043819283af02342a8839909c2075c6a2878119b233fc62841d7811a154430c82d719b207f40eb850f96a61b2443442d79bba0b5c28741d78c32057c5e78c1b08320e647498b33060602342a88cd903fa388c5fc82450372075c3718e630b163df443181030919398e43781a30b2d388e2708551097216246284619811a18646ee8cff0aa233640fe886b16a6350e09c869c99ff02344924619811a249420c839916660c0c07b8139011a105c30c92cf0d7e283e17f81928c3310641cc8b33060603dc0468551141e33fc3848c89048a0b5c30c886e99ff10641cc8b33060603dc046855110d621c416b86190485283e20c8399166612d418180f7027202340c980870d3a2f1a1ccc08d10660e624dcc6210cf5143e0af8c1b179e075c6814399811a154466c8399124a164c119886a87330e642a88cd903fa04e40468b530a1e1a763c483028a1f02342a8815f179e143c4928cb68a1f068c2878593046621ba287c58d10c209121ccc08d0aa2336411589250b250c0e0468551083230e412e812b0d5e0b840fe93c7282e0a9c115822d17f104ae6ee882d03a6505a046c551083204ac0468c3904ba0c0c60d8a1705c207e48ef8d1d0f4e3332181c11b1c4502361818551011a0eaa133cc1b001a099c170408d825602341cc84010aa210644ef897f0a1e20fc2a58efb1d19152e44a89448a1f3bec4ea4399811a3a921c2cf35109102364dc8551060604ac26183990272306c0b6800f11de19e42c78477096a02341e683cb08aa0c442a58a7514ee297c55589091fea253c3a08934811b003c3ea8361070a04741dd82e706920d0c187830d0d3a143c98b8a0f169e02341b9875716c6325234ec99b1332242448288bd19290e1647787d50a22511c1c2899b133221244a9879b102a1164680467991de1f5420083ff0a223e4452e89991f1e0e14424879b102a19e455483cb15ee138e1b3897887331f544dc85510256130c34e83ff0a220e641b084e9074a0b8467380fd0206203c0fe803725be212447784e287331f542a8830302561a741ff8511137210044cc896f133624247c78a5d0986105c2778c5504d62f3c1cc8ff70eae2124407879b05c607f491a86e303ae091437f8a1306ce32544bc8af313ea28940c3892f0e3230ae476889094270e941d080e31cc50e6609583030aa231545e784ef04d60ffc4dc8f910802130c23b858d23320e641d283a101c6040c19d81af006e1b1c4778757193a46e41e4845920910e667c89199048e0d9c64a8343073219f4147807503722fbc68182cf18a11a763ea89b90aa20c0c09584c30b1e11dc25a869d19fe144452e8f911426266c4cc8f8f23320d9c484896f00d2325427781ad0686091c071828f0cfa345401d807514423cbc0ad8c2b1e4a25e267fc41719fe37fc0718d429bff06b404e91cc9a871f540928e37023a198432e803b03f2441450b82e304d6203c42086e325be3c943728aa9155a4c5c00b8eb899ff1f544cd8999121225bc2778c55048e2f3c92d81ad05c6038c092880f10820a3c792866125be4baa509c5111f220e948cc80e300d206b234ec36109d2339c34e81f9035a38dc071939693731544181812b02d60fe47a3858f196e12d46a18bcf1896038c4dc8361272e0df24dcc55108323b8c1f189bd1abe07e4171430382561544261841909e2137c5998e9309ba0c0c4dc81f9142605ac1fc8ee307c60b846af8dfe9427106474983031666137c278812b0aa2130c18b82e11082154426f84c3025613c420c8b331d260c0c18b82e1101e26e40fe87d511de4b7c42484e301fa0ea417382eb096a10049f144e38eae02ac3ea8a5d13323e3c7c8838502ae304c5028aa715161e3c3cf85af0dc61a3432b85c10d8e2bc218bc7d50272306c0b6800f11de3e447c7899b13320e1442488151022))) (q (q (ReplayFast.packedGroup 6 0x366c0e98ddd25ee0b7a3d3c1fd03f23c2a198cd4516221da46e2825f045a505a135c55f0a4e0eac293808d13f6157c0f48331053604541358ec919c6003412d8d4124aa33643d38ece99c702344fd855f022a149c764829b256e366c015825f03fa07ec371841b07631c1c830426b8536002c0fc823fa18a014c1354115822a049c5fc823f03f20a4c67343318a4e02344fd855f03d21cf41d8841b03f6430419881271afa30ac3718703170e2124646880f19c50cc62af8527011a27ec1d8841b03f643045f78331185646bc68586e29857250c79e91048663157c293808d13f607a41d8841b03f643045f7858f07f64f2c07e8ec917a646bc6718cd91286096c76982d7066221ec47d91348763149c2af81d107622fbc862825f23210ec6293855f011a27ec0f483b119c607442c783fb01fa30ac6898c8d00a6062c155800d0dfa0c044574c2b83fa07e48d78c2a876320e41d84ce385c649d40fc86fd1857049c76443b18a4e02344fd855f0b1e20fc5e986e322461c041d8906097a307e4166919096532be44bc4a85928645e251dc703052a35043c24a0fa1822fba404c43f087a346c34c9045170d06460a181908cf30a443308f8f133610c48b8448d846244646364481832a4a0c873429b848a090c0e8825383f6106a089c6e11c9503f6089829b01fa157c04689fb04a602ac24090d2853703f42af829b022601740f4808d13f610045b9858f048a10fc29c4481848607ec20d843f0755094e089805d01fa157c0f4829b011a27ec12985930a72110493542538226278a0e0d033122d03f608989670226436c3c7829b03d21e043ea87830e7a157c02e8511011a27ec2cb921b0b26100429c841d1f222664424896f101e4c944e989d5126e094c01b8c9d102a0ef445b81c11b960d8c26880fd074241441e441c192f22bcc57b89f9038228ec07e8259051d094e3ea81031012094c330848d010201d4944429b811a27ec14d8d8b03a2148c2408d13179e043c69f448183f20b3468e82a08537044c04689fb053612040fe81fb03f2106c68e81d10542097c12d8bcf22951206089808d13f619e45c38bd123350a6e04689fb0535094e3e881030cc2167432e902b0c0621243cf867f0e322af2089cce304a602ac3ab811318de07a2129c11303d2338c3e8855f011a27ec129858f08020ffc1fc84810a22040c7c7902b14ba372485489a90752198432e8c9505d61e7c4bc8af3150a27d451285af25be172438d8c2a8903338c2af808d13f6094c58281fd03f607e420d8d1d03a2448c12282a1235e0c5e12f8bee84a7044c0f48ce30fa2157c04689fb09e2094c18b858b1332120414dc29b187112064b787d10a7210fc5c382450e7a21244078c50862f094c2788ce303d2044c2af8d67020612040da816b1b960c5a240c08d13f607a4129855f1ace14e421f82450e7a2e1c0fc843d082a044c0818ce309e21f44240816b141e2d748e94a0f83fa1a6430d8b290f0a1b3477386df108223fc89a4481883a105427884811c02346a240c1031f22372485483a90cba3e3c81582eb0f3e350c4bc848115e6254c49789f484a7044c671808d13f60ffc1298b33078607ec0d68243141e05b2671c55f1d1e24946714d43979241341474ce387fe02344fd8ce307a6044c2af85931d422d249e38d4318713a8604689fb0b2613c41e981e90fba14e421f8fe9170e209c4cc896f18a1338e67182311d4224947a74f0ba78e3b22747c08d13f63a3a750c55f011a27ec0d58e8f924a165a671c09d1836157c90741138abe02344fd81130d923b84747809d179e06940cf8ce3142e0b8c06e8ddd1a8a1fbc644870b0cf5338e08986c903fa338a747c1130d9202344fd83d319c72d4c7a641138abe02344fd8113199a19e4582cb8703a6073c5e88c1b0dc619f641f92748cf302745828bce822700dc2af81e9011a27ec3ea81130cf201a404e80ab179e306c3ab80b50cfa07f40fd841b083a181430188490b86203c40882e125d6091c13486e30dca17d400e828f09e214441ff858e8cfb1d5c5ef82e28227044c79781f902ca338a33cc679035a306c007813908da1d5c2af808d13f6163c2788c4b03d21f5401b85a31092203c408867d166607ec5c3824324e21c0c7ad467d8eae1f547c8899b1f1e3c6c55386051642010c609467983d21f5401b855f08020ffc1fc851111de3e444cc8a5d1f1e19f40d781391836003c33c84d11a9119f601b81a30d8e1d5c4248c9d101e1e6c40a82e1154e091c60980fd0cf9398e40689b29bc337844384e238e060b526b3c08d13f6163c8c6829b85362b046a1c1fb2556285a0f4c9df03d12cee0618b3a97a3073c12f8a16960b096c50b4a0f8d9a186a4dac03120c118665f7910285af060c94b8d13170e090c20d81d3160a3cf2094cec702f204a4764426b9912090c6cd81d303a20034371841b23b2359a0f4c619011a27ec2af92950b263a4c29281fb17a21b7c6ce873d03d21f4c5ef808d13f6157c94a8ea104d6164c29480f723ea0b5a0f4c61917a21b8404689fb0abe164c29292951d2607ec36f8d9d141e1e14750826b136a14a41c592b9181643b45c381e9000e00242da8d4305ae33640c187b70d7219ea6a1c7b3106e060c6734bd1941e3a84135808d13f6157c94a85930a523a4c0fd861924e2203c95c93dd170e) (ReplayFast.packedGroup 6 0x155e4ca89990de21f7a1eac2df004e014c1db832901c612d41fa8e971ba60f544309123196235d48c684190a7330fc773830911263a9a1eac02700a60edc1948e9713ca0fd46e980e3096a4f3c0348c6d07aa15546ba8f0d20521fdc07d93d287ab009c02983b706520fd416f80e3096a46349e58c3f01f6065c0a493d685bf009c02983b7065212d43bf8c0b1b81014e029877f124a0b7c41793ec85bf014c4928e81004e05243c482de876324947a683ab90de0e664158b9a8607157447c8b070b250b7e029877f1ce20c0c16f84b90c3a3702181c0530efe49dc4928e81004e3a943fc852b10d620ac37181d31a620aac05783b523424e4a16fc0530efe009c0a489251d02065c0ca919f212a01a403680fb01d200144fc8ab11b82380c5478a5508ee27ec47784c305be21dc31288f10d2220742ea42df86f20f2c19d8d07120a22145b185a7129e1c5c3af42d98b6619ea16bc7f71d0907a6491910a80a7009c9948052819b21bc43586cf0fe902360138c3b0b0640a2029c087004e3bf44928eb7010e36e470140278abe02344fd8053124a164c4198027019a21ac9468b3303d2106c21f8c8903fa238c5a94269953e18da098c24307a6094c0fd817108363fa4134882705c103f60a28b4a80a704c4066802701fa02344fd82d705b203dc029855f05be062c3ab824303f62ccc1d542df8abe014c004802701fa0b6407880e501ee0b5c0f48131019a02344fd86a306060b7c09c8ec703f62ccc7c483ab0e2620443a692fd154d0c0e04689fb0abe07a407e802702620b6407280f106061a8c69e805301ee1f5417182e103f6091c134841b16661b8c20e861907561b9403481971d72050c5a78bcd262e0a2a181c55f00a6002c07e802705b203dc09883f11c060dfc0b88ee3137a2632029c55f01fa009c16c80f700a62ccc16b808d13f6033412980af0eae0eaa029c08d13f603341298027082a155c0fd8d9b1b3a003436f80531fdd094e121941b04a50b6607e819900d2033404689fb048a06e401381e90faa0a4407e813100f201b403480cd011a27ec12181fb0836506c05a89f91472021c0fe86190f1e09140dc802703d21f5427e825905110b5e0138b3503d104c60988f0f05b2009c0f482d71a662cd216bc13105ad0b6609880cd011a27ec6698242826303f409880cd004e07a404689fb0a2203dc1818243048a07ec0dc841b083a506c05a83d505b231ac1cc814b075242a46e58193032200541d843d581fa009c07b90dd03d10e6604689fb019a0c0c122824303f6106c0ec81fd01fa009c07b82d918d637744f6886b10de1b3c5a9430381fa236c0134131819a009c07e81e9011a27ec2ad83f50b1e04c429c843f11b60912098c3f50ab6033404689fb0b0a07ec61f83d5048503360f4873d004e0c0c09888b5019908c638c8aa68263033404689fb0abe04c41fa83990462161461f931b07ab31b40b8837f07c508c606683990abe02344fd813107ea163c0f4873d004e14e459a8d4516220f541188c6d13e6035466c43d5887a0d321ccc1e90e7a0c0c01341318e7a009c0f4813106072cd43bf413183d21cf40138b35019a157c0f480fd0e7a009c04689fb1a8a2c443ba81310732106c181841d0a2203dc6e48f91075242a40c88115076327e44f88af3147e516417b4399882a07ec66c82e304d24a5c0c18399170d04c609882d787f6317a098cb110f1e03340f480fd0e7a009c28880f707523e447c78191022a27e46098a39144e4b0468a828f0fba4c6208ac07b00461812066c1e90f02009c3ea8c1480af039481e402780ae157c013811501fa07a404689fb05ae07ec116841b18720eac1d88bef0ef2097c41c82a1019a04c401888ae8763157c04689fb03d203f408a802700ae0b5c0fd8c39075608b4182841b03f207f412787851d9234bc38089b502610b5e07d873d06aa43043e88bef0cba198451d88490b3a203c3cc8c2b23e5015e2af80fd004e1cf408a81e9011a27ec66683550762163c2c980570f822124407881105c633649698c09025210147e3405786aa430486d8bef14761cf402b86e50daa1f3448390b70dc621244cd8993129a107c6a0883f0e5613ec4b7845304b60b8c4ec8a6507aa2afc16b882080af430486d8bef06aa1cf4615860500ae172c3014057a182003c01180f30746064c1b0813919ce0b8c12d8727108226f400686e30296358c3818057170d30ae5f7806900f601bc5c38a050e063a6c36d4a3ba1822fbc05a80e71476064c03480871a322e1c20d81cf0e06003461586e2947704f409f8c0887630d5486090db17de1cf42788a3b170e01a43018605184a1bbc1d885cb01ce064c06083a48763008c1d846ef8dde4d1a612c7c1184a21222e5c5f50b961c7c5408fd9164d342e90a82e299c731b45c343b181e60ea21aacd451b8a2c42182cb110ed2097ca0b40278abe02344fd829b022a03f467181fd03f607e46668229083630e48c68d0b004e0024698870720c20c141aa4027822a03f4013800d1d9200ac1d840cd84b60a8406682e09a171b8c12f8dbf054249d4066802699c702344fd8c8903a60a6c1358ce310721b8a671c08d13f6366c11f800d04b6350211fc29b001608fa135cc8905c633645fc8053052a0a5c764411581fa02344fd85270abe163c1fd826b06620a6c08a87a71912)) (q (ReplayFast.packedGroup 6 0x9ec4ef81d1033e1fe47a681a90555067e39e87850e5a1ca45c38bcf033e06940d58d3105423a8c1c3881918c51e1678b87010f091cc60298ea50b06160461d873d07f20ffc20089df004e09ec055877f076e344c398894711c10ede02983b70b1b355401b43b7804e014c13d81591d390ace4ef8804831b2d9466a40b18aba0612029c927016206342c6802700a6213c2ae880f10320612058c58d004e014c0588329076e213c42993e7102e0ca40ca83b505664efc55349278b1a009c02980b1065222d41db48db8cca213a45ac3b5058122be646861e90c3234435646d591ae2d0a351c36711d20f322c6c0b100a62d1c43e858d004e0ca45c081988c3b078c49d8b652855163602980b10f9e1f0c0138329076e0ed425cd3e9154d0ed60ca819900f248b2160d3e9109e214c409904a84af092c1434203828204ec5a7418d804e02c40c5c3291b4102c6013805304ae063425c90db0316278c6b082030ab230ec2c0861d03a24f4449c82450012002c698896d06ba02c448e840516ce2eac46c420384ae063425c818b13c6358486d82c10b26149c29184051b860d749298dba831706340c589e31d2d062e2ae818d0972278c0c585230b25062e1da818d09724f2c07d82c101c6095c86d8053004e278c2c98dc3187230044938dbb28524cdc10192531c822d944218009031616341e043b584ae063486d84b913c615742c982c10a46370c0cc8dbb00d2494a160c52b23c906360298027031a0b042ae88591c060fc423b89fb096a277c1be83b5024e04b472988ff20c90ed66d882e706862d941858cc085830634293802700a60ed416084b5076e0fec2c780e3187607446618fe522450b060a38da11dfa4dcc55093e927ce01b41608c6f212a412a160d3e9028e31fc05c86d5208e0b049858a3503e90ed60138053031a3a941fd93e90d46214c5f487cb07691a8e013805327d2063475283fb0e9a0ed60a38be9212a2a9c40987bf109d06360298027031a1a8c3a68741076a3a942028860876b4f9c36d83b5154d21862ae802700a614ac4ef859313f625fc43087bd1a4a213c970913290c314ac2ae89df0b2627ec23b910b1206253c5b287df92523a32351c05310a206340138053101e204c3ef852b1d4a277c202855d25c2164c8b089d4831b009c0298257076e039c07988610d461cf45f7885310a2204c40b8c05140a1b6c9158605031a42ca430c027076e038c0298c6d1a662ef48918f0d18764cf409c814725fe0fd47fc46a3804e0edc07d80e3096a014c12b8245273e090c0e986e304061ccc78687bd122a29ac7938f7a8b1b1ae42ec85dd0dc64e4c2d980af0c7a19ea1e0c6b9221a02bc006817b28890ed61e0922d032e0ed40ca43c18fbe1d3455380791e210b7e4fa8ab684af0b7c013825713f6127c2a98989078204e40a3814925fe20d44ec936b13aa228c2c68f408783095c4fd851704ca014c16f84b507824dfc15343c18f1e1ef43f588530e9a1d0484a8aa684af014c013825713be0f042938859028e1a8c1db83fb01c6163c2ac8c3b055a1fac89148598aba4f2a351c52705be009c029933d15424fa4351885118de1b5640c866511f63cea351c19501c61e3c39e874d048a090c55381d1039e425492687eb054d0f0612b89df00a6009c16f878f07821f7c3a687410da90f061e0855d004e014c16f83b707ea038c07d918d0fd630fc2d3933d279e1cf408988588b4f04e497f83ea8783009c029878f05be095c4ef83c1076e03ec3f580f301ce038c0a3933d1dfa4fac9f48aa7182600ec03785a70e7a21622d3d1230dc2009c1228243204a073c106826308de0a9c2c58d6a8783051c3ef874d0e821b6c77e819526e60ed6036915084af009c12b852b0fda3a942c9855d1876448c07183b5080a0eda12bc053004e1b842d3861d0ab239cc2c9852704ae0f0407d84050332394c034883511fe1a8a12bc6e10b4e18742ac85930a4e39cc029802705be1e3c12b87df080a3c4c3a68741154e1b6c788907100d21ae4121847320d9095e37085a70c3a15642c9852700a6009c16f878f076e3a5c07380f3028e4cf412181eb08e62184428874d0e822a9c36d8c13147a503c2a382570581218640788191e4e275a351c24308e6275a2d3c053004e0b7c3c7873d02261a8c3f585a70fbe0edc071885990a2203c40c86390d7219ec30391c68fbf214442988170f9a1b5636d8aa71e2201e4036922d1f622812351cc6f00a50f0636a802685bf009c16f89e30d460f0436ac3b701f616522c2c9e30a561fb44be8d8287831e0c04384b900a6009c1e0880f10323bf42c246a393c612e436f86e10c3a10542ac893b0b2636ec295461d804e30e49378c0285bf12e416f852b13d2164c30cc78d18750b7e3f584b90dbe009c02982df13c635842d384050aba164c2918dc31b760f0440788190b09169e293812d1c8916164f1855d11fe164c4eb8557927630e224cc3eb01ae0f9216fc027076e038c16f43d59e222a9a16fc7eb224612e436f802713c6358461d8dc30b2636ec28b8c3917b208b41a7847480a7009c02983b706523d4c1ae802700a60edc19483d5124a12d4071859501f61fdc8918c3b0b2630e4225852b158a13c478380f301ce0b7c6e08ebd0e7a1e0442c878f263e2d3c5028a6d1572155c4b789d31252254c4a684250931) (ReplayFast.packedGroup 6 0x1d4443586db0f7a2034286899a8a2b34044aa8ff5020e2034302859d0db513a6013802500a609ec11a81e511de05642558a03055a151c2a48d010d2a1714274946710922c643e68ed089d3079411a802702b223bc0c4802500a609ec34a85c50d26280c25589250d920b14478826518ea1d4457344ab80a6009c40d86930c461e4c364849fa8ce2122156c189046a0094013805304f607944778159055a519c3a889250d922a9c16282651f690ab60c4802703ca056411a802500a609ec47783cd06c60d941e786a3055a249436482c51fea099464a42c580a6100473a42ad90321b3442486930c6a1f3461941e5846a00940138053006e1b0436187d103c908d60128053058a0ab401b87d1046a214a1e1c8ed111e0f3a11ac2c5004a014c01b87d1004e09ec39e9467015608d48bb861f1162166c1e186210cad0f0e05588fb0bb61ab4358883b106a05a49c942ad83120094013805304f60ab4200894711bd0ab601382c5103223bc0ac802500a61a4c31082ad024649ec1e142ad858a014c0db8069055a02aa1e1c0530cd6009c162881911de05640c4802504f61a4c0718d1d191a048c5fc8dcb007608d43e886270a2a11dc330801723310b167388f4d0ed24f1a156c025004e014c40c94671d461814424859b0fa219ea0c4c053004e0ffc1e1818925c60ab4090866b1efa3dfc36842ad80a60624971802707fe317c40c88048313014c1ff8c5f004a009c13d8189049f1f54255418980a6062436383ff004e09ec293824f096a2dcc2c786971875093e293805307fe317c01381890d8e519c01b8819024a009442487bd284e51a41538c3b239a163c27489fa83130f0c02983ff18be0094013827b0fa2093c1568477031223bc47486c128ce42dc42491b916c60b12156c0530242149c1ff8c5f004a163c2ac82ac849f014c1ff8c5f004a1f4401384ab04f5062601383c300a6093c360815907fe317c40c849f004a1f4413d88f10d2a1a4c42492df03aa12ac311873d0db6104c0908a5b151e06b47bf86d1031200ec02d85d50486223c4fd84c30b060f2a368c0530242149c1ff80d501ae0a840e88c3b239a12d42c7424f893e009402983ff18be009c13d94670d9a1b442938121035a2b440b492b728d21eb45d5824f2725127e02983ff18be00943e8802703ca02aa1e1c05307fe317c1e1849f01562f3c0888e650d9a1cca24fc05307fe317c012802704f6127c71b81211afa059c25581b48787157447f83c2893f014c1ff849f035912ae7c48a6b10321b0224fc733093e009402983ff18be009c973816e893f014c1ff802510b2149c09089fb096a127c255837d1bfe2d94660816722a50f0e02983ff02de30641be837f13f62f3c2c783c3287d20167c480248e67014c1ff8c5f004e0144a338037103204940128f8910921ef465845bb9cca16ec0888bce8b0703241bc438f80a60fe4732866b02ce3472132c59f1e3908d602984b50802369a0f4c05307f239a20eac74d0f9621220cfc05316e6009c13d8b87048607547ee8d7508361cac620408d94b62be2028c6c71cd10096029819f004a14ac02887ed21e607a45e782a5048a09944fd405180a63a9402880250a560fe41ff89df011a34942c181d1052e30ec2c9847713f608d44bf84ef2266233c1c7800b01ae4a9439989d310761e1644983bc8e67009c029827b125224fc4a983bd28ce1b022c1c0531d4a009c13d840107fe067c1fc85831a0632240348bcf08ee27ec05a84c32331160e012808d1a4a14ac4ef80530e661ce41008d1d0542160c89289d28b070094029808d1a4a080468e87370e663a9401380510f7a154c61d8273070e41fc06a80ab0356519c5ad8c62811b009c029827b1d4a0094295819f13be07a492782ab1a621e144db8d1d27a2240c10084770b06253c046892913a507a6013805304f6009429589df03a230ec2c981e913f51e1602982ab034a340a046c0531d4a009c13d8051004a14ac0cf89df0dc6210c0e9808d249e164c4db84771206253c7938e1680a30094295819f13be014c75287f924ee39c443581a910563b541554025833e3a9439880250fca49ca012c0531d4a1cc40cf802708020fe41ff89df004a3174437886b0dc63d6436586c30f7a1c44081815911de2b2c3308cc9061e44b464e86e9198e0aec028473180a6009c13d840107f20ffc1db94670e9a1d0439881030fa60dbc6e4891510262aa44fa86db153228ac4d4865d0c6e29941b388e9061a15241e44731806e20640ac88ef109e1f0c4fa84130d261a5454c8a8f076323cca0e8f1f0ba900960cf8053004e203c01283b728ce02ac1b780370d8e210c36e8f5c804b203c0cf80531d4a009c20083f907fe20bc1d8882b02b223bc36486cb0dc6040c372869311e21a5431186270b86171c2e28fb716ea2b2c5568ef11bce02041418024833f014c013873d033e1cc41db8e548e63067c3938bd313be009c029827b0a561cc4371897d0f663a1a398c70103a6493c4db419f8e7a014c752802713be067c4bd897f12fa27ec58883b70a56164c61d89c703a2493c69288011d461cb43948819170e06ac58e43b79aaa0ace64d8036833f1cf40298ea507f20ffc20089df004e09ec15985590b02067c1db8c5d0ed23d64470887b1186345a0cfc2b30e62014c75285830b0230ec2ac8553004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec409c81af1e060284772825b16160a9c2c385811872162c4b68473142d009e0128159004e2064477805319de067c4b58d6107fe0f0c428874f109e0ec634a86930f26104c5538a8f15360ec21e1c74310a1067e0128027103233bc013881913c635841ff8851122a519c3de87d1033e2c0c885895b11c2230c74642ad91862d9a0cfc52b0b26161461d8777123a25b40bf89391a49014e2008053015a058c0138025103239dc67b84b713d236420b1c1230d8e06da029c027103225ac012402780a63d4c029802702c60284781810f0d962b3c06a80d7033e02d4477806902b2009413983c31ac1067e2938e2e82c7009c01285f302c61b240d3819f0a4e35844928e09196e11a423087e70982105c21c93d4833f00940cf8d6082c7009c01285f31bd206cc09081630245014e01381a503560ffc20088ef00d205640128273055a3c0c05a80530787125c8cc43b993da1df4438438f924a3a02156c0250be624940b187f710e221b491388250e0639020b1c025033e014a013c159004a009c36486cb11de058c20083ff0112280c0f2824f1cd61b6a127c273046a093c23f880c84e7151c5ab424f86920d1c17682eb061a35242a3880c846b122c75441e58c46206c349419f811223bc0ac84970eba43a475c8ded1ebe070c127860482c7009c47786cb0d92056401281631ea602244928d61092e1d747af81c3046a352407785472331058e09081ad02c63d4a0c4c4b713da16620b1cd610242149c01289251c1232dc23484610fce130420b8439054203541394027804e0ffc09081b6804f06240138053033e079449281631d0509ee1768c9483cb347401d812301c600943ae81e4849f16746a491c309b108d601284971bda3ae41a4910705d632dc0f4c53b1a910796012808902b223bc4928a03159618143de864f10da203c349419f804e0094029849702b223bc0cf875d0112280c8748eb91ebe0d1c64e90a7079a151c7b78952833f0624492802502c621b443889eb0ee21ecc15382a30a46079a0b1d3c70fe61fdc3b2816310dd062608d8f7f035d058e39793cc80a72d349e387e710563bda013c4011ea50096012802700a609ec0c4819f0a22058c0f288ef25ce24940f487dd02063e441d48dc921521974330902b14ba266c0118623121225e45798a4313f228947a2818705ee0c3c496889083d31b2478341e580a6058c0cf80250312009c13d81e503aa093c36441d58a2207520f2c163004a06240cf851103d207563ee8103074a19748e8902b019213543118979011b02341bd4163804a06240cf851100a600dc081816307f2157447f816f16ba30620b1c189033e014c01b8103004a1f74288802703aa058c3988925105e46243c78dc91f2242a432e902b12f218dc54e8af682c7009c029827b004a067c0ea803702c606d473381b300d202ac06983b9124a20bc7458b6d18c5058e0138053004a067c0ea803715a205a40b1809d1efa00bc01981e513f6154c11a8cb7124a0edc1dc8e88846b27ec2a98477004e014c13d8025033e07542c484e1046a0ab474483b6855b20bc3bf886e846b075401b83b9105e3a2c0ffd0bb13a507960298ad1013a05a40cf8189004a009c81b8ffb187610647f141d5806e1b041dc86c2833f0ab425582ad00a607941fc8e5b124a0e3c0138819033e1b341e18452833f0094013805304f6067c0c481e5071e0ab411a814f02aa0fe472d8925103204e42ae80ab00a206b43e881d501c607fc96f86db0cc211dc50280171ebd0ab60f2805307f2396c4928025004e1e3c40987c1093e212439e94670156014479280e3035a059c48081612726073c5d58e40833f014c0f283f91cb624941c7855d055a1b340cf449f80a607941fc8e5b124a00943e0802710260e3c24f86c0846b08d4255c05303ca05bc1fc88ff1ae60c2c72d8925004e0e3c36094670aba306401280370fa2062413d8849101e205c25589070db6145425a84e92371145602981e507f2396c4928025006e1f44013838f0d82519c424880f02de23fc6b9855d0b1e4634278847109d726644b789d889d324a44a489d9068e234c2758075010241d41c844ab93262c9c4b79366846b079402983f91cb624940128189004e09ec40c823508a61f4496f81d513ea2bcc16288e70c4a1a4a229c02700a607941fc8e5b124a20642ae802504f60144a33819f164e25544248453020e1f3466586030b864ce20cfc05302460fe4028819f004d08d6013805303ca0fe472d8925103208d41e1419f896a2dcc9e794190b1e240428b9469033e1cb476743c380a607941fc8e5b124a009c028946704f6048c012890703123a8ca348901109206b44c88069179e181430180b50b96008ca324235804e014c13d8025120e24140f283f91cb6249440c838f03121f4436692df17c208d4540865d0cae04042d742ad80a602ac1c7861b279d08d602981e507f2396c492838f0d9a02ac01287d1004e09ec48389051032062463a88eb0d2a21242e8888f0e7a252c55693cf05d60d0a0f2c0250312009c029827b046a07944778159055a1b1c36587d11032075434a869325be23c431189f515e60b144828c75078615242a38d00858b264c4cd84fb12f10ab60c48235004a009c029827b03ca23bc0ac84ab14060ab42a485471a0213a44078819124a1b2416285150e7a) (q (ReplayFast.packedGroup 6 0x135415081e7000e34dc10744d58eb6047c25b8063034b020c911410982121d6c08f84b700c6020c0cf8b0304ba128461c870924460a82084c75b023e12dc0318083033e2c0c12e84a11872488c15340638eb6047c256819f1b16373c581825d094230e43ac873d021236cc15282a703ba1c2c68e81a50352285c031861e82131d6c6fa8759029a047c256819f1b16373c1ff8b0304ba128425b84770e9e1d0c3de84e91d9e2eec26a880f021113a649c883f13a6261c5b344d992fe34942d6883f13a51356477875b023e12dc3a7874309b2104c5538a8f09d10ab66dc8800833f1d6c08f84a118722c0c25684b70eb230ec6b082ad033e0fc41fc88fb264e020c47f86a124461ae47678db50b66237c31d867a833f1d6c08f84b70e66067a156c75b023e1d6439e82ad09a916b64ad89391e2d1356581897f095a30ec25086bd2266256c78b440f86fa41f208fc75b13c6103c08f8527251e355c42c8c8b033f49e41ff411f823e355c207875b13c61d645b3874f0e86135442787bd0fa21f047ef8aa70b5a05340cf8df48b5b020c83888051e221ae431d8bfa89ab047c6ab840f0eb21d3c3a1875b101e127c40c93e7029a2a9c0418f10881f047c3ac875b16ce22dc6ab874f0faa243c288899b13323e243cd86a315ee2b6c4bc840f09aa16b448b490f8eb21d6c5b38d57121e3c9c08e89890106066493c80f9108218ec977490f8eb6355c4878083196626264f18e04921f278c1ff8c8a823f1d643ad8b670e7a047c487495797720e2a487c9e912f60c0c46186bc860724ec49c89571e2d047e3ac875b16ce355c39e890f1266235446188c502060c0c08f89a91b923c943518a6486071d643ad8b6713d21cf4181411f8d7a24ec74989e90d7a24a42c9855f023e157235ec9e91b0a1af21d8c159076124ce3ad89278eb2310a31ac0bd0c69243e3ad8759114e2e743ad89e90eb22d9c39e80eb121e062c181490f8abe2104587449f93c6157c24f48fb810636e2479c8eb11ce2d62467c8ff23b621f2399c7590e66034497380268d6f156c9e540fd8332065c45880f301f9191647f81750c8a1ada464c55f280922c640887c1109d20163bb80e701e61ece8738c1300d6065a3bbc199032a01dc87347338e9e1d0c39893e7154d1cc66d08f1126e6039c99f46979e4a4b24330465f950216ba13dc235069209ec1a346379bbe460c3b293c68ba3325c9b1841a8b1b05140c9458b80de43ba286c489215a2c8a162c7dd05223f1433040d1823a11c4012814d006e040c3ee8511058a0344668833f230e0e947c7902b1e9222f432f837b1dfe139e5448a5881a30b140b783f908e2053401b86c101a20dbc40792e10d6a35cc4f185db0bba423419940d187f211c44f680d0858b053401b8025058a139c1b78d5510261a8a273c11d029a14447c88025006e1f7473c82c5169e11c40128925105e333c24b8c0f04290b160a6811d006e144408190a915ee040c6e4851119a225e4815414d88e2047401b802514220fe4273858d0c6e174434b87d10a1a2d9c42988b727ce1cf43a787430d462a9c57b8adb029a0b14271858b122e29941768eb48a1b4f9c28646d1820203bc5a7450d8fa21434351885289c7103c27146a38e9e1d0c554450d91d21f4457b8f37058a243c43f86610cae213c0778d8e893f164c0a9d337187105365748af7004a11dc58184c309c629941868549023e0f3c24f8153029a01f460944e385d214344cc84e307411a5e273858d01d604722e8c4e70b1a04740758d6d02da139c2c680370d821f4434b80950bba06bc07186a30e7a1742351c65d1092188460b4697801a157c335c84125a518de27389e28ba31b0401b80950bba06bc30f80e31a7516364f68dd889cf139c2c4c9251bb1139e08e8471006e00943ad849712aa240c5de885318de277c2a7817e88e3100450880ad08021b042738588866b11c4451833489cf02b420086c10b1a139c0da803314a6174430f89eb1046190430dcf270d59174630886a9152d16360128b770eb616322e5c8c9077504761ff811c8b17104408f89791252264c481896c81a3139c360816f036a3c0c068858b0aaa0f8c23185968b17139c360816f036a3c0c06880d3012a23fc1f392d90d61047627386c11c6a0474781858995a206d22c3c5dd0415161661c802513c6164c58184ad04ba0a9c150820f0e12001c0f34515879e13341e544e9950e1d643a7807100fa2ab460981510d261a4442385d510e60c442d783cb0176196225ac7430e9e23bc24884d908262a9c55484b5151e01c403e8aad182605442be857f0d22459c29e85d514ca0c44213834289b31efc8da44b589221d0c3a78aa90afa15fc2a0853d14ca10a4213821d0682012c4b18cac895709746c3910a821323bc0848aa715522a1c255862522e912ae32e86570202386a084c6231e4a1a4c32b80b70202055c7068108893f24cc1a344739fe210346434453804a048c36384530f7a3b3c424873d08e6306c0d78f03012a096c2af8c1b041e082450b44738d8e02842da81af0c3e04e488f44538d8e048c1e181af0272306c34985b513710f0e2368123004a01a478180a11dca096c0dc8b0b054e161c2c085231872162c50b81e703d611cc381896d092e1d6c111419f804e11b41ff86c7024623bc0128cef10a2213c39e874f0e86) (ReplayFast.packedGroup 6 0x865d78267091612142448487083e107423b8781182e2dcc02e824513c250a449c802109b63af2010c7dd004130ae4809418982f122c2448487090a107c211841d08ee30ac60b89e10f02301e417886b278e24e46034c17883e108c60b4c2b93c2300c60bc0f92751300e3c08b770d9e39bc5a644dba78e4942133cbaf091612142438425083e11dc6018b7307a6099c4138ebd0fba266a133c41d0916121c6018489175e1e0423b848516e6090c0fd841b00ba091460a8421083e0ea407181030f4e073c26d82669807122c23b8487090a12245d78781182a300c07180f901f6409460b92810f7a21a4764851b17d60a6c0fd8c0b0d9e4462601c421083e0ea46018c17891611dc243848509122ebc3c08c151bba4a043de87dd204a049c0e981c69807122c23b8487090a12245d78781182a107494087bd0fba300c6004c15812e07e41214c03a04a049c764851b17d60a6c0fd8069205e4462600d415091f05dc2474baf884a107c93f4b57802e2822247c1712049122e210841f083a11dc012848f09162d5c5d7802517b300446374baf9b1627b42cb8cb9175e10025abc025091e122c5ab9280979b00444294baf81f60ea25abc7bd0fa21f744f68e9716ae2ddc5c0c02516db021477e4b5793da3a5c02986c31f2d2d1e8f38de0964f167c4424b198b861c4c3014b0b868e21e418f859f160f171c3004ae7992e482a55bd3b106892ac6080905c94532ebc5148e92953f04e40ca816e924f01fc8c0475b802221423acc13f0d2602f40ca40a1927214ec40394328023249c3ad80110eb22ddc5b380a111a9249e3ad80110eb2173449380630eb61d6400889db16ee2d9c791849116ca078c2be8d590a7613c428291331a4a05fa493c75b0022249a54cc9d120ca0f9449b893b066512d680b897d1611028605080630eb212d23a7c5051ab11d0e2018b768d47048c0d7411f81ea4a12008c11f0faa1d0c7ef87d100c61d643ad86a3152e1d3c2838a2b00222dda54bc48708f62032351c0630eb21d6c27b86a294db1b1c09183f70365296e0f6935510191d3e03187590eb61a8e6ac8b76823f047c48a80a083db11ec805411f823e07b4351806301421d3c3a1857f0af622c4243847b09a2299a351c0a100c613dc28188b10d46299451dc47b203507b608f87590eb628ec4c7884f1bf607b251dc11f00c615fc2bd848708f6134451cca5f14ea1532008c08300c61244050849b032e06646ac88b1016e31fc27b85030d460064008845b14c927ee5be8276823f018c05087590e9e1d0c3ad89fb023e22c451c8507133128e636d8a39147611ec1a089989477126c5bb887510e6020c0cc8197016e3e8251ccb77092228ae2bf857d068215042a18a1c944b126c0cc819500ee04fc5a74a1d8d8e0fcc71e434189ee140c40640118022006c1a04a17801e00440cb86c7015a306c7f9411f81421d3c3ad88b10d462b6c08f49fb81421d3c3a189fb11622aa24fdc06301421d3c3ad8adb109e206408f8993133210ac43f888109e2141c27b8a6508f619842be80e30a76150422a834316ca27e61f78fd111ba0e042e58c1905fa481224dc06b093527ce47588e713fd271e32e8657138e195c43f8992938f03d42d749b989ee4a2a3d9cb7d03091dde5f38c348d7b3c9c4ed8f148c2b0dfc81140eb8eee03d407487b281431d6c3ac8b770142020c031849101d6065c02383468997203c0c2411f9326047c4cc415d82ba213a0f6c8471326266c3cd84cb0d464a620aec6610cae03d407486bc81d702840418063092203ac3a78743032e06649418d590afa02dc60984c5000a2a9c50e87bf109e204c0ae8541078a2c8c2138340814307b439e875b0eb203ac36080a1000e002c04a85dd02d2187c5b385bf0dbe0b6c407884f0fa2235a050c75b0eb207b45bb8e370d820284760861518ad243e29793648c2b018c24889628143243c3ac86c101422b449018f270c2a1ad24dac4f11ab1263660c83e70d6a2294833490f8eb207b43ad80eb0fa2310a42cc91d202e06123d0c28d1cf20ea4330865d110616bc3d08fd683db21646ab80eb00c61d6c4878db903d924ce0808e7e90b321643ac80630eb62ddc0f6890f80c623ee2838d5890b31d643ad938c8e67030c35ec799169503ae3ac875b006e03ac35e8aef0e66480435447338eb200dc3ad80e31aba2dda354c5db0bb2177435c8ecf1a5219ec2d985b510fa1b8c00688c504c61fa435487ba8d7b1af407580370eb21ae43ad8b7716ce020c93c863b15a623fc88686ad0d62203c0bd8117001a16d49a146bd8eb21ae43ad873d16ce18ec35e880f1db230442d9861f0cf6230c76146bd8c76186a32fced918c5047e215891680c7018c0cf80eb8eb61d6499040638eb6047c25b80eb01062b4c03143b1917e18a41d18be105d6197a0cfc75b023e12dc07580832596018a075c063033e03ac40c8f89076116b65b284d4876324cc3ad811f033e03ac40c80630eb21d3c3a183b1109d13564ea8c652266210a1d8cb0312fe12dc2508e9310321ef43e9936912b6235443e8e8d11ca0ec447e40eb833e1d6c3ac811d01a203aa107c93913a5067e3ac875b16ce1d6c08f8b03095a362c4f1898711864512084c00b02be083a031c11f00c61d6c4b440638eb6047c2508c39160612b425b819f1b16097403180830212))) (q (q (ReplayFast.packedGroup 6 0xe2c012808901622ee429040b1805a0e2c012806319364a7c058402d804a022401687af0eba125c08a803711de353c6ce8ded0c0a43ec7fa895500463c6c7ec8fbb12e218bc54088c106e22f9a08ac02d004a49e401287af092e1d740168089042204546f68f5f19aa329c3018b6312a642dc2d8871f15022a344f88da70bad084601287af092e1d7401680891aba2a846a780e50036050c113822512aa28141088a8b1fb1045615980250f5e125c3ae802d01121fdc0968527055606e41118d9d19aa0d243018ff516c61c840fb811522f51ebe1598c2d056600b4012808919661482016c2b3004a02246c7875d092e262401b802d1ebe0d1c3028bb7193a2d8c4a990b7149616c2016c3f9006e1b240128125036e06cc6c385f3005a13ac33d88d9163e1b8436f87af0f16143a4c4c0251b1e125c3ae8989056602246d98dab1a3e03cc7888227046a42dc6daca27039936ce1948d1e9b57009424b875d01121fdc09685271d89363e1598c2d056626249948520931300944c484970eba02246c783471ebe18143018b6312a642dc5db85b1009e292e22e8a8114960c7a6c7c0251312125c3ae855b056602246c7822512a607ac4948925106636a666789d29b1f009424b875d0ab602243fb812d0a4e4f2c15584390372130422584651b1e088c1a38c9d21f6332c7d34d8f942a47b24c4c9890566360c4f685210ab6009404486050c0632746c74da781ce04fc0c94d8f9a560664838819720ee03dc0798a8b02722d3c3fb9035229a21d46ee86e50b61262601282b31b0627b4044873d1a56066407b87f725d10ace01280631b1e369c4c482b324f200926d3cda71cee00da6d3c49701124acc6774989804a363c03182b3004a018c0448231131116462c8840f160536761868daa8e1704b415382ab04be192c33d870b1bdd08c611887c110a5363e0128063011221443028603166a214c38c87910f9a36746c780371e96065c6028231003a02dc63f4d8f804a018c04486030e32203c3448aa11b1d367624b8ff50dee089a6c7c55f004a0224302909b13c635842c983ff187208d422586f72062087a6c3c3f9036606dc01589009b0b1fdc3fa86751b0913ae0538d8709d619d65a987f70fea19d433787e3065214249af87ef162215fc23b8d3504861cdc917861e8fdf14245b444eb814e1fdc6c387f50a1219bc3f78b530f7a37742b6847f1e7623f449f84ea9b0b14246c24d87814e1fdc3fa85090cde361628e8cbd26bd029e3378b530fea1fdc05383f90a3a00942ae892526be39ec65b8ac51665360e4f68e04814f19d433787ef0fc61fd43fb8b530f7a029c334c7f70fde360c1948f05004a19a43378b531a3e2a7c3264d839e0a364a053cddd0ab6009405383f11b6223649388209166638541dd837f04e234dc17040a78ab6009428880f708761cb439b80a705c2091c14640a782e2347c6ae80a70c3d11fe5a987e30fee1ef423f4d7d851a0e944cc87a3018911fe07b847f0afe12549af447f962207f45ed8cfe862711fc18983469acf0a341488cd11f152cf64618b3d16cd0806100809700cd355e57786b90dba1ab4407875b1b25231641d8b3885cb1b842b6927503fa0b921f0c937127217ba1a9c8ff07de0f84636837f06a60f9a1f0c8ff13f60bec25d83ef00ba355c5bb8ef3070235b460c856d06520f846b3806f03310f8647f83ef097627ec17d8ef3070230646ab8b77105e278446288c71e2a0f826b6c1271ad714b42e54d6787020fbc17d84151cba3fec1dd81b9219a04626abc323238a0f9a6a4c9d1177e4da26a1c57f0522108c10c40b985220a2c05c84cf0f3b1e745e44d3f976a15049a488370a1215fc69f87d51a8610944cd4d438a1215fc41b9349176a150469f87d514ca2afc429884f22b61cfc69d88209a7f11dc41989e10f0234ac454886b0296417c550841d14d134ee69d87d5133134ee3ea879b109d309e48989f497871f545e18c271791308694f818495db10b400f8aec8def373437b8c2099ab0c3c03883468f6b23bc472802519aa1ed468a8d17031f020c1948147031d34ce7c28e291019345e41780370d8621bc4368d1717363484395897b139d345e37e8037004a034440586e10f561ea43c589cf0d661ab449b8da89a2b23bc68a8037004a018c6aa4d15804a1ed4041832903311ed666a80250abe1ed266ac025124a277c669c06316691ed6477884111ca4c944eb8ccf03e6002c9f781790f6a43541704ccf99b21ec42769270999b13f4663c24b0519330e3be89ed0fee1b1443849afa60e26ba658c195033204f40a1940c935f06540cc8eab106e04f40a191aa89cb124c24884771392124c4ed84771e2a31ac49b893b1962246c48e887d0dc6106c41a864113aa13944d787ba9963124c23b8c6b1276276c78a81e31e2e502c6588505146e2752660cb9b24b932c6420882f1f5e37f2635c9db1e2a25b487e89ce939325ec43e889513b625b448d891d1391317e4ed8f150606349491d49598ede436c692883512fa25649b44c418112180a118c19910a6214407387cd180a180ca098230986b0afc1618155103a2de2619ce93127615644e947878802165a269c95d0f0d031626980c51791305e0148baf9d8e44da41bc4f720811dee86d877b219220dc93a822d17a1136e88e811f091706540cc813d0b15) (ReplayFast.packedGroup 6 0x266c4cc879f1a01020601680b1197a135401b802d0162124c27885070a12049404088ad0d921fdc155896307e606dc0d98029120122b63ab8c9a810313540168507024a1424278803701021b243fb82a704b623643854081805a140c27b850709aa00dc05884930eae22b485b8b6312aa254c4c88849102220545f08f6f147e0d1c1a1808105f122b6016850909aa141c09284f107e6370c67d8c4b012219bc76444d5805a02c404384d5156e32f477e88ac84c71fdc15582a703a6073c3fb86bb1b2621a45888263222a389a26ac02d0162135465e47b18fee3c2450a8e4f17162c4412f87bb13761ec4862822d212d2c6658c944f15751356043802d016213c42838509025a13543fb82a70556097c0dc8caf1622363c6104caf810e124c6574c2185563b240e981d102ee1dae6ee941489ab1d5c42989911dd10ce67678ceb066f14ec7f640b1984200dc058802d067213542a2857d09220cdc6f7857b1ec23da440c84f102461daa26ac4d5067226c40f144d586721354108c1e30f1a08426f7c6c91be1135619c8c21006e02c440c89db0f1a21445b28b7d0e7a004426a89c9a86e272219ccc21016200b419c85451f020174674c50719010ce619c8c21006e02c40168c2d1032214439f857f0af62adc9f384850a7e398a19ccc21005a141c02e8339185908465be8b65042130866f78ce9016200b4550857b029214ec6104def99d202c46efc087005a373e55b8be909fe13cc7888b229a5713243cb8a6699d300b405880871dfa33a46ac802d0162021c55b8efd19d213dc2818b23154206648c5801b245933a60588ce90f022a840a488a993c222a2674c02d016233a455b8aa1260e15ec15e853f10a2438c4274ce9915a2ade2a18eb0915b140c27b80871646293c5508199028248b400d801d068a2adc18f40b1805a02c467488ad1b9e47bc6954dcf805a02c46a88ce8915b00b40588ce91aa202244564ce981620224016849119d2048c6e788011a5600446ac84f11d89373e0168ce9006e02c4616808921f6124400888b11ab2089c30285030ded370e19c8d5899d333a4058808919664d84159c011056533a66df80b1005a3564058802d09e2141c096833919231fdc153825f16de2f0a19cc50309ee0224248801119220d1a058c02d01620ce401b805d1a56370c2828dbf1d5615fc2bd9263090a14f44068ce914c9370e058833923be20040918dbb1712129c5608fff054637060e990c69a57279c6954dbfa73a078c2b689a1a18e26845844dbb9d920a9c048825f04ba2b2492b43398672021c0588cb318531e3480b8c2086730ce40438ad30162276c9ce81e30ada431c5b28b7f13ad271615582a5022e097c12e81f921b6456219ccbe9016300b4058805d1b7634fc016803711de141c6df89c506ca05441d083cb074a0ce41ce49c5805a141c6df812308063aac01b88ef246206b409c8c1b243a003c0e790ff185211dc4e28c9c9b7f048c0168eab080600dc4778069020e01d404081ad0aee04e429e8c2906ca46541d04c29a09227c461483a89b7702c4616802d0162017428380371b561f544cc915b0afe15ec2688a7b08f215326d5c56d02d648c46cd883f218e3b3c0e99253225e475a6cdd275282a12cc92940c1951a1a4c05bc0c1016e0e92546c0bd01920e92058c02d151a34fc54680b10f02021c3fb8d8f99662e2a69dc78117852a360588781151a1fdc5e1c9e125d12e2e35d8830951b02c43c089e1106615b49748b5303fa333c5cc40b1810e00b40588cb3151a2e2c0cc839d01e611e42428197106e4bca5c5c12d108226243b790db1d9e097c1518237045a08e469c4a8d816234fc0164989825a2624564851b14970974514cbfd1d9e0a9a4c4c12d0c5e3b1c6cd81cf12b707f41658ecf054518be0968841226e40b407ec52d1d9502c604380b10c5e08c40cc873f0e96039c07e462f8c5e2cd42dcc56d025a16e43b790db0f5f3b3c387c25f218208b4151462f8162021c016873d0e7e1d2c2dc8509032e288c5da857f033203c42848479090a1ebc05f84cf07d116e62b685b909662b2428d8edd15cd16e62b685b90ffa3b3c86381fd04d6090a2dcc12d0b72431c0e982a3059e32222dcc12d0ada0dc428d8beb053607ec1354371a05a3b240bb91368163021c317884102fa15b4043873d01622b4c0cc91370cd60dc4a0a927501c64444006891f0b721c3a058c02d016214242bf80b1005a1d2c39f808708f2121428487af032e02fc5e147af8faa066414580f11a7631da317c231166a02c60968e9f01620dc4151838584be436a058c0b106e305f43fe8e9f1d9e3b6462484b3282902c60968e9f054644440e382ab04ba00345f58ac903f6366a016c02d004a02c424b875d0112353c30289551c1a008c217824f8dea3e32058c02d016218bc01b83710f5e009c9ce8f59004a0564477808900c62064501824f07091ebe01689e90abe4e740f190c70f5e164c4d28c328f5f27a4581895b274918be058802d13d200941b8840524f228a21b8c02d17d10ace044896b15423d2c0a1813d0c0a180c429801d0e32281491540b1805a02c401b83f906e20aca30eccb70a43165c28c8b0286e30e2c4f4855d0f1a2d941b891bd12fe13521b8c55d13d2187474942b396ca15740f18211971a2e3c4bf8b8a822b1f3c55440b1805a)) (q (ReplayFast.packedGroup 6 0x11dc246825b18da1c2a19bc3371d3e11dc15082ab04b63b3c63681fd170d268601693128f9305f447f903e8ecf0fbc17d866f8b963bca089c02d022619bc20084a90ece044c016866f0a2238ec364884d00491d9e089866f005a100401b84f1024613f414086c90ece2004153825b04ba027c5a081ad05a2163a3b3c4f10bd623bc0128063080213ec6b0855f0b1e11dc5a0849d12aa254c12e89910212212404f8811102a06b4680813908b211741e745eb804a156c2f58c4f1682127404f825d021119be089802d0cde1b2471d8507196119be4dd8113006e13c4016812309fa13fc7b482a704b6027c627866f0eae094c24a8dff12a9094e09182a704b6027c12e825f055640e465781d30696094c0b283270dc61ca4100466f805a044c27884fd0a0e198e9ce81e30f1a405c4d044fd824638ec1fe84fd035a027c12d91f089fb03841fe8e3b0246306c0af82fd0776172c3379121072503861fe8e3b024605ac0d6809f04b60dfc33180e08227044c0128e5509fa4bec68f44fd82260094722875d1caa0214278802d0a2213f43b3819904fe0394078911d044e2d3c3e447678bd64c345a0876702ee05c408c800d05fa36c2735cb3523c62fa272ac11309e200b472a8e638fee157c49288331cc6164a733c6bb2125398e5a08e5b8aa2097435782a705c2016c08b4e5582263914012875d010a00b472a823110a2203c2af89df252a11dc8678b409cab00943ae802d025a157c727cfe70049391608984f1005a12dc7174e4187365092717c9e3251d292e9a088528bd7156c1fa858e822726ec089424f82ee0c8c1f7824f064607e40bb809700ce0f4c44b85ea822738bc0428e45022612543ae8e1b1966468c11284c51495044e7228e2f010a32cc08987f709e236fc7208bc29c97097c1534e459c5e021408987f709e22e2c39e8e45092a392c0968ec49c97141c7774e458fee2e2c35d84f1175a39065b7850704be04b41534e2f82261fdc278802d0c5e40e404b81f91a3235b46ef80e31a4d377e1538caf09462d226b6c1f91842325c514833115870a4c681482189761e0460a462f8fee2e2c0948b11060a08b412f9224822726ec089441f8e362af2127c4af0696325c6504113849e107c08980851c3618bc6b68cb30afa131451c462f849e044c70d80850eae107c6ef862f09e640741128a6b19de203438e879115862082317cddf0c5e093c0898e1b083e40742be8e27898a1dda70dc42926d9377e3178113010a093c3ab841f17d213fc279857d14df0894525c457147118be0898085049e1d5c20f802d0a0e18bc0be88ff0ada4c3a089c24f0eae107c0898a4b1bbe15f4262854114de385e21589549bbf292c400824f083e044c278802d0ada2fa427f84f314de112c6578117012e07e40bb8d191f9e339a657c2a7055609747dc4a4b849e1d5c20f81130da613c40168507091a096c12e8c6d06961c2c80d8cae8697128c257841a822713c4016834b1bde044c257901686971d5c4aa899114d50cde0be8e9f05563b3c19b857c849f26ec1a584f1005a093c6ef80851495380e00c8c7e9bbf200425d89c5175e074486d822d04be0a9c07181171a4e28a664b817719cd093e51480850022093c20f8d6d810a00442be8457044928a628384f110e300b425d848d04b6097c63690db274112360968a28869726ec614841f09e200b4283848d010a00441a5862fa036093e1a0824e869705f447f856d07de3f441f589fb1de60d2c6b6448d825a12ec816862f039e3b1a20fc9bb1c061234438847d083e377c537cb2317ce29bc2898e05944641dca094e0390e21d5c246847d195f0d0483c88508e1715b47738fc90e151236438849508ee13c465789bb022721040168baf1bde044c246869d202d377e2798be8995f21c423e84950eae15cc20f84f10a0e142427b8341025a2c8c532824f00f6162c65790e71bbe4dc4700c8e911da21e26efc90510a2214c7ef871b129932be0be856d1d3e3fb476782aa949732cc6df487190e200b45954871883e13c4283850909ee21c40968477005a29a4816844b03a2292c20d4baf9002305481c49bb8a0a4bc2438c08500222a5c127432b8e3a087a127c85310a23f7c38c86028163074c0e78ed9175d02064ee8b691cad00b64dd832b005a02c41278037115a0204380c9dd0d921fd42788f5910e21c0c38089b717d21414927432b849e02046ef424f805a02c4249857f005a02c40408493065602243ae8d4f12aa181421388810046093a195ccaf005a0cac0408e010d92514c7704e01995e00dc01680b10656124c3ab8955085637fe3ab857d10a2407453592630a7a204453ac6f114cd0cae4dd8caf010200b40588a75065537f63648cb19066515253ac089092615f462584c514e90cae278816b17d214147b4812323be0aac1538ec903a6074412f825d01221b8ca0a841b0e5e0cac0334caf805a02c4249857f195e02046fd8cb105663bba6fdc087196537c617383ba9963020477784f1195e020401680b119d6407429d8def14d64c541428cb09bdf2104400812905c644dc0fc8117055507fe39e8b1112fa07fa657ccaf1375265e4cb82e294eb153453a8a5f084e353a6e1c9dd25d1363e47f86b2995f021c01680b1092633ac2628c4b0a9a29d452f84270691312e22a8346937700b465e80b089ab) (ReplayFast.packedGroup 6 0x39407887731446065c2bd857f00ae27c423e8a7b1502153426884cd21d623cc99785c50d0623045ac477381b203c407280bf0d7615b4344811300d201bc2c589f1140a29ec540857b0afe11dc23e854d09861344098873d16221e3c8758f8f0db616c42e185fc8d7715b435d817d17f63fb45a98f088da73d5c5a98de08917447402b848a8d1303643448ad313411a2605f802d00d2021425d83d316a634ea05fc0bf004a018c73580d8817f03640898689017e1d5c3b98197028604f43698b4f1f7d1dce60b80e5027a065205fc0bf0cc51dae42888151a4e214c0728b368d131dac06c877301ee066406c80f70eae01bc03d87b110a2065440a8689027e17f4502922b14d51ec603d811301b203dc3ab80bf14d621443e187cf157a1c6c38c857f164225342448b511f191dce05f8be88ed702fc6df470b85f6325a05fc0d9017e1f5453540bf81b2044c016931315a601bc07b8ad30faa2cd41468195017e350a2b3c7d5166a148e39e91b081b300b406c85670a4614ac73145238ace1fdc06c8025010a044c016855f124a20cc7318e971972399c43585231872052c477873d158a1c2c3c586e51632369c0c98ca721f6180c34980f30bea1e7c3c989988e171fdc419886b0e162dbc86281168e1721ac8a68b6f0ee64af46e281e700b64b1a317cb6f10d5159e06c8025010a00b42b3852b13be4a3c65c8b4104ba2bfc0cc456781b200940318085005a157c118812d1c9d0dc60128063010a12dc11886b681fb24ec5c140d981b20dc407e81130c5d04a60428cb281b30dc4094802d01b20cde1358b8881b304a407e83710fee00b43d8883304d603642578bbf0696211426f8cd900b608ac84b40d984d62fac20388330fee0cdc71090170a6a21146a08cd909c23bac0c1811701b2159c0e3426b9066128c0fd856b19b20d541358b488acf08a43dd8ebc86e304a4089837116d2159c2988b89202e24ec9ce89db03c6431c4d289d28acf0dc407e89bb0e150dc607e8129022600b41b887570ace14c45c49017094607ec3b58cb310a201a44078d7e8ed7405c765884125a63b1c63690028acf1d5c6d88beb094607ec2b58851101e336412d829519c50dc6094802d09760dc42358b8886e300b425d80fd0252044c1b8814b11de11ac5f58e05200a48742bf85a311622714591446b83f615ac860925721b632246e0826a86e304a401684bb053e03f4420846b080e159c9698c6d24a649d40bc8ec7022e0dc4812456789760a7c2b59017066f074419b880888d72fac4c481fb0ad6430486d40fd8252044c01680fd08d62da4016812901fa11ac04287f713c220cc2b68d37229911ae3fb856708d6426460a9025022e071c21f81d31bba3002397c833226d159e3fb84af177e0d2c26f92070546045c0fc8a2888d71fdc21e8117053a025c86c443d887a31b40e38171087e074c3b5443d96920f4c1518ebd087e074c4138c97235208b466c40fd822603f45b4843d01fa0044094856708d636fa2b3c02d025a0fbc5f5852d187e159c252893b16ca11d44fd8fd107ca12641658209001a0eb476782a300520d7a21ec0fd02262da407e8129005a10f44dd8dbe887b14b43e440fd8252044c016872f0eae03f42bf84770ada10f45de846b17120c840fd894321820a6437181d3038e338a235c85310a21f043e688151c0a2a9a21ecbeb0642250479d40fd825200b40be8e9f01fa14c45c48c97094607ec2358ce281fb00b4094872f01fa3a7c0be8757022608c44288069101e50542bd843d1a322c3429d81f924ea4b4c08b8c69001903f60be80fc8e5f04a401684bb0e5e0a7e767829f18911cbe3978ac3012e31b408b825b038e10fc11490b4958712ec929856d218e366a397c4bb02ee05c408b9025001a0dc686d81cf25750cde04b908718d904a60948113066e2da43314337866e04a4400802d2072025c0fc8d1906e2038c80b8d271bdd0dc60168801207207e404b8d19195e0a9c15584a3064e097c0e98baf0dc61cac80b8474866f04a44008113005a019c5b48dbe80cf40e41918177012e07e40338d191452505412f825d0e5e0d2c14d86e30e062e1a094c11302520dc419b862f810a2da46599360866f0cdc1b8840702521fdc089802d0c5e21c481c814b11de038c04b81f907520b9c6b6853b066220cc56191389adb0f3c2bb830b08ee0d7a1b8c1290fee044c016837116d22784419856d178645345b7817704be4dd21b8c7f72072025c0fc8d191ad904a619b811306e236c44dd81289b633f043ab8231182f162c7df412982260cdc1b88fc1005a04a40a588ef223a504c90e857f200a168c4588a69138b2a9c3e69280825312ec42081291d9e1dbc6248c17192104a609489c49923305412181171d9207f47674371866e044c01683710eae2da41188851177a01a4407903902ee07e468c941486e30cdc1b889bb802202141184371805a12ec2b683712032045a1b8c4bb205a074c0e890c706e250bc6004337822600b409683370fee21c45b4812d192121c6153825b18da377a19bc12d02260cdc38588710eae15fc41b901d091220344288a6b0f7a3f7c15588150253210409491368e17044c2bd8cbb0a7a15040088085028604f438581991c06089a385c011010a121c5328b4f0da74de40cc4337822626845b4812d022600b419b857f0da6)))) (q (q (ReplayFast.packedGroup 6 0xdc732875d092a3cec44382f51f2615e4756868312a62d8c2a1853f16463dc4319881d19e10bd601681150bea3cec19288d901c20ff436481251cca1d740c08057006e2394318853b0a8614fc1f5849907ca24041d7800f09d63ce433d859b0d062c8c52289f305ea3be2318c0e1092a17e62848578830304542fa8125005a0ff402b832d270206022fac11501c200dc45680568bd70ff423b849516e630ac00382fd039e510a070c02d165603844d085a599d2015a070c02d0b4604546168115006e015c40c896b022a00dc02b88191f12048c01684bb022a2dcc1fb89a100ae06b4615816702c24a9c72e80e0878f048c196c6c90a39060601b86c90fee0a9c0db81b301aa37a208ac057022a060419685a519010cb602b81810a8a15ec5f48057030215140a38115005a142427b8503223a36849b9900d18fe2c8c05d8a4f079a0f1c476831c8303060408a8057065a060408a80570b4b13cc27f900d164629947888fb30b1506060c08be8875b12bc80a4181822a015c13181810a0e0cb691780f301ce4024609806f1e21098e042875d092a065c11282b72345060608a80570302098c1968057029204549178a23032e40342bd857f00f614fc2448c7f017a02ec1d6887711ce2304501869112e23dc42fc8d0112990eb602b8115201a15ec29f857f0912203457c945900ae052408a90090afe2a6c4ff848911d61714532922f032e1a442c586310c69098e0c0802d022a015c1d6857b0afe14ec23b8263065b0ca4917426391fe0fbc7968119065a098a1d6c181022a015c3ab900d0af615fc29f8489101a214442988171fbd0cb647f83ef0a5a2fac4fd8c3f02ea0f9463683ad06bd060601683ef022a015c2788509025a169445687f7055607445be8f3b064a23f4196934b030117961a088788b4b142409684f1022a015c47f82630eae214442988171fbe40341a04257954e2c8c0df8256822b015c08a85450af6015c08a8147197613c402b81150b4a33a42a28147221217940ca8057028e39022f2c9db0f1a078c9ce929f1e4e25642d8cb7f0bc916965f48057022a051c65d8057022a15142bd8057022a051c0cb850309ee142403d806f00ae04542a28147005a06544b18c7f14d2113c05d83c6822b045401685a38f1a2df497244fd93623192210c08517710a7e3c6829e8713004464d429fa53e1eca08ac057053e02145dc811526c10a7e08a8781053e015c0a48781005a12ec4f08f05032e1fdc034886b24a63d4214fc1151151094e91b8a5a822b26844dd8057134200b406c411396fa30641f58389229d038601684bb00ae4094006876f039e3b3c7fd908305550366283857f0af64f9c2a1853f14d2108421283a10752265437c80e7011b22f404640bf825a14b43b34057817e00b402b8401095202fc012802d00ae100406c8063006e044c14f80e1022a2cd41298c2509fa06b4034809f0c0a43ec3018ccb016a1bbc2fa8aa90b4a00748548b5889fb309475688ef0272306c2d1800f0b62292450284fd06ca103424183a116c60bda2d8cfdf268e1b6a27eca07140a0d9454683cb0d22171418e40e1805a015c01b80bf0802036414f802500c6044c0b58b35024617ac0708c4f187201a404f9143184a181487d8603016a1bbc00e85f4853f015c05f802d080212dc46442538a4e13f208ac02d00ae02fc20080d9004a213409140bf80ae02fc6fe8113022a2da414f4115817e015c01b8113053e1d5c2d8825322d63efc53592630229094e016805716e620048ef82531712147c251829b170e2b047ee87271ffd16c614f802d00ae2dcc08983f718b23cbc091832303f215fc23b8ba3182a388c1af429f805a2cac05fc057006e044c01680bf053e1b2406c8e3b07ee159c2d8875d092a3ab4341857716c614f4591880d148a2bac35d807f25411aee17b90a7074116c614f8057106600b45b981130afe16c423b878f07a62c44287468991de2c8c5328a0d1552170c30185fd002e022c5a78041079d16c60168057053e02fc06c83f702262dcc41986bb1f1e159c3448683006e20dc7df880d15122aa457c85c30c0617f400b85b110ea516235dc6c90fee1a8c4348c1b1622097c9554689805a015c5b980d907ee00dc47786c902261cf43a2850f10d207f41e987bd0696266c4cc84c31f9a340426a81390f361a4a14fc0bf02262da414f42cd88b228e214fc0bf0eae015c01b8113005a0a7c62c8c2505991a0e484848912a9159e23e8d7a811700f400b808a859b1d5c9318ffd10a50a7e59a8122817f015c05f8c2c85034e4433d40bf80ae00dc05f8113053e004442988370afe498c140429f817e015c0168b73097634fc09192530ace405c0e88d13205a0b3414f82a28acf431c0918b0524ea07f41658c1b1d9e3b32140ca971fbd02fe016805707ee02fc06cc6c918e20a040498f2e817f15b405f801100ae05ac016896b166a203c09182e1189e096c04f40bf805a015c0898b7318b236ac25d80e30acd015e02b8025005a02fc06c8d1f01ee249465c42d387ea156c25b82d280af0364089868900ae072e2458fbe80af1a240898b69017e015c3fa856d1b8630f458840578d12044c5b48057033202fc35d80570ada20cc34480d9022601ec0ca857f027204fc24482e1215a091c513828d050e1f6c0e54057817e1aec34480d90226) (q (ReplayFast.packedGroup 6 0x42e0168a16817300440858a1b081d015e2ab80570172276c9ce81e30f1a071486389a3202e083a02bc12d00ae11ac767841b04ba2ff22abc5570cc602e60168b7700a6029c69380a700a63e2440888150a1203c42bd85090faa15042bf8485017245cc75f4557825a11ac5f58cae88d7129c23540a780a600b4053865f00a6029c0a38557221200b43c1867113b64e740f1878d253e16c2338c55700a633a4053465fa4f22dda053cc290aae029c7b48359108200b435c805316ce23dc31d86ad135e176488b40a786b230a42ab85071ab230a42ab850706b2014c05380e3135d029e01686b9014e21046148f2711be18ec6cc9400878700b498143b980c6214a14fc2f5080200b436383c30d450846770840306b1029e0168179013217745778af10cbd014e0298211005a0a7c3be86c507722d4c3388d87014d014e14f802d0422330c01280531e0a19d45a985d911fe355a33ac211053e00b436283b88423084414f867518591bb601686e78d8a4d7a108c29f042119d614f802d0d8a1df402986e70cea27844338f05105d1b9e1ac85570a0e0a7c01686c513c21fdc6ac8e8489fb0fcc092802d0d8a3e740b143c194aa0dea14fc0530782009414f86ba87ab0fe401686c7159e3e6c0b1429f80a60f04012806319360a7c02983c1004a018c27e835901064f9c4288853102e1f341ea45a385d2245a27ec05307820094031802d1936214447f86648783014c1e080370712168c1e0803700a600b43c1835925ce276c0f1878d09f9168e1e085a300a61aee1c480368b47048c01686c7006e1e0c05581af02ce24042da81cf114e351a1e0c053078200442d18c9b09060a7a2d1c3c100a6004464d83c10aae0a7c2838d59005a23fc2d1880f1e3217647678aef221d168e3ad83c180a60f0401687830d76276c0f1878d0b4613f65b289c916fa275489984fd10851aee37380530782141c35d86ec8b7316e434a46ed8dce036402946e780a60f041ac8be90d931b2435dc02d1032052455b857b260e14fc35d46c9956e140c27b8149103200b435dca65177201e40368851169e06549f3884f017a16e434746a9956e15ec98390068b731c543738fa28783014c2ab83c10652141414f87d515a616e47c4881722f90f0647f802d078218d67998116878300b43c1835907822bbc35443c1805a1ae499983c080a7014c31a46b7906627844334635805a1df43628fd48c6700b436287f72115155e0169320810300b4362824307a607e484285f115e1014e5b28081071600940318b350102014c012806313c62144429880f1b4a1ef42ab823193c64a3c72d8b028103020411886330c6a14140b5802d0d8e35642bd80ad07ee14ec7e88f2f036118d6319816b005a29b447d8dbe8c67014c6df8631802241dc24d85f5140a103e20788528beb01dc0798198881f497c7ef4231881e08c41ac45b980260a42207c02d0f060204029840f1b7e15b42d3840b0b720d848328c19022e05c4057800d039e256c88945b9a0e2141c56e83a1260e15fc2bd82ed08f228e42688999132a1f3448b45a78f06302c25d8b0d24a6431c60045a5a0e21b9c0168ab515721d8c36c87e0881f00b436380ab024605ac0d74081810200941c5806307e20bd459a83f10ab6009435b84b71606020c20742f5805a11b2040c081027205ac17a91c106b10bd617a85b8810336fc04082f50907004459a4359805a2dda17ad313046336fc2848053176a15fc983844d166a1f5401688b11f1220547d186ed017102066df802d0b72287404080e18106035e24880111ab215f427b850314dd02fe248801101063564113827f0331020605f903e80af14b40e884b32059014e01686b915de2fea016c02d00ae0204012805301ae2db479040d7810200b41fa80d706b20bd406bc05301ae0204012802d13ca3a5c6d9805681af0204012805700c6326c040802500ae36cc040802500c6014c016852b01ae277c47f83d108ee2d043ef895281af0a7c029c0d70102009402b802d01c200dc200823102b2014c477851125ce16943ae8f911f1e09cc5018ead124a120c3c38cb708ee2d047c9895312aa138460989291212274c5918aa7101e09349854483924a00943ae8ead11de014c0ac84010a76154c61d83cf1682107418585991a3601a47368ccb0906323a2d2c08101c2015c01b8231005a014c9738c2c8463020401680e1080208c41acc6c90a3a3cbc049832d82ce06d2118c08101c2169c01b40e18b4a035c040802500ae00b41fa80e11b663d4a070c025010a018c11840d797d2038401b832d00ae02040168053004a035c599849d0ab22134492878681af038401b832d00ae0494040802d07f617d4364929b036e37a406b8359077517d6040802501c200dc02b832d005a2134029432d865a038417ac2f5006d169e0c08056865b0384092802d0659038607085a580ae02045c043c79a3e00921d7ccd300490bd602b8081030300940318c9a822b1b8436f878b25a10386040802d261a0094042805707f615742d381968103015c0168115006e03840c082f5115a1b243fa8081078e320408a803700ae038445681810e010206456850501010bd65f4818181c2045401b8057005a060428388ad0d920bd41fb8b691cd10bd62d2818180ae06049a481810a12015c08a85f50d92049401683fd01c2) (ReplayFast.packedGroup 6 0x7e00f80d710a103962498ceb0afe1164262854d126a2aac53b40d780a61d343a0873d003e120c10480250926311c0168ceb0afe13c426280d7109e1ef43ac80e50272051407885d5151e2a4420993f50f82155a078c873111e222c1a18347129e109c03c899118f903960cb819500f201b41428c7e81af0094029802d11d61a2c0cb819500d201e403685d5151e2a54002841314fa02d4072878f0a9a12349d0844b097e32bc21c84e9081d007e0298025092615f42bf84c5003e254c4aa8459085628e200fc02500a6124c2be857f098a13c41048811102a203c623874d108e169436d8139027e051451e80d7140a12d412c80f1003e0a222d2c20910222054029874d0db629f439e880f004a124c6238197032a33ac2bf806900f201b427884c5140a1534072844b091a035c657829709d30b2c681448380a6009424982090906213c42887410e9a1a543468759028a1e4c36d8a0500f2066400d83488907214410488eb11ce014c3a0874d090604fc0a284e9109d155e29980d71b820aaa274c7bd004a124c675857f09e2131425a84271de228e43e1844b195d12d61a1834908aa01e42a68c1314f1120e0298741109e1ef40298209004a124c6238197032a15fc03c806d227a13c42468ec90556097c0bb91051da9114e5188b23085248a21caccf307c9035e20791370555017e1048053014e035c02f881919de014c012849312c60d6601686c719f5017e06b8053014e017c31085c104120d640088497072a23bc3468955102a20441d7840587fe0bd21d7c01119d6356480e88530a7a10ac53a439581ae0fcc17a4359805a1b1c10480ab24c206bc47781390d210b96477814b0d210716244857e80bf029c02f81c501ae2fa446c8053092e0044104885310a21f5440c82e51c25035e0e28011014e08240418c9b17d23cec0cb88a50272052c06b8b24838b029c0298025092607145f482e58412014c0168a2b20f5071602980a7004a124c0168be91e76177c2f1857f09e214247678ec90cca2adc1a0904680bf014c0538209005a1b1c02f8be91e7622842ef85e3116207140088083092e089c59a8cef10a60d24379881515d907160298be9041200942498ceb0afe0e5429d84f10a12275c4e88d0f1d91017e05387bd06b22f343de802d0d8e014c2e0820900be23bc0a58cb3109e01e403688151a4e1a4489e901280bf00940298209005a1b1c3de83af0ada0b9402f884f101e07141ca89d70e6a22842f841c58ada071439a90d7133e2762172c053004a08242b684051ac60df42078cbf038a1fec41f82e4881f3b3c3fe867c880b019445285f106661b7441f841905c90d665e68358817f02fc1f84359816a029c01686c700a608241ac8cb3109e01e403688151022281483486da86b30824053802d0d8e182c30783af02e20d621d7c02d11b50d661bf800b0012358c30a88a50be20ccc36e8737082a118c6cb42d987de4d42118c8ef02961a52108c4a317d50826029802d014e082408c85dd0462026416b8efb005a177410842d7805a1ae433342318412038c0538d5d006d084601686b900a61ab4358880f106a20ec64686e319de2bc2104c153014e00dc01682110c7208241188bef01060b5c4208d3725e90b5e0168231006e1cf4332885084630844104863d0c7218ec01b802d0d7208c430f8069015e00440cb885102722482118c02d0d7216cc2da86e3001a21f441d893f0d6a016c39d4211805a1ae4977880f106a20ec7599342841f00b435c85b30b6a3b6476386b4841300b48c241e39e4e058e01685dd006e1ae478c86b1108236840bd4153805a2cf2085c83510763b3c16c86e2814f00b4984407791ee294a02bc02d17c5014e376802d2712015c1d7805300ee00dc477805713c600b4013846d0abe1004229880f014e3b3c3f5893922f2274c46584e91315029e02b8077006e014c013855f13c6054c118407780ae278c02980770c32029c1ac84050c39029e5f4807780ae00940318077166a029a05cc8511026205c3988a4a814f015c029802d26fa358203bc07700ae0094029927906b101de02b802500c62cd402b855f13c60094293928f025a3c3c25080831a6e161202bc057185a015c01b80770022326c03b801100a6015c01b802d08da029c33192b10a0e150429e8851102a4d5482a8852814f015c03b801107fa12445f48037005a22c44288853102a1f3451586da80ef014c02b805d00ee3d8402b805d005a1b1c108805280ef015c01680ab00ba014c3a1816280af00b4053805700ee0e24373407780ae029c782802d00ae029c05c807716ee2fa405c8819122a169442840b9805a1b144f082d680ef014c02b8545014e052c40c86c90af6151427b850312c629a422882c680af198c03b805700a6029c0a5802d0a0e349c31881970afe038c07b878300d211dc929829b04860914863825d03fa07e489b8ecf0dc6060c8ab863f0f7501de01686c50efa278435b8de30da61fd46a88b7680af015c03b848313b64e743c690c7202e12d4371893913a625fc6678209083501de5f4805700a6029c0a591c100ae014c053810b1a4e014c0538cb300d601dc0a588ef005a02e405d80bd0af614f41e5857f0d221a4c54b8719111e4162085cd2711de140c27b814b021602e400180bb017a50941e5854114be293418e888f0d21))) (q (q (ReplayFast.packedGroup 6 0x2e60178053092e02e400c4067805e014c02884970022006401b808300ce2ffc2fa8805044e08d451386f3039902e6041839d1ab9019e0178051006e020c00c817d0136102c0d28066813700bc0298051092e00442ad8851101e265a033c17d00a200bc01b80830032014c0088bbd092e054c033863b0c7a2fc46b84051803200bc02980250926348c00c802f004a02e42018053092600b423680511966349c2be807900da039c2a0853d169e4a742bf4051805a1ae44208051022e17740bc809905ae318a028c025003200bc029809b1d8e073c02890b91001026e0178841013644dc02840b980a600bc01284930032348c0128019005e014c01690b9100202e484480d700a102e60e781d103a63b5c863941481370094017833900a5017e29d8cea80a30094029802d21120a8c0e382ab04be2fbc9568c0d086a12fa017c05f005e00dc028818100ef00dc00c881900a621443a0874d19024034924884f09fe34aa028c05f005e1aec01783f7005a0142017c05f0032014c017814700ee20643ad8025021644249f48851109e1d3416f8797249101de017805f00ee062c05c8057013502e6008805f0172006204dc09b01c6078c08b407780be00bc0a380250032442402b802d01e6026c071811700ee058a04dc09b0786352a079cce9003100be02f802f07120064029802f002203cc59a820927f903ce02b88ff005a03dc04d80e302c6045a017c05f004a00bc079810b80a64fa400f9072805f006402f805702160ca447f8163041e2a7c47f8057005a1ae460586b31dda20d441d85db17de1b8c861802f03b204bc5be8113069e233a107c05711fe058c01686b91816017c1078a9f0d65083e01686b9106a20ec5f786e3218616cc384867a8217015c01688ff01ee18d404d40f7a21e3c642ec8ece813700b435c810a80cf00b435c81530cf616cc2da90630d621fa496d405f80be014c033809b092a00642bf850701e5026e20082f480cf006404d80f7041e349c04d80670cda006407b91f5005a1ae47938d52841f006404d805f00a6083c033866d00be014c8e4817d005a1ae46c7420f841e0e2c104c4951a45026e03380e3022e026c693802d00be004435c85dd02f2015c90a8c62813700b4033811700be014c19181770eb6203c2b6809b05c60814529856d10f623e44a28d6311a6276204dc09b0bc2082212cc019100a2a9a033c05f00ce00b4529820f11a90866463867a841f0064008805310a220542fa9077093628148394209864605dc870412d84be25f43dd40f193b226744eb406780ae00b435c805f002222ac5de8d290cf61824107405f80320094016805f0d8e3b84033850501e23cbc0cd81f9025a2fbc41c8a3705c504b61ad8c1481e3019c02f802d0d8e45040788b3501e700b490c40f1805a16d400386c71dc200dc605873d0c3e22ac1ad90570be1019e016805f0d8e3b846058123228216d40e783570071017e02f806701c6349c016807700ae00b435c806701c604b402f406780be006403380f101ee349a078c0f3177a017c0128019080e082410c825901e214ec80b92b10a61096602f802d18160064586829b0486091420c8e5f27b108662788bdb0049082601682a7062e0822079c06700be009400c873d01e613c47b4820881e7349c00c80e701e6014c3a68741029623bc012802d196628240218fbf0d2a20445544209805a302c65784a31921019e02f805700ce3c9c00c80f7005a1ae4096cf310329019e42080571e4e00b435c8f190d6617647638ecf2669017e02f80e30032019c01280530afe15ec23e8489147213341d2801881af15b4016811703f205dc85f405f80be035a078c02d0eda1ebc5f740d7805a0fdc2364067804a13c42828f6900cd017e02f8019004a014c016907701ae21444078815102204b428280f70afe15ec0ca819908fa122451c8145099e4eb414340d780be0064012805320ee1cf406b850501ee15fc2bd8195033211f42448a39028a0864267828681af15b40168c0b004a006406b880f024a11dc0788f690afd04b62b6802d18162ef407881250e1e2fba092cb0d180103c61a5825d240e0a8a06bc02d18162c3406b817102ee003488981cf0596304415140d78ada103ca0a909f218d02fe1678d0280bf015c01686b917f500661048019024a04b478282090032038c09280a71a4e357402980a7004a124c00c8125023200ec09680e3041206642be8079032a15fc09f84f50a02304c5a78b23148e116498e84b480334c44104805f10320064012806310a10066104805f10321d6c02f8053017e124c4b1801906b102fe00c802d01561b1c7bc405f8032101402f80110032082402980bf01ae33bc40a8811075e3ba206bc0530032017c24a802d0d8e0fcc0b58c47036230641bf8f02817f00b43638e3a80bf00b400c86c700be082402980ab22824ccc71d81af0e7a1db44a38c831dbd0066029802d00321994677802500a62fa4823801fa01a0d040e28341246e203200cc20900a6029c00c88ef0296065c041807900da00946939167092633ac2bf853d003e21443b58955102a204468080bb88561dda00fc0530412052c477802d0e821d3489e8c7f017a02ec3ac82e5079620444478d0c8033029c00f856d0106014c24b80110412126c0cb8199044e0d1c09c813f00320c2c63f80bf07d5) (ReplayFast.packedGroup 6 0x1d5c05b8bbd10a2203c0ca8139282a10542988cae816f002428280fb032a15ec2bf83a5016e1334226850c84b31fe443885311712325c0fd8355182a05c210cc2e11fc2366a017c8210f0207448128c49005d083e50a817d05c105c60ec902502e2096c0e38acd05c1078e69a8195169246920ecc7f30fce377493a8b11091d071621e88708363312469241a5805a0d2c2b08bdb09e214140c0c25d0301063e27f81c48303481c15041638012279c0a987f91bc6097c3678b6f1301054e3fc82a6825f37847ab93c682472a341bd40a783724ea2040c00900a702146dc405190c60aaa017d3c7038d00b61f7802d07162e7446b832500a23bcc449889500a61074017835f00d202042978c6d06fe0eea040c009092a1d745b48d1f2346089407c84c508ae1dda029c3ef192e09dc2e8813919760c82028c2fb05fa3b5c5b2903e805b0024016802511ba3b9c169819f166a0dc2016c00907de502446e8381006e00b41dd870b13f100b6296802c806f00245da89ad235900be004841d08ee12bc0428d1f0eba329c07480f501f2089c6028bc4805b00241f78c97207e0f9409c8c3f0f122faa00cc75d16c5002602880a700a600bc01680190012277401b87f51eda2fca004c0090a12014c65e802f814e00b401b8019005e1fd44ee8bf30a8a33948d18052805f029c0179349001100be0048509005a00dc056805300320bd40178b5306b62da41e9402f801214242bf802d006e02b401780190d8a014c23b84950efe090c43481eb101e048c45580808247029c6f2802e806f014c01b812f0926048a01bc019006e00b43628cb0825f2fdc0044123803200dc419802d0d8a014c23b84950efe302c122824310d21c2484240a7803200b41c7802d0032029c4ee8e8082330c2c1f640f793e64d3a053c009014e142465e8052814f2d9405380f707ee0024284811901c63cbc0b3832316ba0f9a08cc0a701ee0fdc01680ad0232006436281b11b0a24042da82808233002428480f7003215b4419816b05ea0b8c1fb8d59003200b43bf81fd0a1d03de01b8019005a03dc4928bc681ef0064419856d001200b436281190246141423f80f713ba219c61e89ea82472fa402980090fde04660048019106615b401686c500a61dfc36989dd10d214245a987e308fe07f469e843b05c649c40718ed7082e106427584bf05f9042e781832c80af085c851403780120ca4688802f805e015c0048037004a042c00c802d124a063c5e3410b805e006441788ff021600640168057124a2f1c41780370d8a19a40978866822f06f4143402f805a006401789eb1046471c017802d0c21035e125824924d9015e00c882f00ad019e27a850114bd015e02b8009003200b4033877f13d61f8c097874f0c72006401686c50232177430d406780ae0024029801900ce035a085c66d005a0064362805324121ab202bc053001200b400c802f0efe125469180a6805f042c0178057005a006436280d716a619dc2ec88af0c99035e016801902c500be01680190216035c0858057005a006401740d796a617648e34067997e1fd2017c6c51e4e19ec3048f18801300bc004812301ae038c688402f8012048c07180671aba00ba06bc02d0012045c2ee812301c6019c00c80d70efe27ac29b81391bed035e00c882f003200b400481170bba014c03390810d8a19b459f4051803200b41c74009803200b4740800900321fdc01686c500a220ac41289dd0dc616cc14040518032014406b80090fee00b4362882b104a1b8c2d982190cf6192c58f80dd159e0ecc153405182a6035c0a48067032e01a4041805082a7002400c883281af042c004c019005a0e3c0338019005a035c004854503023e043bf400981ae054c03380190fee00b4362802f10d227ac3b8825f257a0a9c21f800903ce001c920818328c611b206bc05300ce054c00c802d03b2035c0c08771034a42e47ac4013802607320d2c0190302019c0a481a483b3019c0a9801909fa035c0a48181034b336c0cb418180321fdc01681638d8a21a20a9c0190fee00b43628869025f00b400c86c513d618e4793867b0c0e1ab206bc0d7005d019e00c802d00ce0e3a085c019105d019e033802d014e486407bc053092a2e9a004c00903ce2dc2079cb6513f5039e1708007258d035e0298495005a006436287f710d227ac12f809b022e05dc17080b98a76468a04dc25f054e01de278857e80cf00b46058051805e00b400c877f0fee1b14434882b104a1b8c9c981d321422bc2017c02d00321dfc3fb863317150066028809b10321d6c028809b103200640178053004a124c608806700ee348c01680ab0d8e048c0d78161120216d40e7945f0cf5026e028802f00a600dc5638037004a019e029802f0926014400c8ab719d615fc85c853f09fe373c5328b2300f201b45a780e70769014600c802f00a60144008849700ce2cd404d803701720e2c6778815102225544a9893d155211cc574887305da44c449a40b980ce00bc028874f0031026e00c802f00a24774033c02f00a6014424b801100322ef4033809b11de33bc40a881112aa254c42986f1075e096416f8aa708262f8414f8ff516c628bc510813918363ed40078459039a48a204dc02f00a200445de802d01361b1c0b581230d460f54781825b136a0a9a04dc051005e020c05c8d370135)) (q (ReplayFast.packedGroup 6 0x193c004441f8ca6002220ac6550011103e3ec800888171f5c00444058b3a00221eac7cb00110f0e311800887671f1c00443af8f8a00221cec7bf001103be077800881db03b4004438f8c5600221b8c627001103a6074800886b3167c00443578c5200221a8c62d00110d3e31280088203040400440ff81fe002219cc5ab001103d607a8008866f168400443318b520022081c10300110cb63e8800886571f4c00443218cae002218bc65b00110b7e3ee800885af2c7400442d18cba002214ecb7500110a662df8008850b0b84171920d03f63882140c7f9105a37746a2829903a604ac16b9220833f067c0fc90aa833f43141198b111829014e1aa8d03053a0a4c02941299f9a0d2a016c00901420094042802d0252067c42988510f7e1f2c95a81b905be087c228871d223a32b213bc9ed10d645345b785811c9504a600480a1004a0c8400480a1004a021409489ed1b7232e2094c00901420094042875d1b723f9c1fd8cb91b1627940d288dc814300240168129014203e43e98a6b10a6213c39e8011101e12ec05485050a12276c693820190b22f5a054c57b0afe0a442a0853d084629a2050c009005a04a413b84f104020b4405080fb09fe13cc054847703960a043f68d25050a436c0fe8c15204a349c88c40a9814200b413b857d0a820c5a050c2d1005a04a413b820109e2028423b80a910a6213c39e8011101e0a0460a8d25204a07f4121911900d232ca054c00904ee028423b82d1005a04a410084f10f7a1efc3e58281010a004442889db01510c9e0a5942481d700243df87cb010a004442880a9801200440758199154e02a419540a185a200b40948277040213c42be85410a7a1ddc21482df09760a043de80a085bf0214008822685a30024016812904ee080427887d110a61cf4008873f0e9612ec60a8281204a02d412d82a103a6200c3c7911d16ea0572100c00909e21d5c53588510f7a1efc3e5820112aa254c2158dff083d080623b84951d9232bc15382ab040a30541938fdd0e521cac10082d108e902ee2be89550a7a02ea13bc02d025208a413b857b0afe14f405082df171211ac9aa81ca8143276c29d8853109e00444079337047e3bcc4bd80a085bf00b42bf84770af614f411487bd05be0a0213bc2770af5064e0c9819483ef1984004404d8022089c112832d1b9a07dc02685fe865b089c1128dcd0e4217fa18bc89d00110b562ff8dcd043d09f621783a8847f2e246928cae83270024429884f0e7e1d2c2fd87330cb104a6016812903260b542a0853d047e13c428285090a020c5c13e423f801214f42a080f9065212ec3c08d3b0f7a33fc0fe823f17350ca6004832181f2347a16fc48703950b560c981290af62bec779427d8012279c25d8781168e1fc45cd8c4907a60b541ae866e832704a401681930a76150429e82df04fa141c281822d062f071c59142df93c2378c3fc8163178603f45c4427d825200b40c982778a7a150411fc0090afe099c0e58a688327064c094857b09e2058c27b8503005a15f423b81cb0f4e07120e5c27d038f03ac0044193825215ec278816309ee140c01688ef02960f3c004857d09b6113c53241918a622e2480b80fc8253002401681c70a8204a4a0f81ca8253002409487f9053e02146dc8533055606e49b64129801200b40e3853d0a8204a428184db14c904a6004802d038e150429d812916d208b407d83a503220efc0c9807b05fe1074853422d816e0d2c0b842298012136c7df41c7801200b40e381cb0afa11f4a0f41c7825200b40e387f9234621c45c484a303f607120e3d1a305be00242bb8477038a07f40fd81d9278e03ec20383a905ce4f646368229038d04a6004802d0d9e0bd413b853b106604a411682e319b20d5406a825d03060d2c11f42f5801203e46934277801209dc01691a30296509447787f910e213c429985770ace03ec90e8365091229942c5902e84ef2ed48d1827705bf13c42838871278e05c45fe82d784ba0d2a13bc009005a052ca1288ef025215dc2b3847704ce05c413b921d06ca162c532417184d607645f5817110e2405c9e381d117950ab63fc886c853f1fe419b8870851349c437086df0fca1e2c435423390660d2c12e8d4119b24f1c11992e884ef4d34004422d83fa4afc1168b1084b300242cf859d18cd07660fd8beb0f4d071650a911918da2d2469c41a585f635aa0b8c0b717d6106c3d383311b7902de28d825d0f4e014e0958cd8805f172c70c402d805a00bc01bc00900a60092017c009005a03ec0178037016e36e40348085034a065409c81710fa633146aa41718512325c29886ff0d3902de01b802f014f15b44198b651cb100de017802d016e02040d2827704b100be004802d01f6141c04081a5006e0d740e2817100121e0401780a704890716004803706ba00b404081a5016e07641e98b49278e3af41518827039e3b5c89b4037801200b404081a501f607147798037005e05c63e8885325ae17ec6dc402f8f0220840178c9702e100de00480fb0a0e0e941b088f9006d071600481c503b31f4453541c58ada00240168081016e06940ec82ad038a26f447f86cf053e21a2169c3511ad20d2a156cfd102e20a7e5888355045b08b495e428984320a14140846b17110a166928bd3055a07f48fb42819d9232bc1538205012e363213bc00901f6) (ReplayFast.packedGroup 6 0xf607d80e50186468c675857d0af611f424484f3164628340ca8199007a123404740c381f60504010853b018606540cc813900d217d43bc87ff047a074c6818c0d282a2e2416782a48beb431c93a448d8002123225cc84102fa49d411e9414818703ec0a0809b01ca1254008857f09fe13cc0ca85f51472116425c80c3143e1a1442844b98022125442983d5062e254443f85af150e2b640088b2f12a105060a084b901f619ec072414181ca150c25c80fb01ea19f40a0922d04064f849a7900914a2124c21584270ce919f607284b901f6150c0cb93e1092616cc036857f269e047c215842714a219d664c8342897303940ca8199097219d433dcceb27c119e6806857d0af612243bb467593ee19d433bd00d22c6402225cc0e5013606540cc867727c20ed445a839d07aa12e233bc53f0cce19d609d922d091b005c00a848c8ccf4d3c27f9008891b295c1d18667062d12061f2837d069504ae39182208137008409587f90136038c07d853302a6097c4f58dc28137008404d89dd1a4e3762095c09b00421fe407289dd01a61dfc4358dd91ea2074c2df8d2681a715148d140bf9bba04ac0e980be813700843fc80e501a6277404d85db23821dfc4358f5103a616fc0ca412d90d6074c7a840d38042039404d84810ce9026e4ee87f90ada20cc6ec886b0efe27ac24a809b025a2e3406988cd091919d64ee80210ff206542edc13902924bfc41786bf1c621acc43385db0cf50b0635f8a15041e45fc43440e585820094041849701ca018c5ff8d5d01c617c68e785f081cb0b04072802501060084659939885830394010852b0cea01ac4ef928f168209744bf83b90f7a3a1a035c0251b4203a407a8efd00d6304c67782c127d2204c1ea8aa68ceb0394010939913ca052c2ca80fb032919a6502836527f5198607d8d2681cb03943308663804a018c24b838b1936254c49489df0aba23fc8724661804a0394041802112ae4e62072c02101c9120607d93e087a3277c33040e58716039401280630a56326c4ef855d07a223fc3308a7f0cc503964f28e96804319a401080e5059b124c07c84810cf9039601086750cd219dc249857d0afe02e427a8a39059a11541a180f9004219d419586690cee124c0cc807900da0654072887312a6253c3a6842f12322b6452283f505f10396249867910a61d04072467992a61d043a6884f0e660b4233bc32b01f222d233ac0f90042277433a86791a4e357433b4679831619d21cfc28d230e18cc82480d7073d19d633489dd004219e478288330ada19d43bf8dc30fca2e6c0fe8d3d199e49c4943868b882e12fa33cc02113ba03e441786bf0332336c4338cc10fca1822334c669004119d607c8d5c8ce31afc33c466981f2133e6ae8024872b4c547df402180420e5433480f906560ee40cc8195027a050c2678fbe8cd303e419583b90332065409e8143203a4c54267cb4f002e07da1dcc3b900490e56010832b27fa0e549f080f907eb141405c857b0afe11f451c84cf05190e5678293fd004218a41f788ff05ea302c1ca867116f90bd61958bcc80430fd433a866905ea3c9c010467da03a02e42be853d164502e624485010afd00864ee8021017219da33dd03b13d519e63bf88308cef1afc3bf92ce804327740104669a7c219a41fa80f90a0a0ea40cc819520ee15fc00a8145092a282233ac0f91b423c1433446718cda0eb21cac3ef0cda0e52334c66927c119be29793008cdb0c945ce466991fe277441786bf221204e471886b30bb2176c81d89eb1981008641786bf161e2e3401043f581f20fd41c58d2713ca1afc50a90930aab21bc3f289ea87eb062c1fa8f050cd23a4c2aa8c3f11fe16841f546698316279457e4667917e0dea332c5d90e75198e5a0897f242e21ec22b46618a5229fc2ae83d1168225fc5b28da3242d00864f582d70bb23302004c0210011099e13380088cbf4b2c004465d97b2002232dd3a9001105760ae8008823f047c00446598da20022162c2c50011195e3d0800889b7136c0044655956200221d8c3b10011194e59380088ca32c2c004464f938e0022132c2650011193660180088c972d1c00441d583aa0022324c697001107960f280088c8f37ac004463f924e002231ec9330011070e0e180088903120400443198632002231dd09d001118e6556800888bf117c00446358cf20022319d1d100110dbe1b7800883af075c004417f82fe0022099c133001118c63c480088c5b472c004462b91c60022314cfaf0011189ea0480088c4b467c0044623a776002230ed3b70011186e47880088c3335540044615a78a0022308d02b0011182e9c780088c1320a400446079aee00222ffcd21001117c695a80088bc74a4400445e1a50600222efcc6f0011174681080088b7f3eac00445b5999200222d9d095001116c667b800884df09bc00445aba4ca00222d4d41f001116968db80088b4326b4004459fa17a00222a7c54f001116766e380088b0336b400445579596002229bca010011143e70880088a1b36e400444fd9ca60022275c649001113a65898008826b04d400444b58d9e0022247c6cd0011123632380088907200c004447f9016002223acbab001111ce58a800888db2374004445791c2002216dc2db0011113e63a8008887b328c004443b8ca2002207cc0f9001103ee07d80088847))))) (q (q (q (ReplayFast.packedGroup 6 0x26407c80e300da302c39e808f04ba03ec28d82a1039e1064657916f161a03d4074802102ee405c05b41778e821d34241878f0f561b6c502803b001a0e0c2b28c5481331cf40368c0b013205dc35f8671142a1ef416881f70c42166c5fd861f14a6176447b92bf1e6218c20bbc0990e7a01b401081770b560b4418b83af0cfa04920bbc02101321cf403683c302ee102c16f867b024905de1b883c3004a008404c873d00da07dc33e81250a1218c40a28634824b302c047856110660494529835b11f20b4a04cc021065a1d3404c817705a10266010832d05a2071c0ca406d804201b424b808306920d1c04c8ff516c62554483819906af03a407a80fb01f20be451f8a4713e208ec02581cd04450b9650a86bf20864afc8bf84c681330084036849701060d24173809924f21784286819906ae038c07c85270a290b3648482f88133026403680110d7e1cf40418a15033203e495f92d10c1101b604c8021004a124c03680e301ea03ec07c8357059a254c49485df0d7e1dfc50a81d90cca4afa166c06d01f2008401280f506ae026439e82cd0042009403680f506ae026407180f90b0e0b9439e832d109e33ac190880f0a76166c04d80a5039e30341228039086e12fa2c3c73d0dca1d349cd86bf25a218249e3435799d632f4281934f245a16ca172c06d083e1cf407c809902ee0b3635f92d1142a182495f4177909e1d043cc8abc80db00942498099004201b435f82e50ce21ef40fb82d10c2a18840bb8bfb1dd22d8c4a989070b5e2a045458a8706ae0b3455343578f3e0d5c4cc8a61125a0d020bbc021013201b401282e50ce21ef416881f70dd205da172c3b519d6050465e41778c420264010806d0d7e0094249867117f61ef40fb861502ee0b3638882cd278d05de954875f0f3e2abc541863a80db0cb442980c3109e17840cc819505a21d0403687328133008404c8025092e020c1a482e702ee038c07d80f90a4e0b9428ac3f10797172c23643bf8c720c5422742e582ee03ec07a80e900420264012849701060d2466a8ded023e28145238a9505ca3fd45b182f885cb1d543a486390baa0b920bbc4cf013300841df8177217202620bbc14919d605dc65e43bf8926020c24d8d59234606641a38231823e13dc281845514c9036e545864e813300842c3877f106608c42b683bf0a2a1ef416f92e901320f2c05780da877f1dfc07180f9015e07641df4515892600840fb82d106e218542c68515140a3ba45b18a8b1c3d1636036858c8c2b01e401183488a2b1ba41b88a050c722a2c38b85af120a253a118c4930042161c0a588ef0c2a08c41d7840b083e19ec172869312a61c7c55d42318c2a03a4010814b0c4a23bc8b384930b0e19d47748b6312a6241c11886d907860b94190888b15ca16ba118c907029608c430d871b157508c648388ef0296341c74a851504621c6c680467591de052c01086750d0a1b5c1e1875f0d262abc3cd8a830c9d1a16010867d0cf60c84483834f1336264c27b834116511856010814b0c4a124c2c3902f00da18540fb82d107860dc45028a8b0cfa3ba45b18e1e8cfb1ba433d4615804240bc036814b0c4a23bc8b384930b0e0ebc205867b1dd23fd45b189910aee14f45918a8718260dc430a467ba55219d638987150461161e1968853018622c42f0874120e62a9c2d9813f20dd15363d487ad098f1acc16e8c630d4e161a262c77f27450f061e086ef07820ea45aa863d1106465a1e0cb55074a0c5c0c38a8d069e0f0225cc6e10415114e05f92bf10d207f41e98d0303a20a5c25f846119b10f2e3bf8c210f4e02bc42b83bf85c6444c76b405b80b607ca046c2df19a2461c66683a50c22023437c43278efe39bc74241c78d0a213a0bbc5b30283140c9a740db97d607ec6c080e4813315b40938177013207e485f40af814a02bc76b80da81cb07ec5078c0c81870f54834409b9d8e0b8c9698fea811f0d2c14d40418022089201ec3c3064100860728021013600f480e8041234615f4675857b08ee122460584f101861ddc26384c9064e023c0a382bf1b423bf49b9803f01d22822020c0e5013600f480e80210a76151429e83bf038e05040a588ef0d6e1ac4693819714b23efc07480f50ae6114c3a0874d0db62814020804307964be434844538d6e29c433e41c78a7a151480e84950022071c677857f08a62c8c38e842904410efe07d8195077e0e9427f80c2811f02c40478140891b4fa4218874d15520e749f2443190a2214c409869c847b10c40e641418a6619ac05780b10cf61fb46928bef027b07f468140c381f613cc2868d27032a2994591813d153a439c00b801503ee0c5c1d1839d1b3d00f601080e50136050401e848d018614cc2a68674818715b425c86b714e229ec11e84930afe1314061423d8ada12e435885330a9a302c35c87410e9a08f436d46b9961a2144429880f0f7a0494573834a8d6f1ac48c986a28d630e748da46a390a2214c40888150d3b0f54554448d807a050404d80e50042123234bc955245210c4532467d9c2e144a33dcd2f054a0aac057825f024e2fbc85846758afa33ac23b8c0b0ce908f611e857f08ee19d61228dc1024915362b6877917de17d412f90c5256e3b5a246c4950022468c677857f10a60e741ea823d28961b6a11ec4c514e629f4061c513081a1532047cbd1170d) (q (ReplayFast.packedGroup 6 0x942c492790abe031c31b4063813203e407d80e3002e01b4052813f00c613f42b680e10f06039c0579253048a08ae8a385f480c700944f183f100c6326c705413f814a01b404c80f901f603a400b877d13c204fc0f3856d106621ac9e3893917322fd44eb89871685079e0a48078827f0fc46e940a5813203e400b88ff027e0cb40f38bcd0149079e00b809900da23fc0c080f501d2071c03ccab70b66065c35480791371071e55b8203245a26e4354418181f203ec012852713c60fc42ae80830b2104fe3be89e1105e1afc43393c70fce176449c8f1510c236da073c4a709662b245f58c970301031e4f680f901f6149c01280e30b2612b4581825d0c160a843f9885501ce079a04cc13f1a4e005c06380990b9a276c0e3822b08d615b45b2913313aa09a478b422b9a2204fa0e3c017013204fc1158141865618641b781f7102a20440a0413f80da031c00b8d5d0f0604fc1608da1038d0b063c189db11fe0b046928c4305a630740c28b7d05af24740bf42d39a4a276c41a86e31236442c4e09434827f005c115813f018e0b4c6d08841030a14ec87b8b6685a7310c31488410ada0612160c78313b6272478a42699236431a115c017018e026413481711e0a349c11542698efa276c3fc832710d63d440e98617184508ae3be89db106615b43398939264505c63be89db105e1afc4338cc10fca176479386bd12f60b5a03cc0792339051664b83ef0cda3282092c0171885031e0638017028a049469384fd045635742b68783032a04e42fa81d302e2203c2d8422b828a049427e8d27018e005c2ef80110b4d04960a2813f018e005c3be806d1a4e04944f0856d17864f1c49c8b991d32435a0edc50707510516063801700da35743c18145038f21040588171832a066409c8069048a12cc564901704ba0b82052c84102fa15b404d80a51b35051609f806d024b04941da8ab7028713dc2818b2282831ba47d1413f899e01b2063c13f00da357401280bf8a120b7c32d828d05a226645da857f04c2031c26b87a3017d04fe04c80250a1201b4092c3b50d5102fe2268bc881333574036c01716ed00fe24e8f82804305d41ef401780da005c01f8021013203e432e8588813301b404c8017007e008432e86bf124a20bc58081951b4204e497f85db0aba2e543598c190f56234406f84ea80db02fc07c8021007e026405f865d01a601b407d83ef01c6005c47f8125027205d40bd8197001a0bf409e8e150702069416c413d87de30fc1ec8beb0775049641786bf07de23fc35986b513f617642ee841705f614b49e3838707760aa41bf81db001902fe01f80990042501c24a857f0282468a04cc0bf01f600fc0368021024a197404c4125807e02fc07c80fb01c6005c0368125027e065c09c82e5027a15b416083ef0f9219ac0d285a4827b04fc0cb80bf0286047c09e413f807e02fc07491d5027b02fc07c8125002e1afc01f849501f6038c0368021234615fc29d84f70a0619ac532901d05820fbc3e48bfb0fce06942754125807e197401040bf804200fc05f87ef05be005c420855f032a04e41dc86bf124a47a4670886f01b71eb44f540bf804202fc1968017142a1ef435f886913d6097c3b287711bb200fc8fa82e105ba15ac4df820b25ba181a05fc017007e008416881950cba188409c82e4813324942ca4017802e00fc03680210cba24942ca80fb1a4e075474b4017807e008400b8495013215fc8d184f70a0626445328459129d005e01f84950042126c04c857f234613dc2818a6508b2254c4a787550e92263c00b80e901ea281431c80da802f07dc1688199002e18e204cc49b023e289201fc021007e1ef4196877f04d2008401f806d08160ebc05f80250292065c0ca80e901ea107c50480430d1e207400f86da807f02fc010806d007e0b4c04c818b01f21afc41788ff0b56168431086b281331afc3bf8c0b098a294c30f88f70b3620bc3568621064100fe05f8099004a01b40108149032a065c07480f51412010c01f8177003e2be454581c7024a241448385af007a1b6a092c9551336264c2b984f712f2206c16340bf80da008405f87bd065a0b7c0928670817f01b46058021017e0b4c3bf86bf142a04f407c8a530c6216ac47b81390c42183209eca15016204f495f40bf80da02fc07c8631033207dc09f814516ad0496605877f011e097420c8025106615940928d41227208b417093c701f6141c2cf840707520a8c173822b27b102fe0368c0b05a61dfc04780bf08ee30541e98ebd204a209c6428d2701c603ec0b844c7824e0762116c08f04ba1594116915f227102fe169877f004a01b460580210afa15fc29d84f10a12141c05f808f04ba02dc8af8cd8824b1dfc09242d390a60266010873d05a602643de832d04d31afc417886881330b4c04c802500da008426386d7120e1ba40fb83211326007c07488bb04d1131e39e8c0b004a131c35f801f156a1d7c38887170a2a252c2be857f0a761514284850707de23fc79693948a2b00944cd894f0a1211dc9e48ebc898f1d0400f93e70db50b4e04c806d0042052427e8195032e03a407a8a09007e010c16983af0816107c954881d0d1d0b4e012817709fa007c57c8ab5038e1d7c36b89071336264c27b8978838f2be40bb86d9103a1a5416388eb0a7e21e44bc8ef482ef239c1a786908133) (ReplayFast.packedGroup 6 0xb362998f2705033bcc4bd8c5e831700642b88019070612ec3c089e1031619346038d351619062e1c1818b1e0a00642d0835284d320bc47f8e5883cf364c86880a324a506060f3897b08ad01b67948182806f005c01b802500320604140852904d201b414dc0e3070509a6134832b004a2f341344181804a006414082cd24f20a6c00c8281059a2d940c042cd93d2165215ec1a51de50a06012865d04d3005c00c89ed04d20a042938de3096a28544f68de3004a157c94782bd095a2c0c0bc869f0d5e07cc35242bd93da164c8aa91e8850303e414d4269804a0a0493c8268850b0ca400b4281803227b42ca42698032360a131c0190ae108a60fc8c15170e0a4c3818ed905b9078e0f08355204e217c7258b1083c307e426341d9887618020e2c0fb1b41012e001804b1171065612c860482a70094282839f19ba103c93440cb8a864d3c66e8c1300d70dc4065404f8a7e13dc2bc402d964618cc4ff40198032013c07180fb01f214cc016819500d607643fc8153038a0aac610825b04ba073c0e88409239a0e4c18385ca83b3065402780170eae214c20a91b2838b00b400b81950926021c02780f901f600648d18c4b1ab2386c713406b805a0654249804f003201ac0ec89630389076600b8195010e00b43ab8ceb032e0af442841c581f2005c3fc89dd0b7e395c0e981d1096a3d445be81c512fe2e520cac02d009e03e407d80e30032005c050806b032a051c2a2857d08fa15ec33c84c30992327c15f880f0e3a07140618813263e32aa0e2c0f9002e1fe44ee85bf1cae21ac0e884b51622106c4be8f271a59065602780e3002e00b4050806b003203d407481950eae076464d81c5151e2e5c00241d9802e006402780e3005a028403581950eae03d4074806f140a2a5464d81c5802e006402780e3005a028403581950eae03ec5ce885310a2221c20a8817162d065607d80f916ca005c3fc89dd0b7e395c0e781d1096a27ec9a58e4c80d700b41318016805b013c0718017004a02143ae802d092e01ac2f88bfe80d7013c07c801901f614cc4ef806b251e157c016802501c6005c3fc8153106616fc6708dc304be10e425a870309821b8c2329421150901ae012819516da005a016c195009e03e407d80e3002e00b41fd806b1ea5065602780f9003203ec29980e307e2065433189e50ff238242348cb6832b006402780fb07a1013e02780cd9e96005a05dc1290389013e0cc80cd0536013c0ec8017010a01a480e8d27005a00640ca84db02723efc893812703f2346417f875710a202ec40784771fa5076680e8017091616a47df40cd9b42013e0cc80cd009e006400b808500d200b40ca813903b21d5c4288853101e1ef4a0a853103a212bc68c86ff1a6207e40fe800d0dc600c40f041d98502505429881d1060a2c32066c0cd0331052641989dd18ba307c4eb8b8d199e1ce437140cd802e03340a1c32b14d5033600b808500d2013c00c883313ba15b409d817d096a033475d886c8277277441982e3050a07f49068c5112fa3fa2027c017009e1d5c08fc85310a20f541ce881702762a9a027c1950032013c3fc83830292277497f882f10d61da4588897d139e34b42a5404f8536005c917850109ea04ec8074019802e050c1c381e301c603d407d80a1010e124c1a38349003237b475c830f023e291c5748fad0e8a24d44a78905059900661c3826903c6038c07c80fb028600640ec80170142124c85b808706920d1c07a80e9106615b4604835505c612d409c8869257e1ef4388804f06b208a417c85031c6508a600b8a3f149227c42e3831502ee21e2027c0170c020c8402786388033005c1c3814303c6038c0508493216e021c1a483470eba0064341835683c7005c1c381e30452136c41b901d2515078e1c38017032a04e40cc80870706050c05f8269106615b4a0a84af03c50e1e0a18017004a02143ae829b01c600b424b8019068e0d247fa90b706ad0a6e1e3801682870a6c012900d028603a407a83b5032e080c9168386876b403400b806f0b16304c1c3c9b92011050e14d8025002e4034917813b02850a6e00b808504c60a6c1c180fb0a4e09a40cb8925028e4bb21c1cd1f002d0a6e6d980168277005c0ca813b215909a600b87570bbd08fe863915c80b70b8402d8cd883cf4da422b891d1236230c61d8c6522661b8a0c1c7f926d2246c22b8f5111862dfc4e7414b8a8a20cc29d89d3183e24dc386413fa6d245b4092d3691612246c7a840e185ee292470040c78efa173407080c7173624e45cc855318762c0c99540e19d2630cc250893b24263d42063d369123a246c61d8f51161102be5b28a98814b0a447e281f68133139c2d74083847e32bc14b8bfc80f3276c35e8f271a4a0b4c91d8b7f26d101b64ed855f1c5e128458184d92241018e008808301ea03a464d88ff030212445e683d5073a27f40204017813203ec092809901f203ec071801700c601b405280af0812197403c846b17d632bc06380b1039e074c0e88297239a431c241901708360b841c190c50305031e150825f04b6097456492ac80f3018c052809900da02bc074814700f102be19683b8814b01b4031809901f203ec07480e3002e1df44f080a5015e052c0f3863717864f1c8e081d917fa2e7c12e860f15920a6a057c09901f23762052c01713c201b4031809901f2))) (q (q (ReplayFast.packedGroup 6 0x33d20bec01707f105be00b816e82d7005c0b5417b802e3b920bcc017181d05d600b8ba2820b005c0824161802e05820afc01702bd058e00b81a282bb005c0ce4111802e04420a3c017035104f600b819a821f005c087409d802e0272099c0170359049e00b81b4823f005c0db410b802e04841f981ad12020bf409e835f09623bcc28d85ca81f710149da40f580fe01cc5a740eb802e02ac9fc402f802e0484150825d005d03a600b86cb0c6d039e249857681b3005c09083bb05420aac3f3936e819b005c3618e50817f005c09083f300dd028600b83f30141025e00b852707fe387404b855a8163099c93e40a98dc211fa051c7b705b9028600b86cb00c604440858e36812f005c09083ff18f232dc6c58551087210dc017408783e20882041c01701c638dc01d850e8103005c1ff89ed1c1d01ee0768b4e80df005c0b786c30365018e00b86cb1f3d011e00b86cb1c7900de1688e2908bd006600b816f0d8638aa00bc06f0102018c00c801700f611ac01b8b89010500de03180370ada011a01bc06f0cc200da023c063010201ec00b8019010e494c1158046810f01bc034850c808f011c1968081002e47ea041c08303a60744863901708360974316401780de03ec0408019002e3d2c25d4037802e01bc07580368107018c04080191892349404382aa806f00dc041857b00c6020403d8019097602c4624884100de00dc278850713b62164692817e81070204031807b016200642358841010612ec01b8017014201bc29d809b014600c45c3840727b1021e15283852441020e031817d00f6020400c88410ada086203dc06f006e005c031813301d60282037c08300de005c6fd807a810701bc04080630032047c2358beb010605ec037811f0102018c00c846b17d6020c0588047010e038c15082ab04be096c12e84831592106c48f8c89089207e49964087819a01ba041c0630102006486d877b04be3b1c0bc92b680f701ec0408063003211ac5f580a900de021c06680e30106025a043c017010e011c19685df0e7e1d2c0cc8a2302ba03a4358829c81530204031801902fa01ec74f80a917d615b44208c09013617d46cd9415045e00ac48f84488153018c040801903f6129c8648c88812f018c040801901c616fc07381b080f7047c037c03700de005c03180a101c6349c00c8081097600dc00b8063014201ec093809702f208a203dc047065600dc037801700c602840718019010212ec0548853109e142439e880f13b60802037c019010212ec01b801700c602842b6806f2032049a037c017006e018c05080e30332011c195801700c600dc05080e3002e01ec0378193008d020606c8081008e0acc00b408180c615b40238011003202044ed8851101e0632040c65d008f0064040878100c6005c4f08d3b1faa12d402387f3278e07f4462893902461a6c11f4047823e0064040878100c6011c01b8017014212ec0998bf9106634ec89b8c49278d02060408046816f102c1d786da808f0064023878100c602fc07a81e102460334071846b202e02dc20d40f5802e03d405f4123896636f208fc01701eb021c32f4047817e0a140238d59006d011e0318017010e006427880472446058a023c0370922005c043819703320d1c7c08047046102fe01b801700c6028406c80191042049c25d8781017e279c07a864a817f00dc00b80630142038c05f40f580c600645d6878117f22e6c42a8c4903fa47e416e40d980c600dc00b829b0141018e06c81c500c50366031801701b203ae043850c81b303ac00c80d913b612ec07a803700c618a407d8ef3023e25ec791873d060625b206cc0eb01ea00dc031801901b103d603180fb1b42018c09180eb01ea051c782801901ea03ac25d87811de63c8c4bd89e7002e20bc13488ff16fa15a478a8c6b1ab610fc46393f1048231b404b83e10c89051e00c89e7002e1fe40a384b51b29051e4f387f90f0221ac25d81e6824703ec06640f580c603ec6d0806301f6005c7a580f481f30e941688633024503d600c80eb0f0200dc031850701f612ec28689e100d202343268b0d180d03ae03180818102005a042c63312f1012e52f8187145e295402581f480c7005c04280871772062c07c80f5010a03ac2998017028e018c0ba92ff154105d6075803700322564272817482f7272403c4175802e021c01b8197245a1aa41a4857d084e4d3a031c01924f2018a0a3c18b01f203d404280eb0032235c793887d13b620bc3fc8937139e25f431740eb802e021c01b81c7032d0216131808509fa02140c580f901d2038c00c80eb02ea0b3401b801712c615140a38019065a15ec27b850310a64f9c91f8a690e9611444fa8c37057d05d625d83ef06a605ec0ba800d18da0bf409e835e81d7005c04280370316006400881cb13b6080c42980eb12c5080e07c8533003223fc14041cb8cba02160c580f900322784042864d010a108400b4085803227840c580f901c615c404284bb0f02301c7798b0d06ba0692042c037010a15142bd84f70a06072c2be4085806e005c042818b01ea23fc0cb81ed0272080c91689b913f615ec20e934e831703340c543158f0227845be84b3123a272a183c3170d02180217fcb6f12fa134a0c5cda100320c1c4ed83830976062c17f8c9b0e7a3bcc7918bd6860f0e0c0c584fd1b420bfe00c8a9f06a5) (ReplayFast.packedGroup 6 0x203c2b98005169e2b8457b8a470066022471492a0806716545a082f70206130c1d38cd10df100c60548617061a02a40188033007e02a40ac81e5004a125c66a830d124a21bc4078f510ae6186c34a86e50e0a170430f806919ae37b47d0403f924a009424b873d17a627ac4a987ab1252189c4e74033924a00942ae817d1cf60282018c30d124a08642ca80ad09b6161c224819b02ce157457e80330062114401f8b4109c20ffc437861f10564dda1ffcbd30eca274c4ea889b12890c364928e828153249441781f510da21bc05487f90fca2e6c396830d0abe05b47e69270861b249405481f5105e21b43fc8f27093500de2028036815307d4492882f10da21bc05486fd004a05e41ff878b0e221ca40e28089092e391c1878311061a3eb47b9860287ff24940fa882f10de21b401280d113d61d940b6854c81531bf4012847107fe08643c580a9095114c60dd8654824714c420f86ff21b6048a31dc5c30e7e180a026ca3304760132292c19d1c1d14860818dc914ce117e1d983c305a10f1e4f4817d052a35d42928dd0852b27a429091be852705b43de832b083e432414982db052a260a1c3c05d09e2141420f83871a4a0a4a1c3c16d21920f1c41e839f04850a4e0b690c908be0b6c101829303a63b641c3463583ea279c3c08cb48c6313d4663462f93d207d44e1462d82420e122efcf8705210b6e681817b045d04360fa8089022a18fc30183470b82043405a82da8b0327ac42d825f05c10e3e3a884051dd21bc40fb436d86da0e3c46042b386fe08ba051c1e703521604101406f89ea177c98a4059845205ac50a81f5056601bc140842700b2015459f80a305b5181e0b78401084e16064a386068347068c09385f30b011896481817e8c2f009c0be85608c2b079c65a89eb0fca375a309c5df14c9183e09381650405057e0f3815e8c1b103c20281f68c1707d45d64129835e07f409483d2847b255411e92288be3048408f408b8116180a28ec1210456136a152c1f50549142e2ee842686d705643ae8f9921f239b213ac0031bf101060d781ad089a09d428e40138082004c11042c38206142a128c22104a20b0a1a9c48f16ed098e131835302ce109a12bc10324ce095c207836b13fd17ae298817e8a3b14741af436b95520dac53245e78742040417b457386e215ca1bacb2314ae27fc1ba834f118117962e1874703e21c922f0c6991739093e0e7844c836b093c21381b48bbf03d473645db86b22cba2dfc0f903ee0b4452a8405078627d2107c1ad00de07d4107843f019e027a2c4c0ab08ee124c3c182450486073c0fc82310406100c099427d8c7a2d547aa81f716a24f02011c27d075207dc44086f5004616222ddcb551aca03e22d9c5fb0b630efc1a345a982d630641f18ce708de357a2d3cc3f07c5014e0d781b5040607e468c8c9700a5168629d92b08a97141c4cd85b503ee076c07c8337085e152a2cfc1ad06a6043c101809f02ce049a04cc63d1bce07dc07c86f5013116460d6816b0b0d0a6e23b8d4d035a079c3bf829b17f2161a2c6c025004e11242f98de90b02068a2c5c0ef06ca0e920afc3f902be08c41f9811b023d162617b90110b5d161e0f380ad024d15ce0a786928ac3079c03183f90236066a2adc5d90c264afa2a8c7e716dd03261d282d101924fda2a5c2f71486295228ec3230405024e0b6851b01260fea28dc11f024e05a4101451583ea06b4037843f0126080a1ffc21907fe043c101809f02d2049a286c121034513f6756829c89cf08ac09981390462509417e83611ada13c41dd44db83ce02b408f44d784560acc04f811e89a74b141248b4e87970b9c27883ca899f223422e85e4899314b40c64017802e17aa045c0170115131e00b8c4e896b005c9a244ad802e1a2224dc0171a2d034600b80d0823b005c08e4471802e11c2084c0170211122e00b85ba8907005c8bb414d802e053222fc0171b75114600b8786889b005c6154027802e009a224c0170c8d10fe00b945c884f005c71b405d802e01721dbc017076d108600b8b04883f005c8ef4409802e5062203c017287d100600b8ec087ff005c99843fd802e4aaa1fdc01725a90fe600b8ace87ef005c50843f3802e3c0a1f8c01725490fbe00b92a682b7005c0ad43e1802e492a1efc0171ec50f4600b8ce4878f005c7e543b9802e486a1dac0171ffd0e7e00b911a8727005c835438d802e496a1c3c01719bd0e1600b92608707005c895435d802e49621abc01717a90d5600b8ad086a7005c28e4329802e3daa16ec0171f290ace00b8e34854b005c716429b802e3992142c0171be90a0600b8e3884cf005c7094263802e38aa120c0171c75025600b809482d3005c0b44167802e059a11fc01718ad05b600b816c82cb005c0b24231802e306a048c0170121046e00b811a845f005c5e74121802e0482115c01707f908a600b83f28433005c2004093802e024a055c017015502b600b80ac8407005c68e4201802e2eea0fac0170d85079e00b86ca8397005c1c641c7802e1b020d0c0170341069e00b81a68357005c0d541c5802e2ea20dbc017163506d600b8c588367005c63041b1802e2d7a0d7c01716e5027e00b809e835b005c1fb41a9802e06ba0d1c0170365067600b83fe8337005c4804199802e2daa0cbc0171659064e00b85e6831b005c67c418b802e)) (q (ReplayFast.packedGroup 6 0x140c4dc8b23143229140f481d704221b6c40d83c30ae60c8419b8104842332f42818493009e2adc3a2881d1dd22d8c4a98573131e24ac1ba41e9932202dc3a28ee883af07dc2da82d1066e0dc417c8b4f00ea0d22040c08103473b9c2364189a03a20dc00f8d0115f202dc37c899282f3031c4a940f99cba14d2068c5072562063c5b4801f201a402429f8a6514ae283404580b7133603e4680865902aa0792045c7450b86280c04585fc811b141c04640178242005c0688167824206bc204824f089a059c17e80d90422510a068c04f216e1d7475686830c7e254c4aa8b63015e03442bc892f132205e42ab40d19646304c0a780d082f307bc497892d04a20884227881b0dee0c82063c50f1256155a057c543269e2994609823b0ae6073415d8220808b001428482df1f1e266c4cc8909015e031c2bc847d02f2092c3188973051603fc0768c77103a01120bcc90905be203457c808501c6102409c80d19406079468040c78a7e150c9a7880d15f2021407180ff01da10248268c1302720a2c2e382b50d2902167808084815f142416f899b121212543ae8579009e09d431f85430c2603b40eb4081810202a4002854503ce4d247c083268153001465f8560811b040c0464081806202046748004810300149a4851c806f02b40f381c50a1606c2018c1e70b3e02b405081d5087d00160128925000a00c431783c7018e0db40448037033a367407d8081046a43ec5d688330a42058c0a387f904ed02060ac80270206280c4d48520806f249414a85590aa63a4c581859880630014492802500620204419855f074e0ffc1dc81f503ce02246ce823521f603ec2908d6102c6051c99b85848063009401881f503ce00dc0ce817d0432009c16f80a8806f00c40f381f5000a24940128d6101a20b7c0818511006e02240548ccd21f616fa01bc925000a03446b085110206009416f803103ce07d425b84510a7615740ac8dc904de0b141488cd1230e42a40fb83cf14062de418d8258806300144928025169a1ef40188037033a05f410c80a9004e15446ea40a9811208d46ce81030a2214c46e48ced051a499c53285c909a500de0188005169a1ef449280251ac200dc05480d1020614440d1858d1cf204e44178ef710de1b7c3d58de703d202ba068cae31be6322a057c9250b2e25847ba40a98062009401b8089000a35845a687bd124a15746c18597020614440d18b03027205bc50184c30b760c4c6b34037800a358401889251e1e12dc0c4810308a2157461d8441006e0564224809f016a280c05785bd015102be5a687bd124a009477b886f0f1e1cf427e81f6806f24946b0849b11ee3bca018c005169a1ef4492802501a21df4437880f10563d449e386e516ee2d9c45b8031033a05f4081851102b2372432b8e7904de07c417682e90d2a0b1c64a85cf0a92413a018c925000a1df44378b4d1ea21c1c0548b67116e2ddc41593c7101e00c45718159089243e403480368153154c4e685e8806f0094571859708ee09ea018c92516ee157412b85971606138426e80ae800b249400280371066157c03580310a561fe465b8dc302c6051c17082e30556097c3968eae8063249401b8833000a0db40358025006202240bc855f092e02a40b18996815300c42af8833124a00942cb91bf1d261464232828880d7157c419892519c20ab44378b9b0e5a1cac6d4403183ce00c201bc025000a0db424b80a9124a00dc0f3875d0112085412b802702b2280c714806b033a3e14684852080d700141b68025124a02a401b81e7042a095c01380890eba38a40ac8497237e14ec61d83cf083a0c44112810319da13e43098365049201aa112c08902b2125c1b5881b0eba3e4c11282271a120f340e189fd06e638fa12bc55d02fa32da10ac02501121d7424b84f10a5614a474981031f0a112c6f383a508be335c12b4037804a02a41868027000a00c41b681590112280c3ae8497124a00dc3de83b3081e21b436d880f06d6151c6994037861a00141b68031004a1d740548027092e08540ac80891406104c0ce81031f0a372401b81f688270c34002836d006200943ae80a9004e125c10a81590112280c2c68529237e14ec1b5881b0aae3e4c1128d0901da27f21b6c21909510c3600289250aba05f465b85970a523a4c2338463170a2d9473042579996095a018c925061a1f943f889eb1ea221ba002c0a9124a009401888330abe05e41d381e70c7e3ab405883b907fe125c04490b712a62d8c87d8ccb1b3a353c494893513a62b84520896f08262a8c002836d05f10ffe2af8833124a009410c84511682127453184df09c22f9410043b98abe05f41dc816b196e0b8c21a846510890e9e2af8833124a0094670886f0dfa00fc23f86e30e5a1cac3578bf4807f1eb43d5803380b6274a018c0a9124a009401881e70eba3ab401980271d2e15740be8497011232dc6658c390896391c7d6831f140e2baa019c0250eba3ab431f82df006605641d3403181520094018875d0c7e3ab401f802702b20b7c1d3c1e51406155c0768a0516f20a7437d86da807f0094018875d015218fc492855d02fa32dc2cb84f108ee254c4948c3100664f1c74b8527187221b4044844b101e180c0608fbd1c8d00ce012875d02fa15742cb847712a624a44aa890916c632dc2788ead0c7e0b7c4cc896f13a6) (ReplayFast.packedGroup 6 0x7fc6e187e5173607f41e98ccf24e22ecc34541b5836a0b8a09dc035000a0064419812d0256078c02581f5035e07a4081850507520b9c09d81391ada3b9c29d8785029104ee0d78833025a04ec80b84af069907a60028035003220cc096812b03c606bc02581f503d20574273853b0daa05220f4c1af1066317409981290276109c5cd86e3202e07e44be84af0a5e111a0f1c4950eba25544a9857d203a02e42bf89290a7614f44e9880d199e2b740f58221037e0a0c13f85b5123104b60f38555021904ae0028019106600d42b6816b05c20b8c01f81eb039212543ae812d02561fe412d825d1b861cb437186e5028a02246a782230c0a070c774842d1b9a31ec48c414582d615b404f84c7040604841918fd107c623e41c8412b806a00640e4856d106605ac170803f05c607ac002814502550726419856d02d60b8c62e81b598a207f4795414589261d74617412b82d615b409581af027504ae419856d02d60b8c170812d041204ac20b82fb0a5e0634138412d8dc21b7c3f2878b1b8504ae120816b02560514263841b040a109a025ce570fca1fc47a891888033001400c849312c6012a086c1e71d05022e7b68004809700640028493006a012c3fc856101020334057812d0aee13c404584ff09e20434893849301c6080c086803b15b6067c22e8625129d067e1c7849306860d1c17682eb12323ba43a285fb0c720c5a096c035009600642b080810ff2395c00284930a8615fc09684f1036904b601a804b0032158404080af019a00143fc84930afe063c2789127021a04cc15582370259043611d80e304060e3c01d81c90caa2d3c0a7819e815f1fe4299812101170aac0e981cf1ea2066c4358237026502060028493015e1d74044882f02de335c086404b80320014249804b0afa14ec2bf8505010245a415981da8103012c0028019092600d40eb857f0a0a0a9424584f10afa150c29f80b914ca14ec09c815d03ca280c0408aa901161b943a883dd1ea245920edc4930afe1414099842722d20e0479f832f10f9075e0f3877f07560f42025c0050032124c025875d0112353c2be85431f2635640e18b9281ab40ec275404b800a012c00c408b96ca0f92040c30b07b237c41a1404b8e9e028200cc035000a020400c8545234606bc02587f9019a05641e783cd03ca280c06a8273011615dc2b38d6d0912203453282e70db60ea43a884050cb2171c2fe408b835e1fe406a83650616033427883970736075c09982ab1efe074c0458f51047221aa0ebc30b035e046c101803b053a0c5c04584770696442c4818955129e194c3a8888d089d022e1af844502fd012e002854523463d8405c900d0af613d40338b23101a282c52b82a502b2022c1e681e500961b6c15f840f049209e431983788033020401a80050032145405781671dce115a063c0c71712147c29c40c78b3e031c0dac19b02ba073c15540c78812043c101832307c60fac47c83911f4a25fc74340af892a1d748d18ead0afe403431f895512a614fc2158a650eee02bc32c86f1018d00660028081201a02e401a8019018a4abc08185050cce14fc1d48a0d101a02943de83b3081e0d5c04586da818b06bc06282fb095e178200cc005201a02e424a875d234615fc7c9853f269e141498a82751826006466e80ed029e188c0cfc1e5025f280c55440d58a6604841f081330556035449182c9136d0316131812b16fa03cc0cd815d05fa03145b2848106bd04ae04f81a116ca044a062c19b05fa30fc1ec866f077502060568081018a00142a281e7006a185422491a3064d031601a93e081070a6430f40818ac2079c00282630536348a01ac081010600d2049c83319b209745fa4083800a42e406280050126020c09080db025e07840f192e9278e2ff412d8297045e340a06dc4930eba02246a7863f03861a0c6f68eb905f22e447d640c5997e0012049c1e7197e18da041c005106615b40b582e1007e32fc31588330ada05ac1718005092601640f0875d0112353c31f8c9d0386254c3418e4719960be422e90a5063d00fe41981e710de036c4364035810200140418507025600fc2c58567018a00d42bb8477092a06bc0cf8b4907a6080c9e384b507fa08c201ac0930a7614f40da826b035e067c1198203169210841e984b527b24f1c1188035054506d63ae863f1d5a1a0c1f4409383ea024a062c50705be040c30881f7133616ac6e483a503b63f14484879f018a0a3a01fc0051066079c437886d0efe27ac2d0803e8257001428388330ada05ac2c8820f05c20754029825b092a1d7404f85770d06254c2748459200228e2041c08110660014120804703ea06d404181d7092a1d7409585770d063ab44a9863f0ace14ec29e8929164620344e98c1312de05441b889990d261a4438c80b683af04841208833035e078c116412ba16e1d7431f89530a0640744dc8a3304760734095823c810700140408047048206d40fa850905be266c4cc896f03d212544a481af03ae14ec80b84e7075a020c18585c51121075e41981d683d309040fa8047106615dc29d81d7983e274c44d8ee7077906d612081f5106615b40b581b505c212543ae89531252275c4e988f909da1ee44c5417987ca27444eb837d1db5041685b81f70b6a0b4419b804f0e8a16ca027cc9d02f1007e65f8493216e32f455b801f009e)))) (q (q (ReplayFast.packedGroup 6 0x3c8c47c896d127224ec1d28673041a0d844e69064821b0a6c00240df8f7a06645b7913b0c822e92052c005090e11ec00b8009010a040c002850507520e949578253099a14ec9a78aeb014a09a452b83b3081e1b6c06d881d1262030443b837a810b278403b8085094a12c4337856306fa25fc2778125031a2e645c787ad04da3c5a042c07703162e72004c005010a141c2bf810d0a2a06b42b08085002e001423b800901be1e040d78245161a073c02040df8a0e094c0f692b115f214fc53280df016e207406080f521f5037e28389990a96037c32c410d800a0234042c1ad002e01dc042859f0216027c0d0837f031a14b45f58b7d0b4d021600b8b77000a01744f0850905be26642bf857b04a625bc004853b0a7e2be49a78b95010a03fc0768c1301bf05542e3817703ca25e206dc81d0bc9033e076829081170b7c284899b04c235e46d74081856a0ac421e407785fa0bec0cd80f280c743ec39e8b6f1d5a18143c7829c805b084c61a40198562280a00bc077106600b40318005092600644ee80170102100c04587f9055a14cc0908dc303ea0aac022873d1d5a06e40448d4f1dd2070c11180fb1b3a43ec2178a2c811700140318081005a01dc419801913ba078c0f44081802e00b4031800500ee124c00c89dd039208a43ae80891dd2070c4a98e4701f643a45db891908ba4a8c7d6407780c6022c00b802d00c60014249801913ba08a469180810096051c03b804480c700644ee802d002e00140d6822b00c620cc06787f9055a370c0fa81470e7a0a7c24a863f1d5a25544a98903125203442c585670aee2814609853b0a7a2c8c4e989d7085e24344bd83bd0742221c8c740d189e205fa067c0631066005c115802d000a06b400c89dd0a0a040c5b48f910ace37240258c5d03ea058c0da845f025214ec80b8b9b083a370c39e860d0959018e00b822b005a00140d6801913ba15147b091a3009603340a38159140609cc1e781e5008a13c42bb85670912297c5328a4d15521d4420285fd0b8a012418e404593ba1fe415581d31ea221ac588897d124626da00cc06301a2036c4198005005a005c00c80450806011c09081e1257a2c44681838305b60e7c9e34019800a005c031849301a2036c419802d0ada05ac11482e305c2141c0f5825b04be18f42bb80190bea50540fe81fb03f208bc3f98fe9040610d46574091906607d4067822f012205ca032c6b300ca01a4117834701be0462032c3f10ba2019486f402d805a02fe4ee8099825a0e64086402d83ce005c0028063005a1dfc05580db106621a404c80470152114c606840317d502663de80ab092614247c785771332266c52e853b09a2242404c84030ace20345918a8b148a033c05f8231001e16bc17c81f706420d0c076834f1a0d02fe05f81a8819f05b411f80bf85c607e421340998f7a266c055816b045217440d482e10132033c5fd89470b4902d60f380ab0efe4b440b48609272502c605581e7098a0712016c00500c6124c0f3801701a2036c0548403024200b42bb80b102720f140d480691c8d02c606881e701b6005c00280630152100c0908493005a15dc29d80b50a7a159c41980bf0e7a27ac058895512a61e3c0bb871f1a0102d60b6866b07e606a2016c0a919aa079c00284f109ee140c08f812b035201a41f98ded1b3a0d2405a825b13720a9c5a787bd00360bbc016412b800a04e41189167001e26e45448a93157e2d3c1b886910d261c642ea881f0f2221cc36b81278b5e0c8208fc4f103ce18dc419816d05ca06a41f9866b04b6446432189bf054e2ec439b8e30815320cc2b6816b01520b8412d83f281b7018c00280171eda42e411440d1800a32fc031408386b61dfc05681e7048609140e981cf1ea221a49e38737010502fe95f88690e221ef426a899913361a4c3cd8d0081631cf44f580b112a625543c7880d120a340449588788153079c31b883303520b8c2c08203040e4afa031c0170c5608aa023c72f039e08c2022c49301b60224283858b1b3a43fc29e85768033124c85b875d01121a0c7238223176e312c0e68f771f59005e00c80170346277200fc1110719005e00b801913ba00140af80470a120b7c081801f008a37244cd856704f901160af80470206001416f85090046266a00fc1e7106615b40b5806305c2049c06783f2802f001400c80170a8a2774958801e806307d428d401f800a006400b8545003e27748d182a502b2509450181e50311007e00c8005002e151401889dd03ce0fe48d1877f015617c408f8507188a2fe200bc01913ba001400b90b90032001400b80310ac2277400f80be806b04840998069045e0d241a3837f05ce0c2c1dd83e30a5a2df200bc0310ac200644ee80050a2a034401885150ac200644ee8017000900c600c89dd000a4d24002801913ba0b7c018808d197e011441781f502de071447f86b3054a1704310875d0c060b4403480e3036100c600c89dd0062006405489dc803300d400c8833025a0014095813b0ff20ab46e181f50e7a07fc1ef8b1083ff12544aa895303fe02246a78d9d068e070c5db80fb1f5a10bc951891883ff240c0ff82050bd6405a102c92913ae274c4bd878483ff14cc09083e1136e096c6b7809f077604cc17e8230827700140958035003220cc09681e3027607a602f84931066317402581b50342) (q (ReplayFast.packedGroup 6 0x646f1801b0ff2370c5b7825f12fa06448f5401b8032016c419801713c2006c2b6816b229a0b8417193c704ba081c0f98bf48037005c4f0805b003203a40048089000a03ec87d84911a9e33546f68d9d00c62f0c3de93c70aae006c31c832106b2029c1a089b90db621e45a7837312e22302053c577133225bc40340638012022407d90fb00b6005c39e8b6f00c6070c3c78151157610f200cc009000a124400b89e11aa202640448019020614146f390af074a117c3a9834721f6133422a84328033002400b89e100b600146a88099092220cc0538019178619cc3de871101fa42bc27a850101120d1c66a8ca50aae09fc10e40fd802e016c41980190ce624e446b89e10a761e144eb4019802e016c5d68b6f0032217c4be90170a5e04fa053c01713c2016c04c8833001200142b6816b0452006405382e1178612f43d682710be60444099406793c203f202dc01713c2016c3c08067105e07d44374067802e016c3c0800913c2019c08481d70ff221ac7a8891b22162b249354109802e016c02e80050a0e019c958857f0a7611dc08480170f0201744f080051cae21ac41588251ea23af40e99029034e4242033c01700b60174004800513c2040c282806703ae18f46f3812b025e1ef45cd833f0e2216fa097c0050012005c02d805d13c2019c0eb85050206379c31e812b08be26a43c0886b1ea21b9448d926b08ee2b242ba84c30a86054c5328155025d019e7b081d480b70024002801700b604ec3a78066827707d44f08dda80cf016c0fa882f0012001400b89e11aa205c446b812503322e6c388808909220d241a3830b025a15146f68d9d19aa42bc0338a8f0bae180419b8359172504b6114816f11fe0f9c359837f0b49049641782fe80b700240028491002e016c09288fb0ff2065c5a68089046a0d241a380fb21f60bb417583bf0256020444f85730d1a171c7de8c131b6a116a095c54504a9049602d80050012005c4f08121024a04ac3fc83e10a6621ac44f82ab048e20947a8936f03be07748e69249045104ae02d8009000a12442be85430a8a08a42b080891a9e356407d90fb05ce13c41a080d90db606e40f282b70439049600480170efa02245b7878f000a12446a78b3101f643ec576405b800a00242488d23000a00242488c47000a00246a8801713c2029c02d882b1ea22e6c372812512f62d9c0958887113202244078491068e15cc09685430a8a08a45bd813903361a540078fbc825b022487d8491068e203c85784f50a0204b49248cd51b3a34ac13c8556825b203c11491bb16f604e4163412b9aa22e72092c95f12ca1b546a4405b802e00140048d5113c2016c5ce40a7802e00644f080a71ea2246c5eb40a7802e006408f89e100b6029a08fc9e1173624e45cc89a312d9029e004801713c2219c45981e680b724dc44989d6803327845b785bd0fca25f4092890f13a500260048833002e2784002801903ea182c0b6824113de168417040198012005c002801900ba12ec3c08d3b035e0f4c122806d0f7a1c245cd81b902061414371878f03aa0a3c6e490a9189a184200cc009002e278400c805b1bc6029c3fc8dc316de25f40c88182814f005c004805b003200142838ef30b4220cc0538bc302131ef49e3899912de2e62053c9e124862dba02dc019000a002400b89e10a0a016c05381091de625ec0a585748213005c0048019000a016c05389e101321414081848708f6162c6e4845f152e29945e480f50c4643ec36d405b8a0a040c95882df03aa0b0c2a08d7c80330024419801713c208ac08f85710032048409584a509622fac2b2825d05c2042402d823113a60bf482d412b8242047c11582411066278477981a5202e04a4099816504620bf42e5835f17d60cd484688cb13a504a604f81a11a09006600b89e1000a002408f824103ce20cc28482df003214ec29e8541133626642bf842512de2c8c4e9805b048e0a3414580ff01da086c7568c12823f08ac2b6816b1de6043647c8e9081fb2d343f993c71ea243c2004c01713c2047c00481f51bb501b64f084bb0251002607e811f000a00242a2801713c24ac40368005001215142bb811f002e278423b810d02531e040d79253161a3d4443587f9278e1f9c49c8bec821b03f408f80050012151400b89e125620264086806d89e201b2086c15904e6121c23d858b02b22a5c53280f51406079407d86da81fb047c09080fd03ea135a07ec0fd000a258c00440fd8012056408f851d000a005c02e8545090e11ec086857b09ee0d0459183cd03ca280c52b86db016e03f208fc005023e3d84004411f801200142a28019021b005c2b840fd880a0c841a7858280332ed40024009802e2784004808500321fe42cf80a5810221ac7a8891b138225b488584b0810327845b7897d03062e242b480fc8033005c0048085000a06b44f0850502060294040801909761e040d782431de63c8c4b6893912760e942ba820d06c20c8c7d44081802e2dda00cc0a5002e002404280050a0a006462d82688033141400c840f0aea04640868081056a0ac487a41198a0a040c1d284cd075221d4178861d269e2a3490f4081810204360818505050e0ea40de81bb1f864d3a00cc1030a0a043414685bf003215d2086c103067d029600b8009010a040c0028505035a278423b810d014a1e040d782431de6) (ReplayFast.packedGroup 6 0x2240398e011e6e19645248668805b006c00288e500020024477816d03ea38c441981210352156c00288e500020024477816d03ea006c09081a90032090419481150be6231c275401b8002001400488ef003223940fa832902da38c441982090b8205b4120805b0bb2177421381a907e603749664019800a23940fa83291faa2d343d48b6e80130004419800511ca15b40b582e10032125400d80a904be09743ae802d12a624a444489d713b227744b7898b0a0e2d8c4cc88b711a60ebc47a8c19001202240d6402d906605ac2b682e104ba096c05482e3000a239409082290a1a04cc1f5814500aa02cc23781f300522fac02889d68037000400c8209000220cc2b6816b05c60b8400288e500b208a42218c1907d60df42378061097209c200cc8330ada05ac17182e1000a23944f08c1f13ae1ee4276893903e62dbc371800b178609c43f94001800a23940008019124a006c477882f03ea375443693c70e561ca42ff8861139d006e2ae817d04ae165c2938c390a2e118c23393fe8033006400d8f6d005a006400d8001038a170402b805b8eba310202bc1c502de07d4417800511ca156c051402d8036006424a800511de239c4758d591f0207b429f802d0a0e13fc33b89dd0132203452780890ca100b600d80191f0214fc0f68d59000a23bc24a8001024208a4050802d0eba022401ec7770852089a00dc01b007a13c400c8001035a15843ae8515000a23ac24a895512a6240c02b850713ba1fe40bf4057925213c40d6800511ca048403b83bb01b206340dc809f044204cc0f781f103360f6c49a81dd15d63d441a080f0808f14fc57a934f12121e544cd403796c61a0c07b4001803200144728001006e24943da82570aba05f42cb84350982106423184671c8612644e888d3072205e42944037800200647b680050032000401b81f5105e125c47281c5008e14ec691816f0d6608a40108ad7021a0fac21384eb114a100437085ef07e5011e7c08000806f125c47788e70412356427a850119d6150c9a7931514ae27cc1bb803708be011c207828315521d24043404785a207dc3438e0d067201c4065403784fe000c0389352800703fc03d4001800a23940008003124a126a001c0030037034c00c400380320004104882f03ea0014472816f0d66071403b803716d213c4284818d13ba3b9c44b80d48003006400288e511de06b40008209124a157457e8451168212742708c5309ba485c4518e42800300144778001124a3d0a000c01b27c2006424a800511ce23bc3ae803d09ea14048d18543269e01bc52b8001000603b40a78377019500f65b4801880370064002850905be12544cd8905121227cc9a785f8803300144f080190276019c47781e7050a006c01e88fb0ff202044358f5112360344248808900ae15d429f8543008d015e04482ed2315011e4f98235164500f600d89e10032001409d88ef050a019c0f388e5024208a401687f90a660f845d088d705920cf443e816111320f9a016c49101120d241e58d588037278400c8005027623bc142806703ce23ac47388e5003600b43fc80a4805b141c016825303da2bac05b893101b500b6283899904a615ec57c88790a7e0d6401e8978803706b403b810b013e068426481128033006c00c802d024a18bc4f0800511ca06645cd89390d423c544bf89a30ade11844b6402d803600640fa882f005a278400288e502de1acc310805701be011a02bc16f03ea20bc4f0800511ca235c092822903322e6c09686a103260f5c4c64019805a006c4f0800511de0f1c00c810308be015c04c40198036310c016801b000a23bc1e380190766015e47588e7092202243a98089069243ec02b80ed00b5006603184f511ce006440d824d07861e94190897706b227cc57a4019811223ac473801880c7022447588e7215e14fc2a18019103609341e1828b0f4a06f43558976803343ec00c405b84b22c1c778402d8036278400288e5005a20bc31781710ae2018c02d8505020639e416183a90b6a0382031c01b005a15c40fa882f13c20014472816f0d661884023805b8f7a066400b8b6e808f040c168402d8036001447788e711d60f1c04281030a0a011c1d9840f16ee0e94016853f023227cc9fb934f0492045a02bd0fb04b20c1a016c505020615d49d9847b005a01fc0398056805b1414081805b0206092c1b4802d050d016e23d90fb15522d6453282f10751011e00d800511de0f1c04288eb11ce2ddc2828103067e16d4064401b93c20014472801b093620bc023401b93c2001447288ef003635442ae817d04ae165c58184e109ba2a6200dc00511de278400d855d096e114200dc509000a0b7c5bb805b1ea21b9400d857f00e601fc243847b042e491a00dc5090afe142447588e705be11ec4cc90fb003625cc89f83c30a120b7c145832106b2022a02dc00513c22394023c50905be26646398bb4803743ec16f801984b218043408320802f3bcc4ae8985139d002687d8194800b016c0048017000a00640fa860b02763f546a887808033016c00b89e1003234ec00d80470ff24f1c62481fd127212cc80b80928037002400280170032017402d87811faa079c69d87bd1066040c0fb8405003619cc38881fd0aae11cc59c803b110e17b200dc103135214140ea8eab133637245f38ad52525006602d801713c2))) (q (q (ReplayFast.packedGroup 6 0x82018c001001e006c00a8497001200442be80891ab214fc2a1803c80370004008801b033a3584195803116b60472018c001002a002400d8031006a06746b087b501120cac008884b247e203c4098b9d030a221c29d860301f6012465440358a5206742ae816f11fe381c8de40318002006c0ce8d61005b0cac0088b5a803700040048015092200442be853b0712132c428401580120db400a85452346002400c800f059900661c48000802b0004004822b002201dc00781210a66235c1dd818d10fa2d941be818b112e00540b78cfd13f610e442987bd05510056000800911ae294c40c896a801f0bd400040098cba0002002c97915e6309c0c3400380fa3d7a000c00500020094001800911de07d40b68015001e006420182dd07f500660078003000a0024477816d03ea20cc00081af017607e41f8400f80020024001800511de07d400788e50652188400a81030b5500560008005001223bc0fa800f11ca000c0b68e311066009400c8091002a405c278850903a20c140908393257d006628580ea802b000c002800911de0064000802503ea09042498c5b012100260018001000a23942b6802d029200240168003106615b40b582e1000a239400a801b03aa07d419487b701ba251c275402d8002000c419856d02d60b8c0fc81fd05c217d4a0a825b04ba4f1c1018ec90eea08bc21a81308037000400480030ada014c0ea820e802b000c419856d000205ac170800511ca27843c08d3b183e27bc01f87ad09da2b244c5813126b2072a004c003106600042b6816b05c60b8400280590452110c117838c800700040128005000623bc2a281f5001e0024283801501ce0004002800311de07d40078009004a3d840d7803101060004002800311de00540fa800f004a0024283882f0a8a162c2bb85670912006c1ac8a5d120a1ef41d7840b0ca621a4179873d129a18142fe80430e3e2d2a00dce01149220341b185e71b9500560fa882f13c23892007c9dd00950026002800311de0004152822b00ba00944728cbf001202ac05a80a28013000402e8005000623bc152822b004a124c0fa882f0a8a23a44768577216e13dc281800906b22d8c482873d0e8a253c32988691ede1ef41a385b50642264c03a879f017a3bc2004c8e91c0232545248007868e0d0c00a82f880070004012800511ca000c0038009001e27740eb87f9005a124c00d82ed06b236244428075120624340bf84f1171215dc6f3844b0a7e03bc2f1401b80120004012800511ca000c003800f13ba075c3fc802d0926033447588e713e621e456c801b09e213cc27f8045101a038c101838f007624640cf845d129d006e2bb853f269e0ba41d0801b075100b60d680c70ad2158c5c4834b0059003e00080250012001c00180050a0e003c2498037016215dc29f8543006a0f0452e84151e3900de004800f0002009424980030a0e001c00288e504ca15dc29d8035105e07d40b78065038900d647389f3008d003e0018001004a141c0048007000a14540d688e70ac2003c85b85770a7e011c01b89f30e8a2974a2c83af2585003e01288e70a0e239423b848908fa00b400784c316462034a2d89f2805b06bc0d683ef1dce11340cd8041021e080c68c80611ae1003e0d781ad01f20092004c00700022784033878100da079c00787f9001221ac5648f511236442a007c007000201b403381e7000a04ec47588e7004a000c283800f0aee14fc0168de705da0d6407783a1110a0dec4888a57269d00b629f850713fe4d3c1748b550742006e07793f6801f000c00080250a0e001c036806703ce18f409d800511d6239c23c8107001e379c176835901de0d147de8600801f041c0128479090a141c31e8b5914c227fc5598ad51646002c0aa85c7193a18043748761122e20744cd84230d1d002e32c8b4f06d20e92003c001004a000c003808d017d001e0008025000e000c2828005011a277402592af201207d408c89f2800f0004012800313c2001c04681d6800f001c000878113c2000c012850502060014472808d009618d4473800909662b242538b7d12fe2e3c4e89133126e2e6c9b484dd1532058c0d583ed066600ec0308d030c7a0e940dc80d7050d0026000878113c24d6418a811f10d639f47a8400780021e044f08003004a12ec0d78243011a3bcc791896d127224ec1068007001604d42264003800208a4001800913ba02ba004c00100ba0094114800302ce124c152848b000a00d40cd81a1001e006c39e8b630011006e0e7805d004a091460684bf17d60c0406c400991ce23ac5308a3f0926254c7fa803705f215dc2678342800700140008229054a0284004802511ce0174675853b0a7e02e49a78a5713e60ddc1ac801b0272066c007800300ea2c1a001c53f0a86299400180ca8037009402e8229088608bc0ed4009845200040628001035e01dc012800504520a9447588e700ba028424588e505be1424004847709460d2c257856306fa03cc16c813903360574192800f0776138490b885d10ca276449489450e221ce468181b9019e254c3a88a5d16b2113c5a78aa90b8e206c347400980ee01740c58308800300140008833001224941dc88ef03ea0e9c035400980020014472800911de07d40b68e310b82006400d802d00a20fdc2ee8403040602b40d440518eba17f4301863f06b2) (ReplayFast.packedGroup 6 0x1a32012c9150001006e0008c9d1092204440a800f0aae03bc14e401996ee000c000800b035e12ec929848f0b3e006439e90db00220cb464d83de8033000c0008009048a090c0f5801310323792009c003039e431c11891368023214c000400f807e17f2005c0030002017408181410012000400181030a0a0cac1b78619102220543a585de80130094001c0010026006c24b80090016210400c855f02da0b8c0f58011001e18640a680890446000c11a834701f6180c4a981cd08ba223c38f8a2115be24d2007c0010012002c42080190abe05b41718013023a06740078121012e149c09989df0b1e015405984650052082c23a82aa8037002400588410032157c0b682e113c61494007825d005a2c0c94a859309e230e449d8bdc8017000400780130036125c00c8011004e2554481800b13be14ac01587bd02fd00ae0008013004e006c24b80190012002c1c58cd513be00444a9892912aa000c2af8849101e204440a8da513a625ec1de8887005628141b280ef247a14da015c6db0dea242c021400b8002002c00d80110026125c013895500060cb45b189071092204440a86db154e192454380ef0b5e281419080710b61002e000801b0022004c24b802712aa254c00180890c76332c75680fb1b120d1c11a845d126a2b845748aa514be246427d800a804f000400d8013001e125c00c80090022025c4ef832d004e123c01a8007806e204440a895312aa3fd45b189070db62aa45248ae91eca001a013c0190a4e067409080090a1a0a0413382310056172a00dc001001200642af801113c6149400d800f005a358401385cd006600dc278880f0b2600c425082e1040204f423a8e48804f000400c89e3001e0024292802d0022009c407803790920002013c01913c600c4013403392de26642e640318032002412e8b03093d009e00480190abe00ca00dc0010026022400c800913c61494008800f005a0a144778d9d046a180c302863f1d5a070c31d80fb0b8a429c31c853701de196414e8a6516b225d44604019800200c41ce83d500260064013849100120044a268850803300f40098037004e003c248840307ee00642be84f309fe150400d403d80020024013816d1082003c2b688ff181219ac170825f0cba002442089db161e275c27593ef03e500de0008009004e05b4420800f003213c401887bd065a0f844ed885904be096c4db8f2712f62e7444b81b6804f009c01b803c808721e41a78320807b0004009803d003213fc2798027001212440088ceb147211644a94027803200f428384f1001e010c22580270f7a00c2013c9db05ae009a021c001003200f400886a3224d00fe33f8320807b000400c84f10012003c00984910022048401887bd065a0f541ce82ab037208841138071007a2aa46568a71081a1044289403da4be000201ac0090ada0484004801302d608a409983f3012a0dfc12d85a8803700040098089001e1244004804d14c900666ac8012802b0004196899b14ba26646128909120e2aa457b8a4705ee0e841b186f880270004009865d06d9004e0008019007a00240088015006a00fc0b68cef0cba214c06187bd073a2af438e801b203a000427f84950022449c11d8012803708ac09083e1003604ca01fc619000100f600c8015006f000424a800900221adc67780c30d62205436d8a35203a15f429e8696806b2da400a40278012106c5c484aa8037096c04f4019800200540048bff19de0cac4078018802b002400d8841004e0054278850710b200c43de8f2926d100565bb93550002006c0048015004e00c41ea839d12d62af438e87190afe15ec29e800108f6003c0088be714ca28842c580f505a9009e00d800f004d00c65e68000804f08ac004816d10820484286813302520af480b401b80020054008801b004e1a8c51d9126804f005400080110afe4d542bd86a308f64522010c8510001006e004800106a6090200ac009002a203c0078019835a05ac2b682e104b609740a240158eb60002004c0010022005400480190036009c0a68a6b10a20cb41ea839d102e0db4554849712a62ba47b3401b876e000200cc001002a0044429832d0a9e277c12b4009802a008400d8009004e0532004c00100220cac42480010012006400d832b0206372400a8d150042204c40b81f705a200c401a80710b3a092459d8549026d00d6000881710260024081832b002234cc15781bf0db500c6000800906560b0c40b81031b9221dc43a836706a20ec41d180310c460cec15a83c88063000440b8813103200447148d3314ca2a5436d85d306624b145a740218012006400a801b004200b600089e30f7a0cb42a7818080430004010808900220024714884b247e204c01681f7080a0c6436d82350dee203410f82b904e500b60108001001204040778089002208d407d86050dee27f410f40218002022400880091c520cac0818f8503ee37242028a65109648fc922401b800200544f1801102fa1574142832b166a006c0b788ff1ae62f7c4f189d5211a25fc74991bc803700b400040198002005410c82f51ac1005600080090022214c42883d5073a205c21886db03da449c12940098002004400480150c3214a44ef819d0242364465b8c3b08d210dc21c87ed07764dbc1504015802a006c0078121006200647b68229038e23fc20083f300be)) (q (ReplayFast.packedGroup 6 0x2fe0018bd0817b000c20f40bb801218a400040b9800a101a05bc9b3000102d69f480008167001455e40b18006436a057d315001102b680680088157000c93a40a9800600140ad40a7a35e0002052d23f0001028e00192528143000c1ef409f80060ed204ec0052231026680e8008812f00141aa409580062fba049cfbf001102466408008811f29ac000408d800a20ea045c0051069022600285dc810f000c25d4085800a2102041c0051811020600184ae80ff00140b6407d800608ba03dc403001101ce0018d0280e3000c586406f800602aa036c0050d6901ae00281c680cf00140d84065800606ba031c47500010186002816e80bf33ac004405b82ea002202cc7570001015e3a0800080ab13fc00440538e960002028c3d50001013e1ce8000809b13cc004404b8e7e0002024c8170001011e2a18008808b14fc00440438006073a020c00303f500fe2428008807b204c000403b8a0a002201bc493001100d6196800080670cac00040318afe0022017c57b001100b62bc800880572c8400040278a8a0022012cee90011008e4278000803f141c00440178006007402e81af0976005c08185230021005e0018005097606bc4208013048a436c4b38f27002d00760048c81001d00660008009080618a400ac00507ed003e002800300ba05bc007856d10820b84123801502060a3200ac005000621042b6809b013a00c2007c0010012001400180110e7a23fc0b7805d109e203c4098817001a003c31481c709061ad2007c0010e962aa4004857f156e00b2006c00500020024001816f00ba06bc25d862908122c3408d80408017000c009846b02460f7c20f90170836436c16d84d91911001e2718913258500160018001001602ac003832d0656003c0008005091a00240068005201a063c5329127246d003600180090002001c195832d0f7a002c055853302420f841558247039e004c40c92490452066c09940078006002c05580250032003c004800d11de001c00580050a0e266c2c585671212005424985770a7a178c13e830f02ae44041a14015801200040018005000e141c006899b120e24242b38a5d0032009400580ab0046040400a873d0e82023c2618b2309aa2a1c0934015801200040038507001a266c00580230202001401b8815002900660048001001a001c00285050d6e3efa006c0030012009400580ab000a15b40b5800d002617d40728779048a340c0fc8203081212fc21a843705560a84382825b16c100360048025000e001408183f4800f000c00580ab000e0034012800f87be2fbc014400d800200240058005004a003480e86b70729003600180010156480c00740078012000c00580ab000a0064090802500260074003873d181a09146818beb097e07e45e882a1086e0b2c12d85f5001a16dc01c40078006002400080050032009400580ab0c5a00742498006803b0024001800b015618b44778013024208ac27384b50a7608c407282fd17d600ba00cc0030002002400580ab000a1424012884f0d6e203c7df800f800615b40b5838504520d7400f82e28017000c0048001091e002c00c80270026007400787bd065a05ec117801b0806183c0d9401b8006004c0bd822f083e2e1c251834b1712432a007c0010006007400580190026001401387571092006c4078815001e06bc19b802b083e34645c390170696097466c402b8012141c00a401d8002002c00c8013024200743de832d2705004e00181d3002500760008019091e090400e8009000200143ab802711de212440a88110926254c7748c9d009e003c2028359053a10ec5548c8702a21a44574840d0b8a24d200ec009000200143ab802711de212440a88110032123c1208c9d09263fd485b8b63020a003c553801d053a10ec52281510d220be42fb8348804f000c0008005001600640b587570ada0044196841f1a15006600088ad0009002e0008143000b0004001800b004e0014196839d0056206400c88ef02b216e40104019800617344ed878300322b245b383031e4625b200cc0010b9a276c20b85630a3e16b2002c00300120004013878301560064005805d004a00a4283803311de100c2c4899b1d5615dc29e827d09d204e401a8811102a001201ac0010006212434986950dd60f0c38a8fa28067000c3c180ab0ada05ac01885f503a6494c6818ac903f20b3c10182a112d2257c5b388f918a500a6001841f0052004c68140058012000c2c480ab0a0e26644cd8eab0aee14f413e84e90462073c002834f06ce0c842cd8a128063000c2b6816b1b35009e001800100120064005805d004e0f541ce802b156e498c55491270afe00b62bd84850a7e2992015c00100060cb43de83df083e436c16d80290025009e00080090006017400c848f0016006c39f8025004e100c0d980e3040600ec2ab40278006017400c802500361cf4005856d02d617d40148027101e0b846cd825b045d00a600181d30dba107c69282da804f0004004800300ba0064012816b00361d2c39f848f0a0e26644cd863d004e23ac473847301de17440348029078625cc190835913e64fdc56c85a3074100a6000874b0e7e2a9c12c908e804f0004004800300ba141c31e874b0e7e030401483c30c7201d4013402999260c82013c0010012000c02e85070e961cfc5538aa918262b6c2e3929303b2) (ReplayFast.packedGroup 5 0x168a00040328005168a00060008015002e001c0088003001e00240058c1d01a6033406580c900620364554804900960082005c0010022003c0018091018213c406680ca800b000c00780870146002c0028009001a00440018f2880170024008800f00062dfc91c400980060044007808b011a02c406e4005800600444ed4001800600140088000800f0174001c00b0022003c001807d000e021412d809e800f000c032806f00b200dc034805f01aa011c0228a6512aa10bc1a440038022005400b800f0016000c03f8085002602f400d802900b60b8c041873d0a76405c004841d005a00944a9804d000e321c7b79128800f002c0078011000a000c05e8009010a01fc171853b0026016c00d80a10052025480b802d009a1cf44a98025083a24bc38f880d00562b742ed4003801e002c0088019000e000c0908533012e010c1554019802e005406a80b50db6006405680d701b22034022802e8033003c09080b88007001c00781210266000c115401780a2001200ac04f0009004601a8004801f00cc002400b8f7a0012004c013010a048406d8009001615ac5f580cf017e01cc053872b00c626ac4d3800d968a273a005c0090242004c042807f05c202ac04d82e304ba01045f5841b019e0c04382803880130484042807d04b6031404e40058012001404780110046030c06d805701c602cc3cc82d080130014004806116ca023c011806b00de203c036808907e202ec06f822916ca0184032807713f60204068818b0646109c033830900d500260138005011e002406a805f0126026411580af00290026002800781aa024c04c80d8800b0174002801d0022007c01d804d00aa1cf4003800d0046034c389803d00a61b6c064880c800f0174002800700322dda003c05d000a007400f80110e7a0154026803b09e202940298023007a1b6c406844b01920194038841b12fe01e2002c007000a003a003c05d003e0382002c01700ba001403d80a8800b01742c580c7000a276c0058103051a37244d4879d0045001602e80c70b1618f40088053009626644cd8005001202dc5f08007140a2b54187807503810026029805d12e21e7c4b983210bf60d64829803f178100163cd80b280073db400440018002000c002829281c300240018005070d037e002860681bb001400182d281b7000c00280ea80f3000c002807881b3449c00440d7831e002204dc003000a026a061c0c300010356246800081a7000c00282c081a3000c1d640cf800632ba066c003000a2562065c009000a1392064cab70011031e7558008818b000c92a405d80060172060c9630011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700614 : (runProg 6 (evenMask 217) (s700614,get4 s700614 0) p700614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h40 h56 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u120 := (R u56 Z2840 56)
  have u184 := (R (R u56 (R (R (R (R Z2866 u24 24) u40 40) u52 52) u54 54) 56) u64 64)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u127 := (R Z3916 u63 63)
  have u130 := (R Z3330 u207 207)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u133 := (R Z3361 u205 205)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s700614 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z2375,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z547,Z3325,Z547,Z547⟩,Z1244,(R (R (R Z1841 u40 40) u52 52) u164 164)⟩,⟨⟨Z157,(R u49 Z2531 49),Z157,Z157⟩,⟨Z689,Z3632,Z689,Z689⟩,Z1403,Z1989⟩,⟨⟨Z266,(R Z2836 u120 120),Z266,Z266⟩,⟨Z926,Z3898,Z926,Z926⟩,Z1512,(R u105 Z2146 105)⟩,⟨⟨Z348,Z3140,Z348,Z348⟩,Z1072,Z1634,Z2268⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2408 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z588 u16 16) u140 140),Z3412,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,(R u25 Z1290 25),Z1871⟩,⟨⟨Z180,(R u113 Z2615 113),Z180,Z180⟩,⟨(R Z718 u80 80),Z3697,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1427,Z2016⟩,⟨⟨Z287,Z2991,Z287,Z287⟩,Z967,Z1537,(R u41 Z2185 41)⟩,⟨⟨Z386,(R u118 Z3189 118),Z386,Z386⟩,(R (R (R Z1117 u24 24) u54 54) u150 150),Z1725,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z2428 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z615,Z3489,Z615,Z615⟩,(R u89 Z1321 89),Z1911⟩,⟨⟨(R u1 Z206 1),(R (R Z2705 u54 54) u181 181),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z746 u16 16) u143 143),Z3756,(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,Z1444,Z2063⟩,⟨⟨Z305,(R u127 Z3043 127),Z305,Z305⟩,(R (R Z1010 u24 24) u148 148),Z1558,Z2229⟩,⟨⟨Z477,(R u127 Z3249 127),Z477,Z477⟩,Z1163,Z1765,Z2332⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2473,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z652,Z3557,Z652,Z652⟩,(R u89 Z1368 89),(R (R (R Z1950 u40 40) u54 54) u166 166)⟩,⟨⟨Z244,(R (R u118 (R Z2783 u114 114) 118) u120 120),Z244,Z244⟩,⟨(R Z774 u80 80),Z3852,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u89 Z1480 89),(R u105 Z2106 105)⟩,⟨⟨Z329,Z3088,Z329,Z329⟩,Z1042,Z1593,Z2246⟩,⟨⟨Z505,(R u127 Z3296 127),Z505,Z505⟩,Z1192,Z1800,Z2354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2379,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z557,Z3351,Z557,Z557⟩,(R Z1252 u120 120),(R u116 Z1847 116)⟩,⟨⟨Z161,(R u49 Z2586 49),Z161,Z161⟩,⟨(R (R Z693 u16 16) u142 142),Z3639,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,Z1407,Z1995⟩,⟨⟨Z270,Z2959,Z270,Z270⟩,⟨(R (R Z934 u81 81) u114 114),Z3904,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1516,(R u105 Z2150 105)⟩,⟨⟨Z352,(R u127 Z3147 127),Z352,Z352⟩,Z1082,Z1645,Z2272⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2413,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z593,Z3418,Z593,Z593⟩,(R u25 Z1294 25),Z1879⟩,⟨⟨Z184,(R u116 Z2663 116),Z184,Z184⟩,⟨Z722,Z3704,Z722,Z722⟩,Z1431,Z2021⟩,⟨⟨Z291,Z2999,Z291,Z291⟩,Z971,Z1541,(R u105 Z2198 105)⟩,⟨⟨Z395,(R u118 Z3193 118),Z395,Z395⟩,(R (R (R Z1121 u24 24) u54 54) u150 150),Z1730,(R u105 Z2307 105)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z2456 u40 40) u64 64) u176 176),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z620,Z3496,Z620,Z620⟩,Z1340,(R Z1922 u97 97)⟩,⟨⟨(R u1 Z213 1),(R u118 (R u113 Z2714 113) 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z750 u143 143),Z3769,(R Z750 u143 143),(R Z750 u143 143)⟩,(R u25 Z1453 25),Z2071⟩,⟨⟨Z309,Z3056,Z309,Z309⟩,(R (R (R Z1015 u24 24) u52 52) u148 148),Z1570,Z2233⟩,⟨⟨(R Z482 u9 9),(R u127 Z3253 127),(R Z482 u9 9),(R Z482 u9 9)⟩,(R (R Z1170 u24 24) u151 151),Z1773,Z2339⟩⟩,⟨⟨⟨Z141,(R Z2483 u80 80),Z141,Z141⟩,⟨Z659,Z3581,Z659,Z659⟩,(R u89 Z1378 89),(R u118 Z1958 118)⟩,⟨⟨Z251,(R u56 Z2791 56),Z251,Z251⟩,⟨Z894,Z3856,Z894,Z894⟩,(R u89 Z1490 89),(R u41 Z2119 41)⟩,⟨⟨Z333,(R u116 Z3096 116),Z333,Z333⟩,Z1050,(R u127 Z1597 127),Z2256⟩,⟨⟨(R Z510 u73 73),Z3303,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1198,Z1810,Z2363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z567,Z3372,Z567,Z567⟩,(R u25 Z1261 25),(R u116 Z1852 116)⟩,⟨⟨Z172,(R (R Z2600 u52 52) u179 179),Z172,Z172⟩,⟨(R (R Z697 u16 16) u142 142),Z3647,(R (R Z697 u16 16) u142 142),(R (R Z697 u16 16) u142 142)⟩,Z1411,(R (R Z2000 u40 40) u167 167)⟩,⟨⟨Z276,Z2964,Z276,Z276⟩,⟨Z943,Z3910,Z943,Z943⟩,Z1520,Z2170⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z3177,(R (R (R Z375 u16 16) u40 40) u136 136),(R (R (R Z375 u16 16) u40 40) u136 136)⟩,(R Z1093 u81 81),Z1654,(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2417,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z600,Z3427,Z600,Z600⟩,(R u25 Z1298 25),Z1886⟩,⟨⟨Z190,(R (R u116 (R Z2676 u114 114) 116) u120 120),Z190,Z190⟩,⟨Z738,Z3729,Z738,Z738⟩,Z1435,Z2026⟩,⟨⟨Z296,(R (R Z3021 u57 57) u63 63),Z296,Z296⟩,(R Z985 u81 81),Z1545,(R u105 Z2208 105)⟩,⟨⟨Z402,(R u118 Z3202 118),Z402,Z402⟩,Z1133,(R Z1737 u33 33),(R u105 Z2314 105)⟩⟩,⟨⟨⟨(R Z113 u131 131),(R (R (R (R Z2460 u16 16) u40 40) u64 64) u176 176),(R Z113 u131 131),(R Z113 u131 131)⟩,⟨Z634,Z3505,Z634,Z634⟩,(R u25 Z1344 25),Z1931⟩,⟨⟨(R u65 Z226 65),(R u113 Z2724 113),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z764,Z3821,Z764,Z764⟩,(R u25 Z1460 25),(R Z2080 u120 120)⟩,⟨⟨Z316,(R (R Z3075 u64 64) u188 188),Z316,Z316⟩,(R u116 Z1024 116),Z1582,Z2237⟩,⟨⟨Z497,(R u127 Z3259 127),Z497,Z497⟩,Z1182,Z1784,Z2343⟩⟩,⟨⟨⟨Z149,(R Z2487 u80 80),Z149,Z149⟩,⟨(R Z669 u73 73),Z3603,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1382 89),Z1965⟩,⟨⟨Z258,Z2803,Z258,Z258⟩,⟨Z901,Z3868,Z901,Z901⟩,Z1500,(R u41 Z2123 41)⟩,⟨⟨Z340,Z3113,Z340,Z340⟩,Z1057,Z1606,Z2260⟩,⟨⟨Z519,Z3317,Z519,Z519⟩,Z1229,(R Z1817 u97 97),Z2367⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2391,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z580,Z3378,Z580,Z580⟩,(R u89 Z1277 89),Z1857⟩,⟨⟨Z176,(R u116 (R u113 Z2605 113) 116),Z176,Z176⟩,⟨Z705,Z3665,Z705,Z705⟩,Z1415,Z2007⟩,⟨⟨Z283,(R Z2971 u57 57),Z283,Z283⟩,Z955,Z1530,(R u41 Z2181 41)⟩,⟨⟨(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R Z3182 u54 54) u64 64) u190 190),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136)⟩,Z1101,(R Z1658 u80 80),(R u41 Z2287 41)⟩⟩,⟨⟨⟨Z87,(R u127 Z2424 127),Z87,Z87⟩,⟨Z607,Z3445,Z607,Z607⟩,(R u89 Z1317 89),Z1899⟩,⟨⟨(R u1 Z199 1),(R u49 Z2694 49),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z742,Z3749,Z742,Z742⟩,Z1439,Z2057⟩,⟨⟨Z300,(R u127 Z3031 127),Z300,Z300⟩,Z991,Z1551,(R u105 Z2212 105)⟩,⟨⟨Z459,(R u127 Z3240 127),Z459,Z459⟩,(R u118 Z1140 118),Z1756,(R u105 Z2321 105)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2466,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z644 u9 9),Z3524,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1354 25),(R (R Z1946 u40 40) u166 166)⟩,⟨⟨(R u65 Z233 65),(R u118 Z2770 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z769,Z3847,Z769,Z769⟩,(R Z1471 u157 157),(R u41 Z2090 41)⟩,⟨⟨Z320,Z3081,Z320,Z320⟩,(R u116 Z1031 116),(R u127 Z1586 127),Z2241⟩,⟨⟨Z501,(R u127 Z3263 127),Z501,Z501⟩,Z1186,Z1796,Z2347⟩⟩,⟨⟨⟨Z153,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z153,Z153⟩,⟨Z679,Z3610,Z679,Z679⟩,Z1399,(R u118 Z1969 118)⟩,⟨⟨Z262,(R u127 Z2828 127),Z262,Z262⟩,⟨(R Z908 u17 17),Z3872,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1508,(R u41 Z2127 41)⟩,⟨⟨Z344,(R (R Z3131 u57 57) u63 63),Z344,Z344⟩,(R Z1067 u17 17),(R (R (R Z1629 u16 16) u64 64) u160 160),Z2264⟩,⟨⟨Z543,Z3321,Z543,Z543⟩,Z1235,Z1827,Z2371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2376,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z548,Z3326,Z548,Z548⟩,(R Z1249 u120 120),(R (R (R Z1843 u40 40) u52 52) u164 164)⟩,⟨⟨Z158,(R u49 Z2532 49),Z158,Z158⟩,⟨Z690,Z3633,Z690,Z690⟩,Z1404,Z1990⟩,⟨⟨Z267,Z2946,Z267,Z267⟩,⟨(R (R Z931 u81 81) u114 114),Z3901,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1513,(R u105 Z2147 105)⟩,⟨⟨Z349,Z3141,Z349,Z349⟩,Z1076,Z1637,Z2269⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2410,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z589 u140 140),Z3413,(R Z589 u140 140),(R Z589 u140 140)⟩,(R u25 Z1291 25),Z1873⟩,⟨⟨Z181,(R u113 Z2616 113),Z181,Z181⟩,⟨(R Z719 u80 80),Z3699,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1428,Z2018⟩,⟨⟨Z288,(R (R Z2993 u114 114) u121 121),Z288,Z288⟩,Z968,Z1538,(R u41 Z2186 41)⟩,⟨⟨Z389,Z3190,Z389,Z389⟩,(R (R (R Z1118 u24 24) u54 54) u150 150),Z1727,(R u41 Z2295 41)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2430,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z616 u80 80),Z3491,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u89 Z1322 89),Z1912⟩,⟨⟨(R u1 Z207 1),(R u118 (R u113 Z2708 113) 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z747 u16 16) u143 143),Z3757,(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,Z1447,Z2065⟩,⟨⟨Z306,(R u127 Z3044 127),Z306,Z306⟩,(R (R (R Z1011 u24 24) u52 52) u148 148),Z1559,Z2230⟩,⟨⟨Z478,(R u127 Z3250 127),Z478,Z478⟩,Z1164,Z1770,Z2333⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2475,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z653,Z3559,Z653,Z653⟩,(R u89 Z1369 89),(R u118 Z1953 118)⟩,⟨⟨Z247,(R (R u118 (R Z2786 u114 114) 118) u120 120),Z247,Z247⟩,⟨(R Z775 u80 80),Z3853,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u89 Z1484 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z330,(R u116 Z3092 116),Z330,Z330⟩,Z1044,(R u127 Z1594 127),Z2247⟩,⟨⟨(R Z507 u73 73),(R u127 Z3297 127),(R Z507 u73 73),(R Z507 u73 73)⟩,Z1195,Z1801,Z2357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z562 u73 73),Z3352,(R Z562 u73 73),(R Z562 u73 73)⟩,(R Z1253 u120 120),Z1849⟩,⟨⟨Z162,(R u49 Z2589 49),Z162,Z162⟩,⟨(R (R Z694 u16 16) u142 142),Z3641,(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,Z1408,Z1996⟩,⟨⟨Z272,Z2960,Z272,Z272⟩,⟨Z936,Z3907,Z936,Z936⟩,Z1517,(R u105 Z2152 105)⟩,⟨⟨Z353,(R Z3156 u121 121),Z353,Z353⟩,Z1083,Z1647,Z2273⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z2414 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z594,Z3420,Z594,Z594⟩,(R u25 Z1295 25),Z1880⟩,⟨⟨Z185,(R u116 Z2664 116),Z185,Z185⟩,⟨(R Z723 u80 80),Z3706,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1432,Z2022⟩,⟨⟨Z292,Z3007,Z292,Z292⟩,Z979,Z1542,(R u105 Z2199 105)⟩,⟨⟨Z398,(R u118 Z3198 118),Z398,Z398⟩,(R u118 Z1125 118),Z1731,(R u105 Z2308 105)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z2457 u16 16) u40 40) u176 176),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z621,Z3498,Z621,Z621⟩,Z1341,(R Z1923 u97 97)⟩,⟨⟨(R Z218 u133 133),(R u113 Z2718 113),(R Z218 u133 133),(R Z218 u133 133)⟩,⟨Z761,Z3771,Z761,Z761⟩,(R u25 Z1454 25),Z2074⟩,⟨⟨Z310,Z3068,Z310,Z310⟩,(R u116 Z1019 116),(R Z1576 u63 63),Z2234⟩,⟨⟨(R Z483 u9 9),(R u127 Z3255 127),(R Z483 u9 9),(R Z483 u9 9)⟩,(R (R Z1171 u24 24) u151 151),Z1774,Z2340⟩⟩,⟨⟨⟨Z146,(R Z2484 u80 80),Z146,Z146⟩,⟨Z660,Z3582,Z660,Z660⟩,(R u89 Z1379 89),Z1959⟩,⟨⟨Z255,(R u56 Z2793 56),Z255,Z255⟩,⟨Z895,Z3857,Z895,Z895⟩,(R u89 Z1491 89),(R u41 Z2120 41)⟩,⟨⟨Z334,(R u116 Z3098 116),Z334,Z334⟩,Z1051,(R u127 Z1598 127),Z2257⟩,⟨⟨Z512,Z3306,Z512,Z512⟩,Z1199,(R Z1812 u97 97),Z2364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2386,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z568,Z3373,Z568,Z568⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1853⟩,⟨⟨Z173,(R u116 (R u113 Z2602 113) 116),Z173,Z173⟩,⟨Z702,Z3649,Z702,Z702⟩,Z1412,(R (R Z2001 u40 40) u167 167)⟩,⟨⟨Z277,Z2965,Z277,Z277⟩,⟨Z944,Z3914,Z944,Z944⟩,Z1525,(R u41 Z2171 41)⟩,⟨⟨(R (R (R Z376 u24 24) u40 40) u136 136),(R (R (R Z3179 u54 54) u64 64) u190 190),(R (R (R Z376 u24 24) u40 40) u136 136),(R (R (R Z376 u24 24) u40 40) u136 136)⟩,(R Z1094 u81 81),(R Z1655 u80 80),(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z2418 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z601,Z3428,Z601,Z601⟩,(R Z1314 u154 154),Z1887⟩,⟨⟨Z191,(R (R u116 (R Z2677 u114 114) 116) u120 120),Z191,Z191⟩,⟨Z739,Z3730,Z739,Z739⟩,Z1436,Z2027⟩,⟨⟨Z297,(R Z3023 u57 57),Z297,Z297⟩,(R Z986 u81 81),Z1546,(R u105 Z2209 105)⟩,⟨⟨(R Z403 u80 80),Z3203,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u118 Z1136 118),Z1749,(R u105 Z2315 105)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z2461 u16 16) u40 40) u64 64) u176 176),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z639 u9 9),Z3506,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1345 25),Z1933⟩,⟨⟨(R u65 Z227 65),(R u113 Z2725 113),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z765,Z3823,Z765,Z765⟩,(R u25 Z1464 25),(R Z2081 u120 120)⟩,⟨⟨Z317,(R (R (R Z3077 u52 52) u64 64) u188 188),Z317,Z317⟩,(R u116 Z1025 116),(R u127 Z1583 127),Z2238⟩,⟨⟨Z498,(R u127 Z3260 127),Z498,Z498⟩,Z1183,(R Z1786 u33 33),Z2344⟩⟩,⟨⟨⟨Z150,(R u49 Z2490 49),Z150,Z150⟩,⟨(R Z670 u73 73),Z3604,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1383 89),(R u118 Z1966 118)⟩,⟨⟨Z259,Z2806,Z259,Z259⟩,⟨Z902,Z3869,Z902,Z902⟩,Z1502,(R u41 Z2124 41)⟩,⟨⟨Z341,Z3115,Z341,Z341⟩,Z1058,Z1607,Z2261⟩,⟨⟨Z530,Z3318,Z530,Z530⟩,Z1230,Z1818,Z2368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2397,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z581,Z3380,Z581,Z581⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u116 Z1861 116)⟩,⟨⟨Z177,(R u113 Z2612 113),Z177,Z177⟩,⟨Z707,Z3666,Z707,Z707⟩,Z1418,Z2009⟩,⟨⟨Z284,Z2984,Z284,Z284⟩,Z956,Z1534,(R u41 Z2182 41)⟩,⟨⟨Z382,(R (R (R Z3184 u54 54) u64 64) u190 190),Z382,Z382⟩,Z1103,Z1712,(R u41 Z2288 41)⟩⟩,⟨⟨⟨Z88,(R u127 Z2425 127),Z88,Z88⟩,⟨(R Z612 u80 80),Z3447,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u89 Z1318 89),Z1900⟩,⟨⟨(R u1 Z200 1),(R u49 Z2698 49),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z743,Z3752,Z743,Z743⟩,Z1440,Z2058⟩,⟨⟨Z302,(R u127 Z3032 127),Z302,Z302⟩,Z992,Z1553,Z2221⟩,⟨⟨Z470,(R u127 Z3241 127),Z470,Z470⟩,Z1142,(R (R Z1761 u97 97) u114 114),Z2326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2467,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z646,Z3525,Z646,Z646⟩,(R u25 Z1355 25),(R (R (R Z1947 u40 40) u54 54) u166 166)⟩,⟨⟨(R u65 Z237 65),(R u118 Z2780 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z771 u80 80),Z3848,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u89 Z1474 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z322,Z3082,Z322,Z322⟩,(R u116 Z1033 116),Z1587,Z2242⟩,⟨⟨Z502,(R u127 Z3291 127),Z502,Z502⟩,Z1188,Z1797,Z2348⟩⟩,⟨⟨⟨Z154,(R u113 Z2511 113),Z154,Z154⟩,⟨Z680,Z3611,Z680,Z680⟩,Z1400,Z1972⟩,⟨⟨Z263,(R u127 Z2830 127),Z263,Z263⟩,⟨Z920,Z3893,Z920,Z920⟩,Z1509,(R Z2143 u170 170)⟩,⟨⟨Z345,(R u127 Z3133 127),Z345,Z345⟩,(R Z1068 u17 17),(R (R (R (R Z1630 u16 16) u24 24) u64 64) u160 160),Z2265⟩,⟨⟨Z544,Z3322,Z544,Z544⟩,Z1238,Z1833,Z2372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2377,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z555,Z3327,Z555,Z555⟩,(R Z1250 u120 120),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,⟨⟨Z159,(R (R (R Z2548 u52 52) u54 54) u178 178),Z159,Z159⟩,⟨Z691,Z3635,Z691,Z691⟩,Z1405,Z1992⟩,⟨⟨Z268,Z2957,Z268,Z268⟩,⟨(R (R Z932 u81 81) u114 114),Z3902,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1514,(R u105 Z2148 105)⟩,⟨⟨Z350,(R u127 Z3145 127),Z350,Z350⟩,Z1077,Z1641,Z2270⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u127 Z2411 127),(R Z61 u130 130),(R Z61 u130 130)⟩,⟨(R (R Z590 u16 16) u140 140),Z3415,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,(R u25 Z1292 25),Z1874⟩,⟨⟨Z182,(R u113 Z2617 113),Z182,Z182⟩,⟨(R Z720 u80 80),Z3701,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1429,Z2019⟩,⟨⟨Z289,(R (R Z2996 u114 114) u121 121),Z289,Z289⟩,Z969,Z1539,(R Z2195 u171 171)⟩,⟨⟨Z391,Z3191,Z391,Z391⟩,(R (R (R Z1119 u24 24) u54 54) u150 150),Z1728,(R Z2300 u173 173)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2435,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z617 u80 80),Z3493,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u89 Z1323 89),Z1913⟩,⟨⟨(R u1 Z211 1),(R u118 (R u113 Z2712 113) 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z748 u16 16) u143 143),Z3765,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,(R u25 Z1448 25),Z2067⟩,⟨⟨Z307,(R Z3049 u121 121),Z307,Z307⟩,(R (R (R Z1012 u24 24) u52 52) u148 148),Z1561,Z2231⟩,⟨⟨(R Z480 u9 9),(R u127 Z3251 127),(R Z480 u9 9),(R Z480 u9 9)⟩,Z1165,Z1771,Z2337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2478,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z654,Z3560,Z654,Z654⟩,(R u89 Z1370 89),(R u118 Z1956 118)⟩,⟨⟨Z249,Z2787,Z249,Z249⟩,⟨Z776,Z3854,Z776,Z776⟩,(R u89 Z1485 89),Z2117⟩,⟨⟨Z331,(R u116 Z3093 116),Z331,Z331⟩,Z1045,(R u127 Z1595 127),Z2254⟩,⟨⟨(R Z508 u73 73),(R u127 Z3300 127),(R Z508 u73 73),(R Z508 u73 73)⟩,Z1196,Z1808,Z2358⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2381,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z564 u73 73),Z3355,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1256 25),(R u116 Z1850 116)⟩,⟨⟨Z163,(R u49 Z2590 49),Z163,Z163⟩,⟨(R (R Z695 u16 16) u142 142),Z3642,(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,Z1409,(R (R Z1998 u40 40) u167 167)⟩,⟨⟨Z273,Z2961,Z273,Z273⟩,⟨Z941,Z3908,Z941,Z941⟩,Z1518,(R u105 Z2153 105)⟩,⟨⟨Z354,Z3158,Z354,Z354⟩,Z1084,Z1650,Z2274⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2415,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z595,Z3422,Z595,Z595⟩,(R u25 Z1296 25),Z1881⟩,⟨⟨Z186,(R u116 Z2674 116),Z186,Z186⟩,⟨Z724,Z3725,Z724,Z724⟩,Z1433,Z2024⟩,⟨⟨Z293,Z3008,Z293,Z293⟩,Z980,Z1543,(R u105 Z2200 105)⟩,⟨⟨(R Z400 u80 80),(R u118 Z3199 118),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1126,(R Z1734 u33 33),(R u105 Z2309 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z2458 u16 16) u64 64) u176 176),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z622,Z3500,Z622,Z622⟩,(R u25 Z1342 25),Z1924⟩,⟨⟨(R u65 Z221 65),(R u113 Z2719 113),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z762,Z3773,Z762,Z762⟩,(R u25 Z1458 25),(R Z2077 u120 120)⟩,⟨⟨Z314,(R (R (R Z3073 u52 52) u64 64) u188 188),Z314,Z314⟩,Z1020,(R Z1579 u63 63),Z2235⟩,⟨⟨(R Z484 u9 9),(R u127 Z3256 127),(R Z484 u9 9),(R Z484 u9 9)⟩,(R (R Z1172 u24 24) u151 151),Z1775,Z2341⟩⟩,⟨⟨⟨Z147,(R Z2485 u80 80),Z147,Z147⟩,⟨(R Z666 u73 73),Z3586,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u89 Z1380 89),(R u118 Z1960 118)⟩,⟨⟨Z256,(R u56 Z2794 56),Z256,Z256⟩,⟨Z896,Z3865,Z896,Z896⟩,(R u89 Z1492 89),(R u41 Z2121 41)⟩,⟨⟨Z335,Z3101,Z335,Z335⟩,Z1052,(R u127 Z1599 127),Z2258⟩,⟨⟨Z517,Z3309,Z517,Z517⟩,Z1200,(R Z1814 u97 97),Z2365⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2387,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z569,Z3375,Z569,Z569⟩,(R u89 Z1272 89),(R u116 Z1854 116)⟩,⟨⟨Z174,(R u116 (R u113 Z2603 113) 116),Z174,Z174⟩,⟨Z703,Z3651,Z703,Z703⟩,Z1413,(R (R Z2002 u40 40) u167 167)⟩,⟨⟨Z281,(R Z2967 u57 57),Z281,Z281⟩,⟨Z946,Z3915,Z946,Z946⟩,Z1528,(R u41 Z2172 41)⟩,⟨⟨(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R (R Z3180 u54 54) u64 64) u190 190),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136)⟩,Z1095,(R Z1656 u80 80),(R u41 Z2282 41)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z2422 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z605,Z3430,Z605,Z605⟩,(R u89 Z1315 89),(R Z1896 u33 33)⟩,⟨⟨Z194,(R (R u116 (R Z2680 u114 114) 116) u120 120),Z194,Z194⟩,⟨Z740,Z3732,Z740,Z740⟩,Z1437,Z2028⟩,⟨⟨Z298,(R (R Z3025 u57 57) u63 63),Z298,Z298⟩,(R Z988 u81 81),Z1548,(R u105 Z2210 105)⟩,⟨⟨(R Z404 u80 80),(R u118 Z3204 118),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u118 Z1137 118),Z1751,(R u105 Z2319 105)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2463,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z640 u9 9),Z3521,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1352 25),Z1942⟩,⟨⟨(R u65 Z231 65),(R u118 Z2768 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z767,Z3842,Z767,Z767⟩,(R u25 Z1465 25),(R u41 Z2085 41)⟩,⟨⟨Z318,(R (R (R Z3078 u52 52) u64 64) u188 188),Z318,Z318⟩,Z1027,Z1584,Z2239⟩,⟨⟨Z499,(R u127 Z3261 127),Z499,Z499⟩,Z1184,(R Z1789 u33 33),Z2345⟩⟩,⟨⟨⟨Z151,(R u49 Z2491 49),Z151,Z151⟩,⟨Z671,Z3608,Z671,Z671⟩,Z1392,(R u118 Z1967 118)⟩,⟨⟨Z260,(R Z2813 u63 63),Z260,Z260⟩,⟨(R Z904 u17 17),Z3870,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1503,(R u41 Z2125 41)⟩,⟨⟨Z342,Z3125,Z342,Z342⟩,(R Z1063 u17 17),(R (R (R Z1627 u16 16) u24 24) u160 160),Z2262⟩,⟨⟨(R Z536 u9 9),Z3319,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1232,Z1820,Z2369⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2400,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z586 u16 16) u140 140),Z3384,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,Z1288,(R u116 Z1863 116)⟩,⟨⟨Z178,(R u113 Z2613 113),Z178,Z178⟩,⟨Z714,Z3668,Z714,Z714⟩,Z1425,Z2012⟩,⟨⟨Z285,Z2985,Z285,Z285⟩,(R Z960 u17 17),Z1535,(R u41 Z2183 41)⟩,⟨⟨Z383,(R u118 Z3186 118),Z383,Z383⟩,Z1112,Z1723,(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2426,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z613 u80 80),Z3449,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u89 Z1319 89),Z1901⟩,⟨⟨(R u1 Z201 1),(R u49 Z2699 49),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z744,Z3753,Z744,Z744⟩,Z1441,Z2060⟩,⟨⟨Z303,Z3035,Z303,Z303⟩,Z997,Z1555,Z2223⟩,⟨⟨Z471,(R u127 Z3245 127),Z471,Z471⟩,Z1148,(R (R Z1762 u97 97) u114 114),Z2329⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2469,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z647,Z3553,Z647,Z647⟩,(R u25 Z1356 25),(R (R (R Z1948 u40 40) u54 54) u166 166)⟩,⟨⟨(R u65 Z238 65),(R (R u118 (R Z2781 u114 114) 118) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z772 u80 80),Z3849,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u89 Z1478 89),(R u105 Z2101 105)⟩,⟨⟨Z326,(R u116 Z3086 116),Z326,Z326⟩,(R u116 Z1034 116),(R u127 Z1588 127),Z2243⟩,⟨⟨Z503,(R u127 Z3293 127),Z503,Z503⟩,Z1190,Z1798,Z2349⟩⟩,⟨⟨⟨Z155,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z155,Z155⟩,⟨Z681,Z3612,Z681,Z681⟩,Z1401,Z1977⟩,⟨⟨Z264,(R u127 Z2831 127),Z264,Z264⟩,⟨Z921,Z3896,Z921,Z921⟩,Z1510,(R u105 Z2144 105)⟩,⟨⟨Z346,(R u127 Z3134 127),Z346,Z346⟩,Z1070,(R (R (R (R Z1631 u16 16) u24 24) u64 64) u160 160),Z2266⟩,⟨⟨Z545,Z3323,Z545,Z545⟩,Z1239,(R (R (R Z1839 u40 40) u52 52) u164 164),Z2373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z556,Z3328,Z556,Z556⟩,(R Z1251 u120 120),Z1846⟩,⟨⟨Z160,Z2575,Z160,Z160⟩,⟨(R (R Z692 u16 16) u142 142),Z3637,(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,Z1406,Z1993⟩,⟨⟨Z269,Z2958,Z269,Z269⟩,⟨(R (R Z933 u81 81) u114 114),Z3903,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1515,(R u105 Z2149 105)⟩,⟨⟨Z351,(R u127 Z3146 127),Z351,Z351⟩,Z1078,Z1643,Z2271⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2412,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z591 u16 16) u140 140),Z3417,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,(R u25 Z1293 25),Z1875⟩,⟨⟨Z183,(R u116 Z2662 116),Z183,Z183⟩,⟨(R Z721 u80 80),Z3703,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1430,Z2020⟩,⟨⟨Z290,(R (R Z2997 u114 114) u121 121),Z290,Z290⟩,Z970,Z1540,(R u105 Z2197 105)⟩,⟨⟨Z392,(R u118 Z3192 118),Z392,Z392⟩,(R (R Z1120 u54 54) u150 150),Z1729,(R u105 Z2303 105)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2436,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z618,Z3495,Z618,Z618⟩,(R u89 Z1324 89),(R Z1920 u97 97)⟩,⟨⟨(R u1 Z212 1),(R u118 (R u113 Z2713 113) 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z749 u16 16) u143 143),Z3767,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,(R u25 Z1452 25),Z2069⟩,⟨⟨Z308,Z3052,Z308,Z308⟩,(R (R (R Z1014 u24 24) u52 52) u148 148),Z1567,Z2232⟩,⟨⟨(R Z481 u9 9),(R u127 Z3252 127),(R Z481 u9 9),(R Z481 u9 9)⟩,(R (R Z1169 u24 24) u151 151),Z1772,Z2338⟩⟩,⟨⟨⟨Z139,Z2482,Z139,Z139⟩,⟨Z658,Z3561,Z658,Z658⟩,(R u89 Z1371 89),Z1957⟩,⟨⟨Z250,(R u56 Z2790 56),Z250,Z250⟩,⟨Z883,Z3855,Z883,Z883⟩,(R u89 Z1486 89),(R u41 Z2118 41)⟩,⟨⟨Z332,(R u116 Z3095 116),Z332,Z332⟩,Z1046,Z1596,Z2255⟩,⟨⟨(R Z509 u73 73),Z3302,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1197,Z1809,Z2359⟩⟩⟩,⟨⟨⟨⟨Z35,Z2382,Z35,Z35⟩,⟨Z565,Z3357,Z565,Z565⟩,(R u25 Z1257 25),Z1851⟩,⟨⟨Z165,(R u49 Z2591 49),Z165,Z165⟩,⟨(R Z696 u142 142),Z3644,(R Z696 u142 142),(R Z696 u142 142)⟩,Z1410,(R (R Z1999 u40 40) u167 167)⟩,⟨⟨Z275,Z2963,Z275,Z275⟩,⟨Z942,Z3909,Z942,Z942⟩,Z1519,Z2169⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),Z3165,(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,(R Z1091 u81 81),(R Z1653 u80 80),Z2276⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z2416 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z599,Z3424,Z599,Z599⟩,(R u25 Z1297 25),Z1885⟩,⟨⟨Z187,(R (R u116 (R Z2675 u114 114) 116) u120 120),Z187,Z187⟩,⟨Z737,Z3726,Z737,Z737⟩,Z1434,Z2025⟩,⟨⟨Z294,Z3009,Z294,Z294⟩,Z981,Z1544,(R u105 Z2207 105)⟩,⟨⟨(R Z401 u80 80),(R u118 Z3201 118),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u118 Z1128 118),(R Z1736 u33 33),(R u105 Z2313 105)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z2459 u16 16) u40 40) u64 64) u176 176),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z632,Z3503,Z632,Z632⟩,(R u25 Z1343 25),Z1929⟩,⟨⟨(R u65 Z225 65),(R u113 Z2720 113),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z763,Z3774,Z763,Z763⟩,(R u25 Z1459 25),(R Z2079 u120 120)⟩,⟨⟨Z315,(R (R (R Z3074 u52 52) u64 64) u188 188),Z315,Z315⟩,(R u116 Z1022 116),Z1581,Z2236⟩,⟨⟨Z496,(R u127 Z3258 127),Z496,Z496⟩,(R (R Z1173 u24 24) u151 151),Z1783,Z2342⟩⟩,⟨⟨⟨Z148,(R Z2486 u80 80),Z148,Z148⟩,⟨(R Z667 u73 73),Z3598,(R Z667 u73 73),(R Z667 u73 73)⟩,(R u89 Z1381 89),(R u118 Z1964 118)⟩,⟨⟨Z257,(R u56 Z2797 56),Z257,Z257⟩,⟨Z899,Z3866,Z899,Z899⟩,Z1497,(R u41 Z2122 41)⟩,⟨⟨Z336,Z3105,Z336,Z336⟩,Z1056,Z1600,Z2259⟩,⟨⟨Z518,(R Z3316 u120 120),Z518,Z518⟩,Z1228,(R Z1815 u97 97),Z2366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2389,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z579,Z3376,Z579,Z579⟩,(R u89 Z1273 89),(R u116 Z1856 116)⟩,⟨⟨Z175,(R u116 (R u113 Z2604 113) 116),Z175,Z175⟩,⟨Z704,Z3661,Z704,Z704⟩,Z1414,Z2006⟩,⟨⟨Z282,(R Z2970 u57 57),Z282,Z282⟩,Z953,Z1529,(R u41 Z2173 41)⟩,⟨⟨(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R Z3181 u64 64) u190 190),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136)⟩,Z1100,(R Z1657 u80 80),(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2423,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z606,Z3441,Z606,Z606⟩,(R u89 Z1316 89),(R Z1897 u33 33)⟩,⟨⟨(R u1 Z195 1),Z2681,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z741,Z3745,Z741,Z741⟩,Z1438,Z2029⟩,⟨⟨Z299,(R u127 Z3030 127),Z299,Z299⟩,Z989,Z1549,(R u105 Z2211 105)⟩,⟨⟨(R Z405 u80 80),Z3207,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u118 Z1139 118),Z1753,(R u105 Z2320 105)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2464,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z643 u9 9),Z3522,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1353 25),(R (R (R Z1945 u40 40) u54 54) u166 166)⟩,⟨⟨(R u65 Z232 65),(R u118 Z2769 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z768,Z3843,Z768,Z768⟩,(R u25 Z1466 25),(R u41 Z2086 41)⟩,⟨⟨Z319,(R u116 Z3080 116),Z319,Z319⟩,(R u116 Z1028 116),Z1585,Z2240⟩,⟨⟨Z500,(R u127 Z3262 127),Z500,Z500⟩,Z1185,(R Z1791 u33 33),Z2346⟩⟩,⟨⟨⟨Z152,(R u49 Z2495 49),Z152,Z152⟩,⟨Z676,Z3609,Z676,Z676⟩,Z1394,Z1968⟩,⟨⟨Z261,(R u127 Z2827 127),Z261,Z261⟩,⟨(R Z907 u17 17),Z3871,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1504,(R u41 Z2126 41)⟩,⟨⟨Z343,(R (R Z3127 u57 57) u63 63),Z343,Z343⟩,(R Z1064 u17 17),(R (R (R Z1628 u24 24) u64 64) u160 160),Z2263⟩,⟨⟨(R Z538 u9 9),Z3320,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1233,Z1822,Z2370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z2405 u63 63),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z587 u16 16) u140 140),Z3385,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,(R u25 Z1289 25),Z1866⟩,⟨⟨Z179,(R u113 Z2614 113),Z179,Z179⟩,⟨Z716,Z3670,Z716,Z716⟩,Z1426,Z2013⟩,⟨⟨Z286,Z2988,Z286,Z286⟩,(R Z962 u17 17),Z1536,(R u41 Z2184 41)⟩,⟨⟨Z385,Z3187,Z385,Z385⟩,(R (R Z1116 u24 24) u150 150),Z1724,(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z2427 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z614 u80 80),Z3488,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u89 Z1320 89),Z1906⟩,⟨⟨(R u1 Z205 1),(R u49 Z2700 49),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z745 u16 16) u143 143),Z3755,(R (R Z745 u16 16) u143 143),(R (R Z745 u16 16) u143 143)⟩,Z1442,Z2061⟩,⟨⟨Z304,(R u127 Z3042 127),Z304,Z304⟩,Z1003,Z1556,Z2228⟩,⟨⟨Z472,(R u127 Z3246 127),Z472,Z472⟩,Z1162,(R (R Z1763 u97 97) u114 114),Z2331⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2472,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z648,Z3555,Z648,Z648⟩,(R Z1366 u155 155),(R (R Z1949 u54 54) u166 166)⟩,⟨⟨(R u65 Z239 65),(R (R u118 (R Z2782 u114 114) 118) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z773 u80 80),Z3850,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u89 Z1479 89),(R u105 Z2102 105)⟩,⟨⟨Z328,(R u116 Z3087 116),Z328,Z328⟩,Z1036,(R u127 Z1589 127),Z2245⟩,⟨⟨Z504,(R u127 Z3294 127),Z504,Z504⟩,Z1191,Z1799,Z2351⟩⟩,⟨⟨⟨Z156,(R u49 Z2530 49),Z156,Z156⟩,⟨Z688,Z3613,Z688,Z688⟩,Z1402,Z1988⟩,⟨⟨Z265,(R u127 Z2833 127),Z265,Z265⟩,⟨Z923,Z3897,Z923,Z923⟩,Z1511,(R u105 Z2145 105)⟩,⟨⟨Z347,(R u127 Z3135 127),Z347,Z347⟩,Z1071,(R (R (R (R Z1632 u16 16) u24 24) u64 64) u160 160),Z2267⟩,⟨⟨Z546,Z3324,Z546,Z546⟩,Z1241,(R (R Z1840 u40 40) u164 164),Z2374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700614 ok700614)
