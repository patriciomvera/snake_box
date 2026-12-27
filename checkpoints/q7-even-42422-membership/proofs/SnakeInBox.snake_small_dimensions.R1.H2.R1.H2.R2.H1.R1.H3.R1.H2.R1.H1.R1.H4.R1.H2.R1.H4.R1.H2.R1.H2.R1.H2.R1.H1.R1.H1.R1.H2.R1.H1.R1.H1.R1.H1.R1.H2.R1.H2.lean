import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s697822 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129722662957) (lf 57349) (lf 57349)) (node (lf 31337759301641) (lf 3408169) (lf 31337759301641) (lf 31337759301641)) (lf 8781505959233624260750) (lf 58829040082955)) (node (node (lf 40134925950981) (lf 8523800663) (lf 40134925950981) (lf 40134925950981)) (node (lf 990878240020267148) (lf 3293509) (lf 990878240020267148) (lf 990878240020267148)) (lf 93696104730989123407757334) (lf 1753300)) (node (node (lf 24740957888517) (lf 69826975227967) (lf 24740957888517) (lf 24740957888517)) (node (lf 56628003282983) (lf 3391845) (lf 56628003282983) (lf 56628003282983)) (lf 35738221977645) (lf 68725718605901)) (node (node (lf 149534722326536) (lf 3260681) (lf 149534722326536) (lf 149534722326536)) (node (lf 129204361732267) (lf 3539327) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744825) (lf 141302345474265))) (node (node (node (lf 2483200005) (lf 8523751535) (lf 2483200005) (lf 2483200005)) (node (lf 828746454143238280) (lf 3408175) (lf 828746454143238280) (lf 828746454143238280)) (lf 132503030833297) (lf 51132458639373)) (node (node (lf 92919001325701) (lf 206716105818168) (lf 92919001325701) (lf 92919001325701)) (node (lf 10551960982613777367054) (lf 3260747) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 3825655849) (lf 16443416773)) (node (node (lf 95118293082253) (lf 140204578824383) (lf 95118293082253) (lf 95118293082253)) (node (lf 100617059360903) (lf 3285391) (lf 100617059360903) (lf 100617059360903)) (lf 35738356244511) (lf 123709890928797)) (node (node (lf 46732801155093) (lf 3178773) (lf 46732801155093) (lf 46732801155093)) (lf 59927477723173) (lf 55531042021381) (lf 7852564549))) (node (node (node (lf 1543577607) (lf 140203773452463) (lf 1543577607) (lf 1543577607)) (node (lf 10404368998033204142090) (lf 3424567) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 1532087) (lf 7449862219)) (node (node (lf 5033271307) (lf 139654890217706) (lf 5033271307) (lf 5033271307)) (node (lf 999903581552427150) (lf 3195219) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115288703145) (lf 14967038151)) (node (node (lf 1140973579) (lf 141304224555201) (lf 1140973579) (lf 1140973579)) (node (lf 97318121824421) (lf 3252619) (lf 97318121824421) (lf 97318121824421)) (lf 96114251527134608856891438) (lf 6510338135)) (node (node (lf 99516339626117) (lf 3490073) (lf 99516339626117) (lf 99516339626117)) (lf 96768634470540) (lf 1630279) (lf 16577847527))) (node (node (node (lf 13355835527) (lf 8389566565) (lf 13355835527) (lf 13355835527)) (node (lf 51129237069837) (lf 3244351) (lf 51129237069837) (lf 51129237069837)) (lf 16443187381) (lf 15101173905)) (node (node (lf 13624369291) (lf 14020088513050675216444) (lf 13624369291) (lf 13624369291)) (node (lf 99517413531813) (lf 3244381) (lf 99517413531813) (lf 99517413531813)) (lf 8254873643) (lf 977398781112287384)) (node (node (lf 96216999387275) (lf 3318163) (lf 96216999387275) (lf 96216999387275)) (node (lf 32438747504683) (lf 3277179) (lf 32438747504683) (lf 32438747504683)) (lf 140200551833775) (lf 140202833862815)) (node (node (lf 10256632915856673923078) (lf 3473695) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 91277957943849737030778894) (lf 40136939708425) (lf 7181262891)))) (node (node (node (node (lf 1106053) (lf 68726792429645) (lf 1106053) (lf 1106053)) (node (lf 1261038683667218452) (lf 3522857) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 132503030849709) (lf 58829979607051)) (node (node (lf 40134926082057) (lf 7986667575) (lf 40134926082057) (lf 40134926082057)) (node (lf 120956816359564) (lf 3260743) (lf 120956816359564) (lf 120956816359564)) (lf 16577405111) (lf 6241820693)) (node (node (lf 80999653353768227677749252) (lf 14093884496544902529086) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 3359079) (lf 56628540203047) (lf 56628540203047)) (lf 68723839311917) (lf 68725987057749)) (node (node (lf 9731956873) (lf 3490059) (lf 9731956873) (lf 9731956873)) (node (lf 129205167055019) (lf 1294366) (lf 129205167055019) (lf 129205167055019)) (lf 140750441922744) (lf 843877))) (node (node (node (lf 9463472261) (lf 69826438324271) (lf 9463472261) (lf 9463472261)) (node (lf 972878684850667656) (lf 3522863) (lf 972878684850667656) (lf 972878684850667656)) (lf 132504104607889) (lf 12249052438445024641036)) (node (node (lf 110511187435657) (lf 69827377979499) (lf 110511187435657) (lf 110511187435657)) (node (lf 122606218076311) (lf 3391821) (lf 122606218076311) (lf 122606218076311)) (lf 4362543157) (lf 1761367)) (node (node (lf 112710479093893) (lf 9445881521099733975230) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981531652230) (lf 3457393) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823350956087) (lf 139103053717709)) (node (node (lf 46732801122309) (lf 3293461) (lf 46732801122309) (lf 46732801122309)) (lf 11068532865973856059428) (lf 117111747322053) (lf 16443547845))) (node (node (node (lf 2617368583) (lf 1974385) (lf 2617368583) (lf 2617368583)) (node (lf 87421711769739) (lf 3211577) (lf 87421711769739) (lf 87421711769739)) (lf 3825639461) (lf 6375923727)) (node (node (lf 2885902347) (lf 68727732084845) (lf 2885902347) (lf 2885902347)) (node (lf 24741763391493) (lf 3342675) (lf 24741763391493) (lf 24741763391493)) (lf 864792845495992488) (lf 14430036119)) (node (node (lf 25840603766799) (lf 1157564759124213952) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318121824393) (lf 3375481) (lf 97318121824393) (lf 97318121824393)) (lf 106115691405471) (lf 6510338079)) (node (node (lf 954862087519248516) (lf 3277083) (lf 954862087519248516) (lf 954862087519248516)) (lf 34637770743847) (lf 56630687899719) (lf 15503777959))) (node (node (node (lf 1122313) (lf 7852564533) (lf 1122313) (lf 1122313)) (node (lf 51131384569877) (lf 3350935) (lf 51131384569877) (lf 51131384569877)) (lf 1098979476296204436) (lf 16174882961)) (node (node (lf 15944059559947) (lf 1153060609606975708) (lf 15944059559947) (lf 15944059559947)) (node (lf 125906229469349) (lf 3408225) (lf 125906229469349) (lf 125906229469349)) (lf 12819325083) (lf 6241869851)) (node (node (lf 96217938911371) (lf 3424517) (lf 96217938911371) (lf 96217938911371)) (node (lf 58827831877675) (lf 3391869) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548574) (lf 139652943757470)) (node (node (lf 100615985504407) (lf 3195173) (lf 100615985504407) (lf 100615985504407)) (lf 105015105904807) (lf 180324806475784) (lf 16846250187)))) (node (node (node (node (lf 1089541) (lf 110016824868412175078228012) (lf 1089541) (lf 1089541)) (node (lf 84122774184073) (lf 3326251) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783057) (lf 1679437)) (node (node (lf 92918464454791) (lf 140204310192311) (lf 92918464454791) (lf 92918464454791)) (node (lf 52231030431771) (lf 3408201) (lf 52231030431771) (lf 52231030431771)) (lf 16577388711) (lf 12544308438262509764628)) (node (node (lf 95117487743115) (lf 141304358985975) (lf 95117487743115) (lf 95117487743115)) (node (lf 10847144907794660253702) (lf 3539303) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 68723570810909) (lf 68725987057693)) (node (node (lf 11879456905) (lf 3293453) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064422538) (lf 1572928) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1613893) (lf 1892581))) (node (node (node (lf 10000375941) (lf 7449927727) (lf 10000375941) (lf 10000375941)) (node (lf 32437673631771) (lf 3277107) (lf 32437673631771) (lf 32437673631771)) (lf 8855301943827497320592) (lf 13758980293)) (node (node (lf 7379454313395251101828) (lf 68727731871803) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105014031999119) (lf 3539277) (lf 105014031999119) (lf 105014031999119)) (lf 35737953443865) (lf 7986667591)) (node (node (lf 7526974222789667537028) (lf 141304359002353) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31338833174537) (lf 3178869) (lf 31338833174537) (lf 31338833174537)) (lf 34638576082975) (lf 1135030266232471756)) (node (node (lf 10182981059645284720644) (lf 3227927) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 11068532865973856010252) (lf 117111478853765) (lf 1892455))) (node (node (node (lf 4765048839) (lf 202317723713644) (lf 4765048839) (lf 4765048839)) (node (lf 86871888846986) (lf 3506491) (lf 86871888846986) (lf 86871888846986)) (lf 4094074901) (lf 1504253957554880526)) (node (node (lf 9597722763) (lf 68727732019261) (lf 9597722763) (lf 9597722763)) (node (lf 55528088969221) (lf 3539285) (lf 55528088969221) (lf 55528088969221)) (lf 4228358203) (lf 123709622509721)) (node (node (lf 2080497675) (lf 3187075) (lf 2080497675) (lf 2080497675)) (node (lf 101716168319113) (lf 3473785) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117047) (lf 69825364451359)) (node (node (lf 47830836387863) (lf 3391773) (lf 47830836387863) (lf 47830836387863)) (lf 61027123585063) (lf 5839052807) (lf 8255283307))) (node (node (node (lf 22541666164743) (lf 139104664461493) (lf 22541666164743) (lf 22541666164743)) (node (lf 10478164998020038606868) (lf 3473729) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 3825655831) (lf 131955087179920)) (node (node (lf 42333143932939) (lf 2089087) (lf 42333143932939) (lf 42333143932939)) (node (lf 125905692565637) (lf 3514795) (lf 125905692565637) (lf 125905692565637)) (lf 16845856923) (lf 8255135819)) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 58827026554891) (lf 3506557) (lf 58827026554891) (lf 58827026554891)) (lf 35738356260921) (lf 193520556818524)) (node (node (lf 100615985488007) (lf 3326245) (lf 100615985488007) (lf 100615985488007)) (lf 131404458746027) (lf 14564270277) (lf 68727060930667)))) (node (node (node (node (lf 4630585349) (lf 62129856929839) (lf 4630585349) (lf 4630585349)) (node (lf 119309428007063) (lf 3457325) (lf 119309428007063) (lf 119309428007063)) (lf 97318390276241) (lf 59929625469003)) (node (node (lf 110512261111943) (lf 7986913337) (lf 110512261111943) (lf 110512261111943)) (node (lf 10551816850382935736334) (lf 3539273) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 35737953558569) (lf 14564368533)) (node (node (lf 112711552835723) (lf 141304358887647) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218610196615) (lf 3506539) (lf 96218610196615) (lf 96218610196615)) (lf 95509714830349899919687708) (lf 68725718491165)) (node (node (lf 29139004497941) (lf 3440913) (lf 29139004497941) (lf 29139004497941)) (node (lf 59926403964965) (lf 1966192) (lf 59926403964965) (lf 59926403964965)) (lf 55531042054213) (lf 1876069))) (node (node (node (lf 13221798021) (lf 140203907735783) (lf 13221798021) (lf 13221798021)) (node (lf 32437673615371) (lf 3424565) (lf 32437673615371) (lf 32437673615371)) (lf 483383) (lf 990904631520952460)) (node (node (lf 1138699) (lf 140204713140459) (lf 1138699) (lf 1138699)) (node (lf 855771350710796430) (lf 3457359) (lf 855771350710796430) (lf 855771350710796430)) (lf 94298575369917379513745432) (lf 14967054551)) (node (node (lf 7527046286980976582788) (lf 141304358904001) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1333088032240467976) (lf 3342709) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 69823216672815) (lf 1826911)) (node (node (lf 117108525703317) (lf 3375385) (lf 117108525703317) (lf 117108525703317)) (lf 97318390243469) (lf 954875284611965060) (lf 7986798663))) (node (node (node (lf 11208302727) (lf 16175194289) (lf 11208302727) (lf 11208302727)) (node (lf 15944730714125) (lf 3277117) (lf 15944730714125) (lf 15944730714125)) (lf 7852171285) (lf 15101173961)) (node (node (lf 10403045515) (lf 68727329235005) (lf 10403045515) (lf 10403045515)) (node (lf 10773348927599370633253) (lf 3391835) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 4228341803) (lf 119311307448473)) (node (node (lf 3154239495) (lf 3252619) (lf 3154239495) (lf 3154239495)) (node (lf 828755251310133384) (lf 3187075) (lf 828755251310133384) (lf 828755251310133384)) (lf 105015911243935) (lf 8523603999)) (node (node (lf 30238650327047) (lf 3522845) (lf 30238650327047) (lf 30238650327047)) (lf 11142328850567594852390) (lf 126458200129735) (lf 7449960523))) (node (node (node (lf 22541129293829) (lf 138554908508340) (lf 22541129293829) (lf 22541129293829)) (node (lf 86322065875085) (lf 3178821) (lf 86322065875085) (lf 86322065875085)) (lf 7986470967) (lf 745557)) (node (node (lf 42332338626565) (lf 69827243663455) (lf 42332338626565) (lf 42332338626565)) (node (lf 1026919682631049348) (lf 3228003) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 68723839311931) (lf 1810525)) (node (node (lf 1224988445433233416) (lf 3383707) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736881380184383498) (lf 3408255) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 175926223028284) (lf 15101321437)) (node (node (lf 963870386419851398) (lf 3260711) (lf 963870386419851398) (lf 963870386419851398)) (lf 8781505959783715651750) (lf 6107537483) (lf 68726792478765))))) (node (node (node (node (node (lf 90117) (lf 68727060930637) (lf 90117) (lf 90117)) (node (lf 31337759285257) (lf 3424553) (lf 31337759285257) (lf 31337759285257)) (lf 97318524526761) (lf 7181393995)) (node (node (lf 22541666230281) (lf 8523800631) (lf 22541666230281) (lf 22541666230281)) (node (lf 120956816408724) (lf 3342661) (lf 120956816408724) (lf 120956816408724)) (lf 12819308727) (lf 1744981)) (node (node (lf 42333143932933) (lf 69826975096895) (lf 42333143932933) (lf 42333143932933)) (node (lf 30239321546759) (lf 3424613) (lf 30239321546759) (lf 30239321546759)) (lf 35738221977629) (lf 51133398229021)) (node (node (lf 79724190736521) (lf 3358987) (lf 79724190736521) (lf 79724190736521)) (node (lf 102815948431499) (lf 1179664) (lf 102815948431499) (lf 102815948431499)) (lf 141300197695665) (lf 17248821469))) (node (node (node (lf 4630683653) (lf 69826572574767) (lf 4630683653) (lf 4630683653)) (node (lf 972861642219094152) (lf 3440943) (lf 972861642219094152) (lf 972861642219094152)) (lf 106114751733905) (lf 59928551661581)) (node (node (lf 110511187370117) (lf 25233899576) (lf 110511187370117) (lf 110511187370117)) (node (lf 86441664369572064459407374) (lf 3293515) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 3825655833) (lf 14295802005)) (node (node (lf 112710479126669) (lf 140204578693311) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 3375473) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956091) (lf 139103322218701)) (node (node (lf 29139004465157) (lf 3195157) (lf 29139004465157) (lf 29139004465157)) (lf 59926403915789) (lf 11953940561512800755716) (lf 7852564517))) (node (node (node (lf 2617319431) (lf 1144046262788374758) (lf 2617319431) (lf 2617319431)) (node (lf 10404369013426501156891) (lf 3473719) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12483739828) (lf 6375956495)) (node (node (lf 1812062219) (lf 138555311341754) (lf 1812062219) (lf 1812062219)) (node (lf 8191210140077751713934) (lf 3227987) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115288703129) (lf 16577716439)) (node (node (lf 17043571204103) (lf 141303419248833) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716168335525) (lf 3277175) (lf 101716168335525) (lf 101716168335525)) (lf 96114251527134608856891422) (lf 69825498701911)) (node (node (lf 117108525670533) (lf 3522841) (lf 117108525670533) (lf 117108525670533)) (lf 95119165653132) (lf 5839069255) (lf 16040911047))) (node (node (node (lf 11208417415) (lf 8389566549) (lf 11208417415) (lf 11208417415)) (node (lf 51131384569883) (lf 3277119) (lf 51131384569883) (lf 51131384569883)) (lf 12148056213) (lf 16174915729)) (node (node (lf 13624500363) (lf 14020088513050138345532) (lf 13624500363) (lf 13624500363)) (node (lf 95119098552453) (lf 3211615) (lf 95119098552453) (lf 95119098552453)) (lf 8254873627) (lf 6376104027)) (node (node (lf 87420906365063) (lf 3326211) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841543503883) (lf 3309947) (lf 25841543503883) (lf 25841543503883)) (lf 140200551833759) (lf 140202699579551)) (node (node (lf 10256777044238889312262) (lf 3490079) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 97318524510351) (lf 180324806475844) (lf 109412288176133265261412394)))) (node (node (node (node (lf 1138821) (lf 68726792429613) (lf 1138821) (lf 1138821)) (node (lf 10330428896601853558792) (lf 3244331) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106114751783081) (lf 12175328519691929477130)) (node (node (lf 79790579942186610048679940) (lf 13798732086115580952630) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1302559) (lf 3293511) (lf 1302559) (lf 1302559)) (lf 12819292311) (lf 7852433477)) (node (node (lf 81000833945388945089052676) (lf 14093884496544902398014) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56628003266567) (lf 3424615) (lf 56628003266567) (lf 56628003266567)) (lf 68723839311901) (lf 53332555767837)) (node (node (lf 11879456911) (lf 3522827) (lf 11879456911) (lf 11879456911)) (node (lf 129204361715851) (lf 1376296) (lf 129204361715851) (lf 129204361715851)) (lf 140750441922736) (lf 876645))) (node (node (node (lf 10000343173) (lf 7449960495) (lf 10000343173) (lf 10000343173)) (node (lf 972878684850651272) (lf 3162419) (lf 972878684850651272) (lf 972878684850651272)) (lf 7084346957107568115856) (lf 12249124496039062568972)) (node (node (lf 110512261177481) (lf 69827377979483) (lf 110512261177481) (lf 110512261177481)) (node (lf 105014032031887) (lf 3440973) (lf 105014032031887) (lf 105014032031887)) (lf 31339638497305) (lf 6376054855)) (node (node (lf 112711552835717) (lf 9445881521099197104318) (lf 112711552835717) (lf 112711552835717)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (lf 35738356146207) (lf 121510330736797)) (node (node (lf 10182836931263069331460) (lf 3326229) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 11068532857727317475340) (lf 125907840344261) (lf 16443547813))) (node (node (node (lf 4764852231) (lf 202317723713644) (lf 4764852231) (lf 4764852231)) (node (lf 102815008792731) (lf 3326265) (lf 102815008792731) (lf 102815008792731)) (lf 3825639445) (lf 7449665551)) (node (node (lf 5033385995) (lf 68727732084829) (lf 5033385995) (lf 5033385995)) (node (lf 55528357437477) (lf 3391829) (lf 55528357437477) (lf 55528357437477)) (lf 864792845495992472) (lf 16577650839)) (node (node (lf 2080514063) (lf 1157564758318907584) (lf 2080514063) (lf 2080514063)) (node (lf 101716168335497) (lf 3408249) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117051) (lf 69825498701855)) (node (node (lf 1237015) (lf 3293467) (lf 1237015) (lf 1237015)) (lf 25841409253391) (lf 47833655336967) (lf 1108016365720617126))) (node (node (node (lf 13745036271623) (lf 7852433461) (lf 13745036271623) (lf 13745036271623)) (node (lf 51131384569869) (lf 3375425) (lf 51131384569869) (lf 51131384569869)) (lf 1499191) (lf 16175079569)) (node (node (lf 24740152582155) (lf 140754468946140) (lf 24740152582155) (lf 24740152582155)) (node (lf 125905424130181) (lf 3440993) (lf 125905424130181) (lf 125905424130181)) (lf 16845889723) (lf 6376087627)) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (node (lf 58826892337163) (lf 3416479) (lf 58826892337163) (lf 58826892337163)) (lf 9371810785588751483038) (lf 1843297)) (node (node (lf 118208171548823) (lf 3227941) (lf 118208171548823) (lf 118208171548823)) (lf 96218744414351) (lf 180324806459400) (lf 16846250155)))) (node (node (node (node (lf 872488965) (lf 1957999) (lf 872488965) (lf 872488965)) (node (lf 101715094462613) (lf 3375405) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607919) (lf 51132458688581)) (node (node (lf 110510650499207) (lf 139654554501334) (lf 110510650499207) (lf 110510650499207)) (node (lf 34636696838159) (lf 3424585) (lf 34636696838159) (lf 34636696838159)) (lf 16577388695) (lf 14832836821)) (node (node (lf 112709673787531) (lf 141304358985967) (lf 112709673787531) (lf 112709673787531)) (node (lf 10847144912192706764806) (lf 3359083) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 68723570745373) (lf 68725718556749)) (node (node (lf 792713258540826760) (lf 3244303) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1417261) (lf 1638472) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 1925349))) (node (node (node (lf 11074117765) (lf 8523735087) (lf 11074117765) (lf 11074117765)) (node (lf 50029859676187) (lf 3309875) (lf 50029859676187) (lf 50029859676187)) (lf 8855301943827497287824) (lf 14832738501)) (node (node (lf 7379454317793297612932) (lf 69827243630683) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 122606218043535) (lf 3359055) (lf 122606218043535) (lf 122606218043535)) (lf 4362543145) (lf 5839052823)) (node (node (lf 7527046280383705464964) (lf 141304359002337) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31338833158153) (lf 3195253) (lf 31338833158153) (lf 31338833158153)) (lf 69823216705583) (lf 1008927826794610844)) (node (node (lf 10182981059645553156100) (lf 3277079) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 97318390292645) (lf 125907571875973) (lf 7986864231))) (node (node (node (lf 79187223900077411688054791) (lf 24696987758) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102265051635850) (lf 3522875) (lf 102265051635850) (lf 102265051635850)) (lf 7852236853) (lf 1504262753647902734)) (node (node (lf 10403029131) (lf 68727731888189) (lf 10403029131) (lf 10403029131)) (node (lf 55528894341157) (lf 3359063) (lf 55528894341157) (lf 55528894341157)) (lf 4094124075) (lf 119311441666201)) (node (node (lf 3154239499) (lf 3195139) (lf 3154239499) (lf 3154239499)) (node (lf 6789194545579406164104) (lf 3506553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691307167) (lf 8523604055)) (node (node (lf 30238247673863) (lf 3440925) (lf 30238247673863) (lf 30238247673863)) (lf 61026049777679) (lf 6912794631) (lf 7315742795))) (node (node (node (lf 40133852209159) (lf 139104664330421) (lf 40133852209159) (lf 40133852209159)) (node (lf 10478164998020038606860) (lf 3506497) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 7986421815) (lf 131956429357200)) (node (node (lf 42334217674763) (lf 69827243729007) (lf 42334217674763) (lf 42334217674763)) (node (lf 1026919682631073957) (lf 3539297) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1126004372998013082) (lf 6107521051)) (node (node (lf 1187857) (lf 3522821) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833034) (lf 3539325) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 1441187619047702584) (lf 193520556818524)) (node (node (lf 118208171532423) (lf 3162407) (lf 118208171532423) (lf 118208171532423)) (lf 131403384971407) (lf 13490495625) (lf 62129722712141)))) (node (node (node (node (lf 1409392645) (lf 69826572574823) (lf 1409392645) (lf 1409392645)) (node (lf 101715094446217) (lf 3506477) (lf 101715094446217) (lf 101715094446217)) (lf 132503030833321) (lf 51132458688525)) (node (node (lf 84122371432581) (lf 25233899636) (lf 84122371432581) (lf 84122371432581)) (node (lf 10551960965571011592206) (lf 3162443) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35737953558553) (lf 14832804037)) (node (node (lf 86321394720901) (lf 140204578889967) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005338443943) (lf 3178861) (lf 127005338443943) (lf 127005338443943)) (lf 95509714816837451367415836) (lf 105181121517887267174711324)) (node (node (lf 46731190542357) (lf 3457297) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538124898317) (lf 2064508) (lf 33538124898317) (lf 33538124898317)) (lf 46734143692805) (lf 7852630117))) (node (node (node (lf 7231862348606289805445) (lf 132507192058031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 50029859659787) (lf 3506485) (lf 50029859659787) (lf 50029859659787)) (lf 168229171806260) (lf 6375956551)) (node (node (lf 1006739467) (lf 140204713140411) (lf 1006739467) (lf 1006739467)) (node (lf 999886538786652302) (lf 3490127) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115288719529) (lf 14564384967)) (node (node (lf 1171471) (lf 141304358772929) (lf 1171471) (lf 1171471)) (node (lf 10920724715757726105608) (lf 3162487) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216672799) (lf 6510338139)) (node (node (lf 99516071190661) (lf 3408153) (lf 99516071190661) (lf 99516071190661)) (lf 792728653582860428) (lf 1026932878649892996) (lf 7986798631))) (node (node (node (lf 13355786375) (lf 17248952497) (lf 13355786375) (lf 13355786375)) (node (lf 33537051025429) (lf 3309885) (lf 33537051025429) (lf 33537051025429)) (lf 93091568025198314593222676) (lf 16174915785)) (node (node (lf 11476787339) (lf 68726792364093) (lf 11476787339) (lf 11476787339)) (node (lf 10773348923201055662084) (lf 3473755) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 4228341787) (lf 123709622395033)) (node (node (lf 3154370575) (lf 3260675) (lf 3154370575) (lf 3154370575)) (node (lf 828759099802173576) (lf 3195259) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551866543) (lf 105785658228184424664186910)) (node (node (lf 47830836371463) (lf 3359007) (lf 47830836371463) (lf 47830836371463)) (lf 11142328842320922066958) (lf 117661167575174) (lf 7449960491))) (node (node (node (lf 40133315338245) (lf 134705476960436) (lf 40133315338245) (lf 40133315338245)) (node (lf 121506572230805) (lf 3195205) (lf 121506572230805) (lf 121506572230805)) (lf 3691307031) (lf 745559)) (node (node (lf 24740957921293) (lf 69827243663423) (lf 24740957921293) (lf 24740957921293)) (node (lf 1368103) (lf 3260771) (lf 1368103) (lf 1368103)) (lf 33539064438813) (lf 53332555817037)) (node (node (lf 1224988445433233416) (lf 3424519) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736881380318601226) (lf 3441023) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 175926223028280) (lf 141302345490653)) (node (node (lf 1253401) (lf 3309863) (lf 1253401) (lf 1253401)) (lf 8781442908838841073806) (lf 7181279307) (lf 59930564993069))))) (node (node (node (node (node (lf 90119) (lf 68727060930605) (lf 90119) (lf 90119)) (node (lf 10330428896601853558792) (lf 3457321) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106114751783085) (lf 6107521035)) (node (node (lf 40133852274697) (lf 7986798679) (lf 40133852274697) (lf 40133852274697)) (node (lf 120956816408716) (lf 3211591) (lf 120956816408716) (lf 120956816408716)) (lf 12416639143) (lf 6241820741)) (node (node (lf 42334217674757) (lf 69826438225983) (lf 42334217674757) (lf 42334217674757)) (node (lf 56628540153895) (lf 3506533) (lf 56628540153895) (lf 56628540153895)) (lf 68723839311925) (lf 68725718605853)) (node (node (lf 9731956877) (lf 3391755) (lf 9731956877) (lf 9731956877)) (node (lf 129205167038635) (lf 1245208) (lf 129205167038635) (lf 129205167038635)) (lf 106115624272048) (lf 17248821465))) (node (node (node (lf 4630814725) (lf 7584210991) (lf 4630814725) (lf 4630814725)) (node (lf 972878684850667668) (lf 3457327) (lf 972878684850667668) (lf 972878684850667668)) (lf 132504104607913) (lf 59929625468941)) (node (node (lf 110512261111941) (lf 25233883192) (lf 110512261111941) (lf 110512261111941)) (node (lf 87421577519247) (lf 3342667) (lf 87421577519247) (lf 87421577519247)) (lf 35737953542185) (lf 16443416725)) (node (node (lf 112711552868493) (lf 9445881521099734106334) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005338427527) (lf 3408241) (lf 127005338427527) (lf 127005338427527)) (lf 35738356211759) (lf 123709890863261)) (node (node (lf 46731190509573) (lf 3227925) (lf 46731190509573) (lf 46731190509573)) (lf 59927477723149) (lf 11953940565910847266820) (lf 6778560549))) (node (node (node (lf 4764803079) (lf 1080995317913796782) (lf 4764803079) (lf 4764803079)) (node (lf 10404369013426366930954) (lf 3506487) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1482805) (lf 7449698319)) (node (node (lf 2885804043) (lf 139654822969530) (lf 2885804043) (lf 2885804043)) (node (lf 1351717) (lf 3277139) (lf 1351717) (lf 1351717)) (lf 101716973658265) (lf 14967038103)) (node (node (lf 25839664226311) (lf 1157564759124345056) (lf 25839664226311) (lf 25839664226311)) (node (lf 92919941079177) (lf 3309943) (lf 92919941079177) (lf 92919941079177)) (lf 96114251522628260181950494) (lf 53332690001951)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (lf 96768634421388) (lf 6912811079) (lf 16040911015))) (node (node (node (lf 13355901063) (lf 8389566517) (lf 13355901063) (lf 13355901063)) (node (lf 33537050976269) (lf 3309887) (lf 33537050976269) (lf 33537050976269)) (lf 16443154597) (lf 16175079625)) (node (node (lf 7453250302387237781643) (lf 14020088509751603462204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 125905692598437) (lf 3318163) (lf 125905692598437) (lf 125905692598437)) (lf 94905178124558541550600218) (lf 6241869899)) (node (node (lf 96216999387271) (lf 3350935) (lf 96216999387271) (lf 96216999387271)) (node (lf 58827026571307) (lf 3342715) (lf 58827026571307) (lf 58827026571307)) (lf 140200551768223) (lf 139653010940118)) (node (node (lf 10256777044239291965446) (lf 3522847) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 97318524477583) (lf 1477220814650114056) (lf 16846282987)))) (node (node (node (node (lf 1138823) (lf 59930162339885) (lf 1138823) (lf 1138823)) (node (lf 1261038683667218440) (lf 3260715) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 97318524493969) (lf 15705145547)) (node (node (lf 79791760605869319544422404) (lf 140204310323415) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34636696870935) (lf 3342663) (lf 34636696870935) (lf 34636696870935)) (lf 16577454263) (lf 5704818709)) (node (node (lf 81000834017453136196747268) (lf 14093884496544365527102) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 56628540137479) (lf 3457383) (lf 56628540137479) (lf 56628540137479)) (lf 33538661785629) (lf 68725987057741)) (node (node (lf 9731940489) (lf 3178765) (lf 9731940489) (lf 9731940489)) (node (lf 1053937981860438154) (lf 1409068) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1153027620231119024) (lf 876647))) (node (node (node (lf 11074084997) (lf 8523735143) (lf 11074084997) (lf 11074084997)) (node (lf 1269787) (lf 3195187) (lf 1269787) (lf 1269787)) (lf 8855301943827497320616) (lf 12249124504285601153036)) (node (node (lf 110512261243017) (lf 69827377979451) (lf 110512261243017) (lf 110512261243017)) (node (lf 122606218076303) (lf 3457357) (lf 122606218076303) (lf 122606218076303)) (lf 3825639465) (lf 7986733143)) (node (node (lf 112711552966797) (lf 9445881518900173848766) (lf 112711552966797) (lf 112711552966797)) (node (lf 31338833174565) (lf 3506545) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956079) (lf 139103053717661)) (node (node (lf 10182981046451145187332) (lf 3162391) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 11068532865973856059404) (lf 112713432342661) (lf 15369543845))) (node (node (node (lf 2617434119) (lf 202317723713644) (lf 2617434119) (lf 2617434119)) (node (lf 102814874558603) (lf 3391803) (lf 102814874558603) (lf 102814874558603)) (lf 7852204085) (lf 7449862159)) (node (node (lf 5033517067) (lf 68727732084797) (lf 5033517067) (lf 5033517067)) (node (lf 29139809902597) (lf 3473749) (lf 29139809902597) (lf 29139809902597)) (lf 833265998702641304) (lf 9076798002144061472918)) (node (node (lf 3154255887) (lf 1157563658807279808) (lf 3154255887) (lf 3154255887)) (node (lf 101716705222821) (lf 3424633) (lf 101716705222821) (lf 101716705222821)) (lf 106115691372719) (lf 8523604059)) (node (node (lf 17044108140551) (lf 3326235) (lf 17044108140551) (lf 17044108140551)) (lf 34637770743823) (lf 56629748359175) (lf 1925227))) (node (node (node (lf 22541129293831) (lf 13724936101521842143284) (lf 22541129293831) (lf 22541129293831)) (node (lf 10478020865789331144716) (lf 3408193) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4228325431) (lf 131956429390024)) (node (node (lf 42332338626571) (lf 139105000128732) (lf 42332338626571) (lf 42332338626571)) (node (lf 99517413499013) (lf 3473761) (lf 99517413499013) (lf 99517413499013)) (lf 12550758555) (lf 8255168603)) (node (node (lf 711647915559436422) (lf 3457285) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 32438747488267) (lf 3441021) (lf 32438747488267) (lf 32438747488267)) (lf 9371806279240076607646) (lf 193520556818524)) (node (node (lf 118207768879239) (lf 3260709) (lf 118207768879239) (lf 118207768879239)) (lf 131403384971431) (lf 13490512069) (lf 15772246187)))) (node (node (node (node (lf 1409359877) (lf 69826572574827) (lf 1409359877) (lf 1409359877)) (node (lf 119307280507029) (lf 3391789) (lf 119307280507029) (lf 119307280507029)) (lf 132503030849681) (lf 59928551710789)) (node (node (lf 92919001325703) (lf 139654554370230) (lf 92919001325703) (lf 92919001325703)) (node (lf 52231030431767) (lf 3457353) (lf 52231030431767) (lf 52231030431767)) (lf 9076653869361651826838) (lf 14564368581)) (node (node (lf 95118293049483) (lf 141304358985951) (lf 95118293049483) (lf 95118293049483)) (node (lf 10847144912193109417990) (lf 3391851) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 95507501207548606221221916) (lf 51132995575837)) (node (node (lf 1220629) (lf 3375377) (lf 1220629) (lf 1220629)) (node (lf 33538124898341) (lf 1671244) (lf 33538124898341) (lf 33538124898341)) (lf 55530505183301) (lf 1925351))) (node (node (node (lf 13221601413) (lf 140203907735787) (lf 13221601413) (lf 13221601413)) (node (lf 50029725442059) (lf 3326259) (lf 50029725442059) (lf 50029725442059)) (lf 450613) (lf 13758931085)) (node (node (lf 7379454317793767399558) (lf 13946297033705294348346) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 122608365592727) (lf 3408207) (lf 122608365592727) (lf 122608365592727)) (lf 4362543129) (lf 7986667543)) (node (node (lf 7527046286980976582794) (lf 141304359002305) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920724715757726105608) (lf 3277173) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216705567) (lf 1135030266232406172)) (node (node (lf 86321931657349) (lf 3293463) (lf 86321931657349) (lf 86321931657349)) (lf 97318390292621) (lf 117111747289221) (lf 7449927751))) (node (node (node (lf 9597689991) (lf 24696987756) (lf 9597689991) (lf 9597689991)) (node (lf 102265185853578) (lf 3178813) (lf 102265185853578) (lf 102265185853578)) (lf 3557072917) (lf 1504262754990112782)) (node (node (lf 11476770955) (lf 68727329366109) (lf 11476770955) (lf 11476770955)) (node (lf 55528357404677) (lf 3424599) (lf 55528357404677) (lf 55528357404677)) (lf 4094124059) (lf 123709622493385)) (node (node (lf 25840603750407) (lf 3219847) (lf 25840603750407) (lf 25840603750407)) (node (lf 828759099802173604) (lf 3539321) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200686117039) (lf 6376054815)) (node (node (lf 47830433718279) (lf 3473693) (lf 47830433718279) (lf 47830433718279)) (lf 61027123585039) (lf 12027736550504451858438) (lf 7315742763))) (node (node (node (lf 40134925950983) (lf 138554908639444) (lf 40134925950983) (lf 40134925950983)) (node (lf 85837127663780156267462668) (lf 3522881) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4228309031) (lf 1080987069563076752)) (node (node (lf 15944059559941) (lf 69827243728991) (lf 15944059559941) (lf 15944059559941)) (node (lf 1026915284316102788) (lf 3162467) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738222026797) (lf 8255135771)) (node (node (lf 9346855575561) (lf 3547567) (lf 9346855575561) (lf 9346855575561)) (node (lf 10994736881380318609451) (lf 3359103) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1441187619047702584) (lf 23623114846)) (node (node (lf 963857191877664902) (lf 3211559) (lf 963857191877664902) (lf 963857191877664902)) (lf 131403384938639) (lf 972888033719779464) (lf 62129722712109)))) (node (node (node (node (lf 2483134469) (lf 7584211047) (lf 2483134469) (lf 2483134469)) (node (lf 119307280490633) (lf 3522861) (lf 119307280490633) (lf 119307280490633)) (lf 106114751766673) (lf 59928551710733)) (node (node (lf 92918464454789) (lf 206716105818168) (lf 92918464454789) (lf 92918464454789)) (node (lf 10551960982613777399830) (lf 3195211) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4362543159) (lf 16443482325)) (node (node (lf 95117487743109) (lf 140204578889919) (lf 95117487743109) (lf 95117487743109)) (node (lf 100616656707719) (lf 3244397) (lf 100616656707719) (lf 100616656707719)) (lf 1564735) (lf 123709890928845)) (node (node (lf 29138736029701) (lf 3490065) (lf 29138736029701) (lf 29138736029701)) (node (lf 59927477723179) (lf 2080894) (lf 59927477723179) (lf 59927477723179)) (lf 55530236715013) (lf 7315693637))) (node (node (node (lf 1105927) (lf 140203907735727) (lf 1105927) (lf 1105927)) (node (lf 50031738740763) (lf 3522869) (lf 50031738740763) (lf 50031738740763)) (lf 1499317) (lf 7449698375)) (node (node (lf 1812045835) (lf 139105067163835) (lf 1812045835) (lf 1812045835)) (node (lf 999903581552459926) (lf 3539279) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115288719513) (lf 16577667287)) (node (node (lf 17043571204107) (lf 141304224686305) (lf 17043571204107) (lf 17043571204107)) (node (lf 1333096278779019272) (lf 3211639) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 69823216607263) (lf 69825498701915)) (node (node (lf 117108257235077) (lf 3424537) (lf 117108257235077) (lf 117108257235077)) (lf 96768634470564) (lf 1026937276696404100) (lf 6912794663))) (node (node (node (lf 10134610055) (lf 140753663541424) (lf 10134610055) (lf 10134610055)) (node (lf 51129237069845) (lf 3326269) (lf 51129237069845) (lf 51129237069845)) (lf 12416622757) (lf 13758963857)) (node (node (lf 13624270987) (lf 14020088513050675347548) (lf 13624270987) (lf 13624270987)) (node (lf 10773348927599102173188) (lf 3490139) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8254906427) (lf 1008925627905638600)) (node (node (lf 81604190059559036492267526) (lf 3285391) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 828759099802157192) (lf 3219847) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551866527) (lf 140202833862871)) (node (node (lf 47832447049751) (lf 3408159) (lf 47832447049751) (lf 47832447049751)) (lf 11142328850567594852366) (lf 126458200121478) (lf 8255266891))) (node (node (node (lf 22541666164741) (lf 2023543) (lf 22541666164741) (lf 22541666164741)) (node (lf 121506572230797) (lf 3227973) (lf 121506572230797) (lf 121506572230797)) (lf 7986405415) (lf 185823505596500)) (node (node (lf 42333143965709) (lf 69827243532351) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239724216359) (lf 3309923) (lf 30239724216359) (lf 30239724216359)) (lf 68723570860077) (lf 68725987057755)) (node (node (lf 149534722342924) (lf 3178761) (lf 149534722342924) (lf 149534722342924)) (node (lf 102816082665643) (lf 3473791) (lf 102816082665643) (lf 102816082665643)) (lf 175926223011896) (lf 15101321433)) (node (node (lf 13745439023113) (lf 3326247) (lf 13745439023113) (lf 13745439023113)) (lf 8781505959783715651726) (lf 5167996939) (lf 68727060930661))))) (node (node (node (node (node (lf 141837671120900) (lf 62129722466349) (lf 141837671120900) (lf 141837671120900)) (node (lf 1261021641035644936) (lf 3506473) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 97318524526737) (lf 7181262859)) (node (node (lf 40134926016521) (lf 7986798647) (lf 40134926016521) (lf 40134926016521)) (node (lf 990878240020267148) (lf 3227975) (lf 990878240020267148) (lf 990878240020267148)) (lf 12416639127) (lf 7852499029)) (node (node (lf 42334217805837) (lf 14093884496544902529118) (lf 42334217805837) (lf 42334217805837)) (node (lf 56627600613383) (lf 3539301) (lf 56627600613383) (lf 56627600613383)) (lf 35738221912093) (lf 53332555767885)) (node (node (lf 97316511015049) (lf 3457291) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816082649227) (lf 1277980) (lf 102816082649227) (lf 102816082649227)) (lf 1153027620231119024) (lf 1153045214564942040))) (node (node (node (lf 78582687194285503361908741) (lf 8523735147) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7969822186296669536392) (lf 3506479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132503030800529) (lf 12249124504285601153092)) (node (node (lf 92919001391241) (lf 2056315) (lf 92919001391241) (lf 92919001391241)) (node (lf 105014032031895) (lf 3375437) (lf 105014032031895) (lf 105014032031895)) (lf 35737953542169) (lf 9003002018649834291348)) (node (node (lf 95118293049477) (lf 9445881521099734106302) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981128999046) (lf 3441009) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738356211743) (lf 139103322218653)) (node (node (lf 46732801187861) (lf 3277077) (lf 46732801187861) (lf 46732801187861)) (lf 11068316684945203691532) (lf 11953940565911115702276) (lf 13134604257418382180388))) (node (node (node (lf 1543626759) (lf 1144045712696983726) (lf 1543626759) (lf 1543626759)) (node (lf 10404369013426501148682) (lf 3522871) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 4094107701) (lf 7449862215)) (node (node (lf 5033287691) (lf 2072701) (lf 5033287691) (lf 5033287691)) (node (lf 29140078370853) (lf 3293523) (lf 29140078370853) (lf 29140078370853)) (lf 106115288604825) (lf 16577650887)) (node (node (lf 1140973575) (lf 1157564759124345024) (lf 1140973575) (lf 1140973575)) (node (lf 101716705222823) (lf 3342711) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405487) (lf 8523620447)) (node (node (lf 954862087250813060) (lf 3244315) (lf 954862087250813060) (lf 954862087250813060)) (lf 1433647) (lf 4899528711) (lf 16577781927))) (node (node (node (lf 7305658333200028598407) (lf 7852564565) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 51129237020685) (lf 3326271) (lf 51129237020685) (lf 51129237020685)) (lf 16443154581) (lf 15101141137)) (node (node (lf 1155085) (lf 140754468946164) (lf 1155085) (lf 1155085)) (node (lf 99517145063557) (lf 3375457) (lf 99517145063557) (lf 99517145063557)) (lf 12819325099) (lf 8255152219)) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (node (lf 32438613270539) (lf 3375485) (lf 32438613270539) (lf 32438613270539)) (lf 9371810785588751548590) (lf 123160269340830)) (node (node (lf 87421443301511) (lf 3178789) (lf 87421443301511) (lf 87421443301511)) (lf 131403519221903) (lf 1477220814650114056) (lf 16040943787)))) (node (node (node (node (lf 9262121092) (lf 68726792233005) (lf 9262121092) (lf 9262121092)) (node (lf 1261038683667202056) (lf 3309867) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 132503030849705) (lf 15705137290)) (node (node (lf 84122371432583) (lf 140204310323383) (lf 84122371432583) (lf 84122371432583)) (node (lf 34636696870927) (lf 3375433) (lf 34636696870927) (lf 34636696870927)) (lf 12282290327) (lf 7852433429)) (node (node (lf 86321394720907) (lf 14093884494345342271550) (lf 86321394720907) (lf 86321394720907)) (node (lf 10846928735012546469894) (lf 3506535) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 68723570810925) (lf 53332555702301)) (node (node (lf 11879456909) (lf 3244301) (lf 11879456909) (lf 11879456909)) (node (lf 1053944578930204810) (lf 1425454) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 140750441873584) (lf 194620672491620))) (node (node (node (lf 13221568645) (lf 69826438291503) (lf 13221568645) (lf 13221568645)) (node (lf 17044376608779) (lf 3227955) (lf 17044376608779) (lf 17044376608779)) (lf 8855234388183685070992) (lf 12249124504285601103884)) (node (node (lf 7379382255801213173892) (lf 68727732002907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122608365592731) (lf 3490125) (lf 122608365592731) (lf 122608365592731)) (lf 3825639449) (lf 6376054807)) (node (node (lf 6346382602072256233604) (lf 9408965512754617893054) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 22542605918217) (lf 3539313) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956063) (lf 139103053652125)) (node (node (lf 10182981059645553180693) (lf 3211543) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 90673421238057828838834188) (lf 125908377215173) (lf 134155788124324))) (node (node (node (lf 4764917767) (lf 202317723713644) (lf 4764917767) (lf 4764917767)) (node (lf 102815008776331) (lf 3473723) (lf 102815008776331) (lf 102815008776331)) (lf 4094074917) (lf 1504262754990112838)) (node (node (lf 80396297311661228071944203) (lf 68727732019293) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 55528894308389) (lf 3490133) (lf 55528894308389) (lf 55528894308389)) (lf 1531963) (lf 123709622509769)) (node (node (lf 25840603750411) (lf 3162371) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318121808009) (lf 3449251) (lf 97318121808009) (lf 97318121808009)) (lf 106115691372703) (lf 6376087583)) (node (node (lf 30238650343447) (lf 3375389) (lf 30238650343447) (lf 30238650343447)) (lf 61027123585067) (lf 6912925767) (lf 7449976939))) (node (node (node (lf 40133315338247) (lf 139104664461525) (lf 40133315338247) (lf 40133315338247)) (node (lf 10478164980977407000588) (lf 3440961) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 3825655847) (lf 123158994157712)) (node (node (lf 24740957888523) (lf 140754468896988) (lf 24740957888523) (lf 24740957888523)) (node (lf 125906229502117) (lf 3490145) (lf 125906229502117) (lf 125906229502117)) (lf 16845856939) (lf 6376087579)) (node (node (lf 783705509597364358) (lf 3482023) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 58827831894059) (lf 3473789) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 193520556818524)) (node (node (lf 118209782161559) (lf 3309861) (lf 118209782161559) (lf 118209782161559)) (lf 105015105904783) (lf 13490512009) (lf 1126030764498567338)))) (node (node (node (node (lf 2483101701) (lf 7584211051) (lf 2483101701) (lf 2483101701)) (node (lf 101715094462601) (lf 3440941) (lf 101715094462601) (lf 101715094462601)) (lf 106114751766697) (lf 42336231399437)) (node (node (lf 110511187370119) (lf 135805122822326) (lf 110511187370119) (lf 110511187370119)) (node (lf 52231030431759) (lf 3490121) (lf 52231030431759) (lf 52231030431759)) (lf 1515577) (lf 16443449557)) (node (node (lf 112710479093899) (lf 141304358985919) (lf 112710479093899) (lf 112710479093899)) (node (lf 100617059377319) (lf 3457387) (lf 100617059377319) (lf 100617059377319)) (lf 95509714830349899919687724) (lf 68725718556701)) (node (node (lf 15944596496389) (lf 3408145) (lf 15944596496389) (lf 15944596496389)) (node (lf 24741897609229) (lf 1835104) (lf 24741897609229) (lf 24741897609229)) (lf 42336097181701) (lf 15705358564))) (node (node (node (lf 11074183301) (lf 132507192090799) (lf 11074183301) (lf 11074183301)) (node (lf 50031738724379) (lf 3391797) (lf 50031738724379) (lf 50031738724379)) (lf 483381) (lf 14832738445)) (node (node (lf 7379454317793767399556) (lf 13946306040904549089338) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 122608365592719) (lf 3440975) (lf 122608365592719) (lf 122608365592719)) (lf 3825541145) (lf 12618104422856248573974)) (node (node (lf 7527046286980775231620) (lf 141304358904033) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1333096278779019300) (lf 3309941) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 34638307647519) (lf 1135028616360984732)) (node (node (lf 99516339658901) (lf 3326231) (lf 99516339658901) (lf 99516339658901)) (lf 95119232770189) (lf 1026937276964864197) (lf 7449927719))) (node (node (node (lf 10134560903) (lf 17248952559) (lf 10134560903) (lf 10134560903)) (node (lf 1286173) (lf 3244349) (lf 1286173) (lf 1286173)) (lf 7852171301) (lf 1504262754990080014)) (node (node (lf 13624254603) (lf 68727329366077) (lf 13624254603) (lf 13624254603)) (node (lf 10773132750418941878276) (lf 3359067) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 8254890043) (lf 123709622493337)) (node (node (lf 2080497671) (lf 3227907) (lf 2080497671) (lf 2080497671)) (node (lf 792726454291169416) (lf 3162491) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200686117023) (lf 69825364418591)) (node (node (lf 47832447000599) (lf 3490077) (lf 47832447000599) (lf 47832447000599)) (lf 11142112669538808283150) (lf 118210990497927) (lf 8255299691))) (node (node (node (lf 13745036271621) (lf 138554908639412) (lf 13745036271621) (lf 13745036271621)) (node (lf 10478164998020038557708) (lf 3547567) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4228309015) (lf 712789)) (node (node (lf 24740152582149) (lf 69827243728959) (lf 24740152582149) (lf 24740152582149)) (node (lf 1026919682362613892) (lf 3195235) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738222026781) (lf 104576584825608357357895706)) (node (node (lf 1224988445433233416) (lf 3358983) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 10994736874783114616842) (lf 3383707) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1441187619047702584) (lf 23623114844)) (node (node (lf 963870386017198214) (lf 3227943) (lf 963870386017198214) (lf 963870386017198214)) (lf 7010555477762724118670) (lf 1663051) (lf 68726792478797)))) (node (node (node (node (lf 4630618117) (lf 62129856897071) (lf 4630618117) (lf 4630618117)) (node (lf 119309428007061) (lf 3359023) (lf 119309428007061) (lf 119309428007061)) (lf 132504104607917) (lf 59929625468997)) (node (node (lf 110510650499205) (lf 206716105818168) (lf 110510650499205) (lf 110510650499205)) (node (lf 10551960982613777399822) (lf 3244363) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 31339772715033) (lf 14832803989)) (node (node (lf 112709673787525) (lf 140204578824415) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875314855) (lf 3260781) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244527) (lf 139103322218709)) (node (node (lf 46730922074117) (lf 3522833) (lf 46730922074117) (lf 46730922074117)) (lf 33538124849165) (lf 55530505150469) (lf 7315693605))) (node (node (node (lf 1006706695) (lf 140203773485231) (lf 1006706695) (lf 1006706695)) (node (lf 50031738707979) (lf 3359031) (lf 50031738707979) (lf 50031738707979)) (lf 1532085) (lf 5033746447)) (node (node (lf 2885787659) (lf 140204578791611) (lf 2885787659) (lf 2885787659)) (node (lf 999903581552459918) (lf 3162451) (lf 999903581552459918) (lf 999903581552459918)) (lf 101717107875993) (lf 14564384919)) (node (node (lf 25839664226315) (lf 141304224686273) (lf 25839664226315) (lf 25839664226315)) (node (lf 1333096278779002888) (lf 3228023) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 96111964126363120197550110) (lf 53332690034719)) (node (node (lf 117110136316053) (lf 3473689) (lf 117110136316053) (lf 117110136316053)) (lf 792728653582860428) (lf 1026937276964839556) (lf 13208400242012120989734))) (node (node (node (lf 11208351879) (lf 2007157) (lf 11208351879) (lf 11208351879)) (node (lf 33537051025421) (lf 3211583) (lf 33537051025421) (lf 33537051025421)) (lf 12416622741) (lf 16175079629)) (node (node (lf 11476885643) (lf 14020088513050675347516) (lf 11476885643) (lf 11476885643)) (node (lf 10773348927599370608644) (lf 3539291) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 3959775259) (lf 1008925627905638552)) (node (node (lf 87420906365067) (lf 3293443) (lf 87420906365067) (lf 87420906365067)) (node (lf 1400875) (lf 3244411) (lf 1400875) (lf 1400875)) (lf 105015642808479) (lf 123710025162911)) (node (node (lf 47832446984199) (lf 3440927) (lf 47832446984199) (lf 47832446984199)) (lf 11142328850567594819598) (lf 1646665) (lf 8255266859))) (node (node (node (lf 40133852209157) (lf 8523800679) (lf 40133852209157) (lf 40133852209157)) (node (lf 86321998758028) (lf 3260741) (lf 86321998758028) (lf 86321998758028)) (lf 7986405399) (lf 1761493)) (node (node (lf 42334217707533) (lf 69826975227999) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841275035655) (lf 3342691) (lf 25841275035655) (lf 25841275035655)) (lf 68723570860061) (lf 53332555816989)) (node (node (lf 149534722342920) (lf 3211529) (lf 149534722342920) (lf 149534722342920)) (node (lf 96218878664843) (lf 3506559) (lf 96218878664843) (lf 96218878664843)) (lf 106115691389105) (lf 17248821471)) (node (node (lf 31337759301653) (lf 3375401) (lf 31337759301653) (lf 31337759301653)) (lf 8781505959783715618958) (lf 50032947060747) (lf 62129722662989))))))
set_option maxRecDepth 524288 in
private def p697822 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc5748aed15de259c4b7897116d22ca45398c151a7210ec5158a2f12a225644d08b5f036219e434788e511c21f4445b88fb10a534e65cd86f90896137447088e30f36214c5cd86f909ba238434781b11342254457a8ba499c31274225801b19c134de3a3890e9a6b17ac2f4868d0b8e3282670cb990cb62e4c3bb8aeb19c225ac21d8a93145628c44a8895d1342256c0d880070d1a01bc60c4d19907620dc3cb82e51a320d52697cb9717362e1437c844b092e006c0ca8b87035626844a88a2b1a5e1cac340877715da2bbc4b78971133629cc24e843b09f215e4699c51d0a42148c5c48b9d03d61d8c1608221027601a40bf4ce189f22bbc4b88a730af2147c6708d2a9a6301bc2f4804b02fd34be225801b035626844a88a2b129e2e1c5cb8b9b170a1be424b819501ce2e540768007007a34bc24e8b89087614843bb84f918e534be69686930e6134b611580a1001e092413f4d2b8a3e148c5c78cc9173934a624781f89a4f2e44692c4b31715348e6198a6a9a4305fc68fcc7b0ee5328665081b09a3b334c4ca4d1b8876259451a4d1987da0efa68bc29d053e011c003894f12a625444aa89a1135e06c433b81e29a2b133c2214d13993206c2688cae71a1f2ddc5594d0d800e263466acb59129d2ec60d889a112a2253c4d68a2b157e001c21d8521176233542bc4d0996ee29aa5d8c5211a122ec433e4d0b8d5e078a684c74503b60a72679c15f19e60d72683c7771a0b30a44284d0385c60d72680cc290eed33fe4b78b2910a933f6410885299f32e4425a8cf899f70e045c74cf997062e140ca8b91092e12cc60f8b8b014e08ac34986bf0d0130860478c2099ef33bc6254cf582c6003a62ec09118b933ce171800e99e330cc5734cef8d261a025d7ccad0af124a6494892b0f822eba676c3df19d72144674ca1f16ee2c8a673c41108522e3c5cc8ce590462132671c7bd062533862078b8e99bf05fc1ee8c5f132933765a989c195e2270266dcae5139533660a5817e99af19945c94cd594d6334e5bb89da99a325e44ca4ccf97160c5c5c74ccd8c4617aa665c2ff07ad255e4ab8006999320f442e4cc782fe331661e85729987204c32a45518a9615442214bcf87ba2f3c1eb4cc18fa222da658c007048a32c44ab4cbf92ae00f40034c7d98fa1dd24e6c96513992b860e782a108da083252aca550a351c6e570871a997b2d0456141d583aa083265dc477041932e65598b77151d325664a81b2996f2fec41e83fe996b02241064cb3907220d2658cb41138d2d5e5ac8b56821726340854caf8af632b6622877699571dcc654cc450af5329e5788a728cd319a45c94ca5945610ea651c4590d1e06cc4d0895114562afc21d823d0cf932864d38c9f978a001a4f1c97113c53276106828d0aed326e29381d90541326633e89a116b22afa64bc223090e08aa64ac43b13422d645154c93907620dc3cb4c91815a2e2a571cb5d15c5323e61e8578991b15f4645cc3f10a932260e5820c990f23c43b24c858af2320e61e817e99031b2c36182bc98ff1ddc63ec17f18f72bb463ccb2b133531de0bf8c758afa30f661e899a98e72bcc2bc8c7192ea29d2637c07105fe0834636c33d137e28165958a0498d731543bb4c6992a22afc33e4c6790ca10ea5eccaef17b2238a632c8071856214241ac8350f2d318e4bc8b75121931861ee8ae718bf2ddc50f4c5d813a003a62dc9c718b32d045174c578cfe1cc262acc2910a9314e5958b2898a330e45754c4f857a0afc0b181f6989b11644724c4b844a08ac02b81f8989315dc623c771188b29cc621caf115dd31062bc8c3f965230f65958a70987729bc61ccb4f1379096612c8b87045a0654073827e986f2cbc19e8a0992ea282261acb6718672ddc5ba4c318da20892617cb6b16d1027e04f8b92985b2154615c76d18532ca45958aec984f24a45ce4c258d26308e35c86809843026c0074c1f892e12cc1108c1d814e2e2a60dc5c70ca130662e385e4938b27145ac89a0982f142c1364c158a1615e2609c489090624a2608c2e30789303e18b8442981b047408f8b8d100e2e52605c3bb17192fee2ad8bfa98132e8c30780e30801301e38f8680980b141c5f982df1456300e5ac89e69803072c0ca81fd17ff08845c24bfd907e22e44934bfb8ac2110a5fcc5210ae52fde0cb819b178d2fd62cb8593178f001c5e3867c97e7140c27b843a97e305940b0800e97df04ec3ac829e97db0db40a783dc908320fc420879697d721844524be9875a2f9e4ea8a19965628625f2c8e5114a2da45b58b4a97c700ec00745558aaa2e3a5f0c76f17bf18bc5eecae917b72dac5544bd995e22dc25ebc7490edd2f5657e878e97a70d841ee4bbb8e222eec5da8abf17a32d645984bcf8f6e0c4a5e6c79b0f460ec25e5c00712c2257a5e4c7490ee92f1e5628bc59642256a492c92517392f0e25d84c108852f0641b8b8e977f2dac4e84bbd93b62ddc57346d5907a2e72367c6cf0daa1a025ddc6ff0e1619f25dcc7110eed2ede32d85fd17292ed6343886c976704441bf83be9763148439f823d053a0a7c02381e2975f124c0f58896975b1a94233887a86372e2c18d8b8e97571cec3a0867c86b30d645c54ba997162e345d3c2e507892e9640b881d0f1d2e8e06e860e87c70f0c1e283e307212e864038854973f229444d84731115) (ReplayFast.packedGroup 6 0xff60d9822192c226a20d5cb91096a349c6ba8b97172233cc39a844b092e096400d8195170a34ac5cc83fd171206ac133826501d22ebc115822108da1afc5d882878d061a020d5cb890896096400d819501ce2e1c0d589a1134a25444ac89ad1456295c6708a9b157e001405c80eb1a16276c4bc8a6b15ce2c8c2bc8777050e362c28d88db10a92afe54d844b003606ac4d08951145633844a782591a9e35f400380411b120a6254dc0bb02ea35f21feccf31a5635d439a801b032a039c1448b8701f6099c13280e9181e065424b8b8517222e645cb844b096612745c5877715ce2ba45758aed15de25e44b3896b12de25c45598b69169a266c5948a7302fe15e46bf8b8f153619dc341868f07fa10ec518895d12b6001c0378d3c87fb12cc5c58b8d0806147424e844b0a4613745ce88e118222afc4a8897d07fa003c01e8d3301190ff6201837f02d20efc1fe82e510812afe59d8d2895372e4424e8b97089606c44d08951129e28ac54d8abf15ea2cec003843b008a148c5d588550ca2195c3ec8ba50c161e6c33d8d289aff14b428f843b145628b44a8895513422cf40d886770d1e34a2607ccf301ce065439a8d2705122e1c07d8b8d01d20994133801b1722112c5cb8cad0af211b46bf8b8f092e12cc5c58403028e001c4ad895d146210ec267835d06b60b846074d3d972634f43404d2b97222e5c39a8cf31aea34ac5ca4d8b899e0952685c299053e11c46854d8993b625e45358d878af213d424e843a9b0b021c0bf4d2b81ce06541448b8701f62e34074826504ce112c00d8d2b0eee2bb4577896f12e2266c539817f0af211b46c2800712b62574518843b1a5e147c5c7840910b93616037865b172534ae225801b0eee2bbc4b88a730af211b46bf8b8f0812051c003895b12ba28c4695843a946b28d433e89651591349e5c88b970e6a33cc6ba84b51a4d360e4ae8d81946210ea6bdc5a7036635ec53f4d7f828a147c6b94d19883634626a6c40f1991349e0348b9108962e146938b8909662e2c04a80ad01422e4c00780b91afa099c1328baf08da35326bec44b04b2006c0d58d4f134235f44a8847108da253c003814302fe347414c4d7d8896006c07d81ab134225444a78a2b000e338421d814309ea32126a7c01b021a353c0d54d27970a006c0ca80e71a4e0254050800f1a062e1c1338b85012a028400780b9015a2e4c034844b0eee2bac4b58a931a69356620d837f106e20ec6ac4d7b92ba269a6bcc1470b8e05fc2f28d779a8226626baccf30e6a039c07e8d5a925b24b45ce4d73978a10ea679cb91096a33ca6b8c81310420c5c2b28b9c9adf32640d94d6d849e13ca67ac15f19e935ae4ba89e4906b0b9442e87c51069258e003896512c535a64aa8a849acf157c2214d6588761e3c5188d6396422bea684cd09143d35862d385ea9abf25bc54a4bc5800e2f145184d5d87fa2e3a6acc79705ca0efa249c49303ed340e124828099e71cd45c88cf31a0534a66af885299e72e0c5cb84b3171633cc5ca8d291712006c0738d5b04ce09946ae8bae9a532e145c58d59172d33ce0ca8497170a33cc05380e70456088435f8d3f020e2e3420c819306b601746944cf3814e039c1448221170e079c0838b8d083233cc0c94d5f91361ecc5cf4d5d970a065424b80a70456088435f844b19c228ac4a889a10362197434186dc9ab7065467c4d59832a039c1448b8704ce1ddc576896f165235545c78d57904a214a6aac0a71aa710346a24927924e2e726a8c95f15ca2bf26a7c9a51682263a6a6c2590036099c132877717622bac3468d2592d62a4c2f54d0397322e0c39a8b911a06198e3318b949a072e645c18497172e096400d80e71a062e2469f826701e2041c5c684211a4a12cc5c5835b10ba0d743e282e50f2e1f9c1e04d2588422e1422580a71716217424c87490daa349468b46d58a5e14ac36a4d4b93c235265958ab89a4b276c4bc8ae717ad340e0ca80e705122e1c0838b8d08422e1424b81951a4a08840c981e702be003c2598d03171534965c280a71a49351e4d48ae5166d35160b381929983238466088e49a872bac6a0cb4f152534fe0ca8d2d81ce33e61448b8699c311b4290843a8e6b2e4425a8734862f100c1ff83fd062e0df42214cd5800e335453c4ccd85ca1e5a39acb97172233e437c844b092e006c0ca8b851a4e1cd44638ce11732127466680fb01fa03a45ca87290d021aa46968d3d1a662e4a69ec0ad0da608aa699c77715d62bb44b5896f15262d344cd8b2910a621543e78d31000e253c4a9895b12a225544ae89a116362cf451881b1102210ec34787890a46222c44d4d2d84ca2eba666c49d170a1be4225849704b2006c0ca80e7170e06ac396872f13422e54340895101da1ddc4a78a2b15ce2bac5768007087625e44b5896f007a276c549899b165234cc6668b93015a1b4c1138d2d03962e240a18298999b01bc666885499c31be4225801b093a338407d80fd04ca03a45c68b950836217432d8b930eee2bb4577896f12e2266c53985791a5e10ec518895d12b6001c69dc06f1a73051c0bf4d2f8a3e148c36ac6d5171d338600d80e7170e06ac396872f13422e544a880ff14562e3421d841b099e21741e283c105c20b943f3887b0f2e239c41c88c48e6b2e5c37c844b00362e6c697825704ca03a439a849d19c2)) (q (ReplayFast.packedGroup 6 0x19f444185c303ae17942408a8f16ee28fa6edca6b14de29c44bc896b12de2acc56b8b131526266c2f281790b86192431f864b1bb537166e884f91c1a19f45628ac712ba258457d8a33087614a455ccdd516ea2de45be897912ce25bc5478b151572179431f8dc49c1b170c2f28a9312d626640c04dfb8cd62e0c0738de5171e37ec666c41b07f620dc41d8ccd077937ee20d83b707020d5442b8e009bb337dc68e80691bb2250c49b877f10b62e445ce828907820a140ca81b9038607142768255170a003c2218dfd00ae37ec160855f171d37666ec8b8503720a226ecc66b0cca07ec05a8dd906a23822705ca8f0bc9382620d83c49c0f053463b4dd98cca19ac0fd80b51a3a3762702c52b194e33626ecc41b050a217420d8d1907821f9c6ec49598836125c2c789589c07029404c800e8bb7016c2ed4e01887a11042418317072137fe1fd8b8e93fb26e44df897912de2acc56b8b09162636bc54a89fd0b8617926fdc52d1bf537f64a189589bf7083c61d857a880310045c74daf95662b5c32b85c50b8636ba6fcc6cf0dae02d21dfc3bf07e621726fbcd1d00aa003c01580290511347608a8d1d050937d6150829f039a32c26f8c86111c9347608a824d1a3a110c0e282889a3b197c3358df11a3a37ce006800b015e12fc0584df18cbe19ac6f88d1d8d9e34726f8c00d0016369c05780b10dae06e4112841b0d4e123c2dd82e506a93476006800b1b4e347435381b90cca19ac0574d1d822a003400586650cd616ec05882e51a3937be413882d0f1d3476005800d01be02c420d83be99c3257467040b79a3a0a7a05ac0b7001202d26d3cda70d4a0a226f6c1e51bd719f44d78de996ba2b026d7cd970caa36bc4138d949b6f17146db4d518f1e35440034db790fe36dc44f4d238aee348c6ea4de7829a14b46634de18e0222ac4704dad8e9a1d4c33e4d938c2a364a6d5c14b0eb237426d3c029022a048400780591b4e36ac6d683b5076e37826f2c943126e2e446f1cb9d096a36f62968dca9b5b36ac6d38029022a003c02a805902422e0c0968b9501ce1a5c34180691bc62e3c6d684650f560ee417b8099172621dc3c3885d0e72204c0a681811ba226642ca8d2490ef1eac232893d10ed36b66de8dac9bc710241fd883b106e1e5c3d58de186aa36b26efcb9d173622e44754dc988ca0bda6dec41b06a936ae6d38029022a003c02a805900ae00f409080691b5a0d4404c8b9308361a946de8dc908c2045442f82831b560f1c6ee83bd08c213b41c888770fd624f44754ddd8f260ef46ecc4ed072136ae1168121170604b45ca841b0656125c08a80e70d062e3c18b883d07ee37341c0881310762e741af844304aa1e5c23582c10f3236ac39c8b9b1ba237644bc8ab315ae2c245898db913fb376c31f85f91b2e19f443f87bf15920c3c4b2c96513f9376e6d78dc51ac619f26ecc9950301375e21d81e5145a2d744d74dd5921a243c45488ab1ba7220443f8d949ba305e44ca89791566195c32a85c51b9f170c6cb4dcd86fa0fda6e5cca7030137262308483099536f620d89430b162f0c27482829b5b199405b4da7805204540078121170604b45ca80e70d4a1a5c0348095012e2e4c6d18461092e2e2c007803d10be36b44a18937172213245ce846b1b4d36b63528283045a11845c5800f007a1a5c42f87870e7236b420f840903022e445c78995029a25e44ed8dbd04962e246e3c52b053d36f624b844304aa11ac3b08da7173936b634b87870e721a94141822d08c2125c007803d1b7a09543b08dac9b7b118422084e90b1613226d6c44308d62e2c6d6887705ee23ac1de87eb118936b65ce885f0d061e443c987991b561eac5cd885d077a204c423835f078e370c6d685fd1b79370e6dc8dbf0cfa2b04562895512ba27d457d8dc312f22acc5898dc51b2e21fc2e2889d1b6a179a6e2c64f0b8a1e3c45487f70fc5370e4ff8b49067a370644e87bb062936fe2fc87011b5e18a456b8b77154d36f66dc8dad1b7717e45fa4db98b8622946dbc5e91b6b357c5a84dad9b5a36bc6d9814117ea170c32788a515662ddc5a44db38caa36c60bd8cd1156536be45587010ded36b656b8979169222926d5c86f127a23ba6d4c4091731369e0c08999133625ac4b78a03169a29c419e833f113a15ec2be87bb0a5a148c2278da5862a10ec4fa8b5d1459368e112822b00ae3686014800e9b3f125c25984b517162e141158d9d812a02840074d9b91e22e243358b830ed21d640a5878712862e44297817d132a266c4bc896f13b629c4150857b0396125c25a8d99844a2e126cbc5f90bf6365633e878f1ac7358c5624d938b22184c353885f11c93646037807b000d24ae3b0892a9b1f20944274d8d92562e726c5c50b0af9329e4ce8ca70af5362607380ff1aff0f145c64d7d8a0e23ac5c687eb077935d63de85e89a9f203c28783b09a7b0bf429c83de9a670d8429983dc9a571d342fc865497a30d8c1ee49ad83ca21b45e889ac9a4f301c45c888d0f2d342e5c58cf38b1e162c2a48bc299c32bec3c74c1195f21e3a607c5c30cad2ec626184429757152412582bc974b17e42fe8bf48b1b153c2c64b29844a00ac0dc81bf0162003402a8a9a957f15242c44a9b84a6110c2a782b894571ca434049a98e9614bc14f49a590b6064a4acc4b517211cd604b80a3001d) (ReplayFast.packedGroup 6 0x21721dfc1c5170e0adc20d866b17061e1c39c865f172a03f43328b9300d21d845ce83bf19e62e442af8de51b3a02e46e28179132a25e45ba8955173616344758443114e13bc1de83c1068a034442e83f710262e3c559c52d1219255607e8179132e259c5b489d1132a25e455986830e32142c13b81951bc616446c986a70ca2217c2e385c312a9378e0bc899712ce2aa431788091ba2204c42e4dc5827605345c7837f077a0d141fb49559bc22fd22afc41b19e62e4415a8b95170e2e0c07e80690abe2e3c4aa8de5098a06fc112458d90e623ba2afc56f0a3a0f1c0a6856702f213ac4cd88eb12de2e6c5388c14877f1e1c3b08b9d038a2e1c15b866b17061ce432f8b9501fa19945c9832b0d0601a423583bf0a3a157c5c7814d106605e46e88db3132a1e242fc8979143e2acc1ef86570b8e170c189867d1bd227d21dfc2b7083616345c884410f0e1d840e28b870cd62e0c32f8b9501fa19940348dc506a212fc2438df3170a2b8c1298de305720efc5c74dc5856e106c2c68b910f0e1d840e28b870cd62e0c32f8b9501fa19940348de503d237141128b9b032a1c64285827713a2259c4cb81809bcb2e545c38b8301fa106c0348b8515c60f14172885d1926378c5c74dc583d2089435288ee8b1b12ec2c64ae380523714098475b8cfa1d6c5718ac09bbb17142f44ddb901237662ca862e9b9f12d46e54dc5801a02ba15bc665056e19ac05a4dc38cfa2b1459081cd12b6001a65cc657197217a26d7c5c50b86305c6cb8ab517b618b26bec595199317ac3178bdb1521305e32a8dcf0cad300e6018b3a96530acc15a83fe9537163c26185510b1510262fe85f90b862f1a15bc6d70cd62e0c0e28b870cbe2e5407e87870e722e4c5c5868300d233245c48761173a0adc5c88181132a25e450f8ab3153610245c7814d106634f432b86550b8617e433e8ac712c228cc5f984b31bcd2a6e5c18069170e03f45c88181133625bc538899912d6280c4cb896713a22a6c6d78d7d032a1a941088b29045a13c460b88e991d22e6a6bec1d71b4608940f38d7d016136be5c18069170e03f40c0899b12de29c40eb82531652079c10880b11b4635f601683c496532e2c112802b0162015425982b90a3a15ea54dcb911716125c6c58b9b11de11842648441067e15f41628d7d118a23aa15bc1d70dae107c2c582b7056a152454d84c3165133265c180fd0cfe1ce45c9868300d20a2c0a587691ace33245c8841f10b933265c18b9317161a0c0348cc89acf204c65987991ba1332639c8d67171e10246644da78a16366e259857c9acf052c0bf899912d62a4c501899512f2276c2958dc70466347433e8ac712c228cc2598cc7067a0bf45f94d1d8b8617a2684c3ff171d33464a7800692b316542f548959a120f723bec00b001a02ca0ebc00b001a02c20e2cdf70cd62e0c6ec8da7038a3474014800f00b2015c03481d7112a09e435386d71bf22e1420d89590efa2e2412a84ed09d20fdc2c58b8f1c0a2e423bec66b170633443be82c099a3106c6798b9101ce01a428e8dca912b225468e8dd90052003c02b8df7057214743358b830cca07140738069050606e45c280b5083625646798dcb172127f65c789558ab2359a44ac66b1706376433281c501ce01a45c4814b050606540dc8b85016a25640bc82af933225ac4de820e83af19946d381c511de2e6c6ec812d005219ac68e86830d461a542dd87990f5a33440eb828304aa13b41de41d7838a376409680290cca16ec341866b1b4e23bc5cd86a30d2a1e64668885d0f261e443c38761108e0f1c14182af03ae0c462c58b9083af369c0e288ef17361a543c38761173a1ce41458dd9025a00a433285bb0d0619ac351879919a2217440987ad0b222e0c5ca8b931a3a003c02b803d01ce01a41168dbf077a0d7c4aa8311170a02d4195895903ae27f41068e0d1bd9075e21a852903ad0c466df80691b3a08945c58497112a0c4433e4955970601a44aa4cd1970604b45ca8b9301ce01a420f840917222e3c0a68787050605ec39c822d132a25e44ed8dc717121d845ce88331b5d319e2bb8c3d02f1071649b8b9d127a2e6c4a18b911a3a3764014800f00ae00f40968b9501ce37dc6d3868300d2071436b81b9012e36741418d9f0d4e2e4c5c5822d0b2216ec3d6889518ce36b46df867c98cf1e643358b8312862e44141822d1b3e24dc5ce893d17361a0c33f8ac512ba2bec3bf885b1b360b046ee83bd0a3a0f1c1af8c6719a205ec32186490bce2a44549896712d62aa4537862b0c52236c2ba4cd1932e26644b3896b15522a4c2f385c50c761e3c3fb862a98cf2b144ae8afb1bde37541888b81157305ec51fc975133d25566d78cd102f522562e188810bce36d44514311958a2b1c4ae896115f628cc55c85290a46319c6e141c58cca37dc3358b851a3a3764014800f00b6016402b8da700d202d43358b8301ce250c5c8812d172a2e4c6f28b8f199a0df41c0835f065637f449b8b9d127a2e6c007803d0d0619fc6fd8443112a11140e28283045a09543bf82c10a3a0fc43e587850f2e1a9c3cc85911bb615dc27c81d71b5a2b14563895d12c22bec5198def0876220c188897916ea242446688a91b6e1e3a188c995151e05e432485e483af376c2bb84f91b7e37144168def15ee2bec4aa895d13ea28c456283110876))) (q (q (ReplayFast.packedGroup 6 0x9540f382229c7f12d43bb8e3d914638ee5758e39969e2d3271bc805100e1cbe5cd872f172938d63a58774857b0af411482c101b21cd2719c18102fa020c0a6840b9716102c5c74e318dae1b4434046db8db62e12717c8bb044a1622716c085030138ae22a81b09c53052c0be4e27829a34ca6d8cdb10cad37a6440887f0baa19f46f48a849c4b13140db822a9c47218c4308dd29c2f04f470b4e2190c6066c70d4e1f84e2081470ec9d116d626ea70dc20f19ba229270cc5131afd385e074822f02ee033c4ca8b771305385618082ff1aa1384e4268967165e34f44bac975145138462978e0f82961d641504e0d832a38261118b849bf7214c6fcc17d1bef2cb46f9caf1133937c6139827101ea03a40cc8d7296d3373444d4967909a2c944b38b691bdf238c4728de7915a22ac6e6c86310ca28d26d0c0d11b4136de38e8680857336ac03182b8946b28d421d4dab85720afc36281f69a6b1c343b94d198886139c2c24cf799d20f724edc1490e9631f24bcc37d0a8e0fe24b5cae715d625e44b589db137a0a6c12c82069763015406d800e974f01a41ad496f86b60d5401682f88cd7020c63e4665875a0ec41b08365058e0b2c6b2458b896615ea1ddcd1f0301089625e8bb08307147429580b585722e22053c67f00d2029c603871d0e421a4c34f8b9b172a2e1c332866b0f062e0c0c181d7016a162c1dd802d001e015c02c8055044a125c22e8a950f221e4c42e896f1722142c2ed496f953612f442384430a8e37322c5c66b03062e2c053871d172a1c845c38b8301fa19fc6038b9b00d2107c5c8850b078b06044cd896f14e2366a1ddc0a70e3a1c8433586650306075c4aa80b50f062e1c33f8c0717360f1428583bb1722163c25e84c30b16139c2214955805204c21e2c6650cd6060c05a81d7014e1c745ca8721170e2e0c3c1869f0d2601a44aa8da30789255624b85db172212f426184430b16139c1de41838cd6199420d89551b3a060c6f98351098a110c1c183bc8307029c34e878312aa36743908b870cd62e0c20d871d172a03f433f866517261de46038b9b0d3e1a4c03482250b1e2e442858de503060b9467b81e908862b8c5c78ba7173a32cc42e4cf78df21a0c5c4814b02f2265c4b38b690b1a21744098cb31b562e720c1c0a70d3a1a7c3c189551bca19fc6038b9b0836163c5c88721170e142c34982251b3a19ac5c187790e3a060c67b848f06a9060e5ca8b8701fa01a40f48443049e0e0c1dd8183057e33ce28e855e993b165c69a4ae382d2093c2ac82be92ab36dc03480a70f06106c64e8cf3172219ac5c18721170e19fc6038b9b0a162e1425a871d1c0e2e3c3328ae31a3225526f2c2e108d136de053841b0cd61c8438e866515c60d441e24c9d814e1c84332866b0e3a2b8c5c28b8717062e5407e867f180e2e6c37c80691712052c0bc89971332266c4b3896b12de27444de8a711b6e2e4428584b5193a09ca65bcb8f196e2e726f1c51d0a5637166e68b8e9b6f029c3c1841b0b1e0d445e1858b09ce0eea6d6c58f1786152c2c54d67841e358e4ba89c2992308c41178d72967707446e14afd96b22cea54bcac50cf92a5622e82f685770aec5c44961857a2e224aec52f182925466488b84906f0744106458d901237c215bc8370b1907160738180814f197c15b89431722029c5c584b3038a2e1c49e8b9b0a1601a45ca83bf0bb703f42ddcc750301060e01480d1030604c22afcc8f03010fee51f818087031c141198272814f16ec15b80a7170a37f40e28b87127a2e6c32f8b950e320cac4a18b910a1624dc5ce83930d0601a43328b9307f62e3c1c0879905ca1ebc42f8db717ca1c6428587f70f1e2bec4ae8a31158a36b42af85230a5210ec0cc820f137626fc4b3896f13a22a5413b862312a1157e2bb8d2314da29bc4b3896b16d22d341ffc8e111e6227a1fdc8330a5a15dc537896b152637741fd88090fee157c69143fb8aee29b44b38b6911c623944308d230ea602b21c0c3bf1926029c332867f0bb6071432f841b02e62b8c4b080af00b201541ff83fb1c120df41c082e108861e5c246c48d0f9525860e286650cbe029c0b98ae3005a38222ddc2b7014e2e146fe865f065607145c3893d1736250c5c88937173a0e4c3418069005e19942c88b950a162e4c2dd879912a22a4c4b5895f94de15f24a8c7191bba17942e385c31b2e02b454b87f70f1e2bd457d8afd12a225744b089e7158a257c6d6867d1ac6238443282d91ace18a46df8aab046a25ac0038969032e009a6b3c10301e2001a6b1cb6716d22dbc4bc896712de2b5c4dd8aad0dee083c12c8628952f189c4718877955a2cac5b740ad915222ac6ca40a7838a2e1c15b893d1736197c5ca841b12862e442858937173a01a40568d9d014e02845c180fd174e2e3c1bf885710ee05e409d83fb068a0ef24b8c971152d21de1bf8b950dae2e1c49e8b9b0e32106c4a18b910a16265c4b389d104ee065443b83bc98b710ec62d824690ef21dc17285bb0d4d2e9e296814d191e05e22c6c38107f50ade32f82b7077f19ac5c142b7838a0adc33283bf0dae106c0b98ae30b1a37941e28b9106a2163a2c6c58d12ab106c42e458d88362e9c659455f8f1e358c6d643bf838a2e1c15b86651726106c341867f00d219ac32f8b83172a03f43c38739077e2e243b4814b1ace) (ReplayFast.packedGroup 6 0x2e0a087cb87021e2e0a08bcb95022e2e1a42cc859173117be2f78b928cb32e545cb86591725199e5cb8b930cce2e0a4a6cb9719ae2e621dfcb99077e2e5a334cb990cd22e0a42dc85b1731245648a8b9c922f245c5ce477f8efe2e5a3c2c785172d215e42b8b988f031e045cb491392262e7248cc919173924ce5ce8b9712662e6a49acb91173a24d45cd493197322e744988b9a927f2e645cd893f172124e65cc8b9d12722e4249bcb99173a24dc5cb493d97322e5c49e8b9a92832e445cd8941172d250e5c88b9712862e6249dcb91172e24ec5ce489391e2224a43ac8c710e91b862ef81fb0dc1212646388490ade1dac4a642f987260be209cc39304ae05cc30881388263095c308817302612fc65c78bf1170504d612b83930c2205cc09a4845981a2e0a421c84911e2210a2ecc5df0bb10f1e1e38849108921065ce8841171d0bce195839305e50fe61fc8b8e9187231c46148c1918e23c44604847878e23c442348c591e22312497c92f1739094e12b825284a30a2c12b825097fb2e3c5cd8bfd17390a0e1418b8684ff09fc5c3428185022e1a142c285170d0e261c48b8e871f0e4c1c74385870a2e32643ccfb17190fce1f98b8e87670ecc5c643f187e22e3a1bfcb8d06fe2e3a1c3c387171d0e2e1c58b8e87070e0c5c6438d878e0e4c1c64391878e0e42476c8ed1735239e4738b9a87eb0fd45c743eb87d62e3a1f6c3ed171d0fa61f48b8e86870d0c5c54345868a2e2a1a5c34b17150c665c7831917150c9e195832686830d045c543e587ca2e3a192c325171d0ca61e3832886470c8c5c7431f863e2e2a18ec31d17150c861908b8e86930d245c54347868e2e2a2b6c3c7051623c42b641f9851607e20fbc1fb03ed2fee5ce8bfb171d21e64638878899707ec2b784ca899b0cac0fd84cc89930cac2b784c886fb2e3c1be8b8c8aff15fc5c8455b973a156c5c745698ade23c4145856887df0fbc5c7454b9722152c5ce4547971e151c5c8454d972215345c7456b878e0a2c478856f0ad50ad615a8b8885630ac45c442ab85562e222c0c5811721159e1e3856f11e2159a2b2cb9d171215945c7455d973a15745c44559971215645c7455797222e242ab8b9c8aab2e442aa8b9c8aa72e445c48553171d153e5c8854f171115265c88549171116ae5ca85ab172517b62f68b928b532e542d48b928b6b16d45ca45b78bbe18442db46358c6a2e522d8c5b1172516b65ca85ad172516be2d78b928b6716cc5c945b98c22177c2dc45f38be62e4a4a2c8c70ed623c44248944929721243b588f10ade252a1aec35d171508ae1158b84844f089c5c2422984522e122c2c585172117d62fa8b9287c70f8c5c643bd877a2e321e1c3c3171923be4778b9a91d723ac5cd43c187822e322c7c58f172116262c48b908b0f161c5c840b383f6177c19580b28ce321242ef861102e619c2336c76b0c2221242ef866c8ce71dac0b988490bbe19ca337c76b02e618442ef866e8ceb1dac42485df0c2205cc33a4099972602645c540ab97262e0c0558b8a831b06345c1418983122e0a1a8c3511715028e5c980a31709086e10d8b8481532e4c5c180a91709027e04f8b8281372e0c04d8b84814b2e4c0528b8a81432e2c0508b84869f0d3c5c5495192a22e4a04ecb8b013a2e0a048cb8301222e2a0c8c191170502be0b981fb0bbe02ba217c3c7109205cc1958393085d10b6195856f078e0e4c424842c85ef0cac17b42f586560e4c17a4c0998122e3a306c6110c1918c63188b94816305cc2ef832b016107d60fd828b03e904de1c982570c2204da097c257072605cc0974133872618440b9813282db05cc145816c82df0f1c0b9816e8327064c5c142bf857e2e22161c2c317110b061608b888b7f18442df41c984ae07220e3c1fb038d16f62ef85bc83e707cc5c441eb971207ac5c243b5876a2e321dcc3b91719049e5c68127170d04860908b86824b2e545c18125171910665c68b8b08322e0a201cb8f171a100c5c5441f971a2e4420f8b98883b2e445c1841d171910165c68b91080a2e3a095cb8d02562e5208ecb83023a2e32203cb8d1706101c5c7476991e20a2c3b44171878e0a2c0b84431878e21242b78173072610c2215c3c70ade0cac0b98393085510ce1e3832b02e621242b7843282532e540948b8682332e5408c8b8c82272e540898b82823f2e5408f8b828cbb2e4c5c1865d172919865ca8b970cc22e0a32dcb991726196c5ca465f972a2e6432f8b968cc72e643318b828c6718cc5ca472f8e5e2e1a38fcb970e3e2e6a396cb9b0e5a2e1a393cb8717361c9c5cb4c079736301c5cb472b972a1cac5c34729972a1ca45cd471d972a1c745cb477b8ef62e5a3c1c783172d18de31b8b948e472e545cb872317351cce12b86110ed61cca392cb95170e1c945cb4731918e1dac30887308ebb2e743ae8b968ec72e743b18b888ef31de45cb47678ed60a2c3b34bb38ed6321a159c2b317111d865cb8b9d0ec22e223afcb890ebe2e5a4a4cb8f17062ecc5c6485d90ba2e6239bc8c704ae184439b4947918e15bc4788849128d1d9646388f10ade1dac4a44413971e2e442098b988817102c5c8441197222e0c2088b8e884b2e445cc8425171510a65cc8b8308522e42144c765058104865c181211719088e0db843f0e5a21cc14182890d4e034c2d88735001e)) (q (ReplayFast.packedGroup 6 0x38c61708b1d1afe38be06a83bc9c4b0b841ae4b1d8c220d7257cc78f163a2d0457c4e0390fe243a586cb2b161a1efa700c9311bfb20f442e4bab8c5e164c5d54aad96562ab25a6cb4d169e2dea5f9ca3117e5379621f846108ba0ef46bf80d51b6e321c6e28dc906ae18446f188e711da24f433786369bc710fc4624dc986360c643cb800f006a1eba6e2c11d1706003c18c83569b6f24c447388b9072233ea6d6c87f120d36ae07381929b5323144734da38a4614a42978dd6945b2d74516843a9b3b0b9c18c800e971329cc57dcc430ee92746656857681af367421e843f0cc619a41ae835b05d20c6c3cb838b1aba14742b48da30e1e041c283838b0f9a1d1c222877515d22bcc5738b6b14ee2ddc4e88aa914ea2dd42bb8273096a12745c48ce70456035c36e87ef0d06229c57d890a9b47043c67a4d9d832a35c40348c1d096a083c4de8b4f15d6360e3a387749ae3118c1ae4b9d973a21743348663087e25545e08d7105d21ebc04e85b90d3623144744d7192aa324e174835c95f7220443f8107175620343c78dd315f608dc6c14bab8c5e18b42ca8d96973b21c45cdc95510b92e4e25a87751c7622925c4c22b0d7e2ffa5c3c93119f52e1623386a5038d23c607380ff01f61cbc142476b8622163c2a38bc2851323c43b582891711088e5c98b87170a088c5cd4b999c6e2e1a15ecb93170a0af45c44b919c662e425cbcb851c622e5a5c6cb91173a2e6c7178b8497172e1c5c28e2517150cae1958dc8952b0cac54a40a797322e340538b96971f2e646fe8b9692ab2e646498b8e8c232e4c7018b8a84af2e1c5c88bab171105ce12b81730c222552659cb9d19662e626b6cda3170907ee0fd8dab17110ae60fd82b9171127f64fe8b889ab32e2c6f28b8c9aab35b45c44979971e2e444bc8b8c9aa737145c64ccd97322e3c5c58ccd17192e9e5d38b8a9a9b2e445ce8dad171534665c68e01171524ae5c48b9712562e72685cd1917210ade5cc8b8d056e2e3a594cb8916522e3a571cb8f15c62e224b7cb911a162e2239acb930e6a2e121c9c39312de2e2a55fcb91157e2e22112cb85044a2e42697cb851b3a2e2a54dcb91173a2a6c5c24d279bc62e325cacb951b6e2e5a3becb9b172e349c5ce45df8656177c0fd877c83af0cac2ef817303ad31765c68b8f173235645c54317971a2e3c18b8b8a8dab1b545cc4b83970631745c54c21970630845c24d039712340c5c3456f9a5e2e620d5c76b0ade06aa494cb9d170a24a45c44835971a2e745cc88351715124e0fd84929a8b2e145c78b8b170635545c44cfb97322e3c5ce8d4d171533d65c58b8f1706354c5c44ce797062e3c6a28b8899af2e345c58b891ae22e3a64bcb9119ce2e0a515cb9514562e6a4d2cb99134a2e0a625cb8319ea2e22145cb850516312a2a8cb910aa22e72640cc811711315e64b8b8498632e146188b96989f2e0c0fd8c4f1711304e6098b9c918f1dac30888c718ad32de65b8b98983f2e1460f8b8290732e6441c8b9c90772e6441d8b8e907f2e3c41f8b9c97832f045cc48bf917e2e7245ec8bd1735247e48f8b9c924324845ce48b9973622e45ce427b84f62e1a0e0c1c1170d070e0e18b869237246c5ce488d911a2e7248ec91d1739223e4478b9c922324445ce424b970e092c5c4486f90de2e6a438c87117350a961528b8885530aa45c442a7854e2e221fbc3f7171d22464488b9c83e307c45c4487390e62e6a12ac28b04a906f60de8b84836b2e140da8b8683732e140dc8b86836f2e1c0db8b84837f06fc5c241bb83762e120f7c1ef1709079e5c281e7171108461088b8483d32e140f48b88897f2e2c25f8b849247248c5ce48bb973a22ec5cd4563973a158c5c44561973a15845c744bd972212f45c244c7970a2e442638b8a89872e142618b90898b2e142628b8a842f085c5c2421384262e1210cc21917092ede5c98bb717310bc61788b8c85cb2e341728b8a85d70bac5c542ef85de2e32174c2e917150bb61768b8c869b0d345c5435586aa2e2a1abc35717150d4e1a98b8a85c32e2c1708b8c85c72e341718b8a86b70d6c5c542e785ce2e2a260cb8b09822e4225dcb9109762e2a5e1cb8b17862e4260ecb85183a2e0a31cc6391729175e2eb8b9283db07b45c240939726024c5c140979726025c5c24095970a02545c5408f970a023c5c1424d849a2e1a127c24f171109265c3824917110f9e1f38b8e855b0ab45c44161971e05845c14165971e05945c1415f9706057c5c44169971e05a45c4416b971e05ac5c441639706058c5c4416797122e3c0b38b828e432e5c3908b868db32e4c36c8b848daf2e1436b8b96907b2e745c7883d1731062e0c58b82830f061c5c1440d971e2e2c2068b8288432e345c184211731105e5c68b91082e2e2a606cb8d1b522e3a207cb8f1732103c5c5442797322e2c2138b82882b2e3c5cc84151705108e5c88b8308462e2a20dcb8d1732106c5c545838b062e423c3c787172d087e10f8b84843b08745c246db97261b6c5cb4215842a2e122f8c5f117251b4e5c286d317251b465cb86d117091b3e5c986cf172d1b7e0fd876b0dbd1b763b585df0db904b65c38b95025a2e32091cb87172a048c5c14185830a2e0a1dbc3b7171904565c68115170d04465c68111170509f613e8b86831f063c5c1427984f22e1a08dcb870236) (ReplayFast.packedGroup 6 0x23b2319cc830b15035e319885701ad256e6d1820c81af266c06b895b133e0b84034865b06ba0214262499f92b601a44cd80d70c6624f449884450cb638dc0428747098a1dd41ae8af315ce119423182e714ee2ddc53a89e5133e2dd45e2872f11da229c5598319001e045c41c82810a5e052c116829e933b04a4007495b81ae18cc49e8931088a26743a3877518fa2bcc0a3814114ee29d44cf818101ee001c6c3895a933b035c319893d1262391c07381810e8e396a4cdc633127a24c4549806913360b841ae84971c9a37924cdc0d70c6624f44988a9300d2111407f8e5f1656266c0be803f133a0d7424b84c500ee1d1c0a08775000e2bcc4ad8a77164229d45188e530af5267654980d70c6624f407f8445126201a472f8b2b133605f4337899d05d21e5c1738463027618cc71b80d7127a24c43a3814d02961dd418c8af3001e29dc1c58a751aba14742bc857b0a0e12d441c872d0d021b4c5c54a938c66035c49e8931088a2a4c6ac80d70c6624c41708dbd06b935663198931127a035c2228a9305c2356472383bd00b200a406a800e9ab30b8406b8633126238cc7288d591b7b362424b8dbd1bc9267606b8633127a24c46f18e65133a0c6c71b8e5100d223b473386f90a3a342409d87471a4126767328de30f2a2672562c0691b9e25424cec633126214b406b893d088a399c17d8e6f133a03fc5628e711ceb0534739ca77133e05f2738cb8115e62af43a38833029a1dcc32b890f0e0e1bec0228de89cdf18cc498852d01ae267407f8181132a20cc0a68b77143e0f7a4cec43f1339399e31980d7127a38cc71b8e5100d223b437c8e6714ee39a657987769ccf29d44cf857b0302125c07f8d589ccb378c06b8633127a24c43a3877515e629dc5148a75133e39942968833029a39342bc83dd07be05f424b839b05f60b841aa4e65863638dc728806911da060431b872f01f6391a6f1c7950c66378c4984aef92ea2e02549ce5f01fe2bba4cec2e11c8e0ef406a8390923f26741d88af11435246e28e8926907733e406982829073092414142238db2088a319ca931076035c21e8cfb10ba32cc41c8e6510e20ba43d788e70c661a6c48f891b0cde1a042f885f30bda38dc366806306512a4e41d8a931cc92aa643688a0952720ec32f894d01ae1be43938c071cce03f43548085096a38b44cb899b13322dac5958b4f155226fc549820f1bba066c734885c9cdb21f4735c85f114139a632f8cb30f3221c417487af1b2e16443144e678e3e1c8c262894d10ba32cc43882e90f5e0d742dcc02f0b71399647788711c8938c65cb8786907720ec71888330a5a10fc73282e11c8e0ef442e80d50fce0e42732c0d7029a197c07f8e63133626545958b7714e2287c2bc857b07be141c25a82fb0e4e06dc71b8cf90506034c6974e63829a05f241dce5d1cc620ec42e4e63887e395c3cb4e5d978221726c8cc7902f9361e5908a311cb92bbe595899b030104de1708136958b14b472f80ff1656266c0be8181027e36444ad8b2114622b146c38a7315e22bbc3ba87770e861cf4383867c9cc31cb43404e5f94e22bb43ba87770e861cf4383867d158e2b945198e5d9b0e394e29185290875361e6c3857a9c631d1c7298e311cb7266c5958e5995da1dd2718c0d7087e217432d8e3101fe05f40a689551782395e4388da89c6310fc1708e47077a38c406a87e707223792729c74701ae1dd45798a77133e394c1708e4701ce05f40c0814d00d237941ae4e5381ae1d1c3ba8ae716ee2dd45798a770cde111406b8a75133e2f1439788ef11d621c44538e53121a3956409885c9ca714b45cd4bc58a0e15e407d85230a5205f40c0843b028e050403d8bc49ca311842328354973b141c2be49bd8a3a14b429781671a11070637c87708307043c08d800e826f321c1de40d7877e198c4de81c10e1e1ddc5798a7714ea2e7449888571c6e060c09b849706ba0b841738507001e15e42968bf101ad2e764de8b9d1c6d2ace4198ab2973b2e7409b843d19f639441944b9d826e2e747298e55001d2e760c18497077e0704331870f0eee2bcc53b8a750a0e15e42968b9c9cab26f40c1849705ce0d72729c1111c8d39463e2885c826f060c17d83bf0382198c387877715e629dc53a8a290012003402f831900c604dc419852d07b215e41af85071c9f0b841de4137937a04dc0c94db78a5615e209bc4b50382198c21f8137183e0b842338db70779060e1df81c10cc61c3c3bb8af314ee29d421f857b0afa141c723811d02220614007831900c6094c0c141c18cd20efc4de86630382043c08d800f1c6e0c640318d71096a3934498885d196621c417487af11de1cb42dc4e4d8e8e14b46544d71898a16de0db8bfe838319a44de86630382117c6b841c1832610fc13f80d904aa38dc21e8cf50326312c0b182e7038200ec1948cf90f221cb42db4ca999521dd2725c97507bd3916659885c937b0efc0348b83183a06340c48e451379270e34c8cf8937b12d44e1851d0af629bc5398b4f15e226f4577820f0eee0654724c6f919f1270e25a89c314ee2bcc3ba87390e92092415f49c394ea270c2bd820f032a09fc06f82490daa14ac6ae4e45831a39142838e4785c235fa722c3bf0cc61c3c60e8e43896a39063bb8c45988a15f24e8c4b513a138de1ab845d06b538ce22f846306a9)))) (q (q (q (ReplayFast.packedGroup 6 0x18ba7bcc5930bd53dde44188a29eeb0b1401d4f738946228a7b8cf0103013dbe0a58f6d8e9231f27b5c14b0e923d8a4d8cb4113613da668f8e289ecf060463dcc7b1c693d9604a831906b53d8e3868f618ee63d7e63d817c9ebb0d944548829121a2bbc1ee4f5b90fe228a6b4c78f0baa35a457b4f5986020bf46b24f578e1a1dda7aac55507f129fe5908a7e9ea734f43324f5199aa16927a7c08303013d3646e8f4b9132242a7a4c86301593d1e08e800e958f2b1c33e4f4590ca23927a1c5510b0d3d065fa862e9e7f18b42fe85fb1aa13cf6453890c9e77128c79cc1cf04193cde2c782250a920c4279ac6d30d013cce73d85849e63107c2a98585044a3cbe1be83c09e5b06d413f4f2b86fa089278dc58f1e360892794c8630b493a6620f858f062208942a384e702923a640be4f27898e0d6a792c24b1785253e1068837041e073c0e68007129e254c5ac8b5d13422cf4445889f10ca218c0d94ba781062e9a791cbc3063625e2790c62d0c5e17ec2fe85950b2e354278fc7a5067d3c761be8d5c9e37151c1884f198aa6161a78bcbbf132d272e123837b13962b945074f15810605da50eca7714393c4e1d68f119526265a787c2cb14293c36180833c942b28541d84a3194620f72785c75f0d013c26346802303653c1e37986eb05353c1627e8f0386c20eb26a7c2c71a9d28ce519843a9e0331ec3bb4eff9a3e3bda77ec14d0e8e3bee68f817a9df306dc6cc4ef781fe060277ac14d18f93bce492892d09d6230a777c285050600c40e34daf9b5e195a50ac33f142a2dac5004eed893e0cf2652cb59194930060348c0099a32d646684eeb8aae24b265ec67d197a2a7a773c3fb15e53b6e0a4817c94630f7c1b28a309dab36640e48e7f845200ac6cc4e7b8a9239ea62cc43b18b2295a73dc54f088539c645d892694eb0b2c19f4a298e9614f40a4829e943f0a14141803117091eb637c8e7b0f5a39c473f8a1f1daa14b47758d7f058a3b6c1af8ee71dde01a477681491c6a2bcc53b8a2914ea0f5c2bd82fb1de3125c1ad4eef9ce21be473d87ad1cfe287c76a852d1dd63b6c4ed8eed850a33e41248bad1d6a23b2775cd7f058a0b94773c0870966162c772c33f1dc329bc501cb4f1405287e73f87ad1db60d7c73d86f9143e3b564988ed91afe23bc17282f10655287e0a6852d10660f7476f8a1f04d62ddc4ca817c9cff1eb476d86f91cfd3a0e18e84429ce31eb476d86f91ce239fe07380d51d6a3b544754e719ce21c3c32d4e718f5a3b6c37c8e7111d639fc75a4e718f5a3b6c1af8e7b126214b432d814d10660f7466f8a2914ee39c23d6cee11cfa1c443868edb0df21eb43c987ed0c7235fc01c8e828f5b39f43868edb0df23b9c77286390f5a35fa773cee11cfa1c443868edb0df235fc7738ecb1dd3183c31c4ee79afe3b2c01c83910b7a13b435182809dcb038c3074ee38f5a16f2770c70d0cb528965958a249dbf14b43a38b890af13b761628c0a9db71be41de83c10066039c73e8edb06563b544774edb87820ef473e82e51db2039c7684ed99262391276bc069010a12fc1ad4ed59da224c2769c24b05053b460a68e9d8e8e3a2672d817c9cf71be4744893f11de39ec1de83c100660cac74e83bd0df224fc47783c100660cac767cbc31d9b24fc2c74e7b8df23a2449f88eb11de39ec75a800b01aa0cac6bf4e898df21c343888e7d078235fc73d8e791d960e443c987ed0c7200e47444ecb8016038c06f86390502196c3d686a30b793a7673d86f9078239f449f88eb09d60c4273ec70d0e2204b273dce7b10ae39ec3f38e9d0e1a1c4409686f91cfa139c1884e9d8df224fc47788eb1d6a002c06a80e31d9635fc38782e51d3939ee7668ecf0df21c343888ea7025a35fc1708e7a9d9f3b343868711025a0f02766c93f10b93b2e75a80df022a0a12764cc8706320df41f88bc306aa0b8417284431cce1e5a763c64f1d8b184c2f24ec388ca1eac17c4ec18a8e15342214ebf9786161a75ec61106ad3aee2aa8d089d732eb41404eb781b60f0275ac7eb09de0e42759cc8707813ac675882e31d52003a758cd7f1d5f0454093800e9d570c647554ead86fa0edc5e183529d572f0c1ad4ea9822a3a42753c1271d193a962df85f49d47220451a4ea187f20fdc4aa82e518160d5c6d0c0551b410e4e1c987ab06a93a7e5e087eb07f1299e5348a669d3b18e432d8e9b8d4216f274cc0e707813a5e5e1854d0b0d3a561148bff0d320722246c31912aa1e5c246805500c20d6c68cc4890f9512366ff8d19091a0edc1aa4e9382323a461bf83c09d1f04ac746c2e31afd3a2e5e1835486571eac1954e8985ee118c67c4deb9bd6078a246cd7f07820b8417182e506fa321c1bf8443001e1e5c667835b1762016c2464e8797522552742c9071196227a73ece7f072139ee1728e7b1cfa196c73f83910fda18e4741c5bd1d031a8c67c4e7f81be0a1273ec4411a1539ee5e18e7989da0a1273bc35b06aa00b45d84e6f839616da5d8c3f917623422733c7c106b6399602b84949cbf052c32a4e5390062142719c5650801379617084c506b1378e3e283269b7b020c6c3c1811ab337dc42948f5913e23d44704cbf9156238a641c52d0af12f165a08cbe96eb022419f885314062d3c5934a9396d62852518c3631c2927960f58960933f07ac15e499b914e) (ReplayFast.packedGroup 6 0x2722813c151204b08bc14f50238e0a32fa810c8a51c46228a80fc19700fe083a80ec36301de0eb280dc8630e2e239280cc86d0b4e2a0459b5017845e2fda3e8c7d10759405625790138332083a0b8c009001605c2808cc9f0e121bf454b500f85920ec217cce3705f140360d98208a01726ac5a350098b4e07944db8a82a00f148429390059a362d1c44550038a56162a7fdc2fd1ff54006638857c9fff1424283872e9ffb1f5c4714ffb8602222a7fcc5071b6d3fde164833e9feb382426181c89fe729fc6c04ff18aae0c427f7c80510a13fb649d8d4c9e870b847a14feb810e361a7f4caa3141d3f9e2a38d529b5b2f2c7f28bd5115636b27f2c963154a182a2e9caf50ba6255a7f1c0850bd53f866848b0107ed3f7e02f805d0929399602c8e64805f01540174fdd87ee35743e288429fb702146c34fd9903e20645ea4fd7917623aa7eac9350aaa161a7e9c70b0dfe19f2751c8a51136128c7514fd181063d9a7e7c009001a04ba7e6cc110ee9044e08f8113001d3cd642786651de728745974ee387560ea407784fb1ae53b2614f82a1045e08c474bc1cf1ae537161ef833d1406288a590c80105962c826b0c773182330a44294b779796258c5ea88b30cf92dae3a5877296bb1a2c2d34b5b830205fc07580f70286327a126ccf9050a06dc1268442805f00bc007409f813e003a5acc4b71c4235825a7c1491683214c59fcdf702fd2cce6e68b69158e2d5451984af0a22066422d4b2b8ffa2184590c84d159a2c9a51dc535046228ea58fc86111b928ee27f88ad14752c6644088a2962f2b1c54b8bd505a2327a08cc1190256003a58ac0391dc52c4e02f835a96231b6479a4b0f8d7a1a0257ec88b15fa29e2585c02d1afd2c260df8680960f391c18b4b059aba0df4581cbc30b090c8e1928323001e0bb4221448d88361232580c4051d912bfe3ca8ef295cb04446e24a6988163a5a52eca6914b9292e5348a4a935729a44d549f194d227c2508ca69142126de53489b6958f2b945634aa395ca2a8a545cae515152a065728a8093232b944c849b595ca26d257bcb21163d2a865908aa095132c8454449ed964227b24c0cb21130128365908a0c93f32c844fc4af596823042521cb41148510ee5a0843a92af2d044ab4af196822cfa543cb41150d29f65a08a7c93d72d044f549f7968227da565cb5d159529065ae8a40800f2d740034adf96ba2d6a564cb5d16652a765ae8a9c94f72d7453d49e996ba27a24d1cb5d134529de5ac8ac893e72d644f944e594ee1392240ca770901116e53b845a819f29dc067402794ee009a4ecca7713b11bde57886f6949b2bc4526498395e2260a557caf1155d2aee5788aba93af2bc44eb4adb96562b6a4bdcb2b12f525a6595896895ab2d3c56a4acd969e2b3235bcb4f0d6d262e5a7898a930b2d3c4c24053969e014a4a9cb4f12a51f8e5b587e28f4f2dac3d34ac396d62b0a348cb6b0d2128f65b58a3c93132dac4c4497796d625da56ccb7715b12b4e5bb8ad294a32ddc5284a4f96ee293a4b9cb7712e525b65bb896c8fc72c543f14add96321f8a56dcb170fc52b6658987e28f7f2c3c3df4ad796221efa56acb0b0f7d2b4e58487be8f4f2c043d34ad1960a1e9a567cb070f4d2b3658187a68f1f2bfc3c74acb95ee1e3a564caf50f1d1bde56e86f695872b6437b4ac195b61bda529cadf0ded294656b86f68d6f2b5435b4a4f95a61ada348cacb0d2129365678690948f2b343484a4595a21a4233ecac90cf9290e561867c94832b0433e44e594a6139251eca4d09c928ee52884e49473293c2724481948e120251bca45090128be521848093172904240445b947a116a4c4ca3708b5261e51d845a930b28e422d443b945e10ea067c98b019d260e4c480ce92f7261c0674977930a033a4b9c983019d014e4bd805292db25dc029402792e6009a4b4c96d004d254e4b48026800f254c0034ecf883610fc06b8ece9f972f0c2c74f919f22155a7c2c93317191236006848c9d9720247c24ea181aa3b2a733c40f1d4136fe3a68dbe906b0d0441a4d7980de35e218fc31f1ccd389e4198e269b8b10346e24cd7904a335a5f7cbef02cd3c8e2018f229daf021c76b4fc981fe36aa09bc403026d0e4e72883929d2f110474b4fc7981a3aa26e3c1491b8d307e25a8c1e97db14c45f64c05889e30127e2c4b311493f0e49a8a9a9f8324d46a6476b88161daa7dfc4051e353ef620b8d4c9f77105c4b74979880a25e215bcc0d056d252620389489c57008471544938d96124a7dcc5531ab93ec625e854f1f613ede12589e58ec62792775c7390e8e3baa7dac16b001d267608b899c9f6706e43404fb183d212527d7c4f105093eb607d87111ee13eae39586809f5337344524fa799f20a140da8249001d3e960db8cf89f47356c1074fa190ca227a7c8c51d0aa20a7c0db8f909f3f0bf419e4ef38eba22347794f9d98f63b6a7cdc8bb11d1370e41b8dc304193c0e27d8f029f33342406d838e9f2f0b1c19f4f9583a21d1415042f985f20d5a7c9c483050a33e4274845f08853e4611682829f1f1aa43404f8d898e163a7c5c5f70c593e266e988a29f0f08b413949cf84e60a7c66989ce9f0b16542c688770c5d3e0e0cb82769f03171c2f44f7f8eba1a027bec27f0e5a071a7bdc20d041e073c0e68199032e35ca5d2c62d174a)) (q (ReplayFast.packedGroup 6 0x432272dc12f0cc6396c84e5075898e161272dc663025e41d407b80eb211e053472d8069010a01bc79b84c712720d6c3a3883305f61dd45748af315da2b9c61789751a9230cc1ed83650736423283ad075213b1dac49c87470eea2bcc6b1908b098e021484e5075829a396c0be808518f23cdc5768d83127104be33180e7025e41d428390db078b021c1e250db8cc6039c09790750a0e434486d806f00f6434c5748af3152631c451f857d0af205f4254849d0282327c5e58d8113de13641d383ad0f3e0b72869c7750eee1d1c38890d2a1b7198c073812f20ea141c86881811f5a31e4576877521b31d1c869c93121a943460a6817d18f229c457690798afa15e43ba87770952127428f87411a363f4a83ac66301ce04bc7448637133a00f47ea8085096a433c7b8818120ea266463c8c3915da083c10687750d1211dc37187411bd93a263a4814b1d113f560f38fd502d6402404384b30302372c63c851d15da0b0439c8774a01305ac0f38095063235c403389fd196e0b0436082889fab079c83e814d1da202546b8817d18f229c457687750e7241e4284893111d622ec22184bf063a0d6a097c0e70cc604bc0428fd521a2434c49f9009029605e463c8aed1c6a15541885009a1a2198c097808501ce436425b8f4f133230e45018d41203e083c106833f067a17a42f5819b009e3474165847b2011436633180e7025e434486bd0d3211d43563a38cfaa1a7021428987110eee2ba45798aed177e30bc51f8d5f206a09cc81e81791bba051c0a089630bd2170c33e86f511c2238c43087f90f1d43467ea8663025e0214073899d219e432c0a5817918f22bb45e450cf810a3d3c866c9991872280c6a08d7aa197154c838909990ae1daa7eac663025e0214073814d0302265c4ca899918f22a4c6698c391a822bb47ea90151f5a42643a48f9d15c21dbc7e0870b096e407c82850998cc604bc04280e70302266461c8fd5202a31e45768d411406265c5499099096e17a4107820d067a407c2e185c703360bf48288ded216f1cec3b750998cc604bc0428fd51f5a423a828c6ff0bd217ac2e18fd318d2346c53c90511e053f56331812f010a039c0c089991a82280c61c8e5b1af712dc2f5820f067e3c7c3468023058e35ea72dcef5211104be3318e5b025e021c7ea8fad1ede42c27eac99d1ede3c662a981e7216d04be72d80e70cc6131c09787491e323f54839caf3147e38a2825cbcb0a262f5482590989fab1dbc71a87111fa93c662638f65133904be2638e5b0cc641cc78c855310ae04bc06880d51ab904be697812e9cb7039c331814d1cb6021c0bd8995133231e462f8d411c722bb42f485c31ede43260a690b11e6e24e4863c7471066389c3b68d3d0dfa424c6e68d1b1d3b12b44524e5b8cc6039c74e87491cb63b6a74ec4c70cc605340738e9d215943161b28ce0a187154c25b8d7f06220f042c282c512720df422e874708861dd42358af315da2bac5048d631abe38e419d820d0bd2377458c80512081430628e8584a17f218444d50bd816a07ac85dcfab050942e60f3800ea16f05ac05a824b216b08942c250b381ee0602858c93f1e6d42be49c8f36a15b24e42ab8586a157391c73d50a985ca0d52853c4c701ce04b409581191b0639f40f38ae917fe08a45df81950d3209bc0e486dd045a0b8435c835300be0aea852ce471e65428e84e8584a143219484fc8ad1152359284ec4971786083c125909b832a09fa097c12f00660d7284ccbcb19422f54432845510162b3284bc7f917a9425626d8246a1271c2437e867ca0e7131c4ce81e7012a2ffc1148b130d3241cc35c86dca1231a6436e5073898e02540f3907317fd423e49f896ea11b255c54f8747106619543058dad101632fa845c5530b09422649c8d4ca10f1e845ae50859abe17a25ddc4b3010e039c09681811ee2266463c8a031a8238e45388aed067e17a4452857d0eea113c3d186ab1775420e0438a6f14e6350462185e9210319243ba507f94fe2a5a83ec4b3010e06047b88dcb133231e4292851f14063504576833f0bd217ac3ba82c70d561a143718a34a0f72824638833f073e15f283cc1e70af215f428e849716260b0283bcc71147e416c0be813f179541d607381810abe372c63c8507092e12d4576899d03ce02543ba8b1317fe1ce4839c279057541c618c816b1a1141be235906aa0db15e42be85230a5212a46c0506b8496110a77ac7471de941a616084e90575419e0758bcaa0cb1fa4831cbad11d94186621905f8df21dda82ecd8113da0b72789c13f01d60d8c789817ca0b715e42be846d0a3e12a45195059800e27d282bcbeb114a41565ea8a8116b9414e1be84f2a0a31e742d3504f836e110a826c5c31b29412e405901a9f3b38d45738c3315e635ac3a5814913b614f45148f9d00d20214043806f00f60a8411680fb01d6131c4ab80070396271c4d7822917fe06e436e86a903c610e44418245121622ac4785049827a03ac0be50479c6a14bc63950458d62222a3e8c90d0fa2243a623cc470af9410e2a98310a083079418a903f93f226ca81ec1011f0540ee1ae82e3189540e6276838ea06f0bf40cd9008a06b066c3858276997f1bf465f5033915a242a818c82d1c0540be23d81e2a05b22b448647d19ba61f7c3e84ff59fea08a2815c9b716c940a612285d51512) (ReplayFast.packedGroup 6 0x2b9c4ba8d6b147e352461990a70e9240fc84c89391e860d7284cd099045e28a281fc4c70cc604b474c903f0b0a391c49c887f21a1429e331898f010a021c034812f1e6e24e48538e47098e3cca4c7c6631ede263a86dce4721b33aa46bf8ea707820b940078c8706fa435624684429a1b343408650d18a3a1544419890ea197395432b5045914641142f4509982961d244198a290a7a08cc72f8657121a171c4548fe4a07f131c0a58e990782161449c835f0a3a20cc150890f07c20134440847f062640fc0f14ff1a0b20c524c7c98f025e3fc407383c11afe426449f9042a1330b148588663029a426425b817f21930cfc861ca031331426649f8ecf05ca39ec2c38bc309de23ac473872910f53fc64c7893f1fe2410a84bc9f115053fc64c7812f127e198c3d6814d02f231e4576876f0e8e3fc2798c4970b0939160078d2f05c60d726bdc2e51c892d663ce85ea931f04bc3318d7b01ce41b42a98f3121921dd463e8aed15d604ec0a381411abe38e484b896312ae2a0c4c7810d213212dc5f58b58a1334264583509781ce004407a8ea92186432c0074f31a0da039c798506d8f5a39660a68c7e9af73dc40c087ad18f2432472c412f8cc635ec09787491d123dbc3ba80eb01ee01bc5798c9f18e2402665b850109ea360477ac49d1aef149c2bd4cb78afa15e4254849d050f14846c0412f8cc635ec0978085096a0a1c589906f030205fc07580f7028e327c65b877515e631c46b1857b0afa083423b8d158a0213d46c04cb78c92436483d8a990bd12c4e25a814d1c0e31f463f817f0a0213d43a0873b133231e461c8a71041e15ec344852514690a1e25a80850a123bd42be80eb01ee29cc62187751aee1dda097c6631af604bc589828720de425c043806f00f643643ba8af318e232dc0be80fb201132de06b86630276050464f90090a0e15f483684a9093a32dc6c08ccf1a2940263979008a12f198c6bd8b13050e41bc097818102fe03ec09d872f212e1dd45799009096641ea804d0091f4d425e39c8747050a1594498883d0492092c6c68d5d11720e3a837c99918f238e457687750e721d1c2b28931107a435449684b3202321f445142879626198c6bd812f0a120a1c043806f00f641bc075817512c6327c54190110eee2ba45798aed185e31c46af85790afa12a424e8d8109ba238447188610ff22d743c7907d8b8a178a808c9630dfa404484987410eea2bb46a487d8a0df41f43ba906f0eed41f62848ae915e62a4c6388a3f0af215f40be84a9093a050464f8bcb1b0227bc26c83ad074e202c16e506f8e22402437c87412126258c05c90da850f142477a80eb01ee0a1c3ba8c7d15d22bcc5768147185e31c46af8bcb0af215f46ee84a9093a28cc26e906f11c2238c4309096a0df40442f442878e721d1c3a0873b0aca35dc63f813b028e0b044b181eb050e19f26bbc7412022424c4b181470bd235dc0bf4ef58a123dc40c0855f0dfa1c244cb899918f22a4c6a08a7115da37742be8775095212743a09093158e346c26c83ad1016425a589c6631af604bc7ea90770e5e3bd4043806f00f6035c83e80eb17962c4c3ba8af318e2416c28084f5050a41bc5194b138e721d1c589507d9faa0534768817d18f22bb43ba873916270a14124824b162541de284907d00de01ec868877715e631c483b906720b5434628490d101d6258c5e5909320b61d045c450d18dfa14240a6817d20ee31e45798a710eea1d0486f507d829a31f463f817f0dc61d0463c8a7121bd3f5607d850721a13bd60a68c7f18fa1b8c3a0817f18f229c486f899914061be439c8ef5050a09241258fd5162612cc703839f067d2c4e06b8d2f0886158c25f81e905822c4c0b74fd5a0fa3f5406b8d2f001e110c0da84bf03d22ffa86fc50921bb1c24563905aa15b259418a47d98cae19443ec8fe4a06f08ac5ff86bf03f135ee81b86631af603ec744504b8f223b6281bc6631af603ec81b904b010a42b40c084b7133230e45018d41041e083480f833f067a37742f585e903360b2c028847b21af0c542d38a8113f542b63318d7b01f6435c825d0370aa6198c6bd80fb025e42c4289871117722ba45768aeb177e2a4c6178d4904ee09cc0ca822d21ba01a4043806f00f6131c8568bff04561d1c0f586dd06ba1a0c3498695058a2ecc31c82bf0bee2e8c09d86550ca21f3441685e10b86412c11a80c9158e0ebc4058bd4a1bb35ec8588fad0cc540de3318d7b01f605340be899918f230e45018d4115da2ee4858808521ba12dc2f585e9041e0cf4106901f1e3e170c2e39036a1bb198c6bd80fb029a05f463c8aed1772423a86dc00f213b06d467c4e9d90ca3a72808c5c30b8e404272dcfa51cf535ee3318d7b0e92052c72d908d810e31f272dc6631cb602147b78d7a9f3b06541404e5b9cb6198c6bd814b0e92131c3ba8af31ad63dbc034835b199e161428e85471cdf0a8473784429cb7198c6bd8f9d2112021c7b74d7b8cc6396c043908d213a43243ba8af315da28246b18d5f1af543262a98747217b24e4188509da11a154c3318e5b010e04bc79b885712721d1c3ba8c7d15e62bb409d81470282282451f8d5f217a357468481811bba0924125838f05f603dc3e6833912c60b2c3c7508d8cc6396c043814d02fe26544cc8c7918be30e45018d411c722bb46bd85e90b86))) (q (q (ReplayFast.packedGroup 6 0x1cec863850109ea23bc4758d1b10be3b0c45d867d0d061a040f988a5092e12d404a8d711d060d62863c5790afa147424b84b5012a079c4b0827917fd414632d8deb177641dc0964f159bd6039c0a6817d18f229c44ca8c33177604b48ca88331e292eee6f5812f17763f5420d4bbb8cb637ac097842b17753c562968747190624342848fff114e23aa764c2a1039a3b226f5c0e7025e107c2128deb0cb6433c6f5865b01ce04bc212841f029a3c5463c8aed133235045018c39132e2a4c0418f9e9f9f1d8c4964f9fa02612dc2f585e9041e407c19e8f1f0b86066c2d382fd20a229e43b7873b18d137ae863812f084a107c8ca80e7029a196c043817b132a334c8d88deb0e5e23ac45d82250b12155c3a48f909bd746c40a680e7010e05ec63c8aed132a334c4cc8fcf234646d412ec7491a82280c2f4876f0b86171c37c870b0dfe3f4c477885f04ba37ac4c2c4a11f3d0976150829b0a6e136c117825d04c6346c88884ad130946d62ab91b50aae1d8c51591afa35e16228dac2c1057e24a406991b389e2094a8d8c747029a42328d7cfd7044946b663485cb19a146ae10681cb04ad431e863812f084a107c073865b1e9e31e457687770e22433a863c12f084a196c043841f232a3dbc04380e7029a05ec63c8aed133238e46a08a03132a317c6ee85e90b86431c2ab8589092e089419e833f1146133c17e82c72009431e0a690c6a3531d8c34051a79c12315c0fc51a5816a09e45888e08a34703440b751a19c72228a8cfc9f90629467645488271219466e297817d187a162a8cccb111c120a240db89fca28314248a0519790c622928cac85b025d464e5cb8228a323170c4408657121e463e55d8b7ea2db45b4519518d83960a628c5cc4323131d1c3b8518783ce38228c2c2cb0f4d460e14486b90581460603d8c9ea2ff1dd43a18a96996b12c465a517d93ce0b728bdcc7915da2ee28bccd711d991fe61b287f9075945de3cc8796a2eb226c8b9cb4d12153b9e7738774a2e3218c348516f85960ec28b6c363179504be097865e8c67021c319516b93d227d28b4c681037233e28b3cd2f06320b941ab51658292323a6c8cd9114e1458e04285baa2c305046b9515f9ca221e28aec6ef04e5456e1be8252a1f320cc87c515991521f544715157952628828aacc710ae9074e4b181d31a35454e45188a511fe218c4309122a2a3052c2978c8f991e05f28a7c00f1a5e0bac1ae432986ae0d742428328a29b22a4471514b812e1cd44ce8d02a29322ac37488e2a28f255c64d843aa28b22a44865059a0b20c4a8a1c2fb066d45066cd8a7114e631e462191390eea44fe3a0913da1261dda89cd13b227201b403c8962a27703ac0a0817ca27306040bf80eb01ee051c4b14c478df23ffc623412f825e196a89bcd5d00be0fe289acbcb21e944ce25880830b7544c626181b708d144be4558906a25b374c44e512b892e228a894c14d01ce05f2522cd631489449e29e890ea24b338489181dd1b01448e67080ad1b02220c4854aef94622bbc6ea5121867e0cf41658e14a23f23ec88ecd8110ca238288dcce117aa2a5c11d8bcaa23321946b25117994a26840d8511591ee226a889c8e110c62a5a888c2c9058e35ca887c86110162392886cae90ee1442e4b18fd30eed33c66788770a213217c45251079106227a882c51f0af1440e09d814b13fa3572880cc450ee943fe4fe8316a1fb14a42bd50fb81ea2f2a87cc3c106be0f7287bc99d1f4d43d62be8579094a1264879c523146543c607d85070b7543be39788eea02712ac80950ed93fa05a46ae50e583d62eca4c7c523131d41b63cc89549d4306dc13f4de59a5e003c0da822a931f129c51941c5997a182a097c663025e263c0e2808709662eec87241c59d42198c09781c5010a3794331906d01ce3a22869d0d304ed43ae1db8356a1a715dc1508497180137967498ed720da0c640b58de4a1a30dfc69741c5a1a23a84097866321a62bcc51f81c520d943a66a984429bcb34bc1ab8de5076e439e4fe83f6a1a3263c331812f025a434404384b321cb437c50390e3867e43861628d7ea1bf25c46f98c43210317a4840817ea1a304bc0968ea120d9429e0038bcb135e28cc0f188ad1102242a84cc01f1a1941b61e08d7f1dae321c1be82e105ca435276bce8f1d26003a750c98f0cc604bc3d6814d20da1ddc043806f00f62bcc6388a3f02fa3b5c7a18ea101d22f2c64f8bf320b53a860738ea09e871274292857a9d431cbc1e08d7f1d4233e475a82e520c53b5e331814d131e04bc3d6877715e628fc0be8d6b18e241b403d806f1e86343476b80bd0e92371a7a1c50b01d22f2c82d4ed78cc605344c7812f0f5a1ddc5798a3f02fa41b4037807b1a1a030405c808501ce2bac71c8aed1a9231c404380691d1e35fc00782e11dae1954419883110563b3484c84971e8542662bd857d114a149428f850510c235927a1c1e717fe08a41ad81b900be1b743b182c09daf02140f387390e8e3b34160896100be092c76b84429d9b15742b18442931f198c4c78085010e131c034812f1d9a42647a180e71d573a3c74983c1001e0df47555099927e3a3c53485871d26003c2a38319088640fe17083529e87198c74490a69d9b198c4c78085010e3d0c2638ecc9e87198c09787ad131e021404384c700f601a43bb8af315da) (ReplayFast.packedGroup 6 0x3c08f88450e1e341a17cc167057e07ec15c8b290012015c1fb87e710861e4417c427d8aa60c4449a858502ce48fc9248ff504fa34243f39039016a121c92b838f216a00340fd5257890e154c0b38d090fce10fc1c384cd1842079c10c8193001e210c08f80350f8619b42fa427d9fea154c1889249126a16140b3923f090a09f41938795207207ec05a8747044a085c1c38193001e046c08f88450e1e30b281cc0df207109f6242800d00c6016405a819309da0e3c22182530fd609f27fac553062224d42c28167247e0fdc7dc84850f8a0c9c004800d00c6016405a81931fba0a248c187e50cfe3fd4221825304fb118413e4ff5887e092c2668ff4a4ab1d1c7e6523d896e020c91e833ca4a7125c1128083067d49466b1820c84fb09f4476524f85ca0ef2926c4051afd492e0348356a4931014923c55306222504922c935248733f43a38afb95f62cb2920c08302fd48fe4a08310a47b281c6f98180a47714bc2c551b5a3e203f427b91b5030148e68f880ff1dee13d48dac17d00f646d46c05237810e17aa91ac9612412084c90a5233810a3dc2918c73d0e862b1a917c6930db948b61f68356a45700cc098522983d6478a913c5071c813ed60b48fb4a44b12d46575029906605343a3853d0ee62bcc5768ae71ad635246198e0f053e397c32b902d121e1acc02785f90bfa21fc8144aef81a2468c0048132957337545778b8100f22ae2911ca0516a1432603c82c9219205ea910c06d1795487e3b68e3b17d5486690c8a32a43b26144cf521b90c62b1a90cca810b49485e19783daa42b3abc13f498b89420bf4441898aa42728bc5028984a3c312c419f51bf858a0f0a32fc0f51f0504be097865ea2d303bc1178272a1e726d40f250df8ff23c141d68363237d4336189824519b627ea840c05d001d41de5e5852921e541be75a83c2a0a31b2c1614fd583ca26d44f74fcf8e0a3c563a891e09a2b15947e74c47867a0cfc18082cb17a92eee564886c96271a3c22c8d128cc7008c650412f825e198a32dc197193d10ae39d86ff0edd097629282fd07bd04be32d8c4720ee24c40978f1504ba10ac20d8c0d010e12cc0a690df0c6631f45a9851d0e721a86451887d125910ae12e9077188e24c478a865b177604bc7ea842b081e414404384b320f63dbc54c8af320de4202215c42b1a2a1a840428b129a2b1d247448f6f0eea03dc075806f15e62f2c64f8c7120b63d0c68a4ddf8a023602350c72f22d20a1486682491bbe1cbc307863924261e5c44686810d4243ba909c7a921dd48464488680a19b24b414282a71d9a09242628d2f0b6d3f5612e90771faa03ec828425d8cb6311c83b8931177604bc20f84250826021c0a6825d0e5e3e7c866817e9f3f3e942a891ae84bb311c83b8931025e104c0a6865b084a021c20f8f1501f605fc4cb8995133231e45498cd31872280c6a08aed1f3e09742ab91af0aae28ac5c691d8a0ef198c32d812f242241dc20d8c0d010e05340bf89991c7231e45388aed0966366c3bb88d9114941de32d812f228241dc20752118cb63c546238bbb025e107c49c84250826484490951698ec645a2909c14d010e05fc4cc8c791a822bb40438fad1ede1dd42f585570e7216446c686391f5e1fa44615211829a021c37c8c7ea41f2e246cd520d995a366a905c51f146548260f38960a40f218c5cf5205853e08b4142520390623382900c7110ee1442e074910aa20312d488051ff83d625847508ecca3cb2e2c7668960a27b258c89e51d99b1a1b0c493508d85fa0cda623c12f188e103c20a865b010e1d1c8468413181a12cc828877520f62bca8cac0f7179542360978c470826103c20a91411819420e0ac82ff07bd061e0c391e4988f04bc8418427084210a48ca908d0a5a1d1c2c58a6b18662acc45388eb0e8e12cc623508d896614b441987470a1215d45358a6f186638e4559890f115622a471188a4a10705343a3812f0cb6423476891d91dbe420c7268c7d0182111c20d849d00f601bc5e591fd89ea28ca846c65b029a1d1c097908d084947ee1128588a3f33ebc46251f79a1e47d65738774a3e7092c14251f180de47be0a2817ea10714b484151ed83d630848f5c2490575027e049809ea3d307946f689af033e001a8f3c4b11c8142168428aeca3cb38240da8c4aa3c706d470451e1915608cc56150838c66420c2c551df8a0e03ec64751dd801e092414251db9896079c15d51d990661d1c2968ed1029a195455e897518e20f742bc858b0736106a8ebc1f30581475671c9020a3a722b44558a34a30b22ac485480b90c2202c8c251d180d231f2816c5332059473e1cb83da933f0cfc19e82ff22211b4e369899ea39b08c4298829ea39717146d851c990fe220c18a4a7b94f6169a8e3c8a911bd47166708b4297772eec32f51c380f62f2a8e0c4b50b7546fe5e58b6317aa22dc8dec86111bd46ee16384ad067d46e66ea890d121e380c38b88ad11061e3c13b81a71a3546de0a291b5827e327a8d8c1f300cd433e37c88ee9d071be44754bbb8cc62eec0738e8320a1431e71c9108a0a304bc209840f0cb6021c0c08e8920dd3c5642c812e9d0704bc5dd8413181a45042074deb91c2227443f80ac977746540978deb177604b4094899d08563c54828872f01ce05340be8c7915da29c44cc8e391e863a243ba87390e82)) (q (ReplayFast.packedGroup 6 0x4abc9468c91032604ec3ac8cfd165e35ac14d4769811201a424b822b00ea02043b481eb16121284256928a8ed31284256876899d7208c330815b100e33ac69e5157820e363c77983b08ed3022404384b300d2125c1158331066601d40408769087e10f40db81bf08c61a0435481ed001e02e45e58a3322ae250c4a0893b251a13fc2c2856d12921984402882125671c644b351578b1e0efc3308411083a056c8b68825100e0f6c8ab8ee2a51b104420e916d104614f440292bb1dc51da60448087096601a424b822b039601d4040876903724a343404769892e08ac0e4867f0d061a7c3b492b325720efa95dd15707b14ae6330875910421c644018853164a2c8c6178c33256e474c46e8899120d4ade2e192b59102293a959c93b25651da64a087870ed24ace2a88588a51707a40f3928aa563003c12881e6a55f07ac340526da4da2152956c7191006215431692ab955e2cb2954c52f0a5a059a953c3b10752238c07984e11ae54a963a08774a547101c6734f4782223d1a950c1e7054a003c08e8192a53f2efc5ed82770c52164c0d8529d82ce339c05a8111023a42e2639c74718e61dca8edc1830236476a8b6c36122d94a6e2e18650a533137c0648d72a52f048414252958a56056c14f529391c628645b7528d83da07bc94652918e8a1dd2947c57913ae29ca5decbbd0ee54a360db81b52517110c00784cf017235ca944c6f9173230b2943cc2102be048c9438ecd036e340c7d5876323d94a1e12482bf016a1d8c1088fab1a054a1637186850cf9475e3b191d6a4ff24c47eb527d907235b293dc931196623bc4378680a4d328fc638818102fa32dc037807b24a704f464f5249900e21428d9c93117f934565928a9307592e4649391d9112d2dde6fc88548d131554205858683ef0d7c06a80e3075a201c31c41c38aa610442c341298aa6070c0fb81291f6a0b02094c1c3248e1044924812901f61a242a989410b12125c20587390ec21d7c785882119fa301c5978b23147e28246198b91044a1b5c267884500d2382435288ee908b05ec19f833d0092050488884751106243a0fbc1c3248e1044924812901f61a242a989410b12125c205801103ee1d84785882119fa1a0c5978b23164e28fc5048c331c722e4411281bd0dae133c704806902f60cfc19e8b19009205041659111060a11d44418b77121107de00581c3248e1044924812901f61a242a98941058225841f3926903ed14fe345889c83ef46cc49541c3a48e1044924812901f61a242a989410b12102c24381c30012002c29f85b5099a07dc249843f04a60afc1f392691a2916d60f58219180e1e1a29fc009090e03ec24b87610ebe3c2c60381f7037a33f411284c30432085c5978b27099e28fc5048e390a7e021c338817b067e0cf42da80490282444435388831cd514fe00586590b6204d4353803b10de0bca0e1d2470822492409480fb0d12154c4a08589092e102c0e187390ec20aa44108cfd165e2c8c51f8a0918662e4411281e7099e003c1c384f3114e241c48688830a7e297c5308a2d13ee0b1c19f833700da47220e1c6890aa625042c484870252491c20584112492070c006816915c60afc11280df010607dc35f87870e46201c77b88451be610045968813109d070e243800f02d6079c15f84cd087e094a094c6890aa625042c4924708161c9c93d8129090e133423088ee82531a243938553248e102c20889410b1249ec0e18cf901ce49f4124824b0106125c9248129001e00f40b582c10ec23c2c67e8683165e2c9c51f8a091c7205ec929833d02820b1c164928482531a243938553248e102c20889410b1249ec0e18cf901ce49f41258083092e4924008812924fe1d847858cfd0d062cbc5938a3f141238e40bd9253067a01240a082c7250b0b2c5e589fb166e4724554527f8f0e19c436741c3a4fa092c393845f099a1224243927f03863c2c34082c107ce345447588c525071e4c940cbad11dd49fe5c288eea4fb1c9c50f88eea4f7154c112927984960a0c93ac1b504263ed405a524582d2003a344d249248e102c20886890aa6491493a86f9248646ba93ad249248e102c20886890aa649142c48225248622ec93a87391ac21dcc40e881715e62bb451f8c53227249de932878ea4eb363449483e7058149ce588822aa4e33404429526f8e1e1dda936c9d9165d49ae0348228a4d304ec6b3c8211bf523fe160813b02f51a2604184b70d12039c07d80ff24d21cbc49a8cf9032a083c4df8c391382314c5758b5310a61dd447f88a28d1312dc0418f4f247a3dc413e8d6713321abc371847b009a37b461c8689041d49a607380ff0e5e33e40ca8e1b24cf217c477484585f648f44788589090a2112932c80110a9498e40a87f510a1414638587769baf11ec0268dd69b4b08346ba847b009a3692361c6c320a1498636186cb0581497e39c8772a4bb110421f800d02d20e1c8768de307ed264e4ab8992a4b720847e65259896e359a92bc69d10f53fd603580771795359e04181811653083461c8998908b039c07d80ff04961cbc221845f19f10be60ca8d6684fb020c773411f8aa648fc92481670b0a0c4449a827d17860be405a82c109da093c1fb8b830632064c007811f006a0a248c1866d0d8217d217cc4bb098e2f0c0b3855305f213b4127824b07ee20845c183190326) (ReplayFast.packedGroup 6 0x227c2288dd325e3164c8b852ef91ba219468d84cf09aa14d45e1829f121a0224976c64b0bd12b6e45487f715b54bae970878f11522b6e2fd882715b54ba672e893f09fa143c68d87490ed232cc72e893f025e1c343b68ae715d22f6c5758e39025e203c21492c50f1e17ec454882715b20e6c31652e7885204bc3a487691966397449f870d0eda2ba46178585092e2bac71c8bdb18864b14112912b099e22044419197114a365c05688651a3610ec3c792e114ae209c31690a115ba0e6c28a52c59e622faa850c58d11c642844724e5d88520c4428e8cb30852163c24188471cba110c2678547106610a42c78497025e4b1465987490ed21dc45798aed15ce2bac6b58d49186638e448688ab11522fac0ad878f053e19544e685fd04894b7e3b6921f15ce2bac6198e39213f465c6ea4e5d996610a42c78847092e147409792c50e921da4222877115ce2bac6198e3917d621744098d37121a220c84f4847890610a4423843f08c215b472e8da8908f10a4221854709d6239c475869d10f61e4c3c8884710b94b1637c870d11d6163c477831109d611842418225099a2f0a6ddc4af0946080c9734cb3927210a442e842912722a6c6598799107a056c4098429127219a43a48769025e1dd45768d491abe4b1432a8c170bfa17ec2c9878f12c601fc2f547699b7610a496f887f0ed14b7e6dd84290ed204bc96f8ae7169234d4214893f2256163a972c70f0ee14b7e6dd8c3325be24fc94592e3905e449a96fc12f0e1a1db45758e391866343c416890f120e14ec29a88ab113637342e78a4f0526195a6ddc12f1b7624fc96f89389b771d24971812f0e1a19a43bb8aed1abe352497287b30f7222142f185e900e636ea972d2e3025e1c3421492e50cd21ddc5768d5f1a922b9c71e8497096e17149628ddd0bc608045278dbb10621a22973cc9104e136ee32b864f02a236ea972c12f25bf1c343a5877115ce2bac71c8c3310fe1d2c4168d37120e14ec29a88ab16d2173c96f52e388521d24971887d0f6621fc3dc92e512422174334883d0112056c65c52e58e9223ac37c876f15da352432b815b0aaa20f449352e388521d24971882d0eea2b9c5758c331c72243c483851d114e161c47384971cd54b8e97184291f81248645d8bc30b0e248442e52e38e9212dc71ece3d0ee94b8640487f70f1d4b7e0e88a4ea58b352496252d989f609ca963c273258e09da962c5c702ae432a961c13d258303b40bc52b9829205fa953c8c7245d4a3629a8a329803107c3b4c93915350cce38688ad0e8e1db45748aed15ce30bc6af8c330b1a238c47085eb0bd237743fb889910c618542e18bd512162b1c26d8ac281df125c0348089010201d4043833309661da495c80ef025e24fc21489390e1a128425687470eda2ba45798aed15ce2efc5498bdb185e35ac6a48c3318024a3496e92a7036222b447088992182242a0d8cca51b02268464f85fd01e218a42c985e1036219440618274a54f13fc2c28d810a3a154c64f8c9102a20a7a946c80f251a13f46c08c9f0bfa03cc316528d901e4a9a600c12f066320cc8168d81193e054c2fe865481df4ae43b484b306620ccc0438075010203bc600841d1aae2c945978b23152625d461992c1126a201425084ad22da0ea4412928d09fa0f642a1843b14c14b0641192c3095a45b41ec83db0a6636047a0c153193d300624b8069010e0cc425980ef1802064c2c2813b0a3a209495e4c0181de4ae43b48089010e12cc198807500d2125c073858518020494090811d02223a54007870f0b0a147496092c510aa2cbc596897518862f243b685570e861cf441183df07b203145578f40a58b10fc2c2851d100624d4411856d10a6079c5978bff12ea118c1ec908b86be0ef2600c0ef0ed212cc198807501024b12077c0870966125c208908b092e021c25984110b0a125c0348089010e12cc040807506661da495c80ef25ba104428e85550a9a151c3a58443088a4b640c980e7024a1c3c5b58ae915e62efc6b584a1192209bc600829ca5b32fc40b292d8a5bb104409092dc81df01a424b80ef0cda104409192dd8326339c5f88165036a2ffc81b848b0b0903be96e8853165a310c0778bc902514b76077882112694b0e23692c2a5b7214c3888d00a5b306ec81b4e95887a122c74a52d7892e16228abc80722ad4b562fb80e4a5a706dc7d2822b0d7e3982226c44d088e2392968c5891f4a1542967c5570b114b363858a9681df1c44402851310aa2c945918b2d152630bc6198c4307620ea447288e301de11343ef84e117962d8c5078a3306f611b423988251a6e42dc45b52cb95264b265928854a58f112c64852b9a5721da404384b3066201d404084970b1e104420e8589258b355c96084450a3a2cbc5918b2d12ea30cc6218bc90aae208c1ec916d258711cc69b52c18aa239ec95fc823182330445e452bd87be33a66748852a573021c259849725751da624b876925714aee214858ea573022403491928ed302245cb8768a51b45b40ad882507b54a2e2088f1a99d71c4c5e347698112021c259833300ea0204034849704561da40da81bb2516163c2088429083a19844128807020e213c5928a9307620eac286858922da15446758e7aa517022404384b300d2125c1158769006206f40da81cb06620ccc03a80811286250449d84a1095a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68449f8d3515e635ac514806901063d8c07380ff07820df411285850a3a15347374a298e1a34820d0c1ff033a104c78d8749025e2174409883d010638d425b8af315da28fc6b18d6b1a9205e4961820d041e397c07c81cd04b217e45e5829f1b86068492b419d83fe04bc0ce80ff25ba28a4692808518fd349651481ff025e067407f80e7083e35fc96e8d2512721d243b78af3147e3e446bd4d2583fe04bc0ce80ff1496039c20f8d7f25ba3494419853d0e9638d48148ae7066630cc79e4f9181064ae2739c3110b1e120c8444d25949607fc0979029127d28a60ff812f033a03fc5258c010e964b743b78af3147e3a6449f80e70e961dbc5798d6b145208b4688c28504fe1cc60dc8730998734944cc419d998634440ce4e6d9c7239b2688c12f0e0e07fc4d2c9a51db5330e9628745251a1aa449c812f0df21c3447588ef24fe49ec45c868110de21cc3cb85510886223c3b3892c847310942c3419da58a24e40ff812f1f221d240ce808300d601dc212885d04722a5c64f85fd198639cc55e4239825e1bec2fc876f1a22330a0cec7491f2207fc0978179132e26544cc8c791526334c62f8c3915da2b843b786fb25ba2a5c33e89f9033a346c2988361053e0a841ee83d709aa08e40e687b706260e9c1648c9e833b12bc1078451033a11541d383631b853ce624f8f389f234b1409781ff149624e476d899519a631e457687490ede1be43868f91235d4ba62c481b70aa14b9e4d981e2a5cb0b2c40683aaa5bb107c3d652d998f605f2962cc7b1db607fa946cf6103fd495e29d928ca4a7050c9294b9b88262e6a8a9ca0d06f54226273856c877703f438783baa103165c2f54f7383ba4ada7b4c37f07793d3623181c8870b0e142794f1580d20d72751c9b703c6346c11882989b5708c496c4cb38cde04ba525c1ff149304bc07e870f0e923da24d2cc7915da2f5a423c4251f811da609780fd0e1e3dc225cc4252111120643688a4889b11742308447877a35fc47380d51d690ffe0398f7a87df239c475869d0e650cce47388eb08ca1eac92b41ff83fe24fc65984290622163c49f884683ff1d2465983ef090204bc387876907fe4b945748af315d62efc6b58e390666128c257844725c2346c118853509fe09c40ff829c888f04bc61784a3095e428427f8d1b0cd2111c46e886111321e3c4138906888f13fc45588a9119a1e3c2ca8ea3033645c2199c12f0e9232cc1f7848107fe125c9728aed1abe2bcc6b58ae9185e2f6c573870f0ed210a43348333089a111c85084ff0b0a346c516851d14923d3425c88a901de25643c744478a7612842388c1d256e0a845d5813b1b550cce21487490ed232cc1f7848107fe125c09792e515d22bcc6b58aed1a9219a45ed8bbf15ce1c3c40487f725c20ccc21a8439110614ec2508471121e307495b82a10b1e448c09d86450b26269407386288667292c3878333183a12e4225844704e209dc11780e7020618740c989630276306a199c4ad01de346c27f83329cbb203c28990a099e3346c97044e5845608a4068803121011206097870f19e10ffe3a4876919660fbc097870f0cd21ddc5748aed15ce2bac6178c331c722fac1ff92e10f1e4bac45485fb104e4564269890711ba3c5444088831b990ffe5f58c33185e397424083ff09ca242c44191531a3613fc47044e5915a23cc27243ff8a2221941ff4e5d8a7614d468d851110ca1f5e47088f7113d1206486890f1baa22b444185931a36069c8b843ef99661d240978e5d127e1c343b68ae715d630cc71c84810a3a0fbc48688ab115240847b98e5d127e32cc09787490e1a1db45738c33090214741f787d711022bb46af8ae9121a04bc33492c523a642fc2c985eb040645c2962cc2f0896111c2c692f11ba942fe45691d3145a164c52485eb01de12e21f7c7d70902147409787491966397449f870d08521db45748c2f15ce30cc47990bf1e9a203c09083c110663aa486d83ef096e30844d250bf8fae32cc47984810a3a04bc3a487691cba24fc386876d15d230bc5758e3915ce42fc452915390c2218c47988811866209c6cb91531c4608f452850bf8852111443288e10a1e04841e084e7088620cc2a647d79ee6120428e812f0e9232cc72e893f0e1a1db45758e3915ce30cc3b4890f12161f5c45690bf0f1e346c7d08f731966397449f8749025e1c343b68ae71866120428e890b115a1da448787d715d638e485f878f1a3616045748c2f095a12bc2268c1d101e20cc96e4f739cba12042c0851d025e10a43a48cb3127e1c343b68aeb1c722b9c619876908d610d421c8883121e3dcc33488330a8e110c0db84e5094230747b2903689cb30cc485890f0fae227c5f588632246449495b4481825e1d246598e5d127e1c34214876d15ce30cc5798d6b0b0a125c97384e5039e220c29d84810542243c17d813b07a6204c68444e5a5ce10a409787490ed232cc72e893f0e1a1db45748c2f0b0a125c5758e3915ce30cc57992c50b1a428440787f725c204846bf83c1058a0d7c27288ad1156232468d889f131206846e944e591c2219468d853509ca242c11e8e22a58b4b9c214812f0e921da46598e5d127e1c343b68ae9185e161424b8aeb1c722b9c6198aed1abe2bcc6b592e902420f041af8669258a4bac52e8adb25e64bbc46b88a4a5e722b445588cd0a2a) (ReplayFast.packedGroup 6 0x3a407a812f0e922c1c0a487110ee62bcc51f817f1ad647345748c2f0fe239dc4118fd9103e2f2c670804116c20a6c150823304be14dc45b911c9cef4d4c0974b0781fa1d24388877315e631c451f87d901f6100c583850b182a25742be851d092e39dc42082e51e2a336273bc40326b639da583c0fd0fb22c1c745812e9fc33f847978bc29fc3100c7238ec126b63f841e050a98fe245327f0c40307e60dfc85482e31fc2003a854c40306a93a2e4a2876a960f1f6407d840301fa039c583884105ca4d6c605837d1d152c1e2aa87d901f6100c07e80e7160e391c9ad8f5512f2321c5e190a926b625e42218bc3080615544478fdf1dad4d6e20183191dad42a68548796960f100c5835359853e11dc14d4ffd8f9e3ff29abc3eb18154d462018e468fb31d2407e812f01ea03a43ec871126a61dcc5768c5326a2258c0979355a3ea21543e79345903a1e3a97bc33d0672112416f52219fb2488495c51f58ffa21523ecc0fd025e1d247e680fb01ce052c41087d9104a19ac49a9345080a3cbc11285868fb31d243ec8cd323e91f6607a80e926aa001c4d78c9f12c6052c07e87491ede020c3ec8fd30ee62bcc638935903c6149c97b47d9979619ec9ab877315e62bb46388d490fb21acc9acc2a10536149c648825f094a15f29abc26104d60a7c14d84770a4228cc3ba84a518894d560368f6ea5ef4bdc14f53538e2235829a8c14300da34829a7c06d02fd4d360bf89991be6280c5968339067a2154224879f05bd4d2e54b8ac714fe327c5a285a70b9a1e845cf5349933235042f45347882e391a9a2c5570aaa4d0e4128c10a683155499fc40506214cf64298855104a201c202533b90421d6432b53398d1a008c68953378eaa078a99ac7f5102e213a8b7c80122dd4cce3b08786a09b17148264c51811212dc1078c510ee94cc635687b31b2916be2d785f4a65f4abc160532d854e39841415293915a13f49498f0485e7002c179813500754ca69948680a6572ba43bb4ee780d23b9a994c1b904fd4c9e386880f0c5d4c963d68776a6470d7c76e532181fa142c2af531f842209fa98ec8810d5e243a98dc41b1d4d4c66258857ca3fb14048fe5317896a15ea98ac425211d4c4e656858aa6232a5c53f85a4a61f0a9413f43cd8a121ddc5748af3152628fc63883ad02fa0f342bc51658a564592986d01d1e06091a985c0831ee14c260348f70a60f1eac47753058b4a29f653e89c6a607144c47252f1833a14ac9785301881e0c6c1ab52ff9b1624f2724c70f1c914bf617f8336a5f7141c2bc4eb98f563ae297cc009030606d414052f78af615e424c84a509aa360297ac17d02fe03b40368c9ea5e71c1c3b952f18e964bbe0ce92dd9712162a962c1b5001600246108183206e09fc2208254a5872b2459e52998a164a3609083c0a4f7377482250db80ea3e02844c64f0caa012c2ea502990da2b1c3d0879b0bf2189a525c19d149624c47b1c52f1b3b36742c54d7b8a0228ca525c749149606746bd85090842142c09085050eca04bc38684b31ec619ec3b98af315d628246388e390b1635fc45182c5200e1eec19b500d80fa40327b1ca4b033a35ec28484210a16048427c8505025e1c34259877315e62bac5048c711c72400c2c58527146628b48cb8d7f13ea228c56382c5110a0cdc19f8043062935ee097819d096635ec2be4f3d958e2d8c45b4ead946644445e58105076139be7548c20949706742598a4b126237d6297857b1b3b29cc5dbcc431c69292e0ce84b3025e292c5db82970af635ee5398c431ead2ede0978bb71a6b2bcc7ab4d258a0a28ca5dbc12f033a28fc63881ff02fa05fc2c58d9b01da01b42938521173714146b94a4b825e1c340ce877315e628fc638858b1b36149c2908505146636040ff92531a4205f4036896b81da2f2a0ffc07901f206020cec1ff02960672490c9a71e11068643288a4833b067420981a112d624fc5348a4b0aaa20f482589211721292e0ce84130342292c4b5893f1e3607fc692812f0e9638d45798aed15ce28fc6a48c3302f202140358077173621743cc88131cbe195c5db85f90bf6174c4b1878f16be21fc483890f09ba22d24b5c19d0342104c4b58ec120ea06740d08d35127233ea69ac19d12d63b0409781ff14960684692874b1a6a2bcc51f817900d235ec407812f0e1a1d2c69a8ae917b618b45798a3f02f201dc035808515d638e46b58bb70bf217ec5e59021040212bc92b82a09af7104c86d8eaf06323ab47334d25882604bc07380ff21b525ae097870d0342067420981ff098235ec2c389390e9625ac0348d2092d70684260819d082635ec2c389390e9604bc0ff8d251eae2bcc6b58a3f088a37d415092571b3a25ac0bc4d9d80d601dc5e5835b06ba02e46ce4df5834213040ce84131af6161c49c874b025e07fc6928f5715d230bc222870d039e07340e88d2100ee0d6c1ae831905c20b9c407800f1bde02e427e8d729af704bc0ff819d082606845258d251eae2bcc6b58ae917b62a4c26084450e1a14742aa874b053e0a840e781cd1a4201a403b929906b60d7418c82c505c20b9c07f880f001e18b41d780b90bf213546fa4d25833a104c0d08a4b098204bc0db84b90b0a1d2c69a851d15e635ac14f82a1045a072c1418d711b324a9c4a84a29882637f20d0c19d0826292c0ff812f0e92)) (q (ReplayFast.packedGroup 6 0x14ec92b8def1b9a1ff416d8986a70309640cc925705314dce25184af146523266b189c1215223246f788e511c6220c2518a3710c20c3405648c98ffa2f5440d88c88e0b33543ec91d1127603f409780e701f600e458381d901ea03a4382826104ce2cec5638a9713de494c64f9373053601ac29d88fd0a6a495c6e684af040a26ec617898911be1ff416d4cd5829603f43ec93808b4702140358cd50b454e0e1039015039a32429c0c9e118f205fc0428658a3a303f407380fb0fb200e45838e9b0ed541fe0e682a09973171c65c4a3b8a6a08c48e88a3a96bb218c83f8b5ca6ff1d542e18cb89be30a340e68b3b0e0a37c2599c3dd07be0de45058af50616255a464cb55170237543a88ac71ba627bc48482db119222b459984a311394dee12c8298a6f32df46298850a6e71c14130871716760a6274dc0fd0fb2039c07480fb00722c1c74d86589e4f1aa46f74e9b829204bc20b8e9b127614f441192bd10a60bec5978a3f257201a40428f269edb0b8c01e80ae9d3704bc20b88251f1a4d7c1af8e9a9eab1fc44284e9b829202140bf8cdf133214742988c390b0e125c7bd40398e46250474d8038960f03f409787d901ea03ec0748f6d26e64de49bd8b071ea94df60e6819904092c1e04188531f2247d440f899914062c1a7aac12f26f212dc04184050aaa33644cc8a03067a0bec42991f5102620743c78f551a12258c1bf803d02d94dee0418b2f147e33629bcc93b025e3efc0a5882510a62cbc51f8f14a6ef2b1c9bacb4511154dce07e812f0fe21f649b9884d165e28fc32c808719b14dce40b812e9edb3db45978a3f19b203f43ec80870cb14dc63f8881510994dbe5018e39067a472444e53678f1e4bde40d88529edb03f467e812e9a1710141be8c0a960f29dc70a89e725ed122e3f88d5083b31f6407e80f501f6039c135825f04ca342c2458f6d26de10140ec855512760c420ecd36f007213fc288812f039a01ac0a184b703b208146528d81137e26e44f38c53140a334c9b382990536241442645bd9b9a227201ccb070b7a00e29b7c1cd00d63e444cc8c39096e08127b6cd0b01ce03f407d80f50fb209ac12f848b039a01ac0a1803d04ca105c9b7817f132a26646698c390532081428e853d092e3db29b7c4171dad4db60bf93619bee2152245c03d26c2105c76b8417098e163c49d8585025e4474245856d80de2d3a245c6db12a208a4245856d26d7139c1e05361828604bc03693611f7e209417f92b9132a266462f8a0307be4da628e8589092e0cf29b0c06d028600f40978941127613fc28881d9194a36044f3936106be4da44f0936b223a0bfc1ed897514462cbc501936710994dae202837f06fa003c11285850a3a3b0414c81bb03962e5c6cc536998f23c529b3c7fd0fe24bdc1838ce0a6c304bc49d894100da4d9c4f09361140a1ff41e092f705fe10129b3c14300da4d9c0978299009a4d3256bc87f15ad4d9e49d853d1dd14d8609789dd13c2277c6178c531c72213440a881b19c2218446e88f3113507660ec8303094214ec4418a3723a3278c14c4d0b84be1f6407e80f501f603a407389571796282c685803909fe3aac8e893611dd14d9620284c705c24d8e7608584a6c3052488e9361144e37cc78a935ea6c314dc9ae83dd05fa11ec23e8379082e131c14c87df0b1e278c49d8b7f1211474607480f51796039c07e80fb0fb2342c01c8eab09fe255c505825f039e47440a4853705322784512935d05fa4d7e20b83c0a6bb0f5c1ef87db06f1474607380fb1a163ba620283c09a17039c07e80fb0fb203a407a8bcb1dd2258c13285bd1a163aaa8a6c89d208f1e8c16f4d0b8b7a04bc32c90471a161014643837d1afe110c16282e105de12840438797067e1ec45018b2723ea214c42a87cf0f1d342e1af81490a6e447466f8087082e391c685511d904a04ba823c497208e02140e78205137e31e495c840506fa35fc22e8442a08f131c112808706fa4ae486189849fc326fc502833e9edb24ec2c34f159b0a19622dec723128223bc47584ef0886119443988711afe101475a800b01c618e42de86589dd311ac755872312822c1c74dc8ef11d600e475a800b01c618e432c87a91d3500e64a0872311d623bc1e083c3082e0cac00580390c721fa43074b07880a2c1c1e04eab89fe14445194b07990e0dfc2028723128235fc4778a69065600e477447d981ea03ec07480fd01ce1f6478a8b0708063cbc76b8e470782110c01e846b17962ef45808eaa977b13dc2818a32960f3c5412f826b0e922c1c5de8dc69e2b1d2478a8149160e14ac2bc8a6b14e6334c621829f04c21dca583c14901fa04bc07d8b070fb21d24073841707820d7c7e088230a7a0f7451389e31886411c14f4f1581fa03ec3ec80e708063c547f0814b1eda14bc2bc8a7313c6310c4d4904784c22daa7b6cf150fb203ec20180e71e5e391c2218ccf10820b949258f6c9e2b039c07d87d901fa100c7238eab1e2a411c5fd4f1581fa039c07d87d91d56100c7978749062e110c09d8ccf23a20d6c88084be9d57100c723935b1d563a3c73bcec117612c1e07e8749160e04bc3fe871118592c1e07e812f0e921c443b98aed18a62bcc6b58a3f15d230bc07a80e9160e05248e6817f1cee21444118fd91032207c5e58ce100822d8414d823304be22dc4714e7781fa) (ReplayFast.packedGroup 6 0x2c542b58bcb26e639e45e5905917aa220c400884d23422c9a73cce1f1be20d941b088230f121eec73c8805061221346298b509cf34dcc5b188230a7a39e461992e312121d4445a4e799692228a70fc8230a7a052495e4df19be2317c5918af69be32c542b592bf03ea052429e882307be387c6f989e31be205f270fcb2d15ed37c607381d90e4a3434142804d045a0a626ddc29904b20812674ca271be605f2184d37317aa0c243dd8fa1146533564a088ee962b052405f88231bf507d641181491bf615ac95f88230a7a05240ec80ed01fe2c540fa8851165e2c8c51f8d6b12ea30cc95c83df00862f2c4ab8007141e271c4d783dd19aa10e427084df1212243414c86ad03c533561bc87df12122434356847d0ea2078c122829883eb03fc0ec88030e4e07d258ac8230a7a052458d8b15262e2fce5388b5998a6214a58dcce907b92c561af80ff01ce208c6ac8f9126bd2c1e3dd88a295ef208c429428b887a06fc1454a4d90a229166fb817a93772144955862e92971d44122491784661d4414f491188de11ec1024893834a1c54137456b904635641a6443381ce18b21a6c14902fa004c95c40b7817e032405b817c86831d2c7e641f5948a0b1407081d901ce0a1467c846301c600dc47788ed09e226ec12a8443078203642b581f5038e1a040f7834105ee1e4c46289351226245c259843308020bec19b8a071406310c59388550c4a1dda0fac4f104aa003423184430cfe06e40fa834101063dba1a0c417069a0d044a58911122e12522b5c4f104aa00342318443006e250449988c50f261e5417b834d08060d3c1a0856b149a19fc0dc81f511261252526c1c70d022e5c5264a4581ce0f0c5228a4f89da26ea522c1d91475261e55d86568be712d40428e1a81c30764073872f01c217cc73c83c28be71cbc2f9898711d917ce3978fae81c71eac5d640e181c6076439780e7148a095400580e101be18e41e185f10be616a42d5868119f2118c22181c705ee12fc526c1ef04511196232887a948b07643978a3b81ce0a124dcc79320c9038e0ec872f01ce26e451d863901c6291447788ed0fd22314339893281c7039c0ec872f147618e44dc83c301c609541424a458f562eb414080e104a928ee0ec872f01ce28ec1e18e81162928ee0ec872f1372039c14289bb81be09524dcc0e703b21cbc14281d90e5e039c27884ed11da0f0c4c3c7ab175a33e2464c5c70b8a3fc2113c821044d22fe253857c8fb333444be808c8f3b100c76b471d917e1fba0fcc1cd040907660ec80fd0fb2039c07480fb01ea07e432c470590a604ba2e8c81310a50dde29085271b01089e3ac8e5e83f304bc0fc84b5010a0ddc54c8b2f16aa3f8c2f4885310aa22943ce87b50f9e41520fcc12f044e07e41bb8a99165e214c42a87cf0ba2050c0bf8c7914e21c1457b88110f3a3062130c00f05c60982382cef517e632da2e8c7cf19a22c6c5ac881086ef28fc638817f0286494c5e5837683f301bc5e58c9f03f22cbc6388377996e3bd45de41f9810e01a4097837704c233f40fc43779aae04ba130c4031c8e3cbc2218ccf097e0d4a113c12f06ee142c2e88403044e09846bf45d18966366c0438a6f14e2280c63c8c53067a36148fa885310aa1edc0a1848a84c3142c16281f90966366c0438ee483f32e5c0fc42278a1614bc4ae8a7118a6214c42a937110361ff45ea8bcb028601bc64241f988060b8c17082e517f621042d1800f06fe09841fc8b15199e0d0c1a2867f0d4607e411345a397f6210418b8403226e321c1be87970886223c25f8fde84c30b845fd82e510820c5c171826101ba072438e863886ef142c0a4852b182a3214538806f18a62f2c42988550ffa3f62130c2e105ca2fec201884106fe0fe41a18345045507663ec80fd01f6039c01c8b071d364d6c0ec84c7082e4d9460590d106a507663ec91d1127603d4074837711021d5c0e881d91796050c035826113be0a8414d853b04b24e0c4dc85d1149d09862e886b683b30ddc3ec91d112761d5c44080fd01ce03ec01c81d913be278c71c8b7f114612bc9b99257206507661bb81d10fb2474449d875701fa039c07d803903b20984133829b053a05d429a925726e6219470d41d986ee07443ec91d112761d5c33d80fd025e039c07d803903b2232412c823126e608244dd89c1185e2d4c854902086ef1f648e8893b01fa04bc07380fb00723a6c58381d901ea03a41bb86790e2e218c0cd870513de261c0e681cf0b4642a447088e5115a1ff49b98a3305b626245a590208b47066c5b98b7113b2358c5268271046232449c1937308b61e942d1498783361c5c4c3806b14762dcc4ec8d631b76082251dc863025e238447288ad0ffa4dcc2d18a450411261e0cd8717040e26ec5df827104624dcc7104705882e2f2c01e8ed686ef33543ec91d1127603d407483770ea208cc3828bcb0286073414d470581ce03f407d87d90072474449d8377115608cc3a8870519aa076407a80e91192073c0a5829f0a6a495c6f8886513ae2dc447048c98fb2474449d81d9053a0a6c29a925702ea4dcc0cc8e1e86ef1c1466a87d923a224ec74d80e701fa03ec01c8b0703b204bc07a80e916762b1c54b9253193e01ac9c0837716e627646b18271040a08c49b94377952e327c5638a0f13de2cec854837714764dcc10289c11192))) (q (q (ReplayFast.packedGroup 6 0x2f229c8c08527051fd65798a3f02fa050c09e8987030201dc4b18aed18a6215440287f510021e3c205885310363f025f3cbe707614e3e38586ff27154e363c7911d9106346a773c37b14221e3a727c009001a04c24c3ce4f130e12e47278149130e3b9c76d8df3165a214c5d0911ca31b131c37c870b0e1224d42c4851d0aa206dc41d82831a5e08b48c685b6a7172b1c42a880127133f644294ee782fa31e45768fbd127624d420b84c70b0a15445dc8f57025a4d1a727ce4f098e102c2c284c7081615342318ec09c9f131c7738f631a5e0dfc2058e4f1d814e1e0ce89429dcf3b9c0ce8f789dcf102c2638ee7270b15542c24ee78816131c2c2840b098e15347609385100a3c6c4a0874b1dce118e7b28462a70b3b042a6840b098e3d9423180692705118e1ae8463206d4e0e9b08180a703102c2c253639f4a4d8a9b8c14b26cb291467e52f184aa09fa974c405098e4d942c28ec117163da469752ab880a4aaa971c4050e4a04b4955c2851f4a3b042c2822509da0f028e8c80510a9472e49d92e90455469e36d8f72a337001c5e58a8517aa175443088811135434607c807902f54336410875910fe173c487851d0a7614d47b184970b79432e07f817b1a9e01e4036800717962a1492b898d121e21fc2ea4f738816131c5c593629ec710142c24f539042214274cc7210d01392e6fb88509c1f18ac31686850b492cce645858a94b33a645998759029603fc4a6808702f6265c4ca8a3f15262f6c6878cc31c963d4c5ea8ce114b2353c4078d811e421c4c3808f73158d296607f8e0f016e2ccc4a6814b010e05ec51f899715262f6c66189951a1e3d4c5ea8e4b08261d6452c82c9179617f472a8e5e94b303fc0a5808702f628fc4cb8a9317b6330c2098e5515ea282c6708a5917aa03fc0a5808702f6265468789971526266460b8e5f0bfa0dec5e583a712a611440d285189ea71d6441385fb1cbd330e2ca82cb101a2b3c3178cc307613a665998759029603fc416894d1cf3021c8e54e4b9666052c07f80b700da05ec4ca8e0f129a104c68787590b8e432a70fc30312d9383e0a580ff2335254e164859712a52cce7b1819c93b71a2c2d240b782ee04bc0a4853d1c3e261c04389db1c1e02dc3ac8b329363078c4d889c69c1f18cc4a14ce997ea17aa05bce1f130e021c0bb812f029205fc4ca8d0f18be334c4cc853d0eb220cc70790831cbe195c14f8cdf016e34f42fc85fb0b86137c5fa8379141626c4521843b12ae078c0cf82cd01f2254a599c833010e03fc0bd8db31b62265c4ca8999147e17f42fc85fb0b8e170c2e28a9317b6317c6878bf51c4e34f48888b33101a3d4c5d58acf19871be442f88d911dd2cce5188c170f1e254c0d48d1a930f261c0bb8e78930f1d646618b33219a387c037807b02ee04bc29e8149106602dc5e58987141e278463c8d49144a05f472f83dd01fe17ec2698378816f052405b80ed19d20f72599d0cd198614f40a48b330eb220cc725817d132a334c62f829f130e03241ee4e4b90661d648668e1f198601bc042807b02ee04bc29e814901da03fc4c389e119a631e46a48a2514d63a6432b83df0ae617142379058930f387c037807b193e27244d988330eb202140bb812f0a7a0524707829f130e091433d85f903c6397c23d8e4b1579261e21c84df03c60f742e18987144d2cce70f806f010a01ec0bb812f0a7a052449e8943191e15e407680ff14da29ac64f8c2f19a6317c61990d10eae1d4454b871310c6163447288e10fee23e44568b32a1a3327c4e489b31796283c29e829f054243449ae824508f619ec0f150d1887210dc85350cd9c3e330c037807b0a7a05240ec817d132a334c62f8d0f0eb20a7c150822f179627ec419865707be171423d8312a0cb1c540cd826e8dd31ba45194ff18b2a20343154cc3829214f47f881771c3e05fc4ca8cd3122e1d644198cc3053d3e36169845722593de64a184251f191ba67bc8ac6847708ec37486f31796165c3145055847625ca819c6f5121940be3de85e69fe305dc0978e1f029205fc4ca8d0f18be334c29e87591066383c72f8657053e337c1ef85fd0bf2171c2e284df08f64332661c12f03b205e44ca8d0f0cae170c2e3822f17ea330a7d7cbcb141d3e865fb80150fb13b9638c880f11c5397638c8e5c9daf01dc7644e9b8a1a0ec2740c3011c2a1e3c03c91bb1a35387e7408e1f02ee4bc2740c1771c3e39e63a5853d029220cc7448c61825e039c07f841b0f5a0f043b9835f18c1387e0bb894c9be31be439288030c592d3e114822b037206d434081ed001d2c562638de5045208ac0f68fb2931b22043ab890e9297220c23788a282ef208c29e814902ee2c6a2b6c71722e115ae400884c83eb3ecc8d34177962a07d42b58823029205dc1b0894b0ada214c6688b2f131a28fc0be81d90219252e0fa92bf0cb105de411853d02924af40bb8b150ad6208c29e8149169e010c4ab8007138e26bc4298b2f164628fc6b58c3302fa07644a5931d205d36ee0dc822a82ef2c542b588231be20d9470f8177010612dc70a91211002280c593884c92970a644a582a082ef387c6f8836506c22c54411853d029239e4035804d061636ec66d8d57165e28fc6b5817705320a840ec894a9b774dcc5ea8801109a2cbc51f8d631ad636ec0bb4e799c3e37c41b283611046) (ReplayFast.packedGroup 6 0x4cfc7318b2f14123efc2a985870b1201e424b8ff68b0f154c20584c70b0d4cfe5048a3f00ee05ec0a685530ed612dc19f82c9267d526e4a0854906223c2c38f86830ec21ce466a886f0d4a23ac45e87970f62526c0978413083e2534696814d1066021c0bd8db11b66265c51f85c31526330c6cb549b92822afc66a885f092e1d8467e8b27293338e44524cd59e161c7c66a549790e639ea1e9c85307a60cf2a4ac891184d524e4b082c101b2094aa48c0fb1b5609dca48899715260ec474d82c9222d524607d8e28a91f0a0c41d9464a91b18a41d28626a9170824107804103c952261b0851f07b9501e56392c9168a0b1ca03888aa90f07ac0f38e6103063e9aa42c6f91f09520e3fd85fb0c5925b62e3807512d9520660b947f8eaa51f63a78ac6894f141462242af829a129c703817f08a20abaa3dcc57088551e674c8f0b0f0d51de4198d36a8eb092c0dc8e0904fe51ce0f38eaea8e3333c2214139981a399c1ab837f0c2104d609a800b027146e628591b8a7d320149f44cc39562330a851c417214548e62809238a3231d4c8c854518882514297acc0d10b9395e72b8442a5a7434497a51af89864b4a7c2c935235d247648e8f84a8930024a2449538102254a6f8cdf10e4d2d763d08b5ca5ff4bfc4a14f9f926a3e7a8ffc76323fd51be1da90eaa2cf00348b3546d90aa250a582c4171609515e41294569dcb144c772546b82964cea145c67f051534b607e8d2c9127040c44952998a124a6295bc753256d262e29c898a823f104408f524b8106492a74ac4831d29440e0a69102a00f14bc80354698a12366a775c7491dd5519e0ec8e28906b24c441a53f382224fca272cda109c90386070812ea4bb156492e4fe792762a6a7a6c4051fcd231627888c48f5700dc7a644658f561192a32c4f104a931362828c4ca63f092498f80b4a8c7204c412837f1ab94c8e4ba8a0906724c8c1ec546186be302aa2fc73928bb20946b0545b83d2092405a5459858235741fb81e91bc5515e409882117f63572a2ac5fb0c55514e62580b4a8a3354ca27cde31ab951362968caaa89720849d054498cfe07b40e48e08a88f14ac2bd5445903a214aa21c52b02b60a82a20c8211ca550fe0df822aa87b200c635543b85c2168a712c5851c4a39eaa1cc27704e6032c5fb54378f721ac46ca4dd98ffe37629bcc82326f2449a771d1111dc550d673088e8a72f14340cc82769d370b1c74d465b9a36360433e93970bfe196aa19d3bb263150c64028128a85f33845a18b9ea85b0224842542b803e0ec2a14d1d514dd509e0cd820ea37b1ff48de542590323d52a11c86d05be27c459c542190da3f12a0fc69711dd50763ca8328a10b42143ba541b90c2443ca0cc8df282f1b9c45b5415a0b20f5aa09c1cd0419504637688e2a7af20149eb540f8d5a228aa06cc3f262d31064028509188221327c1c01f1f05502e028804b07bd50262968c14a80f0c0419b50c587be0f7418090c497e72fcc2bc54058d1e09daa01c2330dce09caa00c31512ca1e3a9ffc7111a0d4ff62068356a7f3214c9fc85e2a7f71c4468253f992e22cb2682c777100a341261dcc3b041d4fde6b18b2e986f12dc61b884ca7eb1f7c45b53f3883a0e0c6054c3591c630d448353f185fe38544b188af0cf93bce40c881f1ac925ee4bd89e1053115ae8b78ef30ad531be0e68c6ea38b471444553ef85960ea212dc29d04b608229f6cac716894fae68d8b38969b2d34487520797aa33845638b43240d4fa64268b25165e30bc4ba910f14614f9e5ff9037091e0d4a9f2c807080e04847378192a7c71d2c41093b6a7c310349efcc1d03254f76849876ca7b7055417f92bca7b31f841b1860aa7af1c4463553d58e122a5a9e9c805100604941e04c2990a230a490053d182b619529e7c1b9036e3b34997500585fa0c0480252c990da2b1c59b510d97b64b2282ec02308aa1e9482e4be18e1e44343468be0a21b09dc5df910ca79b1bec2fc862ca79717ec4158654a79312649e3c5250ae54f1613b8273048e316c4e381a714854f0e04293491ded2ebe3878baea7834eec2bd4f999f320fe29dfc8250b861d0432b53bd8a6228ca7f0c2c71fc1127e17e849f18da3ce27f0c4ab1fc2404a771d16d1dc52bee57d8854a77702249dcca6f14e229cc6a08c53188617a442986470ee94ede68287749f1b11247c653b5a7564e9c5cb8681045608a40de81e92562093c22153b395622ab46388b6f0aea127485053b19286131c73d8238a75f258c97053ad81fa05f278bcf1702f94eae9d38dbb972e36ec34053a992822afa8dac50323694e9e0f586d104514e9674c8282a74714b49d0c853187e15ea9cfcb09045542e61158229037642e2835c9fd05820afc0f4906aa73b127487e5367a30203dc64f518182fa060401f91808feb1d2c05b8af315da28fc629926325ee49945ea87f502863d9c0bf851d0a5e01b40359067898e4e023fac7f501ee419a7b3cd6b147e050c0bf804105411fd63fa8f6702fa06044c3803f027a3f4603c8bca9ecf02dc2978f671c6a2ba45798aed152628fc6388c5302fa3bd42bc9263027a13d42808d811a362834929837b002e0eac40093668feb1d2c05b8fd10eea1fd4579852f273731c498b5399833a25329cbc6e50de609ba9cac90710fe22042ea5393828601ac0bc47f58fea)) (q (ReplayFast.packedGroup 6 0x15241d98311127e34442a483b30b0a16bc91a873906220f4c49f812f0e1a300426384971d5e00f40f38f19016a04ec68f8833025e1c34868876d25be2bb45738aeb0a7235246198e391d3a0cc2515cd0f154d1f262fc85fd178d0f4e2a483b3062216142d783d3128a27943e49235122a13cc340837d037205346ab827f05062cbc0738c25147e05ec03494748f9315241d9831107a625142d7871114560afc2a483b30b0a16bc18884c707a625143888a2b12c2085c09d90531daa1f2496d505381fa200c5bb4a2b922a517c82947c9902615242c284c7088225849048219104a05a41be83f9001e0c9c3e485ad0be9203e6218bb887a715241d985af1f86491c4118853165e28fc1e982bf241204ec0be80e707820e0c0b7473183820a121d9c5af0a92107c20b84050766203c15f8961241207ac39888bb117a208c4298b2f147e28ac7578e6123e528ae09d8d5902fa1a0407380fd145616a45d186389ab335646c24731883e101441285af07661524407896124121cc415f813b083e229c2028417099e45fc3fe87f124da2cbc429526d947e25d40bf817d00da01e40748e1512ae0f6c5058378a2ff1c444288b25165e30bc51f8a0911c623740bf817d0a2201b403c80e919a2327c4f38d8105fa128443082df066d1cc62c38eaf04fe1cc48f9458783d63eac2c34fad9d5e0932706ceaf1e59203e39c8405083e0ed64128fcc8767101420f85af0a9213cc1da83830766203c2d7854928be383276ac08718fd203e2d785490df20a14388880f1c1b0afc904816e901f24d441183d38e723f321d9c5af0a9213cc1da83b30df252c414243b38a9216bc279838307660ed420f8589080a517c76a82bf12c24824a5088530276085c109800f07a62cbc01d8a3f275a16b22d7c549087e092c278824f1f5a383440785830b5e107c20294b128be3b549384f519b1a24a46138e090f82225c33f87ab07853b5640988231b1916be21f824b049e3eb440784c71c1a16bc388870f295204ba2d7c24b01f608b41278fad1c1a10fc40784c70b5e52a4289880524da09ca2d7c24b01f610fc1278fad101e38342c184c716221cd4278822d082616bc34081eb1c12065413789d50b6331e473145af825e03ec5888735045a1a0c2d792b1001e382401e81950d3e1a9413788e913aa275c289880518f22ab45b8858d1e2607fc7a8862e8b5f19fc0978009037a16c417987910bba16ba407cb110e6a49cc76a82290d0206f495843ef825e24fc1f74805901e20140974e0d8a92092c27683110b0a131ca59822d1c1a45fca5b851304e62efc99554b79f8624fc92394b5904649c28bfc7110e161bfc7e1893f248e208c6c3885300f22cbc5968a3f188605f48db917e9c1b15242c284c709da13c41258e0d0df21c4438783c1077a23b4095832a9c1b092c12784ed1f5a1cd4a598b11045a1ddc57483c1077a2efc019826f25623832915c12f078248ac1de4fad849613b42a48fad0b0a0c442638087296a1ddc5798a3f29660602a5ac7111f8624fc92388231fd652ce07380fb07813eb612584f10a920f4c2c18fad084a4c1420580fb29661c4438586ff126a208c6c388531f9a01ec5978743147e2a5c8db817ca96703eca55c7771fa739d45794fad8a92092c27883d3010e52ac7d68fd287a7162424b84c7010e52c47b883d301f63efa1e9c0870eee31fc7b88af315da03ec5048c5307a6107aa58c6f90e2223aa7e9c417080a092ca588711126a208c4298feb1f9a2cbc07480f50e8628fc7e991f112c552c60438e58a95f34bc39a92b1295b02c402a82c0a95704bc20f870f01fe3dc27d6cfad295310bc09452738e6a49caa53c4ed049e10fc0738405276a529416092b1005a0f0aa52c05502dd3b5633f81eb1da9528e79b841f1f7e208c3c386f9092e08942bf8853165e2824a4e80e7294203f45ca865903d6021c4b0833f09da46faa50c225049648d2a4ec82310a62c9c71c8b2f147e2c945ed8497029a05ec04386592937200c31685f90bf64082a24d44902dd525e9d88b9712821e1c60393a700d24d960a69364a87f1b5c38f8786a7632504785871f2936089499fc8ef292e1622981d303128204a4217858ea6072084402885107f70fec59742398fa2220426c890711520dea017d3b1129a4cfc4b080b51e162e5c3bc80a7005e131c11c402f80aa368409d812f00d2075c058816f005e06f40bd84130d4e0a044cb90b110be30bc38c880f26054cfe9d88943267d4ec6034943f12761dfc9d882bea87f01a499f8961016a1d849d8c13b26c94cfe10b85889f5f3ebc1bd4239928608e2982c4170b094b563408b97287d469e221824f1a5e4ed22c3c1e721ed0ad632c84c7045207a4a5082b5045638940f393a70b0e07dc3c38943127620847f78b25177e2a4c5ed8c2f0d02203c0ca8683037e06e40de84430a261c640078ae304ea408c317858d260a4c320fbc80f03ce3c2c3b082a9056606fc0dc86a3037a4ec428981350e32003c4108851164a2a4c5ed81f725aa18b215ac9410f0e0ad42c445879c4a203c8d38587129a209499f8850a34f38944078943127620847f78b25165e2a4c5ed8a3f293a005c012817b0c5e053438c91a6a943131c11593a7293f1a7c3404a7d94fa091a712c4c7082e3892a4ec4c7274e20141d885131b754cfe07c8b2f147e) (ReplayFast.packedGroup 6 0x1d1c3b68ae915ce2bac617921f17b638e48cb912b1632229474e887f1106365c0568d1b1b9a29449708cbf04be4f3208fc11f104a0cbc2a48853164e2cb471c8c4324aa24d445d8589092e228c452887d10be309c474873903810e366218d8286e322d4483432f823e152417b84cf065e04ec6258011104a0e342c28311092e131c4a28d57165e2c9c4ba8e3906e20f741ed84750a86297c74e8a2c86e3355c5968c43164e38e45978a09164a30bc008871106be4f4c2d7811d18160b1419b82ff05fa181c2888eab17960dc45f58f588c0f2394471886510c21f7c7ac45af904a1c4428993e911ca238c3b688a30dda1d0423c8dcc871b20943888423083a3fbc2898805164a2cbc5968a93185e25d4621901d221e238c80d876d0e8e1bb43a093f1158e0f6c5b18365116d0cbe388811f0a92355c5968c43065e13b492f82be865f1c442a482f7071a10744028513023e108c6ab8b25185e238c45388e510ca406c8878b2d18862cbc4ba8a0915262efc59384cf09e63554610832f0b1225143b687390dda0b040f592b10d0206f41158695072e0d947ac88b716be290c57a843b11121aac40f8ad4872f0eb41d480e71ee90cbe17b85491aaa3084279841d023e407471c8d410846133c24b8583243a0e5c1d683a9020e0cbc32e882521b644ac1ec847922210e5e80e921d045a0d947ac8337072e0b241c18275008201d40ca91171622262c70482a912510e36388811f0a920bdc26785850622125c26389451aae2c945978b2d177e2a4c5ed8c2f1412310c1c693d30c0e144c887901d0b5e2394471901b243a0d9443288a700d23d642798193066e08b40738275070638ac01e89a102262d5c9e688b68c0f0f043888f4703ce497c16045af8a2640741d6921d01ce01a40c9438d86be13b405a838d03ce064c7a380e70a2620141d6411f8a920bdc0b38411023e161418884c7128a49746108ce701ce16bc1af837d0a26201496583ac8b5f15242208fb907ee24646f181e705810e3604d821728a50e0e1d88e9b04ea0b2465042f785ee0e3407d8383025e4f5c09483d3829a20946fd438d87a60e0c09782f70b5e15241c683b3128a161c05a812f0b123cdc217816b24ea267413f43b393ca3eac1d98680871b15242c380b50276258439c812f099e04a4a54872f11e220942c28fc305060a1424b8cfd022e26748648b25165e2c8c01e8a93147e25d46878c3302f634f432b8655010e0e3427988a7120e4e5443f8a85145a001c16383630c0e0eac4008aca871b13bc1c643d3870616bc2a484c707a6161c4b080b50b7e06e4398872f050a308c272438d871a1e4c831473187a616bc26383830b0e152405a85bf037225843988c2304511cc626385891a5e036c2798ed5122916fe13f8da117fd0f4e17b80fb098e0f4c63c917b15da2afc6c18934870716bc2a4873112c207ac15f838305ee16fc263858508162bbc99445bf8b5e1524398920912c20afc1c182f70b7e06d4109800f0b0a16240b4842f10b516fe2d785490e6225840f58383050633bc1c185af04fe0bdc2a48731057e48248d1813b0b7e201427284970f522f8407f87470e1a20143b68ae915d62f6c71c9483279a40823d4c0ff16ed1cc62df838305ee16bc2a487391a221cc47d98283184a1a0434d8d1f17662bbc05a81e70f5228ac26347a98b1235b448a87a894570534386880501fe3bec034806d00f2021c11584970bea17042ee87b1145617ec2fe8bcb243e2f52515c62d1456194277dc14d0e1a03fc77d517fa36e3602857c2fd110614e4909482f94fe3d6467085a510fe20bc3178aaf0f7d3e2e7ac833c9dab131c2c28589128a109268fc3830b5e152417b85bf0e623ecc141873917664a245f0c413215d1ea606a84f28e6334440f586b9118e02d41418aef24ea13922dfc38305ee03fc2d7854917be1ce43989315216224fc2098589029a3b540dc81b5043e086c5f082850df2398435489e50d82347c0bd806d010e17d42df87990f52239c4538f8b15ce1db27c5c8331a1e30cc9e58657120e21fc6b447318a9216bc17b838302521cc476ac27f050639840f58aef01691cc64038bdf0e7206e44128851165a310c3988be195de4abc05a4bdf857e25840f58e6105060a140da80d102650ece0dc828287070bdc07f870f07660e0ca55812887df229c772438385ee03fc2d78549070645ec1e9ce63098e15249c043b38e1e0bdc07f854907a60ecc2d790b10a92104c00580091cc605bc63c82bf15da497a1e9c70f05ee03fc2d78549099e2f7c858893f084a104c2c4849707de0f4c40687fb17c204ec0be87471a3d2f8638782bf016a1ce40e581e70ee63bfc0078af315d601b403c80b91412262c70a9111066d0fbe5ef88bb07dd0f4e2a48bdf05ee04d438780ff0b5e2f840be813b07a613bc1f74be18e1e3c025efc54907670ecc26384250b090f4e15f80b50e72079c3b9800f15d203945ed8f8a87670bdc2d7854907070e0c8bd851301fe20141d882cb05920eb4387818102fa01b4043813b018a0afc4b1873915061dd45f085a517bd0e0e4078a1a85ef16bc2a483b30b0a0c4426383d3025e24fc600870d1daa03f48bf82f707060f0217bce4f05ed45fe09780fd001648ac1c1c37d0e8e347c73142f7887e003c1c184f3077a0bdc78cc79311813b562d783d3025e)))) (q (q (q (ReplayFast.packedGroup 6 0x5342a48589098e072419741bd8062047c01d87390a9216242638497006a1024017832f0396079c10b821305520fbc0a681bd083e072667e8b2f147e3c5426380fd0e3252720dec833029a152426780fb0a26201417981c90e3218b4a4185fd037a0d7c1d68a13142e286462f8a0313162dbc1ed858d1d0106f621f84f31e3206f21f7c031023e00ec39c85490b12131c24b8409006a0cbc2678fbf082603ec2898805104233f45928b2f16462a4c6178a3f141230cc1d6884506be021c27983ef0cb100ee2a48589098e102401a8031005e0cbc08f84cf05820afc30381cb03d6085c10c8213045a093c37c8b9529464ac434080fd026a144c40280110d061a6c01d82c50762285c50d8a931432275c5928b6f04ea23944329117131621542094409805e047c2a4876112760b0415f84f1125100d608f8fe70a9200d418842f3906605340978659010e39e48578f34837b201438c81bc839303ec5588aab147e28744c5817b076240740369110837b04d407d862d0c5e17dc2c880e505e6003a01ac54920ea06f401a811f128600c4017832f0a9233f45978a09039203f42c28497081219622a1c37d28a1102607d80e7010e438a0e4ccfd164e38e45978a3f164a2f6c0f3843f0efe0afc27693b528b2125c0a6885a837b047c0178549037900d608f802f0a9200d40dec77f058100d62a482170b0900c608f80310efe00d408f8031172e1d84017832f0a9206f405a822d049e308479b8e09083a06542898805192e19845928719020e2efc13a41bd8a920c4401881cb006a047c3b0832f0852107440285130822108c64b8b23164e262c41086670cc24adc9594035823e00c47858683172e1d8419784cf12824ea49458cd51e6e125c263883310be1a94333841d085206443308107100e21447048b2516462c9c0e58a9317b64adc71c898b1d36227468d887f0cfa1c0c5d54031805e047c2a482c103d61a040188941287d00c62a4802f057e047c1278c21172e0efc16081eb0cc21a040f3800f037a0cbc0188f370f0e1074208869b031e144c01d82c522ad00c62a4802f057e047c21f824f18424ed45cb83bf065e0ab42638497058207ac330868103ce003c0de8683039624ec2c188212542064c3c18fc90a26199c42980350d4e15ac5928b23164e217c61792b71c7237aa017c32f023e04ec017824f09da0a945cb81c902ce312c61085af1cfe382434087ab098e00c435483bf104a102431b89410b06150c605463783163cda2a1c513100a0ab470944099276062c54d42ad8e3219820e4c11f005e2e5c15282ad049e04ec19785490392250c49d8941104218dc24b8543098e03ec40284091099150e0e48549065e00bc12782ad054a047c5cb86370b06125c4a1893b128213b409d8543078233f40738409964a2cbc2048b26825704ac01b8c0a8c6f39fca5782288a87131c98241c9823e00bc5cb82ad049e04ec197843f0f0e07242a18fbf0c6e1cc460394a5289118de08f85431f7e15240178589098e2e5c156878709da093c278832f08821c8c31b94a529463d422a1c5490b12131c0e4811f1e6e04ec19780fb2952150c402865910aa021c52241c9805e0ab408f8b970f0e3cdc152824f065e10fc20994a502de3824004869f0391150e79b85490b12131c09d8731295110265ed8a3f1c72216a017c11f0a92150c7858b97056616bc34a8589098e1024704802f00aa0cbc08f80fb01fa3efc32c81d702dd102608f85430ec23c2c5cb82b30b5e152434a8589098e4ec424b8f370d061ce409d832f037a1a8c34f88c1001e00f40b58833081233f45928b2f16462c9c5ed8a3f1a1e38e432a885b0bee039c07e8638881304bc4a6841f01fa021c8648db3081236c2460c0d101ba036c0b484f31066229c4608793152a18e41e1871901fa144c402842f1dca30d44a68b6f10fe22045568baa8d2b047c3bf85428b5f057c6258c21037a38222a1c13b065e047c2a484cf12c2072c2a185af0c0e250c49d894110421a540b3815f1896308400889150db608642c28423083a355c2898805164a2c9c5498d411c72262c80e90db1d3a3b8a48ac22b092e131c42986670cc22c8c59392b70e32200c6878e391316384c8cb8eab1a562b1a34ac11f0a9225842d78607128624ec41089410a86482409d832f0d2a161424b84c710a62c945978b2717b628fc5048e3910b6039c07d80fd0cb2021c19f82c51816342c06d816e90b705ec04386590e32526a34ac11f0a920cbc2c18695045600bc07d80fd260a101432c87a983ae529234ac11f172d181e2c482190f0d16be2a1854912c207ac904813b065e047c2678c07172a1a5407e86070b5e162424b84c70e62253420f8413010e05bc0bd80b91332280c90e4731a0a60cba2d7cb95180e04ec4a1893b0b5e200c41080691499181e08f85490c0d1a5608f85490316181e3c183108b5f160c3c0822a8a8715244b081eb293e047c2a489610426162449d8943042a13949d48585042207ac904818b0a8606f4351800f01ba036c27988c10f2a177431c86710be9150e2a492af12c10cbe08f854904960bdc12b82bf03d63a649d282850426085427242f79e161d7c0dc93a4823f152417b811f04960704a2981e7290e060c68885868383046c796411f85ee1524267811f025e10a438790b10b0a0c4424b84c71272) (ReplayFast.packedGroup 6 0x3e9a220c54f005e08940c88584870719842a7802f044a0e0c2c3844117fe08a40dc81b518961a0499791830ec5110604d846918410e0e1c1854f08810e0e01887110a9e181c211841d08222014289882510962c945938b2d177e2a4c6178d4118864074471901b031619743b690db0e721bb43a082bf152e08b464f81010705153e01886070aae154c411854f083a06447f78b2d188615ac330874724021a8a2b5c54f083a154c3038557104600c47f78b2318662c946178a93100a0644211851d0b921a8c0838513204615ac3fc901b1ba634da351ce7b005e08940e145c98a9e10742a986070aae208c0188fef164630cc5978975164a30bc5ed8b270846063c0c88e7b0a3a00bc1128667274e420c2e48e991f49172640281070e3217245d2931d1315153e01782251cf6153c39486a28a9f39ec22285530c0e155c411851d006201a460e8853165e2c8c5968a091866310c4c2854f0cc21d1c69b902d11021a9a2a7c607183a01a42a98557104600c40548853165e28244c28b25185e2c9c0c68e7b0e52153c2e48f370f063e922a7cc1d0aa6181c2ab88230a3a00c40548853165e25d43949083100601a45048985164a30bc5ed8c2101720634047854f005e08942c7878326463eb415683011e424284081873197963aaa394c5570062181c4a28f368d4f346c9ee46a3a74e4b522e4c513100a1c6472e8def10fe0c042e48ad48c0f1a8c2ab85530c0e00bc112894325751a8e01782250852161234acc1d06ba2ffc11486378d321eaa303c031025e1c340178225085219a43a388330eda2bb45738aeb1abe30cc71c90c11a6e24344408883115622a42c28e7b088a42fc81045bf818e2f422d7c7dd116911a6124945287df07ac0f483ef0885110601790b48077343c32a4031806200ec49f8129037e24d2204c03322610fbe588939e837b0aac0de432f8cea1cba179c16f294a16dc5ff8229088606e45878fde842f36641148e7f037206dc007868108864984732403b805e089401d858883771c3c4038d06807739ec0178225037606dc10b8d9900762c4210bc1eb265900ee0178225006239ec79b81bb038601a42a985570a3a00ec10b86f91cc21cbc35482f31046214c5978b27165a28fc4ba8d41188617ac2f4876d0b2e164ca05873d152e2fd48db92c085e71cbc2ab80690aa6107c37c82f315e64622179c0ff056b28fc0e44029805204ca10bc031005e089479b8e7b0376070c0db803b19f220e40148d2f042e04bc099841e842f52a433a812c839305340bd41c3836e16dc11581eb054e2c4491782828377154c2ab8f37007600c40dd8b110386021c03d8fbb084a03ec4118fcd10a61cf43a18b2f165a28fc621817d0eee46dc96641c38ed2155c2a981bf904649520ddcf370076154c73d8557005e08940dd8681037e21cc99f8729045611a407e8069005a0d3c0e19365083d070e2a7855705ea1e4c72b41bb80623cdc01d85531cf6155c017822503d63664114846700d223bc37c811f8e8e0534690403b805e08942c4841d084600bc11285571cf600ec0df8873267e11a4349822b01360bd43c98da8807700ec0178225038610a42ab80310df252d2058c85323162cb201dc1911cf600bc112868111de07ac2338bfe806300c44a08f36806300bc1128031007606449d38680807725040178225007500c64a0802f044a00c4785803b8e3e4cfa018c941005e08940188fbb0b1239ec01d80e701fe00d43918fa480772e5c018803b128200bc11285891cf611144b7840b084a155c411851d1f761e1c37c87270e46301c40386a9274e01a44278b25165e2c8c5498bdb147e30cc781862d0c5e05ec2c98597236e360454b88830dd61bc4485403b8db6254415a4031928200bc11292cf0062250401782250b1239ec2a9803b0556047ca4b81c908ce06ec10b93a700aa02c44a64217980e23ba0e4cd9917fe1ea436d41bd836e16fa08fc0e7006a3a82018c941005e08940188e7b0aa600ec15d811f292e039c01a87271f49047ea1f8681274e30c44a681d704a606da01dc941287e4aba01ac0e701f603f401c4031a3f600be2a4811f005e00c401a89412752131c9d885b5058100d608f803b0efe00c419784cf023e00d401d89430b0606f420481c9080a208c0a68cfd164a2f6c6178b2f147e25d469e8217005e1524a5382be842f05ec036808700f219640fbc719100618b42fe8c9f179636047558f44839307240de8031065e03ec01a8409023e00ec4a18583087e4ed403493028393047c01d802f0a921dfc15f41bd806a00ec2c1811f12861024018802f065e1524220843f260a102c8d380fb0a26201441182bf016a053439c8b970ef651b45928b2f16462a4c6178a3f1a1e40741d887f9204605ec32b865500d2005c022822b03ee3f9201dc409006a00c4017832f023e15242678589092e131c01d8739172e06f405a822d03923efc20980fb0a26208467e8b25165e2c8c5df8a3f141230cc4228069010e382432c81950e3209d20e4c549005e06f405a822d0062047c01d8f0b0d061ce42c484c7092e00d4204832f099e053441981c9025e107c07e87190a26085c5b98a3f13b228744ba90d104ea353c69e9116842f2014289871901fa20cc0a68ee5221e23944548ab910ca14e46c091d31cba39e42e790c9105d072608f84090062)) (q (ReplayFast.packedGroup 6 0x70c01881bd005e08945cb93d726090ad6a0d82dc856301ec01285ea842b070c01881bd0aae154c4118215100a21445968c4317722e5a10ac557038600c41588fba84231ed46a841d781d243ea0dec1c3006200bc11281bd03ae08444a2858884232e5c10841d784222c440de802f044a00c402381c303ae084415a82f303d208545cb844303ce07ac95386dd1f4e20e434b840902650bce07f8805172e1c345888855164a2cbc5968bdb147e310c316862f07721db42c987390dd6198c47f42b5837a011c10881c303ae00c4402802f044a161c5cb82b510aa2cb462185850b120bcc1f3c6fd216d0bce5cb880510aa2cbc51f83b9164a30bc33a86830e12218c34088dd13ca1d8c35e88a704920b0449782f307cd19d65888855164e38e46a08b2f147e2c9454986630bd619d417a85e88ceb004401280f7075605ec1af813b016a0b0412486b91232003c340814d1c661a6402c8bfe8cc72c44034807b00de2ffc4b186991f1e19f21dccb11017203ac0a0817b00d2021c6b88bff088606d434c800f07721a0215ec025057911a6342840190c623921a7c6fd28221db217ad34b235a1ac453c908711350bb644091d2857b03dc1d842b5837a08440e18031005e08941588588837b075c0e18047005e08942ab8e7b0aa606dc0de82b50b0e16dc3318d2f085e3cda15ac211172e00c40eb88050386155c2a9882310a22cb462182b38e1a46220dec2110062075c40281c30aae154c4118851165a310c01782251cf606f40db824910761be461282bb03d646249d24211808e070c0eb8031100a00bc11286a700d208442ab8e7b0aa6208c0db8d990b0e03fc4288217856a2cba108c02f044a1a9c0eb81c3008e085c0f581e903ce161c10884430b0a162434082bd0016092441d82a704fe1a7415980d522620d3c21782f50f261e4419384011086246215ec1d7008e00a40078fa7005a19d2153c24904fe034415f4217805e08943538d991cfe06dc2218217001e516c06882a6842f1a9c0068216854f00bc1128585036e110c0dc81d70386011c7d3800f04f6516c3408169190210bc1a48fb080ab3664160896109ca015413d8fa683af011c0178225054e161420b81d7172e1a9c17683e31b3239fc0dc8f0b295a0af21f1c1eb03ce11a20ebc02f044a0a9c2c481c3006225140eb82ed07c63e9c349800f049227946888faa8d2700bc11282a705da3e9c3538e7f005a07ac0f48681088619d634e913087c71a9c00681e7042f015410b42ed822a3abc2728d6d03ce09e405a41d7838600bc11282a70b1200c44a281d7088607a4176812d1d5e39f440183b910aa1a04596869918862ffc3b68da10e721bb2176c2a7038600bc1128589006225140eb844316220bb41dc922f13861a021dcc8911fbe475a176c2a7005e08940eb844303d23d8c0238fa7184a1bb44b0824905e5075e58882a7038600bc1128589006225141dc86ed036e161420b80470cea16dc6d0805503ae33e4007869305da44c443a879307c519d60f581e7245e19d2376c2c1265e079c34986759d5e3e9a1dcc02f044a0a9c2c28763184a1a047d28697077244c2153c02f044a39ec0db82a71b322e5c0e185530aae208c0238e7b036e0a9c01782251b32214c5968c43162219d40968fa50df24622331c02f044a36640e18031056325145cb41c3825e00c401782250386107c2c78943008e0ac407e85850aa604bc2b5cfd31ead0ac60e1841f025e00bc11285851cf606dc153858f1b3216dc4a1803116224a9c72d80470aa601a4600870d01ce3bf2153c1e7054e48520dec2b10379070e01782250386154c2098584838700bc11281c30aae24e42c441c38ad63de4023812f01fe00c4402870d0386144c8bd8f1302fa05143038ae91ead181e5df8bdb185e09dc317901b11ca116433141c3825e00c42b5860703860874697895104924a9c14141c38ad610940178225038616dc79941c3884a00bc11281e90886070c2c24607808e04bc01880ff0e1a00bc11286a700d23bf21f7c3ef045117260be81ff236d15ae0188047025e15ac30385c88d4f08ac11481b70d4707a4221460781fe053441987470eda2ba45798aed15ce2a4c51f89751a9230cc6a7817b21a234f403683308b93011c097803101fe20142b59293029a20cc4a6808702f6265c4ca8a9317b6317c6878d4f0c5e18b46ed8d3d0b2617e46d78a330ea62b1a2b5c56b008e04bc07f80310df21c34380871312861e1c4a6814d10661ce4043817b1b6636c44cb8a3f0bf62a4c661904c8ad704bc018856b0e1a2e5a2b5c04700622e5c0978b1101fe201494980871992165c2b58997140205ec4c291bb22fd15ae07f8805010e33242cb859525262a4c5ed8d4f0c5a15ac3038af30eda1cf42e44607947e28240bd898522fd17262c980870e8648c45fa8a33028a2614861817a8ad703fc09f83630c0205ec7ac899518f2317c57683d707b624143b64383a67218ba023c0470c0e0e0c018870d2879153e32485e888832ffc0dc81b50d02312c3b1932e808f153c01782250b0a110430380310706200c017822508461074208856b1276325c4118b25165e2c8c5938bbf152630bc4ba8c3327561c640838513203a3c0c80d8e9b0762408c16485c9131614e469e931d008e2f1a2e4cc5b222e09d22b5c02f044a153c2c444699d32) (ReplayFast.packedGroup 6 0x317c669814b008e19642c4851d0aaa1544222894d104a363c84183df0ffe1fcc18082fd1eb21e3c75187552399085610a80470db6069449d8fc30e4e09ba10ac047034a1b6c4a6802f029624ec32c880310aa2cbc5918b27147e25d46878e3902fe05f4868806900da03fc076800712ae472c7df8a851416125c1128825099e08543c685fb2796194c3aa85d4842b0de41ed8beb1c290696023802f016e4e640d28941029620843ac8cfd164a2cbc5918b27152628fc6878c331c7205fc0be822728d601e403680c1000e2a149ca88a90de2466c7f290cb219906960238659005e011c05b939902963efc07f8d66808f00bc02380b7034a4e1c1c141a5805e052c0d2802f008e02dc0438d85133237cc5018b2d042a039c14592e30e4a3e947608f53100a0e8c4a092d7067d0a2e0178d85008e02dc9b082179006201c4a08fbe842b00bc023808726e106960178047016e021c0ec81a512823c6c9b884128387201c9c141a5805e07640238087038606049c18feb132e26643fe87f110362efc5018e3919c21e3c10a8381042e069413b8273028604f411889630042068c19c833f08de360210bc71711aa374c44d421589fe144446b8d810942441a0d2c08703b24e0c3f887fd1fd6206c6708181132e30bc5df838104ee09cc118822f042a069429d911e842b1d5c47c9112834b021c0ec93830ffa1fc47f5881b14ee279c3c78181132a30cc6698805054208540d281a322490856043934d009a258a0e1c02f03b2011c05b812f270e1c647df851314b2052c3ac82310a6a273a023c087005e0a2c05c839503b20854023812f18021c642898181100a265c4ca8bbf15262f6c6d5838104ee353c31781c300461a3465081db222e050c2e58e1e808f021c017839503b206046f98b2d133235044cb8a93177e085449d80471f7e144c40283b1075a45bc1648216842b08541cac93b072a00ba11cc72704710a2e49d802f05160e561ca872707df23ac7c288ef291e119c2a84395805e052c49d83951b0a37cc5968d5723a23efa1cac02f0296021c0978c0101fe06044028997132a266451f8a9317b6280c6618d4f07063c141f78601072a0d947ac83388c0320147828d4f18be0eac376830105fa0bfc7ac8f21222220ac30088d315b11bb69b483d687df03fc043802f0302265c54988051e0a353c4cc8a03132a317c0a583b105921fe47898f5922420fbc28e8a31106219943c7847112da258a1f7d2d722410e0e2098f1a851700bc0a5893b010e07640bc8997133237cc5df8a931a822cb40238fbf0aaa0854402851307620eb416482cb06be085c41e84131aba44dc0b642178a260e044029335109e207453b8af514f2282c10b8dab22d20dea10bc7190e2e41342d385e6842b2e5c0238fc3082624ec10b875d0429085e3c386710e4508560238555180e3e12023c93b008e085410b426f8f0e1d743408f85005e15442bf828a847324ec10bc8eb1f0a248c7184215805e052c04381d902f237cc596893b1aae00bc0a5808703b205e44cb8bdb15262efc51f8995025e300438c8cc3100a144c6d594831a9e18bc789838104ee3d642cb85931942070c0ed896c808f2e5c37c802f0296021c0ec81791332280c4ca8c5f132e2f6c5498bbf147e24ec0238fc3180e1c8c33888591802330c6d59483037a14742a88445130a346c6c0878f106243120dec75d1276476448e892c808f1be4017814b010e07640bc8df3165a265c5ed8bbf037a011c29b8d57025e300440285130c5e164ca484047805e052c04381d902f237cc596899519a6265c5ed8a93177e011c14f826f0eaa1d3c6ab81c2808f00bc0a5808703b205e46f98b2d1332280c118822f008e125c6ab921d1801070e0978c01100a353c1c141bd805e052c04381d902f237cc596854b0aa208941458d570e6e04ba018c80310a900be017822507de00c42ab804792761622018c3ef042a00bc112803100d21b72018c1c3008e08e44118217006205346ac4031808e08e40a683ef0386011c11c8823006206f432c80fd148a394a11cc3ef042a00bc11285530dba01a411c8f628dbb08a49d381e925aa110a11cc047037a03ec01888050dba2cbc51f817b042e011c0de80fb0062201428986dd164a2a4c1d882c9075a031411c46dd90aa070a11cc1c3008e06f407d80310a26201410b8b2516462a4c6178c3322de408c80d8805075a20840a38963179619f4507875304711a8e11490b90d4519d613784ff048d0fbe0de804700621c4410b8215005e08943bb8af3147e19d40c08069010e0fba33ac0310386011c10b81bd0e221ddc5768c5323ea03a407a86750dba3f645e5806d028a31fa36ec047037a03ec33a86dd0aae00bc1128f628dbb070c017822510461a4e2a98f628ceb06f401892db0385085e023869312a201a40e181bd0062084410b80e70cea1b74331d3471cf5085e0e186630cea105c7f388230d2601a4023821710a51b7633a802f044a4c12349ce250ceb085401782250cea08a411581eb03d22c242214675808e06f40e1803100d203ec4028663042e2152331c02f044a161e2a99380842b0854588440992c64d1210ac1c3042a00c402381bd010e2e5c108c711177231ac7b88af315da1ff43f880e901ea28fc6298d5f1a62214c10885e887731aac54b42f382d20dfc1fb4215842a))) (q (q (ReplayFast.packedGroup 6 0x14ec0ab81f688b7011c945430d8ed6011c60e84c703de201441089450f0a199c3308f730452041c38c85130396212c5928b2317b630bc95b8bab174a37bc2e2887f061a2b4a11cc5951015086e4018823109a2cbc4ba8b2507ba0f7c69e824d05fe3d648b6859f101506a61b1911127b23f9454f843b1486143c25681a908b507be017804703de08e425e821b083a10a40ad8759104614f49ed8853257a2cbc591830112ea343c61983dd049a34cc32a898d121a0d8c37888b516be255c57a8a4310ce1684590421b8472086c0f7802f0b1e4e1c95f8940897b12f40238423043625042c744bd83de00bc11c92bf033908e6023928b128200bc28c93868437011c11284c7097a086c04d8c21011e08e4208854717e20e1ca2783f68473011c10d8c210172131c0348225099e125c0f782391046214c5978a09243a0cfc16293f28437011c01784a10436089426781ef005e15fc4a08fbf0eb2208429e815b19fa2cbc59189751a1e30cc1ee8655121a1f7c06686f10b5e0de42c0ca1116c915fe01785198a9a07ba10dc1ef005e086c11c85190a9b1d2c92d4519847200bc02381ef092e250494587591042355c29e8b23164e30cc71c890d114e44244744239805e011c250421b8436011c0178239094306741df42398df2089426784c703de00bc02382391282301c391928b0d52041c403853d104621345928b2f16462a4c5ed89751a1e3a6c0ad933b2106119c3ac937888cf21fc4418a3315162eac2ea42398e9620846b0421b83de00bc10d8727033a1d2c944802f008e086c393819d03de10740908193027608e40e083c117e20d7c29e882319ee33f211cc047083a00bc52783c0843700bc11c9387043607bc112882109e2125c4298b271c7244244764239844a086c27888ea8437089410d858109d623aa10dc047050a048c94b92f9043608e40c783108473089427788bd114e07bc0178047270e25042c188070e96208442a8b231866243429e8bf11fb9086e0238225050a048c0739297099e131c24b81ef005e23ac279938706be201c42a8b25164e2a4c71c83ab075a0b1c28c8a571eee10ea0f7c0471f8610a411c84a108ce104420e893503de3984396872f173221545938e390a9a06dc0da827b0aa2162424b8225043622ec27991d90fce404461386c1078e19b43c88ea48a9b011c7e184290846128420e81ef173221545978a0908ce10442a68e091b3201a46108497044a02e4267921c8a9b12840f78e61126a1b14365854d171a309a2a6c4a1008e07bc73081ed03063f0c2a88191235d07be25081ee847308e4250c0471f86153423384290846104420e8935094250fc3c386810cc2199c37c86a9020e201c6c78b25164e2f6c6a090db174915360238429005e4d0c20844a1808e3f0c214802f08224d0c39c80471f8610a40178423082210743ae815b104a19843338681020e201c341884f164a2cbc5918a9317b6343c32a93cb0cae17e42fe85c30b8e17148268bf5174a1f2458b916f010209a40134467808e3f0c214802f08224d0c5cb426f9cc223aa126c36510320f720dec17d030201e49294047805e06f4a33802f008e31ec0238c7915da1ddc126826f0aaa5212217c143027a2f2a137c02f008e06740de81d9130e09bc5768c5315e628fc0c0807902fa050c09e896326aa214a137c047177206f2126c02f008e06f4126819d03b23b6c6f98b2d18f22bb44cc8e39016e2ee43bb86f90dfe1c2c94888ef158e217c5a28d28849b02dc0ec89350e2226920dec047005e09bc0de824d042a3efc1128935085e039c7b5812c885f0df4774424d805e011c0ce824d07df21545968c4317910936126802f008e06740de826f100604b421783ef179110be2638417268e15442c243ef95e628fc1a692b91db62bac71c8aed18a635ac40187f10ffa052403688531a1a207c05e874919c20a7c9ac85311d3a3602126c02f008e06740de826f1f86105c1268af315da28fc6298edb069a215442980e101da1ffc910424d808e09bc3bb86f903df24d41f7802e837b00bc023819d037a09bc1ca81ef15f620147e18f85085e15520f7c02f0e92011a0dec02f008e0674137898701ce03ac07b81bd03de2c441ca824d18d62bec42a873f0e8a2cbc5938a3f1ad6350469889630cfa4a142f58175231906f6017898701ce011c0ce826f072a09340a581bc849b20147cf41ef805e261c07384c7008e06741158b15045206e434081ef049a0e5637c8b9918d509be023802f033a09bc1c1c7f51c6909be137802f016e011c0ce8f63080a08941be832f176e2cb2197c85310260f0489b8eae84df00bc05b8047033a3b042a384c3065e1fd47df840504dd0cbe0238e35005d0a2e7d2883b1ad909be4a281b7016e3aa412a9273065e0a0a10bca430e3508562aa8f62837b01a49b641a59a12036c1fc4047805e011c263898701ce07640d280b712763ef407f872525a106960178047130e076407384c708161dac0d2878126c506960178047130e07640738f731a5e06942a6824d0e4a03fc97441a5a0ce011e0238659005e052c10a81a520a64e620d2c215034a011c49d8659005e3f0ca338df3165a09bc112857f098622ec4a6828b180e1c7c3bc81bd184e204c3e0884f042e239c1e3879310f50a2e49d88ea84df00bc0d2893b042a519c6f98b2d132a) (ReplayFast.packedGroup 6 0x38e4621889b114a1db423980ef0e1237742f485c326ed0bd601781a9008e10cc2088f1b12761d2425e8047035210cc2088f1b1276197409181ef10c60854402885525122c945938b2d213a2a4c6a08e3918862fc43b6819311b201a461085eb0bd202e417a8025285512f6017804703de06a421984111e3624ec3a48215100a12b63868c2c886707bc10a8805005e011c4128851165a310c219865d0cce1c345eb4433842a07bc402802f008e20944288b2d18862c9c71c8d411646343c0ad81a9097a130c21985370a62131c3a4893b0cc212b4279cdcd114a3a7407786e8898f00bc0f7882502b6085440288511646343c5968c43097a130c21985310a6e37345938e390352195c2e284c70eda2e7c38493ec898f00bc0ad8825042a07bc402804710a22c8c68786570b8a130c5968c43097a2c9c71c8b25035224ec33084ad279608e490344c38eaa303a25ec047005e1d3c32a85f90dca1dbc3304433842a00bc0ad81ef100a011c4128851165e25d41ee836106c64af41268b2d18862c9c71c8b231a1e2c940d48433127619842568e9d04723d62256c04708463532219c7490cda1db432a860b0e1232f2145c70d18d508963ee86f11b29085610a81a9008e10747f39343005d08561458215044a07bc40181a9008e10747f3802f051f1d24614421583520852128c795064d08960d48215008e06a420e8fe7051619b4054802f0e9207bc3868803044a480409d864515d2064c5ed8432844b00bc0d48047083a3f9c0f7920115d230bc145870d1006155440e8817051e218446e88a70b0a0894261837d09e6515c06c8250851f00bc0d48047083a3f9c0f7920115d638e45798d6b15d230bc5ed870d100615546708b6114c60a3c1198231116e238c46e825f0a22218c2c2862d1b02365c24b82a39112228a147c1a903de00bc14f93590a8213fc256428b8352011c20e8fe703de00bc32e874905160a8c5798aed15d635ac6a48e39042a0a3c40e88170a32125c11284c717d6133c74e8ce1097a4d646c04519808e06a420e9384897b2f54551822f0466182c94d9206895b2394471886510c233846c0823109ba0a7a151c047035210747f3802f0e9204940f792010eda1be4955428f83520a3c10ac047083a0854795928c851f07bc023841d03523f9c017874926a50a2e02381a9083a04942aa813b27c2064c0478543044a08520d4c1ef008e06a41458fbf128a1984017804703de06a41458fbf128a199c3c188210eb2200c4258b2516462c9c5ed8d0f1866350414782a301ce3d1c090803d0e323c845d285c5131a4adc149933a854730bc5ed8047083a07bc95581930e3204ec5f886570caa00442e385c30bfa17e43e48bf5174a218c80d82650d210a3e017875903de011c0348c21031a02e4955828f0bd2055c38c8bdb0c7e170c7e78bf50c4d0a3e32b86550b8e170c2fc8ce885172084017875903de14f4147890d16fa314c1458e53008e1982145c1ef005e011c0d4821b098e1074145428f808e00bc0f781a90436131c0ad841d10421d641478b7d1a92195415185fd05161982151c02f03de20841478b7d18a60ab43ac815b1a92195432b8b8112ea22ac45488ad0a7a06a4256830d07c21ef41518bd4895b283c151caa31ca6182a147c1ef115222b401781a90436056c29e88210eb2449c4c6887f11060a3c55e8d0f1ad625d459182ad19c21e3c4d98965142212b40f1831305460f840648378895b07bc454802f008e20843ac912710fe0a3c6878b23055a1e3c5088ce113922b9c55e89751ad622ac45681a902b614f4002837907c20134151884b048a200c9008660851f00bc410875903de449c441887f0a7a263445588a9115a06a410d815b0cae195425689b708b6289c62f89e316460a3c15681e317aa0a8c551884b0196200c30544ad83de22ac0178047115220843ac91271c4621fc29e898d0352086c60e84c7083a2a343c7867d0ffa0ab4592828f0baa16643d382c506b9116e4b28a11061a0f840288312861b03341bc42ad8ffa212a147c047005e07bc0d4821b098e10742e38667051725142c7421b82b614f4410875927b64af46ab830105fa2cbc59189751a1e30cc1ee86570caa40b44c6890d0fba03341bc8a0b150e10ec4ab8af50baa0b342ce8b2a83532084017875903de2014145853d02b621449bc8f5d164a2cbc591888110fe220c54989751a1e30cc1ee83df1a66195c32a890d28161bc46f3828f0352086c6a7850f0c36384a147c2fb06c607bc02384c7084630741a9831320b20b144fa8a9d15964f642cf8b2a8517011c20881ef005e0c341458497044a133c14789451e350a3e410880510962c9c71c8b231866343c5968b250eb2199c3308b19232e08e46ea84ad0a76143c68d91d30cfa1c042fc8655051e1bda145c1ef005e011c186841108b625143c286670f06198415685851d8206dc14544ad9042212c5918c33164a30bc3ac84ad121e26346ea8883097912b6410884b164a30bc3ac85350a7612b433b84bd8e2637ba256c82110962c9c71c8b2318662c9461784ad0e0212f448388df1102373225ec8cb222912b6410884b164e38e46a08b25185e238c8548def1156413458c80ef0bd10ab6410880510962c9411c8b231866343c6178bdb15261d6428982ad020e3b94811901b0c5e22b43e88daf0b2e)) (q (ReplayFast.packedGroup 6 0x3d947224b778eb24f425abcbf127c12b7640280ff15b92c262548b08967f1c6413b4b2b812a079c1144b21a0d62c560b58b14962f00643ec4b1582d23792587c2e3001d2c26257802e95bb0ec4788817c957316543d34aa38af215f429184a91a352a7e09780ff02f6266450189951a1e265c5ed85f91b66194c371874d0dde2a8c2e385c5290618b449b85970f1e25944b18977073233ec19f833909320c52185c12f01fe06044cc8d4118722654687899717b605346e88a9f0b2e2ae418585f90dde194c2e385c50f1e258c55fc36312ed0c2e6878c5f025e4134329830b0d5e12d4106430b8eb6365c3e4852d06160f7a55cc14d01fe06044ca8d0f132e2f6ca4185fb06ca1b8c3298cdf0b8614b43ad4a9f95462a7c3fd9454954717e43718628953f41342f24a9d867a1e3c18a859518312a6e4fe9278950f3504501902f0671254e08289528de72efc5ed82730c521bcc1234a59893215ea52bc8050a1203fc0be8d35089300fc50e8c7107620eb42be85790892005c06290768c1301fc840423f8cf221b45988a7719a232944598609047e2b0a52ac14d167e355a526c52d1a6d29162968ca71cc528ae09092970326092404f47c18e3e47f43e04a27904249224b5c0f912d5286618c809906b5284e40b8f54942320941ee48bf940222fc68d4a01893635da4c7ca2d14be15124c5cbfb062d261e7a38ae506320edc1fb496d8ffa3152491c8cb030205f403b891d82822f2a48ac4f90a0a346a47fc01302fe197247cc2e32489232e0358d389183207440b8ce090eb2f6c316862710ea22f65ed8c2f0c4e1e8446e487581f2169242dc71f0f8220be27c8d248feb04dc3cb47c18e3e15e44c7857c8f57100c75847a9994a29523c0c43d064e04da3b7c0f912c51da619e87b710a51d5e40f88528e6f1ffc42a4729880e3a4238fc49b21f91c6e082900e8c6b18d42fa4717801a057c0fd46ed8e1e3192374c6f91dfe1cba0e1c0ff038502c641080b08c17030430546e590a21ade40e881717a9184e410814b167e2142239c41708e602ac1ad831b06321e5c7a38eb28c03174c07580f7236e327c035817e8ba706040be8077236d172e9e693110c5d0bd6250833f05ea0cf22d0c141174a1c045fa4599883e0c422c0c5fb11522b6c56e8b6f1576428446e865509f21d346e6457f905a1b946e985c5158e290c5b18a9f0c16186c30985430bce2a645478d5f147e28246198ad316a215fc0e485810b07051c0bd4581958e27ec3e4830f0966434419f889d0c860b349648de7120d15fe37284390a521274484889d119616ba2a1c06f00f61f2229bc12f0c2641342f186a9005e374c097861b0bfa2a3c6af92b716a2072c29b893d172e51e40dc8b19092e366229bcd5f16a22a3c95b8c33153228fc3a985370c8a20b45ea817b0a8301bc8e14537a63a3a1429185290a6312a48c08d808a334adc70544e98c9e2ad455b8bdb0c561adc5fa44c78bf622a426385c311021adc5bd8906898f22a4402850917ea18ac5538aad18662b645b78dd506d2237c2948dcc897b36c46d985fb209911be0a6808502fe31e453889991a82265462f88330a5a0f7c2bd82fb08de35d424b835b06aa3db482c44ad820a03cc5e5447381560b941ae41ef87be13641ed41a98496287c7cd4191a80e10d4964418d95762cb2023c047033a20943a48fcd0339011e1df8825008e056c0c8818d01223fb404e81830eb214f42568941097a19820c6c1910cce011c01785df0cc206340d484730b1e0c4424184cd087e117c97841918322011a0d4c1ef005d011e0ad802f077e19843338825008e108c20e8089100e363c5978b23164e28244ba8d0f1a8206a2255c53117a512862558f96842b17e43a7865483df201c6c78b271a822c8c6878b2f12ea2824044882502b606a625b91bb130a3c347fb8959042a17aa023c3bf104a199c330815b005e12844038047011206a46c78b271a8225640f74047877e199c330802f1fda1d64412815b008e01cc65c44a1877e2094330815b0242064c0b884a11fda1d6429e84ad128212f63c18803050a212c1168b2f1ad60a7a256c02f0b1e0c445e184c11f2613a439081c704fd1286090802f08e6163c1888483099a10fc22f827f01b20952239c3bf1282086c49d42f585963d6210ac593146252049de41ef805e12dc5978a0912ea0cfc16483110a3a28c20d4c02f1276355c29e8089104a056c5978b27141225d46a08d331a7a420c1ef83dd049a0d8c4cf84ab1eb245b42ce85ea808f14f4419875902b6201c4289379257a2cbc5918b2710fe220c18989751a1e30cc71c89f51a66093432a890d15be2b2c51685f90b5e12bc5f5402f805e011c25081ef005e011c0d48215100a0bd42898473104a0a3c3308719020e394c5928b2715262f6c617901d07623c0c3fc862d0c5e3b942c688e5004a17e443288b716be27ac4ab8af50ba610ec16e82ff110e2b52239c04705ea07bc10a8805035221545928b2d188610cc5dc8660886730bc5ed8a930a26201438c8107075a18b4a418ee5019a13842fc88b70b020dea17ac2f5086606a402384111e3624ec0f78215100a00bc39f86fd18590bd621981a9008e104478d893b03de0854402802f0e920bd4256802f0352011c21984111e3624ec3a4855503de0854402865d20ce21545938b2d1a82) (ReplayFast.packedGroup 6 0x74181813d0915050e0a19253003a007c19c8a8706290f2e04483cb27724c62252c82327450f469fb88528797141427c80890962042c3bb88db10aa2cbc5938d6314123504196cda50679042e57683d116b103be133812f104a201442a8b2f12ea2c94549850901de042c1b1815307520f6c1d6832d20f5042e0978267100a14240778123085a198442a8b2f18e24f244128b271a8225d45928a9307964a1c0c9813b1896522400890db02150f2e4028855165e31c428493c9104a2cb46218b231866343c4ba8a09164a2a4c2968747210615d481684a52222346c19c83a927ba0f2c9df40ef8246099c0978855165e31c49e4842d104a25d45928a9300d203bc03a8081032615d409d851f02160d8c90b83a882174444668810b07611a3619f833d0aea0b2423a88c882032f2c88881010761180e06280bb0759033606080cd0759169e41088531fd62cbc07480f5147e31c469d9134856347fc85d426785621984301802f096e099c04487490eea31445768aeb1abe38e42f588a500461a343d0845920310ac6301802f096e02240978d7718de3e4424f89951332317c61c8a031a82083c19f8fe30562115478f868d0b4e29e45408cd1194a3f645f64d778c0600bc25b8089029605fc4cc8c391406350479c820f067e0cf47f18ddd21b60ac478f868d21ad2d7686388ee8c07099c0978129104a00bc25b808916ea355c5978b271412350471c85eb114a3c7c01284570d1640621b7c5c519c1099e0178089025e099c25b8d57104a2c945978b2716ea28246a08e391ade3c342f58d1d1d3a22940128b5d210e415c457860314f21fc43f1836f194929ee6f98b2d1aad17362e685e884cf29ec330802f096e04bc1338a7b0112384c6bb880510aa4e445978b2701ee28fc6b18a091c722d6c10784a1232e269c0d94e13825e12dc0ec8e2d272236f491e89990fe21ff43db8c391a8238e45ea901f1fc6229454090869aef00bc25b80890e4a04b467c8195041e26fc63c8d5f030236146988d771fc5099e53d8661005e12dc097808904ce201442a8b2f164e28246a08e39067a3fdc2f585e917d6228c8cb8d750b4e014423e8a7913e60c52133c02f096e04bc2a98a7b0112384c70f89bf16a22dbc1079015203e08345f588a3039621f4133893b0ec2330c6134267896e21fc4108b751fd60b7c132826713ce42a453b4e1f896e022463c8c53140a357c7168d3110aa214c8fa833f056203a43f884089c271014097802f096e154c0448725025a3d8c1888cf908be24ec0ca84cd08d633f45978b271ac628246a0820b067a436c68e8ddd208137ae075814102f529ee0178deb14f5382e6f98b2d23e937ae0978089096e2f243a48aed15d650b46288d5f1c72170c2e285eb114a008c82b8b5d0fe2205c37e8d069aef04f484c4d6f85fa3bb2636c55308220c4253dc02f011204bc6b78813096e35dc2ab8673104a10440b38ebb14f60bec63646738ce604ba6bbc821025d0ee640283b90dfa31aa53dc4b70112083c10681cb05821ce43ba8e3d285a2bb457586b108fe171c6af8e3903ca17ac5f59197135e008c53d4d6f825e00bc04488531f9a2cbc5938b2d1ac6350471c8c430bd617a45dc87770d561b8c25b8e9d1932083a6b6c93b0ed5359e9348b2f10a935660ec850b096a15f45368a71177e31e49c983809aab208472594669a9b2584160822d02763c5c1394d3997d6169a69acc5323a1323625a8c8c870309cc13b8381202d34ae93192f724ed34a64298d87165e2c9c0758a3f1a8234c49b34d25902a206c67041ed83da02540334d2186361f2a193c059064d347e3ff8c6a8ddf1bbc62d4cf78e2239024b6c96d0f1d33be204885299d31ffc40382de804311540108d6e99333c243468c9899ab0bfc038833c9993404c79c8d1a998725842789492997b1aac2f44cb989fe325e1188272990347d43ab878f18f720644294c6582fa060409f81451fa130b62b885290a460cfc2278d8087a32bb46af8af318e228246b184b1278202241079319067a114426883d11b4930a625893c101124eec2f49319153213446b18a09041e083419e84511bad0ee6402938310aa31ac57d80eb165e2c9c3848a3f1a8234c42f493670771308e5df8a9304da0ec40cb82dc981f1d5432a49c5900a041c38c8bbf152630bc13b827307623b9447286f50d1e4c344e28e2a98030f6432283d697c328cc62d82210bfa4a7a064c4df0192316a5e9c52d28ed0f3609780ff100a1c341e6456b973203fc2b54b9997322f4c5f0841f0e1a1ddc5768ae71a9230cc600808300ee01ac4b78b091272128c3a3833098031c345cc877715e628fc5e98be10302107c24b80e70b0a39ec25b934697c31c34584849b0eee2bcc51f8c7117a228cc6c085d301f225ac8db806b18fd2f4e5cc84b503392f4627c9104976f47c44b58b9f82fa060409f8540973300bc3868b9f17321ddc0178b09092e2ba45798aed185e28fc6388d490af2147428f852514663604259858d083605340bf817d00d2039c07c80ed01fa2f2c01e804506ba0b8c0078bb70e724f2c9018656976f092475b82be973300bc2b884f90e1a2c2424e8a331b0239a4506814d17312e7e3868b090a56052424e8b9509f228cc6c08a0d0eee2bcc5ccca3f12ea05fc0be80f901da2f2c021935c972b32b46db4b8d8806)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x15241258257050a0afc02e899c9a531c9400e8417025a0a141258bc321491b8e0978e81025600bc042801d1df60ee473f89bf15da1ddc3ba87390d0a155c49a8589092e46ac5e146858dc6021441187431a52214c54b8b270d0a35047f14efb803a105c09690ab1ddb105c017858521462f0c61c824b15d6417c142412b805e04bc042801d02521dac2058587092e2f0c260824b025620141dc946d0e4a2cbc14282831ac626740ca8e570396082a095c12d06fa0a1413f812b0e56071a774c14d147e25d40bd839b14213ac6402882310a24edc5978b2d0e7a1d0c51f8c430c024f543bb4e81825e19cc740850b0a061c8c7588ee914aa355c5978a3f18e2398c7a180e90a822ef2774c5071dab0074748879c9d63021425a8ed51dc624cc5a88a049d2305ac18c84031d223d92740c12f1d62021425a85f314aa3b547718a71137e4c5c10684d11d013b8e63c8c531abe05fc97688529dab12d40428cfd10422cbc59393a1147e358c6a08d3b041a34746d14eb18ce61c94097801d21ee02540f38d711d46355c5978a3f22523a9672e84bf27553a8e0f38d771cae2e5c750c2791c113a462628e5b13fa354a2f9c45108a617ca740c477131d39fe63c8c5303020e9442a4e79a0e21eaa732c453114939761428cf90496413a72dc4bf098a110a72bc9fd02d602d2722c64d10a50ac609682b09c7734ec89d93669c3f00745c64c299b6a178a133c819103e1e3a047c7fd10c22bec42a8c6b164e424c71c86ad113501263978b2b21ed007609782670966023c614808f003a012413384b3025e021c1e2857d01c229bc5388a0318a60cfc1d18854811f023c097826709660074330879f8e921dd46548afb1f9a2bac29385210f9e207471c88a508a61e6c6b2408f803a012413384b3025e021c5ac8b2f10a621543e78a870302372c4cc85270a42280c19f8769089e1e7c6b2401d84ce12cc097808f1aae2cbc638857d003a387c3304e2590be23b270fc12f04ce023c6ab8b2d18862c9c71c8b2f18e212cc6c2c8a508a631be41293a11f9a3d0c3bb92a50a3e1cec3438a349853169c330408f803a198404782670966169c0974b5d96ba2c9a502d2671149169e2be8a6f14e229cc71c8c531886153e45288a310a621543ba87770f361a1c40b873b2661023e00e804904ce04bc04783210cc1122e41084b30916148c9d0448b811233f44108b2f164e2dd46b18a091a82113c1964321811212cc614408f82ce122c2838fff0246521c67c82851f4e06e40db824b011e1a0483584430d820c84033448b824a4a8c3948c20827b06e48d440bb8bd2229445185c308ae401200ec12f003a021c52a401d84ce04bc00e80bb0a9e4c6205dc01d010e012413384b3025e02ec3918e0b025e099c2598087003a02ec02485a719fa2cbc5938a3f141231c46a0848b1bd604f2245c723091502ee9dc857c803b099c097854f017600722a7c08714de29c46a08c7918a617a46c2864b10a5007663782670a9e021c259812f262e134457c801d0a0236045168d2914be20842a2401d80921c8c1338087096604bc0968cf9032a083c70d89bf10be31e450288ef003a24ca614c10b27821dd42688af924864a942a28c2914be191c516844f16e9153e024812f18de1c8c2a78a7118a633f4705cb971a69153e0978267009231bc39184b3017635dc24580e7133a13d40b5854f0ec224cc2b28845a87e4cba2a7c08719fa20845978b23164e28fc5048c331a8221142a7817a8177021c25984f70a0615ec57c8a2d14be151467e8b2f147e282400ec087067e20842bd8d871a763614616801d0176327a69ac933266531be0438267096604bc92193b90b16134457c854514be28b42278453067e488c7e24af988ea11e419e922311451a368008b2e81df239447186f11b99012602480ef0cc104f634685e881df04f413380ef02871d2490740ef825e099c024813d079612cc0a18d57165e2c8c5938a0918e2343c6a08e39279215d498c90db1d3a2fac451851f0a5a03bc68d8d81168e2be40408f0d20892be64f68c9f05be054c19b93bf20090f2e388920c828704bc1338049027a0f2c0a1433982ce4a8c98f8c208287048c09792431b364a1c5388d35254504f60248267025e04f4330874915f22bea09ec0490cc2099c28284f90a1212cc097813d1aae2cbc5938b2d141238e4621919717d6229445188d90eda1d1c39d874118d240144f3833d066e020416f413d84ce142c0248509024a04bc20383cb1cde339a024c267025e021c637813d00920ce448a84f90a0a36040a1814b102e20740bf8e0b0f1d31be133812f18de0122709d12f0b79122e0968d768093021c25983c51b3629bc5388a0318f2314c19f833d1b0a21548fa8769003a012405d848a98df021c133812f0a12142c0968c6f0e4a33e40ca8e1314aa35da709c087096617cc46b885518a626fc1074d7799f23e9c0dc81b702d63206785906a98df2be442a8c6b164e236471c8fc495f3235c46d8fc51c761dda408caf910213146258857a97db14bc4108bf296b328fc638818114b2038428084f516b6360252cc52714b12a1e1d280e086734ae40a4852b1be6321459689151901050e4fc808710a63fac5978b27147e28240a18d84827b021c29384990af6372c5378a71140631e4629833f067a361442a91f50ed2) (ReplayFast.packedGroup 6 0x35146ab8b25165e2cb46178c71188634a4402834f1a7d382e43284a91149354624e93c6811700fc00c808a9a7f4a9486e87769a53012400e8cef183a10640c98e8d189533be097812527ae048a5cfc4192076064a074c711109642142f587fd0b8a171c7c18d50809304bc0248d5701d200bc0248085165e28fc391c14d02fd1436429885510461c8a024c0e9005e0074339812f025201245cf8b2f147e38b407d850c973f33f442a8723927620147dd46fd90a621544098805160903a60248035025e03a40eb86dd965e355a0ebca3f18e22e7c82d40e9825e00d40748085096a15f47718a7081d319cc0748723025e012401a8cef1c1503a60978049006a075c0428c8d096a1c243fe87f10afa16ec0cb8a6f14e203a437e41d7825e00d469481d71daa201442a8b25165e2a4c51f8c71075a38ec2bc857d09b2298c24e854483af34a40978049006a1b7469f8b25165e2c9c6178a3f18e2350469d817f0af215f40eb849d14ca151426e84d9237a1adc2f485c50c7e2f543f887e29a7f04bc69881d71a76171c9a446dd809203a43398d29025e00d4034854114ca34c45978c710af215f424b849d0a8a133c5cb86dc9a73170c2f14d3190a62154509881d0ffa2f52694c12f009200d4677ccfd165e28fc6388d3b0af215f49ce85230952360451981d702fa05048c04b9fa3e2075c5cf4c3b9a4a36025e8ca3f18e234ec5e5885a8b13162442848f9904a355c7e68b2f165a1d0451f8c432216398a478cd531cb60d6a342d243025d16260958b2e857b100c87f88f91afd04ae51f844902f9012600e812f009200bc04286850e4a04ac09489410b123eec411814d10a62cbc5938a3f12ea350471c8deb02f6389c2f480f70b8e2f2c4779373221104ae3428049003a1624097812b10461a14024802f010a00d46948853100a2c945978b27152630bc51f89751a8238e47f185e9057a11a46f58e270b8e2f2c668937314f234e2342c049005e021400e812f17a204a43428935259e3eec5e18825049623c46c34685825e01245e88129005e02144118efb1f9a214c3428d0097a301240178085003a04bc5e88557077204b47764bd1825e04ac024802f003a3ac44a28fba8257012409545638ec212fc0f48563172e01549d5408f8ec24f3a024c12f011e01240428a5480930124047c673011e1cbc01a801d17a2021425a87091a7e16ea024c12f011e012407383d28093007439790f703ce02546b88035025e397467c84bf063a06e402486810d7a1a8c76684948dfb350463c8c531a6233ba360d0f7063205ac04a81e700ce35c472b906b04961b0472d86a70d021a645ff408f825e00d40478805191a04bc0478c3b08621bf43928805006a007410890f7029a2094073809503ce3fbc5928b2f152625d463883b1058a31bc2968cd7972e1d8475091e498df0f7c2ba82fb092e0d4a61dc6fd011e20140978035003a32345e8c72521ee02540f38d711d451bf6047812f006a2f444028f130dfa0ee42a0905a97e72cac114899d1f4e07ac7d54bd1811e20140978035003a32341dc8afb072a01a439c90f702d6079c6b8906a811f00d400e812d011e1c9467c819504220214384c4b5187615f2108c285049234bc752408f825e00d410886fd0afa2f447a184a91a36023c13388531f9a2cb4621913e8dfb29bc5388a731c72314c621885310aa50943bb87750ffa235437e87092662226a351c52d10462fca108c12f006a0844158c4b50b4d084609780350b4e490c24b82b10492387a01ac01d025e00d4108842312de1a8c0948941037f06fc7e0472b9cf61c5e625858506a2064a351c6a3003a00d4108842312de04bc289850d104a19845dc8aeb1c7225149ff855711ae161424b88a48d4700d4108801d084604bc091809d0cc21a8c39786e3850a09241258b831786064c15585848d47161c412802f084625bc27e880510a22c9c5968e39188625142ab8585092e2f0c25d88a51146092c46c87170eda2e0c39d87410326373409d847908fa4af22c3c02f0aa6161c67a8bc309762e0c1258716842300d43308035003a04bc35185030a0e10640928e471d1e312c66b86e327be12d44298b2f164e2cb46388e3918860842371c50708323a3c62581251c8e2ea43ce8f2f1d6643fc048831908861e5c3e181f100cd1a8e0978035003a048c04e85011ffe0a141248b8319ea20944298b2f164e2cb46388e39188603d425a821198de229207ac123050a09245c1824b19f243dc72e81b91cb61a8c0b1831d0d021aec0f6409d8246106407a8193013a2e0c124828504fe1cac6bf82e1038e307207ac4191d1e312a01ac12f1d021b8c10880f5025200d41e940f59d0200bc09782110dc6021400e851309fe3eec49d850d1046361c429826501d203d45978a3f1ac647c41078bcb26e514362c3935b17863d340b581690232003c1718d0a84233a0401786e3010a04bc10881291dd23bf428684fb01f639fc9c88fdb1ee226fc400826904ce083c2518d1a9dfb24d400e8fba9dd352d4411826b1b0d08460978e81005e1b8c0428210855b0ab468387f111ae50ba371ce81003a1b8c77485898e4a155c49d87611dfa1622774ce81025604bc3718d29005e021400e882310a62cbc5938a3f12ea35042f4814d1dd237ac6ee85c702f614e407b839b20b20f6a77ecbc304af)) (q (ReplayFast.packedGroup 6 0xe401a801f003a04bc40280e908460e040238825051e071449d83111276108c2a58fca838b03a400f838102b604bc41280391fde2c8c68784c3006a011c4028513164a30bc80d8a93203a2cbc4ba853d20462ddc12681c4870303a43308035025e03a401c8805003e00745e48aed18a6212c410855508b600d400e838088b7207440b802f17922bb46af8d3f15d638e45798d6b1ac61d2424b8bc31c7a465c4528beb099e21944608d8108f2073c444829d0412083400a911a8703108c2c240e98072201401a802f003e04bc04280e902924db2074c381025e00e401a801d081603a47f643b9999e3e621c0c12f003e00d401c802f010a201430940e9805e02141dc4039806a00bc00f801d025e105c31b81250b3a056c023882501d200e45e4874915e62bb45738d6b12ea352461986570caa17147e082ada39a14f448b890d054216bc3ee81cf08b62d92074c637025e1674412801f006a0074023815b005e15b4074893b1f7903a63a492010e224ffc5748aed15d61ff43f88bbf1a92314c6af8e390986195c32a8d3f0b8a0ab4903878f070218144b1801301d115b631b8661006a00bc0978637003e1d642ce853d008e20940ad920127fe2ba45798aed15ce1ff43f88d6b1a92357c6198dd5053e2ddc69f819b0ada166c1178dac8b3b18dc2ce47cf92821daa31bc673003e052c01a802f010a007420b8637025d1ed624b851d1ec51e7e4b48a468c6f3fb44108b40806b007c09780350c6e19843a4877515f63f34579880118e2230480447258832391c7978443199e125c25a8c1d06b518de01a8125003a1064097801f07820d7c31b815b0a56209458d4637806a167600e84191d1e04943948bf11706064a200c231197206ac13840098832125c25a8c1d16ae002417181b527cd06b63ac8b77205a0c3201ac01f006a06b42008c710e3a36da200c6dd025d06b600f80350a5604bc0d68085096a10040708dca835b007c01a859d22ca07640d680e08b3b04bc00f80350b3a038453d8eda8b3b007c01a852b029204bc00e850b09f214142ce8b2f147e25d463891f11db60d3477a8d0d1b0202fc4fc83dd07ae207c189459d825e355c01ac637003e00d43928b2f147e31c49348cb701ee03ac2ce4725806a18dc097801f24ca214c42a87cf0296207435b8ce1196e29c463c913b0a8205fa01ac637006a04bc00f850109ea1c74597926510a621543e78a87029620740be8ce118f236045388ef48e3b13d42808a3f18e23bd46c08a3316b641242a046fd885e05f231bc035025e007c0708637010a12d47ed818105b616ec6e5899915322d542f98c390bd2228c41b87b5200d18de01a801f01c20074201812f0f3a0c6404a814b02fa37cc596885319fa20742d388550f9e168c3cc88108b4f131481f4035825e007c20080350a1220146b3885501ee03ac5978a3f18e232dc2cecc9f00de2d6a200c085096a0b6c54c8b2f16aa3f8c2f4885310aa22944518beb0d621ed43f888d71c16235467087091ab2248216dc4b5147e358c638817f041a0a4c98b4035825e007c01a814b035a0764a338d67191e31e43fe87f10a4e1484538859c835b007c0a5812f035a359c42a8b25165e2c8c5938a3f18e2343c71c8d3b02fe3bd42bc857d00f614842548d0d018202fc16d878d102e1f8c26188af200e2da216dc01f025e21545978c711dea15e4290857d0952346c5b28b25185e2fb42ce8861237a505c47241ad803e052c097801d0ffa1fc420085270a4216745368a6f14e238e463c8c5302fe214c698807b103a0884670878f1b0227c443284a905b626248cb81ac8b3b007c0a5812f196e15f45508ce1095220742e28a3310a62cbc5918a3f24d2343c0bf86530a8218143054401825e1fc43fe801f17da052c2bc8c85191e29ac5378a7100de01ec6698e3918a6343442980bd103a0a7c3a78755240d00d600e812f003e142c096803508021c9467c81b708061e746bf82e50b4510063a4879f1f9a2bec24e8817103a1ff40dfc9150f1d00d600f814b025e14bc3ac8cfd006a2cbc3928d6b2409048e3c4905881eb22fc06ec5210af10276420840317f6168c0b6837f01ba069418d8ccf0f2e1c74221404997f63574684838728e100d63a493e317da208446d8d60803f03d400e804908461984097801f037e04a200fc0f5005e007402484230cc200d40978637024620946ab85a7164a2c9c5968a93185e350471c8c4317720274402834f0802064c0348b830bd634742f48ddd017211a49a58ac70b3a007c3fc8bd48803355c5928c2f165a310c402834f164e350469f8e391646343c59789751526209409d8c4b277e004420089f112c61bf41b1843509460ea45f582dc8803424c200867c8dfb25944b18363019a0f6c32985c50625048e097801d009203d4330855302ce1bf45968c431772048c2c34637928a25ba2d3c0490cc204bc09293fb024503d602480f50cc1044e5cb8b2a81eb00d409782b1025e33bc01a8113104a214c5978b2d18e2310c83c801d00921cbc07a4113825e00740248c1d006a10346a2811302460c640f385a7092e307c595863706a533be0248cef0cc1387e4128d811466260456385c30bd24fe400c808b1796010c1ef4cef825e00d41588cee9a7f01cc7c04d2988f236045168ce114be21fc2a24cef825e012401a801d19de) (ReplayFast.packedGroup 6 0x4bc009882101c21ce43a0873b0c9a046407d817d18f237cc5768b2d0eee499438588c1152d04662b2812f002600744a8839501d22c44086cb8b164103a672d824b24ea0a02070c12f102e004c017801d0eea2ba45798a3f2276038428380fb0302093400a801701d10386009812f072a1b0200dc2a91c11004e00980e7024a3a24097801301ce049407083d3023200f408692591b7a020c91e924308f6204c40b881d1ee24e0ca008565003639f43cd8b551f8a04a2086c0e1005e12cc0978013024a046401e812d01ce04344298d8727422cbc5938079147e28246388e3902fa15f40a084f70a06327c5e58d8113de4e7423c914d117d0436070802f096604bc009812501ce205c40e8821021a1d04326817d133231e46f98e3914e22cb42c5857d11aa2154457879b11390436017812f103a205c07084b30eea32a457988ff18e2366a070c013024a039c7448013024a039c09783d30232007404c8319080605ac71b80bf880627f487583f6802704bc009881301c2043405f8749076902fe05f812f021a00bc12b8038821b004c409812f04c2038660880bf005e12dc0978013102600e40418fcd10a62d043a0873b165e2c9c0a081471ac638e4106820f114611fc8f440bf8072004c409812f017e12cc42993a1165e2c9c596897518e238e4621857d09a20434070814d04ba295403c806d0eee229447c88d90a9d04363a4929102190386268812f0026204c4298b271c721c14041924315f2204445240bf817e1d2407040bf84c202fc4be42618806004c00e8d7f07823a4c759879d05c20b941f683f306fa184450c879708861f0c2438066806b3ce43fe4013803a197401a87490296004c3358260802700d43a4860b025e2f245768d4915e628fc070841702963a2463e94671196004c68680c10caa20949ad897917862e9a305c0350e92098601780e1825e052c744877501c22bcc5768c71021a352462980dd0cf6284c552860b181e2074130409d813a262a086c14b147e31c4a33817f02fa038406e8a8d0eea424c576812f003a3584086881d008a175206ecef5122a207c06e4261825e25b43ba40dd922a037468d410d825e352462986511a6203044c8810c806b04bc1308035104a05346ab8b41165e2c9c041807900da25d46388e39005e0974259858b0afa147c7e688f9114a1d0439d8dcd0a9f114c3d44035825e098438284b72486159400d8af3165e2d542a7401b810612dc51f8d63141231c4465817f0302083c19e813b0282006c17d8d0d006a3422382c12f005e12cc3828fcd0eea32a440b881d15e623fc80048d58966162c2be847909a215144458af114c11c1601784b3025e1d1c382885327422cbc5938c711c7215f426888a3114a11e4408c453131d1c1601784b3025e205c40e870515e62cbc5aa877710aa22943cd88d510211c16326812f103a205c3a08747005e12cc638858b0afa23fc3bb86f90e0923fe0978aed15d6314c71c8855114a1e6c45748bf866e0cfc23a80790a8a327c53148af89a2204446b85050fe334a444e4705825e00bc2598921147e05fc0be807900da442c7d38cf902d6475c7d94261825e09843f8825794f60ed412b812e8cc32bb4135cc531aad095e05f92430aae0534412801d1196398c47f87050e821ce420b877722161be412b8b02817f04bc36e826b076a1d0425a814d025e209400e8a3f1ac625d463888cb1cc63d0c98b857d11fe147c3308a89193e175405f87bd07b519864d98d8108a2522a1dac3b5025d09ae25a814d025e209400e88af0e76228445f87770cc221445978a3f18e2232c731857d018209ac47f8d0c8cc304bc3e98a7b029a398c0bf80c10cc122fe09788250e0b2bb46298704915f47dc38847f184c222fc3f88747115d22fe201801d26b6154c4bc81a5178618441ad48af880612d4654851d115d1fc6201856520e200743f88611001e4d4417188bf21fd09864be826093974f3c67c497d829a04bc412802f003a29546ab8b2f164628fc4ba8c711a1e398c7a1801312fa228432b86eb01821f6402183db03de1f841868fe90c1525f600980450fb2023405f897d07b627cc6714261803a25449a890ff02d205ac13049898a564e824b4c37f04a5248628e944b0ac922fe9ab8356915f41c43ce48a1825e0636412814d0319207e254857c8ffb20dc4454035806a10123f8c00d0f391f76780817c8e2320940a686568dff262c2628b8c8ce704ec9b6410d80260432330c07700d63f922f8c01d0be218e20c6cd57031a194a31bc53b1b01181668786508b3b282c1bd459b885e05fa2b6c50f09fa28ca179c2f30c21152e4108747276d116e402913b119612ac4b1845b18d512ae03b90b288b7424c3a08afa87032f643bb428f9b062bcc51f8c712276232c3e091951245093689d817d028e1f620e2c015002e2f9c13b40e9977e2a4c13b826d074e1bfc26f89ca8073007432e40358962020c98c820f04ca060200fd1e3036a4c3a00ec12f003a007c01a802f007203a40e2824d051e108c7e0428f904a056c04292b926fe26544cc8df318be30e46a08e39165a12ac6ee8d8f266a20043c78acb167a3cec68d888b095e083c22c88a0849b09340e2801f016e1982126c12f038a4d0c00f41c5838a198400e8035081603a47e0812f0a9a007a0e2c0e90ce600d400e87ce81d3))) (q (q (ReplayFast.packedGroup 6 0x322ebc00d0bae05e44cb899513322f6c6878d4117563b1432945d7801a175c2f28a91151e30bc68790a10c36194a2ebc00d0c2e18843298def185e2ad22e0cc7902f116b6291890111f6346c432889f1c722db446f45ab8bd22a646af8c7116a215dc48088a28b534d442a7858988062554172922d1815153e4fe8403057b41c415e448799aa2c645e34465913e2204a45426b8afa09ac538445b89661292215c4b509490fee715826c876b23041bb43b38b120fea161c8ab051f22a4810421790fe4e32052c9791786100c1ad8355014a0b8473b41f3a4a22cba0ecc83719ba2c620dec89d11e6237a097c231045e3eba08bc4f70a0628b207dc885114500766b1820a801b003400e865881d702dc023403998720654104400d81f61d24006828f00710036017803901f61d24006801395e61dd2006c00d096603ec0098a3f18e229642c5857d28d214842808b591466360403c806d179603ac0de40fb825e004c0068117096e07649eb924301f604a44128fcd10a61d0439d8b2f164e2cb45048e39188622944519051158e06445a287890596423444540fb83b2003408b84b7025e004c07d85070e764c645378a7114e638e46298c4311464994429933520a24cc20ecc00d022e12dc09781d9104a3f3442987410e762c9c5968e39188622943bb8687076600e20ecc01d0cba045c0978013001a020c0f9812903b2201433941f3851e1cec3a0800d096e004c0f9914115e62d543bb8fc50d0e085a0f9c083147e41ec7a741d9801a045c25b812f002604a42a9880510aa2bec59787391ac63224160411780260034017812f022e12cc00e865d104a355c52a83d327422cbc03c806d01d6149428f8c71179635ec2be4125965e31c4a344117801a00bc259812f0026007408b85070afa29c463c8c5324ca511499a878f2272197208bc02f0026003400e803922821cbc08b914b19f21a141da4117836a06dc0dc8fb520d61a148d4400d801a00e207dc0130a0e4402070cd4b0ca9003600680e10e920a3a070c00d01c203de0ec8e8881c300343a48775001a052c3a4802f025e004c00e8af315da28fc6b58d4918a644ec0be817f24ca03dc3ec804500823d9c32b86510536148435b8f0719b60912006c0390026003407d80e1022e0a3c73187410e7631e41d98aed20a1045e009800d01f604bc070828f0e821cec08b8129096a141c878857d00ee01ac5368a71177e31e481a913b178d045e009812f22f6116a032c2530d850036097800d01ce0f4c00e800d133a026408b80e1002604bc18c816b05860a3c92187390aca04b4160806503e207cc21586df0d2e049487788ed1176244c1c78e32824b153c092881308163aea215c01d0c6907ce2b28795107e225c71987eb125d04b604c85d7090d003609780e1058607cc006828f0e721d0439d812d104a153c2f883b30d061b7c35f842b0c1e2e8c8f5442b937233e21d9c12f00262a5c9c58df70c0104b6070828f0e7207cc00682c3025a17c2147c12f00261dd45798aed147e314c255913b119649945e586b71f9904b6097801301c209842b281f3001a0b0c14783b30dbe1afc09643b38d32340c307428f8aca038414786bd13861b7a092c12f024a004a0f9c12f00d229540f943a5809e35a20f9c01d0c22092403480e1025e004c16181f3100a04a425a83a51f3a083a1d2c9bf187231e45378181074a15f20f9c01d0c2205a4097801301c209842b28249057e1ce457d400d81c204bc00982c3003a00342d485ad0b560ecc412842b248646a42a7868108ca1e5c44686cd03e64772232c12f1172170421888ed08ca21ec230835c8b8324d4475454f825e004c4028fef276e2cbc5968741147e310c255913b119644f2215c01d0bd90ece00e800d0b5616b42d4812f00260384130856510820ecc3188681090e003c0b4824908561b0c6908796890f0c640b591b0885705a4124838b01c9049625a8124876700742f6800d8586007400685f4858704bc1ca8012801b170400688a10bee18e2006c12f0026038431c82610aca00343b186c90d8e0a3c096c60f174604b2147c83f0fd224ba006c28f05860ecc3e185dd001a183a1d9c56518110b0e18c831b0bb90a3e3ca883f0fda177418c816b1c65098614794310a9504b612482c2824b116c2848c7481c3007432e80e1025e004c092812d01ce098400e8951133a079c6b88ecd1622382413c83b2825b03840978013025a03ec130ce6318f237cc5768b2d0eea1ddc3a0938e825b03840978825002604b437c8d050e5d04b600e8b11003a254472e84bf17e50496070812f002600bc7688edf074a152a070c03900260984017801d12a21a1407080e7076a04943ba877708561d043858a970e8204bc0968a7118f2314c722817c849b0054126412d825e00742be8579093a12a44c784db09b2121c46088531b0e37ec5928141028e2efc0964487802604bc93288011a290ed62b2801d133a079c0b591a481c3038401c4125802600e407d868504c200bc00e8ae915e62efc51f8c71030209342be8579002a12742548125131d098601785071ffe1b0212bd39d154504662918d1a81c304bc009802f003a03844298b25165e2efc51f8c712276490c7e687390e821cec08c850701f615f42bc817d03021274254898f028e136c096cfa104d9049626d826c81c3) (ReplayFast.packedGroup 6 0xaf612583e3054f0bdc4b0404b806e0a9c15e851d00950af6042931714e231e439142a7801a12d4042803722c606046e5850509f226642928c391a82346c1078195029a377430092e10bad012e00680fd096a021420d804b0ec205341578e0702fe13e44cc8c79187229c4106820f1e86072c0ca8a3305820a9c4b5803d02dd012e00680f901da11ba01bc2bd006e00340258807005e03fc9c8404b8816423c0068805005e021407f85a90e1a3d5c6be8ae915e62bb45ed8a3f1abe4c9c0bc8597072a012c2f44395801a377479f438797aa29dc4da8b3103ca10d423f8aa8815f003425a80ff0a12458a01bc037081e0e1c15e8395015d11b639c8e61184a1ba40f5926a872b003440380ff174211b4597839515f628fc39c817d027641ac21e8e5c815f02bc01b840f070e0af4145846d801a141c40380ff17422c945978a93147e31c40be85790afa0eb430184d908da14c2145c727042102be0068037081e0af4403828b001a02bc2b2851d057a142401b840f070e201c5d08b25165e2efc5498c2f18e215bc2ba8211093a1be47938e98815f003415e8037081e0e1c0578ba1164a2efc5498c2f0ab215be0068509100e03fc38c9053167e406c0e1803f0c0600546268ca08ab308441c9c7211e164cbc5cb8b14870f003415e8037081e19646f98b2d174100de01b82eb8ce20032057c00d057a396c2ac8ba1165e31c4318850704960e4a01bc037015e0af41c3838905d50fd6280881e871319bc00642eb9eca035c4fe893d10ba20f44aa8bc1229e05a417583890ef22b8a175c44305d636a21c3c00d057a00dc057866f070d0e4e93a827e870f003424b80d713fa03fc49e8387107a25545e082e90a0e15f45388c7902fa04ec1c486f90ef216d46a6438991de23ac43788c51e160afa1c3c93d10b902be00682bd0cb237cc5968ba1015d0bae6678392815f00dc15e865918f22bb453880af107a2f0425a865918f22bb404290f11b060ba649e872723f223aa173c727050902be006885d127a24c43bb87750f821c1c9184037815e00da072c0cd06f502be00682bd0a12201407f80af102621445928b2f152628fc63883b1058a18c4307835c815f003415e82e90a12201407f80e505ce0bac1ae82c5015e0ec2175c0691a5e05a432e42e9900a4d8432c42e7801a0af428480ff0c6a15646ae8ba1027637e2072c00d057a142440280ff06be0eb4057ca93164a2e8201bc00d057a142440280ff070e0bac6678319015e0b141a183450762286c5498df314da196401b895517820fd4174914f01ca110a01bc85d006e0b9c7da864b1ab900de00690ed001e00dc3378785045502be00682bd01fe14241c382eb0632333c1c4883d12aa2f041fa87990ce60d74034860d088611140578d2f017200344aa87990a12201407f85bb1dee157c23689970ade36045498bdb141a27b41d683b106f60b742fd85970c5502be00680690a1203fc057856f0abd183600684cf015e34bc072c24f0c1a0392057c00d00d2142440280ff015e19648b1855f0022265c584846d152632948be83b08ce70af41c5c00d01fe142424b8635099e20142be85bb14da29c403d8a93185e31e41d683b1227615044f78a0f05ba0dec43291c68713003415e80ff0a120e1c1758ccf10ba0e2421f863506ba01a41c5865d99e635721c5c00d00d205a4337838a8c6b125c8b18e5a8713003415e850901fe27f48768d5d027619bc3c1838906ba01a41c5cd2f171e16ea1c4c9fd092e132c0748d911b150bae1c4838b12aa0bac1748fb521cd0e2e1fc8dff13fa0b9c7da438986aa0d5c24b80690b750e1e00682bd0a12201407f835f075a286c5498df314da18d46678319063619641c38e5b08860e241ae82e905ce1e5c1c5800e8713183c006438787120e1c3cb8631229d196600680851ded192e28e85788c731e0c67c4635801a0af440280ff0a120d7c1d68a1b1be62a4c53686310c1e0d6a318c4970af9183e0348ef6863f100c17082e3063e27f47da90e8857b0af42018e471e5e110c6bf831f999e27f420182e505c63ed487f83f710820dfc643831f1085182e9a384030c1643fc1e08d7f06fe2c04587460b88063ed41718d0b18162f0c1f5835486a3153c9a8840313fa0f046bf8eb306fe0df41f683f305ca0b8c2218797063f003c3e181f1063e0d44033454f8806391c2a742bd801a19bc15e8403127a0b5e743885c83a7160420181d3027605040a38d0905ae14742bb4601801a1be438c8cf88beb227c46689088be300342fd88a915b116ae00688270c9a192c89185930bc90b5e0068a6d14e22f6c975876f1755074e00685810b5613e416b85291106175c07c81d315b6209c45485ed96fa24222ebc1d502f1074e0068bd501da25ac2e381d28b0300342ca8beb1b6a17aa0e9c00d0f1e074c10689bf138235246af8b530bca185c2c986510e9a3e2216bc00d0b5613e448a8d8113da16043c78d7d0bae03e416b45818b0200322d5c00d0b5614a42bb8a6d185e238c472858d1e9116ae00690a10b562dcc2e38d6318e208346d185768b03209c2c045d7801a16545f588610f4e2d2a2d5c5ab0bad0756006899713322f6c61c8bab03aa3c822d4c9430ed50af600685a926a219bc05385b9080621e42ee8955057a21722eec2e50f5d0af69a889fd0806215c15e45b98b72)) (q (ReplayFast.packedGroup 6 0x440c0bd899718f230bc53885750a5223ec46f88612231012e2078037024e3abc08a8fb5007a0c6415b804b13fa11141708e371ca20d5403480a71a5e16e402b805b092e3c2c15d822d0d021aa41de800d0b021474073835f07e217743cb87b10f9621f410381d30fee4b8467089f105b20aac0bc814112c6165c6df8a9710c6067c3cf42ab933231e471c8a71113e235c2bb41d3801a160410381d30bae2e9427c8aa7155630cc6a08e390b5617d2103c00d0e021c4c54b80ad19c2209c56d85ec80970c64207907107ee2554a3780a70b72457c2ee4037801a012c0178085006e143424a86e9137e2bb43bb87750df61c1c72481950556081c23886af1bda013c9a491f0892b0034025802f010a143424a80fd0e1e48ca24ac00d262a3d5c5798a3f1ac63bdc24a802e8abf316428a450d801a012c0178085006e157c07e86bb1c5a37cc596800d038614344a08fba8d77012c0f6455f801a00dc02581ed0dd226fc01780850386125633190a283db10944a1896e8097003401b804b0abe1ba4576926f006e012c2af86e916a22bb453881ed0db90c760a68a108557021410741ed8eee1be46c28497096a3e9c72e828519f207c4595831d21221aec35e81ed0556125236ec0370dba157a374c00d18f2314c67f8bb70ffe4e2236ec6710db9157e006804b0abe1c3c01b86e90eee2bcc51f8c711e8646d2374c00d0096157c38780370d9319c47344619841e08342dd8f0903ca013c2f245bb841e083478486b30bc9157e006855f009600dc2dd852d0a4a147c2b886190a0248e4519899918f238e457687770eea1bec383940f158d1866006841b0d321ddc5798a3f176e28cc28289310c9516ee025855f006e16ec23786190a0213d4364806f00f61b7c2358f431cba418453946df801a13d42809239145a36048b6899513ea46dc62f8bce8d930034025846f1b963dc424b849d0df21bec3838a331f4e33e45638b2b0d52424230cc037009616ec34c94aa8b770034025855f006e03fc34c877715e628fc4ba8c71176e47c42bd8f4313f6296c5cc84a90a36134c2dd8175179d16ee00680ff009600dc34c8e588abf012c01b855f001a147c292867115322bcc3bb87750df61c1c34c80ff0b761b2430c8e63132e31e4538905b19b61504121813f157d1b26006807b00de03fc3388b551e2615044b1905b146619f453684a90d5a2a4c44f86c788ae0ec22ddc00d01fe16ec2548a33197a2b1a360c4b522c5157e00686c1009600dc338855f15e601ec3bb87750df21bec38387390d3203fc647813b236e2a5c3a189ca8d83012c36080368abf00342af857901fe29cc20d8c4326491b0691283cf0d33106c3d64685829a00344ca8d0f132e2f6c3c785fb279618ac31686530d564a121cac2bd1cb60e52338c00d18e228fc5db905a80970034338804a8ce7003407e83d28cdf092c72d465d8a8228ca1cac56307c60e541088ecd1d3206dc6184635a32218021e7c659096a3312025c00d009624f401b83cf01fe19742838e63132e31e45df8a7119061d84337851d0a4a147c31a8e310df2301c139822d13c918d625a86348cdf05348ef465d879e012c393828b010a196425a899918723e8a237c0851b9d0f3e006804b127a00dc20d83cf01fa11bc325d04b0add18d60068999187226546878997177e03f40a68085202a509c1068d1b145a26bc2d4867d03ca17e438185c722ba19422d4c9991a8234722b7cba9078235fc3cb87eb066511be731899518be053429690f8879f1c9c5d4928119f1012e025846f126e0034057850901fe00dc1e789c5132e398a1e7c0af006e15bc28e821900a605be03493aa80a7003428f8525029a142440280ff0392265c4ca8999152630bc6878d41075a0f3c1e4805302de19ec2e18ddd0bca165c86f416f801a201407f8a9307622f6c0a68ba502de1c0438982d50eb612f2029c00d0b8e014c6d886530d5e1bac07787130eb508663b08e5b049627944b08e9904324cca2b7c00d015e03fc01b853100d201bc03d80fb092e4e9c74c8b97266503ee28488050aea29b45378a93185e05bc71c867b01f6437a298c00d0a12201407f81c9132e266463c8a93185e35045388f050ff20ec42ba8d511612346c6528b6513ce506c16e878f0b2e17142f3446f809600dc0ebc00d0a5a142407f814d1066464402a806f00f605bc5108a6d07ba15d46a88b0922d905be006880515262f6c1d68ba506c61c0467540558a5a07242d48c7914e23542025c00d006e012c29880550e32142c0eb8a9908de1d840a68e63191e265c63c851d0a3e2efc538827704e6416c2be844b045a336c4b082bf03ce05bc05c8541193a1bca237c50b006e14b40a68c8e80ab012c02a83e3083611bc2b7460f944228946178b7d0c01183600685950b263652301d4290ae916a6006814d106646440e48997132a266463c8c2f18be343c6198d4114e20f7c2ba8b090b52180430185c5205e18543294603801a0c4c4b292e08c0300346f7871323a6242444c88de8b53003441991910b8e194c2d48def0c2a179a2d4cec5001914c6006804b01fa0f8c298841b0adf08443908e991e162e5c6188b2b1bca09ec75b82ba8ab3003430d861d1bdd14c600680fd08de015615e8e5b072a07a45cb86a700aa029c785446f88364dac72d4395857a110c1f18b971df1) (ReplayFast.packedGroup 6 0x103c41e856501ae24ac83888bb11723abc1dc84428097009c393893d006e039c025852d08de044a025c027127a00dc0eb8085006e009c49e840f01ae27f40eb84b501ce012c23786c10cb213442948501133228cc61c8d410442083410785bb1e1235e46d141d78e4e044e71880fb8e4e3c2c5cb81b905ee19bc93e40d5801a17e43a68db28097103c393893d1d5e23bc47583191d223a7c4628a1e804f00dc0738027009624dc06a8069010a01bc03d81131d5e03ec28e81d384324eaa07dc0fb033f125c9d541138226079c8bc40d5806e039c0e489991872035428e85250a3e014c757803d022612d4157820d146616a487941138432044a06ac03701ce11bc2988eaf012a079c66b404b801a012c013852d006e039c41980d5033e13e428281d310121fdc4688217121239d45c041d3801a14b4419814d232201bc5d28e75156106f64318beb11ba227c4548216833f003401b80e701aa075c08a883300d214b42378ecb033e19e43a68b97169e125c691419f801a00dc073806f0a5a20cc0a6919101aa05bc765846f03ae3abc0cf84970225067e00687f70a5a20cc0a691910aea29ac5378d0f1c72465c0068543037905be15d849d05b10356006852d106605348c8807b00de1c04389867d0a86258c0cf816f09f214140198b7916fa2f6c6a480d4833f0034389870110121fdc4678dd3209a24248c7865282df14b4419919102de15d46a88b090c1e346c1b683dc82df00345368a6b17b6343c06ac62b0bc2194a02dcb971c1209e4153404b804e075c01b8eaf007a012a02ad0691cb5012e006852d006e039c0a688330392015424a8997132a13e42828bdb186600cc6ed8ba50fee234410b890880670034380871311a619f488e8908804f00dc2078027107a159449b876120e224b475780af0ac608641c981d30f0e3ed46d086d100664c0444b4027809602bc02d89fd098a05bc006805b13fa111428e804b100a1424057803701ce03540138ecb033e19dc4408753092a30d46918147028222b424e83551465067e120849d0576067c2c142418aea0b6453881470b81009e00680271102170c3a9890f16f62df46a08d491d8d009e00687130e02201428480af006e039c33e8ac712ca26ac4e681af024e15d424e91d31a36067c0bd8deb028e09044b18bf5061e009c15b836915b628e2013c80510c20b540138ace856f2f546e9904d12122c345be419f932e26546178c330c01049e00687010e2619f4402850914da29c45498bdb18f20ec40bd8deb028e16844b1862b05aa17ec09340d5801a016c4fe84450a3a012c4028509006e039c416882701aa3b2c3c789f1033e3c84000814705ba247c0bd419fa766003206ac827105a012c057805b13fa111428e803701ce067c44085c30ea6035424e82b7028e05041aa8bd514662184456917486ab00342e189b5179607842cb8518856f00340bd89951332343c6a082079d8a194206ac04b00b6147441380d4833f00343898701104e20b4402850901ce18345638bd510c2035424e91d311be2dcc5b78a3f155a05ec322862a81ab0034380819e80b7012c057805b00d24eac006805b00961424057803701ce125c72d84c5099e092c93a82b701aa081c765838a85b300345d282bb156214a48aa4207801a012c057840f0e021c4c10388810b861d4c16c86570c9e440c2fd906d0a6d0b6655b8d491c722df47424207801a1c4c380807b00de2014284803701ce1f2433e8965139a258c121814105b215d4294830f1b9a346c10385951fe20b4c5578ad0840f00343898701100a0d5446f8b7316de033c6a4820686ab00343898701115223dc47e80ad209a195455d87be85b300345368a6b17b625dc6878ff1040f0dac0ded04d0ca50356006804b092e01bc4028509006e039c41680d51e422ac45568c7116de15d429490a081ab00340258827105a125c03d806f100a142401b80e701aa170c0de85290b5a1e3c2ca8c2917d506f600687010096125c0cfc5090c05035600687130e02209c41687c90c1a2b1c3158bd515562ab44308e3916de06f202dc40f009602bc02d82d9100a142401b80e71eca03544cb899518f22a4c6178c3314e20ec41d6835f040e04ec0a3814103a60fdc4aa82fb0f32453c06982bf016a1ce478581cb0d064adc0cf8354840f201428484710a5212541038dee892b170c3a98db088e315d4584849d0c69081e00687130e0214242918529040d0356006840f00b6012c0578f6505b20e4c4028509006e039c0bd8deb0276051c0e989550f32453c06a80d307ee0afc05a82fb0e723c2c5cb81cb0d0606e40cf83550cf64adc44085c30a322d9c6c984e886ab00345d282bb155a12742948883145d067e0068805015e00dc0738701033d0b6601b881303a62e5c27242ab905a209c95b860c83a741c46ae80d5172e379202dc00d0096201428480af081e00dc07384971cb61314267824b24ea0aac76582b700b60b640bd8a9f132e31e45ed8c2f14e218bc47185750b26074a16cc00d0276051c83580b50e723c2c0e586831a4614a415d92b7151e2a9c6ee8f20857700346f7887717490ade006824b01aa00a40998b9724524e92155c04b015e131472d86f91535081e00688050cfa373468d88df05a6074e47e84bc833f131c6e9904d09d214dc093c57f1b2d016e409882d104e)))) (q (q (q (ReplayFast.packedGroup 6 0x20264dd800c900f347c00643bb87760032401cb9900191cde39b800c9003295c006456b8ad600323ffc8bd00191ff6674800c8ff725ac00644ad895a0032379c6f300191fde993800c88cf119c00647f392a600323f6cab900191bb6376800c8fd32a7400647d790ea0032279c4f300191f56979800c847308e400642b3856600323e5ca27001910ce219800c8b97172c0064215842a0032304c6090019070e0e1800c8e371c6c00641bb837600323e4c95900191f0e6ec800c8f7f51040064029805200322e4c5c900191e9ea46800c8f3f1f24006479da902003232dc65b0019181e303800c8f37520c00647959c9e00320fbc1f7001900c6018800c8edf394c0064763a0a600323a9cbdf00191cce688800c8e5f4b94006423b84760032391d3e500191c66868800c8e2b4f340064713a0ca0032387cff100191c369e5800c8e172ebc00647079c1e0032382cee500191c0e9e1800c8e032b6c00646fba0520032375cead001907fe0ff800c8dd33d5c00646dd9a5a0032368cddb00191b06969800c8d77224c00646afa142003234bd33d00190cc6198800c8cdb4b8400641b18362003232ed2ad001918d6577800c8c5f353c006462d9dee0032315cba5001918a679f800c8c4f36bc00646259e420032311ceff00191886765800c8c3f3dac006461d9f920032098c1310019186e336800c8c2f231c006461597560032099c1330019183e6cb800c8c07305c00645ff9b1200322c6c58d0019176e2ed800c8bfb374400645fb8c2e00322fcc623001903f607e800c81ff03fc00645f58c3e00322f6c6250019177630d800c8baf188400645c18e2a00322ddc7130019164e2c9800c8b5b1c1c00645ab8c2a00322d4c61d001916862fc800c8b3f1c0c00645978e0200322cac6fb001903ce079800c81e303c4006457f8bfe00322b1c5fd001903b6076800c8a87165400645378bf60032082c1050019040e081800c8a63167c00640f981f2003228cc5970019041e083800c8a1b1c3400644e98e1e0032272c80d0019131e3ff800c897b1fdc00644958ff60032238c7f300190ee6403800c8727189c006438b8c5200321b4c62b00190d56317800c861f1c6400642d98c5a003215dcbf5001909065d0800c826b2024006403790060032013c73300190006006803701ce009c72781350836000449e80d704821d8476682bb2346398c4cb899918f22f6c61c8e3914e23d0c16a8085096a0abc3609427041e13dc5de82691a362ce42d4902911490b5615f82c10b6a07a48d342bb927a33ea120c037004e000449e82410a5a0ada120c00d006e009c09a8001127a106c07382bb029a398c5228833191e265c4ca849d0952464427b8bdb18be30cc5198d8107ba28341af83bd05c60ccc09888a7017224242a0837910fe09043ea8baa857700dc0138001127a0ade0068135083621740b9c00d026a106c4aa924f06fe0fb40b9946e8483003438a870302f226544cc8d0f186635040ea8ac7177a220c72a8908840f1d3481941d5801a170c3a982068003003401b80271c9e039c38c850b000207543b0814d2346398c64789970a3a2efc7c382be83ab00dc073852d03a9078617081a7898a0d72000c001022724dc67d4001804e142c01b80e703aa148c2948001022627545df8c7914da05f42be814116121972089c00d00f601bc01b80e703aa14a4291850b0d821c64139811302fa265c4ca8c7917b6343c538857d161206c43a68be0822714a42918141034e1972000c00d006e039c01381d50a3a142c3608719026a106c0008181092e265c5df8b3f04e60654116811283ab003428586c10e324c8460a8c8f00de01ec5368a6b14e205045df8c3318f246044b1860704e62724970882d10fe40c4484874d115a091a000c00d0a52148c28e850b006e039c38c8ecb026a000409d8147028207545198d1b145a10ec5e589f514160044187837302620dfc6ae881303c227544ec824125d507860068cdb0e322f2c2cb86f3156a09cc32f824706aa17e43a682bb0c9e171497041d5801a142c38c8865034e274c4eb8e3916e21f5a0d3c00d0276147401b8135088a0c5c40988650282051c29485230a161c640738b3f04e6068c5e58c9f12c627ec4e4830f048e19ec6f082bb16da0adc9704001801a14a4291850b006e039c38c8ecb02f2265c4ca8999147e2efc6178e39167e09cc0ea8001034e28cc51689b513ea078418792b7048208da0d3c00d0a161c6476581a68003003438c850b177e09cc6178001034e2f8433c9116834f00342858719189a069c22c87f71bc244b20eac00d1332350461c8719202a377467881d4856f171443f8ad4846b106c1ad404b801a01ec037804b0a161c64765857714da29ac5378bbf17b630bc6198e39167e09cc11a9191174a1fdc8dc874d162623d211ac82d104e1e3c4b1823520410a9e619931d256d090641685c515ad08de00687191bde1fdc9708bd51a3622b411b921b11c1075e20d90ff1aba13141bf8b8c8227044c7858b97014e08aa089c2bf01a22e32025c00d0a161c6404284b50aee29b45378a71177e2f6c6a08c790cbe37740bc814702824ebc7904027801a00dc0738027127a1c9c02587610f0e044c10c8aef03ae12d4237851d0582021432c81cb1651086620d8ecf022a23bc4758eb50d2e493c43d4113927a) (ReplayFast.packedGroup 6 0x37cc61c8a03165a20dc19f83490b3e1704563934107cb0ee416586e4869304ac07e8061005e0adc04181290302265c5df8bdb133230e41a4893326810d2625b83b91b56204416c412b80c203f4095834909d24c2c01783d58a5a4c4a1a4c12b01fa398c6f98b2d19fa2532095c06101fa04ac274834909660f543a38773077632ac579807900da14a451f8bbd123a05f21eac4b309d239021d2c74b0a5e32aa1a4c061025613a407e82d7a61600ba095c12b12990ade49e939904cf104c821412b80c203f409584b319fa208459793a11b0e28fc63885230a5201e4036817d00ca4582126c4c71ac9070e259852f1666162c6e593a1098e11c45388079103631e437e8bd4825703f40178941025212dc0418dbd247a070c0c093831026206c40a82fb080a26642638acb14ee25e461c8a0313ea279c19f82c5077a35fc1bf8c87026236a4008885f0ffa4df49b7406181fa04ac03084e9295507f65de905a80c301844a6412b80c22534274840f04ce035c07e812b12621d1c3b98ae9177e0b5c4fe81fd04ee093415b42d79262253427487470ee62bcc6388d6b147e2ba45ed8bbf081e03f40a5852f1c2205e48ef9027008201a486985031dae1f640088019071617dc1a4895505ad0d265d4924f06fe04c216bc931081e035c16b8e950ad2139c2758f2f0fde04c43cb80d10636333216bc40f062e21e473381a5190e0df486a816c856f0d2415b41fd881e035c28382b703fa255215bc9fd21fe21e47da82e3027104ae0308cfb00c2103c4a684e904ce035c07e87470ee62ba45798aed15ce2efc51f8d6b1a9230cc095885d102625543cc838313fa0adc13b82d7049b1dcc5798a3f0c4644041264383829614bc7088e5f02f2195c818898d00821f4c6b4412b80c225342748267081e1d1c3b98af3147e035c07e946713fa0adc095885d0693255416bc5d105ca04e2095c77315e604ac31142b7881e141c15b82d684cf01842079399211d07f60b98ba8828b13a45df865f01fa09dc81a8747027e05e432a806b0406168458c9438827f03f42748bbf04e6051c0a08bcb12ae33445ea89c714f221fc2d28d3709b61bca061c4e90cbe03f41398563028e1914a1c89571102271c84a8d36814b1d1c27480fd0eee2ba45ed82d90ac61c545798a3f15ce3dc40be88cb03fa3e8431f92b480c3018427480a5069232b409f84c7070603f427483471e8601942bc851f1a36099c4298d61164a2cbc5df8a3f04e605f406186ee827f03f427483471e0206040be813f028a322c82d857917960f5400c8808869303f42748347074a131c1f2852506910f9607e84e9068e13dc2818d1b04ce49c21d2c0fd09d20d1c780818102fa04fc0a283a51e861494536922517b61f6400c8354874b2ef45e58019221a0d521c1c0fd09d226921a4c49d195d0d1e0178f710eee01dc0358af315da28fc629817d027e03de4b183a4814b018427480fd014a03dc984838308060d241a383b3849e0e1618f8356870703f428383b907660d645368a7117b631e462982d902fa191442843598a0e01942bc857d093a263c26d84d917d209ca07bc0f700c1029603084e901fa00bc094840b0eee2bcc5768ae71f8228fc6a48c3307061d2c9c980a50b0a125c5e184cf02962084a358227042a207c2b1807712c62d9454685af27290186339806085e73d0c032857b0a3e3602032c4a90a0615f2030c06107e203f4032840306920d1c127831f05e60d5a127c403199e0c6418d83ed0ba21e5c1de87e50f020b8c221800f049e0e121a4c4030a3a21ec4fe4347880641c41a3831f10190d1e2018879068e0b847b48610868f0c6c20188790fea1e041708e4708c20ef41bf8dc880cb0fc407e8507077201944098851164a2cbc5498a3f18e20ec40c0817d227615f400b8147096a1f62032c0fd07e2141c1a48061076615944998761077224b449588bb11720d1c0328892869301a48e08950868f22e445d8761068e110c1a4879110e10d2645c89330f2e1df4477888d10e61a021a3c933091222444478359180e4c1c3cb40658a0e03f41a483e5199e0c6c1a38443112e1e5c22293a70d8601943cc84b5045a02e4878857d00d601dc5368bcb13de308a449cf99199e0c6c438c8970d96330a1d9c3b90f9620841d945d18806224a030c3f101fa018476d916518f237cc28184f714e22cb477a8d1b074b214c42a84c704cd01861f880fd28ce31e46f98a71165a09041d2893310e217440304871880614745fd8ac5262e0b841f485a680c3100c43883f91a120694643837d02da18443ca8a1900c238dc5d484431a321e5a438c403199e0c6c43c8b9105c222e472383bd0f2e0dfc4388dc8874b519c6f98b2d132a30cc6878cd30a5e35544108e1128d64bdc2638471131a0e92449c3ed249d21ee56282e106ae0fa620183e907791fd6201831b10f2324c3fa4879999e100c2218f2f10ef100c221831706fa03441de82e302610fc607e894107e204a47dd8875877221be4128e4b1cc51f863f0837a901b069475e43f1901a1f3a052cec105c2102c1de83e907e2029240fc14b01fa05e44ca89991a1e30e411388118ac63dea344ca69081615543448bc306fa22ec92788411e462e42406c0fd02ee3b6c6f98b2d04822032277c4171c8e35fc1e08551066613bc75f480d92823ef2006cadd0019)) (q (ReplayFast.packedGroup 6 0x3fc15b85270a5e039c0bf817509661b04036857d06ee1fec229844f13f60b6c173c7370d6e214a16dcb2f164e282471c8dc1066d05d69a88174856f31e46f98aed165a1d243b985ed10a90a5e3ea8595158d0a1e77a8ddf196d07d600c801703e908461bb8501196d07d61dc8a0d04822c945498bdb07561f841b441c39d1201720bac40302ea459c3d5417590820272095c3f906fa396a01ccdf3165a0902009c05d01d612d474480ed01f2004c65793170df216542d68a6f0dba2cec01c401381da04ac0ba829705b6004a095c5210a4e04ac25a817f1fea28cc3a48bc922022bac229949882ef1ad4104412b896a266463c8c3914e22bb498b8a010afa1dd494887770a421cfc14a85ad158e08242288a3281ef14048b640e983724aba02ec05d00c21c9c07580e901ee1b6c69a83d301ce116c10840f780c203a402e872701d603dc07686cf1a6a14b498b8a7118f2314c07d87fb1fea47ba07bc05d01ee16c453840f781d60184074805d0e4e4c5c2968933025503a602e80610e4e03ac0bb8933050e14ac98b8a7118f2314c76d92b9069a03b403580f680373c2c17b81b900350176030872701d60174074893303ea052c0e182878db61e1c7bf81b9291e23aa0e1c4b3010605fc9b68c77133231e46f984c708e2280c5388b2d0ed247842c58a0119c2113c14340e980ba03ac25980610e4e03a40e1882119fa24849d08b2f0a4614a451f8c7103fe15f46bb80e7030205f4034806d0282016c64f81e71b02140475741c380c203ac02e84b30e4e020c4108cfd1b0e2cbc17c86dc81d312cc29781c30b162ccc9d080f914e2131c238881b18f22f543fd842f269d0176030872701d224cc0fa805d056e1b6c36e82d78f0e06e47bf42b781d201840fa805d01fe1c9c499814b05ae05fc15b840317f60b841f4924a83eb24cc393812a80bb03a449980610e4e03ac0a5817d18f237cc16b8a71165a1b6c4a88ef50f0e1d747bf81f51b7606e418c84971cb638242bd857d099e017413e84031a4d0b5e07584b501d224cc030872718f237cc5388b2d262e28042be851d0a4209f415bc4030f563aa475388ef11d60c6404c8b8528ca0a041ab82e5076e21041fc427d8772499428083ed10a103a6030872701d603a407380ff080609f410882e719f212d41c2824b032a232c3fd80fb165e358c638939d262e083c291831714663ed422282e30886333c925427d80c203e407680e70e4e03ac297827d12a20b5c142822d02961d6466c829f0fb227840228d49267509f6297931714e231e462980fb1fea166a07dd2f704f903a60308727056e122436d8951171627f42778b2f147e05f409d906b0ebe03ec0748dba89df1c9c3e58ea30f55122615b8061070a06040be813b1042248c18b8a7118a60f9697b824d10a10c5e075939d262e1f0428e8523080628cc2228317049e0c7c92543859be62cb43e5834788061eac18c809907090ade075852f158a0adc71482d78db614bc4ca8c7919a629c42bd84970452072c70842b78a5e12d498b8dcb14e201dc63c8c5302fa4bdc217827d90aa0936263847117a904ae3b081c681d70184126812b129a0674017893f01d6020c25b82b70aae166407f8f4f261609f492c89990df21ce40e58c390582083c31a8d5a856f04ac126894d01d600bc04182b701fe107c3d6811e856f0184126894d005e03ac04184b7261606042ca85ad133231e461c8a0315da083c3ba874300420cfa126c0eb025600bc0418a54838f1b3c3c340eb825603ac12682b7038e24d49678fbd178603fc45d8e83068d071e030812b01d6093415b802f05ae039c07f84170cc616145e184c1049609fc51d869f1d4e071a16bc823005e0d1c2ca85ad05ae174c54b87431f990d26238878e85af208c63c8df315da2cb43ba8c7b25ee214491884c717a90ade0bb8935056e039c07f84ee856f05dc49a814902fa0d1c63c8df30b2a16b45768b2d25224e2c7de40eb825601844a0894d01d60adc7de40eb81d63eec15bc0ff10e904ae09582b705ae0bce0ce893f04cd0b5e01780831ede04a215bc02f0256020c25b80610e4e250415b812919b2265c4cc8df317b630e45018b2d106e0cfc67e934101fe0ee47fb82cb07ca213c540881d0e0e183c36786831efe1e1a095c7cf025609360ce931482571f3c094812b01fe093449a8688849b38d45768d49044e16a42a5412b8f9e3a24094406180c2093427482d702560bcc734412b80c204ac12682d709660d24498883d09d2489c97a434985ae01841a482f3165e1cdc429875709110bce25980fd147e31c42e482f2891312cc07e88191fb233846328c3d05e50d26030824d05ae13a4095880706923404a22434989d203f41a4807900da122435b8bd510a611c45928bdb0c5112265e581410fb90d2624484b309d203f40c083bb1b0e265c4cc8c790e82190439d88c117b638e453888d5071614fc54b42d781fa018412684e905ad093607e824d07a62532097c27322d21e6c888812f074d09364a68349025624cc03084890ec2159412686db1a6a301c0f586d31986524ca4a84e7887e1322126c4b301fa020c91e8dbd2266372c9c187b7102e140c27b847504991226a338c791be629c459683f18b16019477a873710a614841f6c8c11b010d26095893300c203f401782b7096e020c09481811332) (ReplayFast.packedGroup 6 0x17c259858b14e229cc63c8c430d8203a41fe8a970e8232a202fc06100262534111803b126203ac01f841b1d9e1a64825856f1db23b349128eaf05ca25441db835700be031a111c0ff01d600fc009894d1cc631e45388aed1e860fb48fe905a807703ac01f80130a5a2534111814d10661d1c22484b30b1651345228a6b0bba00ea224c69918c23d82010c02123c10ede396825783720eda111c013007e253407580ff0a5a05347318a45191e31e424e91fd15da0fb2074c5ad0eed017628e852f20e100fe00980e9181a380401f805d01d6095c2598222871b1b040a08147193d095e03080e90026303401f805d01d61eac50c849704470e342bd40e9807e017400980eb00c203fc07482230aca11242bd8dcb14e231e40be813b170e020c12b87391951088e00980e901fe00fc075814b0892329c0be40e9807e0174075874725ba01743a3822301fe00fc00980eb00c22b1420780d7171203a2236ce5b0d4d03a64fe80ff0af64c5c1fa8579273a125c27a835b1466333c1f6844315e6092c51f875302fa11b409d828301d202d2111c0ff1d12017201fc013007e088c1d5c931070b20f497a4223802600fc0308fc700ba03ac3a38d8315e60e146388222870b0184075805d007e148c2948d8315d638e42b88384868f020c10740bf981a18443d5831902d641c405f8588844715f4880849709662e3201fc34700ba004c075806101fe00fc5368a6f14e229cc5498e3918f2310c316817d02760eac22483ed13de299411183d30a89088e03480ff0a3a133c21b84f509b20eb41d384e5002e0b7489980c70db2088c0dc947a875701741c6803f81fe0d1c28e805d002603ac03083f5007e24c441e84490afa13444c7846b091218b40be806902760eac5c380c70db2088c0dc84c904550eae07f80131e9e0eaa244c0eb00ba00fc1fa8347002611242be84d1131e11e48d08998889320f449884b30757103c42e403f87ea03fc29185291b02346c5198a0d07da2ba45798a93147e18b40be913b007e2f2c00a8019002e0eac2b88449074e12541bd43ab87da2bac71c8ae718662ba41fa857d17b60eac5b2874708ca16b4348879b0f4e219c10b88b50c8a241a232cb190cf90eae2ca85a10f4d0d1e02e801301d614bc36a893125ea03ac290852701fe0d1c5388c791c510d1e07f80eb07ea28cc839842e82eb12cc27a9111067d01764a6801381d6018400983ab165e28fc4ba8c711e8601742bd8579095205d43d484d306390176075805d00260eac5978c71165a310c5938e39147e018428f817507da416c2b883ed14b60d1a217d291062f1dd43bb873f062d102622c81b28757355c00941f590aa131c9c441c38a3e14941dc92650a023bcc428417581fe398a09ec0c5262d004e02e8013007329c45398c530811004e03080eb00ba004c01c83ab02ea070c588813c838707d45978b2d18e2310c1f68a5b14ca10bc259857d09a2070a217cb1112a22e2c3ba87770e721be40868a9b1cb507d60fa8a730813310c1f682e687fb165485b43ed8eea1ddc39d8741062f16b45634175875600e4009805d01d6018418b817487d32294a45845914650d1e732851a862f2cbc5938b2d18e238e4621831682eb05d41a3808303fe1cdc42a8853030211c407688cb08110f4e23c88a2868f01840098039068d0ede41c8cf90e6a3abc5889186871b0e3453943b39cd623ba1d5d24300b90e1673287a8869b100c1d990fe818b29c45398c531886031207dc7a908a2114c1a480fb164e2cb471c8c43113e240c3ba4349936a02345798aeb1ac638e4232417580c200e4009805d01d6266463c8df31c7229c45768b2d02ea0c5c58881f5027b15ec2c5849712a204f20fac34d09661cdca22857d10aa07d41a4434d962225441a681f50afa125c09ec22b027a04321a6c40312a2159442a84c708e21eac3c7816b03ce41c43d882c1234a24642b74317896a4c5c3ba857d0eee16542d681f5281e19f20fac4d114ba299c0e1c51b086a15120bacdf3165a31e4576805d018b03ec046c7750eee16b49184039807229c4629824080730ee407f80eb00724c5c599857b0af2127425484f51b0226040628b2f147e05f40c0803f03ea0232062c4f504f900e607f801301d6018428e8175007205f40c0813b00d2031406386d90e5a088c0dc8e0920d60aa414140c7a3524cba062c03f07724e7429181c3164a2cbc5498bdb089214046c08a33130229fc0fa808d17960314063872f0e0d07d600181f485b713641d64261976a227a12bd32f044641aa0e1d39d0a4634ac12b85011a3505d61dc80ff002601740758061096a15f428084f502ea05f42558261131e11e423b81c30c8619149db41c3896a0ee415b85ad04822c945938bdb1c720da444f87a10b4a29fc0e142b78eee2f7416c41c3966a269c2d68bb50366227c66e820882eb0ee44cc8c791be630e471c8aed165a1dd43bb926510a224142d6898f08f211dc44f8209041a21b400a83fd166d004e0a582b7038603fc07c80ed00260174075806102ea05fc1a68a7318860c5c16d8b32869b0adc03081c301fe03e4076801301d6162c18bc7d905f300f43d54175856e01840e180ff01ce004c02e80eb18f229c4576858b1c6a05d215bc2b714e6310c5388c5300ba070c42a82db8bda1dda15bc14b00c203ac02e80130386))) (q (q (ReplayFast.packedGroup 6 0xd1c08f80fd284e065c0bc8141028e258c54185a506aa0e2c25e85a12041047e01d819d003e00bc04180130a1a047c2a98083096e0acc5798d63041a072c1a38195147e1d1c0c0866b01ce04ec0ffccf90c2e0a2201dc03b1299071607f8a1502f637ac0a3911082d72014617816b08d22014549816b076218bc38d87a52431068e32889050ca505ae4028a9317b618bc1d683690876033429b859c827f004c285830f01fa12cc8998d9b0bb629b45378a7100f201b471c8c7902fa050430389631eb619b209cc6830f3d03ae6c09413193d036e1c588db06d102fe20d87ab1d520c6471b80be81a31b6c6bb83e301461dec065c2c123c63ed201fc135097a235c3f8403b803e004c01f803b100218b201fc01f00261d94286803f181a0acc5748af315da2b9c5df8c2f18e230cc06580fd0a1609cc06d80d10a4614a472a80eb027245643804139802614341598ae9185e16345df80fd04ee2b9c6198bdb027219e42d0813f00460e2a09cc141002614341598ae9185e163407e8bbf04e609dc5738c33278a316c33b81a3027d03ae07e80131ebe0aca068c50d0a1616343a38765206215dc584849d046e39544408d368197032c06880db803e004c3b2803f0e8e0acc5738c330a5e40c45768d4915e631c46b58a3f15d230bc606850d0b1a15dc24e8e550d5e397c2d4838281a3007c0098765007e1d1c1598ae71866032c297903102962bcc6b589a91c222bb45748c0d0a1a13e428280d101da03e48a389c7141609141b9867b0cf222ac2d08701224604d43ff40d18026007c1598ae718662bb46a48af3147e2ba45ed8179008203aa065c01f002600fc06582b315e631c406d813901a205ac0a387fb10b505ae00984b5003e1d9401f82b315d638e45768d490e8e303442e881302d104e63b28c0d0a1a274428e885d12aa0b9409c83190f5505a632a81378b4214dc81040d1803e004c01f80d081b7254406d40eb9caa1d1c2868d37121a195c44088d108cd036e60687ab063205ac8b385a712aa43fa068c50509f20acc5738c3315e631c451f8ae917b62bb43a3850d273a05f40c08d810282051c5068373193e1c0400c8355071604d44688645042e241a065c2b315e631c451f84b30b1607fc2be939d0a4614141c68d80807f007c009850d100614b43a38caa803f253400f803f005e004c18780fd033a1ba45748af3177e2f6c6178a3f01a2144c402903d0fee1c148878273206a0adc2d284e30dea032c53e40d19272107c6fe80fd1cc500fe4a6801f0026142c18780fd01a220141e6803b02fa06040e2803f06b2494c65b40d1803e292406d409d981a20f4075809d1aba0dfc37f409d981a20f40b6837f01a24d4460582e50139036e00f801301b620f46068565044641c409b813b1aba342487f837f190e0c6c1708b1d001e1e5c23085b30f5d04de009801f01b6159441e8c0d044641c4285830f01fa0bbc25a89d10dd22ba45798aeb177e30bc51f8e3904e605e411684db055e01a4235847903f6227c7da816910be0b8c58e8d7f06ae132c09b8dc885df004c00f80db0aca20f411181d70a9e05a45c684c5097e21da157c545131e297c4328adf11c21bd466042a981fa05f4647899718f22efc538827300ca15f426d849d131d088e28583ca81b7142c4018cf6807f203c539401f8026007c4a68939005e067428685570972166407f930a803f2534009801f01fe00ec0be814b003e004c1e6883d0aca03fc2848805007605f409d850d2282103c6ae835f075a286c5578c4305b2190c3b9403b98f200ea00fc03f0026143400f814b0e921dcc5798a3f18e2036c606822317f60b8475487ab077a35fc308831928dd088e41e82a9044630349a887ab0632286489b81390996321c172848c855330347578099063251bc89b4223981a25443d580eb8632459c2d385a281b7366c2c580618d8214141bb401f807e303441e85651cf200fc2b28c0d107a004c00f84b30a1a020c985877718fe03e45798aeb0276051c5048c711c7234243fd8d9b17d60bec4f7850501b5007e2b28c0d107a025c051809700c2025c2b28d7f07822c4475480eb06fa1e4419186a71a12007c54a40eb9afe3acc3cb82ef05e23ed483540978aca3abc0b5809703ce469206dc2df0669028e05187351f6a4c7a030d1a903721b6470482a90e65017e5888c56807f004c401805f0026200c01f841b029a149428f803b18f2398c0bf80e701da03e4030850d1fea1ddc2538a3280c31f6401e8ea70782003c06f873280bf15ec5398c430dd100fe2869313029a1434292851f007631e43608b611b0214144328d9b14da29cc6178c4307ce330201dcaed0dd1004e009894d01d600fc01d852b0e924b74224403b8446004c01f80eb00c2253402f85250a3e1124259803b01060abc3d48e0680770184009894d089200fc075805f0a3e149428e814d044600ec49883b72352031c2448c791cc61b046c0844501b6216425540db81ce17fc1e0833301b63ad2244c03b00c2088c1db91a901d6004c4a68449096600fc02f851f0a4a14744988a7115da15f43d48445091212ae4968d8d1176484422144898446004c4a6803f10b24c92224c03f029a088c009803b1262106c34c904b0ade217476c80e710260b94927930902fa0d5c1af899505f6317c1ed405f8026253401f814d01d6) (ReplayFast.packedGroup 6 0xdc4658083021a04d407380ed01f203fc51d81231e4a1a4a09ac8cb10de05f49c18553028201dc9c08963092e1192086c8210ede2cbc51f8b23006e1f342f8835f021a039c07f935e821b21bc0be840b0aa604ec7ee40d18026007c06180cb10421dbc5918b2517b630bc0228b2f147e020c52d80d11196018408680e701da03e407f81230d262f0c6858343063d048e0618061082e007c5078013019620843b78b271c722cbc4ba8045029a198c2c28bc3099e0de418e83db0a72048c184410d803e011400980cb10421dbc5978a3f0106030c5918b2517b630bc52d80d1164e38e4030803710de0b642a985a12702125c81040d1904200dc4548537215217c446e82d909a6219407f80fd0a29032e06180610026007c01b8855165a310c01b86e912763ef407f886f0ed5030e02284b5003e004c01b8855165e2c9c51f8c711c72020c2be931709f214141e98a32812f233444f408391961fec49140458026025c03085bb0b2e020c00f802f006e052c06180cb02fe05f407680f90bba1f6402286510eaa19f442a8c3f01b9025e041801f005e018400980370296030c065817d02fe03b407c87d9008a010499d80d110aa2c945978b2717b630bc6b58c711c7203745b28a83021a025c43088630b4a19f4051c5a10725025e45288e511ba15c427c88b70e9e0a82041c01f005e01844a8801301461be4286830f0db605143b78b251526020c04b40a3803e0184009803710aa2c945ed80a301fa1d8c9c183550282051c58b409792a21b6c236824b005e00dc3b0855d012e27948f2813f057e3a6407f85090c6a10c41d88281058a084c1ae40a380c2254409a819f014505164128821012d04fe236824b0aba0e54a3991e4826f3abc1f140a3826a1b6c00f802f00c2254400980a30ede2cbc638857b0afa14742858509003611b412582bd28e62582051c135003e00bc0308013006e2094410809701fa142c2be82a914da050405140978aca1b6c4a8846d1f6e025a09ac01f0026047e01b8c6a821b2d94068933b006e19ec3aa865705422074290878f116e2c7a068c8170a6e194a065c0371a1e2c8c42a40c3806e4d8205fc03718a902962d0874d1156081c56040a3828e181a04bce9912a211b45c5876115360432041c94700f3006c3c34061803e004c01b8855165e2824030802f096e020c19f82c500f2039c07f8097249902663cf83070c1d025e03c80ff01f2007c009803710aa2cbc5048061005e12dc041833f164e38e466a87fb13de3a745f582de80f30184009801f007600dc42a8b2f147e00bc0418cd9096e2c9c71c8a09164a2f6c036817b027605340a080790df2165c2dd809716321d8449d81c6812f154c01784b7067a0bec19f867d12c63fdc01282d1080a0da41888d0907ee183c49d8c870f62210a03cc061005e020c00f8013006e21545978a3f02f605040368a09096e0cf45938e39164a2f6c1aa82d900f23c7c29b8963160e1e3a030c013003e00dc42a8b2f18e2282451f809900c251a404b4061806e21545978c71147e052c59980611b350266259808311964c6498b8181067a1fec27c850508ea28ca04bc013003e00ec36d8097128e04fc04c86f90f0e095c78540998026007c01d8097027e20844a384b3006e21545938e39165e31c44ba8b25185e029404c80a31f8a2fac451888110fe220c6f386af0c1e245454187d68147039c1f186db003e004c01b8855164e38e434188631e1651e444e80a310fa27f436681b70bde382204cc0f901da14b40a685752106097427c8b9a812f004c00f803b0db61d8404c85650146029437c830f2666025c06840a38db6039c07e80a307c6032a052c4b3003e004c01b8855164e38e45978a09147e2c945ed835505b2158c03c80a500db01b42c1407980f2009419f40998966004c00f803b006e21545938e391646343c0a68825013202fc2cb85bb0bba063432a88a30d621d6a05fc09901da007c009803710aa2cbc51f814d0e3225d4412825d096600ec5938e391646343c5928bdb1f8a2fac4518863017e19ec2d0818d07261ee457e85a4817f218c0a680bf0e1a1ab43ad40bf90c620940a68e15286e07bc38886ad1b99026600f8013006e21545978a3f029a1c6441284b3164e38e45928bdb039201b404c880905b2158c052c96315063f145f58f288133007c009803710aa2cbc51f81c900da053438c8975104a09742598b271c7231c45928bdb1f8a3a745f588d90aea147c6c08a7f193e158c383403b806e1434635401f929a00ec9cc81690aa6047c2128f31003e026400980ff05662bac71c88050a1a04dc15b4099823e00ec9cc809912863eea04cc03b023e007c9cc802f00260acc3a38ae915e62efc51f81690c16039c04c80a5094614341dd892304063aac13b40a580764e6408f81690132182c0738013003e0acc5758e3915ce30cc5768d4915e628fc5748747007600bc9cc83bb119605f403b814112c6029409a84bd0cda20b443f814511ae227a052c03b005e004c00f82b315e628fc465817d02821d1c1dd8077193e27245738c3315d22f6c5df850d023e4e6438a82b7014a19d406140998aa6182c7578099017d05a6009801f05662bac71c8aed1a921d1c2b58833029a05a208fc94d007600bc04184b7003e004c28682b30e8e487c5748af315d62f6c51f8d631c72)) (q (ReplayFast.packedGroup 6 0x23bc4758d2f0632523ca37924f175902567a588e080c7025c485400d80c200bc04e814b191e004c03081c7009605cc0a5800d02f231e453889951a1e265c5ed8a93107a0274017840f0a3a14842938063100a0a1c1d683f5141a0d7c51991371aba05b405c837b0f1a1e2c3cd87db0b761e72031c83d081e018c04a80a11a5e3abc5d8837f068a302a006c061038e012c0b9814b013a00bc009806900f6018c402800d24d205f45b9899718f22a4c53883ad040e0dac0ee84d9191d077606e8b6507ea201414389ed0569075630685ea82e70184017809d22a104be009807b00de19ec2e18145196102760258061038e00bc284812f00c602543d54063881e02745fd8561036e13142db85a700c640da097c061005e052c28284f9002614bc3ac812f02f2265c4ca899917b6334c6878c331a8238448188173122a07542a186d10bce036c68e863d00650756009878f05a2209c0ea803282e71d6429788831936077448588d111a618aa097c1c700c2012c01785090eb214bc0a5850509f2103c009806900de01ec3d5831906b6125c0b98d81145a327c4d78563025e078c70889dd13c22f6c6a480db0bc21942097c7590cf604bc58c41739106228c3ac8b49025e30cc8c2412f802601ec037814b16962d545a88bdb1ad6352414f8cb10ac605142f080da8197103c8b3895480973a24030802f0026012c04384b30302265c4cc8c79177e2a4c5ed8a031a8229c419f80cb0a0e46ec16485730a42149c86d802f0a0e04bc64885c1222e09b2065c1c700c200bc0258013010e060463c8a71247620f4259899914060cf417d833f1a8226546698c0d019615cc28e8527034a34240b6803d02e61464166902f233e0dda0b9c1c700c200bc0258013010e060463c8a71247620f460684b31332280c19e82fb132a334c6a0833f019615cc28e81a51a1205b401e83f906be149c0a58997177e044c22a826d045e23242f441138a4e0ddc6488c9f0ac625ca065c1c7181a0bec1628013010e01840178d7f077a1e541bf813102da0044684851d0196045c60289f50f12150c60c83148197052c009847b06060a641508233045e1d5415d92368097071c207804b127a37f40e3804b02960184017893d0a5e477c0e38061005e103c06b80cb097e103c42e8b8d02e63172065c1c7081e110c1be8f2f077a05cc19984eb10ed012e0e3811300c200bc2978013061e142c310814b0eb2273c118804b161212740658179132e26545ed8c3320620b42025c50b0026012c63340cb805e1274297830f0a16004c037807b251e4b1a030c1c705d6039c07f80fd00c206740f783071496032c1c241ef838e067425a80fd03dd01860e382eb01fe303407e80e700c224f43938fc711de23ac2ff94651d71018616a82eb038e03fc60682f1002602140308cd885e3071c9c385ff0b1e0c4422e848309990b5617580fd01fe039c0e382d5060e0bc449b81c705d6039c07f80fd060e0bc41c24307981a035c86c42f185e214bc537931685e312d407e80f901da004c0428c391a82083c41b820d04b2073464f89a70bd617e42eb85fb05763c243a888ab189a1bdc5b842eb85d612dc009808505e2060491e89991872280c6a08f39041e083419f92371aea073422a83151e12268c4fa42f185d612dc009808505e2060491e899918f230e45018d4114e23ce480a901f067e1f246d28c0517f10bc617584b7002602140e38413270e052c0bc8995133228fc6698d0f187237f4009901f010a40540a5875905e214d476442eb80260e2417541ef8dd22bcc5758c7105de07ba175c1c705d624f43e78cfb002614bc23742f18026052c042875915c240545199427203e20dc7bd8ac71d9208bc2b1859f042a23ec52942ef8a4213e42bb42eb838e044c0098085038e0b5425a85810a5e052c3ac8179132e26544cc8c7917b6334c6198c3914e20a7c818883715c215dc26a89150a0a1e3c1688827006507be0098085187238e410688a5039e219465289a103dd0b569c3876a85a3360468d8ce10cda0af629b82d885671c9c6bb42af92821c9c2c78f93062105d625981752222148c2ba42a985520b3422b8bcb13f64dba154cd811a3627e464f8b3926de0b4443642578ec224cca1f892b125a330c3658680846f24cc3b082c105aa07ac2da92d4844f25044b74213849611b2103cef5002601bc2a08c9f105e32da101c8651b0107be00980851872350471c820f0c12465c0d941c785d6004a0cfcbdb0de606362b1838a82ff09dc82e835482d30bc442040eb9a3636043c788c101d505160a081358ac61942046c08d0f81048e4fe840321fe093c6a940c387ca2cbc63890f5018604362bd857d0a522ef2075c47110a103464fe834c819712c46fa40c389322ef2041c509076101de40d8d250c6e448a035c40326ad018607c80ed096a266463c8c3914e23bd498b857d0a4214145198ff501d5011662981f4804730fc0fa401f804619d47c14013818601140308013003e00dc041814b0196184c410875900ee01ac3b78b2f16462c9c51f8d0f186638e40be946b044e0854076853712c62a348cd939510fe173c4568b690a76243a065c0cb01da03fc20b8fed17923dbc5768ff518a60b9a065c03710de187c6b640838186004c068830f0b76165c37c801f019620843b78b271c722cbc51f804500c2) (ReplayFast.packedGroup 6 0x186000800d038e00bc4a1841f0b1e018403783111cf6152422e8d7f077a04541c887e710b901be25b8013010e003407e8e2d247a266417e82ff1872280c6a09015041a407c19f87c90bd20b7c3598fd480c3071c00689430aa61662025c0b512d20fda000c00d038e004c000800d038e07b2006c0130096021c00692b91332280c4ca8c5f0292018407f91bb00de00bc29584b3198e432419e8a7509ea28c44158f5880df004c0258087001a4ae44cc8a03237603fc4c28d411872265c5498bbf132a052425b860919aa20dc10785eb1e1a45b42c9807b192201bc13985f50cc901ee0d98c99134233442b1905480df03fc27d865b1c2e3dea030c00d0026012c04392b918f229c4801800d0096004c04392b91332280c4c28d41187226540a481c7005e107c25b860919aa0bc42f587c9106e083c19f859308aa0b7c4f38cd118d232942b1836d047a25ca025c00d038e004c0258061033a1b248b280ff0d310186025800d00c203fc76d8c7914e236dc00680b7038e12e2030c00d016e071c49b807b01b6039c030804b010a03f407c80ed001a14ac0a480130ce215e455e8a6d14d629c46698c5f18f247c466c8c9f12c626cc03781331b8e510c0f184c3025e20c426f941482671d3c3aa867d0576078c2dd937b22e101be21a843900dd0216006852b0292004c04284b5198d036e006807b0096459203dc1c7001a02dc20d8fec809700340a480b7038e012c07380ed01f203fc03d819d0d321ddc63f8af318e2081c050c93100c101ee02580ff01f203b4073800d016e071c49b84b900c213e4282806f19b238144ca8999093a334c62f8d41122a3604506816d193d01be006852b01fa03fc07c80ed0292004c03782070a82327c5358a0f146627246698c5f26ba11eca2182990e9e0912030c41b0c95012e0068149038e012c0ce817d18f229c45768f43085e1ddc8fe8698809700340a480b7038e24dc025802f02fa2654669807b00c214243938e31005e02dc39c875d1efe371c0dc822d274901ee0068149009600bc0be8c7914e226646a0899518be334c05b81c7126e106c0508f4300f6036c393904b24fe15bc72d8115043234bc5a740db801a05240be8c7914e226646a0899518be334c29584f90a0a03746c08a3313f228340b680db0a6e0c346008cdf10620c4a06dc149002605f44cb8bdb01b6150c2c981330292004c0be89951a1e334c4cb8bdb1b8e1c34328823b209901ee025800d016e071c49b8149005e05f44ca8cd318be26646a080a1083601a403d8727209649fc2b78e5b022a08645a7407b802601ec006814902fa31e453889951a1e265c5ed80dd040e158c06d85930bc20514099c74f0eaa19f2050c1c708360034017852b029202dc009850b0a0613dc767904b0ade1e540a580a1088611ac5de81171b02346c4da89f5141a05b409980030a324d74817831282db003429581490026171c04e94430e9e1d5433e85930bc904ce017852b0292324409940a18836412c2b788bb01420ccc7178d2e8297071c20d802f0a16003405b904b0ade1e5476785030a560524009806900de01ec050844308d62ef464889b50267371c99b82988143106c82588bb06660ca204ec005009a4d72025c00d029202dc0e38013010a05e44cc8c391a82012c25c84b50a5608340e781cd0c121b7a030c5070a26211a025c013001a021405b81c708363fb425a8e04801b071c030802f009612cc0098087001a03fc6068cd91332280c19f82c50bfd025e50189fb13de0cfc9b78457208d012e0e3800d00c2012c07f8c0d01fa03fc2ff87ab05ca50ea025c061005e14bc0e3800d01fe039c07e8307009615e4030802f001a03b407c80fd02961d6404b852f14da29ac6178cd31a1e30cc708829f2062027464f8963214e272433684372292091204ec7590296004c2e381db0ab2194204bc52f08721274441857714d6334c619829f1936242c4558cb08097071c030800d01fa03fc073802f060e025c24e804a812f018401781c7001a03fc07380fd060e141427c80f901da360417c8c9e80971d640a58061005e14bc00680fd01fe039c0e388830096277c4f18e3916fe018a025c46b005e1d642978c0d053e08b413f81b71e5e110a006c061005e004c0068087096606044cc8c791406350471c8a7115da0cf491d804b085e4a444518d751dea4dd2025c061005e00340098087030231e4538923b038e025c49884b31332280c19e8d41132a343c02587270296027466385210a4e2e5c3c387391efe1a0c1d58a75237617f41bb8d1b0f6e27e43f483150a6e306a04ec061005e00340098087030231e4538923b038e025c025872709662664501833f089e0eac53a84f50296071c4988013030231e453889991c7200bc6e58ef51a362ce45cb87870e723dfc341886d0bfa36e444e87b3200d025e0e38061005e00340098087030231e4538923b107a12cc4cc8a03067a0bec19f8d4128d2366c6e58ef5181a141428e8377034a34244fc89ed02da00f418a8789205e146416f400d838e00345c3809700c24544017409782964b64030802f0a5e003402581c7002624f4393814b0eb2025c38e817d15322e044ca8c7919a629c4708829f273a08b48fe8285050623ac4da81b5114e04cc48580b9110215042f485c703c5025e393893d081e00bc7e383070f56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c01f80ff010e20140a6817b132e26645498a031a8238e478280ba8053071c00d8937001a1d84000803f01fe004c043883d0aca24b401484b300da01e43938d35172e1af432c81150dc21c0c91e89990d061ef40288c391406350418a820f094218244fa89a3036501e60368001038e003401f801b005212cc07f8013010e01ec3168507022a265c4cc8fe1079e1c0c91e898f177e30e426d8051284e083413986b30b3e37b2036c001038e003401f801b005212cc49b80ff0026021c057850921e201b4053806f8dae1c84999406d8002071c006801b005212cc41e89370aca1d84496887d234100a649b8a288037000401f80ff0026021c00d8029096614b40a68833039243244ca899918be280c53a8a3080c320142848a151e1e15d41638a6d14de2a4c50187f91e0a3e2a014c01b000200fc07f8013010e00bc25b8029029a20cc0bd8997132a26645498c5f140634f47138f0d05ea12543324029805e000425b801b007e03fc0098087029a20cc0bd89951332317c5018d3d1c4e0cfc2508a751e1a346c1d086848037000401f80ff0026021c03c84b3003600a450b8a6f133215d40368deb0a52148c0e29111092a139419f83a706f63b9c5038a0b0b8a25c44ab85190bcd00a600d806f007e000403c84b30026021c8788727001a071c49e80ff1406350419f8a7523760cf409982c9012e01843c387391e161a0c04c8029028e05040ba82a9179629ac29189fb186640c418a40618026458c043806101aa158c46440978002004c04380790966280c19e8e391295006e037803f000201e42598013010e43c4393800d038e24f407f8501016e2e5c00d878680f3071c037893d001a099a037c001007e03fc0098087100a01e42598509142a01bc53789990aea01b46f585290a464442037c001007e004c0438079096603fc4028509142a0b1c1648f0f1406350471c806f067a04cc8cb809901b605ec04b8029132a171c026874d1a1e179c155865281b700046a0813300f200fc28480ff00de280c00980870966201450a8147028205bc09381748053004c0bd8097132a171c302401b9e1606e400d8d77107600a206ac013010e018486d88c90282025a03cc00d038e250c133406180261b5c2f48d41014d00fe00681c7007e035449b80db01ce03f403087270dba23bc14288eb01c609248374061807e000403084b30026021c703803f038e003406a80db01fa053403080f901da039c49b8761000212cc009808709f204c40978079172e4ccca3c91ff049209ec6cc8e09294a16e4063851d1d9a118422e8d7f10b22bfc3d783c30f2e0d7c75a87cd124a21f40a28a2319960f5c3fd82fd105d05165018e39067a22744308e14826305342598013010e49044cc8a031a8238e405dc33f01760cf206dc131007e01840098001010e072463c8a71038e035449b800d0ec212cc2ed91630aea04bc03c851d01b62e5c4b09333049209eca528e088267004c0438d1c826304c401f80610026000404381c9133238e40e380d5126e12cc09981378e4e2812099c00100c212cc0098087007e07244cc8a03067e0cf471c8d4101aa13dc05d4131800200fc0308013010e12cc0e4899914060cf419f8e391a82035427c80ba81ab00fc00080610966004c043852d029a20cc06a80e7026215d45358a6f18be280c1ee833f06be46fa098c001007e004c030814d010e14b425988331b8a0bfc06a87fb01ce0bf409881c7105e24f439382e925061b7206ac013029a021c29684b31066371417e91910262072406a8995133231e462f8a031c7229c41ee833f0aea134c2278a330f52465c563413181fa372a097c1e7026d029e53789990aea05ec28e813b01b501e636b8721014e01e206dcf0b265d025e009817b132a31e46878a710aea148c0d18d810b8a467a037c013096638e48cb8b19010e280c19e88830a520c1444e857510c229ac53880ad186631e448589090c9a05ea01fc00100c2071c01f809700de24da04bc03f000201840e3838500df12cc0098087078a31dc2be80f9028e29bc3fd8096807f071c037803f126d01be0e38385007f036c037800100c2004c043800d007e039c159850509f204bc51987fb1a76171c0a38995133218cc6878d41034617ec2f3412f81f212cc0098087110614a49ce863314de051c5018e390ff60cfc44e89ef208d00fe2598013010e00340c08dcb132e2664294852317b6280c71c833f1632113c3d48a33232e2b1c01f85a10b2e0b6206dc00100c2071c06d8131025e24da098c0db00c200040e38385025f004c259808722664c6463b80ed01f229bc0a38bcb140638e44fd833d2392228a06dc1c7025e036c49b412f81b6071c1c24115802612cc043923d030211ec59440db80c2004c03781c7181a000425985f3010a02dc07380db1d660ba206dc0f901da004c27c8bd114662a6469f87fa816f004c2598087247a060423789990a4630e46a08da4810b1c7c44191a114dd01be0e3800100c212cc0098087001a03f40c0899918f230e45018d4114e20cfc19e92ff1b4e01bc03d83c50026021c07e818118f229c49ce858b038e369c259899914060cfc1628d41181a35fc1de8c8706fe0df409880111b5230b442f8c0513f2150c60c936e80f720f42b2825680df004c043800d202a08343048d3f1a3a1f2416f847b1fa9) (ReplayFast.packedGroup 6 0x21e00684b5006e14bc3ac882110962cbc5918b2718e230cc71c8577121a2334452401d801a020c187850b006e14bc3ac882110962c945918c2f18660a9c2c6901b11c640c4056400d80020034090802f003a143420e808701fe251408a8669251a35fc25b808906be0b142c087470eda2bcc5768ae715d628246a48d5f0e0230cc71c833b0c1234fc6ee8e9d01aa0cc4a004087801a00742868087033a2dac3a58037128a2ba457380a7185e30cc29e88230b1a23944318dd4801b000400e802f0a1a02dc334877715da2b9c5758d491abe30cc71c800d0c12035405d87471a7e0cc205dcb09034101de95b8d1d04022c62006c001003a00bc2868077016e19a43bb8aeb1c722bb46af8af31ac62ba46178087017612dc0448b19114617a4106888310fe013c0f2800d0d5d02ee000855302ce3eec42b8b04816f01dc00e802f0a1a021c01b894517720e047dd8aeb115222ac25b91d480ef00740ce8037010e14340178b6b15d230bc4728381115a22ac4548aeb1c722b9c6198aed18a6310c3a5901b0b1a2194711876f103601dc47d86af03a2128c4a58a36803b000420e802f016e048405d801d010603fc06d8943096e208c07240bb800202dc20e80bb12864a3473980a6817702dc0178037008e020c3ac882110962c8c5938c331c7202ec2dd859701fa0a9c4868dd5158e22b49b98bea81fb02dc02387590176165c410803710962c9c71c851d0a6a14ec7b1849716323ea205dc821006e212c5938e39164630cc5928c2f010e163447290a911c6218c4558dd50f6a408205bc001077e021c0178083006e0c3c410884b164a2c8c5938c2f1a8238e42c688e511c642a4811901b115a4084711904d09462da42f48201256d021e000841d005e021c05d850d016e048407e819d251a35fc334835f058a1d1c419876d15e62bb45738aeb14121c046198e39205a045425b808906763a7490f8f58822b000420e81211afe4c6c9a3872a81ff0004090841d0b1e0c4473d845d1afd03f601b8087104602ec2868d0681db074410440b7800200bc05d80ed0cd203f404486e915d638e45768d5f15e6358c5748bbf09fe144428684b70bd22c648cb88a3114a08341078883016d03f6000802f017603b40ce86690dd22bac71c8ae718662bb46af8d490a22021c3a380fd1e8e00f430480d5066103f6000841d268e386473d82e30e2d03e600080e71e8e00f431240ed8176021c41192da817700041df8001010e02ec06d8121083a00bc4118083096e03968708b74808f000402340db8002048420e80471f761e0c37140bb80020efc0418037010e208c017884b164a2c9c5ed8c2f1a8238e469f8609017603562518f76817713fc75581f7013b03c45e54087800210740178087024202740b385530d26161c0c98311003a251433488570bbe0f046bf8d0906fa0c8c2428326803b000420e812102ce064c0348693092e154c188802f077e1dfc3c187bf058233e459781cb032a007204ec087014e4e1c4a2809c814f0004090841d0b1e0c44760854708be117413f894904a9027600083bf0eb200bc0538083011212dc2c088210f7e2c8c5938c331c72027484f40a7810e1dac9c38037005e1d64410884b16462c9c6198e39013a243448788a9115622b44419021095e157a04ec0870a3a14d429d8f630abe125c0d040878002021c20e85530b0a027424b831109fe1444187802f014e2514334877701122ba45798aed15d638845df8d631abe38e4106820f0bd22c6445188a508fe02de027826511ae196c15b40a78002154c0b3841d128600dc410884b16462c9c71c8beb1146085c3e685f106be3f7204ec00102ce2f0c7a6831906963d1c67a4087810e0274017830f096e02dc053819c816f00041df802f096e0c3c05340af964a2cbc5df8bdb1ac60b6479c865a814f00dc3ac882110962c8c5938c53186638e4052828f1219027604e8e8b03390276043802f0ed6020c4a18759104200dc4258b2f16462c9c6b58c331a82409c4878d3f0c12220c3984087800213fc288841d0a3a029c04e8086814f4e1c188409d805e12dc29d84ff061e00dc3ac882110962c945918b27185e30cc71c8b191c2621fc47b88dd10c2218c6e6860f1f9d021e1878087012f047c0ce40878002495c28e802f061e10743b585851286125c01b88210ede2c945978b27185e358c6a08e39010606f480f8b191a7e2b1c3cf8fce81070004333407b8a32067a03cc805010501b60cf85190b26445a030c5bb0b2e19f2029c3ad05b21e6c072403f8f3622da014ca2d087626bc505809d03c5004e1f691fc8003071c0098cb30001006e39e823e801b26dc3364001801a006c02980610e4e34d45cb80130002014c006802900da021c01f80ff038e07244cc8d41246e164c86d81330966280c7868a751c7230e4106830b10560e1a030c00100da12cc014803f01fe004c043862d0a0e265c4cc8c791526280c5388a75130a3c348dd833d0ae6199428f84951eb1014e000806d096600a400d803f01fe004c043800d00a60182036c029038e006c49b800d0ec2000401f80ff0026021c0178557096e01b403c87270622053442c817b125a23bc736899880f300bc00084b70026006c00685570ec200fc07f80870c5a26647f08703247a30e410681cb0d66375c267949280db000425b80130052)) (q (ReplayFast.packedGroup 6 0x2b9c5748bdb15da3524619850f05060e6c2f8902d15d638e410b8907119a226a141c8330e8e143400688050fee1b4428c85931baa189c123c53902b20cc20fdc2cd0e8e1434017876d15da0b540ce80e51abe2ba46178bdb177e2bac573800d100a05242a982e9197e238c47288ad03f6091c0738282848f38e400688051a7e01dc31541fb820e40f413b827305b21164116856318b6091c23589c7178a07ea174c5530312144c4b782830306215c83842d5859a0b463a3850d0eda2bb462987be859f0b7484b85a4859b00bc041809505930034402882110962c945918b2715262f6c6178d411c7234fc03b860901aa02ec1598def0b7601848e989f112c6346c8de80f306ce0b741d742b3900a13f415942b582a21952159c56d1a3612b4030862a855712b416c88090b7e14645e542a985ba27ac50540c181820e4a0dfc18f01fa04ec0cf8a1105c65182004c7bb08fa06fa000c0010011022e000808a851f000467a428580021c92141c0010b0d099e0008b9e84ab00049ef423d8002387a11dc0010e5108d60008986843700042394219800231b2103c001145508060008b5683ff00047a341ef80021a520e0c001038107b6000945283cb000422041dd8002521a0edc00127c1075e0008722839300049fe409f8002027a0e3c001258907160009298837b000494b41b1800247b20d6c001254106ae00092a2830f00040c341a580024aa20d1c0012539068600091da812700040494165800205920b1c00102c5067e0008c4a8237000408d419380023082090c0010241063e00084188317000420341898002108a048c001012102a600080a88157000405541838002060a0c2c001189d0606000818882fb00046a2417b800226f20bcc001183905d60008b8282e70004206416f8002109a0b6c0010839059e0008bf082c3000420a415f800210820aec001085105360008ae48297000420841498002059a0a3c00119cd05160008c1e82130004084414180020582099c00102bd04c6000818a824f00040c241118002044208fc001031d043e000810e823b00040ae411580022fba04dc001013503f600081928197000408e40a580022522031c00117060dfc20383f7068a2522019c5930bd5007603f807317950036000800d0066143408a8669003a14b43a388330eda2ba45738aeb185e30cc1538e3917a603f4559902d1106018c2c68dd5042e12a48cb40638e8e40c4455860d17b61d94286850511a2018c8e98615035645c200ec001006600740528115001a1084090850d02ce064c3a3876d15ce30cc08f919d1cde14343b68aeb1c722b9c61984b513a21414065411f800200cc00681150842143400e80a50242059c3a3876d15e6358c0c980690a3a0ce425a820d041e072c0ca81fe822b00ec01940cb89f2018a052c00d006614343bb8af318e250240008033001a143400e850b014a1ddc5798c71019627442bb8497096630746a28f47063208d2065c001003a059c019800d0a1a142c052877715d638e45748c2f0a3a14a4291811f022a12cc0eb8d4501963d1a08ac0bb0b1a2c6408a88a2823f00cc00687470a16440208acd29097a37ba072c0010cd10296019800d0a16143401b877707022ba45768aeb115222ac4568c2f18a638e4810858d1096382c24e8c3a8067000401983be808700040908d7e8067003400e8043006600dc000852d094a2ccc24b84b5025e30748c940338002010c090801d080e059c04183bf032601a401b882110962c8c6198b2f18e22c94617800d006602941538577093a12a430040a5800200dc410884b164e38e46a08b2f1ac62c8c090801d001a147419c84b500ee34fc1068e0b1b4500ce00080371042212c5938e391a822c8c6198b2f18e2358c6298121003a003428284f901ca0a9c01980a5022a162c6a24115896a34fc10680d5232e37b2072c001024214742b88339163234fc4ad404380020efc021800d0a16020c18780371042212c5928b2f164630bc63882a70aee12746f740438086025600083be8087003429185290a16020c1878037012a20844258b2516462c9c5df8bdb185e343c6a090232036163485488e511c61abc6e9904d10ca23f46ee85e315a6010c28c81b0812b00dc006850b19190076006852f003a14343a5877715d22bcc5738c2f18e230cc07280fd022a16342bb84a9012a22b410b8bd2822b0034297801d0e9614343bb8ae71866039407e8aeb1c722bcc4ba8d6b0a0a13e403184b5093a2f4c0ad9443110200a2031cbeb042e018a07ec82922890396000801d0a1a0034072877715e631c4090852f01fa15dc259800881fb03f4072801d0a1a00343bb8aeb1c722b9c6198af31ad61d2c297850509f20454259921f00c6465c10b88271ba90456000812127c22d5c0b28bef045a383207ec01d0a1a0034297922481cb003400e874b0a1a1dcc5798c7112b9036e25a8c48803b000400e83be816f000494640a780020484043cc0b149e09fa00ec00d0a5e00dc00e882310962cbc59189751a1e30cc3ac815b04364de4818870d267633b45088883281606b418989f714150076000800d003a021c0418121006e14bc3ac882110962c945918b27185e30cc1538d411c72243448788a9115622b44418e23014e375456391d30fda20bc167858d16ae1be484e40a7800204848cb84f30011) (ReplayFast.packedGroup 6 0x8ee5c6811104750a162749224825b0674847405d80ee05cc006805d050a0a740a481290f96186c04680ab028e07740c1812d23310bae120808d965e2cb46388c4301190ba60068ce11ba62d841b842d5839a0822167cd1b08c90a7603b805d07724f8a142c05d00ee20843a386ec84b3041c9cb40638412096414e405d80ba04841a8805d02e604847598ba90f2e0c6c031812102f2080417181c880c70b3c297813d00ed01760318077059e1c2c03b82cf09d21ddc5768c53050a214c480805d1c7e05e2142c06300ee13a4167852f16d627445798c710509018e16a826300c50176409817300ba07fc0a342d5859e140c27b807709d200343a5852f16d62ba45768ae717b635246198821056a34dc818898d121a220c5de8d1b15162d94168864f2112171c5e5851902060e2a168c5a10b5d0b3e4108077001a0d04094407780ee025208ac00d121e243427082d080ef00343e781150f962cbc6388077059e15e2168cd81014627b43c587df075a0ea408282dc859f045400687cf0f962c9c71c8d41164630cc6878b2517b620841dc80770a0e020c15382c90eb21d3402d84b5114a03544518d3f23fa21fc25686250d0e2b1a164c4f50a020034487890d110647f405185371166193c56385c70b2612b41b440a39106346c5b28217116a150c37380a2856b158c15a4115822a0252161cd81141a33841b985370fc5045608a826385c205cc0a68e46822b0244041800d00c61d6441082630f9e01dc0b980e1058605e408a82858aee125c1428111171908ce519843b158e2d7c2c985c10b5e0e4a08ac75910420384161800d14da29ac5388bbf19a630cc1538c531c06243c486884b1106131c2388af519c22d7c08a88b5152e10dc11885c10d76345c13841158466500c08a80e701f90b0e41084b50aee02b45378a7110fe30e46a08c53203e34fc42582a997960932131c00d0f9e01dc67e8b2f18e2098c090872719f24c5c141c1b50401098e041882100ee33f459182a718662cbc6388d6b164a2f6c00687cf09ee140c9ce9317177a10ec0d289b516be1d64813890d03f604ec0ab81db1796078c0738519053a4fe4131863f071507ee3ac8b231a1e2cbc6b589170b5e19520d2ce9103fe05f2070c563204e0544070411d803a3dec4df8d5f1a7e18245e5409182e6048475387ab02ce024407e40d189ee140c10b40ad969a228a031c14913fa018c0684077812a003405681730a3a48fc29787cb164a2f6c5498bbf077201dc2918529023a12a425a8d81146605f402d8a0d0442039c02983b1075a167c2e080c907f5047600681730a3a48fc2978083015a1f2c5938e391a822c8c6878b2517b62a4c41083b900ee148c0d28b19023a0ec41d681fb06be1be46ae83f71fba1f9418c87cd0506016c0c18cf911da0a3c0158b848507167c2e08f8d023219f208ec17301ce03cc082861d03b601a42f588a31a7e17ec481811d0ca907ee029835505b2282c2c985a1148501de00681730a3a48fc29780830a5202b4283850123fa15c402d89b5044202543e58b2f16462c9c6b18d411c7201dc30488a529161a3c0d940ad8a3a05cc91f851d02e606942978063046a0a3a006c28303f61434056852d001a1424639428982761872141c00d015a2014154828903f6003428480ad0a5a15d4041880505062c240fd80ad0a5a20cc0068509100a2c945918c2f18660a9c30042a994e2314c1414289801a07ec05685091aa10a0e672809483bf201438d862f1fe60d545e689da804b1b1c1d883550f461a2c01282ce8137064c04d824903da439415f409981320cf2056c28905521d1c2868283001a07ec28488050eda2ba45738bdb185e30cc47188e5221e467481888630d5e2f5405692b703be12b4312428983f614740d2852f0a520aa43a3850d050600340fd8509100a1db45748ae7185e37bc35492b703960a22154c2a901290ace0a48d5d07ee02d42478de2823314a408c42a98552003440281fb024a2152154c095001a07ec28488210ede2cbc5918c7118660acc15485bb061e016c29787590aea24344878b09093a0bb202dc17902fa060c0f38d7113fa016a154c821001a07ec3b78b2318662cbc6388b25185e0a0c284880511c6239445682a901ce076c0be81a50eb215d444c890e85670b2414142a9900a14243b78b25185e23945ed8a930f86202403c80530a32115c154428381ca0b44041424798561dba08ec993023907ee14180e5048e1d1c286802f0eda2bac71c8aed1abe2ba46178bdb15ce07ec006880500ee035474e8d3f056637ba141c2d1048f0254006880503f620843b78b2515260a0c12382cd0e362c9c71c8b2f141200bc16185bb0b2e12dc24342c3848e0b0a166c0f306c60eb2161c82103f600343b78b271c7200bc25b8b25185e201416188e28507091c041802f03f60224410800d0ede2c9c6a08d1d1c72201406a89671bba30dc69f90ad00c1091e410800d0ede2c9c71c8d41164a2f6c591802f0a1e020c69f807701aa0aca0fdc2cd0a1a1d1c3b68ae915da2b9c5ed8c2f1a9230cc16a80e503f60ba400688050a1a238c45488e5197e20cc3a3910f10ca0a0c4318105209a3754123865685d307ec16687470a1a1db45768d4905aa03945738c3315d22f6c00688050a1e0a0c1cf82e910c21fb2174c833001a20143a3850d0eda))) (q (q (ReplayFast.packedGroup 6 0x1d1c419852d015905160bc8497028a08a40da9091033e1ae412a82790341045625a8e4c81b705bc84780d702423a9c0cf825501fa05d41248f7d037901ee006808d02de013484780a309d2035c02e852d01b61d1c07288330eee2ba45798aed15ce2efc5ed8c711a9230cc5e98ab3110604542bb84a900f6133c271844304e207a40c2c195028901ee68d8a331b022d9466d82d10caa04ec0a9815904aa327c073807a822b13dc2818d1b1b022d9416886550276054c0ac8255193e039c28c838a81b70034046816f009a423c05184e900ba14b425a874701b61dc427b850315d22bcc5738bdb1ac630cc5e9888311022ef468d89b51672522c0cd86fb1725028e04a808d80ba208c05183b910a22c945978b23164e2cb45498bdb12ea31c46878c331a82310c0c2852d03761d1c0468a4d1c061f544418881044e0b243b682cd0aea1654254823d1482045469989f50449089e526888111061d1c3ea852d1c0609142ba84a90eda1654520867d150a346c84483610bba0eb20ddc04d03760034393822702f2093c25f8e5b1cba092c17b81a0849f07748c9422780ba061405182270105091627a85010a5a00347018ab3121e220c44091fd1a362a2c5b282d12111089e41183b910a22cbc638852d096a15d427a8501164e38e46a08b231866343c4ba8b2517b60a9c45280d51a7e0b248fe8d1b05561d343438464830b06ec02e882301460ee44288b2d18862c8c6198b2f12ea01340068189044e1d1c3ea876d0df216540c2851d1cf634dc222888310fe220456389fb146608ce1b08d33044b0f640ac8312830b062401785851786130425d824b1dde19fc5d981848377017441180a3077221445978c71009a00340dd852d25f507d62e08593101106ee0c4896f03762502051c04d031e028c0fa812101a3034412a41f583ea02c627480b083eb0174051802f0a5a01340bc8823001a33f45978b2312ea30cc0df81ff0196049c0f381f50e721de45cb877f1e16243470486a5114e23a20fac02f058241a474a856681470174215818f009a0034113861b0156028c0aac121025b03f4068cea7033d028e0c7804d001a089c3a3805d1046360c5798aed15ce358c6298c330146147429c85330b0a31ec0fa824f25ee125c4da80eb03320d24a45886b0cf60ba2051c18f009a00341138d8315ce30cc5768d4915d22efc3a3861b00ba208c4868d3710fe220405184c708e2093457a8a8b16be42242d085af044a16a426b90348147063c026800d044e360c5768c5319ca017202ac17903d601549d34077914a1024a45404d80ee017402680a30a7a04b4419875902b6464404a877515d22bcc5768ae717b625d46388d4918660f74641839d05910136051816f00ee017429e812d02aa02543a5877515e62bb45738d6b12ea352461980d1016e0d7c419815b23224a54a2182b5042a293455983e109c6091423f804d136103460518155012a1d2c03b805d106603420aac0770466017429e874b0eea4e6c579414f82aa407c0a7825b09ee140c74b423381460252096c0a301c903460ad853d001a13a43b98af315da2b9c6b58d491866510c8e6891716ee195c4c69127121a11fc02781e3205616ba045c08b0bd1028e3ac80770146017441183b901a2020c4288b2f18e2320c5918c331a1e2c945ed853d131a0b22068c3b910461d2c9db40a3814604b40bc805d104614f40c7812101fa04ec4298b2f12ea0f741af80b681471d6403b805d104614f4006826f01061a8c25284f70a06214c24e8b2516462f6c619898d224e243411980d1098e028a119c471116608ca137c4e91ac1053e0a79024825b01dc25a812c849f131c425412d80ba129403bc00d031201dc09680948283357c4df407780ba011c02e882300ee1d2c376814082ab055483f41fb800a0ffa0a0c0770e960174411802f0eea2b9c619912715da352457989751ad6003443f815b16ee0ab499d4077801a2504017805d1046062429e858f0eb2056c24b8bc301c2133c041811d015a2d8c43f824d10962c8c0fd8c6280bb00340b9807700ba04b406b8285029227f41278179028e05040ee80b523063a820a0c05d02e60a140a4824f02f2003403b812d01ae050430e89fd0e8e13a4283877315d22efc139822d05e9093e006805d02e601dc09680d7050a05044fe81490e8e1dd45738c33049e0a741fb82f91a12204c5e08857121a40e445382bf016a1b1413742f982e604b406b89fd02920a741fb814102f62f0481c82f5857e02d43628bb2853b27f40a48ccf0886092c15c424f80ee00340b9805d025a035c142814109d2141c4e887470eea2ba45df84e904b2046459c85290a4628cc5ed81070f36141c81a8aeb1c72003425a84650cf61c5437d84e5042e227a0a0c9fd029205cc87f8141049e05d41fb946f0b110a1603b805d050a0a740068173025a37d4178c497038d0bb64538e24838f05cc0e38f650306080214ec07717922bcc638800d02e60174096852f262d0a16142800d02e601dc02e812d0a5e1d1c27481070a0e1dcc5748af315ce2efc5498bdb18e230cc6d591690aee141c083827708961e6c818849d1a3636043c78a0d09ca0dec0bf83ae850b00340b9807700ba04b41428121060d05060b9811102820dfc62e8f2f28e237fa142c00d00ba01dc0b9812d0a5e13a414283a5092e) (ReplayFast.packedGroup 6 0x21fc4408d631abe38e480f820d284e40543e485e9114a4b24027801a827b012c30d80b181620392062c2cb259102c609b81490162031405481d710aa2cbc5918b27165a31c46878e39188603ec02587470faa2084026805109663f14451876d110621fc4408595148206ec5428575211208fc434860e81f704840d540c580960134028813709660034062813d010a4c6429182eb01f502c6058804a8377013402884b30a0213d41674137809601442978d9d0099012e04a804d00a212cc2528083037600340258727029204dc0ee8b97048a06e40db8c80848b382441c8192826f013409b8050847f014408c8a8d0cfa168411f8789211108fe59c804d00a212cc006867d10da168444e887f2111038e090815f11de33e40718d7e8467164c7e2868706a908a61b5857f0fc506ee02680510a5e12cca25809481c30dfc0c9404b80960252061c5c1280a2292057c4f7023a2ef2025c04d00a212cc057804b020e141c1dc8241164a2cbc5938a9317b631c471c8e9b0aea2c6408c85290a46360450680530b3e170433e404b809a01440708cfd165e31c45048b2517b620840dd808309662484061857d273a012c17d833d044a01a403a8081098e150c0d58bcb01ce158c1b4404b831605241fb8d5306fe012c0c981ad0345089619e8337010230120ddc1bb0105081e28381d9877232320ddc0510856013409bc4b319fa122c34640e1809a0144259852f2895035623882bc815f013422d805081470664436407ba84e4054436405d89664e82028c04d001a00bc25b805d00f601440ae893f033a0bcc2c780e50622022428e8e7b088a118405180af11de1be43a388330eda02b45748af315da2bac43f8a091abe38e466a8a750c1217ac4528593047e4b22057c04d005e014403d80e501120034179898524460352051c05102ba003449f80a30b1e01ec0ce83111cf6118428e804d005e12dc3548743110250d4453808c814701ec028819d005e017402684b7001a13a405780890eee028c5748af315da2bac6b18d5f1c72407c10694270bd21f2458c88a501aa228c0278ded0f72006a057c0e500a300bc03d805d009a12dc00683b910aa2c945978b271412350471c8b19114a0354451887f015e02242f486090f92128419e85eb00a206ea057c02f00ba01ec02684b7077221545938e3911462c645968c431646343c5978a09001a20842a6874702521f54113876d19aa16546f4864f0a6e1e7c03e8c4680f701ec04a40a3a026387412c407b801a250402e804d005e12dc1dc80a30252208c4268b271c7204dc02e83b9001a028c0948823109a0174083804d005e12dc5938e3916322c945ed83b9114a228c03d887f06aa0b6434587a10c1d028e02e83b9009a00344a0802f096e028c3938b5d10a9028e02e83b9009a00bc25b81070106022442a8fe103b22c94597807b177e358c6d5942703f602ba03dc04d005e2c9c71c80d5096e229458c805d0772041c5928a931d3600342cf85c125920b3c27d916e80bb00340b6805d127e01ec0ce858f0622154c2268e7a80f7025402ec04d005e12dc006805d00f6028c094882310a62c945978b271412350471c8cd51632229406a88a310fe038404486090f922dd42f584570377164c964859500350386026802f096e003402e807b014604a44118853164e38e44518b2f141233545968c431646343c0b687470faa1db437c8595040e37a409d8656814700bc006805d00f6048402684b7257e1d2c3ba8e3d15d22bcc5768aeb110621fc4408d631a92314c6af8e39114a028c04486090f92083410781cd032a11643478cf925921be411f40a3805e04840b6804d1042212c263824d1d522a2c04f908901fa183c09d868f0cae083c03885d480f704840b682ae80bb003402e84e90eee2bb4629807b15ee04a203dc04d005e12dc02e84e90eee2bac71c88a310fe03544528b1915da357c5798d6315d200343a5807b0112407c3e49013041a509c96481cd047d01ee02e874b009a00bc25b84e90eee2bac71c88a310fe03544528b1915da314c6a48ae9177e0034410884b098e093454590890b52183c81a886b0e2608c403d405d809a00340b6802f096e250491f858f09061334222805d0252020c411808916ea214c5938d411c7217ac30487c9114a164ca11405d82da00344a0858f005e013491f8483099a118422e84450a3a12dc041808900ba20843ac80e10146045411881bb121a2de48458a3c8377003445388e6822b047451940a3801a05b491f851d1282163c017804d090613343ac8083096e02b443f80e101120174222807b09ae24345bc8b8116f6358c6a08e39284e083c106901f0f92436c4528269047e2cea046d173114501ee62c851680bb013406a8cdd1e71013602e800d011a05bc026908f0a5a028c03d80db10661d1c08a817903ba03940a281bb0aea29b45358a731526317c6878c33054e310c5e9903115661db43ea8227110616544fd8b63044a22d43c5870d05121f42112c833046506ee051804d011a05bc03d8747001a036c847850109ea06ec44188811466089c5738c330449089e14b876c844b0034026808d00f6036c0b7908f0a0213d40dd821711020394051874700ba20cc2968ae915da2f6c6a482c8842f1254272821683770134046816f001a423c051807b00ba04540ee80e5028a)) (q (ReplayFast.packedGroup 6 0x38e40db8b2f18e225d45928c2f17b6142c18788e511c6229c2be8497096a22640bc81bb0a3a3b340df85a701f20bec2e28ad4837700343b0892903dd06de00687610aca05240d282bf096a228c43e892d184e20fc27888c280a7014c04a41258a160c3c7108577003629b4537810301e230bc61c88e31ef622c46e14053800e014c2598083006e212c5978b23164e25d46388d0f1c72465c09281b70a5615d40ad84c3042a097448a867c824b001c01b8125109506de003805301ba020a0bdc1b502cd042601b884b164e38e46a08b2517b6022e86d808a81bb00dc4258b2f18e2369c2598b271c72465c5918d0f164a2f6c6cd8a5901ba0bbc282882f1b0226444f6817b029606dc33e874f0b420ad41c98519021106de01b884b165e31c46cd850509660bbc52c8b271c722c8c6878b250eaa3f145f588a3056a233444282c282f723647e2414b806e212c5978a09164a2f6c40486d105b214642b182df179604f603a833e80a7014c04a411591ca238c4318f3c80a7001c029852b017700dc4288b2f18e24c5c0ad8007006e2144597897507ba0f7c17d817918e202ec778857481770d7c0e2405380a6025200dc4b50aee29b45378bbf17b630e471c801b03f6022e08c88a280a7020c000c0070002142401b884b164e35045918d0f165e31c45928c2f17b62a4c62083f5191a037477a8cb70a4228cc506898100c6018447280531b9a12b40ab821480c7170c261808b27f100060038083017604840008063014f0484141820105c6029a031c03710962cbc63882ef164e38e48cb8d411646343c6b58d63164a2f6c69f8e0b0c12228c4528beb022a04f42bb888911b2018c315413d9b02327c0a8813c80c7073c444888700c60824307874f19320e4a08cc625110a18aa08ac52706ee28cc64f8221056a06cc14a8208817700dc003884b164e35045918d0f165e31c46b58d63164a30bc5ed8bbf0a160c3c80d88e511c6219405d81190aee127408a8231003622c4138810301e2344c3aa8d16822b21941878d1b16ca045407381db027604f62618137842a373208cc5210a4e0ddc68d8b65022a039c08180f103b6445c64f813b04e2171c1488656822b0034a0180d5116d02ee01b850b061e239443284b50aee0bbc0fd86090a4e045407881f6809f14ac620404788662c92003c00d1276011c3b08219000e02b404a802f010602242ab84b7009e05b409883b90582363c0e581f2809f00342ab923e808f00340178007015a12dc49d809501060224058804702b64dfc24f80bb02da0ee47f08d8f164a2cbc5498bdb1ac6509c02740bb801a001c056802f1276025404180b1008e022424f815b096e163c91f851d0aa23714222846108ba0c04223810707723cd46c784fb165a04541b1822f0ac6260a056c00d03123f02003c00d127600bc05687610aae0254041803710962c945978b271412350471c86091a7e02ec10c8119096e02248cb88a317d634746ee8d6f16ea21f44458c27167a27a44538a411596001c11482de8233003449d818912dd02b604a800d1276020c08c804701590466017803710962c9c6a08d3f0c122c8c6878b2517b60c3c058815b042a130c31580f112c62fdc15d91710cf902c600680ad8aaa052c188408d9a863472042c3a9074e125427284ad17a901464da82210c31013e0838f03146a01362cf85a105b1012e3ba8d430f9100b61b284950759006e27b8c96801b013402884b30096006c296874710660234056888310fe2204006817b114a00b42ba8a6d14d629bc5398a9318be343c5018c4321061f543b68595010a2a5c8dd886901023d04301402d801a012c0468051003614b43a38833009a12cc05688811106140427a91fd042e089c5748aed15ce2f6c6a48c3305910036026804b003620cc3a3804f005a014429684b3001a04840af83c11afe0d7c16280b115e62d545c0876d114a2acc37c82ec816328244ba833f07ba01a409d80fc811b00b4072408580a2013400d84b3001a0b3c964836109ca4fba027c051009613a402683d5003500b6028804d0966129400dc1370096013402884b3001a02c409e8161003600b40ee8747009e021428e89fd088a06dc08c808d02f62294451887f03ae2ba45798aed17b631c46af857521b613d48fe8217095a185438a85ad0375075e3ea876d044e1be42ca91fd19f24b242ba80e714da2a4c5e6417b96aa2d4c6388c430aea089c8fe408d80a204f40b0804b009a12cc016813700361d1c00681dd010a14744fe86a911023984340808d10e6266a08cc04b026e04f40b0801b005a00340ee80850a3a1d1c02680b100a212cc21c8883114602b40468b5116a6209c4168d5f18861f543b68595116a2d7c5218af5021b170c04dc5430bc502160a480b52306026c7508146809f3f1c0c980fa805b0134058804b00a212cc00684e90eee2ba45798aed15d62f6c5048c711abe38e445288a31632220c43f8065021a162c2be8119022e2ce44fa86fb21b60c54433822480370134058804b026e0144259808900360214016874722021dd428091fd15e62bb44da82211ac6357c30c402d8162006c09b804b00a204f40b08149009a12cc00681211f8e03f47598d7f1e5e00b41958da90e8e003c42b8ca900b205ea00dc04b00a2013404484b3001a13a43bb8e3f15d22bcc5768aeb1106) (ReplayFast.packedGroup 6 0x340148937000e000404180dd1265012609080fd00d2064c19f837f1db900060068083005224dc00089328053025400680530052001c02487271a6a06dc5cb4055a58621b2024c00d000e012402980290ec2020c0528055025704ac0068761287e4cbc0c08b971a6a301c0f593a71986524c60984e68257214c5978c710a3a162a02ac00d00a6001c0148761010601240528853165e31c44ba8b25152605e402a83b9020e141c1d882c502d204ec0b18c6f283a147412b812b078d05a60068179046e069c7664055801a001c02980290ec2020c02480a500aa04fe0cf81271d1904ae3e2835680ab00343b0943f00aa1a02052c00d10a62c9c71c8b2f18e2358c5928bdb096a229445193a11e8601942be887d0a3a147c6138d1b19862ce40e58209033609a413287c310d90126006800700521d84029856502920afc16080830396029425a80490e4e09241258d350d7e1a04341812301122dd44298b2f164e358c6a08e39041617ac3e48fc508aa3c246a3886c824700340a4856502ea0a3c0c18121063241c41fb883f071d01260068053005202942b287610292020c16081cb000e01241e88cb4814b00343b0856502922112024c00d029215940248179046d012600687610aca052416082bf040e012421f82e1014a094a024c1490092048c147844303e207fa014c0290129033e0068e711f3100a6003802909662624067405d800e14ac02e40cf8052001c2598053019e1c9c0418853165e31c406c80e102d215d40958cf902f604fa095c501025606fc8fe413f801a04fa0dfc853164e38e45978a09164a2f6c25980e702562cdc0d7847d076506be1dc823309660cdc165942082d3014c06780d90e4e001c29381bf001a014c067802901060364070800710a62cbc6388727096615f41fa91fd025604fe07e8cf9043a0b5a095c2210772214c5938e391646343c5928bdb01ce060c119803d035e1fcc5e58151027d03860068727024233e40dc81b51efe059c3c3821d01f903660038727036d033e0148007096604ac041885327422cbc593851d0a4e28246388e3900ca15f41bb850713f2033c0b480e102e1033e0068007005212cc0418853165e31c42be85072742149c290806514662c9c71c8b231a1e282428e813b02ce049c10a84c3019e2b1c06c868307e63dfc3504171801a12cc2be850701fa07fc01e8169190e05c468488410f320894583831482e30bec1929177044905a600683f71aba0bec4208799044904ae00380290966020c0448b7510a64e845978b270a4e358c6388d41203e4c643e48c0481b300341fc81691815033e17d83eb1dba0cda031c563019d00a604a8053000e020c095852b10a62cbc593897518e238e498b802902b64af41ee800d02f21c9c1af806305f6071407e8cf902e206e406c8f7f043e1e1a0e2c00d05f605e408d80d9092e396c8848f9a81b30d4c76188ee80c704840de924f01b100a6003852b10a62cbc6389317164e35045918d0f12ea35ac5928bdb1ff2019477a857909ee045c6c08d1b12fe28340ad806307ba0854014867d05321704117825f01aa0de2095c00d00a6001c0958727036e05e4053810f17f615842628462821f043c0dfc167024e4272087c00d03b6043c0c1831907ee342441f8fd7071d06de4298b271c7205fe25a8a048257001c0418853165e31c477a8065164e35045918d0f1ac62c945ed8a93177e06dc09583b925f6041c28382110a420ec44c08d1b02fe167c2e080630cf904ae0bc81e1025506de0038ef500ca12d498b857d203e14841bb8bbd03f6327c64880f102a21c4c09fc21509862b1a06cc0fd19f203645d6946511d104ae006804917f606ec0b3812705c604fc0db812b06a506ee0068bfb01fa07fc18c88f0809300345fd8175030201241bf88410ba20fda0dbc3f3181504fe0b382e326ad01be0068bfb00c2059c171835d06ae333c2654061846a03f2029c05300c20254003876f165e31c4a34800d027e001c041806f024205dc0978b9726663a648ff824904f6064c7044177801a1dbc5938e391a822cbc50484b301122dd430487c91c163c344c282df1806411209fc0070ede2cbc6388da680df0034003876f164e38e46a08b2f18e21d842b281490106369c09f806f018d04fe00684b301122dd47e288a30bd60b1442f887d0b2224b43d7884081f300343b0856502920b04003876f164e38e46a08037096604bc0448b750c12436c3e488a31c1630dc6ee82df08fa45ac18a4061812a014c003803700c2142402d808304822c945978b27177e2a4c6178c711a8238e41668d5100f203e42ba8497096a05e49d540f9801a147428f80c902f2074a064c6091a7e382c6b940798a1200dc18781070e0a2024472865d1e060eb403c905d10ca1bc4064827480b700340038509006e1d842b28149057e1dbc5928b2f164e2a4c2198c711c72016c12484b502ea15d470588a30c3a11e416d898e80c3003401b80530ec2001c041884b164a2cbc5918b27185e31c46878d411c7206dc07c813f096a01dc2ba8e0b1a7e228c3048d510a3a147c43e8d811a36309c64f88a702a6158c47186550ca61aac030413f801a1d840bc8b97027d01de01b884b164e38e48cb8d41165e31c46b18609114614147a1882f136a08840d9817700ed03e6006800700a6020c01b884b164e)))) (q (q (q (ReplayFast.packedGroup 6 0x2194a0c88e48053001c001812102e6020c000881d102e12d46a08e391a7e18245e580b902a2158c0ba80fd00d602942bb802914da08b405e8bdb1be206f2052c001102614741fc80a30e4e293c0de40a397d6382c1da40298aee29ac6698299053e07443a786470c1a178a001c00d0002000c00dc93b104a02c2001c001000612dc4128817103a081c01484f70a06006c2938377177a28344608375098e1cdc5928b2f16462f6c6b18a090146013405285c104d203b456340a585b20d543228f1f0a6201c408940a384ca027403881f880372ccc62884c7049a29b45358a6f177e334c61c8a03003500a640e8817104a12dc98c8a6d14d629bc5388bbf19a630e45018c530e6e0b9c42a88c100360ddc0cc802904da0a3410440298bda02740388028803712dc00d809d01462f2c11790270e2651fa051c07d032e0cf44889400813b040c04e401b896e055c03881cd284e20dca3e82a08007003400088250006081c6b64003801a00044128d6d010612d40008817104a006c27b85030146131c052852706ee02bc42a8a0d00060014078815116460dd408940a5a81a2152051c81d102e209435b88c115ea04746c08377141603c411781510ac6073c1ba897a8037006c25a8001103a3234263824d118215f459a8a6d14de2efc61c8d411c72407c69f88a5179603c411780c3014609b200dc0010106142c1878037096a2f9443088650d6e23041bb8125003603c400e408f8962022401b8855165e28248714079a84e0504019405d9a3a0752029c507020e0eb426c83b10f160b4c3878377019a454a014c271051a0812003c00d05c60b9417081671082262a000c09500ba020c03c8007096600a40008853165e2c9c6b18a091a8238e4029842d011e1c9c0908cf9009e34fc0ca808916ea3f143e4820b006635bc68e84571359023e006800700f2014c041805d0ec200a449980a50255017604a807900ba014e006800100f2001c4298b2f18e212cc014893303162e7406c805280f3003401489330002001c0b7818f0772213c5938e3900f2023c393811f02fe0a2a047c00d00f21d84000816f031e0ee4041884f164e35045978c7112ea2c945ed8a93000e05cc01489330a0e041c646901d1aa23c0ca1f8131265e013428e8ecd088a07d411e4079800205bc0c783b9109e2cbc638800702e600a42958ff9262e014e08f804f801a24cc3938cf903723dfc7184029812a0034029804f00521d840038083000201e406e842d011e04bc5cb8e09030e09140d88e9880f30034003800100a61dbc5978c71164a2a4c01b84b3009e00a43b080830aca05240c582c10a12072c38d85750176031c0f481e70e4201de0c18e5c80a7013c0148007010600040b78173031e00dc284884d164a2cbc5938a9318e2350471c82cd00a605e431893aa80a700346a884b50c1215d4705851f1a3636045198b47193e00742e69044809f02540418007000200a402784b3061e142c01b876f164a2cbc6178a0918e2163447188e50aea13744328053085a35446c08a3313da052c08180f1193e0b7c97e4053801a10cc0c5404f8a1605bc0b9818f006e21345928b2f177e2a4c6178c711aa201e2014c0070106000401484b3009e057c0b088050a1214ac2ba8a6d14d62a4c11c8c5f0e36056c518404f8052001c000876f165e31c48019469031500a60038001031e05bc0278172800300340038029126624dc01b80010106212c5978c7100a601dc06480dd28d2023c09787830f0a0912047c00d011e06d40cf40dd896600dc4258b2f18e228245928a9302ee022428482cd1ade267c28f85748193003403b8029126e001c02984b3010624cc01b884b165e31c45048b25185e2a4c285830f1aa215d4472851f10ca28cc064901d133e01d408040c9801a00a44998937006e020c4258b25185e001c285830f11ca219403b8b2f18e2014c6a884b30aea147c6c089ed0b1a2824084810301e20b7c09e8c9e80ef00340148937000e014c2598083126600dc4258b2f18e2358c5928a9300021d842b2814905820afc0e5807701f20924284871b0aea02ec0f381930306051a05dc00d006e212c5938e390966465c6a08b2f1ac602247058c37041635d457c81b32016411203bc00d0ec205242b282c103960afc65a81e728b2037c0c984330359014e0068083000200a449b8933000e014c05d80770192058c0cf8183036a18e2064c00d02f21d8412a81a10f0a084a03bc03710962c9c71c8d41165e31c45928a93096a01dc28482cd1aa215d428f80c880ef12d401b884b164e38e46a08b2f18e2048403b8d510aea147c06480b902ea04fc07e40bb801a00a449b800700a624cc01b884b165e31c45928c2f15262efc00087610a16354403c8785191a04fc12a80bb03fe3b342628b2a817705e412a82c1057e016e08881ac80a700340148937010624cc01b884b164e38e46a08b2f1ac62c945ed80010ec2001c2b2814900b60afc0d284b51a7e228c0298121049205d41474053801a15940d284b50ec2052416081cb061e046410680e700d20a3a000c00d005224cc49b8037000e0004295808310962cbc5918b2712ea31c46878e3900a612cc2ba84f90a0a056c2618ced042a097480285bc80a700340038029126e000429580bb126500060068029126624dc01b800710962cbc638800128d2) (ReplayFast.packedGroup 6 0xcc59e8459177500660068019004e1554018c8250089009e0068001002e12dc0048019009e13a43bb8aeb1c72229442f87491c7a21f45798d6300622bb46298d49126a010c03e8055102624b43b3867f004e23ba02ac00d00021d240278935056a212c5e5824d11de1ee4442864f0272009a021c001001a005c25b80190012013c02187491c7a21f4274877715e6358c0188aed18a63524574893520263ce41078837284e065c3cf8c9100aa204c40e89271116229c59e8ac314810156425864f098e11c43dc8d68809f003449a816d0242163c188855108ba117c04340438002005c04484b7001213a403c877715e62bb45758d631abe38e480985e90f92228c45287b900aa00d200cc0430002006400b84b700124f0404494330a42149c05d404598220002021c0010032005c25880090e922f2496e8af315da14842938d6318e23524629803126321cdca2287a908a2082410781d1052601f40218851056a0aa2021c8170d6e35a409a8bca8033000400b84b109d232bc8f387770a42149c2818aed18a61cdca2280ea8013000400b850d0012067401b877715d22bcc5768aeb17b6358c6298e39096e2fac45188a50062212c3d988630032010c35b88c115022d0c01a807d0c522f2c2d280c0806b003425b803480870034000850d0eee2bac71c8e9d096e22945768d5f15e6358c5738089008618242f588371e72083c4a78c9919461cfc2bf88b114a10066000819d006e14343bb8aed18a6212c5758e39096e228c3d98af31ac600c45f58ae917b62efc35b8817013a1e3c65c83550c520064664403180e2504a004c001002e12c400486e915e631c4177803101ca010e00086e915d638e45768d5f15e6358c0448f39041e465c3048e9d192900c61118000802f005c0568001002e00c429584b5008604840239225262e32a42d6859514e21d145638044808f00340504043800213a425a80310a561d245e4804313a22bcc0728d631ad6053a021c0010e9213a4a2e4031831e001c0218001002e12d42748bc915e62bb46388c53006238fc635805d100e214c23887b319c100c600683aa805702ac0c7826300dd005e000850d012e005c00084b50a1a1ddc5758e3917d62bb46a48af31ad614ac4e8850509f2056c3a4870d1f2a510c0e78d1b0f1e22944188136802f02440008017033a0004003814d1a162f0c30d821a802f000428584b5188a2f22004c03b0003000404a400380fa3fda000c001104a003400480030002204c2b2803104ae005c018800d005500c6006800300121d842b281490582079c0f58e9903063e9a015c0470481005e00680090ec2000c2b2814905820afc000818b28c6064c0d64009800220940044011867a0cdc00b82de80130034001800907720044018893301061c9c1208b2700ae00ac165854324ce2b32015c00d000600bc0008009002200c449980830e4e015c2598241164e38e45978c7114122c945ed8a93103a205c1dc88c10f1e2cd401584f50a02013c68d80e7046621b40d7847d113900ae2ba852106ee0b1c1d4802b0761015e0068173021e156c029ce5b038d00c6001802f00120ee40008509006212cc0298855164a2cbc6178c710aea1484293804902d6443c2eb880a80a700c4001802f0966002428483b9000209045928b2f185e08e463885750093205c46080a480630024001802f0a1200440008241165e2c9c6388e3905e2028c2ba402b81e63b9a014c4ad17960d9c1d640118106000c01780090a0e0ee40008241164a2cbc5498bdb18e24bec65b8053118100260068003031600a4004893301c10026001802f031600a405384b3000200c45978b27141238e4024816700222fac40b881d14ee279c0188b271c722cbc6388a090966228c74e80a305be15d4004833680530004001881d102e020c0178029096600ac02b84c7049a338402e8a6d14de2f6c5018d411c7229dc59890db114a0274047886d176a164c2f1863d0715023e21a845728020cda02ec06506ee15ea02bc02f102e21545998b2f16462c9c28e85210a4e28246388d411c7201941bb89f9141a23041ba854300ae04ec0b3801100ba01d460c405d8a42149c519809d0225015e017818b28c6064c0b8402b9b4e30fc0184029800605e400dc007031608ec72d84c506fa06ec0938c0a800700340008003003624ec412821880370004412800d00061d8400088130aca052415f84b50036020c1258029077209045928b27185e350471c88a310fa1ecc496892f1266229c461850911c61f343f585971aba01740448172805300343b081490aca0afc125824901060b0400088130242062c07e812300ae02cc249802b0c7224b200dc207001a000c3b0856502920afc00088130316518c8ad8d5c80070034000801b005212d40008825102e207405c931918a2280429080030a02090414380831a362cbc59389f9011228246a087e8800700a405c8c510a42280498c8001104a12d400181210316020c047808901771ea422884531c3502e60068001103a00a425a8a6f14e230e46a08e3918a61cdc46080831686022479c9044805300044128028815f088408284ad03660b52014c00300522c9c1208090805300340148003096a38e4452885f01221424499872711dd00a60ec8001103a00a41268c8c805312d4014895e814b00342908b6106ee)) (q (ReplayFast.packedGroup 6 0x16944b1839300e20262014c00d003212dc00f83b910aa2c9c71c88a511462cbc50480031a822c9454980891a3a377469f803314ea0cf4250847d11162cf45a28ac9145a21b427e8028803f00040068019003e12dc007800901fe24d428680370c3601444128d8f003a2cbc593873b0e82282471c88a3114a3a745f58863002319f456389f1168a3fec008401f801a00240078557003e00860ae90bc803f0004274800f00121ddc5768c531aae04a48e8800d0002011400c84b709d21ddc5758e39114a003c5768c530d2e2ba45ed8bbf0012155c0a48129006e2fac431884b1182518c35b89c9013e2a0407e80e7056e0d540268563003e169200ec2470001003e000801d003212c4010800f0a0200fc02185251e86489496e8a6f0b5a16543a08c391c7219f445189ab0061010e000803f0042003c27a801d003200248fe8cdb07da2bcc02185950486012c03e807101ee12b45e5815300c5012e00080430b2a003c01091fd0b5a2b1c1f68aeb1c722bcc5048d6309ea140468d8b3900321424258820d14ea1ad413040438002003c01091fd07da2bcc4ba8ae917b62a4c28084f51b0200fc00c804300fa01c407b84ad17961e6c39781531eb2338441883da80870004007802123fa0fb45798a091ac62ba45ed822109ea140468d803f00320074258820f14ea3c34784878f0a6e1e9a01fc00d007e006400780210a0213d400484b101ca0ee41208b33164e263c23c91a0807f000400c800f0042140427a8089008616b42ca803f009628cc7a18ee11309012e00083ed011a2b1a01fc00d001e008428084f50a1200242b2814900aa20f40b08931007e342493084910f8e225a007c00f00ae0394330804a80af000401080190962022402b820f1c3626fc61c84531abe2bac3e480331a3a1ba41fe92c880af000400e8121004206542288cf90df248942688042801f0004006801d0242008400480190aca05240c5805101fa0c842ef883d1a120164585800e8087000400c80890962010a02ac001001a006404484b1001209049e08b2f131e358c65d4051801a00242b28121001200640a4818b01fa027c049837f04920aca021c77715e62bb46b18c711abe083402184770af500c623f900d0419008600080190062440439d874123ce16b40728019096215f45378a03003a02240108708809f0f2404240438032022400e84b100120144519403f801a00242b28149107a05846ae8d0917fa40e405a848f057100ee006893101c500c61588000803b0004274877715d638e45768d5f15e6358c00e8019096200c428584f70a0603940448cb51c7e22943e4847f27d601ea00ec00109d20064258877723ce32bc5748af315da042c27b850317b6358c62994450e6e03ac23b820d041201f4038819b04ca035453b878f14f2258c2d2818c803300340048019031200740008019007602b2013c001001a1434472858d11c60d3c4328863158e2d8c4f782dd07520d849fa401d927225ba00cc0010032009c25a80090086013c072803f15d22bcc5768aeb17b6358c6388d5f1c72015428484f50a023d0c8fe8d1b19b626d41108b390c3201cc00e807f095a45b40a9856312ee090c33d86790b2a1bec4524055807e2bcc6b1804f0012010c25a812100aa01a40ba820f0492426a02ac12102de04b201fc001001a013c0b78043003200241f686e90eee036c49880d70df247f4235803e809f00240218019004e12d402280ab00962bcc5768c7118a615ec0e1818f02a9012e00084b500120fb43ba80e907fa0b9c3a0867d165e2c9c4db8d6318e238e47a1857b0a3e0fa2022c61b0001010e000800d0032009c25a800909d2141c2858777031e2ba45798aed15d62f6c6b18c531c72355c023893101ae412c07280e703fe049c766901f007a475c01a846b0886225c45d927f184e239c34e91a8806b000428184f70a1613a45de8ca517962cc42b1838b0b26150c24040198002003401384b5001209ac01a816f220215f439d874114da29bc5398019152630e471c8c4307da1ba43bb80e9166e24c406b86f90cfa26dc4d5803f08d62294a458459176a2f3408281b2807f003400481a9088500d600084b5004e09ac004803101b63114374403180620002015c6570e1a0dba013c00d001215940a48173004e00ac2838509002e1ce401a883d01ae0a74684403580021dd45758e3915da314c5798c7109ea12d498b83d304f900c62748e43000100ae00080091c8644042748739002d009e00080090056186c00681730aca052441e90ff046a4d4200cc001020e13a43bb8ae915e62efc6388259206a15f42bc8ac70936482a00bc00d02e605242b282bf0492092c09140098002005c00c819d001212d43a48bc9195244045798aed0a4214ac2808d631412357c0728089065900660008017033a12d45e48af318e2009ca238018804f00040068017033a2f245798c711ac62ba46178bdb096a002428688050a120e0447282ef13a221944318527087628cc5af80270e2a00fa013c001002e067425a8009020e02ba00cc00d170e005e0188001001a005c00483b918d6143449a80b0802f000400483b9048231ac57d8b2f165a16b42ca874518e2310c18b867d140247f407a40098002005c00484b7003206740728749179202245c98e3d210a2bcc576804b0b8a358c6af8035041e) (ReplayFast.packedGroup 6 0x5a00ec003000200243b68aed1a922bcc6b58ae9185e005400e803d0b8e060c328817d193603bc005401d8002000c3b68af31ad62ba45ed8015000e18ac07380f3020a05f46588c9f26b24b9c14d40158022039400080090006001c083850709d21ddc5748af3177e31c413b801b002a3fe47a1806520b615e466d851f00d9006e6cd8008802b00040048007020e141c274877715d22efc1398c2f002a138c382800a802b000400484e9000e041c3bb8ae90a0e2efc13b8aeb1c7200542548459114900560008009001a13a400385070eee2ba45758e3915e631c400d8577002a0f4c4c740158002002400184e90eee2bcc63880070a0e15dc0838ae9177e09dc5758e390a4e28b459e80c30046005488b401b800200240068007020e13a45ed879b185e127468d8b6500162014382804d116d002e0068011170d001e0008011000e1be428684e90075001e006801102be001c005801b0242006400e8931016e35fc199827f01be3ad200ec0010006001c00d801902420044072815f04fe33e41248617032606b49178e08803700040048011000e002c072877715d22bcc5768aeb17b631c46af8e39003612cc86d8f430afa2ef408b809d167a00d404080228037000c00680110036001c072815f02f23b3c8258ecd008e07fc0658111024e079c8eb81ed0bb2019c129883509da0ef200dc0090002001c3bb8af318e2142c2be8001000600243bb8af318e2006c2858ae9177e125c00e80e703fe09dc0f38184803b000c0bc82668037369c004400b800600340af883d0aca05246ae837f06fa064c07d82530345001e004800d0022007c5798c71003a04840039003014200240018001003e2bcc6b58749252a08b43994007801a00040048003003a048400f8aeb1c721d24008883d000e12cc451887d1f8e002c0c9801a8017000c000800d1496002c0e092ef28ca246a011c00d15d638e45768d5f24f5001e001817902be048407e800700d6072200ec0010012003400f8aeb1c722bb46af8d4915e631c46b58749002200740ad852b252a510c80191cd00463b3c49880e5004e15dc02381ff007a00ac235847f0886227c45d885f11cd00ae00480030a062ef464889b50a3234e40f140278012000c254849d1b0228cc4da80250a8617ac2f180410b86078a012c70d240600aa011c00100121d2400f8af31ad60074295902715da35240ad870d239a31c44ba8ae9185e142c2c68577095212746c08a0d19c20de441883e10f7a195a00ec00d003e2bcc6388011075600246d38003001a20f40af8007003a396c2ad837d1afe44dc0ff401d800608ea008c0030002011405480110a1a13a40188001003a0ee41f7401d80060024000801109d21be402280a9024206f467c822d036a00643a4801b252a27846698c5315ce10bc173401b8316059c07e401180060114054801b006e00c40048023104a00441dc8851165e31c44ba8a09164a30bc5ed8a93008a142447282cd1aa2219400e84b30aea147c37581df05fe05648e78336803b0024000801107721424011882510a22c9461788e5008a2a4c5ed8025020a2cb4621801d0e82009a01bc0090002008c4128011077221445968c43165e31c428383ed20b5008e00680030012006c02280a90aca05240118019018e017c36c822b1c12079c0c181db0992117467c827f0d3609245f1402380120034000801b00220ee4083803906b1006e00883b918aa007a008c003008a02a40088023003600c658880308037006c330801e8037002400080030046048402280a901f6062c00d8749003e03f42598cab15da059c0b2851d18a63834527832e804700040048045004600dc6ab8b2f165a31c46218f4307da07f201bc003001a00040548565029206ac0c580510346034c39c8d6104a6204c78e4023808a007c5798aed18e2314c0118d570035008e1f880088037000c0548003003500460018009000200340118037008a02a407d88250ede2cbc02484b3164e38e45048beb114a007474e88a310c61cec3a080108093000c090818f01a100de05f801e8047000c0008009008a02a42858049006e1dcc1f6873900a2008c82d4051801a000c2b281490356062c0d1805b058100de0048037008a2bcc5768c7118a6369c6c78003001a063c054856502920182024c037003e2bb4629884b001200042858037003e2ba461788e510ca16345798c71177e212440e881700921e3c2bb849d0802346a025c003003220e40c981dd17fe3b4c72d40439cb6092c4b04019800606e400c403f801a4712019c777000100c600181dd00420064704402f8a6e0d941c98591072d00a60738183007a18aa010c003037219fc0ee8e610489007e5eb8000801f000486d876d0e761d04007862b01e60aea00cc003001a06d48d4819f279d003e2f1863b072500260178003801a002400785570042003400c84b7001e007c1dc8855164e38e4452885f005224d4867800d0002006400f84b7077221545978a09001e0024014812919aa24d45938e39114621f44528003165a310c5928bdb1526155c3b687390e761d047758c2711720f1c3d8803112c60d8c079872f0c5100c633e868b10ce0e4c29b878e805300040148019096e007c1dc8855164e38e44528b2f1412000c5968c43164a2f6c2868beb10c61db439d87410cfa2a5c2e58a7f01e6))) (q (q (ReplayFast.packedGroup 5 0x21b2013c0090006003400880070a1224c400a85650292031c010872d283d007e0008009001a00440038509126220f40b0800b09661d2400f8ca915d22bcc5768aeb0a3a149c5ed8a091abe38e48fe90db114612b443e81192366033c1d09142802f0004001800d002220f40b08015000e005c28680230aca05240ee8d5d016a40e43c98ed88047000400481430015005e0008009001a004441e8161001612cc00380170aca052468482fb003a1ce43b68af315d628246388e39066e15d445182c708f2263a00ec00d00060524008883d02c215946848d5d002a001c83582bf058210f481c81e704a100665748af3152628241d6833d00d2187200bc0090966311400f400b80120004003800b002e13d401180010006005c2678e5b02f2005400c846d17fe07ac0f381e9245e01da00bc0010012002c0148007002205bc00a80170a12035c00e87490a561dd46548af315da35ac6a48d5f004e510a00bc0090002002c00a80170df2143402580238e922e246db4017800200240058029000e00440b78015002e201406b8b95003b003400181790039005e00080230e82005a014c00d000600440b78179002a04ec0ad82550032060c08d81e71ae22ffc7668e5b049607b2011c00100120034001801102de05e400a80170e721d2401180d703ba3b3402181e48047000c0008009002e1cec3a4800b002205bc0bc802300562dcc5b78b6d18e22ab471c8d5100523734452800900060004008816f04aa04cc00a8019028a367c0f582a5245e0a02015c00d0229008e00a8019000e20ac1b280231b9a23945b98b6f143a2ab4016802f033e1872011c0090a4a22546a84017800200240068003001600440b78179002a1db45798c711b6e005c06b801d809607747668e6103ca19bc4f2401780120004003876d15e631c46a88aed1a922ba4617910f11ca0094101400b801200340088007001614245c3400b801a00040018015002205bc41e8035002e00ac3b68aeb1c722bb46a48ae9185e008c00586a90b86007401b8031099e014a01bc5371ffa193a01ac00d000615940be9071030500760048003001a00440b78015000e24c406b8e61003900c600680090cf623944718865116e2d7c21d849d0545002e00080090006005c015876d15e635ac5748bdb004605e400a802902fa076c141813b0016133c2908e5b0542072c5ff4029802a00a2015c0010012000c006801102de005400386f90a1a24c406b801d97f6043a005c0010046005c003876d003a2ba457685a117b630bc6a486510726195416c85c70b8a150c2568bd51ffa002a011c00d0022001c4028b86802f000400a87390e92) (ReplayFast.packedGroup 4 0x12cc0038015004a0774014849509ca00145358a6f18be280c6a08e39114622940c885930bc61714323864904ba00fa002c009000e139424a8023002e002c2598d510aea14741608961027608b40028a99157a2d54451803f1062171432985ab0bc500160048017001612cc0038a09003e0014013401f8012282450e8017001612cc003801f07460e6403191108053003c638801c801f002c0038a991562003a00ec009000e002c2598575002e354450e8a09059a0074013c07524390096000800900421d0439d8017001612cc003880517ca37346a88a6d14de2f6c6a0800e804300040048017001612cc003876d15d22bcc5768a93141231c46a48d5f1aa215d486d801d09ca007c16391111b02054c012401f866e0c04027401d859a44441d483c9066d0066004800b15da357c86d8007002e2bcc6388d5115d638e45748a93100a3a7416686ea802f0024000800d0006002c00a80070022005c27a80230aca052400e80c70e7200643b686f90a1a24c4a0f802080330024001800d000e005c27a80230aca004441e81610292342417d8d5d06be002c259801515d6006471c88051146077443e80b5236640e200bc0010012002c2598007002e142428080270e92007c3ba8ca90b5a16545768aeb0a4e357c71c91fd1a3622945638b39021a)) (q (ReplayFast.packedGroup 3 0x240018017001612cc003803315d22bcc5768aeb17b628246af8e3921b6022c1cf84ad066e0bf48fe4003800a000400185950b5a002c003849509ca17d482685e3153231c400d40058012000400185950b5a005c00584b3000e00145368a6f1526350471c871b059a436c4518c9f152e170c44288890bc6175c33240058036002a001c0090002003400b800b0966001c00184390a3e15d45378a7318e2280c6a08e391886003c45188a50eda201424a84e50e761d040c8803f0b2641f2001c0010006008c00a80210e721d0400f8af3003231c40ee80050039007e0008003001a002401087410e761ce401180170016) (q (ReplayFast.packedGroup 2 0x3c5378aeb0025003e00480010b2a16b400380030a02142400b800b0966280c71c88a3114a003c17e8889018a0cda007c0010012002c2598e39114a35042ca85ad000e000c28084f50a1247f468d800f158d004e004800b096600342bd400f9672170c04d8bb4801b00240008003002e001c2928012800b) (ReplayFast.packedGroup 1 0x2203940048001000e002c2598017000613d4280800f000a125427283a1073a3d6419b89ff140e317c621876d001a0f5c32683d8801f))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok697822 : (runProg 6 (evenMask 217) (s697822,get4 s697822 0) p697822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h39 h40 h44 h52 h60 h64 h80 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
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
  have good : Claims4 f s697822 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2747,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z573,Z3509,Z573,Z573⟩,Z1200,Z1881⟩,⟨⟨Z157,(R u60 Z3005 60),Z157,Z157⟩,⟨(R Z719 u80 80),Z3639,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1366,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z264,Z3229,Z264,Z264⟩,⟨Z943,Z3776,Z943,Z943⟩,Z1511,Z2337⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3355,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1072,Z3886,Z1072,Z1072⟩,Z1639,Z2473⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u39 Z2795 39),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z612 u80 80),Z3538,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1243,Z1942⟩,⟨⟨Z181,(R u60 (R (R Z3076 u44 44) u52 52) 60),Z181,Z181⟩,⟨(R Z749 u16 16),Z3666,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u60 Z1403 60),(R u105 Z2151 105)⟩,⟨⟨Z287,Z3252,Z287,Z287⟩,⟨Z979,Z3823,Z979,Z979⟩,Z1556,Z2368⟩,⟨⟨Z475,Z3412,Z475,Z475⟩,Z1113,Z1732,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2831,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z640 u9 9),Z3575,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u89 Z1277 89),(R u39 Z1991 39)⟩,⟨⟨(R u1 Z201 1),(R (R Z3152 u109 109) u121 121),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z775 u80 80),Z3699,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1431,(R u105 Z2207 105)⟩,⟨⟨(R u39 Z304 39),Z3306,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1016,Z3854,Z1016,Z1016⟩,Z1575,(R u39 Z2387 39)⟩,⟨⟨Z502,Z3437,Z502,Z502⟩,(R (R Z1145 u94 94) u118 118),Z1765,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u60 Z2957 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z680,Z3609,Z680,Z680⟩,(R u89 Z1318 89),(R u104 Z2071 104)⟩,⟨⟨(R u65 Z238 65),(R Z3181 u64 64),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z920,Z3745,Z920,Z920⟩,(R u25 Z1465 25),(R Z2273 u124 124)⟩,⟨⟨Z329,Z3326,Z329,Z329⟩,⟨Z1044,Z3870,Z1044,Z1044⟩,Z1597,Z2418⟩,⟨⟨(R Z533 u9 9),Z3464,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1174,Z1822,(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2751,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z3515,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1231,Z1891⟩,⟨⟨Z161,(R u60 Z3009 60),Z161,Z161⟩,⟨(R (R Z723 u80 80) u94 94),Z3647,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u89 Z1371 89),(R u41 Z2124 41)⟩,⟨⟨Z268,(R Z3233 u64 64),Z268,Z268⟩,⟨Z954,Z3784,Z954,Z954⟩,Z1515,Z2341⟩,⟨⟨(R u104 Z386 104),Z3368,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1083,Z3898,Z1083,Z1083⟩,(R (R Z1655 u80 80) u94 94),(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2802,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z616 u80 80),Z3543,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1247,(R Z1946 u40 40)⟩,⟨⟨Z185,Z3107,Z185,Z185⟩,⟨Z763,Z3672,Z763,Z763⟩,(R u60 Z1407 60),Z2170⟩,⟨⟨Z291,Z3260,Z291,Z291⟩,⟨(R Z988 u81 81),Z3829,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1560,Z2372⟩,⟨⟨Z479,Z3418,Z479,Z479⟩,(R Z1117 u24 24),Z1749,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2840,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z646,Z3582,Z646,Z646⟩,(R u25 Z1290 25),(R u39 Z1995 39)⟩,⟨⟨(R u1 Z211 1),Z3163,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z895,Z3706,Z895,Z895⟩,(R Z1442 u124 124),(R u105 Z2211 105)⟩,⟨⟨Z308,(R Z3313 u124 124),Z308,Z308⟩,⟨Z1021,Z3858,Z1021,Z1021⟩,Z1582,(R u39 Z2391 39)⟩,⟨⟨(R Z510 u73 73),Z3446,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1159,Z1773,(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z141,(R u60 Z2961 60),Z141,Z141⟩,⟨Z690,Z3613,Z690,Z690⟩,(R Z1340 u94 94),(R u104 Z2075 104)⟩,⟨⟨Z249,(R Z3207 u94 94),Z249,Z249⟩,⟨Z924,Z3759,Z924,Z924⟩,(R u89 Z1485 89),(R u41 Z2283 41)⟩,⟨⟨Z340,Z3332,Z340,Z340⟩,⟨Z1051,Z3874,Z1051,Z1051⟩,Z1602,(R (R Z2434 u103 103) u109 109)⟩,⟨⟨Z544,Z3489,Z544,Z544⟩,Z1185,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u113 Z2724 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2759,Z35,Z35⟩,⟨Z593,Z3525,Z593,Z593⟩,Z1235,Z1924⟩,⟨⟨Z173,Z3044,Z173,Z173⟩,⟨Z740,Z3653,Z740,Z740⟩,(R u89 Z1382 89),(R Z2143 u44 44)⟩,⟨⟨Z276,Z3238,Z276,Z276⟩,⟨(R Z959 u17 17),Z3792,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1519,Z2345⟩,⟨⟨(R u104 Z398 104),Z3378,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1094 u81 81),Z3904,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1712,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u39 Z2806 39),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z621,Z3559,Z621,Z621⟩,Z1251,(R u104 Z1951 104)⟩,⟨⟨Z190,Z3115,Z190,Z190⟩,⟨Z767,Z3679,Z767,Z767⟩,Z1411,(R u41 Z2184 41)⟩,⟨⟨Z295,Z3292,Z295,Z295⟩,⟨Z997,Z3842,Z997,Z997⟩,Z1567,(R Z2376 u109 109)⟩,⟨⟨(R Z483 u9 9),Z3425,(R Z483 u9 9),(R Z483 u9 9)⟩,(R Z1121 u24 24),Z1753,Z2575⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z666 u73 73) u109 109),Z3595,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u25 Z1294 25),(R (R u39 Z1999 39) u40 40)⟩,⟨⟨(R u65 Z221 65),Z3167,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z899,Z3715,Z899,Z899⟩,(R u25 Z1448 25),Z2256⟩,⟨⟨(R u39 Z315 39),Z3318,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1029,Z3862,Z1029,Z1029⟩,Z1586,Z2398⟩,⟨⟨Z519,Z3452,Z519,Z519⟩,Z1166,(R u39 Z1783 39),(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z149,Z2990,Z149,Z149⟩,⟨(R Z694 u16 16),Z3617,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u25 Z1344 25),(R u104 (R Z2079 u103 103) 104)⟩,⟨⟨Z256,Z3211,Z256,Z256⟩,⟨Z928,Z3763,Z928,Z928⟩,(R u89 Z1492 89),(R u41 Z2293 41)⟩,⟨⟨(R Z352 u103 103),Z3337,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1058,Z3878,Z1058,Z1058⟩,Z1607,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z555,Z3496,Z555,Z555⟩,Z1189,(R u104 Z1855 104),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2791,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z601,Z3531,Z601,Z601⟩,Z1239,Z1932⟩,⟨⟨Z177,(R u60 Z3056 60),Z177,Z177⟩,⟨(R Z745 u16 16),Z3660,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1399,(R u105 Z2147 105)⟩,⟨⟨Z283,Z3245,Z283,Z283⟩,⟨Z968,Z3808,Z968,Z968⟩,Z1523,Z2349⟩,⟨⟨Z471,Z3394,Z471,Z471⟩,⟨Z1102,Z3911,Z1102,Z1102⟩,Z1726,Z2522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z632,Z3566,Z632,Z632⟩,(R u25 Z1261 25),(R Z1975 u118 118)⟩,⟨⟨Z194,Z3133,Z194,Z194⟩,⟨(R Z771 u80 80),Z3684,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1415,(R u105 Z2197 105)⟩,⟨⟨Z299,Z3299,Z299,Z299⟩,⟨(R (R Z1012 u24 24) u52 52),Z3849,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1571,Z2382⟩,⟨⟨Z498,Z3432,Z498,Z498⟩,Z1133,(R Z1760 u97 97),(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u104 Z2876 104),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z676,Z3602,Z676,Z676⟩,(R u25 Z1298 25),(R u104 Z2067 104)⟩,⟨⟨(R u65 Z231 65),Z3177,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z905 u17 17),Z3735,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u25 Z1458 25),Z2264⟩,⟨⟨(R u39 Z319 39),Z3322,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R Z1039 u116 116),Z3866,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1593,(R u39 Z2402 39)⟩,⟨⟨Z529,Z3458,Z529,Z529⟩,(R Z1170 u24 24),(R (R Z1812 u97 97) u103 103),(R u49 Z2693 49)⟩⟩,⟨⟨⟨Z153,(R (R Z2995 u121 121) u124 124),Z153,Z153⟩,⟨Z702,Z3632,Z702,Z702⟩,(R u25 Z1354 25),(R u41 Z2086 41)⟩,⟨⟨Z260,Z3225,Z260,Z260⟩,⟨(R Z934 u81 81),Z3769,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1504,Z2329⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3341,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1067 u17 17),Z3882,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u104 Z2463 104)⟩,⟨⟨(R Z564 u73 73),Z3503,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1196,(R u39 Z1873 39),Z2743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2748,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z579,Z3510,Z579,Z579⟩,Z1228,(R u39 Z1885 39)⟩,⟨⟨Z158,(R u60 Z3006 60),Z158,Z158⟩,⟨(R (R Z720 u80 80) u94 94),Z3641,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u89 Z1368 89),Z2117⟩,⟨⟨Z265,Z3230,Z265,Z265⟩,⟨Z944,Z3778,Z944,Z944⟩,Z1512,Z2338⟩,⟨⟨Z380,Z3361,Z380,Z380⟩,⟨Z1076,Z3893,Z1076,Z1076⟩,Z1650,(R u104 Z2475 104)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2796,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z613 u80 80),Z3539,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1244,Z1943⟩,⟨⟨Z182,(R (R u60 (R (R Z3077 u44 44) u52 52) 60) u64 64),Z182,Z182⟩,⟨Z750,Z3668,Z750,Z750⟩,(R u60 Z1404 60),(R u105 Z2152 105)⟩,⟨⟨Z288,Z3253,Z288,Z288⟩,⟨Z980,Z3826,Z980,Z980⟩,Z1557,Z2369⟩,⟨⟨Z476,Z3413,Z476,Z476⟩,Z1114,(R Z1735 u33 33),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2834 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z641 u9 9),Z3577,(R Z641 u9 9),(R Z641 u9 9)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u39 Z1992 39)⟩,⟨⟨(R u1 Z205 1),(R (R Z3156 u109 109) u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z776,Z3701,Z776,Z776⟩,Z1432,(R u105 Z2208 105)⟩,⟨⟨Z305,Z3310,Z305,Z305⟩,⟨Z1017,Z3855,Z1017,Z1017⟩,Z1576,Z2388⟩,⟨⟨Z503,Z3439,Z503,Z503⟩,(R (R Z1146 u94 94) u118 118),(R u39 Z1770 39),(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u60 Z2958 60),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z681,Z3610,Z681,Z681⟩,(R u89 Z1322 89),(R u104 Z2072 104)⟩,⟨⟨(R u65 Z239 65),(R Z3182 u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z921,Z3752,Z921,Z921⟩,(R u25 Z1466 25),(R u41 Z2277 41)⟩,⟨⟨Z331,Z3327,Z331,Z331⟩,⟨Z1045,Z3871,Z1045,Z1045⟩,Z1598,Z2427⟩,⟨⟨(R Z536 u9 9),Z3465,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1177,(R (R (R Z1839 u40 40) u44 44) u52 52),Z2705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z589 u44 44),Z3521,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1232,(R Z1896 u33 33)⟩,⟨⟨Z162,(R Z3025 u57 57),Z162,Z162⟩,⟨Z724,Z3649,Z724,Z724⟩,(R u89 Z1379 89),(R u41 Z2125 41)⟩,⟨⟨Z269,(R Z3234 u64 64),Z269,Z269⟩,⟨Z955,Z3787,Z955,Z955⟩,Z1516,Z2342⟩,⟨⟨(R u104 Z389 104),Z3370,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1084,Z3901,Z1084,Z1084⟩,(R (R Z1656 u80 80) u94 94),(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u39 Z2803 39),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z617 u80 80),Z3553,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1248,(R Z1947 u40 40)⟩,⟨⟨Z186,Z3108,Z186,Z186⟩,⟨Z764,Z3674,Z764,Z764⟩,Z1408,(R u41 Z2181 41)⟩,⟨⟨Z292,Z3261,Z292,Z292⟩,⟨Z989,Z3830,Z989,Z989⟩,Z1561,Z2373⟩,⟨⟨(R Z480 u9 9),Z3420,(R Z480 u9 9),(R Z480 u9 9)⟩,(R Z1118 u24 24),Z1750,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z2861 u40 40) u52 52) u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z647,Z3587,Z647,Z647⟩,(R u25 Z1291 25),(R u39 Z1996 39)⟩,⟨⟨(R u1 Z212 1),Z3164,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z896,Z3708,Z896,Z896⟩,(R Z1443 u124 124),(R u105 Z2212 105)⟩,⟨⟨(R u39 Z309 39),(R Z3315 u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1023,Z3859,Z1023,Z1023⟩,Z1583,Z2392⟩,⟨⟨Z512,Z3447,Z512,Z512⟩,Z1160,Z1774,(R Z2626 u116 116)⟩⟩,⟨⟨⟨Z146,(R u60 Z2962 60),Z146,Z146⟩,⟨Z691,Z3614,Z691,Z691⟩,Z1341,(R u104 Z2076 104)⟩,⟨⟨Z250,(R (R Z3208 u94 94) u118 118),Z250,Z250⟩,⟨Z925,Z3760,Z925,Z925⟩,(R u89 Z1486 89),(R u41 Z2287 41)⟩,⟨⟨Z343,Z3333,Z343,Z343⟩,⟨Z1052,Z3875,Z1052,Z1052⟩,Z1603,Z2435⟩,⟨⟨Z545,Z3491,Z545,Z545⟩,Z1186,(R (R (R Z1844 u40 40) u44 44) u52 52),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2787,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z594,Z3527,Z594,Z594⟩,Z1236,Z1929⟩,⟨⟨Z174,(R (R Z3046 u121 121) u124 124),Z174,Z174⟩,⟨Z741,Z3654,Z741,Z741⟩,(R u89 Z1383 89),(R u105 Z2144 105)⟩,⟨⟨Z277,Z3239,Z277,Z277⟩,⟨(R Z960 u17 17),Z3801,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1520,Z2346⟩,⟨⟨(R Z400 u80 80),Z3385,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1095,Z3907,Z1095,Z1095⟩,Z1723,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u39 Z2807 39),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z622,Z3560,Z622,Z622⟩,Z1252,(R u104 Z1961 104)⟩,⟨⟨Z191,Z3119,Z191,Z191⟩,⟨Z768,Z3680,Z768,Z768⟩,(R u60 Z1412 60),(R u41 Z2185 41)⟩,⟨⟨Z296,Z3293,Z296,Z296⟩,⟨Z1003,Z3843,Z1003,Z1003⟩,Z1568,(R Z2377 u109 109)⟩,⟨⟨(R Z484 u9 9),Z3427,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1122,Z1754,(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z113,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z113,Z113⟩,⟨(R (R Z669 u73 73) u109 109),Z3596,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u25 Z1295 25),(R (R u39 Z2000 39) u40 40)⟩,⟨⟨(R u65 Z225 65),Z3168,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z901,Z3716,Z901,Z901⟩,(R u25 Z1452 25),Z2258⟩,⟨⟨(R u39 Z316 39),Z3319,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1036,Z3863,Z1036,Z1036⟩,Z1587,(R u39 Z2399 39)⟩,⟨⟨Z520,Z3454,Z520,Z520⟩,Z1167,(R u39 Z1784 39),(R u49 Z2687 49)⟩⟩,⟨⟨⟨Z150,Z2991,Z150,Z150⟩,⟨(R Z695 u16 16),Z3618,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u25 Z1345 25),(R u104 (R Z2081 u103 103) 104)⟩,⟨⟨Z257,Z3222,Z257,Z257⟩,⟨(R Z931 u81 81),Z3764,(R Z931 u81 81),(R Z931 u81 81)⟩,(R Z1497 u94 94),(R u41 Z2294 41)⟩,⟨⟨Z353,Z3338,Z353,Z353⟩,⟨(R Z1063 u17 17),Z3879,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R (R Z1627 u16 16) u24 24),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z556,Z3498,Z556,Z556⟩,Z1190,(R u104 Z1857 104),Z2737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2792,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z605,Z3533,Z605,Z605⟩,Z1240,Z1933⟩,⟨⟨Z178,(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),Z178,Z178⟩,⟨(R Z746 u16 16),Z3661,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1400,(R u105 Z2148 105)⟩,⟨⟨Z284,Z3248,Z284,Z284⟩,⟨Z969,Z3810,Z969,Z969⟩,Z1525,Z2354⟩,⟨⟨Z472,Z3395,Z472,Z472⟩,⟨Z1103,Z3915,Z1103,Z1103⟩,Z1727,(R u49 Z2527 49)⟩⟩,⟨⟨⟨Z87,Z2820,Z87,Z87⟩,⟨Z633,Z3569,Z633,Z633⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u39 Z1988 39)⟩,⟨⟨(R u1 Z195 1),Z3135,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z772 u80 80),Z3686,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1425,(R u105 Z2198 105)⟩,⟨⟨Z300,Z3300,Z300,Z300⟩,⟨(R Z1013 u52 52),Z3850,(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1572,(R u39 Z2384 39)⟩,⟨⟨Z499,Z3433,Z499,Z499⟩,(R Z1142 u94 94),(R Z1761 u97 97),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u104 Z2886 104),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z677,Z3603,Z677,Z677⟩,Z1314,(R u104 Z2068 104)⟩,⟨⟨(R u65 Z232 65),Z3178,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z906 u17 17),Z3738,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u25 Z1459 25),Z2267⟩,⟨⟨(R u39 Z320 39),Z3323,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1040 u116 116),Z3867,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1594,Z2405⟩,⟨⟨Z530,Z3460,Z530,Z530⟩,(R Z1171 u24 24),(R (R Z1813 u97 97) u103 103),(R u49 Z2694 49)⟩⟩,⟨⟨⟨Z154,(R (R Z2996 u121 121) u124 124),Z154,Z154⟩,⟨Z704,Z3633,Z704,Z704⟩,(R u25 Z1355 25),(R u41 Z2090 41)⟩,⟨⟨Z261,Z3226,Z261,Z261⟩,⟨Z936,Z3771,Z936,Z936⟩,Z1508,Z2331⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3343,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1068 u17 17),Z3883,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2464⟩,⟨⟨Z565,Z3505,Z565,Z565⟩,Z1197,(R u39 Z1874 39),Z2744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2749,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z586 u16 16),Z3512,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1229,(R u39 Z1886 39)⟩,⟨⟨Z159,(R u60 Z3007 60),Z159,Z159⟩,⟨(R (R Z721 u80 80) u94 94),Z3644,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u89 Z1369 89),(R u41 Z2122 41)⟩,⟨⟨Z266,Z3231,Z266,Z266⟩,⟨Z945,Z3782,Z945,Z945⟩,Z1513,Z2339⟩,⟨⟨(R u104 Z383 104),Z3363,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1077,Z3896,Z1077,Z1077⟩,(R (R Z1653 u80 80) u94 94),(R u104 Z2478 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u39 Z2797 39),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z614 u80 80),Z3540,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1245,Z1944⟩,⟨⟨Z183,(R (R u60 (R (R Z3078 u44 44) u52 52) 60) u64 64),Z183,Z183⟩,⟨Z761,Z3670,Z761,Z761⟩,Z1405,(R u105 Z2153 105)⟩,⟨⟨Z289,Z3258,Z289,Z289⟩,⟨Z981,Z3827,Z981,Z981⟩,Z1558,Z2370⟩,⟨⟨Z477,Z3415,Z477,Z477⟩,Z1115,(R Z1736 u33 33),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2836 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z643 u9 9),Z3578,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1288,(R u39 Z1993 39)⟩,⟨⟨(R u1 Z206 1),(R (R Z3157 u109 109) u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z883,Z3703,Z883,Z883⟩,Z1434,(R u105 Z2209 105)⟩,⟨⟨Z306,(R Z3311 u124 124),Z306,Z306⟩,⟨Z1018,Z3856,Z1018,Z1018⟩,Z1579,Z2389⟩,⟨⟨Z504,Z3441,Z504,Z504⟩,(R (R Z1147 u94 94) u118 118),(R u39 Z1771 39),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u60 Z2959 60),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z688,Z3611,Z688,Z688⟩,(R u89 Z1323 89),(R u104 Z2073 104)⟩,⟨⟨Z244,(R Z3184 u64 64),Z244,Z244⟩,⟨Z922,Z3756,Z922,Z922⟩,Z1471,(R u41 Z2281 41)⟩,⟨⟨Z332,Z3328,Z332,Z332⟩,⟨Z1046,Z3872,Z1046,Z1046⟩,Z1599,(R (R Z2429 u103 103) u109 109)⟩,⟨⟨(R Z538 u9 9),Z3467,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1180,(R (R Z1840 u40 40) u44 44),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2753,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z590 u16 16) u44 44),Z3522,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1233,(R (R (R Z1918 u97 97) u103 103) u109 109)⟩,⟨⟨Z165,Z3042,Z165,Z165⟩,⟨Z736,Z3651,Z736,Z736⟩,(R u89 Z1380 89),(R u41 Z2126 41)⟩,⟨⟨Z272,(R Z3235 u64 64),Z272,Z272⟩,⟨Z956,Z3789,Z956,Z956⟩,Z1517,Z2343⟩,⟨⟨(R u104 Z392 104),Z3372,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1091 u81 81),Z3902,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z1657 u80 80),(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u39 Z2804 39),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z618,Z3555,Z618,Z618⟩,Z1249,(R Z1948 u40 40)⟩,⟨⟨Z187,Z3109,Z187,Z187⟩,⟨Z765,Z3675,Z765,Z765⟩,(R u60 Z1409 60),(R u41 Z2182 41)⟩,⟨⟨Z293,Z3262,Z293,Z293⟩,⟨Z991,Z3831,Z991,Z991⟩,Z1562,Z2374⟩,⟨⟨(R Z481 u9 9),Z3422,(R Z481 u9 9),(R Z481 u9 9)⟩,(R Z1119 u24 24),Z1751,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z2862 u24 24) u52 52) u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z652,Z3591,Z652,Z652⟩,(R u25 Z1292 25),(R u39 Z1997 39)⟩,⟨⟨(R u1 Z213 1),Z3165,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z897,Z3712,Z897,Z897⟩,(R Z1444 u124 124),Z2221⟩,⟨⟨(R u39 Z310 39),(R Z3316 u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1026,Z3860,Z1026,Z1026⟩,Z1584,(R u39 Z2396 39)⟩,⟨⟨Z517,Z3449,Z517,Z517⟩,Z1162,Z1775,Z2681⟩⟩,⟨⟨⟨Z147,(R Z2971 u57 57),Z147,Z147⟩,⟨(R Z692 u16 16),Z3615,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u25 Z1342 25),(R u104 (R Z2077 u103 103) 104)⟩,⟨⟨Z251,(R (R Z3209 u94 94) u118 118),Z251,Z251⟩,⟨Z926,Z3761,Z926,Z926⟩,(R u89 Z1490 89),(R u41 Z2288 41)⟩,⟨⟨(R Z348 u103 103),Z3334,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1056,Z3876,Z1056,Z1056⟩,Z1605,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z547,Z3493,Z547,Z547⟩,Z1187,(R u104 Z1845 104),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z595,Z3528,Z595,Z595⟩,Z1237,Z1930⟩,⟨⟨Z175,(R (R Z3048 u121 121) u124 124),Z175,Z175⟩,⟨Z743,Z3656,Z743,Z743⟩,Z1392,(R u105 Z2145 105)⟩,⟨⟨Z281,Z3240,Z281,Z281⟩,⟨(R Z962 u17 17),Z3803,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1521,Z2347⟩,⟨⟨Z459,Z3392,Z459,Z459⟩,⟨Z1100,Z3908,Z1100,Z1100⟩,Z1724,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2815,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z627,Z3561,Z627,Z627⟩,(R u25 Z1256 25),(R u104 Z1963 104)⟩,⟨⟨Z192,(R Z3130 u57 57),Z192,Z192⟩,⟨Z769,Z3682,Z769,Z769⟩,(R u60 Z1413 60),(R u41 Z2186 41)⟩,⟨⟨Z297,Z3294,Z297,Z297⟩,⟨(R Z1010 u24 24),Z3847,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1569,(R Z2379 u109 109)⟩,⟨⟨Z496,Z3428,Z496,Z496⟩,Z1124,Z1756,(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3598,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1296 25),(R (R u39 Z2001 39) u40 40)⟩,⟨⟨(R u65 Z226 65),Z3175,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z902,Z3719,Z902,Z902⟩,(R u25 Z1453 25),Z2260⟩,⟨⟨Z317,Z3320,Z317,Z317⟩,⟨(R Z1037 u116 116),Z3864,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1588,(R u39 Z2400 39)⟩,⟨⟨Z521,Z3455,Z521,Z521⟩,Z1168,(R Z1789 u33 33),(R u49 Z2688 49)⟩⟩,⟨⟨⟨Z151,(R (R Z2993 u121 121) u124 124),Z151,Z151⟩,⟨Z696,Z3619,Z696,Z696⟩,(R u25 Z1352 25),(R u104 Z2082 104)⟩,⟨⟨Z258,Z3223,Z258,Z258⟩,⟨(R Z932 u81 81),Z3765,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1502,(R u41 Z2295 41)⟩,⟨⟨Z354,Z3339,Z354,Z354⟩,⟨(R Z1064 u17 17),Z3880,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R (R Z1628 u24 24) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨(R Z560 u73 73),Z3500,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1193,(R Z1868 u116 116),Z2738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u39 Z2793 39),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z606,Z3534,Z606,Z606⟩,Z1241,Z1934⟩,⟨⟨Z179,(R (R u60 (R Z3074 u52 52) 60) u64 64),Z179,Z179⟩,⟨(R Z747 u16 16),Z3663,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u60 Z1401 60),(R u105 Z2149 105)⟩,⟨⟨Z285,Z3250,Z285,Z285⟩,⟨Z970,Z3813,Z970,Z970⟩,Z1553,Z2366⟩,⟨⟨Z473,Z3397,Z473,Z473⟩,⟨Z1104,Z3916,Z1104,Z1104⟩,Z1728,(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z88,Z2822,Z88,Z88⟩,⟨Z634,Z3570,Z634,Z634⟩,(R u89 Z1272 89),(R u39 Z1989 39)⟩,⟨⟨(R u1 Z199 1),Z3140,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z773 u80 80),Z3688,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1426,(R u105 Z2199 105)⟩,⟨⟨Z302,Z3304,Z302,Z302⟩,⟨(R (R Z1014 u24 24) u52 52),Z3852,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1573,Z2385⟩,⟨⟨Z500,Z3434,Z500,Z500⟩,(R (R Z1143 u94 94) u118 118),(R Z1762 u97 97),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2888 u116 116) u118 118),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z678,Z3604,Z678,Z678⟩,(R u89 Z1316 89),(R u104 Z2069 104)⟩,⟨⟨(R u65 Z233 65),(R Z3179 u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z907 u17 17),Z3739,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1460 25),(R Z2270 u124 124)⟩,⟨⟨Z321,Z3324,Z321,Z321⟩,⟨(R Z1041 u116 116),Z3868,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1595,Z2414⟩,⟨⟨Z531,Z3462,Z531,Z531⟩,(R Z1172 u24 24),(R (R Z1817 u97 97) u103 103),(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z155,Z2999,Z155,Z155⟩,⟨Z706,Z3635,Z706,Z706⟩,(R u25 Z1356 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z262,Z3227,Z262,Z262⟩,⟨Z941,Z3773,Z941,Z941⟩,Z1509,Z2332⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3351,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1070,Z3884,Z1070,Z1070⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u104 Z2466 104)⟩,⟨⟨Z567,Z3506,Z567,Z567⟩,Z1198,(R u39 Z1875 39),Z2745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2750,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z587 u16 16) u44 44),Z3514,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1230,(R u39 Z1887 39)⟩,⟨⟨Z160,(R u60 Z3008 60),Z160,Z160⟩,⟨(R Z722 u94 94),Z3645,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u89 Z1370 89),(R u41 Z2123 41)⟩,⟨⟨Z267,(R Z3232 u64 64),Z267,Z267⟩,⟨Z946,Z3783,Z946,Z946⟩,Z1514,Z2340⟩,⟨⟨Z385,Z3366,Z385,Z385⟩,⟨Z1082,Z3897,Z1082,Z1082⟩,(R Z1654 u94 94),(R Z2484 u80 80)⟩⟩,⟨⟨⟨Z61,(R u39 Z2801 39),Z61,Z61⟩,⟨Z615,Z3542,Z615,Z615⟩,Z1246,(R Z1945 u40 40)⟩,⟨⟨Z184,Z3105,Z184,Z184⟩,⟨Z762,Z3671,Z762,Z762⟩,Z1406,Z2169⟩,⟨⟨Z290,Z3259,Z290,Z290⟩,⟨(R Z986 u81 81),Z3828,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1559,Z2371⟩,⟨⟨Z478,Z3417,Z478,Z478⟩,(R Z1116 u24 24),(R Z1737 u33 33),(R Z2548 u52 52)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2839 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z644 u9 9),Z3579,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1289 25),(R u39 Z1994 39)⟩,⟨⟨(R u1 Z207 1),Z3158,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z894,Z3704,Z894,Z894⟩,Z1437,(R u105 Z2210 105)⟩,⟨⟨(R u39 Z307 39),(R Z3312 u124 124),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1020,Z3857,Z1020,Z1020⟩,Z1581,(R u39 Z2390 39)⟩,⟨⟨(R Z509 u73 73),Z3445,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1148,(R u39 Z1772 39),(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z139,(R u60 Z2960 60),Z139,Z139⟩,⟨Z689,Z3612,Z689,Z689⟩,(R u89 Z1324 89),(R u104 Z2074 104)⟩,⟨⟨Z247,(R (R Z3206 u94 94) u118 118),Z247,Z247⟩,⟨Z923,Z3758,Z923,Z923⟩,(R u89 Z1484 89),(R u41 Z2282 41)⟩,⟨⟨Z334,Z3331,Z334,Z334⟩,⟨Z1050,Z3873,Z1050,Z1050⟩,Z1601,(R (R Z2430 u103 103) u109 109)⟩,⟨⟨Z543,Z3488,Z543,Z543⟩,Z1184,(R (R Z1841 u40 40) u52 52),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2754,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z591 u16 16) u44 44),Z3524,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1234,(R (R (R Z1923 u97 97) u103 103) u109 109)⟩,⟨⟨Z172,Z3043,Z172,Z172⟩,⟨Z738,Z3652,Z738,Z738⟩,(R u89 Z1381 89),(R u41 Z2127 41)⟩,⟨⟨Z275,(R Z3236 u64 64),Z275,Z275⟩,⟨(R Z957 u17 17),Z3791,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1518,Z2344⟩,⟨⟨(R u104 Z395 104),Z3375,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1093 u81 81),Z3903,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R Z1658 u80 80) u94 94),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2805,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z620,Z3557,Z620,Z620⟩,Z1250,(R Z1950 u40 40)⟩,⟨⟨Z189,Z3113,Z189,Z189⟩,⟨Z766,Z3677,Z766,Z766⟩,(R u60 Z1410 60),(R u41 Z2183 41)⟩,⟨⟨Z294,Z3263,Z294,Z294⟩,⟨Z992,Z3832,Z992,Z992⟩,Z1563,Z2375⟩,⟨⟨(R Z482 u9 9),Z3424,(R Z482 u9 9),(R Z482 u9 9)⟩,Z1120,Z1752,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z2863 u24 24) u40 40) u52 52),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z658,Z3594,Z658,Z658⟩,(R u25 Z1293 25),(R (R u39 Z1998 39) u40 40)⟩,⟨⟨Z218,Z3166,Z218,Z218⟩,⟨Z898,Z3713,Z898,Z898⟩,Z1447,Z2254⟩,⟨⟨Z314,Z3317,Z314,Z314⟩,⟨Z1027,Z3861,Z1027,Z1027⟩,Z1585,(R u39 Z2397 39)⟩,⟨⟨Z518,Z3451,Z518,Z518⟩,Z1163,(R u39 Z1782 39),(R u49 Z2682 49)⟩⟩,⟨⟨⟨Z148,Z2989,Z148,Z148⟩,⟨(R Z693 u16 16),Z3616,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u25 Z1343 25),(R u104 (R Z2078 u103 103) 104)⟩,⟨⟨Z255,(R (R Z3210 u94 94) u118 118),Z255,Z255⟩,⟨Z927,Z3762,Z927,Z927⟩,(R u89 Z1491 89),(R u41 Z2289 41)⟩,⟨⟨(R Z349 u103 103),Z3335,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1057,Z3877,Z1057,Z1057⟩,Z1606,(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z548,Z3495,Z548,Z548⟩,Z1188,(R u104 Z1851 104),(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u39 Z2790 39),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z599,Z3530,Z599,Z599⟩,Z1238,Z1931⟩,⟨⟨Z176,(R (R Z3049 u121 121) u124 124),Z176,Z176⟩,⟨Z744,Z3658,Z744,Z744⟩,Z1394,(R u105 Z2146 105)⟩,⟨⟨Z282,Z3241,Z282,Z282⟩,⟨Z967,Z3806,Z967,Z967⟩,Z1522,Z2348⟩,⟨⟨Z470,Z3393,Z470,Z470⟩,⟨Z1101,Z3910,Z1101,Z1101⟩,Z1725,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z628,Z3564,Z628,Z628⟩,(R u25 Z1257 25),(R u104 Z1965 104)⟩,⟨⟨Z193,(R Z3131 u57 57),Z193,Z193⟩,⟨Z770,Z3683,Z770,Z770⟩,(R u60 Z1414 60),(R Z2195 u44 44)⟩,⟨⟨Z298,Z3298,Z298,Z298⟩,⟨(R (R Z1011 u24 24) u52 52),Z3848,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1570,(R Z2380 u109 109)⟩,⟨⟨Z497,Z3430,Z497,Z497⟩,Z1127,(R Z1759 u97 97),(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u104 Z2874 104),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z671,Z3601,Z671,Z671⟩,(R u25 Z1297 25),(R (R u39 Z2002 39) u40 40)⟩,⟨⟨(R u65 Z227 65),Z3176,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z904 u17 17),Z3733,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u25 Z1454 25),Z2262⟩,⟨⟨(R u39 Z318 39),Z3321,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1038 u116 116),Z3865,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1589,Z2401⟩,⟨⟨Z522,Z3456,Z522,Z522⟩,(R Z1169 u24 24),Z1800,(R u49 Z2692 49)⟩⟩,⟨⟨⟨Z152,(R (R Z2994 u121 121) u124 124),Z152,Z152⟩,⟨(R Z697 u16 16),Z3620,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u25 Z1353 25),(R u41 Z2085 41)⟩,⟨⟨Z259,Z3224,Z259,Z259⟩,⟨(R Z933 u81 81),Z3767,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1503,Z2300⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3340,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1065 u17 17),Z3881,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R (R Z1629 u16 16) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨(R Z562 u73 73),Z3501,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1195,Z1871,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z607,Z3536,Z607,Z607⟩,Z1242,Z1941⟩,⟨⟨Z180,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z180,Z180⟩,⟨(R Z748 u16 16),Z3665,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1402,(R u105 Z2150 105)⟩,⟨⟨Z286,Z3251,Z286,Z286⟩,⟨Z971,Z3814,Z971,Z971⟩,Z1555,Z2367⟩,⟨⟨Z474,Z3399,Z474,Z474⟩,Z1112,Z1731,(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2828,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z638,Z3572,Z638,Z638⟩,(R u89 Z1273 89),(R u39 Z1990 39)⟩,⟨⟨(R u1 Z200 1),Z3146,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z774 u80 80),Z3697,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1428,(R u105 Z2200 105)⟩,⟨⟨Z303,Z3305,Z303,Z303⟩,⟨(R (R Z1015 u24 24) u52 52),Z3853,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1574,Z2386⟩,⟨⟨Z501,Z3436,Z501,Z501⟩,(R Z1144 u118 118),(R Z1763 u97 97),(R Z2600 u52 52)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2946,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z679,Z3608,Z679,Z679⟩,(R u89 Z1317 89),(R u104 Z2070 104)⟩,⟨⟨(R u65 Z237 65),(R Z3180 u64 64),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z908 u17 17),Z3741,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1464 25),(R Z2272 u124 124)⟩,⟨⟨Z328,Z3325,Z328,Z328⟩,⟨Z1042,Z3869,Z1042,Z1042⟩,Z1596,Z2415⟩,⟨⟨Z532,Z3463,Z532,Z532⟩,(R Z1173 u24 24),Z1818,(R u49 Z2699 49)⟩⟩,⟨⟨⟨Z156,(R u60 Z3004 60),Z156,Z156⟩,⟨(R (R Z718 u80 80) u94 94),Z3637,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u25 Z1357 25),(R u105 Z2101 105)⟩,⟨⟨Z263,Z3228,Z263,Z263⟩,⟨Z942,Z3774,Z942,Z942⟩,Z1510,Z2333⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3352,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1071,Z3885,Z1071,Z1071⟩,Z1637,(R u104 Z2469 104)⟩,⟨⟨Z568,Z3508,Z568,Z568⟩,Z1199,Z1880,Z2746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p697822 ok697822)
