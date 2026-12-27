import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129722662989) (lf 57349) (lf 57349)) (node (lf 48930482233365) (lf 3522841) (lf 48930482233365) (lf 48930482233365)) (lf 9076653869361651826838) (lf 1744981)) (node (node (lf 40134926082057) (lf 66528306045013) (lf 40134926082057) (lf 40134926082057)) (node (lf 17044242358287) (lf 3293511) (lf 17044242358287) (lf 17044242358287)) (lf 11732696719070832541742) (lf 123709622493337)) (node (node (lf 95117487743115) (lf 69827243630683) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119098552453) (lf 3457387) (lf 95119098552453) (lf 95119098552453)) (lf 127007486189767) (lf 69825364451359)) (node (node (lf 114908697059465) (lf 141304358904033) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384971431) (lf 2064508) (lf 131403384971431) (lf 131403384971431)) (lf 121509793800333) (lf 16443547845))) (node (node (node (lf 78582687194285503361908741) (lf 62129856897103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 6789122479188201341064) (lf 3490079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 14832803989)) (node (node (lf 110512261177481) (lf 69827109511223) (lf 110512261177481) (lf 110512261177481)) (node (lf 122606218043535) (lf 3408207) (lf 122606218043535) (lf 122606218043535)) (lf 140200551768223) (lf 8255168603)) (node (node (lf 7526974222789667537028) (lf 14020102025499227619420) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127005875314855) (lf 3342709) (lf 127005875314855) (lf 127005875314855)) (lf 12101532535098123534344) (lf 1008928926440472734)) (node (node (lf 46732801155093) (lf 3195139) (lf 46732801155093) (lf 46732801155093)) (lf 3020234769) (lf 12322920488879339945998) (lf 16040911015))) (node (node (node (lf 4764852231) (lf 140203907735783) (lf 4764852231) (lf 4764852231)) (node (lf 10404368998033204142090) (lf 3211569) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 8254873627) (lf 14967038151)) (node (node (lf 5033517067) (lf 1144050661371723990) (lf 5033517067) (lf 5033517067)) (node (lf 18143888220177) (lf 3539285) (lf 18143888220177) (lf 18143888220177)) (lf 46734143692805) (lf 53332555702301)) (node (node (lf 25840603750407) (lf 69826975227967) (lf 25840603750407) (lf 25840603750407)) (node (lf 101166412497032) (lf 3187075) (lf 101166412497032) (lf 101166412497032)) (lf 58829174317131) (lf 123710025179297)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (lf 7852204085) (lf 8781587041621250719886) (lf 57731139051561))) (node (node (node (lf 1122313) (lf 1974385) (lf 1122313) (lf 1122313)) (node (lf 10478164982626875817996) (lf 3522871) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1482925) (lf 53332287332377)) (node (node (lf 42332338626571) (lf 113643749955258445145505848) (lf 42332338626571) (lf 42332338626571)) (node (lf 10805813393) (lf 3539297) (lf 10805813393) (lf 10805813393)) (lf 1026937276696404100) (lf 1008927826794610844)) (node (node (lf 113810124955787) (lf 70927023841401) (lf 113810124955787) (lf 113810124955787)) (node (lf 59926403915789) (lf 3473791) (lf 59926403915789) (lf 59926403915789)) (lf 128656686538890) (lf 876647)) (node (node (lf 118207768879239) (lf 3490065) (lf 118207768879239) (lf 118207768879239)) (lf 7986421815) (lf 132506252353741) (lf 8255266859)))) (node (node (node (node (lf 1106053) (lf 62129722466349) (lf 1106053) (lf 1106053)) (node (lf 48932092846089) (lf 3293467) (lf 48932092846089) (lf 48932092846089)) (lf 66524279136281) (lf 7852499029)) (node (node (lf 110510650499207) (lf 13724918087123332661300) (lf 110510650499207) (lf 110510650499207)) (node (lf 52228882915343) (lf 3424585) (lf 52228882915343) (lf 52228882915343)) (lf 12819292335) (lf 136904298930377)) (node (node (lf 112711552835723) (lf 13946306040904549089338) (lf 112711552835723) (lf 112711552835723)) (node (lf 125905424130181) (lf 3342703) (lf 125905424130181) (lf 125905424130181)) (lf 127008023109831) (lf 69825364353055)) (node (node (lf 114909770817673) (lf 141304224751841) (lf 114909770817673) (lf 114909770817673)) (lf 131403384938639) (lf 990906280989769868) (lf 1892455))) (node (node (node (lf 13221568645) (lf 62129856700463) (lf 13221568645) (lf 13221568645)) (node (lf 7969822190145161576584) (lf 3326245) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 9003002018649834291348)) (node (node (lf 7379454313395251101828) (lf 69826975031351) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8191075032088930599054) (lf 3539279) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12819308705) (lf 104576584825608357357895706)) (node (node (lf 1171471) (lf 16980599029) (lf 1171471) (lf 1171471)) (node (lf 1035927981531652230) (lf 3252619) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 110514274869385) (lf 12987084341976450695256)) (node (node (lf 10182981046451145187332) (lf 3260675) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1369119578441187344) (lf 122609439695047) (lf 1108016365720617126))) (node (node (node (lf 79187223900077411688054791) (lf 140203907735727) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102815008792731) (lf 3162419) (lf 102815008792731) (lf 102815008792731)) (lf 1532059) (lf 14430036119)) (node (node (lf 11476770955) (lf 66528440393833) (lf 11476770955) (lf 11476770955)) (node (lf 88521357631641) (lf 3539287) (lf 88521357631641) (lf 88521357631641)) (lf 11953868503918762827780) (lf 68725718556701)) (node (node (lf 81605370723237347941498886) (lf 115457138711704186097745982) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 10994736881380318609451) (lf 3309947) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 58829040082955) (lf 141302345474257)) (node (node (lf 30238247673863) (lf 3178761) (lf 30238247673863) (lf 30238247673863)) (lf 1515701) (lf 123709085573325) (lf 66527500509225))) (node (node (node (lf 22541666164743) (lf 8657969257) (lf 22541666164743) (lf 22541666164743)) (node (lf 121506572230805) (lf 3326265) (lf 121506572230805) (lf 121506572230805)) (lf 2072749) (lf 66526963769417)) (node (node (lf 15944059559941) (lf 1153058410315284664) (lf 15944059559941) (lf 15944059559941)) (node (lf 123705863905425) (lf 3260771) (lf 123705863905425) (lf 123705863905425)) (lf 56630151028807) (lf 1826911)) (node (node (lf 113811198697607) (lf 70927023808609) (lf 113811198697607) (lf 113811198697607)) (node (lf 11611234445) (lf 1245208) (lf 11611234445) (lf 11611234445)) (lf 42336231399437) (lf 1925351)) (node (node (lf 118209782145159) (lf 3277077) (lf 118209782145159) (lf 118209782145159)) (lf 7986405399) (lf 123709085524113) (lf 16040943819)))) (node (node (node (node (lf 1089541) (lf 68726792233005) (lf 1089541) (lf 1089541)) (node (lf 84628054252200188107210760) (lf 3440925) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279021593) (lf 7852433429)) (node (node (lf 84122371432581) (lf 139104933028021) (lf 84122371432581) (lf 84122371432581)) (node (lf 86441664234464075638292494) (lf 3293515) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 17114325167) (lf 9150593986187843240136)) (node (node (lf 95118293082253) (lf 139654822969530) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 3457393) (lf 1368103) (lf 1368103)) (lf 1035945575865442438) (lf 140202833862863)) (node (node (lf 936836693155233932) (lf 17249050849) (lf 936836693155233932) (lf 936836693155233932)) (lf 1071961176664260750) (lf 61028197556295) (lf 7047274535))) (node (node (node (lf 11074183301) (lf 69826438291535) (lf 11074183301) (lf 11074183301)) (node (lf 32437673631771) (lf 3260715) (lf 32437673631771) (lf 32437673631771)) (lf 16711622825) (lf 7986667591)) (node (node (lf 1138699) (lf 140204444672215) (lf 1138699) (lf 1138699)) (node (lf 8191210140077751713934) (lf 3277139) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 2105505) (lf 53332555816989)) (node (node (lf 17043571204103) (lf 1153060609606975708) (lf 17043571204103) (lf 17043571204103)) (node (lf 7046897705) (lf 3375481) (lf 7046897705) (lf 7046897705)) (lf 972891882211819716) (lf 12987084341976450662432)) (node (node (lf 99516339658901) (lf 3326211) (lf 99516339658901) (lf 99516339658901)) (lf 483383) (lf 122609439694991) (lf 66527500755017))) (node (node (node (lf 13355786375) (lf 131407411798191) (lf 13355786375) (lf 13355786375)) (node (lf 102265185853578) (lf 3309875) (lf 102265185853578) (lf 102265185853578)) (lf 12550758555) (lf 53332287348809)) (node (node (lf 13624270987) (lf 66528440295481) (lf 13624270987) (lf 13624270987)) (node (lf 88521357598865) (lf 3539291) (lf 88521357598865) (lf 88521357598865)) (lf 117111747322053) (lf 123709890928797)) (node (node (lf 113809185431691) (lf 140204310257855) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816082665643) (lf 3441021) (lf 102816082665643) (lf 102816082665643)) (lf 58829979607051) (lf 9445746397716005191888)) (node (node (lf 47830836371463) (lf 3178765) (lf 47830836371463) (lf 47830836371463)) (lf 1482901) (lf 132505178595529) (lf 1925227))) (node (node (node (lf 22541129293829) (lf 16175186128) (lf 22541129293829) (lf 22541129293829)) (node (lf 10805813389) (lf 3547567) (lf 10805813389) (lf 10805813389)) (lf 1135009372759752860) (lf 123709622509769)) (node (node (lf 42334217707533) (lf 1153058410180837560) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351717) (lf 3424613) (lf 1351717) (lf 1351717)) (lf 56629748359175) (lf 53332690001999)) (node (node (lf 1187857) (lf 70926889525345) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1409068) (lf 7449468971) (lf 7449468971)) (lf 12249052438445024641036) (lf 7852597349)) (node (node (lf 963870386017198214) (lf 3277079) (lf 963870386017198214) (lf 963870386017198214)) (lf 12416639127) (lf 8265082710607389065360) (lf 15772246187)))) (node (node (node (node (lf 1409392645) (lf 69826572574827) (lf 1409392645) (lf 1409392645)) (node (lf 101715094462601) (lf 3359007) (lf 101715094462601) (lf 101715094462601)) (lf 12416639129) (lf 16443449557)) (node (node (lf 110511187370117) (lf 1135041811574325428) (lf 110511187370117) (lf 110511187370117)) (node (lf 86441664369572064459407374) (lf 3440973) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 140200551866527) (lf 6241869899)) (node (node (lf 112710479093893) (lf 68727732019293) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617059377319) (lf 3178869) (lf 100617059377319) (lf 100617059377319)) (lf 57730333745221) (lf 122609976598687)) (node (node (lf 15944596496389) (lf 17248952545) (lf 15944596496389) (lf 15944596496389)) (lf 7583686701) (lf 61029271330887) (lf 6912794663))) (node (node (node (lf 1006706695) (lf 110621361574202983892762670) (lf 1006706695) (lf 1006706695)) (node (lf 50029859659787) (lf 3359023) (lf 50029859659787) (lf 50029859659787)) (lf 1531963) (lf 14967054551)) (node (node (lf 1812062219) (lf 136905775308983) (lf 1812062219) (lf 1812062219)) (node (lf 53328528793629) (lf 3391829) (lf 53328528793629) (lf 53328528793629)) (lf 46734412161093) (lf 53332555767885)) (node (node (lf 43432789811215) (lf 69827243728959) (lf 43432789811215) (lf 43432789811215)) (node (lf 101166412513444) (lf 3473785) (lf 101166412513444) (lf 101166412513444)) (lf 972891882211819656) (lf 141302345490653)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 1532087) (lf 131405532684431) (lf 62129454227529))) (node (node (node (lf 11208417415) (lf 140203773255855) (lf 11208417415) (lf 11208417415)) (node (lf 51129237020685) (lf 3506485) (lf 51129237020685) (lf 51129237020685)) (lf 1532061) (lf 48934106505241)) (node (node (lf 7453250302387237781643) (lf 113643749955258445950943320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 123705863954577) (lf 3440993) (lf 123705863954577) (lf 123705863954577)) (lf 125907571875973) (lf 139103053717709)) (node (node (lf 96217938927759) (lf 9445881521099197104318) (lf 96217938927759) (lf 96217938927759)) (node (lf 1053944578930204810) (lf 3359103) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 129206509478091) (lf 9445746397715736690848)) (node (node (lf 87421443301511) (lf 3375377) (lf 87421443301511) (lf 87421443301511)) (lf 1499191) (lf 132505178595473) (lf 7315742763))) (node (node (node (lf 40134925950981) (lf 2007157) (lf 40134925950981) (lf 40134925950981)) (node (lf 8117288054694580748428) (lf 3260741) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705567) (lf 119311441666201)) (node (node (lf 42334217805837) (lf 69827377979451) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773132750418941878276) (lf 3539303) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12027736546106405347334) (lf 53332689936415)) (node (node (lf 1140957193) (lf 17249067261) (lf 1140957193) (lf 1140957193)) (node (lf 34637770711055) (lf 1687630) (lf 34637770711055) (lf 34637770711055)) (lf 121509793849541) (lf 7315693637)) (node (node (lf 31337759301653) (lf 3408153) (lf 31337759301653) (lf 31337759301653)) (lf 16577454263) (lf 745559) (lf 68726792478797))))) (node (node (node (node (node (lf 90117) (lf 62129722662957) (lf 90117) (lf 90117)) (node (lf 31337759285257) (lf 3162395) (lf 31337759285257) (lf 31337759285257)) (lf 1515577) (lf 5973385285)) (node (node (lf 79791760605869319544422404) (lf 66528305913909) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34636696870935) (lf 3342663) (lf 34636696870935) (lf 34636696870935)) (lf 12819325103) (lf 136903762026697)) (node (node (lf 112709673787531) (lf 69827243499579) (lf 112709673787531) (lf 112709673787531)) (node (lf 125905692598437) (lf 3244397) (lf 125905692598437) (lf 125905692598437)) (lf 113812943986823) (lf 69825364418639)) (node (node (lf 114909770817679) (lf 17249067249) (lf 114909770817679) (lf 114909770817679)) (node (lf 131404458746027) (lf 2080894) (lf 131404458746027) (lf 131404458746027)) (lf 990906280989769924) (lf 16443547813))) (node (node (node (lf 9463472261) (lf 62129856897071) (lf 9463472261) (lf 9463472261)) (node (lf 7969714099905612644488) (lf 3522847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622761) (lf 16443416773)) (node (node (lf 110512261243017) (lf 66528440279127) (lf 110512261243017) (lf 110512261243017)) (node (lf 122608365592727) (lf 3440975) (lf 122608365592727) (lf 122608365592727)) (lf 9371806279240076607646) (lf 8255135819)) (node (node (lf 7527046286980976582794) (lf 14020102025499227553884) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127004935774343) (lf 3162487) (lf 127004935774343) (lf 127004935774343)) (lf 12101532535098123517960) (lf 1144037465621446814)) (node (node (lf 46731190509573) (lf 3219847) (lf 46731190509573) (lf 46731190509573)) (lf 7583670313) (lf 12322920488879339913230) (lf 16577781959))) (node (node (node (lf 2617434119) (lf 132507192058063) (lf 2617434119) (lf 2617434119)) (node (lf 10404369013426366930954) (lf 3244337) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 11585104751532957843482) (lf 16577716439)) (node (node (lf 80396297311661228071944203) (lf 1117028512710705334) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 53328528777241) (lf 3359063) (lf 53328528777241) (lf 53328528777241)) (lf 55530236715013) (lf 68725987057693)) (node (node (lf 43432789794823) (lf 115457138711704186634747998) (lf 43432789794823) (lf 43432789794823)) (node (lf 1400875) (lf 3219847) (lf 1400875) (lf 1400875)) (lf 43435877294091) (lf 141302345490641)) (node (node (lf 17044108140551) (lf 3358983) (lf 17044108140551) (lf 17044108140551)) (lf 3557072917) (lf 8781650092566125297806) (lf 66528037642313))) (node (node (node (lf 13745036271623) (lf 7584211053) (lf 13745036271623) (lf 13745036271623)) (node (lf 10478164982626875768844) (lf 3178809) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1482909) (lf 66526426865737)) (node (node (lf 24740957888523) (lf 113643749955257345633878072) (lf 24740957888523) (lf 24740957888523)) (node (lf 123705863938193) (lf 3162467) (lf 123705863938193) (lf 123705863938193)) (lf 1026937276964839556) (lf 1135030266232471708)) (node (node (lf 113811198697611) (lf 70927023841393) (lf 113811198697611) (lf 113811198697611)) (node (lf 11068532857727317475340) (lf 3506559) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1679437) (lf 194620672491620)) (node (node (lf 118209782161559) (lf 3522833) (lf 118209782161559) (lf 118209782161559)) (lf 4228309031) (lf 123709085556881) (lf 7181262891)))) (node (node (node (node (lf 1138821) (lf 68726792429645) (lf 1138821) (lf 1138821)) (node (lf 84626873552489231146975240) (lf 3326235) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339638497305) (lf 6241820693)) (node (node (lf 92919001325703) (lf 13724936101521842143284) (lf 92919001325703) (lf 92919001325703)) (node (lf 34636696838159) (lf 3457353) (lf 34636696838159) (lf 34636696838159)) (lf 12819292319) (lf 123709622395033)) (node (node (lf 86321394720901) (lf 140204713140459) (lf 86321394720901) (lf 86321394720901)) (node (lf 125905692565637) (lf 3375473) (lf 125905692565637) (lf 125905692565637)) (lf 118211393151111) (lf 123710025162959)) (node (node (lf 720655664502898824) (lf 17249050873) (lf 720655664502898824) (lf 720655664502898824)) (lf 855780147877691534) (lf 990904631520952460) (lf 7449944167))) (node (node (node (lf 10000375941) (lf 69826438324303) (lf 10000375941) (lf 10000375941)) (node (lf 7969822190145161560200) (lf 3211559) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 1761367)) (node (node (lf 7379454317793297612932) (lf 13798705064517816729654) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8191210140627843104918) (lf 3162451) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17248542881) (lf 1810525)) (node (node (lf 17043571204107) (lf 16980599005) (lf 17043571204107) (lf 17043571204107)) (node (lf 1384489) (lf 3277175) (lf 1384489) (lf 1384489)) (lf 114912455614601) (lf 12986944728738600517664)) (node (node (lf 10182981059645284720644) (lf 3285391) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1369155862459154472) (lf 131405532717255) (lf 66528037642343))) (node (node (node (lf 9597689991) (lf 132507191861423) (lf 9597689991) (lf 9597689991)) (node (lf 102815008776331) (lf 3195187) (lf 102815008776331) (lf 102815008776331)) (lf 2056379) (lf 16577650839)) (node (node (lf 13624254603) (lf 66528440393817) (lf 13624254603) (lf 13624254603)) (node (lf 88521357631633) (lf 3359067) (lf 88521357631633) (lf 88521357631633)) (lf 11953940561512800755716) (lf 68725718491165)) (node (node (lf 81605370723245044522893318) (lf 115457138711701987074490430) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10994736874783114616842) (lf 3375485) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 58829979639883) (lf 123709890896033)) (node (node (lf 47830433718279) (lf 3358987) (lf 47830433718279) (lf 47830433718279)) (lf 12416622757) (lf 132505178595533) (lf 108807751488355205487820840))) (node (node (node (lf 40133852209159) (lf 13577380161132323242088) (lf 40133852209159) (lf 40133852209159)) (node (lf 10537361549) (lf 3506491) (lf 10537361549) (lf 10537361549)) (lf 2072733) (lf 53332287234073)) (node (node (lf 24740152582149) (lf 9445854497302812229816) (lf 24740152582149) (lf 24740152582149)) (node (lf 15100813465) (lf 3309923) (lf 15100813465) (lf 15100813465)) (lf 43435608825863) (lf 53332690034767)) (node (node (lf 113811198828687) (lf 70927023743073) (lf 113811198828687) (lf 113811198828687)) (node (lf 11611185293) (lf 1277980) (lf 11611185293) (lf 11611185293)) (lf 59928551710733) (lf 15705358564)) (node (node (lf 819742003801809030) (lf 3293461) (lf 819742003801809030) (lf 819742003801809030)) (lf 93696104730989123407757334) (lf 132505178546321) (lf 16040943787)))) (node (node (node (node (lf 872488965) (lf 110016382146554406048989228) (lf 872488965) (lf 872488965)) (node (lf 84628054252200188107194376) (lf 3473693) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11511025036863824265240) (lf 102762974726248130400518164)) (node (node (lf 92918464454789) (lf 136905641205973) (lf 92918464454789) (lf 92918464454789)) (node (lf 86441664369572614550798358) (lf 3342667) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17114325151) (lf 8265118743802991411352)) (node (node (lf 112710479126669) (lf 2072701) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628540137479) (lf 3482023) (lf 56628540137479) (lf 56628540137479)) (lf 1646665) (lf 123710025097375)) (node (node (lf 936836693155233928) (lf 141303956250849) (lf 936836693155233928) (lf 936836693155233928)) (lf 1071961176664227982) (lf 43435743043599) (lf 7986864231))) (node (node (node (lf 13221798021) (lf 69826438291503) (lf 13221798021) (lf 13221798021)) (node (lf 50029859676187) (lf 3309867) (lf 50029859676187) (lf 50029859676187)) (lf 16711622809) (lf 5839052823)) (node (node (lf 1006739467) (lf 140204444672183) (lf 1006739467) (lf 1006739467)) (node (lf 1318945) (lf 3293523) (lf 1318945) (lf 1318945)) (lf 17248493729) (lf 68725718605901)) (node (node (lf 25839664226311) (lf 2089087) (lf 25839664226311) (lf 25839664226311)) (node (lf 7046766601) (lf 3408249) (lf 7046766601) (lf 7046766601)) (lf 7969930299079227113608) (lf 12987084341976316444704)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (lf 168229171806260) (lf 131405532717199) (lf 66527500754985))) (node (node (node (lf 10134610055) (lf 140203773452495) (lf 10134610055) (lf 10134610055)) (node (lf 1286173) (lf 3326259) (lf 1286173) (lf 1286173)) (lf 16845856939) (lf 66526963769431)) (node (node (lf 11476885643) (lf 66528306077785) (lf 11476885643) (lf 11476885643)) (node (lf 10805829785) (lf 3318163) (lf 10805829785) (lf 10805829785)) (lf 125907840344261) (lf 139103322218701)) (node (node (lf 87420906365063) (lf 9445881521099734106334) (lf 87420906365063) (lf 87420906365063)) (node (lf 96218878664843) (lf 3473789) (lf 96218878664843) (lf 96218878664843)) (lf 12175328513094859710474) (lf 8302034753247350751392)) (node (node (lf 47832447049751) (lf 3244301) (lf 47832447049751) (lf 47832447049751)) (lf 2007221) (lf 114912858284177) (lf 7449976939))) (node (node (node (lf 40133315338245) (lf 140753663541456) (lf 40133315338245) (lf 40133315338245)) (node (lf 14832378013) (lf 3178821) (lf 14832378013) (lf 14832378013)) (lf 1564735) (lf 136904298930391)) (node (node (lf 24740957888517) (lf 2056315) (lf 24740957888517) (lf 24740957888517)) (node (lf 24741763391493) (lf 3506533) (lf 24741763391493) (lf 24741763391493)) (lf 56630687948871) (lf 69825498701911)) (node (node (lf 9346855575561) (lf 70926621089889) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228243471) (lf 1425454) (lf 4228243471) (lf 4228243471)) (lf 12249124496039062568972) (lf 7047258181)) (node (node (lf 963870386419851398) (lf 3293463) (lf 963870386419851398) (lf 963870386419851398)) (lf 16577405111) (lf 8855446076609772716176) (lf 68727060930667)))) (node (node (node (node (lf 4630618117) (lf 62129856929871) (lf 4630618117) (lf 4630618117)) (node (lf 119307280507017) (lf 3408159) (lf 119307280507017) (lf 119307280507017)) (lf 16711622839) (lf 14564368533)) (node (node (lf 110512261111941) (lf 2023543) (lf 110512261111941) (lf 110512261111941)) (node (lf 88521357582479) (lf 3457357) (lf 88521357582479) (lf 88521357582479)) (lf 105015642808479) (lf 8255152219)) (node (node (lf 112711552835717) (lf 68727329366109) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218610196615) (lf 3228021) (lf 96218610196615) (lf 96218610196615)) (lf 12101532535098123534404) (lf 140202699579551)) (node (node (lf 29139004497941) (lf 9482770506747171700960) (lf 29139004497941) (lf 29139004497941)) (lf 3154452497) (lf 12322920488879339946054) (lf 108203214782563847118569510))) (node (node (node (lf 1543577607) (lf 140203907735787) (lf 1543577607) (lf 1543577607)) (node (lf 50031738740763) (lf 3506479) (lf 50031738740763) (lf 50031738740763)) (lf 4228341787) (lf 14564384967)) (node (node (lf 5033287691) (lf 140204310323383) (lf 5033287691) (lf 5033287691)) (node (lf 18144022437905) (lf 3424597) (lf 18144022437905) (lf 18144022437905)) (lf 55530505183301) (lf 68725987057749)) (node (node (lf 43433863553039) (lf 69827243663423) (lf 43433863553039) (lf 43433863553039)) (node (lf 92919873962120) (lf 3506553) (lf 92919873962120) (lf 92919873962120)) (lf 972891882211803272) (lf 123710025212065)) (node (node (lf 954862087519273109) (lf 3482023) (lf 954862087519273109) (lf 954862087519273109)) (lf 12483739828) (lf 131406606491791) (lf 62129454227497))) (node (node (node (lf 13355901063) (lf 9372026984762366017742) (lf 13355901063) (lf 13355901063)) (node (lf 10477894764999764770828) (lf 3522869) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 2072763) (lf 66526426882073)) (node (node (lf 1155085) (lf 113643749955258445950943288) (lf 1155085) (lf 1155085)) (node (lf 15100813471) (lf 3473761) (lf 15100813471) (lf 15100813471)) (lf 125908377247941) (lf 121510330736797)) (node (node (lf 113810124972175) (lf 9445881518900173848766) (lf 113810124972175) (lf 113810124972175)) (node (lf 1053944579064422538) (lf 3383707) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 113813212455051) (lf 9445746396616225063072)) (node (node (lf 100615985504407) (lf 3408145) (lf 100615985504407) (lf 100615985504407)) (lf 4228325431) (lf 123709085556937) (lf 8255299691))) (node (node (node (lf 22541666230281) (lf 68727597867109) (lf 22541666230281) (lf 22541666230281)) (node (lf 1302559) (lf 3293509) (lf 1302559) (lf 1302559)) (lf 69823216672815) (lf 136903762043033)) (node (node (lf 81000833945388945089052676) (lf 68727732002907) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10773348923201055662084) (lf 3178857) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12027736550504451858438) (lf 69825498701855)) (node (node (lf 10035172900632860393480) (lf 141304358969585) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 61027123585063) (lf 1835104) (lf 61027123585063) (lf 61027123585063)) (lf 112713566560397) (lf 7852564549)) (node (node (lf 48929945346069) (lf 3424537) (lf 48929945346069) (lf 48929945346069)) (lf 12282290327) (lf 185823505596500) (lf 68726792478765))))) (node (node (node (node (node (lf 90119) (lf 68727060930637) (lf 90119) (lf 90119)) (node (lf 48929945329673) (lf 3244315) (lf 48929945329673) (lf 48929945329673)) (lf 31339772715033) (lf 5973385237)) (node (node (lf 84122371432583) (lf 68727329169461) (lf 84122371432583) (lf 84122371432583)) (node (lf 52228882915351) (lf 3375433) (lf 52228882915351) (lf 52228882915351)) (lf 12819325087) (lf 119311307448473)) (node (node (lf 95118293049483) (lf 67627146502203) (lf 95118293049483) (lf 95118293049483)) (node (lf 99517145063557) (lf 3244399) (lf 99517145063557) (lf 99517145063557)) (lf 118210990497927) (lf 52232641437727)) (node (node (lf 88520417976457) (lf 17249067233) (lf 88520417976457) (lf 88520417976457)) (lf 131403384971407) (lf 8117504253868195217548) (lf 15369543845))) (node (node (node (lf 10000343173) (lf 69826572574799) (lf 10000343173) (lf 10000343173)) (node (lf 7969822190145161576596) (lf 3260709) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622745) (lf 14295802005)) (node (node (lf 6198790635083801870468) (lf 66528440148023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 122608365592719) (lf 3457359) (lf 122608365592719) (lf 122608365592719)) (lf 1564833) (lf 6107521051)) (node (node (lf 7527046286980775231620) (lf 14020088513050675347548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127005875298439) (lf 3211639) (lf 127005875298439) (lf 127005875298439)) (lf 114912455614661) (lf 1144036915261587614)) (node (node (lf 46732801187861) (lf 3227907) (lf 46732801187861) (lf 46732801187861)) (lf 7583670289) (lf 114912858300615) (lf 16577781927))) (node (node (node (lf 4764917767) (lf 132507192058031) (lf 4764917767) (lf 4764917767)) (node (lf 10404369013426501148682) (lf 3309873) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1564859) (lf 14967038103)) (node (node (lf 9597722763) (lf 1144050110474928310) (lf 9597722763) (lf 9597722763)) (node (lf 53328528777233) (lf 3408215) (lf 53328528777233) (lf 53328528777233)) (lf 46734412128261) (lf 68725718556749)) (node (node (lf 43433863536647) (lf 115457138711704186634747966) (lf 43433863536647) (lf 43433863536647)) (node (lf 32438613270539) (lf 3244411) (lf 32438613270539) (lf 32438613270539)) (lf 58829979623499) (lf 123710025113761)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 7852171285) (lf 8781650092566125265038) (lf 66528037642281))) (node (node (node (lf 22541129293831) (lf 7584211049) (lf 22541129293831) (lf 22541129293831)) (node (lf 86322065875085) (lf 3277113) (lf 86322065875085) (lf 86322065875085)) (lf 2072757) (lf 48933972287513)) (node (node (lf 42333143932939) (lf 136905775554745) (lf 42333143932939) (lf 42333143932939)) (node (lf 15100813469) (lf 3195235) (lf 15100813469) (lf 15100813469)) (lf 1630279) (lf 1135030266232406172)) (node (node (lf 96217938911367) (lf 70927023841377) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611234469) (lf 3539327) (lf 11611234469) (lf 11611234469)) (lf 51132458688581) (lf 1892581)) (node (node (lf 100615985488007) (lf 3178773) (lf 100615985488007) (lf 100615985488007)) (lf 4228309015) (lf 132505178579089) (lf 109412288176133265261412394)))) (node (node (node (node (lf 1138823) (lf 68726792429613) (lf 1138823) (lf 1138823)) (node (lf 84628054144109948558278664) (lf 3375389) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524279119913) (lf 7852433477)) (node (node (lf 110511187370119) (lf 139104933028069) (lf 110511187370119) (lf 110511187370119)) (node (lf 52228882882575) (lf 3539273) (lf 52228882882575) (lf 52228882882575)) (lf 17114325175) (lf 136904298930329)) (node (node (lf 95117487743109) (lf 140204713140411) (lf 95117487743109) (lf 95117487743109)) (node (lf 1026919682362613892) (lf 3408241) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 127007486173319) (lf 140202833862871)) (node (node (lf 7674566190327676371080) (lf 141304224686305) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1071961176664260774) (lf 990906280989720716) (lf 7986815079))) (node (node (node (lf 11074117765) (lf 69826438324271) (lf 11074117765) (lf 11074117765)) (node (lf 1269787) (lf 3326247) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 7986683991)) (node (node (lf 7379454317793767399558) (lf 13798732086115580952630) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8191210140627843104910) (lf 3195219) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1515681) (lf 53332555817037)) (node (node (lf 25839664226315) (lf 17249050845) (lf 25839664226315) (lf 25839664226315)) (node (lf 57727112241161) (lf 3309943) (lf 57727112241161) (lf 57727112241161)) (lf 119310502109321) (lf 106390194929471084095537184)) (node (node (lf 10182981059645553156100) (lf 3293443) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 450613) (lf 113813078204559) (lf 62129454243913))) (node (node (node (lf 10134560903) (lf 140203773485263) (lf 10134560903) (lf 10134560903)) (node (lf 102265185861787) (lf 3227955) (lf 102265185861787) (lf 102265185861787)) (lf 12819325099) (lf 9076798002144061472918)) (node (node (lf 10403045515) (lf 66528440393785) (lf 10403045515) (lf 10403045515)) (node (lf 10805829789) (lf 3391835) (lf 10805829789) (lf 10805829789)) (lf 11953940565910847266820) (lf 123709890928845)) (node (node (lf 87420906365067) (lf 115457101795695841518534718) (lf 87420906365067) (lf 87420906365067)) (node (lf 10994736881380184383498) (lf 3391869) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 50033081278475) (lf 141302345441489)) (node (node (lf 47832447000599) (lf 3457291) (lf 47832447000599) (lf 47832447000599)) (lf 16443187381) (lf 114912858316945) (lf 108807456308923179341512744))) (node (node (node (lf 40134925950983) (lf 141303419363537) (lf 40134925950983) (lf 40134925950983)) (node (lf 14832345243) (lf 3211583) (lf 14832345243) (lf 14832345243)) (lf 12148121757) (lf 66526963769369)) (node (node (lf 24740957921293) (lf 1121531563521802424) (lf 24740957921293) (lf 24740957921293)) (node (lf 15100813457) (lf 3342691) (lf 15100813457) (lf 15100813457)) (lf 56630687899719) (lf 69825498701915)) (node (node (lf 7600770206283894702214) (lf 70926889590897) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119165653132) (lf 1294366) (lf 95119165653132) (lf 95119165653132)) (lf 59928551661581) (lf 1876069)) (node (node (lf 963857191877664902) (lf 3211543) (lf 963857191877664902) (lf 963857191877664902)) (lf 12819308727) (lf 132506252353681) (lf 16846250187)))) (node (node (node (node (lf 1409359877) (lf 110016824868412175078228012) (lf 1409359877) (lf 1409359877)) (node (lf 84122774184073) (lf 3490077) (lf 84122774184073) (lf 84122774184073)) (lf 11511308765289750364200) (lf 14832836821)) (node (node (lf 110510650499205) (lf 136905641074869) (lf 110510650499205) (lf 110510650499205)) (node (lf 86441664369572614550798350) (lf 3375437) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 105015911243935) (lf 9150593986187843240088)) (node (node (lf 112711552868493) (lf 68727732084845) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144912193109426215) (lf 3506545) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 40136939708425) (lf 140202833862815)) (node (node (lf 936836693155217544) (lf 17249018097) (lf 936836693155217544) (lf 936836693155217544)) (lf 3154485289) (lf 61029271330891) (lf 7449927751))) (node (node (node (lf 7231862348606289805445) (lf 61029808201775) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 50029725442059) (lf 3326251) (lf 50029725442059) (lf 50029725442059)) (lf 136901614182553) (lf 7986667543)) (node (node (lf 1812045835) (lf 136905775440087) (lf 1812045835) (lf 1812045835)) (node (lf 18144022470681) (lf 3342675) (lf 18144022470681) (lf 18144022470681)) (lf 140750240546976) (lf 51133398229021)) (node (node (lf 43431850270727) (lf 69827243729007) (lf 43431850270727) (lf 43431850270727)) (node (lf 92919941079177) (lf 3424633) (lf 92919941079177) (lf 92919941079177)) (lf 936859236700815496) (lf 123710025212121)) (node (node (lf 99516071190661) (lf 3391749) (lf 99516071190661) (lf 99516071190661)) (lf 1499317) (lf 131406606491847) (lf 57731273269289))) (node (node (node (lf 11208351879) (lf 140203773452463) (lf 11208351879) (lf 11208351879)) (node (lf 15944730714125) (lf 3391797) (lf 15944730714125) (lf 15944730714125)) (lf 16845856923) (lf 53332287348761)) (node (node (lf 13624369291) (lf 66528306077753) (lf 13624369291) (lf 13624369291)) (node (lf 123705863954585) (lf 3375457) (lf 123705863954585) (lf 123705863954585)) (lf 112713432342661) (lf 123709890863261)) (node (node (lf 96216999387271) (lf 9445881521099734106302) (lf 96216999387271) (lf 96216999387271)) (node (lf 129204361732267) (lf 3506557) (lf 129204361732267) (lf 129204361732267)) (lf 12175328519691929477130) (lf 9445746397716005191840)) (node (node (lf 10256777044238889312262) (lf 3211535) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 12148056213) (lf 132506252353743) (lf 8255283307))) (node (node (node (lf 22541666164741) (lf 140753663541456) (lf 22541666164741) (lf 22541666164741)) (node (lf 10537312397) (lf 3195205) (lf 10537312397) (lf 10537312397)) (lf 34638576082975) (lf 123709622509721)) (node (node (lf 42333143932933) (lf 69827377979499) (lf 42333143932933) (lf 42333143932933)) (node (lf 55528357404677) (lf 3359079) (lf 55528357404677) (lf 55528357404677)) (lf 47834057990151) (lf 53332690001951)) (node (node (lf 1140973581) (lf 141304359002361) (lf 1140973581) (lf 1140973581)) (node (lf 7449600047) (lf 1638472) (lf 7449600047) (lf 7449600047)) (lf 12249124504285601153036) (lf 7047258149)) (node (node (lf 1253401) (lf 3326231) (lf 1253401) (lf 1253401)) (lf 12819292327) (lf 712789) (lf 62129722712141)))) (node (node (node (node (lf 2483200005) (lf 62129856929839) (lf 2483200005) (lf 2483200005)) (node (lf 119309428007063) (lf 3440927) (lf 119309428007063) (lf 119309428007063)) (lf 101717107875993) (lf 14832804037)) (node (node (lf 92919001391241) (lf 69827109511271) (lf 92919001391241) (lf 92919001391241)) (node (lf 122606352326799) (lf 3539277) (lf 122606352326799) (lf 122606352326799)) (lf 140200551833775) (lf 6241869851)) (node (node (lf 112711552966797) (lf 114852675792889672658419804) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005338443943) (lf 3277173) (lf 127005338443943) (lf 127005338443943)) (lf 12101460469257547055112) (lf 140202699514015)) (node (node (lf 46731190542357) (lf 3162371) (lf 46731190542357) (lf 46731190542357)) (lf 7583686697) (lf 12322848423038629232654) (lf 16577847527))) (node (node (node (lf 4764803079) (lf 132507192090831) (lf 4764803079) (lf 4764803079)) (node (lf 50031738707979) (lf 3522863) (lf 50031738707979) (lf 50031738707979)) (lf 8254906427) (lf 16577667287)) (node (node (lf 2885902347) (lf 140204310192311) (lf 2885902347) (lf 2885902347)) (node (lf 53328528793625) (lf 3473749) (lf 53328528793625) (lf 53328528793625)) (lf 42336097181701) (lf 53332555767837)) (node (node (lf 43432789794827) (lf 69827243532351) (lf 43432789794827) (lf 43432789794827)) (node (lf 828755251310133384) (lf 3539321) (lf 828755251310133384) (lf 828755251310133384)) (lf 1663051) (lf 123710025179345)) (node (node (lf 954862087250813060) (lf 3514795) (lf 954862087250813060) (lf 954862087250813060)) (lf 1482805) (lf 8781650092566125297862) (lf 66527500738633))) (node (node (node (lf 13356032135) (lf 9372026984762366017710) (lf 13356032135) (lf 13356032135)) (node (lf 85837127537679366701088780) (lf 3424567) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12550774941) (lf 53332287332425)) (node (node (lf 15944059559947) (lf 113643749955258445950812216) (lf 15944059559947) (lf 15944059559947)) (node (lf 88521223381137) (lf 3490145) (lf 88521223381137) (lf 88521223381137)) (lf 117111747289221) (lf 139103053652125)) (node (node (lf 113811198713999) (lf 9408965512754617893054) (lf 113811198713999) (lf 113811198713999)) (node (lf 1417261) (lf 3408255) (lf 1417261) (lf 1417261)) (lf 129206509461643) (lf 843877)) (node (node (lf 118208171548823) (lf 3440913) (lf 118208171548823) (lf 118208171548823)) (lf 3825655847) (lf 132505178579145) (lf 7449960523))) (node (node (node (lf 40133852274697) (lf 68727597867093) (lf 40133852274697) (lf 40133852274697)) (node (lf 34636831121435) (lf 3342661) (lf 34636831121435) (lf 34636831121435)) (lf 69823216672799) (lf 123709622493385)) (node (node (lf 81000834017446539126980612) (lf 68727732002875) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773348927599102173188) (lf 3211625) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12027736550504854511622) (lf 69825364451407)) (node (node (lf 88520417992845) (lf 141304358969569) (lf 88520417992845) (lf 88520417992845)) (node (lf 91277957943849737030778894) (lf 1966192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 121509793849485) (lf 6778560549)) (node (node (lf 31337759301641) (lf 3473689) (lf 31337759301641) (lf 31337759301641)) (lf 16577388711) (lf 1761493) (lf 59930564993069))))) (node (node (node (node (node (lf 141837671120900) (lf 68727060930605) (lf 141837671120900) (lf 141837671120900)) (node (lf 48932092846101) (lf 3277083) (lf 48932092846101) (lf 48932092846101)) (lf 66524279136297) (lf 6241820741)) (node (node (lf 92918464454791) (lf 64328208916533) (lf 92918464454791) (lf 92918464454791)) (node (lf 34636696870927) (lf 3408201) (lf 34636696870927) (lf 34636696870927)) (lf 17114325179) (lf 136903762026649)) (node (node (lf 112710479093899) (lf 13946297033705294348346) (lf 112710479093899) (lf 112710479093899)) (node (lf 125906229469349) (lf 3285391) (lf 125906229469349) (lf 125906229469349)) (lf 127007083520135) (lf 69825364418591)) (node (node (lf 114909770817677) (lf 141304224751857) (lf 114909770817677) (lf 114909770817677)) (lf 131404458746023) (lf 936861435992506508) (lf 134155788124324))) (node (node (node (lf 11074084997) (lf 69826572574767) (lf 11074084997) (lf 11074084997)) (node (lf 7969822186296669536392) (lf 3309861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622837) (lf 16443416725)) (node (node (lf 7379382255801213173892) (lf 69826975162455) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7010483411371519295630) (lf 3490127) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 2105535) (lf 8255135771)) (node (node (lf 7527046286980976582788) (lf 14020102025498824900700) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1035927981128999046) (lf 3228023) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 119310502125765) (lf 1843297)) (node (node (lf 10182836931263069331460) (lf 3252619) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 7583637521) (lf 131406606508239) (lf 15503777959))) (node (node (node (lf 4765048839) (lf 140203907735759) (lf 4765048839) (lf 4765048839)) (node (lf 87421711769739) (lf 3326257) (lf 87421711769739) (lf 87421711769739)) (lf 1532075) (lf 16577650887)) (node (node (lf 10403029131) (lf 2039929) (lf 10403029131) (lf 10403029131)) (node (lf 53328528744465) (lf 3424599) (lf 53328528744465) (lf 53328528744465)) (lf 55530505150469) (lf 51132995575837)) (node (node (lf 43433863667727) (lf 115457138711704186634616894) (lf 43433863667727) (lf 43433863667727)) (node (lf 58827026554891) (lf 3277179) (lf 58827026554891) (lf 58827026554891)) (lf 50032947060747) (lf 141302345474265)) (node (node (lf 47830836387863) (lf 3522823) (lf 47830836387863) (lf 47830836387863)) (lf 11363716797751741415444) (lf 114912858317001) (lf 62129453998121))) (node (node (node (lf 40133315338247) (lf 7584194665) (lf 40133315338247) (lf 40133315338247)) (node (lf 10537361557) (lf 3309881) (lf 10537361557) (lf 10537361557)) (lf 1417373) (lf 66526426865689)) (node (node (lf 42334217674763) (lf 1153058410315284696) (lf 42334217674763) (lf 42334217674763)) (node (lf 10805780625) (lf 3228003) (lf 10805780625) (lf 10805780625)) (lf 47834058006599) (lf 1135028616360984732)) (node (node (lf 113810124955783) (lf 70927023808625) (lf 113810124955783) (lf 113810124955783)) (node (lf 95119232770189) (lf 1179664) (lf 95119232770189) (lf 95119232770189)) (lf 59928551710789) (lf 1925349)) (node (node (lf 118209782210711) (lf 3227925) (lf 118209782210711) (lf 118209782210711)) (lf 7986470967) (lf 132506252353737) (lf 16846282987)))) (node (node (node (node (lf 9262121092) (lf 59930162339885) (lf 9262121092) (lf 9262121092)) (node (lf 84628054252200188107210772) (lf 3391773) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279119897) (lf 5704818709)) (node (node (lf 110512261111943) (lf 139104933028053) (lf 110512261111943) (lf 110512261111943)) (node (lf 86440483642843358226989070) (lf 3244363) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 12819226783) (lf 136903761928345)) (node (node (lf 112709673787525) (lf 138555311341754) (lf 112709673787525) (lf 112709673787525)) (node (lf 1026919682631049348) (lf 3441009) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1035945575462789254) (lf 123710025162911)) (node (node (lf 936828446616682632) (lf 17249050865) (lf 936828446616682632) (lf 936828446616682632)) (lf 1071952929991475342) (lf 1695823) (lf 7047274567))) (node (node (node (lf 13221601413) (lf 61030076637231) (lf 13221601413) (lf 13221601413)) (node (lf 17044376608779) (lf 3244331) (lf 17044376608779) (lf 17044376608779)) (lf 12416524441) (lf 6376054807)) (node (node (lf 7379454317793767399556) (lf 140204444672231) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8191210140627843072142) (lf 3227987) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 2105529) (lf 68725987057755)) (node (node (lf 43431850270731) (lf 16980549853) (lf 43431850270731) (lf 43431850270731)) (node (lf 3825541129) (lf 3342711) (lf 3825541129) (lf 3825541129)) (lf 119311039013001) (lf 12987084341976450695200)) (node (node (lf 86321931657349) (lf 3318163) (lf 86321931657349) (lf 86321931657349)) (lf 483381) (lf 131406606491851) (lf 62129454243881))) (node (node (node (lf 11208302727) (lf 140203773485231) (lf 11208302727) (lf 11208302727)) (node (lf 102265051635850) (lf 3277107) (lf 102265051635850) (lf 102265051635850)) (lf 12819325083) (lf 1777753)) (node (node (lf 11476787339) (lf 66528440295513) (lf 11476787339) (lf 11476787339)) (node (lf 123705863954589) (lf 3473755) (lf 123705863954589) (lf 123705863954589)) (lf 11953940565911115702276) (lf 139103322218709)) (node (node (lf 96216999387275) (lf 141304358887647) (lf 96216999387275) (lf 96216999387275)) (node (lf 10994736881380318601226) (lf 3416479) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 58829174300683) (lf 123709622460577)) (node (node (lf 30238650327047) (lf 3522827) (lf 30238650327047) (lf 30238650327047)) (lf 1482917) (lf 123709085573321) (lf 108807751456828358694338600))) (node (node (node (lf 13745036271621) (lf 17181843694) (lf 13745036271621) (lf 13745036271621)) (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (lf 16979959965) (lf 66526426767385)) (node (node (lf 42333143965709) (lf 1153058410315055288) (lf 42333143965709) (lf 42333143965709)) (node (lf 8264866511433774596240) (lf 3391845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 47833655336967) (lf 53332690034719)) (node (node (lf 7600842271574514024582) (lf 70926889590881) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1433647) (lf 1376296) (lf 1433647) (lf 1433647)) (lf 12249124504285601153092) (lf 7315726437)) (node (node (lf 963870386419859607) (lf 3227927) (lf 963870386419859607) (lf 963870386419859607)) (lf 12416639143) (lf 8855446076609906966728) (lf 16846250155)))) (node (node (node (node (lf 4630585349) (lf 1957999) (lf 4630585349) (lf 4630585349)) (node (lf 101715094462613) (lf 3522845) (lf 101715094462613) (lf 101715094462613)) (lf 12416639145) (lf 14564368581)) (node (node (lf 92919001325701) (lf 1135043461982617780) (lf 92919001325701) (lf 92919001325701)) (node (lf 86441664369572614550765582) (lf 3391821) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 140200551866543) (lf 9150562459341049888920)) (node (node (lf 95118293049477) (lf 68727732084829) (lf 95118293049477) (lf 95118293049477)) (node (lf 10847144912192706764806) (lf 3539313) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 57729259986953) (lf 140202699579599)) (node (node (lf 1220629) (lf 17249018081) (lf 1220629) (lf 1220629)) (lf 3154485265) (lf 61028197556239) (lf 7986798663))) (node (node (node (lf 1105927) (lf 69826438094895) (lf 1105927) (lf 1105927)) (node (lf 50031738724379) (lf 3391789) (lf 50031738724379) (lf 50031738724379)) (lf 9150418326558640242840) (lf 103367511432038939215052822)) (node (node (lf 5033271307) (lf 136905775440055) (lf 5033271307) (lf 5033271307)) (node (lf 18144022470673) (lf 3375445) (lf 18144022470673) (lf 18144022470673)) (lf 1613893) (lf 68725718605853)) (node (node (lf 25840603766799) (lf 69827243728991) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716168335497) (lf 3449251) (lf 101716168335497) (lf 101716168335497)) (lf 972888033719779464) (lf 123710025212113)) (node (node (lf 117108257235077) (lf 3416479) (lf 117108257235077) (lf 117108257235077)) (lf 1532085) (lf 122609439662223) (lf 66528037642341))) (node (node (node (lf 13355835527) (lf 131407143362735) (lf 13355835527) (lf 13355835527)) (node (lf 51129237069837) (lf 3424565) (lf 51129237069837) (lf 51129237069837)) (lf 1532077) (lf 66526426882121)) (node (node (lf 13624500363) (lf 66528305946681) (lf 13624500363) (lf 13624500363)) (node (lf 10805829777) (lf 3408225) (lf 10805829777) (lf 10805829777)) (lf 117111478853765) (lf 139103322218653)) (node (node (lf 113809185431687) (lf 9445881521099733975230) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816082649227) (lf 3539325) (lf 102816082649227) (lf 102816082649227)) (lf 12175328519692063694858) (lf 9445746397716005126304)) (node (node (lf 10256777044239291965446) (lf 3244303) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 16443154597) (lf 123709085573265) (lf 7315742795))) (node (node (node (lf 40133852209157) (lf 17181843664) (lf 40133852209157) (lf 40133852209157)) (node (lf 14832345237) (lf 3227973) (lf 14832345237) (lf 14832345237)) (lf 69823216705583) (lf 136903762043081)) (node (node (lf 42334217674757) (lf 69827377979483) (lf 42334217674757) (lf 42334217674757)) (node (lf 55528894275589) (lf 3457383) (lf 55528894275589) (lf 55528894275589)) (lf 56630151012359) (lf 69825498701903)) (node (node (lf 1140973577) (lf 141304359002353) (lf 1140973577) (lf 1140973577)) (node (lf 7449468943) (lf 1671244) (lf 7449468943) (lf 7449468943)) (lf 12249124504285601103884) (lf 7852630117)) (node (node (lf 13745439023113) (lf 3375385) (lf 13745439023113) (lf 13745439023113)) (lf 12819292311) (lf 745557) (lf 62129722712109)))) (node (node (node (node (lf 4630683653) (lf 69826572574823) (lf 4630683653) (lf 4630683653)) (node (lf 119307817394313) (lf 3473695) (lf 119307817394313) (lf 119307817394313)) (lf 136901614297257) (lf 16443482325)) (node (node (lf 110511187435657) (lf 69827109511255) (lf 110511187435657) (lf 110511187435657)) (node (lf 105014031999119) (lf 3359055) (lf 105014031999119) (lf 105014031999119)) (lf 140200551833759) (lf 6376087627)) (node (node (lf 6346382602072256233604) (lf 14020102025499227619436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100616656707719) (lf 3309941) (lf 100616656707719) (lf 100616656707719)) (lf 12101532526851584983048) (lf 1144037465621446862)) (node (node (lf 46730922074117) (lf 3187075) (lf 46730922074117) (lf 46730922074117)) (lf 7583686673) (lf 12322920480632667160590) (lf 16040911047))) (node (node (node (lf 1543626759) (lf 132507192090799) (lf 1543626759) (lf 1543626759)) (node (lf 10404224882845128286218) (lf 3178801) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 3959775259) (lf 14564384919)) (node (node (lf 5033385995) (lf 135805189939383) (lf 5033385995) (lf 5033385995)) (node (lf 53328528793617) (lf 3490133) (lf 53328528793617) (lf 53328528793617)) (lf 55531042054213) (lf 68725987057741)) (node (node (lf 43433863536651) (lf 69826975227999) (lf 43433863536651) (lf 43433863536651)) (node (lf 101166412513416) (lf 3162491) (lf 101166412513416) (lf 101166412513416)) (lf 50033081294923) (lf 141302345490649)) (node (node (lf 954862087519248516) (lf 3522821) (lf 954862087519248516) (lf 954862087519248516)) (lf 3825639445) (lf 8191291231262545068174) (lf 66527500738601))) (node (node (node (lf 7305658333200028598407) (lf 9372022478413690945710) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10478164982626875818004) (lf 3506487) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16980074669) (lf 66526963769429)) (node (node (lf 24740152582155) (lf 113643491687329514818043960) (lf 24740152582155) (lf 24740152582155)) (node (lf 10805813401) (lf 3514795) (lf 10805813401) (lf 10805813401)) (lf 125907840311429) (lf 1135030266232471756)) (node (node (lf 96217938911371) (lf 2105473) (lf 96217938911371) (lf 96217938911371)) (node (lf 7315234829) (lf 3441023) (lf 7315234829) (lf 7315234829)) (lf 128656552321162) (lf 876645)) (node (node (lf 100615582834823) (lf 3457297) (lf 100615582834823) (lf 100615582834823)) (lf 3825655831) (lf 114912724066449) (lf 8255266891))) (node (node (node (lf 40134926016521) (lf 68727597867061) (lf 40134926016521) (lf 40134926016521)) (node (lf 52229017165851) (lf 3211591) (lf 52229017165851) (lf 52229017165851)) (lf 69823216607263) (lf 136904298930389)) (node (node (lf 86321394720907) (lf 68727731871803) (lf 86321394720907) (lf 86321394720907)) (node (lf 99517413531813) (lf 3359083) (lf 99517413531813) (lf 99517413531813)) (lf 118211393167559) (lf 52232909873183)) (node (node (lf 88520417992841) (lf 17249067257) (lf 88520417992841) (lf 88520417992841)) (node (lf 96218744414351) (lf 2031736) (lf 96218744414351) (lf 96218744414351)) (lf 121510062301325) (lf 107598678076773038304034852)) (node (node (lf 48929945346057) (lf 3490073) (lf 48929945346057) (lf 48929945346057)) (lf 16577388695) (lf 1753300) (lf 68727060930661))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d34491892718131a9c43f8c0896232c4c5884c418422309e13e8ad888db2de44238b7c88bb11b422e83ba984b0aac156815303e1307e6128225045601340f9497b92f62dfa13fcadf15b909f659b89fa840309545b5822d032e036c159827908ce2dc4100827d057e03c45bd86d516ed09f6100827f04fa09545b5819701b608b4159846308b20eec1ec846716e211ac5c082790d5602d45b38c1f0daa1b445bb85ff102218ac6008c4316d2309c20d84af07e60fbc5bf8c4b170630dc6208c39902e30ec5b9839302ba2de44128c3898971c34623c95712b61f9c4874c27816a0954159819701b62dac1168279040209f413f8b67183e30046138c4698932f646224c47832e0acc12a8b6b01b608b460f8279016a080413e827f16ce300400c8bdd0969311645c88ee97bb065c5b5822d08c611641dd82790da217fc6218b690c5611ac5c0846716e21b545bb881107b21aac4c289990e922e0c5be8191186e302c5a589c516b22524413882517ba2dca621c41903c630c2600cb6b0da217fc315846b1702119c5b886d516ee2044231845907760f64355819707ee0fb4244848d094e0fe45b98b8318622da46008b7f186e30ec620c961187f248c4a48b4b187b2d6c5ac4c3b902e209c61ccb7d0bda21d261bc8f90d4e090c50289a7149a2abc1d981a10bf530c633a8224983f2d9c100827f04aa036c15980b500322dec15e8b69034e03ec04ec19716d608b413c846b08c611641dd85630832027461d8224813b065c5b5822d04f21aac2358b8108ce2dc4231845907762dec618856308320ffc61c8b7f187a12d404e8c3b0455027604e8b6f183e2e0c4c18c36987b193c334822b013e2dd261cc563187230ee30a86de9873065c11588ef013a26545b78c3787462df261acb0d18672d3c5a64c318832065c1fb848d044a2e0c3278c1e834f27444e9899f134e280c4f381a703520ebc617c5f70485307e4b28811183d080612a8b6b032e036c11682b308c611641dd827916da122c60d8b6918422dec163820098431b442ff81e70e1e0aaa100cb6704aa2dac11682b308c611641dd8b6d091611ac5c08b7b0402079c15582a70e321c6c094815916f22e0c5b98965185d08065bd8b67032e08b415980db04aa2dac13c846308b20eec5b68c1b16d20804245846716e211ac5c086ab016a00646108b7f12de30c461583f118660aaa603cad7136e2d346034c31832e08b415980db04aa2dac13c846308b20eec5b68c1b16d20804245846716e211ac5c080b5003230c44b78b6d032e2dac11682790d560ab4619c6e90e5217fc56b86010db626dc5bb8b4d1022301e4918927088221fc6034c3184aa2dac2358b8112de2d9c5b6846716e204a40ac815b16e62de46178b8313060e645be4c07980e08fa617cb67032e08b415980db04aa2dac13c846308b20eec5b68c1b16d20804245846716e211ac5c086ab016a006460e88370e522b5456b89c5136e2a7c5a685a118161a94408824101f6280c5a089d0985b02545ba4c2b891612d2614cb1116262b6a611c957170530865bd8b6b045a118c22c83bb0916106c6118c21184f257c25a4c2196d6065c116846308b20eec20d8279184223bc612c6150bfd2ebe5d78b4c98470ffc45982ab054e056c38f4c2196d6065c116846308b20eec245846716e211ac5c082790d5626544bf8b7d170630744038c1f98162d344db8ad70e51307637486f7055a056c5bc4c1b8916076c20c82ab044a306630a86390bfd305e048800e982b251c4a487931155304e1f683ba982302745b74c0f9242248c3bb8888981b13ac2ce4c0b9246249c47c88f7078a1844604c243180f06b4602ca0316822792601c4d50a7530065ec88ee97ff0fcc1f6895697fb2f643ac4bfb821a043c5b8880916ed2fe6388885902ba175c2e24bf7902e20945ee839097eb0ba41144bf3911e224444685ff07762f5438688b1093a256a5f1c49717c52fc636785fe97df1c34458895697d722345f58bd5116225525f6c71110b225625f5c88f0bfd2fa60e0819703ee2f9e1108b6897cb213c485895497b319cc5ec4be3893a0eea5f0c199033a2eda5efc4bd09722ede0038bb70bf52f760ae8b7897b71d5c3ad863917b319fc2ff4bd782aa053c00748e591ca0d025eac84f10aa1daa5e9c87b11c5141e29d853909a613543b58507001d2f462ed8ba50a7614e43a884d10c8217fa5e5c92711c62f2c5a64bcf8c26284459b8aba979b283c5e5cb4f166512462488b7297931cac2bb8bc795ae2f165a78a96978705740c74bc1942a2efe56f8b54977b21cc5be4ba395d61d8a304c6c3174618245558b4116312eee00389af13592ee639887330df21b045bc85cd16ed2ede5588bb5960e26a25d9c95317052ec620b842307752ebe5a78ad6975b20fc5b94bab95ae2ea65a78a0e974f28645ad8ad4885710ac20f83ba974b19c433e85fe97471ac435e85fa85b30b645b34ba18d861cca5cfc5dd0ba22ddc2a18b78973b05440ab817d001e13542c246098c12222a5cdc10106a60db25ccc5590b112e5e1ff81dd11852e563e1866911b10c765b7831d16e52e4e2e384d50b7a2e462ad800e867b0cf45b74b8f8f8619a428d45a58b1616942c64b8d8bbe134c2c64b8b81a215825c4c5bd0b8a03442af4b8791c623641f088ac970b148c28d803d09f9) (ReplayFast.packedGroup 6 0x182c45e8c06985f08b45b5819705ca09e463f8c2116da1b442ff8c4316d20f641df8c2f087631244cb89850e922dfc5c18195032210440258b6f0126003c4af8bdd0e1205445bc4c49880608b45b5819705ca09e463f8c2116da1b442ff8c4316d231245bf841116de12d4600848d17061c245bc85d7032a06440438c5898430b942458c2088bb11745b84c89889611144aa4b9997322de2643cbd911e12f465e88b7498fb2cec4ffcadf13fd28265698a0898eb179c5ba4c71888a0eea637c64f0cde1d642f48b7498d72f6445888ef180e304e1e484451825302e2f68876980f1c344ab844b18952aae5ad8a18813b09545b5846b0139280e59288aa934f10044d2cb6f06322dca4cfc72b15aa2b644e289b9143227ec1ed409d84aa2dac63a809d12be2dec5c0897116fa25945c1886f1092267a423c817108e16845bc499f96e60e5c2338b708d3b2694003409d84aa2dac235809c8c17121c24683ba8763263c43b41fb931e17444258872834f148c28e878f09f9027612a8b6b013a0b345b682df16d231d45bd8201016a00645c0817502f2069c5b586bb0d3a182c60385fb18fe071c37a83d90e622b5456c89c5137228644fd8297042210ec1df8243180a269a0d3c1fb0e662b5456b8ad9138a26dc4dc8a19169a27ec0d386fb050a1bbc37a8211077e0ec41218a031412267c4d789e5169206b43088c0b1242277e3ea890887630ec463e41a787b6277c4cf89e5034e269c1df83c5042224840e186a7000e090c63789a483f719840fd86ef1556301a0fdc1fb0e5e2b5456b89c5136e28645a6829718d610ec1e289210d4e31c2642c9a5006e001a641c83d10861daa640c87716f931fe22c84630775282e4d98a0a87b7071414b83db0421269e1d981ad149a17dc4d38a050485069e1d781a693bf26744ef80070876070c09882969883072c1084a4998821cca4efca031492090c4ef83b298fb110462a892098f721245f1838c98f30d9419c4c778876090a63ac09d04aa0b865b582e116cd31ce54f8b5b1509313662681ac8c171a743058aab95562abc4cf89a713ca281412183af035931764208c5c98e3301c1218aaf18df2ca45024c6d908e21d259fcb41167d31ae330866d035a27944f5899f135e2aac58f8c070d4e303a2f5c5eb16e931a65c18c67909221ba632ca490765311e5ba85eb10ed30be1d98a49149a267c4d389e5140a30bc0d64c0b8cc218443998bff975e249a04ecb7b04aa2dac116819701b609e404e8bff08ce11642318b7101e22ddc36d85ff188e302a62ac3c50c2206b44f2899f14922aac1d9823b0bf5311e1dd8b8112be25bc4b28b7f1706106c45c848d188a18e46234c0b803202d412a8201032e036c5b5822d04f21aac5ff8b8108ce2dc422c8463077603c45bb86db0bfe31941d283a1072e0d7c5be8b6f16e62ec424484b5132a260c5bf8b830cda31546054c65832e2da420c81e3044a18f41d0839716de2dcc18c84890801318e4f48a21976a001a4dec9bd144131862fd89e516822aaa62fc3030f0d314611183f1045531361d989e516822922604c845107e1daa051c0a316dd301e32a86610bf52ffe23786dd16e203c45bb4ba792661c7a4efc6a7078a248236fc64b0c860aaa11fc8e90c7a23c20d3c1ad08821844490414195b603ee58989de813b09545b58b7b08d611642318b81077602744af896f12ca2dfc5c1841b091a12d204ec25516d6065c06d822d08b2118c1dd83d908ce2dc42358b8116ce09e43558b7b040202d400c823f013a301c31586df0ac603ec4e881a7133e26745248ae3000e05045d38b7f0cda1ccc56a8ad7138a26dc5ac8b4d18be201c3fd880d16fa1d8c4c18b830df630dc44e8921128e21fc21d83b2974f065c5b5822d08ce2dc42358b8104f21aac4ca897f16fa2e0c4038c4c8283070c1dd86ab174e2dfc3368141096a100c20b83f316de01a410889fb13722b6439686e90df61be45c18b7917fe256c426890e974f1aac45c841b11de193c25a814188e612242468b731706050437d8297174e1cb2603c09d0bfd06a64778b7e813b2dac0cb822d08ce2dc42358b8108c6116413c86ab16f6180436d8b771022301c04e81a918a22dfc336873315ae26dc5a68923124e11046044c5192fe2e0c626c6fb18a106a61dd8b810d5612d420d8b7f0cda1ccc56b89b7169a248c60588f308822e0c62686e917fd02765b58197045a09e436d8b770c022dec5b481a9013a279437786f5189f267c55585fa980f2dac2358b8108ce2dc436d8b771022185422c846307761aac0cb83f707da123425383f9044a2e0c4778b690df6302c5bf8b4d0cda313a11fc0db04aa2d9c10080b5003208fc07d819716d608b4235856304f2301c36f4c5f9246249c220887f0765301e0cb8b6b045a11ac5c0846716e2204413c845908c60eec5b68c1b16d2122c3558b7b0c02317c6158c6116fe19b4603873298c308b44bf8b83183a31466288c0a98bf122c11683f108360aac5bf86e90cda31343968441177f2b745df892298bb20ec3b548e791ce2dfa62dc8f116fd28e65ad8a3898b3054462bc093001d025604a800e98ab2ebc3994c53940a2ca45264c51969a26dc56b872e84832dd404a8bd6847f274c4d389e713a2267c501823f04820ebc2fb81ac989f26dc56b872c989b19b43968ad7136e)) (q (ReplayFast.packedGroup 6 0xe144374cfb90f6249a44ac7e910e102be4d58894815b02bc00480ac99f3075c2fd89ed19ef2d0c5564ca58ec6329400345658ace159267ac1390e1233b2679c66f0f7a148a516c3d7061926ce4d98a2c99e325244a588f511ee33be44f889d0f2133b60bd89d9138a2a7c675c5a30b4213a4674c4e7107d339e1a8838a99cb14fc5ef4ce393762ce2670c22504560134657c023001d256e0458097001d21ce1128b68907f14fc2a087918bf61d8c6578ab08acb12dc2b2862910f2249a39ec2db09691cd64ac8b828e271e643c88520812b2db45be8b67012a1c4c39a8bd916fa2db439e8b7316fe2db416d8b7d10e6338441f487396fe0b6c38a8b8312c22e0466e883f87362dba39ec2db17b22dfc4ad870f0e2a1cf42ff8b830c3225845c0845b10e624c441f891092b72dfc24784b50792338421b83b907e20fcc15582af019a093c2358b8112c22e0c424895a8e6b1c4c5be8bd90e69337e22b846107751cd639a8b6d05b6338c5bf471396fa2db416d8cdf0eaa33945bf8713091612141dd842707a623c24abc5fd18fe1194373471396fa2db416d8cdf0eaa33945bf87131702119422d8cd307751c4e5b68cdf05b61d546728b7f12261c4c2fe86e7180e31fa389cb6d05b61d546728b7f12ae1c4c2ff495785b6334c25a84270776112c224895717de0aac1568053194d339616d8ce399c2231c671848b090a124c1dd8b8308ca25845c04ce3896a0f2421b83b907e20aac157826d019a093a670c8c719ba2e044b08b83092612d45d884170892112c4ac895710821b7c4614cdf96da0b6c38787150bfe1c4c5c08c2116de3376232845b07762ec46154c21970211a4610489595d21d8a389cb8316da25845bf871316de334c44a842718620eea669c48b083612d2618c45718430e845b84ae795ce1d8a44ac8f1112a0eec24284b48e2710c425a88f10916121444a83ba8c4f1c4c5bc4095812a0b6c21784b50916121424983bb170611941e98b8112c22dfc34688f084d3139c2d1409599a62e0416d8627012a17fc33a81dd0eaa1b9c1208c31036209a461083ba9863310c6188cdb884a0eea120c48504920aaa04accd31702189c16d86810eaa0254212841908660eec5bf848512c22e0c224844b04820aaa04ac09516fe25845c184930969189e16d870f0e2a17fc5c1868112c22dfc21988f10c4e089415184b499ab14fc2a18bde99a70b6c66a8bf119a633743ad4cd399a6179c66a8cdb19bb1a042ff4cdb85b6116c2ff8cdb19b208a266dc45b03b611941dd4cd9844a00940d981b9015200340258cd7849e0eec24582a699ab0b6c2fe86750e1e07743aa87590dae179c6698229044a009405481bf001a012c1db824f0551334e212841908b60eea668c191032a053412a4ccf8db217fa04cc08d0132003a4f5c9af13d532fe2e38cbe94a7294c2fd89b31569331609b813916e62de44258cc4999b293c1d94ccb800e052c4d08b4313a9279e59489e68b972de42e58b9099530d4c41f8845195133263e38522972316342c480291721331e64a89dc998b172c4394cc392b62e0a5dacbb5076511be2378b80998302dc05985a0997f1624656ccad0ab6156433b8506850b05341424cbd90a22dca65dc9c1144526c600389b3136132e628e85210ee6133a429c853170532de4d18a7e996b1e843b54cb389360eea658c3b30ec6293c657cb0715d132b62ad85590a0e1a0c2ff4cab899e148a4ddc9bb15152ed60038bb5149d0e461c88b7299531dac181836c994f0ffc0f8495592aa2e0a652c9ad15a62baa5cccb9916ed32266448b8299471a1c44788f099430cfc5b74c9f96262a925cec15102ae2e7400785ad09aa14d264ec2d1193705640c5420185a2080264cc92113be249a64bcad9192b2cdc544422188920b741238b97045608840ec81dd03b6003c2ff83bb0c2e0f3c01a4c9387260e4418c8351077532462678c2f800e30bc53946e384a61b8a647c5cb16f122c64588b82991b1bdc4a54c59908a20fc3b5830318b20ce2634cc6916e5318e63181aa9917172c2ac858698df0ecc4d98a5298b30e041b64c578bca21da624cc61035531162d08c3b95aa30e65ad8a9e93a303f400389d1185f2d044ce4c1798521cca100c201010a0652600c35516e52f762df8b78972f021460b428582a6003a12ac08718ad09064ab89590f3a2e5a100c191032a053460b40958c2a187c47840198032065c06d822d016a09545b58201013a0b9413c86ab0dae1b54368846718fe17fc5c08b7716e20f64621862b01e220445b48b6718422db462a8c2f1802257c4cb89850e92249c5bf8b83032206545a68061136e27e404a824117b90256030804b050a1c241088b790cde054404a8b7498032dac0cb822d05ca09e436b8b810da217fc63f8463117a2e0c6038b7f12c2065c5b5822d05ca09e436b846318fe1b442ff8c0716fe22f45c18c2116da310c5b48b810daa2ddc2338b7110221aac4938b4b169a27144db8b5913f22ccc61c8191032a01846008241850611fc1088b730cde090261cc7370bda17a46378b7d16ea1f0c4714c01832e2dac11682e504f21b5c2318c7f0da217fc6038b7f170218ac6218b6907b222f45c18c3718422db40c88c3b16f21c246008949096a0fbc61c4c3b82ba1c2c5b98c6f187608441428948980f2f6420d8c44917b) (q (ReplayFast.packedGroup 6 0x1c8e393893304f61c8a38ccb6d0e322de238ecb7917061c745b6429d853a2db2150c2a116d91c565bd8b830e2a2db2313cb7b0c4e2db2387cb6d0e1e2dea3adc75b16f51d4e3a98b7a8ea31d445bd47598eb22dea5cdcb7316ce2e6c5b8487190e22df2437c86f16f91b9e48982530ac61b9a16dcb6d05b62dea4bfcb7f12fe2e0a4cbcb7f132e2dea176cb6705da2dea428c85110ae1daa38fc71f055d04465b3811116e123c64ba889111e134ee493892310fe23e41d94d3991c234de56c8959966e2cd24a9c95907f2254a36ecb810dba2dda69ac2bf0df61cc2155c2ab04520abc06680988d031a0433a85fe8d171a2c5b44d338eb21d6c3858bf09a63109c20d83ba9a5f227c44e8cf789f617ec67b8a7e8633076c18c841d080134b643e887b19dd34ae43e819d0cce28f2694c25f0416345e5078b4f13f128f61098c7d11c516fe2ad85be9383270451e4d158b02043c081800f011214142994d11833a098a685c1390e120a5a684c4ff0b7d088e1118b6893c32b7c4f04d0784c2097c07480dd19fb066c5da4cfb99ce236c46c840f0cce294a678c923124e23e447b8ce790fa21fc5294caf818a32ba66dc6cd0bfd321e2ed8ba50eb10a9e4fd8059054d307e0ca810f050a064a529ca5307652866336873093f70a9c156864503e1271635f89650e5d26e61a884830719027656a8ad9138a26e450c89fb0522027410649b786320ed4649838d10ef012c067800e867f018419f4749867e0ce4013830e8bcf106466d42a5854e2db2112c023024102b643b85e70bda26dc05682a50e961d2468a86150c4208942fe84b506f60fdc60f49b7854a21dc3a587490fce26dc5b64c6799ce2dca4dbc2a50da22dac43b874b0bda2d9c3a483e300c21b345bb80ef0baa2de409c817b13b626dc5a689d9138a2d642fe8bf11702187c355860119522e0c3848c67096a321c66f847309122dfc5b98961106e270c6784ca999b2319e22b8bb086f70dec25a4c5f93822802629c41b19bd30ae118822f176926a60e389a896472d045914ab1956217ea605c87512450aa61548b6c95d70aac5b64a9f9a0e2dfa544c99905b61d62515c96119e121de4cc88768147028c5b442a593320a924e5c1c70cb608424e1c80b19f508061008b6c86ab013c0288354935f1adc4d6c23304c126ae490893511b9268e0058d0a91df2a6c5898b5290eb23d447b87908b1b235446b8522868f0ecc6298244862b051c38485a0854b119c5b582a5068e1a0430b8b69092a23bc18a85e10b1a160c43a81090fd21582477c2b3056a2db43f3c74519bd0c565bb834717b22dfc30b86190c9e119c5b582a51a122dd4477825516ce21dc2ea874f16f20c544378c5f18b90c56030886f0fce2e0418a8b7318be302218ac6cb102e2e0c077832b0c0204ec0bd89dd19be26e43a28a8916da348c67a880b062923be1a386811a12002c0068c0b014d0d1e2338b6b1a122dd430085fd00c221dc2f685d50bc22d9c5bc8b7701de0d1c3aa86e907c623bc6888b6c91df337c1a382a50e8b105c61543e3856e0b045b68b691a2e0dee2458cde862b04e40bd89d913b627144db89c314322a5c2ba85770a86150425d84bd0ec620fc5728aeb0e0a139c4d189af19da28ac4d6800703a2012414b83e306f60c521a3c86f10ee1d1415985e116ee119c5b585ed16ce03bc2ea8b79054a34245ba860100c2205c477876d06060d1c5b98c67170633d45b682d51356272c67e836d19520e0c1a883c9049e0eec1f882b09397008c68581209357316419c8023009e029a1a3c2a511de21dc40b85e116ee119c2f685d516f234245ba806105d60acc5b58b6701de04ec0bd89dd13722a244ed89b7152e27644e28a9f139618043b68ced068e2da2449c89316fd0d1e3b6860105b62db438286ff0bf62ac44d58ae91a0e2dfc3378d23107e1d8c2cf84eb068e15cc3fc846917010d1e68e8bdf068e030a691c4e90f621482683c4311a0d23be43b8817056617845bb846716d617b45b380ef0baa2de41528d0916ea18042fe806118ba2e0c6048b73027605ec4ed89b7152e348c3b482eb16d223bc46082db086223c44478b6d170233d43658d279016349625d85769a4701843b5879d11de0bac5b448ef856603bc09d817b13ba26e45448b83102e180416d8b6d19ea12ec6798b7f086223ba685c00d014d0a9668582a5174a179c3ad42a5854a302c05649a98bf62ac458381c31352001a690c5a318e6148268fc4e909ce33a441f8aa1178a15d268ec233045e2f7a68dc4bb19e615dc68ccbc5150d33a62d08ce90b45335e4db8b4d124d0a9668584670d021d6c3aa85ed054a335a689cd1519b312d4230860a854b2d9c5b582b70549335e68586810eb617b42338b6b0bc22ddc2ea87551a260a965b680a90d02345c15282a3090a335c2128cd89a2f1cf468ac41919bd344e5b380ef0bfa2de43748b750c02018413d8d1182721c94437881718ba1db46764d0f809605b2686c58d16ed342e60582eb015a34262f388768fcf24c422f87e71221341e44988f087270e4c5b94cb3933a001a2afc00b001a02aa054c00b001a02a224ac5d510ed10b65b9849519651086210842d07750e3e4e089e286ab0e3c2e083550abd126e24d8b729a0b026c047800e9a070e3c5b94d018b7e17143f4855e99ff226c2004cfd86da) (ReplayFast.packedGroup 6 0x2fee5bd8c7516f92ee65dc8b668ba32df45ba85d116f12f5e5be8c8f16ed17565be8b7b0baa2de22f6cb7d16f617b45b345d796f62de42eb8b668bd72df42f58b668bb32df45b385d916f10b365b682cd16d50b5e5b682d716cd0b4e5b682d316d10b565b68b6905aa2dea168cb6d16ce0b445b442cf96da2dac1678b7a85972dac5b682cb16cd0b265b58b6d05922da2172cb6b05ca2dea16fcb6b05be2da2173cb6705ce2da2175cb6905d62dea16ccb7b05b22db23a7c74f16f506160c28b6682fb05f45b3427184e22daa137c26f16d50b765b58b6905ba2d9a174cb7b16d20ba45b342e396f62dac1718b668307060c5b34187830e2d9a3a5c74b16f506260c48b668e7f1cfc5bd47438e862dea3a6c74d16f521b64368b7c8e8f1d1c5bd494f929e2e0a4bdcb7d12f62e0a4becb7f16f625f45c1498996fe2e044c48b7a932b2dfc4ca8b7c93272df45bf899316f5261e5be8b7f130e2e024bacb8316fe25d45c0498b96fe262c5c04979970625e45c0497796fa2e0c4bb8b80931f2df44c78b8093072df44c18b8293032df45c1898116f526365be8b7b131a2e024c8cb8113222dea4cccb7b13322df24c2cb7b130a2e0a460c8c71266230234bc8c70a2607d434b430f86ba0c3a093c35d04a605c42b181268243094c2b18171024123165b98bd716cd048e129835d0ac605c409142ef84a61c9c0fa827b02e20bba430cbfb16cd216e2c788611266216a42ec9331189143e289850e8a23163c288436f86de2184499885c97ab2e0c5ea8b729133244c44c45c18b822de21c6c38d16e5141e5ba850716ed2e262b18b8916f1243e489890e9717163c5c5485f86de163c499885e922324cc488495d92ba2e0a5f7cb7f17062fbc5bd4bed97062dcc5bc8bed16f5093e129824e849b094c13d824c97cb2dcc5c08be5170509e613c8b6a86b30d741ac4c0198022dc21c2c38516e50e0e1c18b7286a72dc41a98b7286af0d5c5b9435b86de0d6a498c93117010e261c48b72870f0e1c5b9437f86fe2dca1c0c38116e50cd619a8b6e866f0cdc5b7431b96e60c6c5b7432786560c9a191c32316dd0ca61b7832886430c845b7431f863e2dba251c36f04f624cc25148c3918e230a0f9c27b03e507be0fa827b03dd07c60fa81f083d707d413d81ea837707d412981ba88e3094c489835d08e12f8e5c18be316e5225e48988c7112d10de463832b03ea10da22fcb8108be2dc222bc45716e10d465b9835116e1116e22d8b80891b12345c144979706125c5b94487890e2e0a241c48316e512262448b7285470a8c5b6429f853e2db2250cb8316da12845b9449b89362db224ccb8309322db2249cb6d09262e0a248c4911705123e5b6848f16e5122e2458b6c890b12145b645bd8b7a2de22e2c5c516f12fe65bd8b8316ce2dcc5fc8b7889bf137c5bb44d396ee134c5ba4b9396ee2de45c98b7489b7136c5bb45258a4a2dd2268cb7709a22dd226ec4dd16ed135e26b8b7489ab2ddc26a8b7489b313645ba499b9226231c393893310c2266a5fbcb6717ee2dca1a0c34116dd23ae4758b7e845708ac5b44227844e2da2114c22916d12fd65b48b7b17ea2d9a476c8ed16fd23a64748b7e8a6f14dc5ba45358a6a2dd229dc53b16e914e629c8b748a6314c45ba40ab83ea144c19580aa8bdf1c9c2c7856310c2144c2f745f18e4e05c42b185130b1e17c22f9c72710c2144c2b181710be50db61b68b708a5314a45ba408f96ea023c5b740a196ea2d9c0508b6e830306045b3421b84362da210fc21f16d1027e5ba8b67013e2da2616cc2d16cd02465b3809116d1026e5ba809b16dd025e5b7809716d105fe0bf8b668147028c5ba409396de024c5b3408796ce021c5b740a5865607d40b880a4814f05c40fa8513014d0c36195830c8af315e45bb457b8af62dda2aec55d16f115862c785608ab72ddc2ad8b7883db07d413d81ec824b0d7412985630249047e129835d02e2047a0b6c58f02e209ec0b6418b83162d9a156c2ad16d90ac61588b6c855f0abc5b6418d831a2d9a0c9c19316cd170e2e18b7889c7158c27141bf84a606fa0dec1f50379138628984e08cef2dd433b8b7e8ce72dec3398b7e83cf079c5b641dd96da07745b4446796e2119c5b5446f96d611bc5b84469970211a45b8411796e2045c5b5411182222daa08acb7716ce04545b8436986d22dc208dcb7102362dda086cb67021a2dc2392c58f126609ec392416f86de163c13d816e832306445b3418f831e2d9a0cac19516cd04665bb811916d517365bb8b670b9a2de22e4cb7716f617245bc410996ee04245b8410396ee040c5b3410f96ee043c5b345df96ea2d9c2ef8b768bc72ddc5bd85e316cd17765be8b750bba2dda2f0cb7716fa17845bd45e596fa2d9c2f28b7697b32dfc5ec8b7a8dbb1b745b5457d8afa2dda2c0c58116ed1b3e5bd86cf17011b5e5b58b810dae2dea5f8cb8117e22dea36dcb770db62daa36ccb770db22e02366cb770d9a2dea39cc73916f515fe2bf8b768da72ddc5bd86d317011b8612985630e4e1b82371c72712261b8a139c27316d51b565bb8b6b0daa2dea372c91304a61c9c2b186e4925b24b45c0471797061c5c5bc470b96f21c2c5bd470d97061c345bd471b97061c6c5b647378e6e2dea39dc73b16f51d063a08b7a8e431c9c13d858f0e412e9e393858f174d)))) (q (q (ReplayFast.packedGroup 6 0x5c428989a298bb2e0c62e8b7c99a333845b449fb83ea27ec5b642a783ea0a9c5b6442d885a2db24dccb7313722dc2633cc6716e126de5b78b73136e2dc2667ccdf16e10cfe19f8b6e99532e0c5b78ca916e11f9e5b88b6d0fce2dba1f1cb7107c62dea24acb7d16f212545bd435596e22dcc5bc856306a91d265b88cd917050dee5b8837b16d91d165b6874516dd02665ba809916d10d761ae874916dd1cf65bd873d16d9307e5b68b77183e2d9a2f3c5e716d1256e5b4895b16dd33165b88b831a262da2643cb7719b62dea2afc32b0a2607d42af40a98656144c0b880a884f705c413d858f1a1d225644a8b7c980f2ddc5bd8c8716e908865b48b6d16ce08845b5491396fe301c5bd48bd9706244c45e8b7a98b32dc45b98b7d18b22dba649cb7116e6324c5b74cbf96ee33145be4b9196f22e445bb45cb96ee172c5be425596ce09545b74b9796ce2e5c5b44cbd96ee2dd45bf8cbf16f132b65b38b6f19a22db2645cb7916fa322c5bb4ca396fe2e046518b6884032da41008b66973b2de45bb8b67173a2dd2653cb7f16ee2dd46568b78993b07d46534bc396f22d9c5e18b7298d331a45be4c4796fa311c5b34c9b96e62d9c64d8b6c991f2da45b38b73193a2db262bcb7d16ee315c5b34c7f96ee333c5c0428596ce0a145b64c1b96da306c5b44c7996e231e45b74c0396ee300c5ba460b8c162e0a635cb7f12262e0c6358b7a98f731fc5b54c4b9706244c6258b7a8dbf1b7c5b648479706211c5be4c5198a22da2621cb6918862dea636cb7d170631b45bc41fb96ea2e045bc8b7303f62df222ec45d16d508fe11f8b7e87632df41d88b80984b2d9c0fa8c2516d930765b38c1d16d931d65be8b7318f62e0a429c85316f1215e5bc885716e521565c1885516e521065be8841170521165be884516e5304665e8b78909b2de44268b82909f2dcc4278b82975b2eb45be483d96f220f45be483b970620ec5be490b9702242c5c1426784ce2daa13bc27716d522d645a8b7e917722ec5c148b7916e2dfa457cb83115e2dfa124cb6b04922db2472cb7f11ca2dba446cb7f111a2e02494c92917010e2e1c58b72917322e45bf48b396fe22cc5c141e583ca2db2448cb7f11222e02231c46316d5094613d8250836f06dc5b441af96d206bc5b541b396d206cc5b541b196d606c45b441b983722da20dac1b516d1078e0f18b6883b32da40ec8b6c842b08545b441db96d2076c5b6441d96de10745b445b98b722de22dac5b516f114065ba850116f114262848b78916322c45bf4beb97062e045bf8beb16e521665bc8b7310b22e0a5f9cb7f17062dcc5bd8bf3170125464a88b82921b2e0c4868b80893f2e0c24f8b6c893b2e0c24e8b72883310645b4442f96d210bc5b7441f96fe107c5b74425884a2da2214cb6908522dba21acb7f16de10d45b4421984322da2213c42716fd106e20d8b7e842f085c5b4421d843a2da2219cb7f08662da2230c46116e111962328b8088d72e042358b6a925724ac5c0492f925e2e02136c26d16d5116622c8b6a973f2dd45cf8b7c8d1f2dd45bf868f16d10c2e1858b7086072dc41818b6e86130c245b74307860e2dba1b2c36516e114ce2998b7486730ce45b7433b86762dba17fcb6f05fe2dc2180cb7106022dba182c30516dd108e2118b6e882f105c5b74bb197622dba215cb7f08562dba5fecb6918222d9a218cb7f08622dba2c3c58716ed162e2c58b7683bf077c5b445058a0a2dd20f0c1e116d114362868b7881132dd40448b66811b2dd40468b6881172da40458b6e810b2da40428b668497092c5b6424796d6091c5b645ad8b5a2de22dbc5b716f116ee2dd8b78829f2dcc0a78b6682ab2dcc0aa8b6682af2de40ab8b6682a32de40a88b6682d32de40b48b7282c72dcc0b18b78829b2d9c0a68b6c82bf2dcc0af8b6c82cb2dcc0b28b6c82a72d9c0a98b6c82cf2de40b38b6c82c32db40b08b7885370a6c5b6415996da2dcc0ac8b668da32dec3688b6a911f2dfc4478b808d0b2dd43428b688d0f2dfc3438b688e232dec5c1871116f113fe5bc84ff16e915665bc855916ed16ae2d58b788b5316a45bc45af8b5e2de22d8c5b116f116ce2d98b788b4b2de42d28b768a072dd42818b788a17142c5bc415d96f22dcc0ae8b6690872de44218b7c88db11b45c1484b96f22df44258b7282d72de45b9816b16d9056e5bc8b6702b62db2424cb8316e621245be45898b122dda2c1c58316ed16162c28b76971b2dd45b38b8d16ed2f465bb8bd116f52f6e5bf8bdb16f51d563aa8b7a974b2dec5fe8b7e8eaf1d5c5bd468b96ea1a2c5bd467996d219e45ba467b96d219ec5bf467596f619d45b4467196f619c45ba48c796ea2e945bd452f8a5e2dd2296c52d16e91a365bf8b7b0d1a2da2341cb7f0d062dd233fcb7b0cfe2dfa293c52716e919f65bd867d16e91a265ba8b7b0d122dfa349c72703ea144c349469583ea1c9c46386948d231c9c28988c70d2104765b58b77023a2dc2089cb6b16ee044c5b3436786ce2dc213ac27516d50dae1b58b7084d709ac5b5410596e204145b5410196e204045b3426584ca2daa085cb6b02162d9a07fcb6b01fe2d9a083cb77020e2daa2e9cb7516ce174c5bc45cf96f62de42e78b748a5714ac5ba45a78b4e2de22e3cb7716ea171c5bc45db96ee2dec2ed8b748bd32dec5ba85e916cd) (ReplayFast.packedGroup 6 0x3a71ac08b1c670c6c6504e3189aa14d2717c89d11c132de3b184fb196e2b92716c78f0ec61f345718b4115f535c66b884b49c5711cc25a4e2989ca14d2713c96f0d7e1cca69ac9691a69389609484e50b81388e248838c94f32c1c53c4dbb827204c46dd85569c4319042874e1f8c721a52128c45904a1387631c87229c2f064c70b81949c3702246168285001e04040c84e19995a383470bc10d050938465598b97032638440ca4e15821a003a559c10102a20642552cab30bf52a2e43f89268ad301840488b97013e1cbc08086690f922b6c0c88b13025223140a88aa5151620dc54b85a10ad2148a709c1011c2304340ab800e9c1f15d42a18541194938360c9819102020952705c4091c1307141084e0185a638041bd4e078cf217fa702c72f0e661be433485d09c0737ac700c4570bcd37fe43e84cc9bfb10bc6504dfb82520e4a6fcc6ed0de62f7a3dfc7bf17a537de640807d17f52676479889b12a906b610889cb042607140e18007133a26845a08b4313ca2c9445688dd10fe21f40d6433f80f60cfa6facbb1063a26e26f9c5750aee15042a184bb097a32926f8cb7106f522de6678461116e37be0d488e90c3222626f6cb711bd712d42448cce9bd323a411f885c9bcf08bc1e28c629bcb123c6f1c2d3096937861dc83b508e1377e5d489da9bbb29b42404dd385c2374a6edc2cd091e37026ecc64b11d5375e2ea884b177937561728dd39ae23702213c4270c1537460ca8193018a0494004816e9b9f012c0b74dcd8bfa36f26e5c75b0eb21b44387c70f0bfd37265ec8dc78eb61d643688dc58e1617fa6e1cdc1091a31ea6e0c4b5083631ea6dfc60f003e06b234fc6a50d3e0a42528ca51076536f6298853b00a214426ddc9b11525320e6418c7a9b73109c44c4db7833606744444d1f9a3e168a6dac02302492a5e56b8adb169e2c4c54b8a8b0a4213a42738b6898cb2d046324be980c22fa2659cb41196536ce45788e69b6313442984daf90e600960df8229004a21ca6d2c4851b4936b616b8dab990636a622d8da788ca0eea6d2c48b0775368e30a86e09b431bec23f81370529367e2ee8c809b3b100c6504d9b888e0da42c587f101ae0d6a6ccc78509c1365e223835a9a630c0c6984cd392f6334a6cacca107f6089a20ec06100fa10746504d938d86119a6c8c6bf0d8604721c1c31b06a20e0c5d8833905fe0c0c1dd8d6d0ed5363e1eb8783061d363624184890775362e2488392889b340c1c9844d06b1046608c846f8d821afc23541178d821afc2374105820a045c00741198d5604643618c211b0211a26c4c89f14a5361e12782a49b0b0e341c58c0906060db419d8caf809632ba6c0c3a5072e263c22d846517620eec4d284891b0224c46c1c35d0f060ce26c0c3bb134a36044888c689b032eb43f7838c9aff08a45f3861b037d35f61b383389af718ac2c7432b8f060caa08cc1191ae70e8423341198d5635cc6bb8459023109ee03e817a8233119c6b7839718122eb408c8d75067209ec3c2835901ae162a13dcc0910960ce465083070f0a0eec686858b091221b425a838b059a034413d4119820e0464007835906360ce4650830700960eec244838a9ae735cc6bcc39708cd35ce6b98d77882e31ea6b9cd731aeb269463d4d739ae2328419c802710ed278e53889e302f535c62448c7a90ef0e3443b83929adf0e942334d6d8f3a328402684009ad722644764d6988c611645d8835c9acf04e42d04d658f420c9a6b1c4271122262c62d4bf7904e2fda6b0c31100bd357e28188510a7135764058d5b8ef6249a6acc84b10e1355e4bd8c809aab24dc4904d538a0617024bbc977190135464af8c809a9f14d429c861709c5353618d83ca9a9710ac1a04d498af614d26a3c8f712452df60808b7c9a8b30244384d438e3a170a642cb29190935062ac850d8a1a1daa51bcb4f146d34fe32485109a7b193c334853a9a671a3462d4d3189a61e1a68ac119001d344e334866d0145343e38e8cc291bf222c46f4d098682341602783289a03174464043cd879a0f5c19c4b898c722e22670c64f0cd214e266fc3c90681337607f810b001d336e0d88be699b30ed41db8891130e10ac47483cb068208fc3d2830710ba334e62e886e98a7091c15643cb86760f2c6504b83821a23125c0cb6b06812bde5898af70f352da62bb84b916d12dfe3fa886b0fba15d25afca1315372c4c54d4b35966a2cdc5af4141828205ea5bec10d04aa2dee007831b06752de644e894296ef036c07c82cb0315292e5a18a4b07652dd618d800e96e708b41524b6f9756098a5b6c91112612da62bb8575097620fa499c79d10b9214633b86830bfd1c9e1d284688e3f2de44288b728b1f24cc2c787270e3e2db2478cb7f170223c45c1495392a62e0a155cb7516d20aac5b6468196d21a045bd4b6796f22e046998b7a945b34c45bf431996d22dbc5b9831916d916fe5bb85bf16f1255e5b38b771a2a2dd22b1c56312ad0cae1958a2c96e32dc46298b7e815b2df45b880ad16f50276393809c98132df46048b7288432da42108b7e953f2a7c5b74c8396fe334c5b64a8996fa2db45448b7a96d72dd46828b6e93472dbc5c08cdd16d909065b5824116d9094e5bc8d0916e908965bc8c8316f905c612981710ac6089204ac1710ac602545bd451396f2158c68041f583ea)) (q (ReplayFast.packedGroup 6 0x135426984d10d0a1a54749c00f0ed618fc3d0805e9d2321442984e738b5e16ac3f48d0d1722134c268852d009a1dac2ff879d0c992e964cb8ba49cb31f0c3e38e0788620d022d8c5b11c0e2e4c2de84ff190e16242c180c5005e003a5c9ce070b5a231c5c985329c0f015c72c45b18e1616c47034e59918e14e270bc47918d536666cc850309fe381c065800f118e300a703cc871ce6160a6ccc5c10af63962635c23108852d6e43d891c888723e42214b4f8cb62d0e44f88e096831c2c6434b37965217142e1850309fe156c0078c8709aa3432594c70b190e17fc593c4d11a192c6e26a85871a1a16b437186150a652c4e084811b001d2c1e0198d989603185c6864aff80aa328257cc5ad0b622be45c985348d0b1a147034af980aa140c57c8afb89a614d257cc5590ed614e429a87a909a218f42ff4af589a21a142994af38b0e162426886e295e30b9c57d4aef804e00a41adc36d0b0e115c2ac835a95db0b9c7084ae7831e30b4044800f0ab6161c29485c095cb2dc425a4ae384aa003c3e38c2c95bf25fc569ccc315a322cc6674acf88c2324a341c6831b612b362c485c30b82190436d4acb863a21dc650456992d215a21aac04b06a922de3b288b6830705fc0c148bd930a22f2537c97d18d50f8e16283e2812b25b404a422184d60882534ca6f14d1291e5378a46945329bc5144a3594de28d24faca6f13e92a965698aa495232b4c5484a8195a62a0253dcad314f527ce56989f2944b2c1c5124a31960e28c2564cb2915cd295e5948a5687672ca41d9469d96521a72563cb29164d2af65948b1a94ef2ca453b4abb96862af252acb4314a9001e5a1800694eb2d0c53a4a7196822aea1f5ca7107d50f1e53883c6818729c4061404994e20122010ca710041285e5388a1694c32b7c5304aa795be2a9a50acadf14291f9658987e4936b2c4c4da4abf966e2afa557cb37155d296659b8a58939f2cdc4e749bf966e26fa3bfcb4f0efd1aa65a786a88c272d3c30949cd969e27324d0cb4f13412b165ad8ac495872d6c5614ab596b62ad2556cb5b15591f9658087e4958b2bfc3f2479b95f21e6a561caf50f351dfe577877e95832bcc3bf4abf95e21dfa3b1caed0ec52af6572876295772b8c3b146a9959a1aa255ccacf0d512ade56886a8956b2b2c3544637959218da557cac70c6d2ab6561863694d72b1431b46139572184a530cabf0c25297e55b861294bb2af43094a5b9582184a52ccabb0c2517ee55a85fa94af2abc2fd4a55955a17ea221ca6b08850fae53083ea949b297c1f549cf94ba0faa1e3ca5b078d273652a83c6938f29641e349bf94ae0f1a1d9ca4d0765030e4e780c2936b27340614049938e0122010c9bf004126864da8020800f26840034d07840204041688b971c2d15a62b48bfc86ab00341aa48ef901623ba04ec2bd01392e761608d06933f0af44cf43058eca0c1245bc8b708d10e0e3f583828307060c5ce4d818742360245ec3b511792fce4ba8bf29adb0c846b64d699ad2119a5f5c97517d502564af80948443099c1104bb985722ee2737c2bd1cdd293e2978a4e9d1f369c7334dbb817636ea70dce1b1c2d320e1668c829cef262c6d64da1857e368220ec07f0839329e2e38ca696ef03c45bb4c1d8df630724abc57f12ad360e1e68d8298370b4c60d4b9592e62e52736c9911ced39a64bc8e6c9c8325e47344dd585be39026e5c9971ba9370e1678dca893725fc6e1431989360c6264ec97d17b5090616682408ac70ed42b14c4385d6310a5f7c97d17dd192e3258c9c9d1b123c1c84e8b8402040c5cb4e89859a31ec20c848b09693a1e5d78cf09d0b02642834e8382ca003a68ac1071a291b6e36d85fe9d03076c1574e7f891e05ac1c94e7d82c2003a73dc6150dc539e62ad85c09cef0bac3408b669ceb2a3c2aa4e7389a217fa738c8bb12a939be0e386f5052d39b673384650c1539ae0e882969cd3119422d860b176212d2733c4b51ccb116c2f34e63861e0cea730c1c1052d397e650806102f535de1fa8c7a9ae335dc6b84e5d8a7a15d272dc63b0a69392620c8e489a7f2ef43cf8534944714cc69f8222941f10bc5c04a01856a2d643968231045e2b5c5708b4f14e2283c5118a0104c60a5c0fb8e449cb3231c2994e57918e1d6a5acc261052a2aac50648ef8976270c4778576865b11fc4b082b50e5a0cb456a889d10662d6c5ac4e55896a0f2423883b9086d394e0cc82629ca313ac2904e4f8aee34642914e4d857a25bc37c8a189c9731ec20b8e49891a12d2723c70d0bfd391615a8211042607140e1819b03322ed266ac57519aa15da721c4b90a4534ee4b08923124e23dc47a8d2d11c22cf45388a01139608440e28cf192c233c261bc8a111c12d665ac894a969b2ba40878103118a2bee5cb819295d306540c8814f172d2b766438584949f0224616852d001e040c2c247cd842630dc4a4432d92c20ad433686fb0d861cb456b8ae115aa2b745a78a7116b62b7c5a68a0114c22b0c59d8927124621ec43e88f711ea21d46778763038e2b8c574863716822c1c57d8a4f1a76102423e89cb11c20fac19685170f99114e2488e2312aa0e4c067845306b10c1618e833919420d7418288769c8335c471fc4590bcd369e24484831b4d27be59489ee9c7b10bc051831d194138ee22383589c7319a43994e3782c6) (q (ReplayFast.packedGroup 6 0x315c07e8183106e051c23f89690df6179417081950322018404480a1013e05bc20882bd0cda320405880d1131e162435586db0e5a18ac5708ad51976317c61e829507b61f320c1c5e51d52060c64082e1131e3aac0c78b1b1d7903f607e85e51e513cbe1748ae89e5b07544558f2b93ea2cba4c9c99319013ca64cc8c809e4f1adc6a34f25931a3202790c8e31a5a2382440c19900ee084a17ac87d0d92249a07ec5e51e3e179407e81031d8a0bd40aa8af10cd63c8401b81130572036c62b86fb12d2286456b8ad91752220452b83b09e4729ec58f4a5785721b0c1308263046627be1178be09103071c273889f155d0bd679080fd1d8a00dc089811518ae179478f8837028e11fc15c86fb12d219a43988ae115b62b5456c8cbb193e30f414a82970b4616844a58949046608c4117863509d21f7c4508ef70aaa2a3c4f78ac914ae0ecc0ea82f5033a220420789be9e4303f4762803702260454081810f01b6179475e8f1f15e219a46ac832d98ae179478f83b108fe25a415c86fb0d860cb439687fb101a2b5c56a8ba9187a098c1308199033a08bc4d88a2b10661d8a07ec0fd0bca064478dc4b1190128064a48a0111ea02ba785c40f1d83066c1094a019296252451588a111f20674666840f04250d862fe872281fb315c2f2812906c203f478f89690cd2322c500814f118a32042588f0b0329322e15c846694031bec2e5873093a7269419e45cb95c22b6c56a8cbb193e30f479140fd86c204a462b85e502a23af40ab815d002211fc645819505662bb4170866b08d2315c2f28f1f12d22bb437d85cb0e5a2b8465d8295052e08bc0e18ec10d3a103c4e980fd14013c66180834086c3315c2f28f191e3e0d8415982bd032a2ba478e809101a2161c2c4861d09c21d9c3b2885f10e133f6004800b02dd0d8678c8c570bca0ec437d812912d219a43988ae119762b6c64f8ad5187a3c8c4628011029e3c7456c895918be2b5c6198ba906c211e423e8f1b05c21b0c67e829104be09840e1819b01c62ed267ec47d08f20a0c119822f19fa103c7904cfd9c8a083c0358cfc9e37053c09481951e023ab43e484110b0e238429e89410b410d8662f8cbb0cd225a437d8295052e39bc0e181c51e361b0c11982311d820d846784f1b85c2065478d8f009e4720dc23f85a30b42252414a84e909d614f405f86a50fbe161c2c485551dee1874547801115921db42704f2198de29445498bbb09d6168c2ce882b0aa93c662f283b10bca3c7c0a88f1d057a3af4008815d02ae04a462b85cb1e313c7e4ca8c809e3b0b9c5cb81949e3311fc37d89650cd21cb45708cbb052e0a5456c895918be39bc0e28f1905c206547518f1b80c21f24208821318aa238a78cc47f0df625943968ae119760a5c0e281c31cde0a54196823104663b041b0cce7081e066c1e383611401172e2f286ab0d86172c17081949e2f205c4384e638796398a78ac0b1000d3c4e38a87569e232a045964f0f89aa161c2b086e30ed217f430a85110a653c36180836c9e1700a401385870fe31fc41b64f0983ae27d453e4c8b9d5a009c6458d979b2e0db2783c98119013c163ed89229e0721ec5c34f01832a06440a78254884b088c21281be9dff29e46664c579306315a77ec98505ca392a77dca9114653be62418c6696f32eec77b8ba311ee2de277bc9b1152615524a6ca511746228423e88f512993bd656484f70d393bce398872f0cd61b0c6ea4ef19bd63bbe20b8cce9ddb193c335843318b53bae2488bd507213ba64bf845b1b5228b4773c8b303513b962488bd507253b8e26888c70bfe1c343a84ee180fa19bc76b4edf87260e0e1c1838a9dbb015402984009db736a4459897903513b6600785050bfd3b5e3e185229d5b012c7564ed587160e443d0885a9993018404480870cd633223f8c7f10ac13b4e27f82530c7214ca768c823103a2e8a767c9a51b512cd659a89429b13238c46c84091b113b362e384d30b053b2e2178e349d930024006811e9d8f0024006811f0b9a055c04381929d8b043c081800e9d8705a418d83929d7719ec75d484d90a621343b542f3954a2cb4455402183320bcc0104ec1857a1cb45708cbb12a70a5414b822f046207145da492b92f2119422d892b12a60eea75fc2e71cd12b9e53a8a7e830717346868ea9030613545738ebd82ae054400749119262112c4884b0590722b245824ebb8d0e17fa75cc96b0df61cba75bc60d099d3ad64c58431047d2e4e2e485890ab63a645948b6b17262cda57cc5c70b7a17142ad8b6b15f1358e2e385ff0db22c9a682c7b90f5a02ba187c431131606a46b18c5b1d2a22341fe87a506523414004830f06813ace4bf8ca884a3094413c4e959b06316a739c99717b22d063ad8b410eb1060e2c48b99030616ac2ad8e731d293ac662784ed14e13abe0ab81510b0e3ab6014800e9d5730b4044800f0ab6161c30e86e29d5306440ca815702a23a9e616800e9d4b156c2d98255031d305e3358c1710d53a8e0c8819502a20952655c4110cde34ac6554ea184661c0447b825d142e2ada74fc689132e1d4274ecce719f62a9459e8a51081e066c1e34bcf8d92067443e8bcf04b93a6e2d58d489d2315e47484ddf9bbe098a74cc5891ce616245cc855b118e141a74bc19d0cce21f430989f9041932d61a08ca10f0a32d274acd0d0a72) (ReplayFast.packedGroup 6 0x35613d82d31eaa10bc18c8f3d12d219a407e8b011e8a118408c873315ae2ea46d28467199e115c0ed80d504ca256c7ac4265819e0344132836c9eb321c47ae8f4081ab0b4c152822d04be093c0cb80d301aa21cc1b685870b1218545834b7382f609840948b72960310bc169896901b604740848b131eb236444ad81d915ae2b845f3822917520e3c0cb861b02f609743488129045a18e4154431981fa0e5c13d8b0105660b1c1628318960303f41cb8f3d12d2046413d86690e662b5c5d48f631ece018403e817905a610bc18c8263032e08ac5f3863f0d2218545804f6781fa3cf44b481190cd21ccc56a8c3d15b626ec570838f18be2b5c6198ba9072e32044c7827b1ede03b4130826302f63d9c0cc8f6b10e13dc625b85869edf03f41cb8c81131e3cf424782cd063212bc63d83d9134a3d846918f69025205ec1af8927124621ec7b6c87f11f223d46584f6998f626941c583930fd631ec22c89a5071632840fa83589ec703f479e8969023219a43998ad7175209ec06d8f6300c201f4169842f0116098c0cb822b17ce18fc34886150c2e160c065811f823e00b41a04abf9776318c5d1887f0786203455f4f6381b603f479e8969023219a43998ae1071e2b5c5d483971902263c13d848f02f604a47b18ec904c208b47b384b11ed13dae05c89690cd2205c4258c090dee348c09a876d14021a745dd843b140a2e8c12287fb1a8d3da66f089fa9ecf08b409480fd072e3cf413d848f05a60ab415281dd10e22e9c4254f65887609127b1c27b01fa0e5c2478d15020e289418d8bad071611641ac4319885e3cf42478c7b134a0c6443888451182328436f824712b53d864258e7e9ebf1d9c3b2885e9ebb0d0465087a110be1fa4132c5870b121874583408b885e34540ec808b17ce08a457f861b04ca18e43484f5b8c361a427acc6691c721cc436186e90dee34540b382649eaf084c20481d704190996166842f011607641328be69eab263c4d14f53934a10727a7cd0d1e9e1b6a7a8c77b1d6d3d3e1668c7b04da079c1524f4d9286232448f4f4b937614827a3c4cf197f29e4558426584ca0aa2512c31b02ca0e4a261cc3b0b390c1e6668a2505f909ee33480fd057e3cf44b486fb1a6a2b5c5708adb15aa2b645d4838f137630f44ac8119060e09ec3e4807f0736148c29084e51e8e036c08e8b1302f600dc0948139025632fc425898f0b82171429e87230c563d24261801f09820974750828714aa28ac53f879509f93d260038cb314fe29cc27e875d113a3adc46c4f4784f61f2407e86691e7a34d456d89bb00fe148c25b839b193e1bec2c3853d10e2205c6b3884a9d971efc47185cb974629ec75b427b860e19a407e8f3d1a6a2b841c782bf0b963d1406d8b1310e2212c09c827b1d953d166408871095e31622e5c30701fa19a479e8d3515aa30f4570838f19761bec4b482bf026e11fc6d082970b96036c08e8b1302f608bc01b807d00e628844f88871102e252c450889f03a9172e3348f3d08fe03f409b8307023234d456a8c3d15ae30cc37d8969057e172c640898f10e2205c112894b12921db4450889f113a23dc47a88f91592339c5818813124d0c1e07e81190cd23cf469a8ad5187a2b6c64f8ae1071e2b5c6198ba90df625a415f8306996b139c3c8494d901a0bd2183c0fd07420e5c640898f10e2205c4258c09175a04e42d185a10eda139c27584e90a7a3d140bd806100fa01cc65a842f1d96161c1a08ca11a2a00b418389a5023e0eec4d78263016210e45108bbb129a06945584f4581be03ac1af8b791e871f7c4914cb580c201f42178cb49e8321c41a08f3f8606089279ec98319013cee37a8aa498af156c2e145e58c6222b207ec0fd0bca315c16b8f369e7317f42884f37983e02246168ec5050a06423e6c5030f993cd63558d0c98af179479485e518ae3c7a799c6f70e6103ce0798e529e630d0418082849d570b2c0c84c5781fa179416b8c1f18ae0564247819102060454762804f009a0e4c1c582a5175a1146228835898af179407e82d718ae25a475581150bca03f416b8c1f18ae25a47558103072a095277fceff099d3aae60f8e8b0cd632b40c8855f0252056c75686f7106e161c686853d0d56168461d87289d170b447458c1e9b3f067435e826282df15842c340fd81fa05bc6b0c9951b3d351e3578d46958f23e44a349cf89a6161a196c24311562b1c502416f8bca05bc7944183831e300c462416f81fa315c2f286fb12d205bc640898f0306036c089810f02063b1415c86c3118a00dc0448af10cda1cb456b8ad91752098c1308a570332066c118822f0c56071c44f8bbb14a22abc1ec840908fa273c27281ef1ac1060e2f280fd02de32044c78c5712d21bec1968b1b03061aac15982e705c219b43968ae115aa317c61e8eab00c202240508c2d001e104443880b11c8a205c23c8f0f91f22522755c18f118a05540a78f0e9a8b21c45d68506963706540c88af5985a2312196c5e5171a35120b7c0fd0bca05bc089810f02063b14044832d05ce2bc402b805315ea1a14212c42504510cb60b78ec5006e044c08a80db0cda0cb23e6cafb044905be07e85e502de0b9c04f819482df05bc62b80fd0306051c2f283b10cda0ae423f89690df61b0c3968ae11976317c14a8231045e3204258819500c202842088e4482df))))) (q (q (q (ReplayFast.packedGroup 6 0x118456d89bb193e317c37b86f10dd6260c700846701d203743fd84eb0a3a12dc437881718ba167c18187870a7a225c30f858a8ff726c451085fb13e206747ab4517959e21b462c84ad1de1037e0748466811703545eb866901fa037c07682c501161be409c851700fa05ec07d8adb02321caa28bc0fd01aa2f5c04581390df2037c16280ed0cd22bbc5f4806100fe019c0398517131e3a3c08c872b15ae2ea421780ed094a36046d4826318fe26940cb81e3044e18f420045178df219a44b786c3023e2b5c56d8ad9175230cc64f826304c226bc11785170b4616743ee8ef68a2f26c428a851709d2139c4a685fb0ff60bd2648c22b17ce18fc0f94be982720b14334817b01f62b6c69a8abf930631a2348c11b0b4508d61ec8da8811703f406a8bd701be03b411a8be9131e2bbc045831992d231a213dc9a50725022e06a8bd715de03f406f80ed046a2fa44c7807d19220b143348a1915ae2b845d48c5f071e3c2c0bd8119026a04bc18c80d517ae03f406f80ed058a08d403e8ae1071e05ec0978135023219a462f8f0b15b626ec64f8ad717522fa44c7808b0a3a12dc43788170b3614f42c58c7f0c5609ea18cc4e704f736a40798d9f04c20f644d88a210bf608dc666423595de123c07e80df058a03b404580d517ae19a41698f1b12de1b0c08f8ad715b62b645d48a371866327c1318261032e08b413d806100fe019c039842f06322f9c11586f703ba1a441a086010c2a185c1788ba70b160ab429e8b8b025216842ce87d11062145428b84e7129a08d405e8aa506c620345d1427b81be3c6c36180fd01da0b14334811f15ae2ea4130822d15c20e3c1698aef091e03545eb817b07422dcc094842f03ba0ab45d38318823f25bc5d040df81aa03f406f82bf058e3a244368aef07422afa075c87f04f5037e07e83a1061203f47b4807d023e03545eb81390df219a450c8ad715c22b6c56c81191866317c1c789bb12b205ec69180df01d602741af81c3136229f42358f09124e06b47b5c87d10f6133c2c64f6995de03f406a8bd7023e10bc6ea895f1306263c78480611aeb35d46504f098df219a43988adb13762b841c78ad7186604e40bd8d2302320d7c0758927124621f443d88f510ea2e8c2738a7b1971047e07e83a1023d0c264b7846a823f0b3406a80fd15de123c08f8d7110da2afc2578f6902be31ec231800f134a0d741848338957f123c2178c7b134a0e4c650815f12b515fe094817a811703f406a8bd701b6022c55f8be90afe3602648c6f718d12fa6163807d0cd225bc3618e3915ae2b8456d8ba918660e3c4dd8d9f04c203cc0bd8d23026a04bc4d88a7d1972139c2fd86a71242248c43d87fb0ec52afe57780fd01160b1c03e80d501b62f5c68a83a1023e04e40bd80fb15b63934235411f859a123c512886d1ae1022e07e83a115de03542bf80db17ae19a407e842f01160afc37c81391922047c5f48ad715c22b6c5d48a37071e327c0bd81191b0203f4039806700c203545eb86f9057e036c4d78261045e3c24437494d97762e8c4a68abe9e132f5c07e88171ace0d0477b82f10ff61f8c1b14be9857e1cac69a86c3109212447678ca1195e0e4a08fc2bf085e036c4af886d131e1cc408f86c315ae2b8406280c9175232ec1c7839104c605ec23984ab17d20a5a648c42f1c6a3452045c42f15de035407e82d301163794247886d023e03140648390823f256c08f4aef872e03f213dc40d11c5046e40b886e81ab03f413d80d500fe2bbc6a88f6f02360b1c2338c8108221f243348983131e1bdc3988ae115b62b6462f89bb12b222041088521169e1efc4708cab008a2284784411b9ede03f406a807f15de046c6a887c904f619a41698e011e3632444c18f6b08ce1bdc162873115b626ec29184b70b0e343437185610c2a18840548c51199d32461cd80fc82372bbc07e80d500fe1f2413d866901b60474084811b16260b1401b839b1ede10942088f73177a212460489690dee1db43988ae115b6317c1c789bb042622040bd85230c1e04bc6484f7388220b1403f87c90cd2257c4c1898f0dee1cc45708adb15b2317c1c789bb12b222040bd87bf195604bc617442582ca123c1698e0103b20a944c182af0b1e093c2fe863918ce013c2124f6f81fa03541cd8d589ed72eb44384f67848e158413685889ec7076c63d4f5d89be003a7acc1d9001d1c6638c85fe9e370b4c4c78d7d9cce122c6d44aef81aa0e8407e43199306124c25a40d581fa0c6406a84b3858a119a0f2c53d0b0d035678d831904f61f9c25780fd063209ec3348f3d12d2035425984671e8a04643998ad717522b841c78adb1376079406e80e9199e0f647aa8c9f186621c47ac881703ea35f47ae8aee9afb01f409d86f70b46168427584e70a7a1a74678858716061f5c25b8cf3102507962308da5199e119c7a280fd00fa05ec5b9813b03ca3d040fa8aef95de029a259c0fd00fa036c5898f631ece123c640831b02ca12cc6be838a9ecf03f408c873315c20e3c0bd813b190212cc7ae4f639626036c07e807d1eaa36443998ae1071e05ec0948f630276123c18d836907153d8e3f384af1ebb21c47a08225009e2c06181833881ab0c6479e896904f619a407e82d3085e03540308461023236943998ad708ce333c5d481db17ce08a40cb861b04be1a44116863915d5) (ReplayFast.packedGroup 6 0x22c4bd8c6904e2022c4bd886f01fa0e6c10f827118ba0c0c045897b0862119c6678341067222cc027827311d22c4c3c0836d1cf6366a590c9a506710e0e2168c9284e3087c23480fd0116087c1388bd7132a21bc37b89951a6a2c8456a8c3d15b6327c570838f12ca0e0c03f881718121db474481391ace168c0bd84e909ce13ac05b8467199e03a41ec8a2117762cac5d188ab11ea250a744c1190dee34d45908adb193e2b841c78ad718662ea44b28ded1c020b3474485a10b4605ec27484eb016e03a45108bbb199e281c5d183d91a121f5c4914e898232259469a8175026a04bc6678d9f04c60f640cc819b1442333458e8de991f2303a6bbc89b11d1342647c88f7048a2e721c1c9951bda10c44378ccf094a31644d283691b0909c6138821f08d109c6684883701fa04ec37b8965043e046404589951a6a1cbc56d8c9f0b4613ac27485a1073610c456a8c3d15c20e3c65d8ad7186621bc6bb817b00c201f40398ca11c020e0c1384d77886202dc2308d770fa2119c0748ef717762e8c6c0c8f71e4e1ddc4904d7790be1d943ce8dee9a6b0afc1638e009a13022c5eb421f81fa0e8410f4cb988163b025ebcbd71e3d32ae216815f0721326615682a503ba2e9a5f4c97b18d12dce4ad800f035e08aa5b6cbd71ab12c8e21588e893bf3a54139c7650352277c62d421f811603f44ca843110de087c030834119421e841cb8c69181226943c18de884e30b7c6bb84b4843f022c4ca8c8117ae21bc21880fd15de31a46048bad0dee09c407682c504e6379409c817b01f62b6c5908da9111a3a3c4d28c5b043e3282590c9651de509ce3b6827308b6223411f8c7f16d909ce33582c501da1bdc36189650e562b5c5708adb175230cc1c789bb1b3e03cc131817b033604d409789b114fa2c8465c8c0f09d2139c43a4271811626546408bd718d21bdc4378c09102e10c407e8c831ae2375415f866b08d631ec138827312ca2694398833915b61e1464f858b0a7a359a4efc78311663422409c3f507f2360c47447fb916636a224fc367067512661a9895a81bf302443740d58932127c1dd408b811603f406f806100fa01fc06a82bf13bd035607e80df00fe022c06a8f53199d18d6117826081ab03f406f807d00fe01cc0338061011603545eb8669023204ec234896f0ff638e456b8ae115b62b5456c8ba9186632ec64f8c3d12b2277c37c846701ba0e0c003869d177627b45a28ccf07b218d41198231102518d614a829104be11d40ea8a510c6a21fc1df88dc93bf118421782d308ce333c1a081db060235fa3fdc0fd0116046406f807300ce03545eb896f1c722b5c5708adb15aa2ea46198cbb193e30f43fd84670706333c13089af07b208bc118869d17762d14409ca5110fe32621c1c383045e36823fdc0fd12de38e456b8ba901be01f403f842f00c2022c1698467199e098c0ed8517832e2f9a06fc08b01fa12cc045846901fa03545eb80df02721be4045866912de1cc408c8ad715c22b6c56a8ad9186632ec62f838f193e26ec4ac817b1a46145c3fd809d07b6070c0e388130f92104429182130f7e238c00d80190c1e3adc5398b231966313c28e80b711ee2ad2409c3ab1482119c07480dd000d1fee5eb8d2301fa04e43fd87c90a42148c27384eb0036119c06e80070d3a28844f68b251606211c148823315620bd443e84bf1026248447a8b86908f075420383e911c11fee69183ab1482119c07480dd000e13ac29085a30b3a1ef43ee8aba8a2f03f406a8bd701be04e437c866912de1cc4570838f02f62b5461e8adb193e32ec045839b0a2e1fec23380e905de0e0c4c18ca88ff704e405b80b51ace0dd414a45e588e6182c41b894a8a2f03f406a8bd701be04e437c866912de1cc4570838f02f6022c1cd8adb1376348c56c895915aa30f464f8cbb15ae30cc5d4811908ce03a406e83831306333c1ec851709d61a4228bc983144226c45dd8b4714ca2cac53e85170a3a1ef44378ba3108e1f5c7a1451d91c21794290451788263dac1d783bf1242249c12f86a713bd0e0e09c86f9106e368423f82331ace168c4a484eb11ea3bda06fc08b08d2022c06a8bd70cd203f44b781190e662b5c56d8ad9186626ec4ac851d0706145c06f87fb01ba2fa43e484110a421efc2758b7297d32f5c69183ab1482291c53a800709d6148465c87bd10fa0bd449087d50ec5145e06d8bd701fa38044c1846701d2037428b87c90a42148c27589b1144229f45f487bf1d6e238a5f4c40d080e3dac66688f91241145e700886d091e145c2178a2502be1de6007895b1e310e0e28e80fd12de19a408c873315b2256456d89bb15c20e3c62f8ad71752022c06a8bd702f604a409a812f0ef21fec1c187c908221efc4408b73985e32aa1c1c48f0a2e2c4c18d838314491fee04584668ef3123c1698467199e076c5b9451d81fa25bc33481190e662b6c4dd8c9f15c20e3c62f8ad71866022c06a8bd7027605ec28e87fb08ce03a406e877909d6168c40b8837130621ba3bcc4671a4626c45108a7d13e21de41098211033a32e427381d7129b0f64667477994fa3dac49089270faa1d8c3bc8cf28ff704ec6918e01130620dc2338ccf0b46168407480dd07b2139c2758cf113621f5c3b187bd0ef2148a28ec0fd0736022c4b7866902321ccc570838f01aa2f5c09d817b01b6)) (q (ReplayFast.packedGroup 6 0x39f27cdcee31a193c4e16d8f129e231adc579c70115e513f627e8f1111593e6630883c518913e5e6158a5109822a927cac01f18c53e4e0cc8a209f2303546614f8f92de38e27c6c87d170d396e72d853a9f17161c2d485309f131cd432189549f0f066c0cc8c6f14a217ec2a68bba9f0b13942d14ea781123a9a5e7c4631b4914360eb8cf913da067c003450995222e8a26ec5090bfe137426d850d001d2b362c38bcf15993d2e0b4800e997b3d2c56d45058a0a022429c4b998382088a579c8f704661aa2566caf3159922d665e8d0d17322e4402884d109a61dac02785ff116a1ea233bc67709fe14c429c85791d5a17027aec61f0f0d39e62ad85870c3a17fa285c1631cf10c8619088bf0f511426284850b1eba1daa670c66d013e33827c1c8f911ee294a787c8f7128d11de23b8f0e9d0b1a147424f8189ce196429048b1846211d414a473b990e1cec4588cc29eff26bc3c84c079cae301c3868c8694eb29d42674673993a321c38686730eb13df61178ef69ef721ec48f4f798e1a231c6de4f77826604b45104f4398fe3d0a7bac95910f2238a7b9c2970386254a192c3250f513dbe27d8f11115533fe0e08cfe9ed7084410683bf033231bc52885fb09ea2eea573cae709f93da633d88b103513d9e1698da50776076c2c74f578cf617fa7a7c71b0bfd3d16428853a98a3088c62881f29e8710942ff40a58046029271bc6571685373643e866311c52a9e273889f0b46252c5538b629b3701cc4d04d99945620cc5d14d618b1e18e41574d4590fa184a6a1c2eb1c0534f61758cc497a71a2c0518538912f0f3444b47d991ea1f644914bad888e034c1274b6d89a614c2212c4db08492bbe3a28c7a8f9b26c40e48c6e8cf32384471893f10fa21ec78445e18f7a2f4a2eec4eb144116c619d834107de0ca2259c8f5124510966868583019615820f0c5b11b322cda02dc05b0bc23ca207ec16b1a8502360f082268117313c0e58cb280b7016c04585dd1e79016e04585dd1902023402d898e811b022c2ee84b301fa0b1416382bf0f9a21c42ee808d1901016e04585dd1902016c4ca416f872201541c6405b80b61f3437b80fd011617742598c8112be21c440b8c09175a1db4269842514322b5c5708adb15aa2ea462f838f193e30f433c8aef08ce177437b86790cda1b0c0b74aef8bba3d140848b6a82df018478585dd0822084c1088199033a28ac1f28aef02de036c5898b6d006e04bc5108ccd08760982577c00b001a029233cc5350a76139431d859b0d2a14f430a8582884b022c2ee88711812134c42284250132042468684670d0a37343714425811617744388c0909a6211440b80fd1902257c69e85350a761cc433c8aef0a220234004800d08492f3e26a8a0f82d238da083c6551561016e0458d610116177443887cd0dee022c2ee84b31902257c60484d300b61cbc3988a190d5634f42c18d0d0196026202dc08b0966302426985dd102e283c3e686f701fa2b6c64f8aef00b604a40b285a11a2a079202dc08b0bba12cc3e68a0f1812134c07e86f7102e2bbc1d082cd0966123c0458c0909a617747a7808b0966302426985dd1a2a041c0478d450a6a18ec02d858e95df2b6c64f8ae1071e04e46b3853d0b0e036c5b6408d891e0b7c257808c941f1f3407e808b0bba12cc640895f10e21b0c37b872f15ae30cc29680ed175209841318ad5187a2b6c64f8ae1071e177440b8c09108a134c5b681290272283c0798d9f033628ac21d8aee941f123c36180ed0e5e2b5c5d48261045a0b4c15281d90742283a5b6c17b0b4601847144aef827204d40978a21140e333412288a111ee250a507c0a30a7614d433c8510912b283455582908f9b2db4259c4b3011617741d8444f85520abc227824e8967022c2ee8c81132a2bbc07e8467058a022c2ee87cd106e03f409d86f715de04644b2872f15b6327c2d184e50966225443887eb1b36018429a84d509a2283c03d86e30b122c4c5e7831f199d2f3e41b813b0dee25943978adb193e168c2728ce115b225645e78ca1113a1e3c20188e0941f2bbc04585dd10e23d7c6408a0f06da333c23084af09620c340df8ecd99420fec5f34a0f81162bbc07e810907360dac5074d9b82761bdc4b2872f15c20e3c0bd80db0b0e16242688d9a89671f34577808b0bba21c464080fd0232217c3c4879f132a12cc2338bcf8dee20dc09d89650e5e2b6c64f85a10b463b3429e8061007a338429a8539096e1344342806f0d2a18ac37184fb0b1229fc06d80070a9a02fc5e78a549d9b1bdc41b813b12ca1cbc56d8c9f0b4214f4570838f02f6036c5794bd7814637f23e6cbd701162bbc2ee8871044a134c07e87cd0ab616ac29a839b16d5366e37184668f9b089426985dd1d9a161c58985030f9a366c2988caf0c2a387c7a14f5398be296a7a1c58717ba140c5894f1988fe252a0e9c0af1e12074c6664f09815e21d466688a1128d3bce4de8b62847302bc5d18ab104722eea760c87f19612e2e63289e503552036490893911b114b643d880d124d023663d81db0a5a345413a808d17cd14b663d81db0a5a1fa45c58f67054914b6760858710e614b45f34ec184ea09dc2c44e9b87a60f3c3c34e898fca2d4a6cdc5dd011a1f324bdcd9f01e62eda138cb6b0b5614d210fc4d31d9a343474d855b16d5022e10f846904e2) (q (ReplayFast.packedGroup 6 0xae437c83870f6a1cac56d8c9f15c232ec56b8bc517523fdc7ec8ebf08e6051c41b8295052e168c6748263008a068c7fc47b585721be4328865d0cd63fdc7ec8473028e11a407c87fd101e2d64057823315611c4e1c3832d0572016c2378995188e3f9c389864f0ca219ac1738ff719d611a40cb80f916d22d7c1314713870e0cb415c805b08de3f9c37c872b15ae2b6c5e28c9f132a311c7f3805b1fda37cc28ac0f908d10e1e19682b900b611bc7f386f9132a311c389866b030e0e1c3958adb1bb21ed45b88514910f202c3fc876290bf202c3fc8f7e8a2b016c4ca86f90cd60ae43958adb1bb21ed456a8c3d193e2b5c5d48473094a333c3a48deb07f220dc4b281470a2a32342d185a1101615ac3cb8d9f19d11ed615c86f90cd61cac56b8bc517522b5407c881114ae2a5c6f984e7038e1e34556471385721be41738ff70e261cac397864f12ca33ac1e8860a8e27111423982b90df22b5c5708ba9178a32ec3898ccf077603e440883bd04c2098c4d78577097a12e47f88c49028639aa389cad5187a2b6c64f8ae1197611cc37c83d9091212340a3883712ca0a5c2d18c8d008a139c2748f2c865b016c2378fe7132a0b844bd849b08d60cb4219846718f620441fc81a90c9e14564b286f90e522b5c619843f924e21e4474432d85c2126c4ca8fe7188e016c237846b12ca374c41b897b08e6051c37c82bd0cd60e1c397899f15c22b6c56a8cbb193e30f414a8e6f0b461684646847709d2150c29f832c870f061c2398995188e3f9c02d8061010210c44378ca1102e0c441c3846f028e01ac03b866b057a1be43958ae115b62b6465d89c1193e0a54737829706fa168c2d081f7038a02f428a84e90a7e150421f8a2113621d8c558888714b1061e4ca8c470cd60af47f386f900b625ec360872b15b637644a98def010226544bd8fe7188e1be433582bd00b61b043958adb1bb2254c66783d908d2115c2308ae5095a2b8462f8def19722b5461e89bb15ae30cc640886f116e061c40b885f0352316c44d88b310f225944908927191a10f447a880b18de1d8c38987b509d22bda42fc81707b230f433586f910be226c31e88b30d26259430089431f06139c7f7c1c71559217e47486190d26226431c863f0ece1e0c200890f06da308c42f83809bdf265457284311902118422b8ccf08d206246a58ca106060ff46f74dd9993e3fb24bdc2e11b81254e4ca8c470cd60af47f386f900b603e4360872b15ae2b6c56a8ba9193e21bc40b80f304c2098c1178233033625ec61584e7038e168c5568147115231a2010c995188e19ac7f382bd0df2016c360872b15b62b8407c895301023fcc25e802092a73fd47f386f9132a311c36080f912a61cac327866b05ce3fdc675819704c63fbc5094ceb886621cc115804d1faa0fdc0f983d31bb1254e7f386f9132a311c36080f915ae2b6c5d48bc5193e254c7fb826104c63fe425e81a30aee20444078fd91d7e20dc0a38cea9ff308cc11784450df21b045108ff1077a06941dd8ab10912139c0a386909fe308bc51089e901f230ac0d583d91fe1254e5708cbb18be2b5c5d486f90d8203e4040866b197222041088953050209827facfe70df2265462386c108e63fdc3358ff50e553fde173843309693fd65708c5f15ae2ea436080f9010219ac108828304c13fce37c86c115363fbc56b8ba901f209841318fd7045e0efc1ec840518c63fc66d485f5102233527f7ca9b0d8203e47e3872b19aa19ac40883951fb13f5e1308fd704c53fb627581430d21038609580e102f53fae07786cb1f913fa623c8a5099170acc645837a9fcf176478f4fe58bda3ca2662c9831989159e4b786690d7e23e437b872915ae2b6c56a8c33137630f44e189231242148c2908d230ff2233443e856709ce2e8c4a38aa508761aa2708c5d91c2104fe41b8477199a288409f85430b413f8e37d86f70bb23f860ad81929fbf0b9c6678fdd821a040413a81df001d137e42685b309be161a6bfc3b507ee35fa7edc3c1124d3f661738e8e9faf0efc6154d198aee346428d427597ce08a430d83d1005606fc13a4fd5896a0fdc6384fd38cae139c44f8aac9fa307742ff4fcf83c617fa70ac1011c293f360ad82ac9947261c6514f5797ce08a430d8f569f97139c2ce4bb583661a1c115443f887e02f45da4fc9985609827e3c6f50ca21caa7e2c6fb0df211b277dc7e30aae3bec1a74fc3825628827e0c9551f12230a74dc3cf16260db41a98c01001e1dac26f8e9a9f77123c234845b1b5211947dd8979095e12c41d283a308a305644d2839307161fac1ac845101920ab40c885a710b61d941ae4f3392d63cca7ddcda908d23eec1f883a51f7f123c16b84b49f7711ac6d4845b091e1c9c0ac82d7054a3eec25a4fbd96d632827ddc24f07de034c1c54fb987fa1e94321885c9f6f0b6c31382ac99570674266435787720edc006815f06ae32ac6b2838a9f6b140c007421f8b8e087a0f8c64903e13ece031806f17753ec61c58d651d191146069845097031f0c5c04faf880610bc3e488e09c4b05ec71285209f5b1f2403f85229f570e0419d4e8382be3a0a60dcc7b04ee306a69bc7291a6e1efa7d4c87d15493e9e281808f0a713e9630a86949f4703a472940e381c618d27d0c2cf1b863e7e3ab867d0e1d3e76029800e9e573cac0eb4e7d82ce) (ReplayFast.packedGroup 6 0x2b5c56d8c9f07622ea44088887129a29a417386c1057210345fe8413077e097c131822f01b603d42b5818b136204a4606440d881a0cbc3e4856718dd0316201805b12d21e2c56b8c3315c232ec56d83b113762ea436082b9018a01845fe84070f92148429184b912a638442b484e70ada217a062cc33178a100c0ca819301b6031409487e51d7a2314007847f116220dc01b8297102637cc1ef897b98de221a1d8c5eb013e06540c9868507611f96004802b021a25ec648472d8c9e19b433482e7013e17ac0ca871383260ec61158229018a00ac7ce423b80b61b044b48b63187a09fc39686690761074e0108691030e0c2420c81d300b61b0415c89690476193c33686530cd2197c173809f076206540c98aab01b61c4c3978ad717522f14619885f0aea1f9441f471382520b9c3898ebd052e00ac5cc47e59386016a11dc1d300b61b0415c89690f162b5c56c8c3312b2270c6198ba900b608ec5af87e511ba22844388817129228ac47c8c6f034a1ae4131856d1a891f9643e8f17145508ee619805b110e1d8c47a891d10fa08ec2fd889f1e2e250a11dc54515e5074e02d86c1057225a42f585d91c0a19a456b8adb15aa2b6461989590bc2074c3b187d90fc9074e2f08c3d18662d7c41589ab03a6251c11d892083a723e449a81d2935721fc4d54b5f88fa11e4637887f124224e446e482b9292252c51588f9114212e463781a51a89204e61983bf13862d7c5154679972e062a11dc8c910f621f449a889f187a20ac41f86791a5a08ec55a47db9c6a32420e9cc3d128e252c3ed88dd0bc221f478481d31fa5106602d80210d22061c18489690832263c35f82e110261ca456b8c33133d2d7e25c8d448fcb221c3b188f50a8220ac3f24aa7832606440448cdc94af3aa466e808902ae064a416c82d1455267e63d846712f70f644a9c8110d71228e170819101fe2bc2419c1511d7a042c78e48138cda204a35cc9c312463db4493441985c2008418489690d22016c2378833096a11ac63d8467080610641ec8417102219b415e86b90e5a2b5c56c8c3312b22d3c678483380b6008423783090d2211cc2358c7b08ce0f6424488110a3620cc640483592d22b5c56a8c33187a351c4938d2d129520ce4b485eb0bb219a40a38729154e3a1a28dc817106e146a409c669013e17ac0ca881303251ae63e48c468b1b103c204820312a50c264c1886f1e7a17644c18c470d22061c010830905ce20cc5fe842f096a0d041e7860a861331743b68f3d0bb221240a388170042260c62386690d22061c02d82bd06122b8456d8ad918be327c4dd8dd90b4233a42a185410d7212e43b189b1033e01dc52c858d04250c2615e872b0e621b0418448338f9219a44c1805b05ce39a46628e490d7e25bc4088c7b0e5203e456b8a97178a01b46f946918df61be47e289830a35061e0c382e70042016c348889d0f2e228c3c68e69130633147248c470d7e25bc408866918f61ca415c80f915ae34645d48c33097a098c4d78f99124d1a460c382e70042016c3488e69130633147248c470d7e25bc408866918f61ca415c80f915ae2b545d48bc51866098c13089af0aee249c17a83c5045e12f47cc8c6309da07445564691830e0b9c3c4802112d21a443278669013e17ac0c9819510260ae41d88c3d0eba05744628155005600bc51143b18bd60ec456a805b0d7e1cba409c6690bd6337402b8ce08d2300844b4805b0d222b543c5846b0f6b1afc394478b85721b043964691804225a40c38c3d0d22263c7ec875d90663c62348c02112d2016c35f8729187a00844b4818705ce2b6c56c89bb12b21a442ec871312961e2c419879502ba064c0308521013d1c4e2ec82e708e611fc0ae884b15d20e440648af08d2330f461c89691062252c4a1847d08f223dc34888d919ce13cc556828b0b451a463b0875d0f661ec47168bfd0bd6168c0948192830f1d843ae802100b619b415e818712be263c4c186bf0df622743968ad715b62b5456c8ba9193e30f44ac869110621c4c4a587b30f6238b405085eb0b4604a4143818f0326036c13082e08d2330f444e8691102e3c6442546918bb221c20c3c1870df23f1428dc5d91779061e010818700b61afc3da8c47057a3e3c56d89bb193e1a4433688350f261e5c451851b0a4201ac79e88130bb120d6010818700b61afc3da8c47057a3e3c56d89bb193e2b5c5d48ad50d2225bc336832d0806103c2048f3d0bb213a46ec8d230a3601dc10181fd155a204c41a8491096a0b844a9cc2b04bd204e2d1859b027a33923dac69112de016c35f82bd0cda1bec3968ad515b225640d18713987a227437d896f0cda20c4646894308fa11e447b8cfb09e63fba348c7b1188d061e0c38468870f30ac12e432d8cda34e450c41878042016c2358da907b2061c0d1c5d91901061e07c86c1057a19b437c872b15ae2b545d48d9f01e6098413182310466066c6378c2b0bf6070c27b88a31559008602d89951fce311c37c846f065a0ae41c3802109d2068c33581870e562b6c64f8691028e369a0d1c2b90df20b9c7fb8fd91d7e051c41984690b4603e45508c3917522b54131872b032e193c6754021870e11a402d846f132a311c7f3832d05721be41c387130f6a1cac56d81a3030e3764010880f8862204c6d441a380b61c4c407832d01f211bc4ca8c471fce)))) (q (q (ReplayFast.packedGroup 6 0x3bc36082bf12ca1cbc5708adb071e26ec0bd839b0272212c0e9884b00b612f4184834f932a21ba184c6691f59023625e852280e720442bb826304c2249c17a84bd1bcd007602d80c5057e1b0410486fb011a25943978ae1071e2b5c6198bc51752041c07783090c6a0f7c0bd8073003a20442b6826304c2249c2fa8de6803b0314184805b01de0afc36082090df602344b2872f15c20e3c1ef817b00e6041c217801d19420c441a0863515b6327c4e08cbb060215ac23f88b11b4208bc34e8a2f0eba205c1a7837d1ace15041a6475d818a016c15f80ef0d82082437d808d12ca1cbc570838f061218d41ef817b00e632ec6d0822f13622a4c119847f15aa30f456b8bc510de21c44ca85f11026221c44e875c902715dc2ba84bb097220b42ab456b885e38d41d5800f1e2a29021efc107085e00741a082f11942023410480c500b604a409b813910be212c4d282ff0ad6324a00ec05b018a0afc36082090df602344b2872f15c20e3c56b8c33178a28dc5d48107085e03bc030895b02f604a409b81391096204c19c89a5199e204442f85751a8e098c491801d07bd217e09c8137057e1b0437d89650e5e2b5c6198bc5146e2ea40778207102215d46a3851b06c5204e17883351a060d0c1a9881106c51f96119822f01de34745588d9b144118d6098806702f515b64088f270aee098c49384bd1f310c26083842f00b6028c5eb8341061215b42ff8635006600c429b8649044d15b605185fd0ada18946ca822700b207ca31ac5ff0f16089c32486350a6d1e2e1ea81be8d2300cc31ac78509c515b629d85370ba215a63d3805d0a210c260838684811b041c2178209131e15a44378ca30612028c5eb868f19b20d043d08ecf061e06a418083fd037e0ca4046885c8613263c2b48c8110de041c21782090df6031402d80ef0d820afc2f88225069e223407d8eed061115ae24183ba8ad3016c06282bf0d82082437d89690e5e2b841c7898f020e10bc077886f19020d3c2f88bd71d9e10361cb8468869f212c1128137072e05ec18180610681082608380c513060d3c206842f0ace193c4c185151a2608222b3c39718d1101e4c1886f19a6277c424400380060014203451b81823bea28ac98308332b440d4440d818a0e6c55f44078c6a26c21a7c983069e0fde236886e869f0d3c062805b0be23cf21a7c983020e031402d80ef0d820afc64085d10df204e43958ae1071e05ec030898310de21241cb839b085e0826437834106063172083c1070df6260c7e2886e840f08c41304107820e031402d80ef0d820afc1a78137041205ec4ed80fb17522b6c13182070e550d3e08380c500b603bc36082bf069e0826104820316de1caa1a7c34f020e100c06282ef00b603bc36082bf07ee12d44af898f132a1cbc204840f15ae2b845d4838f1f463fac098817a87ef0bbc07786c1057e129c24884891de236a44b288110e5e2b5c5708ba9178a30cc1c78fa3135e15d4491817b07bf1f7c6dd434f820e03141778411132a0e6c1d08dec86132b6c39541878ba22ef2083c187018a016c07786c1057e041c4fc89fd175203ec1308fa30612018c1a74107830e031402d80ef0d820afc0838001038604c40318211041605ec33086550336276c5d48bc5186609841188233154a313c5a48a5114e60f646d48ccf102215dc266875f1aba1dec4b289091249041e0c380c505de016c07786c1057e0f7c03d806f07ee041c1308a0d17522aac56b872b0e5e19b40ff895f086238ac14941078d820afc117823314420d3c56b872b0cc2041a1fbc6fb0df2174479e434f845e32cc5398bbb146608c407786c1057e2ea451b8bc504c6367c0cd8c2b07b236a46678811072e15dc266875f0efa0d3c1b143df830e031402d80ef0d820afc18489db17520984131822f046208cc722865517c10c260bd828d826e08ee09c82359096074e2e88870830f031402d80ef0d820afc03e866b030e084c1088881033607140e18c2b04c2284c5d480fb15ae05ec146872a830f19ac03e80ef0d820afc4fc89fd04fa2ea407d8ad901c205ec3958fc702620a243778be104b90316062823500b600841848419018a14540c381d30d2225a4336878b15c2317c15c823b11022b5c5d486c104c609840cd822f046230ac1d8c06b1c8908ee062898f188d074e062898f00421a4418484190572016c360896905ce399c11d846901f21cb43c58ad71752098c0cb81d284770fb46d441d385ce399c7ec84691b520fdc5f3839517f9061e062898f00421a441848419057208ec02d86c112d2100c396878b15ae2b6c5d489bb030e0b9c7ec8e6708fe146c2348da9129603e41ec83f7113e23441318261032e0efc118823317ce294455280611c86027a0c3c05b0d22008418489690832100c396878b15ae2ea456d80c5131e1b0415c8409190211a42f585d901f203cc6ec8fd6818b0084348830908320ae411d805b0d8225a40c381d308061cb43c58ad715c22ea465d80c50812103c1d8888718de08c423c825f03f20a4a1d8c05b1866102435c40c580b61a44010830912d2106415c823b03a6100c396878b15c232ec56b8c33178a2b54360818705ce0ec406285d9081a1ae423e840707be2ff47e9829716d204a406d818a881b008434881870612106415c823b03a6100c39682e7018a176402d89690f16) (q (ReplayFast.packedGroup 6 0x29b6177899b1de1120661380ed01b612045ea830319ae0db41a88bb10671120661380ed19ae26e45d88c791c45073e61380ed01de016c2d28971056e1b0c3978ae119762b5c6198817039e1244567812908c2335c65a8789090229b43e98aba99af26946674cb5902e388c4dc8c0117622c043b54481892237d418e89b907760f6445d840103820a4414b843b0901328e14a83e50521318e119825e8fa71f4c78241cf81de016c2d28971056e1b0c397827f01d203b406e8819103e1d8c0578a3513620d2c70b8131006e03bc02d8825102e16944b882b70d861cbc5708cbb15ae30cc61380ed01b6218c0e78c6303860a5c49d892298c710bc2308c9302c6256c0078c5386020cf4624c37f06d9073e2398d8d052e0ef40e78ccc984f03bc606c3a700b52ef64bf8491199e22cc4aa88eb11e621e4490450b8b82142c7a54b6f89fe14e256fc139026e21622d2c0ef00b616941cf89e484e3134c2c3855b04e1169637d86e901de03b406d84dd0b4a19a4230860b15bd16960bc85a496bf1bec2488b6e8b4b036c07780ed01d203742d28b5e973304a409b8ace8b4b137437d86f50dde1ba402d82b7073e046424885a50e662b5c56d8ad9186626ec4ac8b6f0f863b5c5cc860d097e236444d8797198625745c3897911e62c9448e87f315752e6602d87c315622a9453c8a21165a133c278877b170d2dbe37d86e915bd2d7e06d80ef01da137437d86e900b60adc1cf81190922169456f805b1c7219a43e18adb137605e429045a580b625c423444dd8df21ba45a185590ab6016c26e83a715f1137637c850309fe140426e800f0bfe1dac2d2830b1eb92d0e2e385bd0a0613fc2c3858909aa39e40074af38b8e156c2ac8e849517209438485a294d313a465a4a038cd6020420889730426309c39846bd8d7a007c00d826304b61ac4482c2311f2d1af661589050d7a1ac47a3490584c2097c0ce84cf14e631946598c4f14e202dc4828ab493d301842908ea693cb1bec37c885893bf0b247e882ae92a7170c2e2855d1f6908d64a98234935b171430b871892a70e544a949ab8d7e20442bb46178a72185c29a462999ba3aaa10ac2150c51254e2e88c8113320c241cd82d71c35197e077846682c30584629462f913e18bc4a541d383a60c242e8865f185a056c441c2d70325217e5048244902703141738fe08cbf17441cb8d5889af21e466b41d383a613fc00585d1118e197c2ff84d70a762dac1d080ac8fbb29dc502465f918e17440e984ff185a197c29d41d38ba2002c0e9884b044a136429a8b6b073630b23aec6bf12ca1cca32fc4d70bfd00a629c80290a6109e60048cdd035e0b7413c465d838a071c5258a028a3b348c28e406d80da3942289c5030a6a14e430b86950c72144a197c87f11c50c260628309026e04e4425812b0262007415f805b04762afc37d832f12be263c4ca86bf138a2b5c56a8bc5186630f443885d108ce20442bb865d097a11f423c8bbb1516294232ecd27025604c42bb8575097212f45158bbb0fba2e8c6dd889d1e1d0e1e2178d74865f0c2406281370272212c4374309803a11ac062801d00ca0c2411d82bf00b60cbc16f842f01c21bec4e28c7b15c226941c78e5e865f019455f806500b61afc062801d061208ec15f86fb138a2b5c5708adb178a0e3c64f817b00c201f423388110aee12dc1c3832f0ca710c46ba43df934a32821c3c53510e2139440b85a310950cbe336805b0d7e0afc37d89c515ae2f142ba8ae1071e05ec037806300fa2b644ac8adb193e32ec4b285d1173e14fc2a08bbb065e3c840fe840f0c5a0a5a197c05b0aea15042bb87731c1e38b441885a2861300746b980c4851b21bc2f8884a8477016c104c0f108cd041e2028e0881c3260c7254071873610c2032c01d1af2031200ec0c5003a0e6c070823b00e2007410486fb020e031402d80ef0d820afc1848ad715c22b645d4838f12b205ec0328333065e0f7c4b4865f11c62384441861111420e1a070c0e1051a031211dc2090df6041c062805b01de1b0415f823b0ca604dc5b783088ca708ec038801d04121bec08380c500b603bc36082bf07360c2456b8ae115b22ea41c7895904ba05ec117823300ca0cbc1998a2107be2ac44b4865316850c26395872f0c9e257c4b489650866316c44680de847701c400e82090df6041c06282bf04760c241cd865c861306ac4f5862d13d215ac14b8295045e08c463181d10611197610486fb018a016c36082bf15562b54397896907bd18b623e8fe88ad704c47e1423b81c201c400e82090df6031402d80ef0d820afc1e283bf07360f7c4b4872f15ae2b8456c8ba9071e2564130822f046608ec0bd80650666288446d88e30c5a2ac21efc0e104121bec08380c500b603bc36082bf132a10cc3478d0118b621bc06f8139102e22343c089650e5e2b8456d838f193e05ec2d1806109ca14da070c01d018a0e840704309835631244f289e90466319423e8293052a073c7e140e1803a031403f807104121bec083805b01de1b0415f839b06122b5c5708adb15b22ea41c789bb12b205ec31a80e102722884003884b14fe0f7c0d3826104662ac41318c63077e0d3c4b487c91c6d069e2fa84b9034d0f7e51086510cba26b4558430980b61b04397896508d101c6038801d18420312038c01d018a01c410486fb00b6) (ReplayFast.packedGroup 6 0x9644d48aa51562289c2b58a211aea0a44031847d127a11e43168ce7081e082c4fc8c33139a247c3ff82fa83d305e4053898501de016c076846900a625b468c8c2701d2037415b8a1b143a30cc13e86130c9207a438089a915620be451087f311ea12cc031891f04b2083446b820a8c9330cc02d8139026215ac49f8ab10d6e12ca0f4c0ef01ba03a4076817908d2014c30989bd16c6287413e8a1b1866029c4c2805b12da346461382b703d226a455882f914421fcc40c88f50966018c4a1891f04b2232c1064613943a09f450d8c33175232ec02d896d056e1b2443e819d0cce0bd452d825f0ffe13dc10681c5099113de03e8063185e132a264c20d1e160c860e18c2a85f3287413e82b713522a946278ab1146629cc510834b00c61f5417c8a51081e310a17cca27143a09f44de805b075a11f44508409149a0c4c17c8e45174619bc3ff887b0f6e132456041e9937a2d8c50d8c33130a016c234896d0bee23dc35b8f271e2212cc6c08321145611f40f4432190c6016a0f4c05b12da0adc515894316f211e444e806303863812053c0ef00b6036c076817908d2014c4b68c271a32335c07480dd056e3bc46a180a703d21f443b48c0106da333c25684a507b20e2c1c68129102e30443f487090c9217f4315874b160e176c2c486ab0642233c50f89bd193e2d8c5458d671dea33645bc8a2f0bee018c0e184f706961f54702432181b603bc0bc80ed08d2309c68c8ef103d2300466b84a5071a1fa43a584b700a6350c06e80e9014e1da466784ad071619243158c110e12205c09483d906da0bc43e8805b056e0c843ff86130bee08cc14a829108f2070c5378bbb142218b443f840f033626fa309c70900b60adc3f186c910fa0674333861315422a2c66c8d668e97161c3a5858a8fc725b44d48cef052208c45528e9d0f131eac5d1464991821004322cedd03d90c8607780dd01da03a40bc8469184e346402980a703d2300466b8ef1094a0e346088709102e0e2c0948ccf07b212b43b487d11a86016c4b682b706420bd479389a90522095c4938cf110fe18ac61588c1006e31ca190c70900b625b45a98b4b193e2c4461e8a8b1ace21ac65a87b719b107a60768c271a323bc425680ed199e03b4077817908d2309c68c8cd71a860cfc06e8053014e016c4b683d9091237bc3b587891ada18ac45f8401038207a432286490c7e24d4190834307160e3409488170e3e1c240b68ca103ea176c3a886ab173212cc3f18b53193e16825ccc763146a0d2a49ac0ef01ba03b4074817908d2309c68c8053014e350c02d87b7126a1aac35b86c90ea22ac42e485db0ad6288438488250cde13ac690493580a603bc02d87b701da05e4234887b0ffe309c68c80a71a8625b415b8cf116a225644678817104a2be45cc866f126a2362467c7ff19e22d4c58887b712da21aa190ccd71a8612243b58d6d117e100431f86490c8a07a40e0862b0f120f6419f80a700b611a44b682b71bea176c3a8853106421aac25b88170e3e3a5c09c870910ea1f5470284b31bce30d45ab8b531696152c62f8c9f187a2a2c4a188cf1ed538163b18ba318de2a94207819b046634a261ac7f3096630d44354df59a86335c6fa838b071a1c7c0b681f5194137d666b8c789bdf03b46138d191603335c58047d588f208c43ea8e169bcf1fcc47a8e89096532fe43e8cbf1d6d35b6667833906ca0e343ce8d6d18e707b420040a799ae11a40538ef119ae0c0c256833890ef1c142738d208e8322f42ff40a789222f544dc838d18021dac4878e71199d014e076817908d2309c68c8cd7132e10c46f68d43014e12446678457116621dc62584010e8217fc0f68a9f00a63b92053cd1901da05e406d80ef184e029a5cecc730a3d29be14181c313521adc5ce4913932e244c64340a7932e350c2188cd714de0ce465082ff0602029c6c6804b06ca0e2a537c431132e1a2462d84310bb611a419c83cd060622645378dd98d9a3a7a6d0cb3d16ca28ac3808aa519de289c4a282fb122a23e474e840911b5366e2ed8f9a9b2b1c1c0e3894b1de60a5a6bac6b704ae1b244d4828e9a7326a41084c0b85ea302a68cc0ef19fd344e1478297046608c467d8ce71aa933fe1cf805a99c30c0419e4cc38cde3912621c19b0415301e0e38ab0966f176c603493f8d3a26c4547893f0bf500961758ccf08c212bc62181e3004924fe2a98f10926b250449a893f123e0a5c65d8b56965317240b18b36959713fc7484a6f8d12176c4cb8a6f0e4a2ca2537c643035121de4cb8491199e22cc6618c23109e243a40aca6f190d1f564de828e8b4b1f5440a417981da05e423441cf9b1a21da0bccc270b4a03bc02d80ed01ba0adc4b886c30e5e2b5c5708adb1866317c58881cf0eda1ffc0bc839f19c2249c3b8886b102e118466b8d8d071a30043b58ca10672009c56541cf81de016c1cf81ce99cb242449144818f1e00f465241cf984e03b40e784811762335c4dc448188c2335c6c6838598f20e320e7c481039e309c07680ef0b4a03a406e80db070933862018bb1085e10c421c866d1c890e1677784611b1a335c02d8971056e1b0c3978ad5187a2b6c64f8ae119762b5c619838507160db41818ccf0e3e12cc09485a10b4632d466c44b38fe612ca66ccef51ce932d647b869f19fe250a1c2c38506a60ce41808edf001d))) (q (ReplayFast.packedGroup 6 0x1d4a012c7091acd00660bc80ef01d203b406e80db184e346402980a702e610bc00c8a6700ce193c71a82590bfa009212cc17901de321c06d80ed08d2309c68c817305f6014c06e80e9014e006453380670cae198c3278cd705d6129c0f48365071604a4181838d0e3e205c1808ccf07b2016c17c8985001e03442c584b7160e1894628806104b20d2c27584e9136217ec35b854b119e1d8a1a5cb9d151509663848d6715422a8c7888c951562177428f406783d2333c4c28469056e019c0f181df190e335c17584a7199e016c17d82f9085e2614234896d056e0c0c1808365001e0e341c5826501a2205c38f81290e9a09642c58709136212dc58386010c4a31440308ed710ee2a1c5468a850bf632ec61e8cb51e21019e1a584a700b6335c17c896d00ce2cf459c81e91976327c588830306ca0e341c588170e3e04a443587091516359c3ff87f30d3e33621a5c4a700b6335c17c896d0382019c59c8b31193e2c4461e81e906060d941c6838b102e1c7c094886b0e122a2c6b387ff0fe601145bc41e9885e069666b833880cf10bc66784a707b2100444d88d911c221fc209401981de016c06d80ed02f211a46138d1902e60bec66b805305f210bc17580a7130a25b407480dd056e2a445dd813100ce00640e0804503a2095c0d28521150e2a144dd8c3318722ce42598a8b0aa611847888d8d199e2a94200887d113623620d2c2571522016c4b6864f0cc621cc55281970e0208cc47b825f141a285461c8ab516aa2a2c2598552803303740748bbb026227ac06d80ef01da05e42348c271a3205cc17d80a7130a016c029896d056e0064331865704ae2a94380823311ee0a4450d8ba91866097c49083c50355006606e80e91776036c07780ed02f211a46138d1902e60bec03389eb014e261402982b704b206945438a8500322ea443f887d035607a412b8c63154907a644f870703d1069617d805b1dae12dc68686cd03490066077805b01da05e42348c271a32335c029817305f2029c4c2896d150e26ec6198b3911b2227c00c82571aa9096609885c90e12096217dc42f05d6335c2ed80a30d160cf4114822b0602333c0f1878b0c4a321c68642f98f862f5a12cc05b0b92176c41284eb0f86019c69041a5990e1d1c012401981ba03a45dd813114f6036c07780ed02f211a46138173085e029c4c2805b00a625b468c8cd7056e226c450889f113a006450d8a1f143a2aac61989bb04ae12cc67887ff08c21d8c5cc80af1b1a333c514840105f6078c64387d5199a21fc4908875034a297c4df84b70996234412c42578d6e1b24552401980a605e40538985113e228444d80dd01d22eec0988a7b01b603bc0768469184e05cc217805b12da346466b82b7052e0a442398479128224e4119801904ae339c4678aa5199e24842008b5316aa078c4dd8a61190e12dc26587c304b3019c29084eb0b9234320f4c62b155a321c12c417382f2029c4c2805301de036c61380e901ba0adc0f4862b113e1c1c32d81c7190e05cc5dd813100c60be450e8297052211f400c84c913ee096455642f98c56321c557825989ea13bc5c9417383d2071c029865b02f2029c4c28707113e03bc02d80ed08d225b407480dd056e05cc50d8a1d137a30cc13e8959155e2d8c17c820f13962374470825910f612cc24042f9881e1d2c3168ac682e707a40e380530cb605e405389850e0e03bc02d80ed08d225b46138d1919ae0adc17c825704b20a441498129027205cc23984790c5a3be4567838b0e9621fc5d8871f06a628f41818b8085f307a40e380530cb605e405389850e0e227c2fc80ef00b603b4234896d056e15ac00c82310e96083c4fc89ff18662cec25988dd1e4221ec3c441e982f2029c4c280ef00b603b4234805312da309c07480dd03d20be42fb86c910fa0674333834b144e16340e181c509ee12cc490892711f21ffc3a58a5117460bec3d589cd16663c8227bc667033a0adc5ab8b55142e317c530825f046230ac264874b078e1df427b458d8cce0674364805b056e184c031864916ae285c62f858d041d1926333887d00b625b4490892711f21ffc3a584f71ea6083a309c667033a21f4364896d041a27e45d48c3304be12cc49382310ffe1d2c5d187ab1a550d2e333819d10fa1b2402d896d056e29ec5dd813100c6070c74b820d13f227fc6198b3b124e1ffc2658ccf0f860f644068d1285f307a40bc80a7130a03a406e82b706961c0411982f9177604c40e1829085f303bc076817908d2029c4c2834b11ee08cc38082f903d2016c029896d01d2037415b856b0386071434e8a8f0c260a5423c862d14de21fc50a8b551241184e47b82330e02016c09c864905162d744a48819103e154c5d18ab5169636022b5c179014e261402982b705260a4423c862d02e61d2c0cd8d2886970be40f48179014e26140298d1901de03b42348c2700b603a406e82b713522a94558856b1442018c3f1834b16ae285c62f825f041608c43a5434b956228845528a33144e26a44b684b306961f543a5820b13fe184c23e862d19e2339c3ff82fb138d1f8e00c819b0c5a0a3a3a5c409081e2942309cc5f13fe25b4259861319e2249c49188a10812293443d831310e9184e4b687ff1746207c3d58da085f307a40bc80a7130a03bc02d80ed08d2014c4b68c2701d2037415b86b704ae) (q (ReplayFast.packedGroup 6 0x39646678fdd060207ca4e3cbfd05ce05744e3818b0d7e036c7ef827503be0ae43be847115ae0ee42238ba90716098c18d89b7832e32420efcc7b03be337233cc4a3132e1c4c478897f131607444af87c7136e05741d186fb05ce119c3be8adb162221ac5fb836906a619e24e3c5cd169926de251839d03a11c4e21982e70d1e027c38948f1894e128a389c5d30e263aa202cc68f086601645eb477d85720f520f9cebd0315016602c832903e61d943d285fd1ad518165fe83011d7a062c0808111001e1e2c02c8be689473aec7fb8d8d0866111430584a307f206a2062c43305ce18147fb83d1078633ac062868c8c0b10cc0e883c3876a0b9c66783a307322ff4368417991e205e2183c01f07861df418346038d8218141318a1317522a6c56b85770c061caa302c6050c1e2f22356c6ad0a7e15d2417c541105e16824d0c4b914d104261a9810906d924fe3e38b228ff71fec4ba845b145a23a249ec2d71f991bc641484e70de2168a49cc90d090e255249ac90b1261235e38a8f908c271e7c28742d58cea0b5434086130bfd19d616a81dd0cea08a2467c8e111ba1edc7604699861219da2a7c6990d4a097220ec69f1efa0a4216fca210a9e02ba0f4c0a90262018c0bd414199ae0e32053c2ff0606363446b409792aa12447118393019e1fbc1ac407380e60bac184839f074a07a403982df05d6233c3618309012e25cc21780a9028238f471c8ae1071e029a0a0c30300e60b7c17588cf0d86025c18480a90ed6300417f8d8d12e6333c4d2838b17ae04a471c841d0281233e467846891af1c7c64948cf80e60bac465c3a5061123067678ca0917f1d8c4508c6e8aff25c45d041218012003409040a78152029a04bc57f08d215fc04b82f71d7610bc45ac98b1d9e3a522bfc07305d60c241d280970afe02a403982eb05be0c2437d83d515c20e3c17b842f116a1dac053c0a7063a397a45ac42f160115fe054807305d60c2404b86fb05ee3aec2bf488f82520e2a2bfc2eb05be0f54570838f15ae2ea421784b1094a06a43618263032e15fc36bc3a5199d15fe21789a507fe37841138c0100c215fc1c540979d7601cc175830905be10bc05480971db6223c42786d7074a2d7a36bc3d515ae30cc36b488f92fe3aec2178f69035217fc4578a9f0ed51b5e3618971109e0e945de43d592e21b0c397409780e61d1c175408383aa0a4434f822f0aa901ce03982f7072e0e7c6624073885e01cc6f580830dae01844ad8353012e3acc1ea887783a202a42338ccf094e1b0c4d28eb907162b8409489e2812f1b5c04b80a300c210bc0398deb03a2020c054866908ce333c2538469136e266c08f8adf02811f8e1ef8cce8107020c36bc0730d17335c6fe4083885e01cc6f58991130a1a2c0e8895f01520184051895b012e1f0c0588353094e119c66789a5136e0e2c40b812902c605ec38489db13b227845d48c39162a26bc2d1802510d613a43ff87f3100a020a0e8c309133101ce21780a9074a016c184868b0cee26646ea84b51d1e12543658473092236344b081390da201840bd89db13b22ea45e28c33155615b403981d11a151b461da82b68d17265c34684b519d60f446c643d593163a3a15fc2f106810ade71a834107aa32420dec0a3068102a615982bf056e02a417b81bd0fc635c415dc3a5133106f615b846681530aec15f8681056e0aec71f887705660afc15b868b057606f405486d70da206cc66882508daf31ec4c285ff0e1a1d543a086d690ef0acc15f82b7130a35c43f4c39f01c11f96351891c8d170acc15f82bb056e1a2c3f28e3f037b08ac0d881b3035e06f463d47e58576028c3f1c2b71ae51f5636885fe8f97094c2ff46078f5e2e8a2b9c5730aea181c26645098a12155a3bac19d04191dbe363819d04b9069e5288a81154a19940d342f7872e0bdc233472580620cf217bc019056e0e7c184839b072e266424a88370e12016c392847f026e21bc7af87e302f6276c4ec89dd178a2aac51c8c39187a09f42408d0b052a22c46b385a3038208bc2a084eb09ce13a45ef87d5015a0bdc175842f08d2118436588991b5e33546938d330c9e221c4b0882a85ef016c00c82b702f6276461c85a309ce13ac1178bdf09d2359c2a089dd192a09f44ed81c517c21fa43b785230cca33b43f289a9154a0bdc528476f978a006402d87cb0eea1dbc3f286c71be51f2e55d8afd0f951fa63378cf31e1632c23eac7d517c21fa42018cc308611fa6650834106220bc41be89a1069a2eec51947e380c201f43eac2eb085e12d465083f5199d019e5f0801500cd1f3e365881112451e2636582628c1b183430188d88e8f0e7c1844725873e0c241cf867797f63ca2324c89f0e0e252a1eec8a107ba2382312c6c91a89184e0d9822a8bbb199c106458d8c22083a2bdc01908cd15ae3dd8ba28a9706740cd8a5289ef2aec57e87ce89eb1a2458985030d0614e42988dc5195e15ec5ee44cb84ae0982264c88f1b8912662fe8724890308cc38082948827227c6ca434b81b615d217dcc3d161506f60de85ff0d02078c1144259913625720bccee707750096412802482e7176c0b98e990e3e321c56589ce82e7176c45a8b290cee321a074c36d06a210ac19c89a506363a6c1dd40a7825204e409b8857063a340c24c8ca0810714242aa4067996627240414053918e) (ReplayFast.packedGroup 6 0x13240ad815703d513260f0805b08860dbc3e383210f3e17342df8bdd04aa15f40c641ef83c2016c221836f0f8e1f0c190879d079a23b421a841f05da1e7c3d085cd0ea616bc2dd86270e1607bc2c48ec5010e017a1e6c5cd05da0f342c18752879b078402d844306de13243e383210f421d9436683cd11311fae08a818e8b0716bc6e286230b0513260f0805b08860dbc3e183210f3a1734369898917b21d4426488e686df0c8442b836f0b9a016c1cc8aec86df0c84429885703c2173402d839d073204541b78ea305660bb416b866b0df61cc456d89bb0a4612dc752858689bf006c729436f822a0c843d081e10b9a0184040833b031e0c0475e432186de0c842e682d7183d0dbe19085cd00b6137c1b7839d17850dbe1b784df90660b8417384df03c21fac02d84430642036c7628115074627241cc871e93930acc334805b0f86205c3b6839910b2279418d873115ae2b6c5d48b1110d61fdc3588d9f19de3674196483386421734419810f138f3af40c94833864217340ca47eb8642173402d87eb05da20cc2e681951d8a3b1c08a44df8642173402d84df10670e8c1ce81151785137e190805b08620dbc7628115073238ca1b7c3210b9a016c0c781951786137c1cc836e8d3708cc34d82608fd70b8c419436f8642173402d8bc306de063c3f58f0d1d79137e2e68ebd02fa137a419c3210b9a044c36a818d0b661622339c97d0ce5110e4e3895f0b9a016c1768e7312da259c36987110ead0c862e68321010e012c22187e180b60e8c17681150321110e02d8321010e20cc221839d13c9110e190808510660af402d81e1102e271c33580870f8e013c0258037001a01842e687e1073a1cc442c871f07462b5c5708adb15aa09fc3b681911752317c58889bb187a0b8465c810710d633244f484b71a1a3cd44e48443068612941c549c98c02169637184688887110c00f801b041a097431982310466294a221cc2b099e29cc53b8a7b18ca2c0c31684430b4a2522419c321010e012c16b89c90fc3016c2dac3a302290c8676285cd06422e42270c2c30d86305a190c5b5138e13842ad8b9703c219ac02d800f004e00442ac876b0eda2b8c12a85b31d8a018435589c905660b8416b873315c22b6c13f8c5f1376041c65c839d0a460e8c42c836d08d20d0c1908e170c1e3bfa2dac4e10b661f82270c5b509c2173476282e7032113862da85cd1d8a1624355806103c220cc33589c713920acc3998adb137613847b8852289c320cc0f0805b0b9a3b142c485b513921f0c3e3809305c2161c30e84e10f0217fc3718eb4939317340c849c780b625cc4b8896b0ff6223442648338b6a1f862e68ec50b730bb40c845b58b9a3b1475745ad911a1fea2bcc343071507862e681e10af216b428185b90b6a3b142c487cb0b0d0ac619483f507f60ac2190cad715c22ea462f825f064208322dbc7e1121116b62bc85cd0b6e3af42d686171b62185452745b7985a38c22d6c5ff0af217345ee81e100b618e4298853909a602841ce871e8af307842e685590b66156c2d58ea70a6a141c30b84d509a63a4c2ff41e1906617340f085ad0af227242ac855b0b6e271c75385c50a0e185c70f49c98af216b42e685c10a063b142c449c78a063b142808559171a1daa2dbc55b1d4e329a2bcc5ad03c220cc2e689c70b6e15e44e48f8a939f25fc47449c98c723e9442845b78b5a17342e285c309fe15642ad85ff1d4e185428345ad8b9a3af4616810f09aa14d42db85ad168507862e681e10b9a30b40448ea71d7a3b142ad85c109fe14a456e49c78b9a043c762857d1d7a354a494c4ff0b791aee35d892691e3066c107425185c20942358c2330d620982419c09f0b9a1a1441984d116de17fa419c09f0b9a14ea2bcc4d10af217fc27f85c08f9713442bc87ca8fb72e8c0578aa516563e32392cbe719220fec19e467982ba062a251c92912a90c3671a8ec484cb1eb45d141df97fa062a062c2b908d5020e1178cd880b3031417384a303a2265c4c5897f11e201643ff88070fe620146678467022a0f64041809117fa027c5cb81df032217341ce8b9b06a607ce18687671da9077e08a818104c9020e15c86fb0316065409485cd0bbe1df44128ae115b632ec64f8a8b0b4213a427384eb015e2e8c4f88a91010501663ed805905ce128c4af81d1132e262c4bf843303e6077c33c88250df620cc76684330946257c0e88997131625fc37d82e703e620940ef867900b220cc094872508fe0e6423382b90efa2b847ab8cbb1cc11c9646289a50e4920ce1738c7b199e1df41cc8adb118a05545888c9110d600c472c405985ce128c0e8898b0866077c33c868f045208ac5eb834107f600c402c88c48fb70b9c251895f03a2265c4c5897f086607cc0ef8679104a1bec1d18ccf08ce1b0c3be8ad715b630cc588892710d621e43e3868f04520ffc476467981222ff41ce88c483bf128c4bf81d103e620944cb84330df6262c4af81df0cf22c5413f877d0e270e8c233467985ce21ac1d187c7199e027c7ee818a83bf0b9c5fe818b01b63f7c13a81df05721b0c3be847115ae0ee45d48263032e0e643ed41f385ce10cc47884a312fe265c37d898b03a2257c389867917fa271c41381f3162a09fc3be88330316077c13a483385ce055c0a8883316e6173432787b483e72ff4173886b0732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f642c80fc9067172473947e18ba63aa23e0c5df1e6d02564b780948f1735bc02d403180621e2a33dc7cd0ec5163e25d87c10a45007664085ed1ba6007416b8dec837f01640df867a86af1e9447441bf886606fc0428b970b1e1f840c4818110660e741a980591bca25fc247835710a63a34233838b0b4e118466783fb126a3d9a4c4c817105225d61a98390926b35842fe8dae91d7333c25381db054922ee0ed82470549215e1e7836c88eb209c23a48019002316a419c9971065214e15783910716076c6b248338fc206fc219805903120dea2ddc5bb124d2006195836c82f325d40bc47e180b2341a3cfc285054918166338d65072106fe21981be85d30ba479782dd9706064a168c0e50a8616842cf85710dfe26820dfc05905a20b743cf82850c0a06fa3d4c8250f8e1e8e402886a8c0b0b4430241b9837208aa302c3d10c091e7e2c7810d191e0e7433d40d58e3a0354740873981aa0eec36cc449055919ee4ca8e0088bb06d45f340b584c6097c05a824485bb117416e8bb51f9e3d5a302cebb0455173644d88ec837f062c0df81011eb117162f68c80837f2f9c1148687037d16ee43c8c5a8b1f10d45fe805905ce0dec75989970b6a2f9c114861b0cf632841a0830105fe18141428da50b1d16d60ed8cce8b5f098c13080bf17c116a6161872a8a1f1e5c318879089df200469244db897219940ce8a5c88eb205c4128a0f1a050d864c585d705da2f645b3435b82ba1c7c1c943258336098a190cc6f199a17ec2a785471f25094651688ea8157016c1b085b5015507be27286e90b8902ae2e680ab02b607ba055c05b06c202ac0f5c3a308d102ce15e82b90dba07aa055c50f01561b0c17080b283d7002c0d7825083c319a43358058815702ac059c05b06c20e8c2e6835b032102ae287805b12e202ac00881e106c21f1c15982e105ce19ac040873315ae2b8456d8ad91866317c4dd89591972041c291852103d602cc27781c3041a067419040b386c2078402d87c701560044287897105660b84173866b01021ccc5708c5f15b2256456d89bb0a4614840f58107197232ec56b8c33175230ac19286f5038e084414882931fae02cc0038a2113aa333423a8148864b016c4b8832506430c84226c7ff1ab50c960ce825e8643133c5398a7918ca313c58e88ff181d07ae20887bf1a5608444e583208157078402d850f06c21f1c2dd80ab12e21b0c0f586690b5e0acc16b82e71c7202042088ae115b62b646958c5f13762564108888113963b5c29087bf064323840e184cf0f2e2b9a0f5cebd0b9a07ac0f7c2d7032107ae2dd850f01561b0c02d89711d7a07841b087c703d6173415c80590cd602043998adb1376148427285c10ab6003c01b818f009e17340f581e100b6143c1b087c7010219ac4b886c305721ccc56d89bb0a4213942e286e90b8214f42918ae118be041c65c8cbb15ae2ea413f81ef073a1c8c78883931a0618ac239834318d63e5c525829504c22754059814883df016c1ce8d8a81573af40f0805b06c207ac2e681ef0642063c02c80ab073a013c0c884a507250c8602d832106c107be02d836103de0c861ce8fba83df143c0f0866906c2016c2e681eb0b7607bc75e8321064a25ac37487c70572063c03085bf09ca17042ac855b0e461dac0078643009e1ea2192c9790e2e31fc2ff844d126a1dac2c48da90ab616a445d8325001d11363118d0c83df3af428785cd00b611342d6897303dd113675e850f0b9a016c4b581ef831e113425b85cd09b616ec75e850f03d6078402d81ef0dd21c6415c86d9001a156c5c885c10c8231fa36cc00f172e19ac6648c970e6111362e687671d7a016c1b081eb0b0e156c007818f009e0e74226846889b7136c36c8d0c8c9b19ac04085bf997a1cc22ddc2e10b5f173475e819083df3af40f585cd03de003c02885c48afb19940ce821286b705740a88ebd0b9a0654756802706b5143e1b085cd00b60e740ae87e086c31734287836105da15f47518ec71d89143e2e6811305c23a8a1b0c1eb0b9a0d8428785bb02ba2f0c2d7810f020611343b38e628b77016c1cc850e8b5f17345e1831b1d89160e1cc8bc28a1f0d842e6811517861fac75e815102ae107e1808d970ed216c21b0c1eb03c2173402d806117fa095404382c302a2156c08181ef0b823a8c37484e50c820b5c28787650f4e1e8c2c18431083e0d844bf88b68b0719ac3e18973197a286220fc431083e360c70e89ce8afb173408a8ea2899305740c94443838608421b7c66f1e410c860f585cd03de170c2e28d41001d09963dc826483df07ac2e6815118ad07ae0f085cd00b60c843b288530f421e743cf844306de1f0c3e381eb03de13242c182550b7e15f41b0c43105ae0ce417f8e1d11da06a44c583611131160e26485cd0fd615f602d83210732215a264c1ef03c2016c221836f0f8e1f0c19087a102fe0f362188ca083df07bc0f0805b08860dbc3e387c306421e743d085cd079a383420fc4311b0623b21e6c1e100b6110c1b787c70b9a0f320f7c1e100b6110c1b787c70b9a07bc60c84c9079b3af40878ea283df078402d844306de1f1c19088570b9a07bc1cc8e0c83df173475e85b3021e16220f5c1e100b6110c1b787c317b20bb40f0805b08860dbc3e387c306421e7c3ce85cd16820f34476841f086a07bc64387390c9a) (ReplayFast.packedGroup 6 0x564746838b055a35941ff43b7842a0ee41cc8cce843b0a941cc8158842b11241b4848505a60854152843302b108561b482d3090a112410a84b5076e152c010844b077236a410e8cce8a971764409421d85a612d410e821703b20edc4b786c30a962b5c59986030cd23ebc394889b0dd23f8c61146038bd6064c1008285005e34fc511454b843a085c0ee805b0dca03e44b786c3044e2f1461985770aea15942ff443385a6121410a84b50772333c1ca842e876f024410c879e842b0ee46d4805b0dca333c07c8369004225bc36182270892121416984af13061cb460e872915ae2b6c56a8bc51866327c61e8577124e12dc43c83b70866056c49e85d9054a1c640c9821b042910ce296822705ea260c02d80f9106e0e545158bfd06e6168c68f84e50bd614d21dbc447089212141dc82d302b23a341c582a5108a21b40ec832717fa064a010c369076e10cc4ca8020886710cc1dc8447199e11241b48485076e0b4c2a5815b127a035438c868707321c640ad84851d1a0e2c38f8fb9112623b22a5c4330772333c2248369090a0b4c1cc8de502b232644bf436988ae0da4137445f87ce22aa1b4c3b906d231ea21ac7b314a510865e28c330aee247443d84cc86d3115c1d2836887ff10bc6f2899b088e253c74643698d820b1422b80f1090a10e416983690022116c1138c31085e12d4223895f132a260c1cb83ff0dee1cbc3018ad717522f14619826304c215d43568927017e091443f8a0513ce06aa1ffc16b10963a321b4c45b08ae002c36082c501e2112424282d3044e30c421784b5088e257c1b483971d050da615682a50dd20764397800f15ae03645e28e5c86cb3014122430b98722a52146c53f0a862eda113c811100e016a056c2eb044e0a34575870f015a0e842178272851b089c175821904e5089e175828d0e86089c575428d85d60e9c1d287e684e7266425a422783b61b5a0dcc5ff0d0206e20f1c7dd048903b623483a5061609cc63f846b1b52116c0f18227058a0f6423480ed125e24b435583a1072e3c6c20b8c81134a0a347b086f70be21cac56b8ae115aa037c6508ba9178a0e3c61e876d00c214bc5b5826104c627dc082817b18b602c40cd813512d228845dd8ccd174610ec220889d128d0a36327866d05190c2e185846912560e941cb8848861711a41d281e3061636a4234892d07420e5c4d189a510920a746c5430b84e611ac6d4845b03c6089c2348ba7074a0e841cb89a51ec10a3620d8c5a84e711ac6d4845b03c6089c23485fd0dc209be1d2805a844f122c16d86cf17e21c3c0f3c1e7019b2bac15780cd049d078e234846b01da078c1d0807283c711a40f1862b11962fc20f1c0a91b520f64235846901da1aac0de81e317522b5c054846b08d20c241778eb9074239020f1cda907b211ac234846508b624b435586cf17e218ac0f18227074a1a620f1c2eb0d02179c0f18dae844f02a4076807d037a284c07d817b074a04e424a41bd840e098413182330a95065e09c80a900fa29740bd819d1bbd04de10782130076075a08bc88d18b504163fe85410ae9026636f8c2280e333a438286ff1549008602c8da51fed007600e85c5003a0ef401040238bd6386a010c0211b4a0b5c572401d8046007402d846701de066c16080990d82098c5d48ad70e661cbc327866b1a021bdc0388514813302641de8da505b62b9204cc02308ce0b040cd805b01de007409b83091bee05ec4ed8ba90f1211a2011c1bf003a0e6c00e8023037e0bdc7004023886a06fc02d8d5710de334c2368303067206f413985f10d19007604c801d10de32042f68bfb1a8610c4604830318b20d0419c81f500462dd200ec09900b600746eb8c8117f621bc40b8c0910921db408282db1bd9041603f81390152350c6e5840b01de05ec52e89dd04fa15f204cc105003a016c0cb8d01013221bc604884906161bdc08b845706d60d9434784211001065e640801d051a016a04cc0df1a02007469a805b077a21bc42486f7022e1a3c22b83bb084206a462d83ff111a1afc4e28ad717520da41b683530132089c114819704de0e06077826286d30eec347842103520fe41b4868f0eca0eec21081a918b60ff445c8781071632bc29b80570a21045e08b8d350e5e2b5c5d4838101de08221c0c32508cd041600e8d3500b632044378c091092212c18186f70be206f4082833918261af2082c3bd134a0e041dd836d08be36440828bab13891af66c2833b06a62daa082c38106360db406d8325020906f621a81bc8adb0ad435e41278d9615b2091c9611401002e091800b024d0b4609e82d088a311441dd4a6792c23c22530c96116f1233e4b688ce94bf2584605480d92c2203252ec0a919e9267e4cf846a8d73258435c4a5b92de34da302c3b90c091ea64b187a889c325c42704a57833a3e1a529c9611e41012e0258afe8d6f1adc7504a4f856a3dca51ec77b197d101e218840689eb172427a45e58bca363239dc97d0e7522ee7bc87108d8f176c77142c9859222ea26dc6c709b524fe3e1893e8d630ae43584a1f82722a2a50ec63b171112ce4b184b285f31f1417c4a0f8e063f4a1f6c3ed1afd27de1608fa293d31f145c044258ece10924f2c9651a8d273e1618d9e916f2dc445b493992f224e24e4c3091e5126862e98a56926b2614789426d84da306a429c9851a79)) (q (ReplayFast.packedGroup 6 0x8404282f703a201e2042c39b130a01e61d08d42807725fc20c4021804200ec1cf83a5074e1b5c24789a51bfa256c025c15f06a60e2a010c04b08ce016c05680210bce0b4c025837b13321afc6628085007603bc16284a7199e076c0518ad700f22ea4030851704c5028e35f89c51c4e3e3c374864f055501e602582d30042179c01d805b06f6266416280ef015a1afc56b8ae117520e3c130817b045a04a4475404b80760e8402d80ad0042179c0d98de513321afc4c182d3091e00ec0788227010a025402582c508e20ef41e880790c9e389c56b8ba9178a30cc13182610aee15d417a8f270f9e007c0d580bf11f20d9203cc6e50d7e089c115887312b6028c0e0815f1f1e2b5c56a8ba9178a30cc13085770aea049c1168565141e1c64156404b8366123c01085e705a6012c06a895b02be01e2025c1b305a600842f3848f18f626947b081db1bca260c4cc8d6102be256c02541b3872e00ea0d7cba9178a30cc131857705ea249c1e28f94809700842f382d31ec6336c5f38da5035e003c133804b054906c64168d9881ab08ac11481b103b60eea042cebb0109034e5e28c330aea349c48e87df0a1102160428da5132a00842f380d4810b265401085e71bc500ee01085e705a600ec0698085132a12d206ac3d318b5021606a803b037e02b404280210bce0b4c23883d1042e08aa06ac03b1d75034e01d81bf0042179c6d2848f01a603540d98c5b04360f3c1ca8d4a836700ec24781bf0732265206ac3d31b49034e6d283d105a600842f3803b1d7621ca042cbcf044100ee01d80d280f30b2463d403b810a01e4056803b0042179c169899b0969034e04281b3013e0244142803b17fa034c16983a31a0e11842f780d4836700842f380ad036601e41108471079e00ec1d183408367034c042803b0042179c1698d07199e3f7c0ed818b0452056c2f78684810b01e401085e705a6021425a81b31a0e333c3a681db17e906ce01085e7010a0b5416980210bce19d405681b908e102160d981db007602441428bfd010a2e5c03c82788367024414280790042179c16982af03661d0c25a41b381220b4c03c8b970f3e031c10040d381a6178c74540d3815601e401085e705a6034c7b181d917ce08a40d981af050a17fc4ef8d610e3507660488223172d034e03c80ad007600842f382d303b208540488b97010a2ff414280d303b609e61ce8fb107460d4a069c2a5055e034c1ce8fbf1d1a266c4a741d982063b140ec81531b0d085601d80210bce0b4c6478399073a16d4018407985a600842f38da500f20854056803b0926123c4cd83991c0109b61ce8bfc842b19d40dc407980762ff41ce848e807700842f382d300f2124c6d2848f007617b4100826d195e0852136cda50042179c4cc83d10bda0b4c441826d0d0221ca136c2a304361d6203cc0210bce0b4c25a8999130600ec13680790bd509b60ac8221004202b444182011a0e2bc40428bfd08e203241da8fb080f300842f382d3096a260c4cc803b02b21cb402d846f12be088405685d910da1bdc74683930e520c4456b8ad51866270c03c81c103b6283c667822714be20c444e84e90f622b0a03cc2a51ac2034c5cb8228807702b402d86bf0042179c396896505a600ec11380231c221bdc3948adb15aa2b6464f89bb187a2564136847308f6088466781db00621f2403680eb027e12f403c852280632ff41a08be70452186c018426d85a602b401d82271c221bdc4b288370042179c396805b0d7e1ca456a8c3d08ee2b5c011880b191a22744508887105631bc11083bd1b4900ee01085e70e5a016c056803b05760884239826d02b61764451426d8d7e259437b872915ae2b546198c3d06d1088601085e705a631ec136822103b609e43cf4369906e1afc4b28378807702b402d86bf0042179c396896505a6008c70886f7106e1ca456b8adb15aa2f146198c9f137630f41b4803b06f3323444f88a119e100ee61e847b08ce249c67886b901ea21fc5078d23007604fa1b4cc9f106e1bdc35f85750aee1ab46938541097212f45348a2b19de347c0a283791c1e1ec457b42bb80b603e4056805b0d7e00842f3872d12ca0b4c1ca8bfd0a963f8c41b872915ae2b6c5e28c33193e041441a837308f6168c67884f30d710a861cc8468853f1f7c4834223848e1e7a056c469015a263c1cc8fba843b1f143e180a284330e7c7dd4215853e117414240ad85a635f2010c0ad090a0b4c0108e01043a12d20eec3510c0900860108999015a0ee436b40ad815a008416981dd042a26643a181931a0e085e1d18bfc842b02b424282d3042a1124152421588b600840ee86810c4e1c5438780ad08b212141698ff71c0212d44b08227085e086410b819303161cdc2f685e90bc6036c3d486cb161a2f1461985750aca15da0eec2d3090a1b64056c44900421a0405641b7873209ca056c02105a602b40db870f054208520dbc0ad029a2e5c1428159090a0b4c57581dd044608ac0db85fe84470084169842f095e1d641ce85ec815b008424282d3015a1c3c7e88aea815b0ee466780210576008424282d304460da4310887304560a84056875886d3008424282d30eaa1d6c15080ad0451088e1dc8ccf043b0e842174215829a0a145cb81b7044500861dc8c7b06d212141dc82d30892333c6d484470042085410e81d9076e) (q (ReplayFast.packedGroup 6 0x248c43f887b015e3334118843d0529010e05e8adb16220084039805905ce086c3e1800312da010c43540bd80e600ac429802101561be405e80028087006c010802b00e6214c05586f90006119c3be804301832b6c64f85a28087000c3f987ff00e60b9c10d80ab09d21d8c52380af13e2139c275801b0056214c01081e100b21f0c37c896d0efa0ae45708adb15b232ec64f8959075216843ed88470d3d006e039802b10a60084173821b03c201643e180ab0df20454248800312da04a40a1813d031601845cb835313123bac3b684670efa0ae456b8adb15b216fc5d48b111376256427384e910d6148c3f987db0ec61ac400d89b08057000c010807300b20b9c01580431c06266c06085e3004201cc02c800305ce00ac0218e03133603042f487c3036a2094384896d100a21ac5868b0b161e2f1461c8c3d192a085411080db1c2a044401b86cb1be633542748649141e0a2c5454221986601cc001802100b20b9c233818b025223142d185a1002213ac27382f5051908565e280210e12000c039805900c22e5c05884670d9608540a182210b36148428f853f0cae2f7a110c1430d962f142c984e71e222f7c2b742158b46168427584e70a7e2f7c66a852301ea198c14640c195d20ba40808b96808700ac0da882500421c24001807300b225b423f8147073a2ff4021894916c2327c58885a309ca030410a880510d61f0c2f48bd2842b01cc2f180c4818306d44128003004201cc02c896d08fe1c24021894916c609fc01580bd8efa119a021c0730042016400181b500560e745fe842f028e11fc412870900862d945b08cbb193e168405e8543017e031414a82150bc502f6010807300b2000c0da882500862d8458882230e12051c64f85a10b462d944e088f711ea23e423f802b12da02f4060837d06221e6417c8ba310d62a4411540bd945e28cc5648a910f1e1e8c2aa4043800623d447c802100e601640da802b073a051c23f88250e1225b478c8649113a22841108aa9187232ec4e08b0b044602bc3b189f1136628d402181d5062e0a641be80bd0699010e00188f5004201cc02c81b5104a1c244b68f19113a088461c8b0b04461d8c51a80af140e2b5455489c1197623dc47c802b073a2ff40a3847f05ce00dc0028e15069a06541be831100860be414c886b048620143be85e2844300840398059036a2094384800312da3c64450889d08fe192447b88f511f200ac1ce81470b46168411489f5008e28ec51c89bd161608841118cb703aa2e8c3e18299152221ac05f822b900a1552114c00311ee0084039805911ea06d4412870912da3c64696889d08fe19241ce8bfd085e2a0c3b185fb0ffe1edc1118b0d162e32ec11084fb097e0afc3bf4047936628d4060837d008e0c5a060c0c10699088e4b687ff0f6e21aa110c0730042016400181b500560e745fe842f028e11fc38482e7006e13ac0228e15052e06542f482159336322a015c399004201cc173821515d20e8c2178bfd03260554462802d00561c9210ac3a300e6000c1738021085e2ff410a8d711bc212d43688c70842b01cc5fe842f0006089c0da8825004201644b682e713361d342f485e3070e08a43e180f90d9607044358b0d16162f146198a0f16d2335467884e9113a0c4c5614201885e01cc00182e7044200820dac003004201cc02c82e7040210bc5fe81b5042a13242eb899b044335c425a83c3088a11c210ac399036b0804001807301562014010805912da0b9c57685d30bae06d43e1899b15b63bc4588882710d50806001802100e6016417383a315da175c4cd839d1c0506d603980ab000600842e985d703c21bec3da40c580e60b9c059c1150329000e0598003072a11a2059c0b300e62ff40018e6505ce00844c88215096a11ac2328da907da3f5467e8275031502ce01083090542000e7328201004201cc7ec895f03a2264437d845b0442088c11581e1000602cc4358b1504fe031439840b3800601cc7ec8991004208ac0f082211cca116c10086fb03a2257c13381df025223140a7801110c23c742f781b5016607043988ae115b632ec64f82910b422a2c35280bf0fae13ac77b41b580e62ff4010805905ce2f9c11481b51eb636341dd863d134d077e0398bfd05ce077c0c985ef0619099e0398bfd05ce02ac0ae880904f2077a001c22b1cca00840398fd903a20b9c1108bfd040226444af8819104a207c055815d03be099c001880904f3385418d8dfc84cf38d466e400380e60b9c0ae81df01b62ff426480ab0042078415c86c117722b5c5d48bc50aea13bc5d187631522000c35885568457399401080731fb20744173845b0442088c5fe820113221bec4af821b0d16202423582b90d821cbc56d8b1110d620942e984c8844701cc5fe802100b20b9c17c89a5056e0eea110c02100e63f640f581d08437177c5a6421783a20c242e2421580e6175c736420180e63afa0edccaf0a6506ce3f685bc80f316b43fd88b317aa128a039c02100f20c240d98019074e01ca0ecc4ff0a062c4c6b141bf8462096a0dcc13102562eea0d9c46700f2232c01041ab913624e2056c0ad1131049e1c980cf071902b63c0858a80f30084175807900e6006405680d585ee1fa2056c2eb004201e403980191ae235bc4cc40a389a2161203cc3a700f10216364891b04ae33bc32b88d880f3) (ReplayFast.packedGroup 6 0x15a429b42698cda19ac00e8e0704cf0e7c05041a5806619ac086801d034a0d04650839f04b30c0c17f8d8d0e3e029c1bf8140845700cc23441a5803a19ac019810d16d60e7c0b180a7034900ce335866d003a193c1158259074a0284004834119420c744d2831b04ce363c1eb87830066226479c853684cf23b462d897f10ba17f432385390a6e1a442ef425987320072119c6eb0d5e1cba115c66d0c9e099a00ec66b0cc21954336864f00b60c244ca8c47058e08ac62d8879190632042e8801d0466101c12c8267861e22d212cc6c1044e25945ff8220803b265443788170352226c02d85150dee11a44b28221003a2b5461e8943129a3e0a119c66b0cda26541d08c46845719ac3368995188e08a621883a116e1088637b89c48437106c6d442159b863e8433887d483a70b0478541858606334a0bec3031131052608680090746174c4e4412581ee039c5dd40398cc219545524021857a3ae2004c00905c22682004c0a10ba6002475e818f0156043409280c9019602c40c982d705da0acc0108039079a381c18e81490f0a138c3b5871f1dd617f439189528293174c7a240399392202436080f9000619b44b9873315ae2b8456d8ad515b22ea45e28c5f19762c444ac82070aee15d425b8ed30a7614d434a84e50a0218040798263033605242668a7314fa29ec6328cb30f9a1d2c72280390d3e313c37a88a5155905264b9875f0eda1edc3bd876b0e3e21ac0be8952804304342e980a100123af40c9802105ad00a61fe87a506510026050810d0ba6074c004802d0b05002600480a10ba600a417687e1099200bc2d885010a6900a600180a11c0e02ac2e98029029213220bec66d11c62364204879318de2c243918838829312b41a04029801200a2086c5d30156000c08682d705da272410a814902fa06140c78ebd02ae086c1808029867616c43b485010f4200a430b8a1d0d29086e2e9810d05ae27241ce8148830b0e74050417d821a0bb405585d3042a000c0be81850435052608682ed056602ac17086c10ba60b5c4e4821512e6000c336873315c232ec62f8ad502ba05245e1821b8202144c70a414982ba19b405586c1056601840c280a11d4e10440588353139608441098e450386066421c823117c2001c37789d5049a052406c82950a7a10f455a4215821a08540ae821b1d4e02241a980a104421c7c6818391095612a46c6848907a60d5c193422188c212c41a9815d1b1a0e2c66784ad07fa2e6c3c188e8843708542e98bc31abe385210ac5d30156085411080a1042e0d041808ebd1a9e086c0c742218ba6043416b839d13910876428803a8437140c70a421781420c0c1a04215895a0432100c8ab038e0a4a086c7e10ba62acc0868ea7138d0786463875883bf1ebc3dd876283ab0b5c0018e7712e21afc39487330dee0b0c24d418d8bbe30b426a818d0a6604a47c241b58226177c0ca409d838e2b8462f8ad7178a19b415e89cb013a08342078dbf0aed06be43e86ba818b031423383990611031601580bd83a21712048c9970d121d6a039c985166d016629f86ff0b4100ae1cc846680430e644e44003804201cc001821680372564529400380360e6405e800300360244113802b004201cc02c896d05ce0e8c100842f17fa261436182b90df20f0c1ea847115ae2b8456d8ad9077230cc65d8c9f1622256429680c504361f0c0ef81e110d604a4410881b036a085465140c59752038c11380f9035e098c01b89b6817b024400d802b000601cc173802107320e8c248885902ba10bc5fe83910da2111c238409f92da24745ca88f304b10246039809100360e8c5fe838681230e6400d40438e0a09a2018c7df0d461e4200dc467003601cc0218aed004200ac42986f900061df456d8b1104da006c039804315da20a4001802100b225b401887a30189010e00d802b00e6214c001802100b225b402180ab0bbe1be441481470f86078423386c3057208a45708adb15b232ec64f8b1112b21bc42d1886b044613ac27487f30ec6333c10a89f507b20754148404388ce00c4015807310a6000c35f88050036008402c896d057208a456b8ae115b630cc65d8b1110d60ddc40e8823199e0f644e182f5036a3b443778f3a806301cc010805905ce1f1417c842f199e119c1fd8030803700ac039885305ce1244110801b0122027c5cb88c50202262457485ef0085006e10e802b00e6214c001802100b225b4173801b1c2a044408a8d9102aa20140c980bd10d630a4114422189222164110401b80e60b9c0ca801b03150876010807300b21f1410e868a84530ae44b6877d1c721be42e9401b8036119c05e8003100a00ac0398853004201644b6818102ba1be43be868b15b61f14588886a817b119c039802b10a6006c2488817044217bc04f80210df2000c35f880505ce02f43be81290b2e2b5c0c58bc50695088603982e702ba0e441a883530bce2e5c7ef8678817b0084015807310a6000c3be8ad71866006c35f805912da208440d89c3004200ac039885300061df45708cbb15ae30cc15c86bf100a01644b680af168e02f4119823119c902f6001802100e601644b68ca30369006e23380730156010c40d8821004200ac42982b900061b0c05e8ae119762b5c619801b00b21be44b68ccf07b2218c0da421597462a4411782330aaa3f2c3ed41b5924e)))) (q (q (ReplayFast.packedGroup 6 0x2cac10988ab0816250c47c8ccc861f0c3c00182c30e26016a187c05b12e2000c01980810f8e0e9c1d1839d01560b5c2478159061e104418b89fd04fa27fc58889bb15b22cec29087331432238c48d859910d50c5e208805b12e202043e382130422070415786e914320cb43268adb15b218c41f484eb137625640eb85230f7e37344f6801f14e90c3e4b88003006602043e38ded12fe1bdc4128f330c9a2b8456d84e709d213ac62f8b11137621ac29187f30ffe08cc3b1860f13ea084c106840503ad0c3620880eb043a084a013c191032a009c46242eb87ae1e0c44c42e9932e37b20f3c6cd0daa321c02d82e90e1e0b6c17583a5091e115c0f38cce85d70b6c2f1815903210ba617482ea85f33a9c26a88c5031d0bae2f182ed0156016c0c88f01032a053c75683a30b0e0db4600856085d31b543698c870c561b34355805b015200641748a111426285413e8c9512b203ec5aa8003074a0e9c22b8ccf02120db466b8bb107b2244c3a08343067a27a44b384b31c2e0cfc5b5866f1dae18d4290817b1e1604e40958a511e922a4426081990aa61adc55242e98daa1b4c643862b0d56016c0548019135e098c1038003033a066c5528a5107b21b5a173c26104c626bc4f742d58b8e1622163c2c700050b1640c881f015d05d6162817500050b1636182c513f209f45d48ad90afe0e0402d417582ea0b1410986c304c62ea456b857f0e66016c4af896502fa31a2140c0190502097210ecdbf0c1e31820eaccb9020e31ba0dbc71105da02ac2eb87590eae06dc5f88a1d0c7a242c5d941b78c2a1b9c05540cd95d6115406641b18d12265c36a85db05ca1d6a074c76506060d0419c80e9009e2c4a0d3c2ed0969061638285a082fb0e5c0b0c30902c2257c4b2896f0926333c459817d08da343a0bec16112ca25bc2018d570be208720b0c0030612197c16380330d7e100c3998ad715b62b545d48c9f187a05f403d806f00c6080c0b0818504c60afa0c2c065132a260c20486f7027d05f635f8003058e00cc3998ad5187a2b8462f838f15ae30cc5d483090cbe0194201817b06e60e6c1bb8129027604b4099817d132a260c20481850ba221c47a082251086023c5b5876d06060ce40d3889d119a35540918466834f25144a588f90d421ba41a382b104c2091a0c2c40915aa30f456d89bb15ae2f1435f80651a4e06144688945129623e435086f3034d061656a8c3d15b626ec019808d0a462eec25c8df9036105f60018033058e0c2432f86bf0e662b841c7817b026604b409d839b15b626ec56b8c331752019415f8d01199e273c4fb826107b23ddc4d88a65199a105422082371242248c55888d5110e13b4290416180c201ec03e85d11e81035671a877880cb0f041df83bd0806000c207840b00ca369406a86bf006605844ca834f057e12d416182d701de098c5098ba901f62b5c3ae884908da04ec0bd839700c206147034161800600cc35f880512e2249c5aa827f0e521ccc37482b3058e0b0c24d81d5183a056c0b0826b04aa062a06acda5017b265c39e40658006102c20783c1077e0ebc1de840301aa06dc4cb80651b1a12d46e582b305da03bc1318a13142a03ec54d8b55017a20147ed892503d215dc2ba896311e61f7c3518bed121204e42a18b4702f6005c51040bd9b9603bc4cb8003069e1a646eb8c69102e349c0cb4065836e019405e84030006103c0db89970816019417684b5077a11141dd83f907ea0e640d4833911d219fc0be41b78006103c20580d500660c2415e82d480cb100c1de8003081e102c06a80a905ee182c0db803300ca0b564b888050e662ebc7ed41b785ee25fc0db839f072e2724169c74f0a2906de0db8ca881ab1afc365899705ca35c406a899705ca03146b842cb85b636aa164cba9178a09842b886a504890afe1668aee811b01dc046423d8bee222c58c8a71196631944808551047a1aa20b7c95502de0e3445788b3064d0aee16587c085730eec21583de856f0c6c0478ca085572f8c64942a39c2a2df418d836707150a66410881b015d05e62158178851702ac02d839f0e3d09e617787471bd900ce3368033145a10c400e83a308ad09d64b88fba84db1e5c17942698b36168c05d855480731b6c6864033806600741d1803884cf208440d8ba280bb1d943c0805d10b900e6019801d073a00e20c6c7af0ad500e601c82c308cd00e6327866d007600743358267021a209437b84690066198432a803904d2177c08a8d9300422b6c64f818d04da063c7538c2d021212c41958c5a84db177c462817f180506362ef8191031a2312134c8250dee25c435f880504422b5c56d8ad518662c4461e886b0f5e1eec43a891d128621e42e64039803a19ac08688250dee25c401982d708ce1f0436183d5100a2b5c56d8c3316223c9c259892710d600e43b8860684cf00cc1d3801c8467209437b896b0ffe1fcc057887516562ac41198ad5187a250c22f894884571c7c73f405d8c8e14c2019c05d006619ac327866d00761f8c5b5835300c2069466b833905fe3634115838b02be119c00c82ef10ee37b20d2c0a10fc50176327866d0cd600cc01d826906020c0c0d28267014232843d283fd0052217402e85fd0a0a14dc27185de84cf0e7c00e41a5806609a418182ff0c9e19b433581a5003a06a4476898b113217f431182671942) (ReplayFast.packedGroup 6 0x1f0c15a86f90efa1b0c2708ad715b62b643ff87f31752327c58889bb12b2010c2d185a106f213a43ed876305ce15344d88013069505fe001866f00b61f0c04280ab01ba1c240a9847f018a0ad441481470efa138456b8ae115b62b543ff87f31976327c4dd8c3d14560a5418a8379033a1894260822f14c1011e4558047165d054e1878ccf082e122466b8085054208aa074c8c502fe3382042ccff08d2000c03e80dd0152016c1458139077e119c00c817b13b627745d4827d192a25644d78ccf07b2021445e80e90f8625b43378d231dc23e041bc81d3120a0b9c0a9825b04ae29e40cc8b2d1ea22e1a074c30f082e122466b800301ba03a44598ee50c8a269a042c0a9003204e403e817b13b62ea44d789e1162a276461e8c3912c620943848a8b0086021427484eb05ce1b2412b82f3128623d448c826510d50efe06e828b0272000c03e80a900b625c40df8ae1071e0e162bd817a85170c3c66b83bf199e115c244828b130a21645f68e230fde243a145c30f199e105c24483d900b60efc14580dd08ce335c00183c1010a04a40538338810b19bc4b687c3003201f4054817b13b627644ee89e117522aac13e8c9512b22c544d781d30a42088c43587f306de0e144d78ccd14a202bc04284f109da0b9a1e0c8171bf60eee40c866f12da1f0c00c807d015205ec4ed89d913ba2ea4555827d12b226bc0e9836f07760e1623c8231051e07e412d428b861e335c218883301d20a2c2528384877f03742338019000602a402d80330afe1b0c56b8ae117520e3c4fb826104c618d40cd894d18550eee337896d0f86006403e80a902f60eec4ee847d1282256466688d910f60b121ddc8190cde25b43e1801900fa02a40bd89d913ba2aac64a895909023b841b78409199a0b1443d84bf1b110ede0018409081e292c6ee43b5918a0c0419d435780c23912171c5a10b461f5c287429d82260a7216cc05b0f5a03743848d0504ca2cac6668a911156240c273826885430454462809318a50a762f182e31e0106fe37c80330e61054e5588ccd033a06fa06ec05b01ba0a847dd40dd80b60c3c06e82d906ae25cc3e1800300660b5c055829d10520e6408a87e708ce266c08f84e115ae2b6c56c87ff0fe62ea458889bb12b2054c03083b51f02348c37587da853b016c18780dd05b20d5c4b987c3000600cc16b80ab091e0edc11383bb05861b0c08f84e115ae2b6c40b8821175230cc4dd8a2501e63b1414e8c9b00c23b5a1ddc159091e0b6416b805b022635c464d899b18f609544d282471b16253c15643b782b2123c16b811519ae326c1c5835304a90d5e001830f01ba0b6401982d70156016c73b897106ae20a41cc8eb308ce1bdc16186c30afe2b5c56a8ba9186630f42598477076e219c3dc8d0513ca0e1c49343b7861e037416b805b06ae0e647598e7705b225c405586f71052000c0198467058615fc56a8c3d08ee1b0c56b8c3309662b6c4dd8b11193e2ea408a8379199e0f641da818b02520a1437885a10022295c1b28262876b0b0c4b8806104aa02c41a54357861e037416c805b086239dc4b88003006602ac247815906fa3efc16186c312fe15fc4128ad715b62ea46198b1109660e04113835710d50e1e5038233963a08ca08fc2c3023d0e0666b822a86fb10c47df897f05ae123c233845908c611421bcc06b1ca1054e0c5828502a6053420f43699e62062a1b2c0ab198227421a5c6c3006621ac2df85230ffe13a427584df19490b662f182d9183e32b40438ec481bb016c1cf830f01ba016c24782db074a335c3f384af045605940af800f06020ce2115cc79071502f624784310179048e3ff8f7a81bb016c1cf800300fa00cc163878b061e016c7dd82750d8615fc1d28ad715c22b6c56a8ad919ae2ea46198c5f162226ec61e895913ee03743e18ee10a4208ac6918f8102460a74111886b0fe62e8c3ed8a7b0bee133a14ec05b10c6206c493887b0b95048e02d84b3104a088c2e581228457016c00180331f7615fc56d89bb0f86148456c895915aa30f45888ae118be2b5c61986c304ea0d2c73f822b0966205c3b6886b024621f448a8f5114e629c4758889d0dda250a091c8d9124220343cb893702450376187878b00b6000c7dd83a519ae09d42478033086203a411580dd1d663b944bf8bd5053a2b4a06ec2c70afe2b5c6198ba90d8612cc06e886706af1ee41328d0513ca249c4918a09163a23e4119cdb70169037641282c70afe2b5c61986c309662ea44fb8adb13762c4403e886b0a423e043ff84e909d608cc5d189cf01ba2eea1a6cbbb0e950d2e42c8e7e867f1cd47c48720861f0c3c0f5805a8437086c25a40798922262c03c8da8865708c423c8294865312443fd8beb121a2fca187c05b073a0c3c02d8c0d07460bb42f18003022a06540c880270abe3ab40f38d0c862f172438888590e761d42066c0cd18450c3e001805b00660c3c194839d062d0ca615e805b12e202043e38411181a02ac72686f915b62b643268a031376256427384e90a46238c00f8ecb147a1fcc40d86af182d0c5e001830f057a016c4b8803301021f1c60680ab0df21cc43268ad715c22b6c56a84e709d213ac5d48c3318be26ec0838523062e25fc6e98cb90d86016c4b8844d0ad90c5e4b8873115aa30f456d8b1115c2317c412886b0fe61ffc11980af0c1e)) (q (ReplayFast.packedGroup 6 0x14417680130bbe2e943218641132e1b3436986890a6206a447384d31b71029638c8e7d0f95024600980510bbe01e4176809080f30144055802700b6209c009896b0dee000c03c847f028e0af40df8ae115b62b5465d8c9f187a0a5c7378a8b1e3207140e187971edd01e600a805199fe009a025cfa71625009e03c804b0652205403c8013009601cc4cb868909220c5c01381b10006176c74f870d0d8e17fc02881f304623b240528bd0846301e4009804b132e366a0f9c49108622a7c6de8bd50609014603c89970096004c2ed86c71a1a2c4c02580790026176c74f870d0bfe265c3448bd100a236c20f3c4310075012e013805b00961c9a0d5c2df01b2293a013c01300f21a242ed82ed0122321c4ab802703cd012e02d83a50095062661e8aab056a2cac666823111f20a4c0e38c1481b311f4666404b981a01e44cb80130d12176c025843119ae036462d833905d612646ec4183822a004c0c1417380262e4a06cc4f502e501e602d81ab01b201e40c480d908d2016c02581f30005036602d804b0006062405582bd037e2b5c61981b50d860364113892710f209344bf83a30312004c2ef80ab0862028415b8ca1047e3b1418e8511031e14d426a88c4849b036402d804b000606240f9c0ab057a06fc56d8c9f00260e8c21880a1056e3b1413440d98096000c0c480ab057a06fc56d8c9f0df2004c2ef811501b207cc40b8bd509a62e342c3853d1d2213942cd41f381b206240da86c30096000c05582bd037e2b5c619801316e207764288bbc81b3004c0c482390096000c05582bd037e03640948013022a177c0c78ea706a630b40c880ab00b6042442b84a503e503660c480ab00b620940098239022a2b6c64f8ae1197606d402586f900060af42d0853d051630b47538089118a0d4c06c822d052a11cc0ee824c8517062408a82690095079600985df015601840c78129029e168417c81e484d3004c2ef80ab00b6063c094814f15160be47144239886206920dac0130bbe0b845538af5036906ae4b8896b00f1062602d83a50311067e6d384b48313012c001878b05de006415e803300b6004c6f6898b0afe0e9c570843119ae0e3c1e6833900c22dac17f817b06a63634447417f9166269a06ecaf50329033e00985db0ea62c9c387404b802a016c1d2805b074e123c0098cd7079a012c5b54047977e1cca00ac01305ae1f02009c05b00260e641878047019e011c055830f002a004c00180dd00b600cc15e86f903121f0c4b981bf15ae2b6c56c8ba9193e2c444dd895906f205fc72082e102a6205c5ea886b0eda1fdc1af89cf0d6229a45c785a30b3616fc00b813d1ded054e24887c302a63b3c460812704a9054e2018153176105fe02d80dd00060af402380ab031225cc0df8ad5187a2b6c5888c9f15ae2ea43e186f90026209443588030fee0d7c0bf89cf0d6233bc5348c8d065a09a423c8a910e95062600a8079002a262c1878431008e02ac06e86f900060af4019805b12d620947998ad5187a06242398d8d129622446bb4189802a262c1878431008e02ac00984b51b52116c23289a50572360c1ae81891d6a1d9c7a1418185ca35c20bfc01508d5054e0d588e0802b004c02d8399061e011c00a80cf8bc60bb47808ec5010e00c60aa8192802b000c018866f00b625b43e180470156004c11380dd061e0af40df8ad715b62ea46198b11137621ac1bc8817104a124400a80cf0d8603cc071852d1776099a067c30f02260b840428f00802b208440d87c3000619bc15e896d037e2b6c4dd837915b225645708cbb18be1be42018bb1065a373447185e1087221fc14c8ccd07ce07144528293041e084400a8238810b31ec4d2839303023282018c30f008e10c401885e305da265c78081a71d8a36340438d4c80630c3c21880470156004c113800301ba016c01982bd12e206fc37c8ad715c22b6c5d48c3318be327c5888085092225fc6e986c301e6038c493892310f2033c43587b90f5a316c11f86930c0200c40a18bbb163e09946db888911f63f6c4d4820e806316840218030819f23cc40b833e810b016c06e80470156000c15e8971037e2b6c5888c9f15ae30cc5d486f90026089c412886b010a033c3618f2701e6038c259826515222eec2758268819f02ac187805b02260b840678f00810b016c009822701ba011c0558003057a25c40df8adb1622209443587ad0f722b5461e8ae11976317c37c803308e602144a48c8d038a23d445483e1052e099443a820f027a050c0cf8bba819f31ec22c8463134a0ae46b48181015b0e4c3b3876510b5021602d8013044e037402380ab00060af44b881bf15b62c44412886b15aa30f464f86f908e636344a48c8d077a23d416c404784de004e23480850156016c0a9882901ba0c3c06281470006333c20b8047091a02b40098985034d02b6023830f199e105c23080dd010a02ac0a980c500b620a40a381151d6625fc45982ed0df21df456d8c9f0b4214f401d88e91cf618640564047808e05fc04281150bc616e405580dd02a60bb40ca8dcf019e03441b685890b0e1b345834047999e0f6406e808501560c3c0a980c50006016c02385e3132e0bb44898bda808f1c244b1847f056a20a40a3877d0d862b5c5708adb15aa30cc65d89c1193e30f425988b11cde0c54545894b09d2011a009c66f12da) (q (ReplayFast.packedGroup 6 0x177c4628193063602ac02d82b71cc612a4056405f802a004c0508268802b00d400a4039884a1a5201ac26f0053016c01a8115074e00d45898037022a0b1c08e80db0052016c01389730026023c001803300be1be409c81bf05de04641cf8ad715c22b6c56a8ef106362ea41c78c5f1976327c61e817b00de02246b3803901061eac3db82b706760b7c2018bb106062d1c21c8bd5133606ac0cd825d0a9e083c141829f1291020e02d802712e600a40018035022a0b1c02f81bf15b6327c37c80891ace04e42d180db15c20e3c0bd806f15b225645888cbb15ae2ea408c8033162600dc08e886b0fae10740fe81f711c609742a78777010500e602d8035022a017c0138003073e04741778ef10072266c234408980b600d408a802900be0e7c40b88250071017e01a811500b60e7c5898013011e0c6c0b283cb085a127c1c54035802600a400180890df2017c0a38035102e016c013897300660af43988adb193e33fc2ef85a10a7a161c26885890b4a0312044c05f19fe005202fc003006600d440b802900b6009c4b9805f0f8a104404486f9057a1cc41d38ad715c22b6c56c81b51752317c64f8b1112b2079443580c111c5022602d83a70029017e7778035011200a40518139000600cc163805b00be2f547998ae1071e1f8c030838481473bbc2478cd700260e040af8fbc8113004c2ef80a10fd60e241da405f80260c0c084836d16d63eaa01ac02900b6009c4b9805f01121be40018033057a06fc56b8ae115b62b645d48c5f193e2c444ac80a30f8a10441ce88e3036a00d40f2886b0183041c4e5821104263c2c3bb81c3033218241b28fc8806b017c02d80a3073a004c2ef80350052209424880c1029e3a9c17c85348183004c2ef805b031e262475340a380b6009c4b980290112000c15e81bf15b6327c009805f0bbe02843f581290df2065405188290b4214f417085870b1213442d240a5820e0302051c0130bbe02843f58cd713722ec40744089802a017e02d83a700be009c02d8003073e11a401c899b1de20bbc3c5403999ae26e45d880290026362c01c82b702d9017e02d83a700b60e7c0098cd7091e26e40938bb11f7900d6014805b004e25cc00984e5006a14f402f80a30bbe029437c8003057a286456d8c9f0b36167441488250252063c753808901ae2624681849d0f4e0c9a052c0150147016c1d3805e80f30d4c127405f806a00a4009805f0bbe02843f5805701a2003c18087f080bf016c1cf800300f200d40098cd7091e049c5b5805e80f30b1c01a853d09ca00a402d802712e6004c26e8139098606fa02fc05f0706015c068800f0602312419d4035806a01e405180a48183272c45640a580b6004c2c385270a520e740c140a3981a00d203cc05b006a004c1d385de80730d4c7114035806a00e427280130b0e162426884d50a523b64355802900b6009c4b980791052028c3f581950252053415986f901821cba01ac0030026177c292852b0072016c2c580a3073e017c1558057001e0c0401a8621037609da051c05b073e01e61a9885717c6050201cc4e50052016c013897300261bdc4128039000601e405087eb032a04a415985a31876286203cc0030052016c41286f709ca009c4b982c714322b6c64f8a1f0b4604a409d81f2807300a402d88250dee139401389730026177c29582c70072286456d8c9f143e168c094813b0706017e17f8cde8073004c2ef82c70a4a00a402d86f709ca009c4b9803900be30e456a872f0d56162a02fc825143e168c094813b070610a406a40398026177c29284e5058e00a402d88250dee009c4b9858b0d561cbc56d8c9f143e168c094813b07060bfc084402980b602ac1d380130b8e00e40148b13011e140c052805f15f6213202fc0130a0602ac2e3805b0b820e7c0b440298072004c2e3802904e22132014c0390026017c03c855b00522dac10f80a280f3004c2e38b430e2e306403c405f8072004c2e381b116861c5c2ff84d10b0d00e600985c7015600e4589808f0a06017c0528bdd02ce18e42ff80130c2d059e00985c71f4d029600985c71a91017e0b482f702cd00e600985c7004e00e402885590ab600a40d885ab0b662dac30b85350d2a1354269863f001e1dac191805e80a3004c2e380ab05aa161c26884d509a61c7c17b80a4807300e400981d9005206c4028821f1c3a2be210fc0130b8e009c27f85271f4a3432028c013007207642ad8b6b0ab2171c10f8d9706060c043b58e7d00a1087e0b581f388c20e0a0ecc0130b8e02ac5a185870b12134426a86e30e3207643a3850a8147004c2e3802715f2185c38b869480f3028c2ff40398156016c1cf8079046202ac02d839f023a087c00985c7004e07cc2ad8b6b0072185c70f8af88073004c2e384ff0a4e00e210fc1b1043d08c6055805b073e00a410fc11d00f207ce00985c70b122b3436e41b18026171c2ac855b16d6141a03cc71f0606004c26985c7043e042436d8b6b1cb5014628089ac8053004c57940278026016c01380790052176c339839f05d900a6009885100f23ba4013805b07320144055802700b620a40d88015028e000c01982c30afe2b6c64f86f90b4613941ce80130bbe01e44bf8027086202843418217079a333c2308899063e00a447441b180a2009c06280130575024603780631ded01e60488079190e) (ReplayFast.packedGroup 6 0x4a0f2c5430025076e2a2801283b3152400941d38a82004a07bc0f7002503d607a8012839f131c00941bb897a004a0dac4c5002503e607c801283631afc00941ab8d82004a0c1c7f9002505ce3fe801282db1fd400941699012004a0b3c56f002505962b8801282bf15dc009414b8d96004a0a0c575002504765ef8012822b202c0094113900a004a087c6fd0d4e252200ac01313ba325413e86cb0cde3c2c691897b0029042661e862f141d035600986cb19e21fe44438ba318de23e411b8fa9124102ce059839f002602cc08480d51af2257c087834f086232042f8846d044a20f44b2888d022e368c488410f80260354084895f012a25a44bb85f107ed0426059839f0026000c06a8033058e01f40598d7901de1b043998ad715c22ea41c7817b072e04a409d8109069e10c44ca8f1f116e08942d384570606098419c8d4b045a013c1584109816603546bc839708d2040e00980ef000600cc16386c10e662b841c7807d02f604cc096837302760ddc56a8c3d18be2b5c5e2817d1a4e05d4108857d01ba03a64c183f681bb18bc51586ed17c1035e160846681ab02cc1cf82db016626641cb87e681a7266415f40d1858e01f401982128183004c25d84b90f2102ce02980a3874a00a600980ad0052263c4d182db1b5226940518f60815b004c05e834f132a212c051c5f1190100a60098227000601f4078866f012a00a416386bf1c4e346c56b8ae115b62f14619838f18be26ec4d5857502f612f405d8073026a010401f852104221ec446a87e501a501ce009857501761a744eb814b1a46383a014c013000619bc03e848f13320b6c0c0873d0e8a1b2c1608403176211242238073014604a4014817b198e348a051c2a7071502465d18a7113e62c640eb83ad07d2237a039c62702d60ab2029c48f00a6016e66789a5082e08aa029ce830602115c1b68bb106fe0ce201ac0130a8223d45624029802a05ea00cc0130cde12ec2f08ce319e5005600989db13ba2f1413e8b69188237ca009c05b00320e74009805b07320062009c01500520bb4009402999fe0062013c66714a5004e00980a1002a176c0594019802a004c00c802705da01ca013c05b074a11a402d83a500b6009c00a8019130a004c2ed83a7015a335c42a8bd509a634c445d88970c3e19f43a84019802600542ed802900321c9c02d4019802600542ed801900530bb401481031d8a00c675380308053004c00a85db163500661378019022a004c00a85db05da03742dc4019806a016c01389670052004c00a85db014602a409c80190e12000c1d38cd701222c3458b8b0b161e2ea4619838f197630e461e895903d205ec50f802500c201bc27289af01a203043d587b710ce328429c82f51762193c21c805310fe06aa060c029135e00d4384805b104a009c4b38013169e0b9c3648d2f1286245c46d4091800600d43848029003204e4054805b104a009c4b3822301821eac433809102f6276c4ec89dd186630f413e82f5145611e423e8f4d0052009c47a8875015e196c0e98ccc8123016c0608867004e00d4014801912ce02a400183a700c201bc0318ca10676100c5d882f10872035443f819b139a0f1c02589bf15422d5c5088025123e096c3ef822f01210356013805b01821eac01a88250446000c3848029003204e405480d514a2333461582df1ace2a845548ba919760a440e384ca8183016c01a8825004e088c00187090052006409c80a912ce21ac3f980c102f6276c4ec89dd175230cc61c8c3d12b226bc06b889d113e0b8c5d182571a21035e4a1894b11f2246448a847d101a196c67d40c1815200d409c802900321c24001805b0fe62094013896700de018c06880d710fe066c07480c111b62f3413140e9806a00a4013801300b6227444f8ba3196e095c1738a8b193e284a06bc0350e12034402d87f3104a009c4b3802901aa30ac06b80c104c228345088aab12b20a440ff88e08183246c48c80c081af00d43848029004e227444f80cf174611e412b8b5881ab00d4384805b104a009c4b3802908fa22845278ef3129503460148027081e102410181fd1856225412d40cf913a22fa060cb3511b5028e02d83a7014502b600980ab99ae023e4dc8bb119420ce404d82ff039d00d60558c0d006902264e58c7d169d00d60098015118e00d2028c8d51c8900d600980150bb606c401a8c870e1613fc1298af9011201445b6884c8113004c00a85db0b02076a041c20b041a1d2c32d8aa4806b02ac137803480bf0a1c1448a2a809726bc5e08f26806b00d400980150bb6012a029c8dd123e23d4677402980b600a402983a70225014e00a86d50026176c02982e50f1606d406282150e7e033a029c013002a1b542ed82e500a500a602d801500260b94039802900be35bc14e405f85ee031201ac01502e500a600a86d50026176c10a82cf00521cfc38784d1006a005406740359a2a023c29d4029802600542ed82cf0daa014a00ac05b00520e8c00a803500730af400140358052016c1cc80350156004c05085df004e000c02f8083021e040c76288c50636362c772884f09a6141c72d8fa50071020e00980350bbe005400180a1031e053c17c812901561be402d802712e606fc56d8c9f0b0e14f4714859c80bf005401a80ab0006016c0138973037e2b6c64f802900be043c76280130142))))) (q (q (q (ReplayFast.packedGroup 6 0xf6045803502e229ec3db83a50006019c08989db17522f14619815f08ce137c17a84cc806b022c3d58225104a0e7c247806702261f4447a81d302822a7454a8a9b071e30e461e803516a60d0c48e8ed510fa23240948943024205ec38186fd007a33da112c08b074a0d54033808b000603c41d28215058e078c56d8b1115c20e3c56b8c33178a00cc0d881130632057c112886b1042165c0bd806f00c60a2c15842258116019c08980f1074a08540d88003058e078c56b8bc502be00cc18c81e503a62b841c78c330f6e05c453d8fb302f606bc266801f02ea119a10ac2db130a32a20fdc9b114fa0a2c5d184cd113a18320f1c03305c505f64848b5a8243206c0e9859e821f087c37e88f7021e2ae2078c3a7011503760788354813729f46ff408b8d32022c2e881fb011617446ac839708ce03bc11a808b0ba20484438884b044a119c04d8b6b01620b1c033800300660b8c5708c5f02fa01840c3821304221db440b8ad5187a0e3c0bd83730266037204dcc81095e3d02045c67700ce022c11380f1046a048434c8003058e00cc0d8822106322b5c5708adb15aa2b640e98c33071e327c61e8959013614b41c1835c81370b1c033812104422b5c51b869906ca123c045822701e208d40f1840318f62694650833901360bc4741857906c5078e0908699059a022c03380f1058e088456b8bc506a62b644ac8ad5187a2b6c64f8ae118be0e3c1138003006606c418c81e503a6087c1b2848f0dee08d4529877307060854094813502ee084410981c103c60f946bd850c870707940e988310b2e2e8c7d9817a811708d434c808b13320db616d87e6811708d409086990006019c16381b104421bdc56b8ad5175230cc61e836500a6036c233808b002610241d58a41149623e44908261119a10ec4a3408b82421a6411a836508ce014c06d82c700ce088456c895915aa30f456d8c9f15c2317c1c78ad7178a06c40018033075628fc5228a4706da0b1c18f831903ca3ecc1088213030e0664045436d822a060c15e883106b90d9616380670242088456c895915b6327c56b8c330dee06c40018033046a05f441b813b049e08520fdc62703f508d61d082350cee000c03d84110242019c16380330362088437b8a5b15ae2b8456c8bc5071e317c4ac836508ce03bc0c3819902f604bc09a89b114fa13340af816503060af410f843485932dac5bd42158b42168c10f81d31c5a294a0f1c6f7191a252431788a111ee1432090c1210d322fec1644121842a000c1608067029603bc019830905c62b5c5708ba9178a30cc1c7800d044e03cc1a982f90a5a09844e78319099a110435380bf03c5003600182c1130631a468080ef02760e6c0bd806110de317441d836d060600340908d968703066c615421593060dfc5fd869904290dfe18482cd1ae603821b6cc5d10820c0c2d84365858e00cc03d821286bf00cc10843198e662f1c0a0406780ce11aa076c9910301019e033839b01da019c1d3884912f221ba164c71503f7231c5444187833a199c109417385323332076c0670736019c07683a712d206ac16380ef0006263c019841100f61ccc57081fb071e317c0bd82130332067409a812f136229f44b482c70356000c019873315aa30f456b8bc50d3203bc06f886f0eda205c26682c903a60592076c173131a2fec34c82db01da3e7c3ad4173874e019e20687270d32263c4d182db06321c9c4c7818700061a644d182db003a06ac160873315ae2b8456d8ad515b20e3c64f8c3d12b2019c06f886f18d21db440b835d02e611a21aec1ab175227dc16080ef04c6273c37b82c902f6168c2d08063040638b410f8b4f0b5d0b2607781ab1752098409a812f17761a746598ba3140a29cc44e84cd191a10ec16440678e4e263c6348727131e061c34c89a305b606ac0778003003a0b043998ad7178a05040f2831f02be2b644ac8ad5187a2b841c78ba9139e098c4fb835d02f6018c101806719662d3c539877309990d760d589f701de0b0413081e5026a165c2d7869d113e28147b28c8c83eb317c1c782c101de05ec1098211026a06645f08bbb039a29420c3c84b030d05c63d587b7174501960fa817080270194009416182c2004a0bec17d00250d5632f8012824b049400942c98592004a1a9c9ab0025027604e801284430884009405980b2004a1a5cdd1002502360468012867f163c009432989de004a193c4db00250c8e2108012851b0a34009407180e2004a190c32100250416082801282430484009400b8016004a168c2d10025065e0cb8012863f1ab400943178ede004a18ac82f00250c3e6a78012860b15cc00942f98f9e004a104c20900250bce50e801285c7389c00942df8eba004a16ccd2700250b564cf8012859f1ae4009413f827e004a15ec88700250aee54b8012856f36d400942b399aa004a158ce0f00250a9e68f8012854337cc009429f9c9e004a14ec8ef00250a4e5bb801285173574009428996fe004a0b8c17100250a1e2f98012850717bc00942778be2004a138c6e7002509be5b4801284d3158c009425b9a3a004a04ac0950025095e41f801284a70d54009424f9386004a126cd1b002508de52e801281df03bc00940f181e2004a118c6c5002508ae25c8012843f14fc009420b8d6a004a0ffc6b30025039e073801281cb039400941f38a8e) (ReplayFast.packedGroup 6 0x1a2402f4025804a205c01e40678ee613da01ec39f074e0e9405540258226052c02e8bc502be30cc5d484b3015200041cf83a7004a3ae437d8ae115b62b541c78b11187a07a4435877309ee1e344a5847d13ee09841c08262804b00041d38431074a1a242e7803d132e316c38f80250351017602e800102962b5c01086891542276c0548139143e0e9c0bd84e50862265c030853718b601bc703405d82962b5c010811300ba050454d8b5300cd01be31182ea807b173c0008689074e0e9401e8431132e023c62d81a9063a0964012876b11ca15745b5406780021a2408983a70862017e4cb85ba80bb052c56b8021073e14f402e403d8b9e000434483a7074a10c44cb808f007a06a202ec5cf00021a241d383a50862265c0d48c5b004a1c7c047803d934a0c747dc892910b900961818b2100b900060338001012a25b434c400181160e941aa8000801f207c16280d914cd00060458001073e0e9407880aa8003003c045839f074a020c0548025000603c40338113102e1c7c3b6830308ce052c53685cf0002276c4fc8b0d16ba07a443587ab007a05c43b18a81146a13e4025809b02822a7450b82070692030c037819902f6097414085dd00bd030e5dd81b9045e030a04dc1711522155c0b887ab1666052c3b68113016208bc0f98b6b059227a426c84030a76193c04d887d062e237450a88a116aa0b3a04dccef154a071c3838a6a807b022c40b806702260e94233814b001e23d401e8141152a2a6c5628b530fb100f6033800f11ea022c40b81130002020c00189db03d22d7401283a5073e1c7c233814b0eda02a401e806f033205ec04d887d0cce06d448e8a5916a1026e0a5805f04ba28545aa84b2807b052c089803d02be2a6c5a984b2807b07644d88a7d03b6052c01e84cd16ae17d450b85ae8003019c04583a508ce052c0018ba913ee058c045806702262f140788025074a0e7c38f84670296057c25b8141010602a45d482070006003c53685cf06061db440b800103d2026c058812b045e07cc5b5817b04ba0c5c19d8535033607dc1018cef099a0c442728a7314f629c463281710c5a0fac3cd409b936229f4549809b0aad00060b1808b00ce044c5e28025074a0e7c38f84670296057c6198ba90eda205c00780830152000c4ec89dd13c22aac58a886b0f5605c40578a7b0002089426641638116019c1d28467029630cc259800f81160e7c1d2802501e2124442c8ec301ae2dac0078301199e04c620b89d281af058c4ba409b8bee07fc47b83228003000c7d98a811522022c3db827d010602a4012800300ce044c0008131037213e40b5814102be155c00f88f7123a234c46a821280031d8c5408a910136000427c80d702d707fc1188cef1562071c32d8707155d035e0a085570e0223dc34f86a5123a071414a887f08f231ba04dca7b15222eec18281c30d3e155a041c0f1004a022c028c3a5073e05ac247805a807b23d40ec891d1362026a012c08b004a0e941aa40359c9a1be46224025806a04e4054800300ce022c08981fb02960144412802503ca020c01e886b1f66278c58b40838116019c089803503f6052c028802503ca000c090813901521eac3db817114f63ecc0bd89db13b227745e28c3904fa057c50f80d70002070c26686670ee9014604580670226000c01a81fb0296048409c80a9073e0e94028817d010605ec7d9822f03ca050454e8a99142e32ec0618959040e09741a4819b03ee08141018a31199a0a3c1f388e0810705f453d80510116019c0898003006a07ec0a581210152276c4ee89e1178a30cc13e8b15028221ac10f81e51f66020c12782988107052c5e2815f1752081c5a38185033206d4603808282fb0144045839f0922019c0898003006a07ec0a58121027202a40be81e902f601bc11a8141153a2a645e28a9b142e256456b8b0d16a6081c726886b0e96261440b826710f624744ce88da846b2cb45a48113043e07944d88a7d030a2c34599886b104216442ca826710f608d42fa8667170d08d65998a1b136217ec4d4865b14d60a4447188a5002630aa0c2c14b175230cc1038909123a21f419141218ec2206c090417d9692052c08989db13c22ea45e28c33162a081c0a0886b0512087c0be826680a3019c0fd814b006a04e4054808b073e0e94001811310ca1eac3db812102e21d8c0578a35168e01440bd8fb3045e07940a08a9d142e030c103834880a3052c09c80a913b627644ee8ba9178a30cc61c827d040e050402c890903ca24747d988d300a1048609c80a903a6050454e8a95071e285c61c81e902f60164090818500de13ec53f800714aa0896117831683f735bc0454025804a0c2c0a040d7977632dc00f81c70cb6083201ac08b074a000c03381fb01ae0d5401a41fb874a052c23340358116089441283a50006019c089803510d62c3458b8ba9178a0e3c0af814103ca119c01e8fb309be05ec09a8bba807b022c0338113104a21ac5868bc5028207940e9815f161e256458b838f1866000c01e817b00de018c0fd403d83ca074c045882500ce044c4358b0f12b22c346198ba9000604d44fb81fa806b022c1128825000603c403381130f561edc01a8171007a0d0c54a8c39046a05ec0318fb303ca167c2d08703196d08d61cf848f074a08d21a1c39f091e0e940a081e51f6605ec11ac12900b5)) (q (ReplayFast.packedGroup 6 0x1741d0802880bb003402e80ef0475017602e846880e71bb411e405d8002000c03e80150cd20b1c01e81b105c6025456b8ae115b62b645e2838f18be26ec4ac82d902f601743e484110a420234470835f008218cc1f4879700e6075c037c9f5057901760068abf08ce000c00080150cd201f416382e315c20e3c0bd8175033200f40598065001a0eac523805d08061f8a02ec001002a0b1c03e866905c62b841c7817b03622b5c5e282d915b2256456d89bb18be00f404a835f007e01cc15e87b11c5d005602e83a100ba0e6c006803d05b626641bd80030002017403f848f1bae119c07782c108d2333c22b846107b20fc41f983ef00de04a40bd80151092235a037c2a500f20e2a00ac00101de00f404a814b053a0b04208866f0f9201fc4ed89dd002a2ea46198c95075e09846918f8101a9017601e8001016600344cc82db01a6002c3f3403d807a0e6c02e403d801a0c2402e8397001a017417b8981092a000c77e80ef007a11a202ec00301ba0034184806f00ba104400087c90cde01f4054800d03a20b946eb813902f627741c7827d192a25644e5833f1f5a02341bc8d2304560a34041807b08d5020e2488849096a31ec231846707e60fbc63a89550fde114a03dc4111396084c08389610e1221d4471830d18aa07fc55b406f80ba1044000807d015200340e88dd7027205ec4ec89dd071e2aac61c827d18d202a4000866f110201f478581390e1201bc23c8a4e80bb0034184805d01da003402e898d18d20004054807d001a01744c68495027205ec4ec8aab0e120cac006805d131a125400080a900fa04e40bd838f13b22aac61c89dd04fa01bc337870907b63c2c5288c9513b62ea403d8f810a4606f4115820b154901ee006805d000202a403e898d092a04e40bd80fb0f7a23544378327102e08da037c0a9000219bc09c807d0e120f6c7858a510afa22044e58e45154a293c11781e50416016449d8ab680bb003402e806783a2060202ec00d007a17544e4403d82960004337807d015204e40bd89db13ba2ea45e2827d192a081c16c8f0b1a46382c6668c6f015e0af4012c1d30281003639380250002003406d83a70165003600080030cde01f4012800d022625b43e183a7074a0e7c05982151b220b1c14381e306320aec29e80fc804b000c054802504120004337807d001a044c4b687c3074e3bf414381e30362305c18c8ae115b60aec40b853d071e26ec7124025800219bc03e80a9001a044c4b687c301de052c12683a7074a0e7c00e817b13b627744f08bc5192a2c540a082890a4221ac2c8879516090076248812915be2b3a006c3a7001a00741cf80010146119a00ec003074e000400680b3001601941cf86d706d604c2006c3a50006119c05480010cde01f4089896d0f8603bc0a5829f0376003400e886b161a2c5c5d48bc5071e081c0a0863502f61d2c05d8bba803b000408987c300fa19bc077814b053e06ec1268819103e2e8c0dc83ba801b000408987c300fa19bc077814b053e02a44b68089001a21ac40c881f00960302006c14b01de02a40008b0d162e2c3c5d48bc5071e2564103814102be18d471b8dcd11c623840dd825b10fe228412e832117150006012800d0002007401e85150742101a01ec00104510036012800d007a25944af800108d236a402e841b022d0176006801d12be0e5c06f403d803a2fec6a8800c803b0174235839f003900960008850803b0e9c02e8025001a007413a803d00050076000805d004a00344af868902f2243424b801c80c70b9424d405f852231dc14b405d874a0094006800112e21a244af8b7108310096006895f0002258c4b5802505ee0b2a012c00d0002258c4b586890049003606e800c807b0bbc720401d97d62fbc5f88930801b00740068c20803b003401e8001081a261c6408431003a3b3c2978ca0807b00f40068218807b00f4000800d08d6262c00183a504f100f60008689073e0034012c3a7003b10c445a8468801b00941cd801d001a00044ca86991bb5009600e800d0002265434c82be803b35bc006c00d000601ec16080250002265402f814b073621bc02e869901be205c424801d04421bdc3b68ad715c22b545d48bc5071e30f40bd812f026a05d40ce81991362288453e8a07099a057c0b2803d0b260a344538943155a32341f28d0880bf009400089951a0101765fd899280a32c746db403d8306045415e8ba313623ecc09a817a801b00f402882270306045400080250296000c1a789950582205c6408d0117f600743998ad715c22b6c5d4838f193e003437b89f700ba04ec0bd85a30b42018c10f8b9f177616bc2798ba280bb10c41a7848f00a6016c65783891941014600182c1000200940a5899519022fec00e873315ae2ea45e28c3302be27dc13189cf0516249c2668f231b6d00f634c8025804a00f400083a7074a0e7c21884911d66016c667829b02fd00f6001802500020e9c1d281e71d660bbc3444025800600f441282c1004a044c0a58001074e0e7c05e803304421bdc18c8ad715c22b6c56a821f03a607945e28c9f162230f40af886b00ce1e343c789430b4623e409a817702ea066c5f081f503f22ab201ec025074e0142012c0030152044c0a5800100ba2f14619815f004a048441283a7007a06fc56d8c9f1622287c435878f00cd00f600084310226) (q (ReplayFast.packedGroup 6 0x77c19981d4801f00040068309022606c400182c31d722b5c61989270066011c47c88f711ea2b644ac8ad5187a2b6c588827f0df60bd4127887f1a5a0134412881f001e24ec08682cf038e1f0c20483dd14990136089886b14561eac46a847d119d00362338001001a3f92013c001056a052c06d8e15006e0b9a006c00105da000c006805d00fe00740ad85d70c4e064c55981911c2a0134227401d8f8619bc089814b104a21ac5868b0b161e30cc64a8959049e249c49184b31e4e0bd447c836f1a5a29a42048cfb0a4207f4507400d801a00541ce8001001a01e4176899715ca005423f882700060ad4089814b00ae10c4667845708c21c240a383d907ea0fe400e886b161a2c5c5858b11186632ec61c8c3d021e249c14b88b100862a2c2f284e90cba2214136401d927e06a419c867f05d50036006839d000200343e2800308220ad4089814b05da00c4337808901022f2c032801d1a7621fc06d847316ae009c50b8206806300042f48063020200c470a400d8002000c1768057011217a400680a100a902264128113029619bc3e1886b161a2c2c5878bc5186630e464a8959049e248c2598f2706f2023447c82d1069a0dba03fc00105da265c6f8407d881230da03dc0e5177501e6000899705da052434485e90eb61d6424c827080af000417685d71c1a384c75140559c1a065467e8e1500ae015400080a106760c0c1874065800205742eb819080c700042f48b1a80bb00042f48e1a80830cc41998e448077052c15a8eb915b626ec5708c5f15aa1bec0408019020e0622013c00105da000c20882b50296044c3e28027021a05742eb866f010206440c980891a56036c70a8037007621ac40b825280770ad45868b1717522f1462f8141020e0c82013c1130e1220944358b0b161e2c4461e8959021e252c4a48649114223d40138f82803b00043e282ed00061044086815d0bae19bc04081910326036c70a829f009e12dc1c9838b06b6205c1b3886b0f0e3dd45874019822602043e3833f058a138200ac00105da0ba2006c001014217a416e8194801708c40ff85fa800300541d0800d003a00540058000801b0054465800d003a262c165800d003a00a40068019003a005417b83a1131610c44e4819f0e9e22d2005c0b3001611aa014cbd91dd10076006801d005225fc00c803b0612124c1668dc0807f1c445d2403b801a00a400e80628053007400a800d00322654014830907420afa014c019003a00541d0800d132a060417b80d2803b007400c800d12fe159c00a401d801a00644ca80150742006400a800b001a0004059834f05ee00a44254019874a0056234801d003200542334019801a25fc00c80011aae09dc1fb40158006006401982c70afe0e9c00a401d88ce0004001801900660b1c16f8adb13762b8462f838f15ae30cc5d48965036201f400680ef02f605d40cc819d03360054667826107b202e400e8bbb007e01041af83310a41007658f8de914a100560778ae1071e000c0008019058e01f40bd8015001a10c40598065003a02b41a7834102763cfa00ec001000600540598065003200cc03e82c715c20e3c077817b02ea06640948adb13762b5c5e281b102260e7c0a080bb003a04d402080a71cb2148200ecad7178a332c15087ad0575005623384690006006417780ef061200cc163800100fa00342bf83a715ae2b847598ba9071e1ac400a817a803300344cb801905b637c200cc019073600344cb8dcb003a375c01d846900530004054800300fa03bc09c817b13b62ea40a58d11005100ee4cb8c688053000407780a9000601f409c817b13b62f140a582d9023608da00ec3a7003300344cb836d003200344cb843105ee32a41cf82d31aad0066006899708ce02f423480190052258c02e801c805300344cb846708d2052c05e80ef000600ec000401d803200344cb843108ce11a40a580bd07c603bc000800300fa044c4b1801d092205ec66789db0052269445988bd1752196420082e7006e07b202ec4690026052c1f180ef001a0004001807d003a01e40bd4019801a265c23384690032004c0a580bd07c603bc02e807993b62ea4103894d00790176006899708ce37b41f180ef0002000c03e817b0252129402d403d98ca298c20a4019801a02f44cb846701de000c000814b003200ee1a7849517d2037c40b876d032d00661f1800d08620064327803b000600041f180190cb21994089814b01de003401e89db13c22ea45e28c33162a0ca40a0815f0a320a24435881f058a21d40608b1d123a36dc2a7403d800600041f180190cb2044c0a580ef00fa07a40bd812b00960b9c08e8a131536057a00cc11301de0004001807d005205ec00c801c8053052c077800100fa276c4ee8ba9178a09f41038141042615f4108819b038a070c0e383208033044c077800100fa04ac025801513f222042be8d38802b044c0a580ef17522f1461989f7028212cc6dd400d80520e5c014839b002a00344b78468801b00f400080b301b611a40068029002a0464001805d00020b1c334873315c20e3c0bd837306ee04cc0968ad912b22b5461e8c5f15ae2f1401e816100320d7c068807906fe18bc03d86ed0a1a0474450815f11ba24544a2407b88ee2524515894b11ea0684067407980020054014800d02050176000807d000500a6000803d001a) (ReplayFast.packedGroup 6 0x226c49f40118042209400680f9044e000c15a804b029602ac06c80a100c601e402e8129014e0044017806f17522f14619826302be0bd4493852d078a13345398a7b189e18b4209406f80422a847148a8a809f0364031811901e2029a010c0c90186032c0588021001a0c2405480fd00de046c02783951ec102c606480c3024203f4065814b001a03e40108227000600cc054811105861ccc02380ad00ba104456b8ae115b223d447b88f900c20adc5d48bc51866317c4ac8a53042202c40798353051632e43d9867a8243032c064830881970324006802113320e546eb40c9804202fe1d1800c80df014402e810101d90086006806f02ae03740618021057e266c1cc8150804301bc0ab80c3001a0e64006822700de055c06e81b10006030c0108ad71866249c0198039008e23e447b88f5146e026c0048d71012a266c2188013017e02cc058800f102e129c063c27b18f5003e0108ad5187a2b8465d8c5f0df600e460b894b0f1a1ee46828a07163a2cac121800f040102fe04a806501b603b418c831b0a360cf417883628027026c6b8899b11f223d400181b100422b8462f803900660034113847d1276305c22c84631a0a0ae4666806100260f14109406f8012000c006822701f2052c03780330586011c399831911ea23dc47c8ad715b22ea45e28c3312b2273c130826305b2249c05f819b0aae2a3c55e83b3159222243d8807c80df000c00680ab01ba0484037862701fa017415b8087018e032c7db82a917ba122c0f8406f80de01dc4cc849480ef0e64006406f815603740908009000600344e48095025a018415b808700de032c064807708e636340ad815d0cde05620aec42301ba02ac004899707a62f6c1348c5b18322f7430985c282b30ad40a5800d01f2089c3e1829d053e08ac4358159161a2c3c3838ba912b201f40de415b812a002440b84750b82170c18e8e2082b30034113886b05f628aa03bc0ab01ba0484006812d056e03240308095029603e40048003044e01dc1c58391066e0cd438f84b5132e1f0c337829f10d612dc58684d70f0d055e04d8121011203b4059810100b902de05b816682ab036405080508003000464d4085800202120a9c00106d10546000837c829f00040a9414d800206da0a4c00102910436000810c827700041b04139800236b2004c001001104de0008216826b00040d241338002069a062c001018904be000834a825b0004264412b80023852011c001004504860008ea282370004314411980022a9a08bc0011d4d04560008fbe822300047f3410f80023af2085c0011e0104260008dd28207000470c41018002055a07fc00102a903f6000815a81f7000414240f18002042a077c0010221021e00080868143000405040ed8002337206fc0011849037600085d681b300042f440d58002174a069c0010bd9034600085ea818700042ec40bb80022fe205cc001195902d60008bc28167000412a40ad80020642055c00105d902a600082d6814f000446240a38002054204dc00105c10256000815c812700040ac408f8002053a045c0010299022600080fe80ef00045fb406f8002024a032c00103150176000819280b700041d440558002063a028c0010329013611586650a4500ee03b806b1775006e00081a280330004623400d801a119a007c3ad038a0f842c68888801b0004001800d006606c4161800f05ae006c6f889950226011c2bf88f511ee23e456b8ae115b62ea46198c5f162226ec493803b10d6209c412810d00aa020400c833f070d00ee00082d71be2265400182c30ee200ec1328d05141208ca01dc00105ae37c44ca8003058600cc01d84310142381c1b5836880771dc419887af066602bc02882128037000400782d7001a000c16180330362006c0118e3915b62b5456c8c9f137630f44ac803b009a023403e805700b61bdc1bc813e80b70004001800d0066003c16181b105ae006c0118e3915b22564026805700fa2b5c619824f1752056c2ec81911c1a036c2088261169e238444e80d480af004c1974053941e3e040fe8b4e809b000401d800d0362000c161800f05ae006c0118e3915ae30cc1278ad5187a2b6c64f8ae118be2ea401987b10f9238642ec86f7106e11dc0268183057a02bc4fa8a0b00a6015c450847b1919015e6668013033604da029c837187a11dc2fc8109141e02d423d81cb0332066c09f404d94be0b3c0e68a0e807700040068003058606c400782d70036008c71c8ad912b22b6c4dd8ae118be2b5c6198033007601342088081169e2384290835f1142227402281d700de0b3a026c001091e056416b8e190fce21b4567403b8002123c0ac87c90546014a00dc001001e0b5c0068003058600cc0d88113133615fc02387e715b223d447b84110f8a006a007c00d00060b0c01981b106123ae40898ad715c2011c5d48c3318be23d4493800f009a00ec4138c170f7209946828b1d1b6e097c131822f01ea2eec03581c3041900ee026800f0006003401982c303620c24089804711ea3ae45708c5f00ae1384412893b00aa00ec0408cb880af000418487c70f721eb43b18a4707510156000815d199e122402d404d8002003c0068309022606c400182c31d722b5c61989270066011c47c88f515aa30f456d8b1115c2317c37d8149104a21ac3b8804d047213dc3c68f18809b)))) (q (q (ReplayFast.packedGroup 6 0xde401880c5028e052c021c05900860acc07289b117c204746a285fa8063002c016801b130a02ac003802f8e260602003c00b000619bc4b681130f8621ac5878959092212d420188e11136238c43f85e1192a0de40468b0b18722c5c62f8b0d186628dc5d4814b056a248c4798c230dd200740038bbb164a2d24513802f0102041c28e402f8016000c15a8ca917620bf407c843906c626bc2db402d815600b4062804e805b006c016839d00162614055800309223954018402d801600f44c280ab195202840aa8049025e029c248802f005a04cc0988bb1089614ec0058c190ce2308c39a879d118500f600589850156395a00dc00b015603744c287110eae1d6400d8615000600f434b863b01760e74636403d801602ac4c280dd0e22078200dc00b0c2a055c1388e408017006c005895f12d225944b583090271006e03b803d0036002c4af80ab00a601e403e80d30272006402b846880fb00f4029839d00ed01e6005895f00f1014e005895f00a601e64b1805080ef00f4005895f086204cc0288963101e11a201ec00b12ce034c6a8401b803600f4005811112c604ea00dc00b12be259c00d403d801625a44b581108027139c32885208017004c005898b007a04e2039c0a91be1018e105821f028100f603b803d0611014e6d380ab1316086a022c12900c900960b680248027002c2358077007a0c24001803300c6004c208800b03560b0c03c87c9010238e40298ad715c22b6c56c8c5f13762564440835f030e148419f8e3711c601f4470804519f21e5c0394079807a002c4c7801880bb02b402e855f056d01de01e80d300163c92029ccb91a2e019a01ec0130746018a010c02114a1004e005803d00ee004a002c005076100f601e839900c500f60058053007a01de18480a91ea900f601e800b08d501be04d809500ca03b418d8ec30796363201ec00b1f7601bc41280530356018c07c8169001600e475c800300662b5c5708adb15aa0c645d48bc518be2c4461e81e503a6081c033815f10d61dcc03b8da908b611941ec82b9007a0d5a03bc825019e1eac646876308fa31ba037c00b1f76014c0d5806301f205a400580391d72000c0198ad706322ea451b8bc5040e057c6d486b104c60f6428d830706c5019e07c832480c7002c234401d83ca0072029c00b0021008601d8e4513fa26ec1bc808d1775004605589910022304c0cf401381a63c92008c0ab132212d420b8da8801f042c04480ed016603fc02e400d844e06c449380f900c60a2c1a9400b801a002c1ca801100260c2405480210dee06c400180330e522b5c6198bc517520034113800f0126123c029899500ce0422029c02100221bdc0d8800300661ca456c895915b626ec56b8c3315aa002c00682270f92014c03e8cf0801f008400886f70362000c019872915ae30cc5e28ba9001a089c18480d10152024c247800f00cf3c9c17c892711f2012a02bc003018a04bc2af8dcf056e02b2008c013002101460698c80802702fc005400f8232022c07d811701e20142005c00300420034113800b03621bdc019872915ae2b6c56a8bc51866327c61e800f061202a40098057124e21e40338431069e26543a288e9047e24ca033c00d044e06c449188f5124e279401088370dee14b443f806f10fa03dc5348a2b00ce168a037c021106e1bdc0d8800d044e0d4c16c81bb045628ac153806788f6051409f40578042002c37b81b1000600cc3948adb193e003c18480a9002626ec56b8c33178a2ea456c8ad5001a089c049848f13ca248c49388f511f2012c6b889950a5a21f46968a6900ae0a4c0308d2305a9015e4ac8021001a089c02b87b106f2014c1594057859e09bc15081c9155d012e07c82c301e6098c1308141078a08b40f28347048a0f645028c8513f5004e06880a101720174094809301f620dc0178e290b45003e010800b0dee06c400180330e522b6c5888ad718662ea40068227104a0e64435804b05061ee43e189270966341458e800f015202e40a880db0586015a007c02100161bdc0d8800300661ca456d8b11001a089c412886b00962b5c6198bc5073212cc6828b1d124623e449389e50f861ee41418ba90072018c04d80130216003c06d81e50281018e07c80579b6e098a025c02100161bdc0d8800300661ca456d8b11001a089c412886b15ae30cc5e28ba9124e12cc02b82c30095015e005800d01420e6404d8d711336194a025c771036203e40798263139e0d4c2668a7914f62c740b88db68017002c008c0d31e51002e03b80110156000c04980bd091e012400580d3133209cc02e87451762021c059824b13f5002e3378021001a089c41287c310d62c345858b0f146e30cc64a895906f2014c046807d00ae33c4118800b1f0628a44d88c6f0246039c1a282fd06c5012606c80a100b900460558003004200341138709002203140338dcb009e209433787c310d62c345858b0f186630e464a895906f2014c046807d19e208c4005828d1362007609e85a08023004403b801c8023004400ec0d31391004600680f9044e000c15a804b0296008438480ab104a004400e8431132e12d42398d8d090630fc1de83d311ea23e40318ba9178a30cc071826301e60ca449386111b6e29a44d48b19163e32cc6328c4f14e200ec0a18659115218dc189804880c72c345ae886b1296) (q (ReplayFast.packedGroup 6 0x7400480a1079a0e6476782f9001a004459f8b18803b005400e8399000e002c00a8039006203e40d580330e662b5c5d4820718662f140b48319012a21646c586b11d9e0be400687df16322cfc484401d800e005401880f9035605a401c80330e662b5c5e2815f04560ca418c86f9004a0c7c0f28a69003a001c01985bf182e00ec133401d95ae2f14012815f037608ac1948adb193e1eb41328865005e0ac200ac469000e005401c803303620c244b881130e662b5c5708adb15b22f1462f8b1112b2007420887c50f7e2384471804f10d61e4c43e8029004e0524133829914f62cac01e807505622eec26680b6807b001c0058411007200cc05240278016001c01981b100721ccc56c895901d610444718adb13762b8462f8ad50102009c04685231396041c10981ad043a315437781f311fe2ad2014c0070612044c0d88971007200cc3998adb16221f144358ad912b21044470879315c2317c02787bf15ae2f145d480290292099c40d80430ec6081c0af82b1002e0752014c00700161e4c5708c5f0822013c3e28adb137600e401980811396041c01484fd0a4100760038309002a0e740038015061206c44b8803900661ccc01e814915b62c4456b8c3302260074435881716e2001c00581b103b9007600386f9006206c41848971007200cc3998adb193e2b8462f8ad718662f1408987bb0662013c0248b1f031a099c0e9801d066601040b3821311fa183c65c8c0e809f001c01c803300d2110a024c007022625c40d880390066012402181e50631012600381b112e200e4019873315c2317c56b8bc51752010c5dd8025040e01d40ea81de807b001c005803115b626ec56b8c33022625c40d880330f8e02042708521067e0e743ca80290fa62c12014cadb13760cfc3e3806d0576010c1334027800e00e40f18ad912b22b6c4dd8ae118be00cc04087c9020e084c6e6808d01d6313200ac469005203140038029002a00e401983090afe2b8456d8ad918be32ec4dd8959004e00f44148823103a03543e1808d06e20ddc1ba8e6f009201ac0278a811776010c5c2822f136a07cc060404f800e002c411896f165a3c0c7684049800e39bc01987c3011a00e478580511dad00f6005800700720c24019857f15b62c4464f8ae11976044c4b781b1044621ac3e187ab0292051c37c831500b222c40578b471212011a013c007007200540148309006615fc56d89bb1622327c5708cbb18be2b5c6198ba9007a205c41481490f860ddc1ba8049009e001c737802680a303043778a4e809f015408781010146107a024c0070066023401c806101663c2c29080a303de293a01ec0070612044c4b7822310d61f0c3d581490142051c37c831500b2168c5d184e50a72185c0d786950c562a92014c467000e005401c8033061215fc56b8adb18662c4401e803f0016001c248802908ae2ec41a0813501660a0c06b403f8016001c42c8bd505063bbc09b403d800e002c089849112de06c401e886b102e016c01f8a43103620841278ac8807b1f0c7778134802b0054018c00b0136126a00ac007007200cc184857f15ae30cc003800b086225fc0898971036210fc0058ad0800f002c00380d31e0d001e001800b000e205c00a82e5130a00c4414871101ba371c3ab87d50c7a18ec17981b3176500c60058491096a119c63d845907de0fcc04b4015801600c40038817007a02ac4c2839d092212d41e4843707720fbc1f98e23024e25543f78359002a11a2021c0f500f500f60058007102e00f44c2814c807f3b0c06b812b016602d201ec00b0062001c40b8829130a12440998bb1082e112c64484471f821e947114031801625f401e8007006220a4084403d801625f40038817029a002c4be8007102e20a401e80ab092212d4516844b088e05ba01ec00b000e20a44be8491086204ca010c2b5135223c40104031801603744be82e51b9100be0a180708053002c180830305fe029c5ea82aa8037002c06640018016024c25080b3000203b4077831b144a0e2c4278358802b002c1c6895506a2243a008c00b0d3600944844007800e004400580288023001c008807f003600bc1d180d28023002c00880d3000e2614055803d0746002c0558985000e00f400880d3086204cc1cc84908023002c0088007015626140188015007a015c01f403d80162b942138748802b002c0188007130a00541d18c808063002c0038985086204cc30583d3007a2f64018403d81562e92008c00b000e02ac64e89850d121d64723861f0c3a0042018c00b090e2544128401180161a246d988ba800f02ac003802d002207ac0694011801626146408011000e02ac1ce802d80163902008c00b000e00b400189850156124400884b508d611a46d4846500ba0fcc1f7808f17ca38ec1d18c74805b002c4c280ab007a1b3c4638e470eb1001e00589850156001c38a801b01a600b41ce802f8016124c38a89850156000c0998bb1082e1124225809901bd00b60058493022a024c15783c907e21ce200dc00b09261c544c280ab126a1d6430a82710bfe18fc31e82411895001e005898500a2002c00d8985015600b406c8007018a00ba003c0030f8619bc089896d10d62c3c64a8379011a2c2c61c8b0d178a052c0038147008500b6089801b12da000c016866f0f8621ac5868b0b161e2f1461c8c95011a) (ReplayFast.packedGroup 5 0x2b5c0f281d3043e2ea4484826110be2d22006c00700160b0c0008005015200b40d88033105225c4089857f15ae2b6c5d48bc516220e644358eb30fce1f0c3db87ab014200342578152801b001c16180db0256098c01b8199056100060058005092602a4049800d0002392c4a780c6801b0014006800b0126124c4c18849022a0e442238bb0801b002c00382c3000a02a40168033001a0b8c56b8c33178a2ea44b780930362124c0898047124e003c07c826100c61104025400f801602a40498493159e00fc081400d801625fc21881148003002c04984a1059a0ab41238249000100160038309002a0e6400a83a3000e001404d800d12e600540b48039005a06c40f18ad715b630cc588801110d6205c00780090a5a002c003800d0072078c56d8b1112e600540b4886b006606c400e83190b2e2b5c5e2831f06a6208440d86f915b2256413387db14f627ac2fa809d002e133200ec007001a00e40f18ad7186606c44b9801502d2093c493826710fa0072007c0070016026c00784910506021404a806f066e362a008c007001a00e4002809b005a078c5708c5f15ae30cc5e281b112e600540b480330f861edc3d58009014200440b88a7b035e007418c835304ae13340e38017003e083200ec007141229ec37c800d0072078c5708cbb15ae2f140d8801502d2039c07b8125099a050c0e181670d3e017a008c007001a00e40f18ad7178a06c4002809b002a206c0e98105006a036c0224005802a0e8c0058007002a03e40d58169001a25cc01c80330e662b5c5e2815f1752081c0338ad912b22b6c5888ae119760c6400280090df200940f2801110d6165c00e8017149e0edc19688e307ce1dec0b9401d800e002c0028009006600540b4800d12e606ac01c80f906321ccc56d8b1115ae2f1401281e5002221ac2cb88210df2057c5d4820700ce2b8465d8c5f1c8a0f6c1db8c6f149e073c3b14011800e005407c81ab02d200344b9803900661ccc56b8bc502be2ea4103806715c2317c3db87ab02e202bc53d8ccd08120714722820f002e32aa002c0070016005407c81ab02d200344b9803900661ccc56b8bc502be2ea4103806715b2256456d8b1115c2317c61987c30376305c1448817029e0be435880e312122d141d9869d08120012006c0150746001c00a800d12e2004405083cd07323b3a008c007001a25c400a80110732002c04a88591d9e362a008c00d0062001c0d5801502d203e401986f90b522b5c5e2814103ca057c0dd822b063e00e45d4820715b626ec5708c5f12e236a443483d906f23f5c010400d800e005401880f9035600e4019873315ae2ea45e28c33040e))) (q (ReplayFast.packedGroup 4 0x1f240098d2306f20d7c19f8090801f001c005803303560014249800d0152260c25a800100120f2421b83f307e2006c37485a915b626ec5708c5f07b20b0c208802308d202043e480131a460de44b7835f065a3cac456400d80020e741d1800b000e003400489730066000420887c5058606ac3998ad912b2238c56d8b1115ae2f145d48005092602a40498fbb02261efc43e886b1312099c08b8a7b00ca036c0af84df09990036003800912e600043e282c3035600cc3998adb13762b5c5e28005015202041418013073a348c026833f01263eec12b80ad0226036c0a04009801600144bf8073092602a40008009096a28b422383950016001404988491d1900260058001000a25fc1d180728003002c00280a90926000438e80fd001a00244c18745096a0f2439c400d801625fc21884b48013001c0058005015200b40d880010012044c4b8871d01fa003416187c3182e003c24980330afe2b5c6198ad912b2205c04f887b1da22ea4156822d055e011c13088f30086257401b864a801f002c00280010e3a03f4006849301520ab442c8bad07210036005849301520ab412380b304d60192000c00b000a02a400680e100560002006c00700160b0c00280a9005a06c42498033001a260c65484b501f2089c2188bb112de047c21c8319008e) (q (ReplayFast.packedGroup 2 0x124c07e82af038200cc0d582c314910036005800d000a02a4007898308ce00041ca8082801f00041d18467001b002c00689830032002c003803303560014249800d0152260c25a800100120f2421b83f307e2006c37485a915ae2f1400780f9020a395456c895915b626ec5708c5f1e9e180416184110102) (ReplayFast.packedGroup 1 0x6002c00680e900020e8c0068001021a0204233800b000e00244b9800108220014006871d0152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688616 : (runProg 6 (evenMask 217) (s688616,get4 s688616 0) p688616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h32 h40 h94 h109 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2746,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z578,Z3439,Z578,Z578⟩,Z1392,Z2117⟩,⟨⟨Z161,Z2960,Z161,Z161⟩,⟨Z735,Z3649,Z735,Z735⟩,(R Z1575 u32 32),Z2262⟩,⟨⟨Z276,Z3119,Z276,Z276⟩,⟨Z921,Z3806,Z921,Z921⟩,Z1797,Z2398⟩,⟨⟨Z386,Z3298,Z386,Z386⟩,⟨Z1187,Z3915,Z1187,Z1187⟩,Z1968,(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z61,Z2793,Z61,Z61⟩,⟨Z612,Z3465,Z612,Z612⟩,Z1430,(R u105 Z2150 105)⟩,⟨⟨Z186,Z3006,Z186,Z186⟩,⟨Z768,Z3682,Z768,Z768⟩,Z1599,(R u41 Z2288 41)⟩,⟨⟨Z295,(R Z3181 u30 30),Z295,Z295⟩,⟨Z971,Z3849,Z971,Z971⟩,(R Z1843 u40 40),(R Z2430 u109 109)⟩,⟨⟨Z475,Z3319,Z475,Z475⟩,(R u24 Z1213 24),(R Z2001 u40 40),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z640 u9 9),Z3546,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1466 25),(R u105 Z2207 105)⟩,⟨⟨(R u1 Z213 1),(R Z3046 u121 121),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z788,Z3715,Z788,Z788⟩,Z1727,Z2344⟩,⟨⟨Z317,Z3229,Z317,Z317⟩,⟨(R (R Z1041 u88 88) u116 116),Z3866,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z1874,Z2468⟩,⟨⟨Z512,Z3339,Z512,Z512⟩,(R u25 Z1292 25),Z2026,Z2644⟩⟩,⟨⟨⟨Z141,Z2840,Z141,Z141⟩,⟨(R Z695 u30 30),Z3579,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u96 (R u94 Z1537 94) 96),Z2236⟩,⟨⟨Z251,Z3077,Z251,Z251⟩,⟨(R u96 Z817 96),Z3764,(R u96 Z817 96),(R u96 Z817 96)⟩,(R Z1762 u97 97),(R Z2377 u109 109)⟩,⟨⟨Z341,Z3265,Z341,Z341⟩,⟨Z1114,Z3884,Z1114,Z1114⟩,(R (R Z1923 u97 97) u109 109),(R u49 Z2495 49)⟩,⟨⟨Z547,Z3397,Z547,Z547⟩,(R u25 Z1345 25),Z2070,(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z585,Z3447,Z585,Z585⟩,Z1404,(R u41 Z2123 41)⟩,⟨⟨Z174,(R Z2970 u57 57),Z174,Z174⟩,⟨Z739,Z3654,Z739,Z739⟩,(R u96 Z1584 96),Z2266⟩,⟨⟨Z283,(R Z3131 u57 57),Z283,Z283⟩,⟨Z925,Z3825,Z925,Z925⟩,Z1808,Z2402⟩,⟨⟨Z397,Z3302,Z397,Z397⟩,Z1193,(R Z1974 u118 118),Z2575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z616,Z3496,Z616,Z616⟩,Z1434,Z2169⟩,⟨⟨Z190,Z3018,Z190,Z190⟩,⟨Z772,Z3688,Z772,Z772⟩,(R u96 Z1638 96),Z2300⟩,⟨⟨Z300,(R u94 Z3191 94),Z300,Z300⟩,⟨(R Z988 u81 81),Z3854,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1848,(R Z2456 u40 40)⟩,⟨⟨(R Z481 u9 9),Z3323,(R Z481 u9 9),(R Z481 u9 9)⟩,(R (R u24 Z1222 24) u32 32),Z2014,(R Z2626 u116 116)⟩⟩,⟨⟨⟨Z113,Z2822,Z113,Z113⟩,⟨Z647,Z3553,Z647,Z647⟩,(R u94 (R u89 Z1479 89) 94),(R u105 Z2211 105)⟩,⟨⟨(R u65 Z226 65),Z3054,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z804,Z3724,Z804,Z804⟩,(R Z1734 u33 33),Z2348⟩,⟨⟨Z323,Z3235,Z323,Z323⟩,⟨(R Z1064 u17 17),Z3871,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1881,Z2475⟩,⟨⟨Z520,Z3351,Z520,Z520⟩,(R u94 (R u89 Z1315 89) 94),Z2058,Z2648⟩⟩,⟨⟨⟨Z149,(R u24 Z2858 24),Z149,Z149⟩,⟨Z704,Z3587,Z704,Z704⟩,(R u96 (R u94 Z1541 94) 96),Z2240⟩,⟨⟨Z258,(R Z3100 u116 116),Z258,Z258⟩,⟨Z821,Z3771,Z821,Z821⟩,Z1771,Z2382⟩,⟨⟨Z345,Z3270,Z345,Z345⟩,⟨(R u94 Z1129 94),Z3896,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z1931,(R u113 Z2511 113)⟩,⟨⟨Z558,Z3417,Z558,Z558⟩,(R u25 Z1357 25),Z2074,(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2754,Z35,Z35⟩,⟨Z590,Z3454,Z590,Z590⟩,Z1414,(R u41 Z2127 41)⟩,⟨⟨Z178,Z2985,Z178,Z178⟩,⟨Z746,Z3668,Z746,Z746⟩,(R u96 Z1588 96),Z2270⟩,⟨⟨Z287,(R (R Z3157 u109 109) u121 121),Z287,Z287⟩,⟨Z936,Z3829,Z936,Z936⟩,(R Z1817 u97 97),Z2416⟩,⟨⟨(R Z403 u88 88),(R u96 Z3306 96),(R Z403 u88 88),(R Z403 u88 88)⟩,(R Z1198 u88 88),Z1989,(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2804,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z621,Z3522,Z621,Z621⟩,(R u96 Z1438 96),(R u41 Z2184 41)⟩,⟨⟨Z194,Z3031,Z194,Z194⟩,⟨Z776,Z3703,Z776,Z776⟩,(R u96 (R u94 Z1648 94) 96),Z2333⟩,⟨⟨Z305,(R Z3205 u118 118),Z305,Z305⟩,⟨(R u24 Z1007 24),Z3858,(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R Z1865 u116 116),(R Z2460 u40 40)⟩,⟨⟨Z497,Z3327,Z497,Z497⟩,(R u25 Z1261 25),Z2018,Z2636⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3560,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u89 Z1490 89),Z2228⟩,⟨⟨(R u65 Z233 65),Z3061,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z808,Z3741,Z808,Z808⟩,Z1749,Z2368⟩,⟨⟨Z330,Z3256,Z330,Z330⟩,⟨Z1070,Z3876,Z1070,Z1070⟩,Z1891,Z2482⟩,⟨⟨Z530,Z3372,Z530,Z530⟩,(R u94 (R u89 Z1320 89) 94),Z2062,Z2681⟩⟩,⟨⟨⟨Z153,(R (R (R Z2889 u88 88) u116 116) u118 118),Z153,Z153⟩,⟨(R u94 Z711 94),Z3620,(R u94 Z711 94),(R u94 Z711 94)⟩,(R u94 Z1551 94),Z2254⟩,⟨⟨Z263,(R Z3104 u116 116),Z263,Z263⟩,⟨Z883,Z3778,Z883,Z883⟩,Z1775,Z2387⟩,⟨⟨Z353,Z3278,Z353,Z353⟩,⟨(R u24 Z1152 24),Z3902,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R Z1946 u40 40),(R u49 Z2524 49)⟩,⟨⟨(R Z562 u73 73),Z3427,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1370 89),Z2078,(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2789,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z599,Z3460,Z599,Z599⟩,(R u96 Z1426 96),(R u105 Z2146 105)⟩,⟨⟨Z182,(R Z2997 u121 121),Z182,Z182⟩,⟨Z750,Z3674,Z750,Z750⟩,Z1595,(R u41 Z2281 41)⟩,⟨⟨Z291,Z3166,Z291,Z291⟩,⟨Z967,Z3842,Z967,Z967⟩,Z1832,Z2426⟩,⟨⟨Z470,(R u96 Z3310 96),Z470,Z470⟩,(R u24 Z1205 24),Z1994,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z633,Z3536,Z633,Z633⟩,Z1447,(R u105 Z2197 105)⟩,⟨⟨(R u1 Z205 1),Z3035,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z781,Z3708,Z781,Z781⟩,Z1723,Z2340⟩,⟨⟨Z309,Z3224,Z309,Z309⟩,⟨(R (R Z1037 u88 88) u116 116),Z3862,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R Z1869 u116 116),Z2464⟩,⟨⟨Z501,Z3333,Z501,Z501⟩,(R u89 Z1277 89),Z2022,Z2640⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2833,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z689,Z3569,Z689,Z689⟩,(R u96 (R u94 Z1529 94) 96),Z2232⟩,⟨⟨Z244,Z3073,Z244,Z244⟩,⟨Z812,Z3760,Z812,Z812⟩,Z1754,Z2372⟩,⟨⟨Z334,Z3261,Z334,Z334⟩,⟨(R Z1093 u81 81),Z3880,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1900,Z2486⟩,⟨⟨Z543,Z3392,Z543,Z543⟩,Z1341,Z2066,(R u49 Z2688 49)⟩⟩,⟨⟨⟨Z157,Z2946,Z157,Z157⟩,⟨Z719,Z3637,Z719,Z719⟩,Z1569,Z2258⟩,⟨⟨Z267,Z3109,Z267,Z267⟩,⟨(R Z904 u17 17),Z3792,(R Z904 u17 17),(R Z904 u17 17)⟩,(R Z1788 u33 33),Z2391⟩,⟨⟨(R u24 Z365 24),(R u96 Z3294 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1165,Z3909,Z1165,Z1165⟩,Z1955,(R u49 Z2528 49)⟩,⟨⟨Z568,Z3433,Z568,Z568⟩,(R u89 Z1380 89),(R u41 Z2090 41),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2747,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z579,Z3441,Z579,Z579⟩,Z1394,(R u41 Z2119 41)⟩,⟨⟨Z165,Z2962,Z165,Z165⟩,⟨Z736,Z3651,Z736,Z736⟩,(R u96 Z1581 96),Z2263⟩,⟨⟨Z277,Z3121,Z277,Z277⟩,⟨Z922,Z3813,Z922,Z922⟩,Z1798,Z2399⟩,⟨⟨Z388,(R u96 Z3299 96),Z388,Z388⟩,⟨Z1189,Z3916,Z1189,Z1189⟩,(R Z1971 u118 118),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z613,Z3467,Z613,Z613⟩,(R u96 Z1431 96),(R u105 Z2151 105)⟩,⟨⟨Z187,Z3007,Z187,Z187⟩,⟨Z769,Z3683,Z769,Z769⟩,Z1605,(R u41 Z2293 41)⟩,⟨⟨Z297,(R Z3182 u30 30),Z297,Z297⟩,⟨Z972,Z3850,Z972,Z972⟩,(R Z1844 u40 40),(R Z2431 u109 109)⟩,⟨⟨Z477,Z3320,Z477,Z477⟩,(R u24 Z1214 24),(R Z2002 u40 40),(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2819,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z643 u9 9),Z3547,(R Z643 u9 9),(R Z643 u9 9)⟩,(R Z1471 u30 30),(R u105 Z2208 105)⟩,⟨⟨Z218,(R Z3049 u121 121),Z218,Z218⟩,⟨Z790,Z3716,Z790,Z790⟩,Z1728,Z2345⟩,⟨⟨Z318,Z3232,Z318,Z318⟩,⟨Z1042,Z3868,Z1042,Z1042⟩,Z1875,Z2469⟩,⟨⟨Z517,Z3340,Z517,Z517⟩,(R u25 Z1296 25),Z2027,Z2645⟩⟩,⟨⟨⟨Z146,(R u24 Z2844 24),Z146,Z146⟩,⟨(R Z697 u30 30),Z3581,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u96 (R u94 Z1538 94) 96),Z2237⟩,⟨⟨Z255,Z3078,Z255,Z255⟩,⟨Z818,Z3765,Z818,Z818⟩,(R Z1763 u97 97),(R Z2378 u109 109)⟩,⟨⟨Z342,Z3266,Z342,Z342⟩,⟨(R Z1120 u30 30),Z3885,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1924,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z548,Z3399,Z548,Z548⟩,(R u25 Z1352 25),Z2071,(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2751,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z586,Z3449,Z586,Z586⟩,Z1408,(R u41 Z2124 41)⟩,⟨⟨Z175,(R Z2971 u57 57),Z175,Z175⟩,⟨Z741,Z3656,Z741,Z741⟩,(R u96 Z1585 96),Z2267⟩,⟨⟨Z284,Z3133,Z284,Z284⟩,⟨Z928,Z3826,Z928,Z928⟩,Z1809,Z2413⟩,⟨⟨(R Z400 u88 88),(R u96 Z3303 96),(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1195 u88 88),(R Z1975 u118 118),(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z617,Z3500,Z617,Z617⟩,Z1435,Z2170⟩,⟨⟨Z191,(R Z3023 u57 57),Z191,Z191⟩,⟨Z773,Z3697,Z773,Z773⟩,(R u96 Z1642 96),Z2329⟩,⟨⟨Z302,(R u94 Z3194 94),Z302,Z302⟩,⟨Z989,Z3855,Z989,Z989⟩,Z1851,(R Z2457 u40 40)⟩,⟨⟨(R Z483 u9 9),Z3324,(R Z483 u9 9),(R Z483 u9 9)⟩,(R (R u24 Z1223 24) u32 32),Z2015,Z2633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z658,Z3555,Z658,Z658⟩,(R u94 (R u89 Z1480 89) 94),(R u105 Z2212 105)⟩,⟨⟨(R u65 Z227 65),Z3055,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z805,Z3733,Z805,Z805⟩,(R Z1735 u33 33),Z2349⟩,⟨⟨Z326,Z3236,Z326,Z326⟩,⟨(R Z1065 u17 17),Z3873,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1885,Z2476⟩,⟨⟨Z521,Z3361,Z521,Z521⟩,(R u89 Z1316 89),Z2059,Z2650⟩⟩,⟨⟨⟨Z150,(R Z2861 u40 40),Z150,Z150⟩,⟨(R u94 Z705 94),Z3595,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u96 (R u94 Z1542 94) 96),Z2241⟩,⟨⟨Z259,Z3101,Z259,Z259⟩,⟨(R u96 Z822 96),Z3773,(R u96 Z822 96),(R u96 Z822 96)⟩,Z1772,Z2384⟩,⟨⟨Z346,Z3272,Z346,Z346⟩,⟨(R u94 Z1138 94),Z3897,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1934,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R Z559 u73 73),Z3418,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1366,Z2075,(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z591,Z3455,Z591,Z591⟩,(R Z1415 u32 32),Z2143⟩,⟨⟨Z179,Z2986,Z179,Z179⟩,⟨Z747,Z3670,Z747,Z747⟩,(R u96 Z1589 96),Z2271⟩,⟨⟨Z288,Z3158,Z288,Z288⟩,⟨Z956,Z3830,Z956,Z956⟩,Z1818,Z2417⟩,⟨⟨(R Z404 u88 88),Z3307,(R Z404 u88 88),(R Z404 u88 88)⟩,(R Z1199 u88 88),Z1990,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z622,Z3524,Z622,Z622⟩,(R u96 Z1439 96),(R u41 Z2185 41)⟩,⟨⟨(R u1 Z195 1),Z3032,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z777,Z3704,Z777,Z777⟩,(R u96 Z1651 96),Z2337⟩,⟨⟨Z306,Z3211,Z306,Z306⟩,⟨(R u24 Z1008 24),Z3859,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z1866,(R Z2461 u40 40)⟩,⟨⟨Z498,Z3328,Z498,Z498⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2019,Z2637⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z671,Z3561,Z671,Z671⟩,(R u89 Z1491 89),Z2229⟩,⟨⟨(R u65 Z237 65),Z3066,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z809 96),Z3756,(R u96 Z809 96),(R u96 Z809 96)⟩,Z1750,Z2369⟩,⟨⟨Z331,Z3258,Z331,Z331⟩,⟨Z1071,Z3877,Z1071,Z1071⟩,(R Z1894 u33 33),Z2483⟩,⟨⟨Z531,Z3375,Z531,Z531⟩,(R u94 (R u89 Z1321 89) 94),Z2063,(R u49 Z2682 49)⟩⟩,⟨⟨⟨Z154,(R (R Z2890 u88 88) u118 118),Z154,Z154⟩,⟨(R u94 Z713 94),Z3632,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1553,Z2255⟩,⟨⟨Z264,Z3105,Z264,Z264⟩,⟨Z895,Z3782,Z895,Z895⟩,Z1782,Z2388⟩,⟨⟨Z354,Z3281,Z354,Z354⟩,⟨(R u24 Z1156 24),Z3903,(R u24 Z1156 24),(R u24 Z1156 24)⟩,(R Z1947 u40 40),(R u49 Z2525 49)⟩,⟨⟨(R Z564 u73 73),Z3428,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1371 89),Z2082,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2790,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z600,Z3462,Z600,Z600⟩,(R u96 Z1427 96),(R u105 Z2147 105)⟩,⟨⟨Z183,Z2999,Z183,Z183⟩,⟨Z755,Z3675,Z755,Z755⟩,Z1596,(R u41 Z2282 41)⟩,⟨⟨Z292,Z3175,Z292,Z292⟩,⟨Z968,Z3845,Z968,Z968⟩,(R Z1839 u40 40),Z2427⟩,⟨⟨Z471,Z3311,Z471,Z471⟩,(R u24 Z1207 24),(R Z1998 u40 40),Z2600⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2815,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z634,Z3542,Z634,Z634⟩,(R u25 Z1459 25),(R u105 Z2198 105)⟩,⟨⟨(R u1 Z207 1),Z3043,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z782,Z3710,Z782,Z782⟩,Z1724,Z2341⟩,⟨⟨Z310,Z3226,Z310,Z310⟩,⟨(R (R Z1038 u88 88) u116 116),Z3863,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R Z1870 u116 116),Z2465⟩,⟨⟨(R Z508 u73 73),Z3335,(R Z508 u73 73),(R Z508 u73 73)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2023,Z2641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2834,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z692 u30 30),Z3570,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u96 (R u94 Z1530 94) 96),Z2233⟩,⟨⟨Z247,Z3074,Z247,Z247⟩,⟨(R u96 Z813 96),Z3761,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1755,Z2373⟩,⟨⟨Z335,Z3262,Z335,Z335⟩,⟨(R Z1094 u81 81),Z3881,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1901,Z2487⟩,⟨⟨Z544,Z3393,Z544,Z544⟩,(R u25 Z1342 25),Z2067,(R u49 Z2692 49)⟩⟩,⟨⟨⟨Z158,Z2957,Z158,Z158⟩,⟨Z724,Z3639,Z724,Z724⟩,Z1571,Z2259⟩,⟨⟨Z269,Z3113,Z269,Z269⟩,⟨(R Z906 u17 17),Z3793,(R Z906 u17 17),(R Z906 u17 17)⟩,(R Z1789 u33 33),Z2392⟩,⟨⟨(R Z375 u40 40),Z3295,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1166,Z3910,Z1166,Z1166⟩,Z1957,(R u49 Z2530 49)⟩,⟨⟨Z569,Z3434,Z569,Z569⟩,(R u89 Z1381 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2748,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z580,Z3445,Z580,Z580⟩,Z1402,(R u41 Z2121 41)⟩,⟨⟨Z172,Z2965,Z172,Z172⟩,⟨Z737,Z3652,Z737,Z737⟩,(R u96 Z1582 96),Z2264⟩,⟨⟨Z281,Z3125,Z281,Z281⟩,⟨Z923,Z3821,Z923,Z923⟩,Z1800,Z2400⟩,⟨⟨Z390,(R u96 Z3300 96),Z390,Z390⟩,Z1190,Z1972,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z614,Z3493,Z614,Z614⟩,(R u96 Z1432 96),(R u105 Z2152 105)⟩,⟨⟨Z188,Z3009,Z188,Z188⟩,⟨Z770,Z3684,Z770,Z770⟩,(R u96 (R u94 Z1635 94) 96),(R u41 Z2294 41)⟩,⟨⟨Z298,(R Z3183 u30 30),Z298,Z298⟩,⟨Z982,Z3852,Z982,Z982⟩,Z1845,(R Z2434 u109 109)⟩,⟨⟨Z478,Z3321,Z478,Z478⟩,(R u24 Z1217 24),Z2004,(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z644 u9 9),Z3550,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u94 (R u89 Z1474 89) 94),(R u105 Z2209 105)⟩,⟨⟨(R u65 Z221 65),(R Z3051 u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z792,Z3718,Z792,Z792⟩,Z1730,Z2346⟩,⟨⟨Z319,Z3233,Z319,Z319⟩,⟨Z1050,Z3869,Z1050,Z1050⟩,Z1879,Z2470⟩,⟨⟨Z518,Z3341,Z518,Z518⟩,(R u25 Z1298 25),Z2028,Z2646⟩⟩,⟨⟨⟨Z147,(R u24 Z2847 24),Z147,Z147⟩,⟨Z702,Z3585,Z702,Z702⟩,(R u96 (R u94 Z1539 94) 96),Z2238⟩,⟨⟨Z256,Z3082,Z256,Z256⟩,⟨(R u96 Z819 96),Z3767,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1765,(R Z2379 u109 109)⟩,⟨⟨Z343,Z3267,Z343,Z343⟩,⟨(R u94 Z1126 94),Z3886,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1929,(R u113 Z2506 113)⟩,⟨⟨Z555,Z3412,Z555,Z555⟩,(R u25 Z1353 25),Z2072,Z2705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2752,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z587,Z3451,Z587,Z587⟩,Z1409,(R u41 Z2125 41)⟩,⟨⟨Z176,Z2983,Z176,Z176⟩,⟨Z742,Z3660,Z742,Z742⟩,(R u96 Z1586 96),Z2268⟩,⟨⟨Z285,Z3135,Z285,Z285⟩,⟨(R Z933 u81 81),Z3827,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1810,Z2414⟩,⟨⟨Z401,Z3304,Z401,Z401⟩,(R Z1196 u88 88),(R Z1976 u118 118),(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2802,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z618,Z3506,Z618,Z618⟩,Z1436,(R u41 Z2173 41)⟩,⟨⟨Z192,(R Z3025 u57 57),Z192,Z192⟩,⟨Z774,Z3699,Z774,Z774⟩,(R u96 (R u94 Z1644 94) 96),Z2331⟩,⟨⟨Z303,(R u94 Z3200 94),Z303,Z303⟩,⟨Z999,Z3856,Z999,Z999⟩,Z1859,Z2458⟩,⟨⟨(R Z484 u9 9),Z3325,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u25 Z1256 25),Z2016,Z2634⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z667 u73 73) u109 109),Z3557,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,(R u89 Z1484 89),Z2221⟩,⟨⟨(R u65 Z231 65),Z3056,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z806 96),Z3735,(R u96 Z806 96),(R u96 Z806 96)⟩,(R Z1736 u33 33),Z2366⟩,⟨⟨Z328,Z3237,Z328,Z328⟩,⟨(R Z1067 u17 17),Z3874,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1886,Z2478⟩,⟨⟨Z522,Z3366,Z522,Z522⟩,(R u89 Z1318 89),Z2060,Z2651⟩⟩,⟨⟨⟨Z151,Z2874,Z151,Z151⟩,⟨(R u94 Z707 94),Z3608,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u94 Z1543 94),Z2242⟩,⟨⟨Z261,(R Z3102 u116 116),Z261,Z261⟩,⟨(R u96 Z823 96),Z3774,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1773,Z2385⟩,⟨⟨Z348,Z3275,Z348,Z348⟩,⟨(R (R Z1144 u88 88) u118 118),Z3898,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,Z1943,Z2522⟩,⟨⟨(R Z560 u73 73),Z3424,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u89 Z1368 89),Z2076,(R u113 Z2724 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z593,Z3456,Z593,Z593⟩,(R Z1416 u32 32),(R u105 Z2144 105)⟩,⟨⟨Z180,Z2988,Z180,Z180⟩,⟨Z748,Z3671,Z748,Z748⟩,Z1593,Z2272⟩,⟨⟨Z289,Z3163,Z289,Z289⟩,⟨(R Z958 u17 17),Z3831,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1822,Z2418⟩,⟨⟨(R Z405 u88 88),(R u96 Z3308 96),(R Z405 u88 88),(R Z405 u88 88)⟩,(R u24 Z1202 24),Z1991,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z87,Z2806,Z87,Z87⟩,⟨Z627,Z3525,Z627,Z627⟩,Z1440,(R u41 Z2186 41)⟩,⟨⟨(R u1 Z199 1),Z3033,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z778,Z3706,Z778,Z778⟩,(R u96 (R Z1657 u88 88) 96),Z2338⟩,⟨⟨Z307,Z3222,Z307,Z307⟩,⟨Z1018,Z3860,Z1018,Z1018⟩,(R Z1867 u116 116),Z2462⟩,⟨⟨Z499,Z3330,Z499,Z499⟩,(R u89 Z1272 89),Z2020,Z2638⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z676,Z3564,Z676,Z676⟩,(R u89 Z1492 89),Z2230⟩,⟨⟨(R u65 Z238 65),Z3067,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z810,Z3758,Z810,Z810⟩,Z1751,Z2370⟩,⟨⟨Z332,Z3259,Z332,Z332⟩,⟨Z1072,Z3878,Z1072,Z1072⟩,(R Z1896 u33 33),Z2484⟩,⟨⟨(R Z536 u9 9),Z3384,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1322 89),Z2064,(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z155,(R (R Z2891 u88 88) u116 116),Z155,Z155⟩,⟨(R u94 Z714 94),Z3633,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1567,Z2256⟩,⟨⟨Z265,Z3107,Z265,Z265⟩,⟨Z902,Z3784,Z902,Z902⟩,Z1783,Z2389⟩,⟨⟨(R u24 Z356 24),Z3291,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1157 24),Z3907,(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R Z1948 u40 40),(R u49 Z2526 49)⟩,⟨⟨Z565,Z3430,Z565,Z565⟩,(R u89 Z1378 89),(R u41 Z2085 41),Z2737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2791,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z601,Z3463,Z601,Z601⟩,Z1428,(R u105 Z2148 105)⟩,⟨⟨Z184,Z3004,Z184,Z184⟩,⟨Z759,Z3679,Z759,Z759⟩,Z1597,(R u41 Z2283 41)⟩,⟨⟨Z293,Z3179,Z293,Z293⟩,⟨Z969,Z3847,Z969,Z969⟩,(R Z1840 u40 40),Z2428⟩,⟨⟨Z472,Z3317,Z472,Z472⟩,(R u24 Z1208 24),(R Z1999 u40 40),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z638,Z3543,Z638,Z638⟩,(R u25 Z1460 25),(R u105 Z2199 105)⟩,⟨⟨(R u1 Z211 1),Z3044,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z784,Z3712,Z784,Z784⟩,Z1725,Z2342⟩,⟨⟨Z315,Z3227,Z315,Z315⟩,⟨(R Z1039 u116 116),Z3864,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1871,Z2466⟩,⟨⟨(R Z509 u73 73),Z3337,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1288,Z2024,Z2642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z693,Z3575,Z693,Z693⟩,(R u94 Z1534 94),Z2234⟩,⟨⟨Z249,Z3075,Z249,Z249⟩,⟨Z814,Z3762,Z814,Z814⟩,Z1756,Z2375⟩,⟨⟨Z336,Z3263,Z336,Z336⟩,⟨Z1095,Z3882,Z1095,Z1095⟩,Z1913,(R u49 Z2490 49)⟩,⟨⟨Z545,Z3394,Z545,Z545⟩,(R u25 Z1343 25),Z2068,(R u49 Z2693 49)⟩⟩,⟨⟨⟨Z159,Z2958,Z159,Z159⟩,⟨Z727,Z3641,Z727,Z727⟩,Z1572,Z2260⟩,⟨⟨Z270,Z3114,Z270,Z270⟩,⟨(R Z907 u17 17),Z3794,(R Z907 u17 17),(R Z907 u17 17)⟩,(R Z1791 u33 33),Z2396⟩,⟨⟨Z381,Z3296,Z381,Z381⟩,⟨Z1174,Z3911,Z1174,Z1174⟩,Z1959,(R u49 Z2532 49)⟩,⟨⟨Z573,Z3436,Z573,Z573⟩,(R u89 Z1382 89),(R u105 Z2101 105),Z2744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2749,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z581,Z3446,Z581,Z581⟩,Z1403,(R u41 Z2122 41)⟩,⟨⟨Z173,Z2966,Z173,Z173⟩,⟨Z738,Z3653,Z738,Z738⟩,(R u96 Z1583 96),Z2265⟩,⟨⟨Z282,(R Z3130 u57 57),Z282,Z282⟩,⟨Z924,Z3823,Z924,Z924⟩,Z1801,Z2401⟩,⟨⟨Z394,Z3301,Z394,Z394⟩,Z1192,(R Z1973 u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2796,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z615,Z3495,Z615,Z615⟩,(R u96 Z1433 96),(R u105 Z2153 105)⟩,⟨⟨Z189,Z3016,Z189,Z189⟩,⟨Z771,Z3686,Z771,Z771⟩,(R u96 (R u94 Z1636 94) 96),(R u41 Z2295 41)⟩,⟨⟨Z299,(R Z3184 u30 30),Z299,Z299⟩,⟨(R Z986 u81 81),Z3853,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1846,Z2435⟩,⟨⟨(R Z480 u9 9),Z3322,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u24 Z1220 24),Z2011,(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2821,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z646,Z3551,Z646,Z646⟩,(R u94 (R u89 Z1478 89) 94),(R u105 Z2210 105)⟩,⟨⟨(R u65 Z225 65),Z3052,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z795,Z3719,Z795,Z795⟩,Z1731,Z2347⟩,⟨⟨Z320,Z3234,Z320,Z320⟩,⟨Z1058,Z3870,Z1058,Z1058⟩,Z1880,Z2473⟩,⟨⟨Z519,Z3349,Z519,Z519⟩,(R Z1314 u30 30),Z2057,Z2647⟩⟩,⟨⟨⟨Z148,(R u24 Z2853 24),Z148,Z148⟩,⟨(R u94 Z703 94),Z3586,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u96 (R u94 Z1540 94) 96),Z2239⟩,⟨⟨Z257,(R Z3099 u116 116),Z257,Z257⟩,⟨(R u96 Z820 96),Z3769,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1770,(R Z2380 u109 109)⟩,⟨⟨Z344,Z3269,Z344,Z344⟩,⟨Z1127,Z3893,Z1127,Z1127⟩,Z1930,(R u113 Z2507 113)⟩,⟨⟨Z557,Z3415,Z557,Z557⟩,(R u25 Z1354 25),Z2073,(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2753,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z588,Z3452,Z588,Z588⟩,Z1410,(R u41 Z2126 41)⟩,⟨⟨Z177,Z2984,Z177,Z177⟩,⟨Z745,Z3665,Z745,Z745⟩,(R u96 Z1587 96),Z2269⟩,⟨⟨Z286,(R (R Z3156 u109 109) u121 121),Z286,Z286⟩,⟨(R Z934 u81 81),Z3828,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1815 u97 97),Z2415⟩,⟨⟨(R Z402 u88 88),(R u96 Z3305 96),(R Z402 u88 88),(R Z402 u88 88)⟩,(R Z1197 u88 88),Z1977,(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2803,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z620,Z3521,Z620,Z620⟩,(R u96 Z1437 96),(R u41 Z2183 41)⟩,⟨⟨Z193,Z3030,Z193,Z193⟩,⟨Z775,Z3701,Z775,Z775⟩,(R u96 (R u94 Z1645 94) 96),Z2332⟩,⟨⟨Z304,(R u94 Z3203 94),Z304,Z304⟩,⟨(R u24 Z1006 24),Z3857,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1862,(R Z2459 u40 40)⟩,⟨⟨Z496,Z3326,Z496,Z496⟩,(R u25 Z1257 25),Z2017,Z2635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3559,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u89 Z1485 89),Z2223⟩,⟨⟨(R u65 Z232 65),Z3060,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z807,Z3738,Z807,Z807⟩,(R Z1737 u33 33),Z2367⟩,⟨⟨Z329,Z3245,Z329,Z329⟩,⟨(R Z1068 u17 17),Z3875,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1887,Z2479⟩,⟨⟨Z529,Z3370,Z529,Z529⟩,(R u94 (R u89 Z1319 89) 94),Z2061,Z2652⟩⟩,⟨⟨⟨Z152,(R (R (R Z2888 u88 88) u116 116) u118 118),Z152,Z152⟩,⟨(R u94 Z709 94),Z3613,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u94 Z1546 94),Z2243⟩,⟨⟨Z262,(R Z3103 u116 116),Z262,Z262⟩,⟨Z825,Z3776,Z825,Z825⟩,Z1774,Z2386⟩,⟨⟨Z352,Z3276,Z352,Z352⟩,⟨Z1148,Z3901,Z1148,Z1148⟩,(R Z1945 u40 40),(R u49 Z2523 49)⟩,⟨⟨(R Z561 u73 73),Z3425,(R Z561 u73 73),(R Z561 u73 73)⟩,(R u89 Z1369 89),Z2077,(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2787,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z594,Z3458,Z594,Z594⟩,(R u96 Z1425 96),(R u105 Z2145 105)⟩,⟨⟨Z181,(R Z2995 u121 121),Z181,Z181⟩,⟨Z749,Z3672,Z749,Z749⟩,Z1594,Z2273⟩,⟨⟨Z290,Z3164,Z290,Z290⟩,⟨(R Z960 u17 17),Z3832,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1828,Z2425⟩,⟨⟨Z459,(R u96 Z3309 96),Z459,Z459⟩,(R u24 Z1204 24),Z1993,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z88,Z2807,Z88,Z88⟩,⟨Z628,Z3528,Z628,Z628⟩,Z1444,Z2195⟩,⟨⟨(R u1 Z201 1),Z3034,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z779,Z3707,Z779,Z779⟩,Z1712,Z2339⟩,⟨⟨Z308,Z3223,Z308,Z308⟩,⟨Z1023,Z3861,Z1023,Z1023⟩,(R Z1868 u116 116),Z2463⟩,⟨⟨Z500,Z3331,Z500,Z500⟩,(R u89 Z1273 89),Z2021,Z2639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z680,Z3566,Z680,Z680⟩,(R u96 (R u94 Z1528 94) 96),Z2231⟩,⟨⟨(R u65 Z239 65),Z3068,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z811 96),Z3759,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1753,Z2371⟩,⟨⟨Z333,Z3260,Z333,Z333⟩,⟨Z1082,Z3879,Z1082,Z1082⟩,(R Z1897 u33 33),Z2485⟩,⟨⟨(R Z538 u9 9),Z3385,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1323 89),Z2065,(R u49 Z2687 49)⟩⟩,⟨⟨⟨Z156,(R (R (R Z2892 u88 88) u116 116) u118 118),Z156,Z156⟩,⟨(R u94 Z716 94),Z3635,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1568,Z2257⟩,⟨⟨Z266,Z3108,Z266,Z266⟩,⟨Z903,Z3789,Z903,Z903⟩,Z1784,Z2390⟩,⟨⟨(R u24 Z359 24),Z3292,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1158 24),Z3908,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R Z1950 u40 40),(R u49 Z2527 49)⟩,⟨⟨Z567,Z3432,Z567,Z567⟩,(R u89 Z1379 89),(R u41 Z2086 41),Z2738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2792,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z609,Z3464,Z609,Z609⟩,Z1429,(R u105 Z2149 105)⟩,⟨⟨Z185,Z3005,Z185,Z185⟩,⟨Z767,Z3680,Z767,Z767⟩,Z1598,(R u41 Z2287 41)⟩,⟨⟨Z294,(R Z3180 u30 30),Z294,Z294⟩,⟨Z970,Z3848,Z970,Z970⟩,(R Z1841 u40 40),(R Z2429 u109 109)⟩,⟨⟨Z474,Z3318,Z474,Z474⟩,(R u24 Z1211 24),(R Z2000 u40 40),(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2817,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z639 u9 9),Z3545,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1464 25),(R u105 Z2200 105)⟩,⟨⟨(R u1 Z212 1),Z3045,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z786,Z3713,Z786,Z786⟩,Z1726,Z2343⟩,⟨⟨Z316,Z3228,Z316,Z316⟩,⟨(R (R Z1040 u88 88) u116 116),Z3865,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,Z1873,Z2467⟩,⟨⟨(R Z510 u73 73),Z3338,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u25 Z1291 25),Z2025,Z2643⟩⟩,⟨⟨⟨Z139,Z2839,Z139,Z139⟩,⟨(R Z694 u30 30),Z3578,(R Z694 u30 30),(R Z694 u30 30)⟩,(R u94 Z1535 94),Z2235⟩,⟨⟨Z250,Z3076,Z250,Z250⟩,⟨(R u96 Z815 96),Z3763,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1757,(R Z2376 u109 109)⟩,⟨⟨Z340,Z3264,Z340,Z340⟩,⟨(R u24 Z1111 24),Z3883,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R Z1922 u97 97) u109 109),(R u49 Z2491 49)⟩,⟨⟨Z546,Z3395,Z546,Z546⟩,(R u25 Z1344 25),Z2069,(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z160,Z2959,Z160,Z160⟩,⟨Z728,Z3644,Z728,Z728⟩,Z1573,Z2261⟩,⟨⟨Z275,Z3115,Z275,Z275⟩,⟨Z920,Z3801,Z920,Z920⟩,Z1796,Z2397⟩,⟨⟨Z384,(R u96 Z3297 96),Z384,Z384⟩,⟨Z1186,Z3914,Z1186,Z1186⟩,Z1965,Z2548⟩,⟨⟨Z574,Z3437,Z574,Z574⟩,(R u89 Z1383 89),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)
