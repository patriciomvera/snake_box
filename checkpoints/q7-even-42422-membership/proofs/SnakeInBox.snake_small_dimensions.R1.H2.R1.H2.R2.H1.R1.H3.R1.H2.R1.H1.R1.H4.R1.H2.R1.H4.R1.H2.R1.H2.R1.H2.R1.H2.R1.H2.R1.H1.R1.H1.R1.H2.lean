import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507192090831) (lf 57349) (lf 57349)) (node (lf 101715094462601) (lf 3211559) (lf 101715094462601) (lf 101715094462601)) (lf 101717107875993) (lf 16577650887)) (node (node (lf 84122371432583) (lf 1117028512710705334) (lf 84122371432583) (lf 84122371432583)) (node (lf 52228882915351) (lf 3457359) (lf 52228882915351) (lf 52228882915351)) (lf 69823216705583) (lf 68725718605853)) (node (node (lf 95117487743115) (lf 69827243663423) (lf 95117487743115) (lf 95117487743115)) (node (lf 828755251310133384) (lf 3424633) (lf 828755251310133384) (lf 828755251310133384)) (lf 12101460469257547055112) (lf 9371954918371161194702)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (lf 450613) (lf 8191291231262545068174) (lf 66527500755017))) (node (node (node (lf 4630683653) (lf 9372022478413690945710) (lf 4630683653) (lf 4630683653)) (node (lf 50031738740763) (lf 3227955) (lf 50031738740763) (lf 50031738740763)) (lf 12819341499) (lf 66526963769417)) (node (node (lf 6198790635083801870468) (lf 136905775554745) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 122608365592731) (lf 3490139) (lf 122608365592731) (lf 122608365592731)) (lf 4228358201) (lf 123709890928845)) (node (node (lf 1171471) (lf 9445881521099197104318) (lf 1171471) (lf 1171471)) (node (lf 1053944578930204810) (lf 3473789) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 43435877294091) (lf 141302345490649)) (node (node (lf 99516071190661) (lf 3293453) (lf 99516071190661) (lf 99516071190661)) (lf 12685090997) (lf 123709085524113) (lf 8255266891))) (node (node (node (lf 2617319431) (lf 13724918087123332661300) (lf 2617319431) (lf 2617319431)) (node (lf 981886983818403978) (lf 3375425) (lf 981886983818403978) (lf 981886983818403978)) (lf 4094074925) (lf 136904298930377)) (node (node (lf 80396297311661228071944203) (lf 68727731871803) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 95119098552453) (lf 3506533) (lf 95119098552453) (lf 95119098552453)) (lf 1026937276964864197) (lf 53332690034767)) (node (node (lf 96216999387275) (lf 8658067569) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228243495) (lf 1425454) (lf 4228243495) (lf 4228243495)) (lf 1495245658989871172) (lf 1892581)) (node (node (lf 47830836371463) (lf 3227927) (lf 47830836371463) (lf 47830836371463)) (lf 4228309015) (lf 6241820693) (lf 16980517093))) (node (node (node (lf 7305658333200028598407) (lf 66528440279095) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 85837127663780156267462668) (lf 3375433) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 139100905906333) (lf 14967087323)) (node (node (lf 42334217674763) (lf 14020102025499227619420) (lf 42334217674763) (lf 42334217674763)) (node (lf 127004935774343) (lf 3457393) (lf 127004935774343) (lf 127004935774343)) (lf 127007486173319) (lf 123710025195727)) (node (node (lf 7600770206283894702214) (lf 1157564759124410592) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1071961176664227982) (lf 61029271330891) (lf 7986815079)) (node (node (lf 963870386419851398) (lf 3391773) (lf 963870386419851398) (lf 963870386419851398)) (lf 1515577) (lf 1761367) (lf 69826572574823)))) (node (node (node (node (lf 1106053) (lf 132507192058031) (lf 1106053) (lf 1106053)) (node (lf 972861642219094152) (lf 3522857) (lf 972861642219094152) (lf 972861642219094152)) (lf 136901614280873) (lf 53332287348809)) (node (node (lf 110511187370119) (lf 66528440393785) (lf 110511187370119) (lf 110511187370119)) (node (lf 52228882882575) (lf 3195219) (lf 52228882882575) (lf 52228882882575)) (lf 105015911243935) (lf 68725987057741)) (node (node (lf 95117487743109) (lf 115457138711704186634747998) (lf 95117487743109) (lf 95117487743109)) (node (lf 32438747504683) (lf 3539321) (lf 32438747504683) (lf 32438747504683)) (lf 110514274869385) (lf 9371954918370892693662)) (node (node (lf 46730922074117) (lf 3547567) (lf 46730922074117) (lf 46730922074117)) (lf 1499317) (lf 8781650092016033906830) (lf 66527500738633))) (node (node (node (lf 11074084997) (lf 17248952559) (lf 11074084997) (lf 11074084997)) (node (lf 10404369013426501148682) (lf 3522869) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 12819325083) (lf 123709622509769)) (node (node (lf 7379454317793767399558) (lf 1153058410315284696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 999903581552459926) (lf 3440993) (lf 999903581552459926) (lf 999903581552459926)) (lf 1056825) (lf 139103322218653)) (node (node (lf 43431850270727) (lf 70927023841401) (lf 43431850270727) (lf 43431850270727)) (node (lf 11068316684945203691532) (lf 3383707) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12175328519692063694858) (lf 141302345474257)) (node (node (lf 117110136348821) (lf 3408145) (lf 117110136348821) (lf 117110136348821)) (lf 12685058213) (lf 8265082710607389065360) (lf 2056427))) (node (node (node (lf 2617434119) (lf 139104933028021) (lf 2617434119) (lf 2617434119)) (node (lf 33537051025429) (lf 3506497) (lf 33537051025429) (lf 33537051025429)) (lf 8389107757) (lf 9150593986187843240136)) (node (node (lf 13624254603) (lf 13946297033705294348346) (lf 13624254603) (lf 13624254603)) (node (lf 125905692565637) (lf 3211625) (lf 125905692565637) (lf 125905692565637)) (lf 47834058006599) (lf 69825498701911)) (node (node (lf 113809185431687) (lf 8657969249) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585063) (lf 1835104) (lf 61027123585063) (lf 61027123585063)) (lf 12249052438445024641036) (lf 1876069)) (node (node (lf 10256777044238889312262) (lf 3408153) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 93696104730989123407757334) (lf 102762974726248130400518164) (lf 16980517037))) (node (node (node (lf 40133852209159) (lf 69826975031351) (lf 40133852209159) (lf 40133852209159)) (node (lf 121506572230797) (lf 3539273) (lf 121506572230797) (lf 121506572230797)) (lf 1135011022027194524) (lf 14967070923)) (node (node (lf 42333143965709) (lf 14020102025498824769596) (lf 42333143965709) (lf 42333143965709)) (node (lf 1035927981531652230) (lf 3178869) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1646665) (lf 140202833862871)) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (lf 3154452497) (lf 61028197523471) (lf 7986798663)) (node (node (lf 48929945346069) (lf 3522845) (lf 48929945346069) (lf 48929945346069)) (lf 31339772715033) (lf 6376054807) (lf 62129856700463)))) (node (node (node (node (lf 1089541) (lf 140203773485263) (lf 1089541) (lf 1089541)) (node (lf 972878684850651272) (lf 3326251) (lf 972878684850651272) (lf 972878684850651272)) (lf 1531963) (lf 48934106505241)) (node (node (lf 110510650499205) (lf 66528306077753) (lf 110510650499205) (lf 110510650499205)) (node (lf 10551960965571011592206) (lf 3342675) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 140200551833775) (lf 51132995575837)) (node (node (lf 112711552868493) (lf 115457138711701987074490430) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994736881380184383498) (lf 3244411) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 7969930299079227113608) (lf 1585320401457348696)) (node (node (lf 10182836931263069331460) (lf 3424519) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1482805) (lf 132506252353743) (lf 66528037642281))) (node (node (node (lf 13221601413) (lf 140753663541456) (lf 13221601413) (lf 13221601413)) (node (lf 102814874558603) (lf 3211577) (lf 102814874558603) (lf 102814874558603)) (lf 16845856923) (lf 119311441666201)) (node (node (lf 1812045835) (lf 1153058410315055288) (lf 1812045835) (lf 1812045835)) (node (lf 1351717) (lf 3539297) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 139103053652125)) (node (node (lf 43432789794827) (lf 8658083961) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915460059277) (lf 3506559) (lf 103915460059277) (lf 103915460059277)) (lf 1053962173398221003) (lf 1153045214564942040)) (node (node (lf 1237015) (lf 3178773) (lf 1237015) (lf 1237015)) (lf 16443154597) (lf 185823505596500) (lf 16040943819))) (node (node (node (lf 10134560903) (lf 1135043461982617780) (lf 10134560903) (lf 10134560903)) (node (lf 51131384569883) (lf 3227973) (lf 51131384569883) (lf 51131384569883)) (lf 68723570745373) (lf 1794139)) (node (node (lf 11476885643) (lf 140204713140411) (lf 11476885643) (lf 11476885643)) (node (lf 10846928735012546469894) (lf 3506539) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12027736550504451858438) (lf 69825498701855)) (node (node (lf 96217938911371) (lf 141304358969585) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 2080894) (lf 131403384971431) (lf 131403384971431)) (lf 121510062301381) (lf 13134604255219358924836)) (node (node (lf 118208171548823) (lf 3522841) (lf 118208171548823) (lf 118208171548823)) (lf 16577405111) (lf 14564368533) (lf 16980222125))) (node (node (node (lf 22541666164741) (lf 140204444672215) (lf 22541666164741) (lf 22541666164741)) (node (lf 990878240020267148) (lf 3375437) (lf 990878240020267148) (lf 990878240020267148)) (lf 8523341883) (lf 16846119067)) (node (node (lf 42334217674757) (lf 139105067049149) (lf 42334217674757) (lf 42334217674757)) (node (lf 7046766601) (lf 3342709) (lf 7046766601) (lf 7046766601)) (lf 57730333745223) (lf 140202833862815)) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (lf 368681) (lf 12322920480632667160590) (lf 16040911047)) (node (node (lf 48932092846101) (lf 3473695) (lf 48932092846101) (lf 48932092846101)) (lf 8120639541) (lf 103367511432038939215052822) (lf 69826438291535)))) (node (node (node (node (lf 4630585349) (lf 140203773452463) (lf 4630585349) (lf 4630585349)) (node (lf 50029859676187) (lf 3211569) (lf 50029859676187) (lf 50029859676187)) (lf 8254906427) (lf 53332287332377)) (node (node (lf 92919001391241) (lf 113643749955258445950812216) (lf 92919001391241) (lf 92919001391241)) (node (lf 87421577519247) (lf 3539287) (lf 87421577519247) (lf 87421577519247)) (lf 1144019321196298414) (lf 123709890977949)) (node (node (lf 7526974222789667537028) (lf 140204310257855) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204361732267) (lf 3375485) (lf 129204361732267) (lf 129204361732267)) (lf 972891882211803272) (lf 1585337444088905816)) (node (node (lf 10182981059645553156100) (lf 3457291) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 4094074901) (lf 132506252353741) (lf 108807751456828358694338600))) (node (node (node (lf 7231862348606289805445) (lf 68727597867061) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 120407194820747) (lf 3211583) (lf 120407194820747) (lf 120407194820747)) (lf 4094124061) (lf 123709622493337)) (node (node (lf 5033287691) (lf 69827377979483) (lf 5033287691) (lf 5033287691)) (node (lf 10773348923201055662084) (lf 3309923) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 112713432342661) (lf 9298167940976811278492)) (node (node (lf 43433863667727) (lf 70926889590897) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684992677) (lf 1277980) (lf 12684992677) (lf 12684992677)) (lf 51132458688581) (lf 843877)) (node (node (lf 30238247673863) (lf 3293461) (lf 30238247673863) (lf 30238247673863)) (lf 4228325431) (lf 14631485652) (lf 16175161549))) (node (node (node (lf 11208351879) (lf 69827109511271) (lf 11208351879) (lf 11208351879)) (node (lf 10478020865789331144716) (lf 3211591) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 139100906021021) (lf 8255135819)) (node (node (lf 1155085) (lf 2072701) (lf 1155085) (lf 1155085)) (node (lf 100617059377319) (lf 3285391) (lf 100617059377319) (lf 100617059377319)) (lf 113812943986823) (lf 69825364418639)) (node (node (lf 113810124955783) (lf 141304224751841) (lf 113810124955783) (lf 113810124955783)) (lf 855780147877691534) (lf 1695823) (lf 16443547813)) (node (node (lf 100615985488007) (lf 3277083) (lf 100615985488007) (lf 100615985488007)) (lf 12282290327) (lf 16443416773) (lf 1135039062795190444))) (node (node (node (lf 40134926016521) (lf 136905775308983) (lf 40134926016521) (lf 40134926016521)) (node (lf 990895282651824268) (lf 3539277) (lf 990895282651824268) (lf 990895282651824268)) (lf 4228243487) (lf 68725987057755)) (node (node (lf 81000834017446539126980612) (lf 9445872513900345000124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716168319113) (lf 3309943) (lf 101716168319113) (lf 101716168319113)) (lf 48933166948361) (lf 140202699579599)) (node (node (lf 936828446616682632) (lf 3318163) (lf 936828446616682632) (lf 936828446616682632)) (lf 335889) (lf 131405666967755) (lf 15503777959)) (node (node (lf 10330573028832560988168) (lf 3227941) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 3825541145) (lf 14564384919) (lf 110621361578709332567834670))))) (node (node (node (node (node (lf 90117) (lf 132507192090799) (lf 90117) (lf 90117)) (node (lf 119307280507017) (lf 3260711) (lf 119307280507017) (lf 119307280507017)) (lf 136901614297257) (lf 14430036119)) (node (node (lf 92918464454791) (lf 1144050110474928310) (lf 92918464454791) (lf 92918464454791)) (node (lf 34636696870927) (lf 3490127) (lf 34636696870927) (lf 34636696870927)) (lf 69823216672799) (lf 53332555767885)) (node (node (lf 112709673787531) (lf 69827243532351) (lf 112709673787531) (lf 112709673787531)) (node (lf 101166412513416) (lf 3449251) (lf 101166412513416) (lf 101166412513416)) (lf 12101532526851584983048) (lf 8265145767599913156766)) (node (node (lf 15944596496389) (lf 3457285) (lf 15944596496389) (lf 15944596496389)) (lf 483381) (lf 8781587041621250719886) (lf 57731273269289))) (node (node (node (lf 78582687194285503361908741) (lf 1974385) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10404224882845128286218) (lf 3277107) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 12685107355) (lf 53332287234073)) (node (node (lf 7379382255801213173892) (lf 141303956299961) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122608365592727) (lf 3318163) (lf 122608365592727) (lf 122608365592727)) (lf 516157) (lf 139103322218709)) (node (node (lf 17043571204107) (lf 9445881518900173848766) (lf 17043571204107) (lf 17043571204107)) (node (lf 1053944579064422538) (lf 3506557) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 58829979623499) (lf 141302345490641)) (node (node (lf 117110136316053) (lf 3244303) (lf 117110136316053) (lf 117110136316053)) (lf 12416622757) (lf 132505178546321) (lf 7181262891))) (node (node (node (lf 4764803079) (lf 13724936101521842143284) (lf 4764803079) (lf 4764803079)) (node (lf 981886983952621706) (lf 3408193) (lf 981886983952621706) (lf 981886983952621706)) (lf 4094074909) (lf 123709622395033)) (node (node (lf 9597722763) (lf 69827243630683) (lf 9597722763) (lf 9597722763)) (node (lf 125905692598437) (lf 3359079) (lf 125905692598437) (lf 125905692598437)) (lf 1026932878649892996) (lf 69825498701915)) (node (node (lf 113809185431691) (lf 8658067553) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228243471) (lf 1638472) (lf 4228243471) (lf 4228243471)) (lf 12249052438445024641036) (lf 1925349)) (node (node (lf 47832447049751) (lf 3277079) (lf 47832447049751) (lf 47832447049751)) (lf 7986470967) (lf 7852433477) (lf 16175112397))) (node (node (node (lf 1122313) (lf 66528440148023) (lf 1122313) (lf 1122313)) (node (lf 10478164998020038557708) (lf 3408201) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1135011022429913260) (lf 14832853195)) (node (node (lf 15944059559941) (lf 14020102025499227619388) (lf 15944059559941) (lf 15944059559941)) (node (lf 127005875364007) (lf 3482023) (lf 127005875364007) (lf 127005875364007)) (lf 963883583378350214) (lf 140202833862875)) (node (node (lf 7600842263877932630150) (lf 1157564759124345056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 385069) (lf 52232104534031) (lf 7047274567)) (node (node (lf 1253401) (lf 3440925) (lf 1253401) (lf 1253401)) (lf 3825655849) (lf 6376071255) (lf 62129856897103)))) (node (node (node (node (lf 1138821) (lf 140203907735759) (lf 1138821) (lf 1138821)) (node (lf 972878684850667668) (lf 3244331) (lf 972878684850667668) (lf 972878684850667668)) (lf 136901614280857) (lf 66526963769431)) (node (node (lf 110512261111943) (lf 66528440295481) (lf 110512261111943) (lf 110512261111943)) (node (lf 52231030431767) (lf 3227987) (lf 52231030431767) (lf 52231030431767)) (lf 140200551866543) (lf 53332555702301)) (node (node (lf 112709673787525) (lf 115457138711704186634747966) (lf 112709673787525) (lf 112709673787525)) (node (lf 32438613270539) (lf 3162491) (lf 32438613270539) (lf 32438613270539)) (lf 119310502125705) (lf 9371950412022486253726)) (node (node (lf 46732801155093) (lf 3358983) (lf 46732801155093) (lf 46732801155093)) (lf 1532085) (lf 114912858316945) (lf 66527500738601))) (node (node (node (lf 13221568645) (lf 16175194321) (lf 13221568645) (lf 13221568645)) (node (lf 87421711769739) (lf 3359031) (lf 87421711769739) (lf 87421711769739)) (lf 16845889723) (lf 136904298930391)) (node (node (lf 7379454317793767399556) (lf 1153058410315284664) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 999903581552459918) (lf 3473761) (lf 999903581552459918) (lf 999903581552459918)) (lf 1441222253663977528) (lf 139103053717709)) (node (node (lf 25840603766799) (lf 70927023841393) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460059301) (lf 3408255) (lf 103915460059301) (lf 103915460059301)) (lf 129207314800843) (lf 141302345441489)) (node (node (lf 954862087519273109) (lf 3440913) (lf 954862087519273109) (lf 954862087519273109)) (lf 12685058197) (lf 712789) (lf 1925323))) (node (node (node (lf 4764917767) (lf 136905641205941) (lf 4764917767) (lf 4764917767)) (node (lf 51129237069845) (lf 3522881) (lf 51129237069845) (lf 51129237069845)) (lf 8389107741) (lf 8265118743802991411352)) (node (node (lf 10403045515) (lf 13946306040904549089338) (lf 10403045515) (lf 10403045515)) (node (lf 1026919682362613892) (lf 3359083) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 56630151028807) (lf 53332690001951)) (node (node (lf 96217938927759) (lf 141304359002361) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 1966192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1495245658989821964) (lf 7852597349)) (node (node (lf 10256777044239291965446) (lf 3424537) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12819308727) (lf 14832836821) (lf 16174915757))) (node (node (node (lf 40134925950983) (lf 13798705064517816729654) (lf 40134925950983) (lf 40134925950983)) (node (lf 121508719730843) (lf 3244363) (lf 121508719730843) (lf 121508719730843)) (lf 1564735) (lf 16846151899)) (node (node (lf 42334217707533) (lf 16980599029) (lf 42334217707533) (lf 42334217707533)) (node (lf 1384489) (lf 3228021) (lf 1384489) (lf 1384489)) (lf 48933166964805) (lf 123710025162911)) (node (node (lf 1140973577) (lf 3195139) (lf 1140973577) (lf 1140973577)) (lf 7583686697) (lf 61029271330831) (lf 6912794663)) (node (node (lf 31337759301641) (lf 3359007) (lf 31337759301641) (lf 31337759301641)) (lf 66524279136281) (lf 7986667591) (lf 69826438324303)))) (node (node (node (node (lf 872488965) (lf 140203773485231) (lf 872488965) (lf 872488965)) (node (lf 1269787) (lf 3391789) (lf 1269787) (lf 1269787)) (lf 4094124059) (lf 66526426882073)) (node (node (lf 92919001325701) (lf 66528305946681) (lf 92919001325701) (lf 92919001325701)) (node (lf 10551960982613777399830) (lf 3391829) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 140200551833759) (lf 68725718556701)) (node (node (lf 95118293049477) (lf 141304358953151) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736881380318601226) (lf 3277179) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 936859236700815496) (lf 12987084341976450695256)) (node (node (lf 10182981046451145187332) (lf 3457287) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 4094107701) (lf 123709085573265) (lf 66527500509225))) (node (node (node (lf 11074183301) (lf 2007157) (lf 11074183301) (lf 11074183301)) (node (lf 120407060603019) (lf 3359035) (lf 120407060603019) (lf 120407060603019)) (lf 9224227824150619963546) (lf 136903762043033)) (node (node (lf 2885787659) (lf 1153058410180837560) (lf 2885787659) (lf 2885787659)) (node (lf 55528894308389) (lf 3162467) (lf 55528894308389) (lf 55528894308389)) (lf 42336097181701) (lf 9298167940976811344076)) (node (node (lf 43433863536651) (lf 70927023743073) (lf 43433863536651) (lf 43433863536651)) (node (lf 12684992683) (lf 3539327) (lf 12684992683) (lf 12684992683)) (lf 1053962173263995018) (lf 1153045214564942032)) (node (node (lf 17044108140551) (lf 3195157) (lf 17044108140551) (lf 17044108140551)) (lf 16443154581) (lf 1761493) (lf 16846250155))) (node (node (node (lf 11208302727) (lf 1117027413064843444) (lf 11208302727) (lf 11208302727)) (node (lf 33537050976269) (lf 3260741) (lf 33537050976269) (lf 33537050976269)) (lf 95509714816837451367415836) (lf 8255152219)) (node (node (lf 13624369291) (lf 140204578660539) (lf 13624369291) (lf 13624369291)) (node (lf 10847144912193109426215) (lf 3162479) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 12027736550504854511622) (lf 69825364451407)) (node (node (lf 113810124955787) (lf 141304358969569) (lf 113810124955787) (lf 113810124955787)) (lf 105015105872015) (lf 14832771277) (lf 2007269)) (node (node (lf 100615582834823) (lf 3162395) (lf 100615582834823) (lf 100615582834823)) (lf 12819292327) (lf 14832804037) (lf 1135039063198040268))) (node (node (node (lf 40133852209157) (lf 140204444672183) (lf 40133852209157) (lf 40133852209157)) (node (lf 990895282651873428) (lf 3391821) (lf 990895282651873428) (lf 990895282651873428)) (lf 4228309039) (lf 9224371956933029609626)) (node (node (lf 42334217805837) (lf 141304224522429) (lf 42334217805837) (lf 42334217805837)) (node (lf 89464347826474012186542088) (lf 3211639) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 48933166964745) (lf 140202699612367)) (node (node (lf 114908697059469) (lf 3260675) (lf 114908697059469) (lf 114908697059469)) (lf 7583670313) (lf 12322920488879339945998) (lf 16040911015)) (node (node (lf 10330428896601853558792) (lf 3490079) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638497305) (lf 14967054551) (lf 69826438291503)))) (node (node (node (node (lf 1409392645) (lf 131407143362735) (lf 1409392645) (lf 1409392645)) (node (lf 50029725442059) (lf 3260721) (lf 50029725442059) (lf 50029725442059)) (lf 3959775259) (lf 66526426865737)) (node (node (lf 110511187435657) (lf 113643749955258445145505848) (lf 110511187435657) (lf 110511187435657)) (node (lf 122606218076311) (lf 3359067) (lf 122606218076311) (lf 122606218076311)) (lf 1144019321196298398) (lf 139103053766861)) (node (node (lf 7527046286980976582794) (lf 9445881521099734106334) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102815948431499) (lf 3391869) (lf 102815948431499) (lf 102815948431499)) (lf 1663051) (lf 123710025212113)) (node (node (lf 86321931657349) (lf 3178765) (lf 86321931657349) (lf 86321931657349)) (lf 7852236853) (lf 123709085556881) (lf 1925227))) (node (node (node (lf 1105927) (lf 66528306044981) (lf 1105927) (lf 1105927)) (node (lf 120409073901723) (lf 3244351) (lf 120409073901723) (lf 120409073901723)) (lf 8389107771) (lf 136903762026697)) (node (node (lf 2885902347) (lf 69827377979451) (lf 2885902347) (lf 2885902347)) (node (lf 10773348927599102173188) (lf 3342691) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 81604190059559036492267526) (lf 70926889590881) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11611185293) (lf 1294366) (lf 11611185293) (lf 11611185293)) (lf 42336231399437) (lf 876645)) (node (node (lf 47830433718279) (lf 3326229) (lf 47830433718279) (lf 47830433718279)) (lf 3825655831) (lf 1744981) (lf 16175161517))) (node (node (node (lf 13355835527) (lf 69827109511255) (lf 13355835527) (lf 13355835527)) (node (lf 10478164980977407000588) (lf 3260743) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 103915996946589) (lf 6107521051)) (node (node (lf 42332338626571) (lf 68727732084797) (lf 42332338626571) (lf 42332338626571)) (node (lf 96218610196615) (lf 3375473) (lf 96218610196615) (lf 96218610196615)) (lf 118210990497927) (lf 52232641437727)) (node (node (lf 113811198697607) (lf 141304224686305) (lf 113811198697607) (lf 113811198697607)) (lf 1071961176664260774) (lf 52232104534087) (lf 15369543845)) (node (node (lf 118208171532423) (lf 3293467) (lf 118208171532423) (lf 118208171532423)) (lf 16577388711) (lf 14295802005) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 140204310323415) (lf 40134926082057) (lf 40134926082057)) (node (lf 1302559) (lf 3359055) (lf 1302559) (lf 1302559)) (lf 8523341871) (lf 53332555816989)) (node (node (lf 81000834017453136196747268) (lf 2089087) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 828755251310133384) (lf 3342711) (lf 828755251310133384) (lf 828755251310133384)) (lf 57729259970569) (lf 122609976598687)) (node (node (lf 114358941237388) (lf 3326211) (lf 114358941237388) (lf 114358941237388)) (lf 925737) (lf 122609439662223) (lf 1108016365720617126)) (node (node (lf 10330573028832560971784) (lf 3260709) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8120639529) (lf 14967038151) (lf 110620845065368920025317422))))) (node (node (node (node (node (lf 90119) (lf 140203907735783) (lf 90119) (lf 90119)) (node (lf 101715094446217) (lf 3309863) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 16577650839)) (node (node (lf 110510650499207) (lf 2039929) (lf 110510650499207) (lf 110510650499207)) (node (lf 52231030431771) (lf 3539279) (lf 52231030431771) (lf 52231030431771)) (lf 69823216607263) (lf 68725987057749)) (node (node (lf 95118293049483) (lf 69826975227999) (lf 95118293049483) (lf 95118293049483)) (node (lf 101166412497032) (lf 3473785) (lf 101166412497032) (lf 101166412497032)) (lf 12101532535098123534344) (lf 9371954918371161194654)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 483383) (lf 8781650092566125297806) (lf 66528037642341))) (node (node (node (lf 9463472261) (lf 7584211049) (lf 9463472261) (lf 9463472261)) (node (lf 10404368998033204142090) (lf 3309875) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 16845873339) (lf 66526963769369)) (node (node (lf 7379454313395251101828) (lf 136905775325369) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855771350710796430) (lf 3375457) (lf 855771350710796430) (lf 855771350710796430)) (lf 516153) (lf 123709890928797)) (node (node (lf 43431850270731) (lf 9408965512754617893054) (lf 43431850270731) (lf 43431850270731)) (node (lf 1417261) (lf 3539325) (lf 1417261) (lf 1417261)) (lf 50032947060747) (lf 123709890961617)) (node (node (lf 99516339626117) (lf 3293455) (lf 99516339626117) (lf 99516339626117)) (lf 12416622741) (lf 132506252353681) (lf 13355992209000575352874))) (node (node (node (lf 1543626759) (lf 139104933028069) (lf 1543626759) (lf 1543626759)) (node (lf 1286173) (lf 3440961) (lf 1286173) (lf 1286173)) (lf 8389107765) (lf 136904298930329)) (node (node (lf 10403029131) (lf 69827243630651) (lf 10403029131) (lf 10403029131)) (node (lf 99517145063557) (lf 3539303) (lf 99517145063557) (lf 99517145063557)) (lf 1026937276964839556) (lf 53332690034719)) (node (node (lf 87420906365063) (lf 8658034801) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600047) (lf 1671244) (lf 7449600047) (lf 7449600047)) (lf 1495237412451287052) (lf 1925351)) (node (node (lf 47832446984199) (lf 3293463) (lf 47832446984199) (lf 47832446984199)) (lf 3691307031) (lf 5704818709) (lf 16175112365))) (node (node (node (lf 13745036271623) (lf 69826975162455) (lf 13745036271623) (lf 13745036271623)) (node (lf 86322065875085) (lf 3424585) (lf 86322065875085) (lf 86322065875085)) (lf 1135011022429913244) (lf 16846135515)) (node (node (lf 42332338626565) (lf 114852675792889672658288700) (lf 42332338626565) (lf 42332338626565)) (node (lf 127005338427527) (lf 3506545) (lf 127005338427527) (lf 127005338427527)) (lf 1035945575462789254) (lf 123710025195679)) (node (node (lf 7600842271574514024582) (lf 1157563659344281824) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 3154485265) (lf 61028197556239) (lf 7047274535)) (node (node (lf 13745439023113) (lf 3473693) (lf 13745439023113) (lf 13745439023113)) (lf 3825655833) (lf 7986683991) (lf 69826572574799)))) (node (node (node (node (lf 1138823) (lf 140203907735727) (lf 1138823) (lf 1138823)) (node (lf 7969822186296669536392) (lf 3260715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 53332287348761)) (node (node (lf 84122371432581) (lf 66528440164409) (lf 84122371432581) (lf 84122371432581)) (node (lf 52231030431759) (lf 3277139) (lf 52231030431759) (lf 52231030431759)) (lf 140200551866527) (lf 68725987057693)) (node (node (lf 95118293082253) (lf 115457138711704186634616894) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994520702001000833034) (lf 3187075) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 119311039013001) (lf 1843297)) (node (node (lf 29139004465157) (lf 3383707) (lf 29139004465157) (lf 29139004465157)) (lf 1532087) (lf 132505178595529) (lf 57731139051561))) (node (node (node (lf 10000375941) (lf 141303419363537) (lf 10000375941) (lf 10000375941)) (node (lf 102815008792731) (lf 3424567) (lf 102815008792731) (lf 102815008792731)) (lf 12550758555) (lf 123709622509721)) (node (node (lf 1138699) (lf 9445854497302812229816) (lf 1138699) (lf 1138699)) (node (lf 999903581552427150) (lf 3490145) (lf 999903581552427150) (lf 999903581552427150)) (lf 1613893) (lf 121510330736797)) (node (node (lf 43432789811215) (lf 70927023841377) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119232770189) (lf 3441023) (lf 95119232770189) (lf 95119232770189)) (lf 120410416439435) (lf 9445746397716005191888)) (node (node (lf 954862087250813060) (lf 3457297) (lf 954862087250813060) (lf 954862087250813060)) (lf 16443220149) (lf 745557) (lf 1925291))) (node (node (node (lf 79187223900077411688054791) (lf 136905641074869) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 33537051025421) (lf 3547567) (lf 33537051025421) (lf 33537051025421)) (lf 33538661785629) (lf 9150593986187843240088)) (node (node (lf 11476787339) (lf 140204713140459) (lf 11476787339) (lf 11476787339)) (node (lf 1026919682631049348) (lf 3391851) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 43435608825863) (lf 69825498701903)) (node (node (lf 113810124972175) (lf 141304359002353) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904807) (lf 2031736) (lf 105015105904807) (lf 105015105904807)) (lf 14027432139) (lf 7047258181)) (node (node (lf 87421443301511) (lf 3473689) (lf 87421443301511) (lf 87421443301511)) (lf 12416639143) (lf 14564368581) (lf 16980418733))) (node (node (node (lf 13745036271621) (lf 13798732086115580952630) (lf 13745036271621) (lf 13745036271621)) (node (lf 103914386137229) (lf 3293515) (lf 103914386137229) (lf 103914386137229)) (lf 4228341807) (lf 14967070875)) (node (node (lf 24740957888517) (lf 139105067245789) (lf 24740957888517) (lf 24740957888517)) (node (lf 3825541129) (lf 3277173) (lf 3825541129) (lf 3825541129)) (lf 57729259987013) (lf 140202833862863)) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (lf 385041) (lf 12322920488879339946054) (lf 108203214782563847118569510)) (node (node (lf 48932092846103) (lf 3408159) (lf 48932092846103) (lf 48932092846103)) (lf 3825639465) (lf 5839052823) (lf 69826438324271)))) (node (node (node (node (lf 1409359877) (lf 131407411798191) (lf 1409359877) (lf 1409359877)) (node (lf 17044376608779) (lf 3522863) (lf 17044376608779) (lf 17044376608779)) (lf 8254890043) (lf 53332287332425)) (node (node (lf 110511187370117) (lf 113643749955258445950943320) (lf 110511187370117) (lf 110511187370117)) (node (lf 10551960982613777399822) (lf 3359063) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 140200551768223) (lf 68725718491165)) (node (node (lf 112711552966797) (lf 141304358756543) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 3309947) (lf 102816082665643) (lf 102816082665643)) (lf 972888033719779464) (lf 1585337444088922204)) (node (node (lf 10182981059645553180693) (lf 3178761) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 3825639445) (lf 132505178595473) (lf 108807751488355205487820840))) (node (node (node (lf 13221666949) (lf 68727597867109) (lf 13221666949) (lf 13221666949)) (node (lf 120409073885339) (lf 3391803) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 123709622493385)) (node (node (lf 5033271307) (lf 2056315) (lf 5033271307) (lf 5033271307)) (node (lf 10773132750418941878276) (lf 3195235) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 11953940565910847266820) (lf 8265136760400524181660)) (node (node (lf 25840603750407) (lf 8658083953) (lf 25840603750407) (lf 25840603750407)) (node (lf 11611234445) (lf 1179664) (lf 11611234445) (lf 11611234445)) (lf 1053962173398212746) (lf 1153045214564909264)) (node (node (lf 30238650343447) (lf 3227925) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424645268) (lf 1794261) (lf 15772246187))) (node (node (node (lf 13355786375) (lf 1135041811574325428) (lf 13355786375) (lf 13355786375)) (node (lf 51129237020685) (lf 3293509) (lf 51129237020685) (lf 51129237020685)) (lf 103916399599773) (lf 6241869851)) (node (node (lf 13624500363) (lf 1135045110511911098) (lf 13624500363) (lf 13624500363)) (node (lf 10847144907794660253702) (lf 3211631) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 118211393167559) (lf 52232909873183)) (node (node (lf 113811198697611) (lf 141304358904033) (lf 113811198697611) (lf 113811198697611)) (lf 131404458746023) (lf 13758931085) (lf 1876165)) (node (node (lf 118207768879239) (lf 3195163) (lf 118207768879239) (lf 118207768879239)) (lf 12819292311) (lf 16443482325) (lf 1135039063197843628))) (node (node (node (lf 40134925950981) (lf 136905775440087) (lf 40134925950981) (lf 40134925950981)) (node (lf 990895282651873420) (lf 3440973) (lf 990895282651873420) (lf 990895282651873420)) (lf 4228309023) (lf 1810525)) (node (node (lf 80999653353768227677749252) (lf 16980549853) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92919941079177) (lf 3252619) (lf 92919941079177) (lf 92919941079177)) (lf 57729259986953) (lf 122610245034143)) (node (node (lf 114908697059465) (lf 3285391) (lf 114908697059465) (lf 114908697059465)) (lf 368657) (lf 12322920488879339913230) (lf 16577781959)) (node (node (lf 10330573011789929414664) (lf 3522847) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 66524279119913) (lf 14564384967) (lf 61029808201775)))) (node (node (node (node (lf 4630618117) (lf 140203773255855) (lf 4630618117) (lf 4630618117)) (node (lf 32437673615371) (lf 3162419) (lf 32437673615371) (lf 32437673615371)) (lf 8254873627) (lf 48933972287513)) (node (node (lf 110512261177481) (lf 113643749955257345633878072) (lf 110512261177481) (lf 110512261177481)) (node (lf 105014032031887) (lf 3391835) (lf 105014032031887) (lf 105014032031887)) (lf 1144019321196232862) (lf 121510733389981)) (node (node (lf 7527046286980775231620) (lf 9445881521099734106302) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204227498123) (lf 3416479) (lf 129204227498123) (lf 129204227498123)) (lf 50033081294923) (lf 141302345490653)) (node (node (lf 99516339658901) (lf 3195149) (lf 99516339658901) (lf 99516339658901)) (lf 7852171285) (lf 132505178579089) (lf 8255299691))) (node (node (node (lf 1006706695) (lf 68727329300565) (lf 1006706695) (lf 1006706695)) (node (lf 981871590655615114) (lf 3277119) (lf 981871590655615114) (lf 981871590655615114)) (lf 33539064438813) (lf 119311307448473)) (node (node (lf 5033385995) (lf 68727732002907) (lf 5033385995) (lf 5033385995)) (node (lf 10773348927599370608644) (lf 3391845) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 117111478853765) (lf 9298167940976408625308)) (node (node (lf 81605370723237347941498886) (lf 8658067577) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 846771849111306380) (lf 1376296) (lf 846771849111306380) (lf 846771849111306380)) (lf 51132458688525) (lf 876647)) (node (node (lf 47832447000599) (lf 3162391) (lf 47832447000599) (lf 47832447000599)) (lf 7986421815) (lf 5973385237) (lf 16980467885))) (node (node (node (lf 11208417415) (lf 69827109511223) (lf 11208417415) (lf 11208417415)) (node (lf 10478164998020038606868) (lf 3293511) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139100905971885) (lf 8255135771)) (node (node (lf 24740957888523) (lf 68727731888189) (lf 24740957888523) (lf 24740957888523)) (node (lf 127005338443943) (lf 3408241) (lf 127005338443943) (lf 127005338443943)) (lf 127007083520135) (lf 69825364418591)) (node (node (lf 113811198828687) (lf 141303956250849) (lf 113811198828687) (lf 113811198828687)) (lf 1071952929991475342) (lf 61028197556295) (lf 1892455)) (node (node (lf 118209782210711) (lf 3326235) (lf 118209782210711) (lf 118209782210711)) (lf 16577388695) (lf 16443416725) (lf 69826572574827))) (node (node (node (lf 79790579942186610048679940) (lf 140204310192311) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 17044242358287) (lf 3408207) (lf 17044242358287) (lf 17044242358287)) (lf 8523341855) (lf 68725718605901)) (node (node (lf 81000834017453136398098436) (lf 69827243729007) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101166412513444) (lf 3375481) (lf 101166412513444) (lf 101166412513444)) (lf 57730333745161) (lf 140202699579551)) (node (node (lf 114358941237384) (lf 3350935) (lf 114358941237384) (lf 114358941237384)) (lf 925713) (lf 131405532684431) (lf 66528037642343)) (node (node (lf 84122774184073) (lf 3309861) (lf 84122774184073) (lf 84122774184073)) (lf 8120639513) (lf 16577716439) (lf 110621361574202983892762670))))) (node (node (node (node (node (lf 141837671120900) (lf 132507192058063) (lf 141837671120900) (lf 141837671120900)) (node (lf 828746454143238280) (lf 3326247) (lf 828746454143238280) (lf 828746454143238280)) (lf 101716973658265) (lf 1777753)) (node (node (lf 92919001325703) (lf 66528440393833) (lf 92919001325703) (lf 92919001325703)) (node (lf 34636696838159) (lf 3162451) (lf 34636696838159) (lf 34636696838159)) (lf 96114251522628260181950494) (lf 53332555767837)) (node (node (lf 86321394720901) (lf 69826975227967) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (lf 12101532535098123517960) (lf 9371954918371161129118)) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (lf 168229171806260) (lf 8781650092566125265038) (lf 62129454227529))) (node (node (node (lf 10000343173) (lf 1657395039200723048) (lf 10000343173) (lf 10000343173)) (node (lf 10404369013426366930954) (lf 3326259) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12819325099) (lf 66526426767385)) (node (node (lf 7379454317793297612932) (lf 141303956054201) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 999886538786652302) (lf 3408225) (lf 999886538786652302) (lf 999886538786652302)) (lf 499769) (lf 123709890863261)) (node (node (lf 17043571204103) (lf 2105473) (lf 17043571204103) (lf 17043571204103)) (node (lf 4094009357) (lf 3359103) (lf 4094009357) (lf 4094009357)) (lf 12175328519691929477130) (lf 141302345474265)) (node (node (lf 117108525670533) (lf 3375377) (lf 117108525670533) (lf 117108525670533)) (lf 16443187381) (lf 8855446076609906966728) (lf 1958123))) (node (node (node (lf 4764852231) (lf 139104933028053) (lf 4764852231) (lf 4764852231)) (node (lf 15944730714125) (lf 3473729) (lf 15944730714125) (lf 15944730714125)) (lf 4094009373) (lf 136903761928345)) (node (node (lf 11476770955) (lf 69827243499579) (lf 11476770955) (lf 11476770955)) (node (lf 125906229469349) (lf 3178857) (lf 125906229469349) (lf 125906229469349)) (lf 1630279) (lf 53332690001999)) (node (node (lf 96216999387271) (lf 8658034785) (lf 96216999387271) (lf 96216999387271)) (node (lf 7449468943) (lf 1687630) (lf 7449468943) (lf 7449468943)) (lf 1495245658989871116) (lf 15705358564)) (node (node (lf 10256632915856673923078) (lf 3375385) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 7986405399) (lf 7852433429) (lf 16980517069))) (node (node (node (lf 40133315338247) (lf 69826975162423) (lf 40133315338247) (lf 40133315338247)) (node (lf 103914386186389) (lf 3457353) (lf 103914386186389) (lf 103914386186389)) (lf 1135011022429847708) (lf 14832853147)) (node (node (lf 24740957921293) (lf 14020102025499227422780) (lf 24740957921293) (lf 24740957921293)) (node (lf 1035927981128999046) (lf 3539313) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1035945575865442438) (lf 123710025162959)) (node (node (lf 1187857) (lf 3162371) (lf 1187857) (lf 1187857)) (lf 385065) (lf 61029271330887) (lf 7986864231)) (node (node (lf 31337759301653) (lf 3490077) (lf 31337759301653) (lf 31337759301653)) (lf 8120639543) (lf 5973401623) (lf 69826572574767)))) (node (node (node (node (lf 9262121092) (lf 132507191861423) (lf 9262121092) (lf 9262121092)) (node (lf 972878684850667656) (lf 3309867) (lf 972878684850667656) (lf 972878684850667656)) (lf 1116994424628740248) (lf 66526426882121)) (node (node (lf 92918464454789) (lf 66528306077785) (lf 92918464454789) (lf 92918464454789)) (node (lf 10551816850382935736334) (lf 3293523) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 105015642808479) (lf 68725718556749)) (node (node (lf 112710479126669) (lf 115457138711704186097745982) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994736874783114616842) (lf 3219847) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 972891882211819716) (lf 12987084341976450695256)) (node (node (lf 46732801187861) (lf 3408135) (lf 46732801187861) (lf 46732801187861)) (lf 12483739828) (lf 114912858284177) (lf 66528037642313))) (node (node (node (lf 11074117765) (lf 17248952529) (lf 11074117765) (lf 11074117765)) (node (lf 120407194837147) (lf 3178809) (lf 120407194837147) (lf 120407194837147)) (lf 16845856939) (lf 136903762043081)) (node (node (lf 1006739467) (lf 1121531563521802424) (lf 1006739467) (lf 1006739467)) (node (lf 8191210140077751713934) (lf 3514795) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 43433863553039) (lf 8658083965) (lf 43433863553039) (lf 43433863553039)) (node (lf 11611234469) (lf 3473791) (lf 11611234469) (lf 11611234469)) (lf 129206509461643) (lf 1013431976714764496)) (node (node (lf 954862087519248516) (lf 3522833) (lf 954862087519248516) (lf 954862087519248516)) (lf 12148056213) (lf 745559) (lf 16846282987))) (node (node (node (lf 9597689991) (lf 1135043461982748852) (lf 9597689991) (lf 9597689991)) (node (lf 51129237069837) (lf 3178821) (lf 51129237069837) (lf 51129237069837)) (lf 68723570810909) (lf 9150562459341049888920)) (node (node (lf 13624270987) (lf 140204713140443) (lf 13624270987) (lf 13624270987)) (node (lf 1368103) (lf 3457387) (lf 1368103) (lf 1368103)) (lf 47833655336967) (lf 53332689936415)) (node (node (lf 113811198713999) (lf 141304359002337) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 2064508) (lf 96218744414351) (lf 96218744414351)) (lf 13758980237) (lf 7852564549)) (node (node (lf 100615985504407) (lf 3490073) (lf 100615985504407) (lf 100615985504407)) (lf 12416639127) (lf 16443449557) (lf 15369609389))) (node (node (node (lf 40133315338245) (lf 140204444672231) (lf 40133315338245) (lf 40133315338245)) (node (lf 846763051944411276) (lf 3342667) (lf 846763051944411276) (lf 846763051944411276)) (lf 4228341791) (lf 14698504347)) (node (node (lf 42333143932933) (lf 16980599005) (lf 42333143932933) (lf 42333143932933)) (node (lf 7046897705) (lf 3309941) (lf 7046897705) (lf 7046897705)) (lf 40136939708425) (lf 123710025097375)) (node (node (lf 1224988445433233416) (lf 3227907) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 925743) (lf 12322848423038629232654) (lf 16577847527)) (node (node (lf 31337759285257) (lf 3440927) (lf 31337759285257) (lf 31337759285257)) (lf 3825639449) (lf 7986667543) (lf 61030076637231)))) (node (node (node (node (lf 2483101701) (lf 140203773452495) (lf 2483101701) (lf 2483101701)) (node (lf 32437673631771) (lf 3178801) (lf 32437673631771) (lf 32437673631771)) (lf 4228341787) (lf 66526963769429)) (node (node (lf 110512261111941) (lf 113643749955258445950943288) (lf 110512261111941) (lf 110512261111941)) (node (lf 10551960982613777367054) (lf 3424599) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 860289795624386718) (lf 139103322218715)) (node (node (lf 6346382602072256233604) (lf 140204578889951) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218878664843) (lf 3342715) (lf 96218878664843) (lf 96218878664843)) (lf 972891882211819656) (lf 1585337444088922200)) (node (node (lf 10182981059645284720644) (lf 3440907) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 7852204085) (lf 114912724066449) (lf 108807456308923179341512744))) (node (node (node (lf 13221798021) (lf 68727597867093) (lf 13221798021) (lf 13221798021)) (node (lf 102815008776331) (lf 3178813) (lf 102815008776331) (lf 102815008776331)) (lf 4094124077) (lf 136904298930389)) (node (node (lf 1812062219) (lf 69827377979499) (lf 1812062219) (lf 1812062219)) (node (lf 10773348927599370633253) (lf 3260771) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 11953940565911115702276) (lf 9298167940976811344028)) (node (node (lf 43432789794823) (lf 8658083937) (lf 43432789794823) (lf 43432789794823)) (node (lf 103915460010125) (lf 1245208) (lf 103915460010125) (lf 103915460010125)) (lf 1679437) (lf 1153045214430691536)) (node (node (lf 47830836387863) (lf 3277077) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 1794263) (lf 16980517099))) (node (node (node (lf 10134610055) (lf 2023543) (lf 10134610055) (lf 10134610055)) (node (lf 51131384569877) (lf 3342661) (lf 51131384569877) (lf 51131384569877)) (lf 139100906021037) (lf 6376087579)) (node (node (lf 7453250302387237781643) (lf 1144052309766652090) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10847144912193109417990) (lf 3260783) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 127007486189767) (lf 69825364451359)) (node (node (lf 96217938911367) (lf 141304224751857) (lf 96217938911367) (lf 96217938911367)) (lf 131403384938639) (lf 8117504253868195217548) (lf 1876133)) (node (node (lf 118209782161559) (lf 3244315) (lf 118209782161559) (lf 118209782161559)) (lf 16577454263) (lf 14832803989) (lf 1135035764260307116))) (node (node (node (lf 40133852274697) (lf 136905775440055) (lf 40133852274697) (lf 40133852274697)) (node (lf 8117414155484147122316) (lf 3457357) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8523341879) (lf 53332555817037)) (node (node (lf 81000833945388945089052676) (lf 139104664395965) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716168335497) (lf 3277175) (lf 101716168335497) (lf 101716168335497)) (lf 57730333745221) (lf 140202699612319)) (node (node (lf 79724123619464) (lf 3293443) (lf 79724123619464) (lf 79724123619464)) (lf 925741) (lf 122609573945547) (lf 16577781927)) (node (node (lf 10330573028832560988180) (lf 3178789) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524279119897) (lf 16577667287) (lf 69826438094895)))) (node (node (node (node (lf 2483200005) (lf 9372026984762366017742) (lf 2483200005) (lf 2483200005)) (node (lf 50029859659787) (lf 3195187) (lf 50029859659787) (lf 50029859659787)) (lf 94905178124558541550600218) (lf 66526426865689)) (node (node (lf 110512261243017) (lf 136905775554777) (lf 110512261243017) (lf 110512261243017)) (node (lf 122606218076303) (lf 3473755) (lf 122606218076303) (lf 122606218076303)) (lf 1144019320927797406) (lf 139103053766813)) (node (node (lf 7527046286980976582788) (lf 9445881521099733975230) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 102816082649227) (lf 3441021) (lf 102816082649227) (lf 102816082649227)) (lf 58829174317131) (lf 123710025179345)) (node (node (lf 117108525703317) (lf 3244301) (lf 117108525703317) (lf 117108525703317)) (lf 93091568025198314593222676) (lf 132506252353737) (lf 7449960523))) (node (node (node (lf 1543577607) (lf 68727329169461) (lf 1543577607) (lf 1543577607)) (node (lf 981886983952629915) (lf 3350935) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 136903762026649)) (node (node (lf 5033517067) (lf 68727732002875) (lf 5033517067) (lf 5033517067)) (node (lf 99517413531813) (lf 3424613) (lf 99517413531813) (lf 99517413531813)) (lf 125907571875973) (lf 1826911)) (node (node (lf 87420906365067) (lf 70926889525345) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 1409068) (lf 1433647) (lf 1433647)) (lf 51132458639373) (lf 194620672491620)) (node (node (lf 30238650327047) (lf 3211543) (lf 30238650327047) (lf 30238650327047)) (lf 4228309031) (lf 7852499029) (lf 15772262573))) (node (node (node (lf 13356032135) (lf 66528440279127) (lf 13356032135) (lf 13356032135)) (node (lf 10478164998020038606860) (lf 3342663) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139100905971869) (lf 104576584825608357357895706)) (node (node (lf 42333143932939) (lf 68727329235005) (lf 42333143932939) (lf 42333143932939)) (node (lf 127005875314855) (lf 3441009) (lf 127005875314855) (lf 127005875314855)) (lf 127008023109831) (lf 69825364353055)) (node (node (lf 6420178585566483398790) (lf 1157564759124410608) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1071961176664260750) (lf 43435743043599) (lf 7449944167)) (node (node (lf 963870386017198214) (lf 3375389) (lf 963870386017198214) (lf 963870386017198214)) (lf 9076653869361651826838) (lf 9003002018649834291348) (lf 62129856929871))) (node (node (node (lf 79791760605869319544422404) (lf 1144050661371592886) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34636696870935) (lf 3440975) (lf 34636696870935) (lf 34636696870935)) (lf 34638576082975) (lf 51133398229021)) (node (node (lf 86321394720907) (lf 69827243728959) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919873962120) (lf 3408249) (lf 92919873962120) (lf 92919873962120)) (lf 12101532535098123534404) (lf 140202699514015)) (node (node (lf 114358941221000) (lf 3416479) (lf 114358941221000) (lf 114358941221000)) (lf 11216124825265393434640) (lf 8781650092566125297862) (lf 62129454243913)) (node (node (lf 119307280507029) (lf 3326245) (lf 119307280507029) (lf 119307280507029)) (lf 94300641405253634983526424) (lf 14967038103) (lf 140203907735787))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x308413d8c590c0e172c2dc865118c6105c14282270e26274c553896912fe26c458d819118e30e744744c6398c6303e1ca839d0956303c4744c598416084402881e0892f2d240c080d9048e2ce4109826f08be2d3c4a1843504e219d4058801b08d610841c7839108b62cfc24b8377169631642d985b70d6614dc07b899b133e30ec4b4897113a626d40cc85ad044a09ec638849a98c325445a64c59848e060406c8b39042609c433a826f086a117c5a78b49128611ac210838f08b62cfc1bb8b4b092e316413d849b18c231c64a88c6f98d62d325fec65d17f931860c080d9048e2ce4109826f08420e3c22d8b3f07222cd4058801b18c5125e0c080d9048e2ce4109826f08420e3c1d6839108d62d2422f8b4f128610d413886750162006c24b85b30b6e1acc29b80f71336267c61d896912e2274c4da81990b5a089413d849b18d62d3443888aa892f060406c82471672084c1378421071e116c59f83ad072211ac5a4845f169e250c59a843504e219d4058801b18b209ec24d849718c216e4330866318c6078c1408c6b169a22cc3258c6d0d9e2d1c0a7858f103a1612636c6070e262a944c689eb052e04840bd850d02ed31ae1fe862518d312ac5248987155a1c62140c28103ce07a4633c4ab0e262924632caaf1559318e0c08b37032226c44b48967182b001c01d81e1182a081a630c27b030203641238b39042609bc210838f075a0e44235845f169e250c21a82710cea02c400d85bb0b9606644d8896912ce274c003803b03c2082c59b88b3169a0ff42558a4312fe2c6c473841d0cba089a62fcae3148d31765228c5b9606272a62cc18101b2091c59c821304de10841c7845b167e0e44235845f169e2cd413880b100362cec60c85b90ca2198411289d313ae25a44b8899b12de308400381e30076077c60f82a698332d244a184350cea2ce40c085bb0d5a06645a289b112d2274c60c8223044a107432b88e718af2c6c4bf8a43154e12ac0f8871298ab1ba4629c91f12461ebc46a4c51969a313e5e18c4a941326245044c4d93122c92625c87911613126473890f1632311e5948b26988b22ec32e822713ae25c45108a8b070e062c2d84c438c5a082a620c6070c42084461fc09b168530f658e8b1a9877266c4cf896912e2274c4da819103260e0c61cc5ad044d30de34c86a50b72077437582a897f32fe41114c3592fe2c6c5ff4c3381222d0a618cae115c62aaa617c91f16a12e165c28b1a985b0f7443982a9054a19840a68700985717cc2dc4c27839e309c0408145041217cc1534c27839e309c2f982a9054e0f2c09f8207185302340074c27839e082c10483cb011a0a9409f800e984b0f841fd8c07040d308e43c84050c6622b2610cb35167623640c080d9048e2ce4109826f04e202c400d80f701ea14dc1928c1912d226c40c88193072216ec23186b3084219841558c1f829630761b18b4098370c0c59e4c19864a14dc59b88d913a6088c11284110ca2118c35983a10b96305e1088c1581320dc459e4c13921a243c3b3886a982311ac1544c0f96362c745214c0d92fe2c6c4734c0b87960e3a604c3e107c60844603c0991679301643888b098072cf40478bbe98030ddc1be80f497ff239c47488bb11720e745fec5c717f7089c5fcc19913a62c344d84bf788d611f459d814b05592fd625c851897e70f441e5891e8d2f2fcc39a87330d2e2f0a5f9c6e50dd62f0c351873697e31bb440e814f0b26161a5f7c435088e2fb619e8b3e978f1f6c3f28bc706bd2fae0f281e90a0d2fa618c83150e8e2dcc43788aa97a3122c5e84bdb919e2f6a351c6a30d2e16e25f3c6e910e2247a5eec84517ba2064438891c97cb1684320851697c71bb440e892097c31f3459f4bdf8916234448f4bdd908e21142dc881917b71b8c490445f88be11641c74bd9836206040f28bd7840e2cda5eac84511552f4e40988cd12392f0e3158bc297a312441c74bcf91f222cc4688b72979b060c0c38b8e979708cc1384bc9896612bc5c7c007171e16c25e3c14f168d2f1639987370be61b8c5e1c6370b712f062218439070d2efe0a38141001d2ef6090814f052a1b7c5a34bbb8f821edc3a34819902620643a34b99924e24bc5cc8b50977320d444e4bb791d222745dacb1b163a2bfa5d9c7a70a32145c3aa8bb18ee21d1a5d7caa7175b2c745394bab829e05e25d4c9e7174f2abc5914ba58b2a1c445d1c6cf168d2e8645d88e6973f2d3c5cec7c716892e6e5a58b99901a20c25cbcab90e7d2e565c488309727001c4bc897697231c5c38c86cf0d162d1c2c58b44971f2a345c6cad912e52e2e48d8b5097131e9c18283030eae2e1e3b9874696ff2dfc38c4b85963a2a9a5c1c7b70f821d1c5c0c80510612dfe5538b7d963a27825bdc71716f327ac5948aa496ef20345a84b75916622c44248877071d2dce2048403071d2dbe3c78b6e96e325143c8889c96df251444e4b6d8c5218d42dc4b6b8d1a1c625b4c7190e2e1a1c5ad4b6788e224dc2554b658ece0f1c2f785b115122a344b6897515e62adc43687dd0e7d16fe2df884296c711bc362822105260a5402281c896c30f740e8888090a717741d9885296bf0dec1b78b5d967a0b745a04b5b8d821b1c2d8430186022cf25acc78f0c4213fa5abc57f0b0e033c2994b55913a22541de886c96a7141c27f804309a5) (ReplayFast.packedGroup 6 0x364109826f050203ac59f8c75080a0db41bc8b41167a0b644eac33905f9274e40488030e8d089604f8b3c84472d241238b3903020364109827104de0a046468b4f128610d4058801b16762fec62b822504462d32112cb49048e2ce40c080d9042609c41378281191a2d3c4a18c57003602c45fd8c6f18d62cec5a482471672060406c821304e209bc1408c8d169e250c21a86750162006c29b80eb0d662cfc3288c75044a0edc4e989d712d225c44d88a21151631f44ea871907de2a9c0cc838712fe171c20e8b1b11c931f630686190b6131be1238b3903020364109827104de0a0459d85b30b6a172c2ea86ad168a03ac59f845518ea31bc63e88ae991b11843588b3f01d62d12111c3fd0c4a088c63589d58cea2d2429b86b30e3219845548aad1302261c4e58a49095611ac0b682a9036207e2111cb3b086a19d45a48b390162084c2d985b50d5a2d140758719167e2aa45568c751302261c1db89cb149212ac235841706da05b41118b4103f227540d8896d05520a9451c815d090e322e47d870098af0a0400d80b1048e2fec6358b490502322c59b8b3b030203641238b39042609c462b826e99172cdc59d818101b2091c59c821304de10d413886750162006c2dd85cb0d5a064c5a289b101d625a459f89d318ea088c11281cf082e195c105871507c232265588c87983e12aa642c6050bfa0aa2641c8ab0bee22ca640caab18ff2b8c4d64c7d96e631e61bc8b3c98bf317c4d64c6f87ba21cc1eb82a9054a1c040ae8c2c98d70dd407d4c578a6e03ac3598b3f0cc231d40e782a9189b123c616c36d1681307e4c48a4a97e723a43688c56974f22c45a64b7192d22a1c2d848f3955a2e9c47348f1985a22c2140cb35030203641238b39042609bc1388b4900360a041c4838d076e31345a786af08c223cc34f88f111ee2cfc2dc8c1f17e62dc4235847d08f22d445a0887d123a203461fc37716952fce4a38937169a2d4443c88ab17e617cc45447ff8ffe1d1a5b8c1811672084c138867504de10d460f8b71187e0f841e884ab1492261c55687190c0e1894631c8a9169930fe61f8a49130e2ab438c86070c4a31064598b4c987f12ac1fe8b4d184721e44554b718bc2060459b81d718462d344a38c25095629145248981130e2c045568c4108020f2c59e8b71032626c44b48a870b621b1438986070c4230fc1044b71928e16f42e3871316e21afc63d8b4a9883310438c4c1f84262cec0ee8c1f091e3072626c18101b2091c59c821304de10d413886750162006c46c8463064a03d44cd899f18762fec428c96912e2274c50e89b510a1308661084aa92a3023c00748519286214420b8c6290a3250c42883870332107430c85c711ca2e1438c485187060e5411384ab0d8a292c38a898915610a060c080d9048e2ce4109826f1692117c63a82810742118c210895110a130865258c4d11c925460c080d9048e2ce4109826f08be31d41d0846308220f845a7843504e219d4058801b12862ff423a828512a225fc58d88e711d219741ce8c19844e0e1c607c9d715ea28824a8c94312a12ff62558c0f148625fc58d88e717fa23a2428c18101b2091c59c821304de117c5a78b3504e202c400d8bfb01ee308429b81e31832125e2d985b70d650a065a4818101b2091c59c821304de117c5a78943086a09c433a80b10036125c14085b30b6e1acc29b80f7133625a44e98a1d17f6214420b847518c70a1411383870cba0e744728c57963625fc4a8caa70e292146058801b048e14dc07b899b12d230ec5fd899f12e226d44e98b3903020364109826f18ea2cfc22f8b4f128610d4138867518d62d3462b8bfb187621441bb8b5112a22d2a62bc2471672060406c821304de09c433a80b100362ce422f8b4f128610d4607885103322d442d68871044e22ac20883ad071d2fee4cf8971136a266c4b489d3044608941c185ad03310a061238b3903020364109826f1692117c5a78943166a10d413886750162006c63181e318320a0420b8475050a2fec2dc8651044e275c4b88a2115160e1c1ce818b11d216c458d860d12fe2a9c3894bfb928619d42dd8715154e25fc58d88e711d219741ce8bfa8ff72b8c570428183022ce4109827104de078c60c8c75167e2d2422f8b4f128610d433a87fb0b721944607837716960a044288b5112a22d341fe84ab148625fc58d88e711d2107441b8bfa90a3250c5ff86d118ad0a060c08b39042609c433a826f086a117c5a78b49128631d459f81e318321fec2dc837716961994330828118f62144636864a90a32ce422f8b4f086a31e463783ad10a131ee36886cf16a22d1c405892098df10d459c845f169e31d459f8377169631e445883ad10aa1d044418921101a30723fdc1811672084c138867504de10d422f8b4f128631d459f85bb0b96175463c8c0f18de250c140837703322d2c4d8895112d22d44457896715a62ffc36888571106001c58c875d131a27ac5938297121a244409a8137116e1fea63cc943116631ba63bcb4710162d2a60ccb3918ea2cfc22f8b4f04262cec63986610b72306420b822313ae25c44b780070076077c60fcc1f054931d622d8455071d31ce15482ab028a077a60ccb49128610d433a8c0f1831318e5a4818101b2091c59c821304de117c5a78943166a10d413886750162006c59b8c3b01ea)) (q (ReplayFast.packedGroup 6 0x30841f08c5090fb091c59c818101b2084c13785f701f609c43538b4501d62cfc63a86a50d3216e42f086a9169e10d433a8c0316762fec058801b195e21f462a8b4d08d60ff45fe4c038bee03ec1238b390426060406c827104de1a9c5a280eb167e31d46268c3697ff167c5a14bfb8bee03ec1238b390162084c00d818101b22cdc138826f0cea1a6435486a70d4a10d42dc8b4f168a17840758b3f18ea075c62183e1080a0f441e58b4d186e315449e8b3b16a211f45fe45f781f6091c59c80b10426006c0c080d9166a09c42fb89270e522ffc5fd8c0316a211f460683fd07f22d3459e895d169605fc0bd836f011e2efc5a04c0d848e2ce407d818101b2084c13886a50d3216e42f086a9169e09bc21a86750162006c5fe4c0383022ce410982710e52249c35286990b7217843548b4f04de10d433a895312aa2d345a583fd17fa11e45a0837b02fe300c0bd4bfb848e036459a80b100362cec5fd80f506c605ec0a58b4097f323a4473839d0b8e10745fc4bff830203641238b39042603ec59a82710e4e1c7449386a50d3216e42f086a9169e09bc21a86750162006c59b8c3b01ea2ffc59d8c0d16a211f45fe83e1182d303600d80b1048e30ec07d895518022d2a5ffcc2703a2310c15483a108420e3a2fbc247167203ec0c080d9042609c43548b4f0d4a1a642dc826f086a19d4058801b19ae17dc5a58941186a2d445ff8b1b12fe290c606847d09560f841bb8b3f18ea31461fe8c50981b091c6064c35848e2ce407d818101b2084c59a82710d522d3c2fb8b4b12821a9434c85b90bc209bc21a86750162006c3748c35195e2d341fe8cb317fa11ac23a8c55079e215c4748bb5113132ce30386270e6a16845a14caf978621c44588c5518170e842108c0a986b091c2fb8b4b181b02c400d8bfb180117de07d82471672060406c8213166a09c43548b4f0d4a1a642dc85a50bee24bc49e8b51169a1ba45e187348bef03ec59a85a5048e2ce40c080d9042609c43548b4f04de10d433a80b1003632bc5a683fd181a17dc5a8847d095630d452145f781f616941238b390302036410982710d4a1a642dc85e10d522d3c13784350cea02c400d86e90e6a17dc62a846b17fb12ac521897f163632cc5fe4c558dd2247c2128c54981b091c59c80fb0302036410982710d522d3c35286990b7209bc21a86750162006c59d86eb0e6a17e4154846b09562ff4521841d181932be2d28b390302084c13886a50d3216e42f086a9169e09bc21a867517861cd435f86eb0dd217f459d8b5108fa336445883e10956290466e898d03ca32ba66ec47d19ba2904522898d130227ac4e58297146e079c1e78c2099bb07c40f48a49949212aa66dcb2913d53366090817a99af091c59c80fb030203641098b3504e21aa435286990b7209bc33a80b100362cdc61d862d01ea0c9466b87350b4a30fa66bcb4f086a060437586e90bfe2cec5a88c43125e11f41f083a117fa10442314cd59092320a669c6b1168a03ac64c4cd195e621aa64fc227193e16c2667cb3d05b22d02665c8310aa62d1435980eb0cca2cfc665891a999b1c445528aa9131a26044f589cb146d332e4378c938f76324a664c80b168d330e5a58cc3169d331e4b78006998b1abc34f8ca10b71330e1ba8c989983141c280876309a532fe3e48b4a996b25a44d88cb499670e146594cbd800e089c64ecc9d12dd200640088070e8d27764be89dc946f06d414b83b903f1114e51b845299772d3c1be837519322d2a65ccaf5151532de0dd81f8996b32440cc4cb3883a0f3c4724cb1901a2f441ad432b86560bf2657c9eb052d064e0c986cb0e29323e6478198995b2f444068360995725345c14ca98c4618945a18b4d0b4602744ab8b731729329e3e18746984311f46228c20994b0d9c5a04ca380f607e2650c87107c22f5445888ab0be623b448d87ff900a1ffa63ecc7d044e327e5458c9d95ea275a405c80b10612c2e5868b0a9937168c5a14c998f922cfa64bc8f51905325650e838698730e1c50e8a2112d225c44d889d718720662648c6190b8e323638c8851970a23a21e7c39d0b8e06644d88969143a2a1c1c382210b610a064db8223971a001a07dc2471672060406c821304e209bc1408c8d169e10d433a8b490162006c11183cf19220dd459f80fb18ea266c4cf83b710a12926524829713e7261c4f94c919692060406c82471672084c138826f0502088c1e78c8d169e250c21a867501d62cfc1b6816d06f2115463a8b41167a324416c8b7313a932465a683fd0c4a1c645548aad1302261c4e58a4918d707e413f84aa879f091c14080b1003630ec1e78c6a837f11d40df829683271c6438a85bd0d8a064c62bc5b113622c3454343cf98ae2d3459b82231692091c59c818101b2084c138826f050232345a789430162006c29b80eb167e31d464886b30b6e0df41b6837916962d0459e840105b20f3c324809f06050f3e16c8401079e082c043809307aa003c18b835b100720244018c938f8a1d1a648cb370cea06042dd85cb032626c44b48967000e00ec09383cf06da0de45a08b3d08020b6404f809304162d0c00783d50c420c5c38c835906b62a940aa87db131a2d1c53d86cf099a15d21e7c209079e084262bc01b0162091c61d828118ae31aa647c387136231be5868a1c98af2cdc1238b390302) (q (ReplayFast.packedGroup 6 0x9ec33a83e1048e060406c8879099e1b4423e81d70b6e1a7434f8667168a2d3c13784350aa20e241c683b708c60e1c19288bb01ea02bc0598295083e27b458e8a348aa309ec123801b0302316463a8607167e1c4c0708aa5000e26344f58295008a0a4a0ebcb3707c206042a881d70b9633941ee820a8aa30e5400d8191136a25c44cf89b112d2287459a8b3707c2060426086330416084460481d50c0a02341c38551115921e65a4867507c22d341fd83e7184a2cf41c381b1013211bc10885cb0bf2192463686cf168e163c0bf44cf96a22ce459b81dd04f60f840c080d9099e09bc333887910e633940ebc5b90c66075c1054879872a006c0c889b512e2267c4d88969143a2cd459b83e10302130431988710416084460488ad03aa02341c38551801e1044056838f01ee212429b8496899f2d441ca801b032226d44b8899f166a2ce459b827b07c2060426785b70cc21a7434f8665168a15441c4838d10e6118c48f832507aa03d410380ad0d6302046144551872a006c0c889b112d2259c59c8b3704f60f840c08c75167e038460a44cf899e16e426085cb10e622c2267c633180913066298c5883bb2ce45a481dd1292250c4a3893716962d3c5a68cc516a10bee6578b3683bb2cd459c8b3b07c2060406c8c1d03ba09bc115866719c62d346708b3707f22cf413582fb099e1abc35885b910f22f54458862f098215440a581451682003c01c82c106c62cfa2a8c0d902ed133e59a8b39045606041f0866719c62d346708b3707f22cf413580d910fa1acc0bb814b16820dbc0bf859d16950bee137822b045a199c1c783cf0b72335417d4309828a003a17dc38f04d61acc0bb826b028a003c16280390aa205fa135c08312a1077659c8675072a091c00d818101b210d40ee83fd07f60f9c6718b3703222cf434f8c25136202645a781cf12d205dc63a8a1d02962cfc1c38b4108e222ec1848c4283bb2ce413588fb07c22d2406c8b4d099e078c1fc8b3d03ba16d42db86610d3e0bec1c4838d11e2118c325809d0d5b05dc182813f028a1266160800e85f731cc210849902960a9c0bb805103bd077613586ad03ba1abc47b8c230b7107761c6838908c623c42e585b903ba17cc15482a707a604fc0a2800f0582023c17d48f1989622c41eb88f08d5b09ac22f86ad19ce22c42fc85f318420aa2673cc850c0a17f4610c4210932052c15344cf969a2ce41358675072a0f8400d8181166e06444d889b912d225e44b38a1d150e2bbc61386510cc2198c34e869f168a2d3c26781cf040e0a9c0408c20899f2cdc5a68435072a091c00d818101b231d459f80e1000e00ec67386070c8e2d0c38c8aa7155225fc4c08b1b14ca23a42e388410b621d2c3a784cf09fd339e6048ce708e20e1a101cb4102960a9c101817699cf0f841088c09011a0e1c00788bb188604fc18380d6984f32bc1e785b8983b2ce459d83e1030203645a88c2704de08ac333822d19c62d346708c1d166e0e3c1fc849310e62cf467285b90dfa077448f892307be1ebc16f88d517aa1d1a672c5cb1161338e1f083fd07f62cdc59e8c25013207441088c538b9616e260ec18104de08b4333822b07c2338459b83f9167a0f3c2dc8c530d66307459f82bf067a154c3df817b02960c8a629c26f0cce0f841e78cd50b71307643886fd183a314a670ccaf0b72172c1058211039a30a2613cb5116722cec1f0826b184e0ff45a68ce1092621cc45885cb19c616e43308665123d338e24986fd03ba0aa2670c26b08be31d459f8ce519c61ab667085b90d5a2d12672c6fd10e222c42fc82a9183b125460e4ce18a6e0f3c3594c27967209ac5a88b3b072a0f8400d8181166e06444d9896d1462309c63a8b3f19c230941fd81d1167a026410885cb19c933860c083e116a209ac59b8c2718ea2cfc5a68caf19c233962dc8ce38cc219941bb836316962d044068495124133860c083e116a209ac59b8c2718ea2cfc1ca85cb18120dc41ff4c27984e073c249820b0552172c37b85b8995f18cc0e8820a9887239c20f8b19165228ca61bc17b02fe308609f8c2897f32d3443ec3e1079f172c2ea88b2848f310c0c08213048e2ce407d85f710fa32bc5a68ce1124e02c400d80d904e209bc33a86990d521a9c3528435169e2d142dc80eb0bc22cfc63a83b717f20f3c6108b5112aa2fea5fcc2471672060406c821304de17dc07d82710d4e2d140758b3f18ea1aa45a7843510fa19d46578b4d19c2249c058801b167630dc23584ab148625fc58d8bf8988706041098247167203ec2fb80d9166e09c413786990d4e1a945a285b901d62cfc63a81d71886100463c4ce181b20f841fe8b3704e209bc34c86a70d4a1c9c5a285b9041603ac0eb8cdf98ea2cfa657c87d0bee03ec4ae8bfa90fb03ec1238b390426060406c8caf10f9337621284211239335e6028b50994f1ee46534caf84e209bc34c86a90d4a2d3c2dc892f127a2d446578b4c99672cfc62ac37d06da2d2c628cb411007200c4184c3b8f761d1a61acb07139f2abc4e74c17836e12ac5208a45131a26044f589cb052e178c0fc49db9546276a606cb4518072fec1ba8bfd8f962cfa5fdc37d169521f66018b3b17f617dc07d8247167202c4109801b03020364138826f0cea1a6435486a70d4a10d42dc8b4f168a17840758b3f18ea0edc1e7887d16a2) (ReplayFast.packedGroup 6 0xbf42e583b110a902ce0eb8b3507c22d2459b820316c62cf404c80b31292250c5a58b4f197e312a059cb35166e2d8c59e8099167619d41f080b30a2216dc32886610cc6199434d8b45092211ac23e8b5117122482248cb3d01e62cfc06f8b3701322cec1ca8b49048e006c3e48b4b0d7a22141f388f10e320dbc5528b41131a27ac5b486d10d9e2d445a3814f103a246c490858909221dd44404b6985260a54022800712ce25ac4b4896d136226fc0cb85ab03911af659e8b3b072a0f842a88719154a26344f5836f16821af436886cf16a22d1c40e892117a20afc18246bd85260a541dd804507fe001c66b8a2e8aa32cdc1f081810c0e2da4629820c8a2302cc59a8b3716c62cf404c8b3b0cea0f845a48247030230fc35e86ab197e16e45a58551169a129429b8b35166e02641f082470036060406c836f1682144438c8aa5131a27ac5d18ce1052a1b3c5a3858b175514463038621041a2d0c30185970a2205e425c8bbe8aa319d43198cc519aa08340d885508d7b2cf459b8099048a0e541f0801b03022d1435a80df195d02ce59a8b3716c62cf404c8b3b04a6091433a8b49048e03645a78c3f0d7202cc35b85b70ca2198433286bd076e11d41dd8b690e322a944c689eb17470a4c14786cf02422d1c2c5817896d32cdc1f081810c0e08340f0805d06051af65a4853704a60e5400d8b690d7a0ffc4788719154a2a9c4c6897f13d62c6c60282470036065c4d889b512d225c4543899f0b6203e44cec6cb015e0a52478c5bd0c16338a35ec247003628bc518896912da26f44ce89b301f2065c00280af0b5616f40e488f0816714dc59a8b3d166e026459d8675072a0f84123801b030203642d985bb0b96065c10689b1136626d40d8896912da25c450e8a871462267c07c80af01661af41db847503c20a3c02b89eb02f226342c58aa517461c5235ec38707fe11bc14789eb13da26344bf8aa5146a107c46087190c1616c235cc6bd0b6a1ae261fcb3701320f840798b45187e32fe2ce8b94995f16cc2dd85cb032e08344d8896912ce001c01d81e118a70f641814b6396920fec5b18b4d1292250c5a58b4f18a609141f087c7079e1ad25b1cb3b16c632bc34d8b4501e62cfc1bd8cbe99cb16f43048ce398ae065a657cb630b6a091465786bc96d3006c235846f08fa11e41c38b5116822874512892112d225e43ed881d133626c45478b4701f2065c36780b5015e16f45b48573154a2fe65948a7a96c70fec5a683e3166e091433a839507c22d24123801b17f216e435a85e10c6614dc6628cd506e22d8c2de8713154a26344f58293052a3386057804501f2001c4cd8cd7961a259a5b1c01b032e26c44b489bd143a2a1c1c38b6313d62634552871499ab11f466b4cc58da2335a5fcc3fb17f1325e2378c9716c72d8c2d84caf86e22cfc1bd8ca18f962d2a64bc6cb03820a4a646c6d108fa15462a8871498db0f744584c538d36312e5a28c2781e63262101cb37166a075c12283e1030203641018b4d07f6338c6128b3d0b6a16dc0e6809904221924613869b168a310e0798b3f02ee04fc24c8304984f1af42cb846884072cdc59a83e1030203641018099040e07340bb814b027e2d040078363167e0b041824203966e2cd40eb83e10302036459e8c43184e198433186670d362d140798b3f18960d9c1014c4b841608440e6808d001e04fc06b83171949310e59e8b37166a075c12280d9184e16d435e8c4308d130c66188718988716741bd8b4a986f11ac4904c2986e22cfa234cc37010205fa233c4690716119a613c18107c2309c59b4c238d3e308664b85b8983b0c645a04c15972a2d2a4a8caa5154e26344bf89eb163623a42e38199136225a450e8a87070e16c423786cb052523de15f884b067a21f63d68746899f2c3455941dd906623a20ebcb4903ba075c1f281e703e20ff45a683f9167a21f40f18b39166a19d41f082470036060406c84cf0b6e198434f86650cce2d3c13789430d3a2d4447b864b013a2544439891f07a60c0a4a8c43512860e541f0895108220e1c38c8a1d154e25a44bf89b116360664602c5c711d125461c783a9060923de21a8b4f128619d443cc8b310663232267cb4903ae0ff45a6887d0b72133c4a48943126e2d2c5a78ca116a1133e0eb83fd169a21f42dc83e1192e07740eb84cf071a0e245a483e503ce07c41fe8b4d07f22cf443e85b903de09ec59c8675072a0f840c080d9092e312c29b862f168621e4231826f11ee090a43ccb35048e006c06c832501fa266c4cf896912e2259c50e89b5070e066423785c510f209ac0bb812111e30a3c5bc871890f302b44788006899f2d241f281e703e20ff45a6887d0b72091c33a869d16a221c40f78b3907c2060406c84cf08be09bc45885f319aa25441c744cf969221f42dc82470cea1a745a8887104f62ce41ca83e10302036424b8537099e18bc2f98b4310f209bc47b824312a310c4214891e91ef091c00d80ad01ee266c4cf896912e2259c50e89b5000e0e1c0cc846f0b8a23c638c8aa5155226344c089eb14ca0a3c0238500915b16045a3487990e2320c1d6838f084a108448f469d8da211f4389855196f20a4a267c3e11161075e0ee827b16722d242678943128e2d3c5a6869f03ad133e1ca801b032226d44b8899f136225a450e8967166a2ce459b8b4903ba)))) (q (q (ReplayFast.packedGroup 6 0x2ae203ecb4b007a02cc03e8b9c937b33745a8407d96962cd4613807c91db11f423c8b7680fb23b459d8b37072a0f845a4801b0302036459c819104e209e44d8845f08c225a41db8b3f12ce26f450e8a8701c2001c35a807d040e0f641b88c1a80fb2cdc123801b01b2026c3588b43019605ec2ca8ad3168e170429e86cf026e133403e856f16f327c4540cae315012b862e2850095a716545a386cf026e133414a89eb13e226344c28aa515022e942b7851d19c923b659b83e10302036407e869b984e2ce207ec27111da09e201ec0b316922d3c01e8b4901fa094c12a8943166e2cd41ca8247003603641bd84a506ee0dbc59e8b410132064c59d86ad02f2178c5528aa7131a25fc4f58b1b133a1a6c47485c711221d2c0cb884113722a8c577499d966a091c00d80d9168a2e8c2c58ce1168e1b3c14a469b80360e544a182550bc62aac4c28ae1154e25fc58d8aa5131a27ac129824701be23a447388270b8e1e740cb89b1137225a44bc8967137a28745438ad315de001c03e83bb07ce0a3c1498841026e1b4434d45e38e2a1c642f186c50b7a338a356c121029e2d1c367871516f20a520c9c14b02ed03f64a18b37166a0e541f082470036060406c8b39032226d4138827912e2108c21a88ed133e2cec1bd8c0106ee2cf40568b3f01fa02641218c750d12081c32883b7032606c44a8403d969e2d2c4ce8b4b12862cdc59a83e1007a2cec6048b450b3a1ab46028c29167930262528255166e0e541f082470036037c0798b3f180a16545a386cf0e2a2a9459489eb18422da2602c80310622d043d387c506ce1d1c59e877301320c0a356c099197d01f664b8386807b2cdc59a83e101b211a42d1859d0b2a2d0c5a28b4701e62cfc01e82ef167a0264356403d81be09544a18b35072a006c01e8969132a26c40cb85bd0b8a1c64554898114ca2d8c27f82ed008601f201ec0df04aa250c00d8967000e133401e85bd0b8a301201ec0df0036259c00384cd150e2874129825512860e545ad8715154a2a9c554898d12fe260453d8b1b14ca30245b184ff007a14ec2b74c09872a250c59b81810c0e339460488e711820e1a610c3bb0525301638c84ff17fb2aa45d0cb0314c926765a78943166e2cd41ca83e10036060406c8b39032226c44da827104f225a44b8842312ce28744cf88ed16761ad45d080ad133a090c35889eb0b6e19b43388211040e05dc4c6860700ae07841ea8aa518f61c5a5d0cb350036060400380f500760c941b88463167a0e2404c8211040e17e40f0499d848e060405680af0d620a3c0d8820691db108c115822f0d62084410381cd03a2073c00785b9071e17341d480388d7b091c00d86850d1219e407b899d0b611ad61dc846f070d039e1b0835f05b20c541c740b381661ad41be80e6879f001c66b8a4e81cf2d2c35e83cf1672039c64c43cf87c20ff45a683cf18451af65a586bd048a039c5fe86b88d7b2d245a7894307fa2d345a583e506ea0db425284a7167e2d0462a87cb169207c433a8719154e25fc58d8aa5131a2c9c5a783e1079e078c1ca801b092e1acc33086bd0b1a2d1c4768387196a2872476cb4f0cea2d243e88ccb17422d423e8c7db101a2d4445d86cd121d1af632581dd11651ad605986bd0fa22fec35a88ec96ef2ddc5a048ed99a62ce235ac0e701d21ad2438c87116a11f463e880e711da2cfa601c6cd12212d8e28385050b8a133410148ed848a2fec3e586b890f30ffc1c38c6f145d1f466018bfb072a006c0c889b112d2259c5a280db000e00ec0758b3f16922a1c50e89bd16722d3c4a18b370cea0f84123818101b21f445a683e7070e21e438c8aa5154e2aa44c6897f130227ac58d8a6503ae05a40b68c5511da2cec1478b69192e012c36785c5168e1404518c58d168523b624b88ed0b961acc3248667013e09bc10389b3839e31d2476c2110416024c0e7800f18ea08ac13741d78876075a43cc6070c422d0c04f82108ffb0f640f047d1872a06444d9896d14622ce417583e1030222141ff83cf076e1acc63a866704dd1af663c80b28d6b2d14355c7d1167d1a6e39c87fc8923311c5204281968a328459f42038502065a0ebc41911cd02ce33a83e11692091c06c8b3503ae094c05981e307fa079c1fc81f1169a2cf443c849116761a745a882030d6a1aac34d87c70b722d2c4388bd5190622c447685f31236206435bc36f16811ad65a4867507c221e434e8b51048a03645a280f3167e1c64552898d13d60f3c35a85b70cc2199435b828f024205dc35e809d0c951ade1e7846b08f21af44908b410c96206404e82c30609080e5a486750d3a2d4412286b904062d2c1e786b70cc2198c332866706ee2cfc5b1836f0e322d04552898d13d62e8c147826b02420c5c06b4b6388d611e44908b410f9e206247ac6cf052121e65a4894912862d2c5a787c71895124624888790d561a6c61048f1871e123c1ac4879848a2d140798b3f0f922d2c1e786b50b6e199433388788973052c16c82db097121e61e7836f16821af4325809d060a0c0c15f82c316be0b643a3838f0632115c24484328d7b23d44594491848a19d45a480d9169e1ae41e786b70b6e124432588788a230e1c4be8a268973077c15744918b2e02741818179027e05340a2800f0972144c3bc84e68407167441887c3194e1dbc3b988b11156) (ReplayFast.packedGroup 6 0x1c5c552898d13d60a4c14886b5026e202a26fcb3912922cd413580ad048e006c0c080d906ee2cfc07a8461133e09dc3e68971046208cc06889b5067a06643de82f5057e16ec2e08747071e16e434e84df10ee1dec35bc81716a103f64a483f9167a09ac0f781f107ca0e541f0801b0302036403e8b3904aa061c0798719167e03f435e8b4681fb09ac09f80ad013a2d0c06c836f16820c5c35b87db01fa0e1c20888f105fa1ef43e68b8691e30bd415f88f095d7123c1c746bd84d604fc35e836f1682205440d87cd0e8d2b5e1c3873f144623d656c8ab68d7b0dbc5a083170d6f0d7c1ae8489091e0bd41c7849988ba0cf20ebc3f9167a02745a1826b011e0ff45a681ef03e2079c1ca83e116921f1c5a281d7167612642ca8b47184e1b3c123801b0302036459c86b713d626345308aa50e22170433b853f033214044d884c916e1126641887c90f822eec3b9876f05fa22ac42482cc83af0fe459e87c7168a09ac0c080d900fa1a6a07ecaa913022994552898d14f6288c512897512f225cc547800716b613342b6853b0a0103e631d85b881ef03f45a281d716962d245a78943007a0fe459e81f103ce0ff459a80b3048e036407b80f904aa1c64552898d13d6126459d817f02ee162c09088f5168d12665a7894304aa1c64553897f1636094c59a83e111d22d344198c8311560c0c18283db0eee220c1bb836f167e2d04161814b092a2fa440c835e81f32d3c4a181f1072a006c24c8b3b01f21a1433c8199136226d44b48971143a2a1c4cf86b50b622b5c35e40f9928607c40f38719154a26344f58b45166a091c06c80f889332ce41fc8b3d166a0f840c080d909312b5e3658b7a81f312945d140f781fa2d140eb8b4b16922d3c4a1803d07f22cf41fe81ef03e2079c1f28b35072a091c00d80d904d602b407b825504a6061c38c8aa5131a27ac07c8b3b094a0a4c14786cf02422d1c2c5817a81f32cd41358b4912861c64554898114ca2a9c4bf8b1b013a2d0c4748b35027e02b45a280d902f6162c5a3837701f2266c4cf896912e2259c5758007108213343a7850081ef250c00d80f71336267c4b48971143a26d41c381990876170464847d1930a299a07ecb49169e250c01e83f9167a07c41f283fd166a02cc06c86890e322a9c4bf8a73163603f45c68ad70fa22cea5c6cb4d072a0f84129818701e623a44738b3f106622ac6418303060a0f6c3bb82bf0586220c1c7874711f610443cd8387143a28844b4897115d22c4442088cb0e9e19642a04ad787f22cf41f081811672126624c8304877325d456b40fd96922d3c4a1803d03e2075c5a586890e322aa44c08a65154e25fc58d8a73154a26344f583f9167a0ff45a681ef03ce0f9459a80b3072a0f84123801b010602741358b43015a0ee459d869d16a21f44129818711d203f44198b471156320c0a1886f09ca12941b7829316821afc36586c5103a16c42c48a870a3625a42a08ae9096221024a8c31706bd1f46123801b094e1ab64a181f10e322a944c689eb03ce0f941ca89510d8a129414943b984d602b404e8083169207c43448719154e25fc58d8a73169a078c1ca83e10302036409f807d1672094c0c380f311d2239c59f88331156320c1ff86ac81fb239c47480fd070e0ee445f84cf8f0e1dfc420873f099e2ba2356cb490d1214dc5a6817b0b4e15643e88b510dfe1f0c156848d0d591f4645d88b9116e0e1c50e8a2112d225c45748a6b108214a43a785408f87125437f82ac83af00f41fc8b3d07fa2d3459a83e10f86075c5a247c38b3a2e54418808f0f961f0c65387730ede0bf445583b10599075e01e8b3516922d3c4a181f103ce0e54123801b0d121c64552898d13d6075c59d869d16a21f442ca8b470d9e0a4414981370d6a02bc405c007171a288a3e8c831101623b45a386cf05251ade13880cb01a205ec2ca8b470d9e0a44149813908d623b42d1c35f1681075e5a48b4f128600f40f886890e322aa44c08a65154e25fc58d83f9167a2cd41fe8b4d03de0f94059839507c2006c0c080d903ae0c0c1828b950b4616545a18b4709322ce4129818701be03cc07e8b3f070e0afc1618411071e0f6c45888ab0b9e215224cc27104f205dc03e822d0752051424c846283af0fe459e826b027e02b404e8b4301062d244a181f10d121c64554898114ca2a9c4bf8b1b154a263459383fd169a07bc1f2839507c2006c0c080d902f616545a3807d1672094c0c380f3167e03f41c381d70fa21adc0ee88aa8fa31f4418b835d145f1f144cec7bb0ffb0b743a346b790ae10445a086ad16a222ec36687f712111ab6437887305d20e3c15f82fc87ff0f740ef43b98a0e141426684c911ce23045e440fd943a288c4b4897515d225cc00384cd0a0212c442088e880fb08ac138403d816600f403e8b3516920dec59e80fd168a1adc59d8b3701320e5400d80d9173a095435683b90d6a300450e888512d228bc1ff46b7966e2cf406c8b770d6d03f60c083e1166e03f404c80d90422081c2fc81770606015c3fe40fd8132036407e82071672073462146ad803625242f18aa5131a27ac59a824701b20ddc1b7899d16821ab40bc4c01966e06041f080990422081c2fc83950d6a28744b489b102fe065c2cb85bb0c912e760c08b3904f211841bb8b3e96ef02640c9491d923a2d42569c9771546)) (q (ReplayFast.packedGroup 6 0xac01280270bbe2db431c89d504e209e414e829f18ea02a4047814b194a2cf2054c04f166a02a40b18733185a0b64414833306b5058e2c8816305b20ccc613c82b06b52756133804f001e009c2da80250af709c413c84550485099e2da85b300160414133857b0b4a308413883090286174439b872f12aa1c2a2bdc10504ce309c006800b166a028c2bd89d498870a5c14a81b3197930fe64e800692df2bd44b74a7b87fa12ac60b8a411486291c4c6897f130a29ec58d89ad0ade05bc40b853d185320d4474457b8b3e16d45b685b304e21cdc39785db12aa143c2bd870b02a230b2613c19f04e12756005800d0146275418b8c2396820db459a49d58b3e16d45b68267020a035c4ea85db04e127563e5850f0f761f1429884d70e8d099e082823104ce31d41c781a904f1099e08280d30f96032c61080d1001a002c2ec85b5184602945b6859f13aa309c61480a10bbe0be4133833c814b003400580a308020292611c7cb020a032c61080d301a2003400585d90b6a308c5b6859f13aa309c0508c290bbe143c13384d7067a0b0c61d4c29897614244008582984f167c2da8b6d01a6032c2ec819f0e6e177c28488290b05308e006800b0bb2028c0528639033e082c2ef83d909860b0c17e4c218b4a05ea4eac22b0bb216d42d98c2112aa1c2c61185df13aa1cba611c00d0016067c611872e9843003400585d91842177c0cf87371847167c2d280a298431cdc4eac00b0b3e26e63e284c28bb3173c2ee85d913aa09e463a89b9080a2574636820a98031fac3f8873e8d3b25d434e49d58bb217742e78c0112ba09e463a845513aa1cda5d8c8310f762ec24eac95d0b3e16940558b7311620f6c4ea4c0980aa143a602c42d048502ae0558009015130062ec85dd04f226e61d689b897f7072c5f4c5b1137e2c3c5444ad38e7e2b4c0034ba3934e298458c816f0a0214fc4744491926212ac2488b7a973b19f445c88e4972b1b4c36c85b0944f04b436f8afc940f189c3c4850693eb1d641d8895d12b6213a2ecc9f5004a04140078055021a173c2ec8a07144d28c61d882ca940f281c0128105001e014c19d82fc940f27d40128105001e01540278053021a173c2ec8a31144d25f64be8a06971b0e1c0e58b87943e2c3c4df4b7b921e244445b88b916b7216c42c880a95fb05bc4d3898d14f615d42b984cb15c3132440b4a319462043459a83a715c22dcc4dc4ae1985a2a1e18a835894630e9c2ee83cb18ea0e3c2148272944f02ac2cf850e93eb0094082800f021a2cd40438c7893731f243e2884e936b1f4458249b394f62ca457e42d785ae0e1c5008b0f143d25ee012800e92e30f841fd83fd167a2cdc1088923810e024c00748f5866a0d7240bc51d0a3e202e2d8873f11ea2a323e6c95d11511f1e256853903bb07742ef47af8de224823bac92116a11d962d287348d7b1dac3b285048d6b25fc53985468d5b14742908bc90a951a7655b873e8d37220c3b788308bc7146428788a900aa1dd427345c18dde2d1a2dec4c90ae915460bd817f027e09aa04ac6d108fa0a52044c089012a003a103c979137103f63e58b4481ef289c2d8897d152102be1ba8cb2807b00f40578c0c8167288c1c340af969200f405983e1048e006c0c080d901d2036c0758b39167e03dc05783f9167a03f45fd419192462d4207ec303060a0b0c07e8c7504f103f616f8c3a815f2cfc1ca8191136225a44b3800717f606041f08b39166e081c59d8127072a06444d88969143a1ad45438379167a02bc07e8b3b072a15442e040af824e2a944c689eb052a0a3c367803f168e02bc5188c548aa32cec59b839507c2060430385bd041a06c414789eb131a2a942f1867719c617842a84207840e26cc13c40f7807a2fec01e80eb167e03a459c80db01660f845a482470036060406c80f707fa0fe40f88b4d167a1a6c59d8279086a11845a786890d591a6e5a487c9169e250c29b8b4902ce1a2438c8aa712fe2c6c1b68b4110061a6c2d4850d012e022c459800f106608ac13b843511d11a6e407815d0f761f143a3849985ba0bf4197835c84ab202c1c340f780c62ce41ca8181166e06444d8896912ce2874543800700760de459e809f01262d0c007807d16761ad409380af01ee03f64a187c9169d03de2e085e30cee3392057caa5155226344c089eb14ca0a5414786cb0d8a012c2d88ce515c100f607e80f7007a02cc24c8b4b04aa2d240598b35007a03dc07e8499169625241fc8b3d07fa2d3406c869b167602bc5a3817706de053c5a045c18e321c5c2e086770d96315c0cc469b96961a6c29b83e10302036435e8b3901e62cfc181830505820afc161830906de2d0416d82dd05b21a740078747071e1ebc1a8835508ae08dc2194309827e0c2235ec17f04e209e42d3822f08be0c0c1ed88b10c5e03e234dc0d90d351a7616c80e709120e3a34dc14d02ed02be36781f103ce0e54123801b0d7a1c5c0578ab10522137e4c489f489330fe459e83e106061f1c5a2818101b21a6c13c845f05be2eea0ebc00712fa25ea07ecb35007a03dc05981d7169603f412acb4506ee1aaa07ecb4901662cd401e80f703ae2d2c4a483f9167a09ac05683fd169a07c40f38395048e006c06c80fd16761af45a3814309be0954079869d167e2d441b78b41103a0c5c1ae835f05ea12645e846bd8d9e) (q (ReplayFast.packedGroup 6 0x11dc23e847b030a0e1c50e8a23144a25a44ba8979142e2adc547837f18022e540748afd0a86097c092851d03b922c63138695199614042648817077e1504473871f94ee2b8c59043bf916e22e440541a3815620bc0d142a39122224c28341dd870e303c11441a39246018c055892701522ce44ad8b4f0896026459a87cb168a027c074836d16820c5c04986390d2a0efc4dc81a302de26a44bf89e11636098c0c081dc8347026459a8639024204b41ae835f16760bdc47681a30e5e0a8c10543bf905202ae08a8b470f9602ac2ac83bf166a16941358101116220c21dfc5b30b6a02a459c80ab18f6156464b8b4516860efc31c8b3717862d3430385bb12da1c7c1a4ccd310562d442dd80e905d616cc03187bb0f921f143a38b4f0eba1a5449483491676123c0b789a9135626b41fe844b12fe26044c289e11396291c12f81f90956084c0d88c1099a716ec5a2896d01d20bac2da806310561eec3e487c50e8e2d3c3ae869506922cec1b68b4105ba1254490835b085e23524b6c0e900c620c462987db168e200c3dd87c90f8a2d043a38b4f0ffe04bc3ae869516a205bc65089a915fa25fc36c8a73102e151a458c7c50ffe1ccc2da85b30aa21c2a3e3c47b121d16662a1855f0a0614043c0860f102d0efe0548b390e6e16645a287c9169e1a543e287bb0e8e1d7441587310b4a2cd407485b30b6a02ac63d8591192e2d1c5a182eb0b76018c1a48b3b0de2123c0b789a912fe0efa247c121025e2d0416e877b06c20d7424788ed065e21fc20482fc877f1f245a7844b0d2a1f143dd874713c229cc58d82630a8e152c0c087c7116224f449782f7169a2d44437877a869304b40b789a7135226344bf898b13d629cc2a3854b0a42147c25884b30e7e205c55a8ab90db613244b6897915fa28044bb80070382013414b83bf06920b4a61bcc3716a1332e26587810a093316258854a989b003405140ab8b6a31ec59e8c4d015616944018ca4997f311c5bd4cb58b622a3456c81b312e6001a35ac4cb09922b8440b86b514f932ce10c8215179132862588a070a96324e5d68a6295c315cc57085748bef12ac60b8a411486291440b898d12fe26044f58a7313960a542a385f703f523d647a817a98eb12442358a8704820a92626c6390e6e16944ea4c2191f22d3a5e0c0f7178122c63dd87c90f8a1d1c5a7844b0d2a151c2a587c7125e24f44588b5082c3013c0b045e78992179c28248b1969a21bc4584aeb8f8a1ffa2ecc7710a1d1266064800e86630d845a042a192ce001a133c00b001a029a0d4c4d7192502a663a80a9022b164462940a98152058c59a84990bb231d41338025001e014c02885b5022a06a413285df0542090c216842906b230b2150c163166a0a84156871f18a90a86150873306da2d0441588f4835302a40b18b350932099c012800f00a20cc41528c4d04ce1264012800f00a202a41528163166a09cc0d4836d122f2d04476c48915d50cc65a380a902c62cd424c8ca1168631d406c85d90b6a16cc0318b3b025a0cc40c0819f0ba209b459b80ab0e6230840b7870b135626044e581fb0c4e2d343e688b316e6245c48c833508650cc60548163166a2d1c09681150932176463a87c9169e099c012800f00a603642da80630bbe2f0c31c8b4d166e30840b789ad130a291c1398435066224f41b684ab168223b41ae41159942126408a8025137132be202840b071d328663a85b518f72db42cf873698bf12ac62f816e935f26244d7431986ba160c18c853298eb02a41338499004a003c0298163166a0db45a083350af720a41ae44998af616642cf85d909322cdc31c819f0bbe00ac4dc44998b6a02a40b1857b0b3e078c05585b30b22325c133849905ee0be463d8c75067a1eec3e2882b062a1d1c648836116e61dec1c7887f03521254121827698eb02a42bd859f03c6058c0558c7b18ea116c1e5882b01cd3276530850098f7058c61144998af6167c054816303c602ac59a882b0f761f143a3836d09322d02637cbc31165308663683fd17862d322bdc0a902c62cd462a82671842248c59b87b1168630142bd47b1812e022c007457b8152058c59a81e3105225544ae87b11842099c2ec85b309d231bc63d8c97193a1eec3e280530e8e003c16f802b004e077c2bd4c9d85fa1eec3e28c910e8e21fc3bd4c9780aa138a648c389071a0f2c073832298f71eec3e28747067a31d41b682df18f30d745a04c6f84ce30843d888290f962d145a380a90bb2018c01482f5001e00ec028895d169a189c0b18b3509d2256c5a789270a6e26e42bd818103520db40fd8b4113960d741b08981062a11ac4d58a45071e12ac1db848f088a10ec59d8387025a288c0b7897501ca25cc637457b8b6a177c390857b04f20ab4626cc4d18e931be06d80068f6302a413385b50f62314c6378829189716143e58c4a98df1bbc2bd4c6d87c231b23d8cc210152099c2da80630302067c2e881a7166e003c3e5805300aa022c5a185810f62301439b4c6d87fa3102602c95d07fa2d323d8c6ef1676058c59a8c53124e25744aa8b4d16a2189c0fd89cb1302291423e84ab06da10d45a08275101e30141ae45818b02161c3d8853298a720c43e2880098971eec2994c218152058c4eacb3d053f0de459a429d8b6a2db431c80aa82c7043461040a984ce17642da804f001e) (ReplayFast.packedGroup 6 0x2d1404880e902ce16d40318201130a26b40b78121091e2cdc4588c05095611ac23e8b3b05560ab41208051071a077a247cc5512aa0db45a08379167a02442d98087124615245a38c97025a2cec3dd87c51052123a100cc5512aa2d441b68b4106f22cf4051871d124e1a9459c85b30d462d3c22586a1168a02445a180e90bae172c33a8063139a27944f8825f0426142459b8087124615245a38201167611f409686df09560a5c1f081b104150806491831702a20aac1538489040223c451782fc8a1325545a8895d169a249c6028627095607e4235847d03620aa61548b3a89c72bac41842dd92522dea048c0a30ba6172c604809083530de41b68b3d168205543d840918146172c2e9809103522d1a112c1dd0452063461f41a98352143a04fc97f0426278412f4091814616cc2e985cb0ab2138c0488b3501461a845a286a5167216cc3518b4f0ba6172c493895d12aa2d345a8836d16820de459e87b1062e027a07ec225166d027e031844b06da2d042ac85bb0b660de459e809f166e143c26384e70eba1dc416e85088123028c04280910136003c59b81a3168e176460280fc8bb3040414e81a30b6616d42e585d30bb21c2c39a40fd8d4a2ce42d986a3169e112c2e985cb0baa16ec2ac85d916a203f45a6895d0bc517664aa84e390621764273850e81fb24f4080829d167619d407e86df08fa124439c8968853b04fc0bd40fd82021fdc5a0814102f5028e14e84e30b4a028c0bd40ab836e184c0fc40a9877e239a051c4e3053a03f45a380ab12ba2d340518b3d07f602a459c895b169e112c4aa8b51124e16ec03180d9004a04440808b45001e1ac434a803b00a2014c0428b371686189c3c9896d168226e441486271672249c2da836106ba11ac21384ab0482290c522897f130227844e58a651602098c12f81f90a0e22740c085e7196620cc59d85df0e420a9a271c0a313a9130e2348b3a863306cc522898114ca290c4bf89e104c6097c6598bea853f018c184814b08d202445a08b371686189c4b6429d809e03f45a380ab12ba2d340518b3d01522ce44ad8b4f12aa2d4449385b50b661f2c3dd87c5105220bc5a287470eba05c414f829d098600ac18c429d8d2a048459e83fb089616ec2da80630c0e2db431c829d16862cdc0b3879312da2d040a58b3b0dbe11f42fb84ab0962292c283898914d1130e02785b50b66177c0138319801e0c64385872e863304fc0a88c22853f256c3a3804f12aa25744fa884f07120e2c1d6887f067a0334191800f069e1dec2718091053d05c601280c302e2046207ec0ab12ba028c59e895b01fa0c64027800f005600a401280270f8a1eec50b85df109e0eb4261833c942f2cf414e814f19491ff6521897f163623a44738835077d130e1c58323029e0a7a18cc7cb0ffa2d0440780fd0b22028c59e85b50632003c01284c3053d0c66029805506311ff605183671679130e2c8817a81fb02ac0518b3d12aa16d43e58ca5001a002c2c8880f02aa0c5c1af835d07a60b9c3a087450ef22d5c2c186ef0192126c1c5842105960cf2051c0a3168e16442618b3501fa2cdc04f8923010e0db45a0854982aa203c18b85b3142e15241ae852f0f8a1ff250bc4e50ef2201c1ae45498b06203c61640fd8a9203f24a8c6810432097a2a4c0ab0152028c5a384c3166a25545a88a1716861ec44a8854902aa30b22a4cb3912b62d3c2258b3501d21a5460289270956290c4bf89e104c6060458d8a730b6a2db42c8895516a225745a685bb0e5e1afc50e87bb0f8a23a43a3883309ae177c2c184ad0a36152250ec7db10021d24248495188d611f423d8b3b1682054c4078950942f02a459c80ab01462d1c2618b35180a078c2c8895b169e112c4aa8b51124e16d427488b106da2d044078a1d095611f459d815d142d28760548b390156028c5a3806309862cd4074895d169a0db45a0880f03c613a4458862712b62d3c34a8c050b22112c2da8a43148a291c4bf8981130a27844e589ad04be07e40b7812104fa2cec50bc6ef1895130e2c8826b034704040a1817a814702ac0d18b37180a02a459c895b169e1f2c5a28695089625545a8895d169a249c2dd806309862d0c313896d16821f14051499d91fa22624b6c7f708f612ac522898114ca332c4b4c4ab148625fc58d88e711d220d424886d9077d028e4e980a3166a09ac0a08317133a0d72051c9d3015625745a681a3166e130c5a186270b66156464b8c0501522ce44ad8b4f0f962d1434a844b12aa018c0b380e912da028c029804f12d20d824b6c4c313a602ac4ae85b30ab2325c4aa80290f761d1c16e877b05fa0f4443f496993a6249c23584ab14862914523897f130226144f089cb135a097c0fc816f04fa2cec3dd848f891e1d1a458c00b1899130e26180ab03462cdc3e58b450ab202a459c895b169e112c4aa8b5112ba2d3449385bb0b6a16cc0318b6d0b3e027404587b1166a143c1b684c709ce1de45a0875d0ee20c5c284c35d06b604840a8846b16761b7c53d44c38156068c59b8c050f960bac0548b3912b62d3c4aa8b5112ba2d344938325104616ec2d980630056130c04e87b10976142459a836d16820c5c4e987bb0e8e0b743bd835b07ae21fa261c4ad168a1a542258b430986189c3a488b114c62994533897f130226144f08a73148a273425581fb08e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cec3728b488e6f1cdc5a4472f8e5e2d22396c72d16911cd639a8b488d77236412285370d75118e46c832508c5225646c870d104623ec4b1481b91b2221447d882312bd205646c88fb0e1a22144b0469796762d345a7869716911c0640a881b0e8d0a9615682a50cda1c02427c37906e2043659a810d167d20864a588491165200e45d83868ffb18941fe87190f97226c3e4caa90f7f2c0c580476592420f5c48d471d8da21c5a384c91f124223e443788450f4e1d1a07cc8cd119e03e442288470e8e16e43178b7481f3320c07c8bce8c7318e431685b88c87190c59b4707880e067410846ef906e20d45ad46a1906e061c30f81fb186a227234dc989142917de3df8b3e8bc711f409686df052d17560c0820984122cda2cfc4c1112e22541fb861f01ed166647388e90ac722ec45c84c1906e20e407b4469818625ea232c35d00ba0a921b0c17f02160c240be40f781ee0e1a1afc6250e2d0d7615282ab0bfe077a1a4c7c90f962d3c5a2833d8d1224b438a40fb954a2aa44c6898113d6272c14880fb03e90b6616c838901ce0d6c18cc04f019a003a181c30305fa00a4166420b8e0e16dc38442018e8a0b8c1ad8361019a0c8204cc099167505c62358479014b0a9459d40a3804a0462048c0910b4a275404885a5166a028c394859f0d4a1a842ea85b50402248c1a48b4d0632082c05282f705f2101c1c7836d06362d0419e817110560d72105c5b501461754048872904020d245a6831912461a9459c85a5166a1a845a280e90b66167c2c88c97168e2d0c38d86a3169e175c2e580630416112c49e835f08d20b0c17a84650b96175c10586750b7616d42d98b3b098204b41ee816f135225fc58d8c290ac61dec61d45638fb61ffc5138b5088d3028c2ea85d70b6a0244394820106922d3418c835f0b66172c10589230b4a2cd438d846509820f6417e4465839e0e3c14f8c2c86bf0afc1da4349881a31ba18cc0910b4a308c21a82011246028c3528b390122169459a86a1168a03a42c88b470e3616cc3518b4f0bae172c33a85bb00c60c5c18c8b3b025a05bc4d68985148e0d241af83e105ee32c45a8847d127a12aa1afc5d70b6a16cc260838d08c90d261c4840718b10c664918317086a02b40f18b390b4a2cd42c88b470b3e2d0c5a28b4f00c6054449e829f08ca0e4418c882b06bd0c6618c827b01d211ac24a8b5109560f9c1a489df13c227944f3898d12fe26144c38b271352298c53b8b2302de30a409485990966001c4b9897712ea25e45468ab9172a30045bd434981d2098c12f834902de26a44d5897f13022c6c532846911220a8c44984b316c50d26094820309660d244bf8a63054611a42a4cb21130a29dc2a54469973a239445d81dc869329cc58d8c290b32150c53085630aca32fa18cc0e914862914523897f130226144f08a73163629944d68263185205bc09485990966080a14fc151046e122415542018146024439485a5166a1a9459c85b30b222d1c59b86a104022d342cf8b430c4e325c38d83491689080605180910e5208042d28b350baa16d4637840916e60bdc61688ed062a309a100c0a30d4a02442cf85a50d4222c459b8b39166a1ca45a280e90b222d1c5a185b30d462d3c2e585d50cea16d40318b3b02c204b40b789a9135626b44bf8981130a27844e58a47089631b412f8201169a31bc2048b7305ee0a7c255836d125e2d046568b50853f11ac23c829d950e2d02100c627127a31aa04cc6b1020211a2048c0910632138c04c41a39312274204cc091063220c45a880910632028c2e585d518a6200c3dd88210ede22a414f8b4c8123152404c8b3704022cd40488b4301461a9459c85b30d462d3c2e585d50b7616d41358101053a068c2fb8b510e16178c5a6895d08061a6c3e645498a9217de4aa84e28a93028c2ea85cb0a9217dc5a68201166a09ac0d18101053a026459b809116861a9459c85b30d462d3c2dd85b516a21c2c2f145f792ba22ca2f1c26b03462d1c080867500c624a431385f7106230140bd844b0282178a2fbc8290e69178e4b68b408bbf085c10a82548bb306dc65a45498632138c18c80a30b9617545a88c41053f16cc05186a3169e24bc59e8099166e0fe43528b3908960c641008b3501222d0c35085cb0cea16ec2da80630f26189c14f854916761d9435f86ef02f62d1c0128101014e25b40288053168223d44e987db0e9231d22a4c92f08fa12ac5218a4512fe260458d89cb160230a4055889b10b202a2284ca8d0b610c6659e8099166e080459a80911686028c3528b390d422d142d986a3169e19d42dd85b500c6249c4ae89550e3a30145a68b5108961e4c313829f02f603640128101014e014402a8581168e25b45a08bf70956290c522897f130227844e58a6504be07e410985e706320a9a14fcb371686189c59e87931672112c031812102e20a7c59d847d095629144c08b0111362164284429f829a0a7c5a3450988fa305c3fe84aa8133080459a80990d62023459e810102f62efc652448f867a1f141d182ca8403028c3508b4501222d0c3528b3901d216cc3518b4f0cea018c2258c5512ba1c745a6820114862914523897f130226144f089cb135a097c0b782130242123c59b8c050c4e07e40d8827d054f0a9c59d420198aa25545a880a30e3a249c3528b390b661a8c5a7844b0d42) (ReplayFast.packedGroup 6 0x2d0a322cb4d1692191459b463b969a18ec5a14637969218dc5a64635969218d45a1464196862d243208b4c8c971c340f184e90c9519360f1870d110a1932324c70d09d2221432448a7914e2d323e7cb3f0f9e2d122fbc5f7168927565d98b4291df23bc5a748eb91d62d3a3decb3f0f7a2d3a4e8cb8916790cbe1978b3e86730ce459f47b996961ee45a247b796961edc5a747c196961f045a7482b90562d2a3e2cb4b0f8a2cfa3ddcb4b0f762cfa087cb39168a043c59a417382e62cd219ac335167d0cb61968b3e84db09b459c4337866e2cfa19dc33b167d041659f81051671040659f8101166909a61348b3884cb099459c41079672041c59a40ff967203fc59a49b9969632645a7458f96862cd42c78b46935b2d2c5d28b348b432d245a185a1166926365a48bff169526265c88b348b1b2d2c5a1858d168d16465a58b490b222d1a2d2cb4b1692169459a459396922d1c2c98b34930f2d2c64d8b348b2b2d2c59a8595168d244e4898b508e431c845a4482990522d2a391c72316911cae3958b48905f20bc5a5482d905a2d2a393c727169125965a58c6116a1254e5a68b4912a62d424accb4d169e25645a4494f96a22d244a78b4e92bb2d2c5a6895d1691255e5a58b4d12ae2d3a4a5cb51169a252c5a7494d96962d444a68b4e9147228c5a6495596962d444aa8b4892b72d2c5a4895b169d214e44288528c9f221427481e30c9d208e44288d910461c344b242cd864a0b3208fc325048a059c29b811e8233091429b8167023126165a08bbf1669046e12283250a6e059c08d481f8ab2208c47d881e910723ec44144e589d21392273c55909cd26065a58bbb169d20665a8881916811f6619288d9104614dc3ec47d391b2208c29b87d28faf236419285370fad215646c88548b07160c5a3497f969e2d445ed8b4886b70d6c5a0427984f22ce24bdc53716ae2d1a46ac8d911a9235e47d88d68fab236429b832510461f52492c92516a125e65a68b5117ce2d224bbcb5116822d1c5f18b4884830914120423f848a09ec11f423d84f6091411e497596822d3c5e98b5084ef09dc59c427384e62ce2137c26f167109c61388b3884eb09d459c4321864a0c8219fcc1d167d0c7618e8b3e862f2cfc18b8b40863f0c7c5a0431b86362cfa191c33f06450d5e1ab8b4086ab0d545a0434f869e2d021a8c35116810d361a68b4085eb0bd459e42f785ee2cf216dcb4105b62cf2173c2eb05cd0b961728b4085c30b8459e42e9867e0ba2171c2e316810b7e16f8b3c9103221444041e184f607820efc1e303bd06ae0f18245035525b65a88bd11681119e46c8245064a119a207c88503c6103a22bcb4f08ae2cfa18acb41062a2cfa4b4cb51169e2f7c5a048d391a62d4211ac235167108ee11d8b3a89172d442458b40893723ec13d849a86a70d4c5a0449d867e09ec47d849c893f0cfc13d88fb093d12565a88b3b092a2d02246cb51091a2cea244cb3b09122d022bfc57f168d161e2c38b468b1316245a3496396922d4459a8b4117e22d1a2aac555168912f625e8b42897712ec5a144bf897e2d0a4b0cb35177a2d024afcb35178e2d02490cb4b17322d02182c305167908461088b36841b083459b420f841e2cda48fcc15167922be4578b4c915722ac5a645158a2a2d0a48dcb4d16ea2d3a289c5131685146628c8b428a2f145c5a14915969a2d0c59a8be51691143e2878b42906320c45a548f997c22d3a053c1e309d20bac05345a78e1a156429b882309d2169a2d4c70d02ce14dc27485590b51022e5a1808b167902765a18b35013a2cf20bac17516690be617c8b3c840b081459b409b96862cd404d8b3691eb30cc59a408d966a023459b40979686025c59e4093967a024c59b40fd81fa2d0a047cb3d011e2cd2041cb3501062cf2050c2eb03c6059c05042cb85d60b2a297c52f168d14ce29b85328a6b156429a452d8a5a2d1a2a7c54f168914c62ac85370a6115362a68b44823b0c9412285370239045e122832502ce045a0afc33f04f6059c0af417782ee2cd2155c2ab16750abe1578b3a855b0ab459d417d82fa2cd22c2c585168d131629b84c4835f09140d741ad83c606b2317cb430c5e2d32315cb490c562d320edc1db1675074659d81d1166d1aae5a286ab169d0cce1998b3e88b72ce422d8b3e88c32ce459f8461169d044e59f8113167104360868b3882232d1459a8111167d042659a8109167d1c2e2ac88fb04f61c2a0b2c33f0ab209ec0b2417b82f62cd20bcc179166905fe0bf8b348aa7154c5a2458b968a2cd42c58b4682072d140818b3482172d140858b348b2f2d0c59a85971689166e5a28b490b362cd2476cb9f169516765a58b350b3a2d12466cb4d17862d22357cb4f0d5e2ce2354cb39169e1aa45a446a3969e1a8c5a447258e4a2d22394c72916911a7e5a7869f16711a9e5a28b390d4e2d22359c8d90e1a14dc35946b991b2091438685370d711be65a886f9168d1b9e5a386e716911ba65a886e916911bf65a886fd16751b8e5a886e3169115de2bb8b468e371c6c5a447038e1a09ec2ac87028417156438688fb04f6082a459c70d0ab2322a382c70d11f609ec38246f596761bd45a346fb96761bec5a346ff968e2d4437f8b3a8def2d4437b8b3a915324545a846f196922d443788b3a8b832d242e08b3a8dd72cec3758b488dcb)) (q (ReplayFast.packedGroup 6 0x21ba5c0c3fd128e31a2458c92712ae256c1fe862111612dee22f80ff04dd0e8e17f83a318352dde1d283af05f92dd6518845d11f226e43de82bf0e8e0df41b78b5d169e09ac17f4b51821226125a7c31702022fb25a6c379130e2d2e1b38aea969309141824b4789b2161a5a1c93110b2244243ac54b095e21d25a0c4c700c12cfe4f28a7795c629da59ecc8102dd2cee084826b1673003c16d82fe966f1e0444d4b3581b205da50fc14b0b45246e238847708fa2e3247dcb0f143e0e1a46bc1c9170e0e1a458c68b18d121d62a585470962205a3d4c38b146228bc45888fb06ea0ddc3d489810f62235c5ae891b10ea20c42da8c1b130e16943258a2694630dec4e9c371137123ee1c588b106ea0ddc1b889810f622d7448d88751062306c17e89870b4a289c1d4864b0b963082458c9b90f7a0dec3a3884f857e1c365ae82fc8c5f18bc31d85b88e030ecc2ee81ac8ab32d1c3808b40854b23ec2ac870d054a2cea410c84f167120065a68b4f10422d423b2c76516a11c265a68b510e122d3a07ccb4d16862cf45a780f916a118e659b863916911c1e59c8b370e0e2cf2175c2eb146102465a58b3f01222d2207dc70d01f51ec65a589d3168114de59b8caf169909165a187b11679058e5a48b39167e2cd40b18b4a83532d0c0d48b4682cf2d1c4008b4a814709140b38537014516065a385370b0113a62ac84e9192d078e0f1816709d222c23ffcb510ffe2d2a3e6cb4916961f345a6435d83c60d7459d446583c6119459d4917922e2cea14ec29d167d0b6659e8b4105b22cfa2bdcb4b0af62d025a2cb4b17622cfa04ccb35166e026459f492396962cfc6298b46822b2d2c59f8b47022a2d221a4cb4b06922cfa271cb511696138c59f47af967e324459e432596762d243d78b5084032d041928200891f2d2c59f82eb091d0a7e5a0829f167502265a18089166d0c0e192830316790d8659d8b4506c22cd213dcb3712462cf2133c2eb09d2078c133416182ce09ec2ac816091ef2d3459f88f716792dce5a68c4f1691039e59f8b4101ce2cf23e1cb4716a22d043e18b3a84d72cd41358b3c8d632cd43588b3680fb2cec03e8b388aa32cd459e8551167500f6386803c89872cdc2618b3487ff078c1ff4b6d968e2cd45d58b4096c72cdc5a08b3d166a2ddc59d4193966a2d040c98b3a89732cd45a08b3b167a078c25c42fb969a0bec59d48f1967a2d0459f88f116750c2659a830916752d865a58ca716892d5e66c8b34964f2d2c5a88cab169d0cae59f832b16792c6e5a28bf516852c066428b3a95fb2d445cd8b4095d72d2c6288b3e95732d2c59e8b4f19522cd255bcb4b19922d42546ccdf16712a1e6418b4c94f72cd40f18c73167529ce5a08bf7166923665a58b4119622d4224bc70d0a6e236424b4a67966e309459a46b78d6e2d1a402cb4b100a2d42404cb4b10122d02408cb4710222d42409cb4110262d420d2c1a51671069e0d38b3890eb21d45a6487b90f62d4243bc877169921be5a8886f169908b659c822d167508be59c822f1675227e44f8b4c914322845a6484b90962d32422cb4d108a2d3a14cc29916750a6e14d8b3a86b30d645a04873969a21cc5a841d983b22cea424cb4d10922d3a426c84d1699090e13d824283372cdc0cd8b38833f2cdc0cf8b38833b2ce40ce8b368343068459b4885966e2cec4428b60839b2cdc0e68b3a83fb07f459b41cf966e073c59d4401967a100459b457d8afa2d1a26bcb4309ae2d1a438c871169929965a88b4f169a2d245ee8b40919f2d444678b4e903b2d1c5a0881d16a1246648c8b5091a32d444688b4e89272d442498b3a914b22945a64403969a100c59e4405969a101459b4409969a102459e4407966e101c59e440b969a102c59b440d969a2cf42068b3688bb2d3c22e8b3e88bf2ce422f8b4e88ab2ce422a8b3e88b32d3c22c8b388c8f2d0c5a68647166d0b261648b3e85872cfc1618b3c858f0b1c59e4a4b969e2f545a642fd85fa2cf217fc2ff16790afe59e82bf167d0b0659f82c116790b161628b3c945f2d345b98b3c944f2cdc6038b34943b2d2c5c08b50942f2d2c5a88b83169d074e0e98b3689b7136c5a141d583aa2cda26ec4dd168513862708b46810b2d0c0428b34810f2cdc0438b3c81032cdc0408b34846308c459c4237846e2cea11cc239167508ae59c822b167505065a081411669051e5a08147166905265a381491669050e5a381431669056e5a3815b168105565a08155168d04fe59a813f167505465a081511675055e5a081571675051659a8145167505665a381591675054e59d8153168d052e59d8b4102962cd2352cb490d4a2ce2423cb4d108e2d3a31ecb430c7a2cda31fcb4d0c7e2cda43fc88511f621fa376cb4916a21bb45a344d5968e13545a1452b8a562d1a2bcc579168d13665a184d9168d053e5a38b41029e2cd2403cb47100e2d2a50acc7716a1203e5a38b4b101e2d020aecb471682057459d414d968e2cd40a68b3a901b2d445a0880d16951a665a4869916711bce5a886f3168d1b865a386e1169108ce1198b3893eb2f2c59c45578aae2d124f5cb51169a2f145a447318e622d22399c7331691190e5a18643169107fe0ff8b368c632cdc3188b428c672cdc3198b4c8c5b2d243168b368c532d243148b4293c32d0c5b68b488a1b14345a1450b8a16) (q (ReplayFast.packedGroup 6 0x2b8c060404d95c60132011cae300452a265818a8894472c0c51143c996060f224c5cb0313151e9658e87a48ea32c743a84a2d963a28b22e4cb1d0b91107e58e841e95272ca45494a9196522a42514cb29145128865948a2093272ca44c94991965226424c1cb2913051e9656687a4952f2b443d24a95959e1e92549cacb0f491db6562876c95232b0c3b64751957a1d42545cac10ea12a2655f87508e7f2aec39f4a35956a1cfa519cab30e7d197e550865e945b2a7432f4a2b953e197a514ca9b0cbd17c654c85f094472a5c2f84a21952a17c22e4ca930b9116c654885b093332a2c2d84997951216c220fca35083d264e519841e879328b41e4499194560f221cfca29073d0e1e510838681832664060498f932e0302026c9930099262e4c8804c9307262c026496b931e0132011c9830045001e4b58006825704ac51140f9945e03e2162c74105892dce2db8b72970318945c0487b8b6e21ea60ac94d18291c264a5870887bf0b7c1ef48f7875a23da3fec9470ff929964a58a64935b26b42d2496192c2052a5ffccb3195d01e603c8bfe97cf259455b4b3581d62cd25abc12d16ad0e9e1d38be694e711ec5394201871a0802533c3fd14cd24864a089209a2725942714d118b1a248a34bc9590d2d1f0e0ae87c293d7254c4f54b4d86f62d324bfc94f12fd01f607f807c92f3254c4bc43ff8c0a0ffa687c5830b0a1bec2724d0d90fe1dea685c157001d138627085829a1309e413a819b0456003a683c153001d21ee374887b085534164688c20996b02ac65a81f89a070cc406683209a0306dc3658296859b0b3417f4cff83620a5a67ec3cb04ea09e421483a5071d25be465800712de2c4267dc21519d917d62fa851290a73084429827299f3098c14b81e519d933de12f829519b6277a2a4c4b10a9230a267ac18304c533ce266850499e3324c2834cef8ba206b2676c1f903f606d40d9818503060952356c6ad0a8d1666494859899d7217444d4ce999ce042c08189850d6205f2673c17f02f605043584ce58b6a1c2a62cc7c10f6220c2162cb5d05fa306c18182c50631272e14889cb160627ba5bac21117ae2dd42fc82db03c1270657a89c08dcf1b9c62c863899c3188438c4cdf82aa003a66ec08719b30b6c60d4cd78b6a192266ac7630e7e1e5c5598b0d158d334e21a88e69993131c2894cbf92761a2438c4a5395b2294a1e7c3cf096932e6444890c8faf1d143a087d698d323a44738835106e0efa04cc099195d1b963728c68995f05f4657817e9967021447a8309001e04040bd4cb18aa2326c657c1090611329e65586b102fa329c0bf4cad8212003a655c101028605ea547ca8f0b6132a641c88e8994f04240a4800e994b151c290851f15a5326e0be817b020209aa64cc3eb192f06d40fc4c95898223a2648c2bf17d9322e0cd826e990b13742894c8397da09bc11583228f171e2c5dc4a23824204b463c85870b060c5c370853292cf07e405581fb036a06cc003896712d62c3458789b115e621b444c8839106e0662172c2e518f125ce2a3854b0a3e148425884b315a50d263688348900706d40d981b7000e25ac4b98b0f15b22bcc5118803182532065be89a898f72d842ce8809106131de2c8880f106131d6027816498e731ac466869918df1b943994c6b8e6e1cd4352869918d31bac2dc4c618dce233462cc6990dc21cca373c7370e6a1a9434c86e70b71315628e8521193d314e320851898a317140108198944b28941c34c4f935e2c92626c8ab18971d4c42a4c27984e23a2215cb8b032210ac46a4c3f84ea09cc01681ac987706140c388408d6b1ad42ba4025804a0472619cb0d19292f660318bd885432c341504c2d8a3619ca613c8331155309629485b1197229aa611c1530b0930763228736982f22ac5d388470c95303e2878c0f0a2d30563ff886f11a22472608c1671061303e01584c4981309d4139802d0e01301e1f08c1a980b145c28c87710eb61d1a600cc1b07b208325ffc06300ee100460d475993721a2414046698cd2160a29cc5390a010ec61d8875905992fde2c385830cd214ca5fac24505fd2fc663c8331084e0c825f4c37517d12fae338824297d30df45f44ae5820a044c0074aad955a2b944134be9981a1a244dc4469809e11a25f3c3030eb20bf2175c75905d52f965f481c886330d6c18c833087bf1dbc60d805107bd2f8e096857297c3191c28b4bdf857e101c1804bdd8ee60b9a572caaf15c9257e3f3895e97b7136428b4bd58e9e23a24eac9d510612f4e49389371292250c50b4bd18a26145c2e684c4979f18945e34bcb942a161a5e3ca2f06092f1645c88e697871bfc2c34b3b82022cea5dfc6ff0b09284e58e8a12977b255c4184bbb8c0e188428c4bb38dca18e25d8c5ff0d452eae0e882a8974b19146204b9f923607e25cdc21305292e66063800e972b13a43bd4b9188d624725c6c6210c4a03f21d4cb5d07512e2602982e88d5f1abc34f85b887530e841d482fc874f0e9c1d882fc970f1f043d84b8388d611ec23e814b066125ee2db85f312f52dee07f8107001d1f1e3fb87c696eb0e841d4830095732d744c048b18dee09023d4c389071628c45ba836306ea0ddc47689810f822d744048b77074602741358a27028231e419880d108d62dec22388b1106216943458ab91702212451788ab0f52) (ReplayFast.packedGroup 6 0x366602b800e89a7134c52d89b68c5b1bac3164d97915a341e0ac8d069b2b00841014d93906630c261bc8b5186d364669781909b1f24ec6704d8d8c2a2a3a6c5c8b511c536263fa869c8beb17d428c45fd8eea17f448e4d87830a2f3411188c70165361621b8a249b0708b413a4d8184560a9a54fc085153d35fe0e58bfb137e06240034c15982a2aaa6bec19b061135ee03181769af30c240e682a681ef22ec45c80f689c30efc4864481890213826bbc4c90c22141223fc21708fe0a52315c62b0e6935d60378b929ae720d44714d7183b601826b7c86f115535b644e88990f0221b26b5c63f0b71213643888730b7221341c74255852e06cc12a4d69845a09ca6b3c6fd0b71359645b87eb121d18f6307863c9ac720dc30d889c9ac3215c44c4d5f8992216c2ba891115062cc26aec2a50be60ab2140c8370b91040e08182809ab7190c07e85169a97352c13c4d5984f60b6c16182fe98df0f2c207463998de18e20dcc1d7037214425dcc7891771355e26682229aab0bfc18283cd05d1040e1ba81029aa722dc4734655917219544734d5194a206fc1c34d4f916e243a6a6c6430e6d352e2118242978705745e14bbf82ba2efa0ddcb7103760a8266fc15b19bd297e52f84d09a931a741df80b310ba24326a3c69d172e142410f8b9295af20e456b4d45986626c40cb4d43906e14226a0c91701cd34fe090812d122e0cc2618c3e111550fce1f98c309a7b245c0a885a29a7706741374d398456035a69bc4cd1305173e2e78c4a97b32f641314d35865a0bfa5ecc4ab052e0f845ec4d33853a0e3a698c007172626fc51281c91176216c4864d2f891a124c1c7410b9136042c2824d2d91762392695c00f04f634a616083049a4f0edc1c745f984222f5c2fc81e09a4b24ec5b543f590720fd444e4d23839a003a37dc6f50df616e2690c1d1055934660d880a49a2f0b0c17e4ce9907232ce45d88b715ad31ee0c0826e8c9317443244c158fa214125e2c2db02ae0cc25b0c38b081d170e5cb8a550b852d36264880a9637270c44d889d10ba216c41c86ef0166072411082928b3b3374007410b8bd621b2081c59d02160a041b1814b02f60dc40814aa38d9a1c5a4c9c18703ba0972076c0ed19e91ee618282c106111a1e21683208207042c081859d04d60d8233cc1870d0e098a2a7c6791789042e085854f0f7123b63f88b428f7316740858c150615155658d89848a9f16742aa453586ce0272270c8bb121d0c2e0bf817b11ea2612085cb4d182a042c4ae8c7a821730542a7859d0616043c0858111157e26142238b610f721384185c2810b3a2d3460a8ce70a9e0c2c29a84470f7323b436f893108fa0ff431384ab148629045228c3d19b6316c65986930d0216c468b85578262085414a430b8502167460a814f02f2018c5a68d190c4e0ff429a854f126211f422384ab148a316c68a83fd126211f422384ab148a316c0fd818703f206d464280ab148630f452088ed0d0216645478cb50496289445d830b132514d62ce86a715a233a40bf817b04ce2a8c4c2814f0aae009c3dc85350cde09c267cccf7042e08545218a41148a2df466d8c5b19f1347e1b38a269a3334640858abf15762d8268ec0ab09ea17c2340c68117892d86040817c966f2a3c5ad8b37172d13865b0880709c1346e44e86ef113534660bf817b011a2aea68bc3fd1a2a075c0348cb49a2b060c03981fa8d2720dc34988e8998f08545e64cb3836e132442d8a22969b23b45a6810f0222111c2a7893708fa2afc08186d10d1a0d8c38a8ab1183e12ac1b883e104d63362270c59d09c22d82642c3f7186306140fd4b4d8b3a2d340bd4c1586c60a025ddc009001605925a6c59d05022d341b18984969b002c5a6817e968f1ac40bf4af5942a1bfc5a34555957e02145b0855519090b361d182cc8a9f2d8440282810b3a1ee41b8836316ba2bd40858103130a2fc2270c54f02162afc55d84e0969b0dc41354b2989922c7623784750a222bec4364b0f829a2efa586c62501362eea581c219042e266458888cb11cd2bd61b8836315a12b8e2c28363029d2b663ce88e695a305fc0bd814104d518b63168734959f1ba4566c6e30b711c2e2d985b50b9a1c2c3974acb94da283a562c873174d2b0e5ae82fe9547013c5514ac186b2168c3b9881e822f002400681170b160524041817c957f042c081800e9023056c16d83308d6f1adc4088746957b2a3c57c886a84ab0a5414b8215042e06d412a4abb8292050c0074ab59726075c5cb88c30b612ace49986d10e29170e2e184b68df321c437c8b8a955f1e1c3bf869c954700ac0074aa182f605fc0a48143153f23d40074a9d8c4630c44134a9b82f605fc0a1826a9097184c31ec85b113518c631e86310b71017e0ad833100be161a1dac2c710960ed207cc94b01f121ee3a2887a95331d0460a4a3f86e22d324ddca3f137527fe51f89fe942328fc5084a8f95462a3a536caa314d929765518a5c94ab2a8c52a49a5954626924d0caa31341271655189c494b72b6452d4a1b95b2286a4fdcad913f5283656c8a0c94072b64501499995ea26621c3caf5070d294657a8cc6949b2bd452849f995ea27e251acb0f1469265e5878996800f2c3c0034a33961a28ca1cfca4d073d27a652689e88cbf2abc32f4a83955e2a0a4f3caaf13cd2a565718a948183)))) (q (q (ReplayFast.packedGroup 6 0x86455587d11562307c49b86d1052e011c51f803f009606fc0e082ef0956112c51842ef85de0fb42828d8d144918260048b7b033609c203ac0750242002c1bc83710d623702178c19b001600243588b7b0bf209e4137838d0cce090a03ac04700ea28fa172c4d7130101d61fc86d1126e004403d86230e2e2ac455581a3183e1f441f481f903f612ac02281b7146201ae1cc844b087623ec6198a2514b226c45c98c5102623302023c103124e0de41b3837100ea255c4b2847d0da20b9419e8ab115562a940d184df183e1f446238821008e01ac005801105e212ac222843b0c120c5459481211af6377431183e903f207ec47d8c33008a200c52c89b10262379c0cc4b298022002c08186d1067a2ac426f847d052e06c459486b1033614dc5eb4b2988fa1b44081833d1562137c14b8095154a311c3448d01036a06cc4018a25161b087c6d94609820601d44b286d112ae0b9419e8ab1183e249c23e837909be2084023806b05e212ac21a800b03462a9c5d686090d120dc41b38bed105e1f140148b470e8e05e403d86230eba04840a7896103f63404123887485e3002c1f083f90d62066c6ee8bd7024233fa035c82106ce0de45944047820601d44b286d112ae0b9419e8aab0fa22ac460f84df154e30f423e8689124e112c58684ab00d60bbc1f183ed05e21414023804b052d2ca64c2882f02f52c36081807512ca1b444ab82e5067a2aac3e88ab1183e2a9c61e8b7d08fa1a24493844b09560bbc17683e307da0fe41788507095e12cc6e78c1d01be080a410c10300ea2594368895705ca0cf455587d11562307c5538c3d16fa11f4344837106f2249c06c882102020424225800f095600ec17782ed07c60fb46e782f11bc90b96304837106ce0de441487c50e8e2c340808109066a2614172800e961b0de44c38367061518560da81b711f63342304c3710f750bc630a860901ee239a03ac3710f7637d4367810306e20d9c1bc89270eb220bc38a8aa7175a01d41788625161a12b42a580d919cd0bc603a8df50d9e040c49383710eb21c5455487bf1562307c26f81a3154e30f45d687c50e8e1d74518882f07f60de43c582f116ae112c594810d00c605fa5abc4ab11d211bc41b883918661444527873f0a3e37ca594c44b088a10ec0868387186614444cf89b10e7e147c2a08547003a314407a81fb015a2d1a178c3fb06e20d9c23a84ab0896043459482f107d2339a594cb57113501d66fa86cf0206249c1b887590e2a2aa43df8aab0fa22a045588c1f09be2a9c5d687c50e8e1d745188815105e0fec1bc87930c42226c6fe83f512e62ca406c84ab087601d45abc3c716ae0a5a03ac7931bfa249c08188fb144a2bcc6ff80751af62e4c0908521052a02c42a34b298f2637f41fd889b08ea11bc47d8a2515e637fc03a8b930a4204c42b9856f0ece2ca26ffcccb021537f60358cf29bf715b42b9804709a137d66fa8815146137d61b887bb06f237f44a6844b02060d9c0a7880f0b2a0fec1b889271bf637d426b87790c420cc465f846b191137f61b3814f0b2a0dc4086817a9bf7203c0818bcb0b0622a437985a3062e14ca171c2e30b460c541c74df989ae37de3dd8df58f8a1d1a6f9c5410a8e007425a4df1842e2a3c58a88ca9bdf2f5425a4ded888a28926f5c0db1725325e6678c1a87d30fa464b4de9938607224bac12712e9379e2d584af198137962598506875f049c033816e86270ebc0d740bf817e0c4a6f1c6cf0e2910f610b843c9bc3061c5474ddf867e168a616c06919d9082e0908abb130a082c24287f7052a243c2b9821318593666108820f018600b46cc4ddd8d6205da6edc73f152b22dc28f87eb152933a60be817b010a2dea659cc2911ce33a447447cb90ba32ca1afc6250f960d7a616c8b5185910f621e825e9b9f097c6e782629bb3048c06d816e84c330cc05989b10446148406f8543095e13bc0cb856f016e09826ebc595194d04ce3fb84810166088c09985210ae5375636886cd0b2a374e0a6817c9ba30e5c1c988e89b9f0e542ef4dcd8c1e132442d8a209b9707442dc4bb18c8a040c2d2895d1b8e2ec439a86610d7530762ef825c976319144ac8c1d17621cd26e4c47d08f6052a6e3c5a512ba1cda6e2c0b703b932b60808cac9b87073414c800f1b8304240bb4dbf96fa2eb41318543095e065a6dec14b0326029408081091a4536ee5eb820f0ba218cc2dc4db984de073c5464db7833e18fc1084db5821a118413a4db397262a3c05880bd0c2a12bc565c719175e150a551c47902720a524fac9f50cca198461749f584e227d45f5866d185d0c4e3d1852915960c4a0e9c46106ea074a4bac123044524ce4678c2e84db25344ba41d388be118413680ff16f61ac40e98bd706e2100235ec985066117de48e85fd11010f162fb87cf0e8d0b5e4998aa2809307e435e83c500920b5a6d8c86f123936be31d88471881359e37b8d669b5b18ec6d5c84718c536a61c6838b001a054418f8d3d17ba0d624d1ca511345369e0fc8c5b13551a1e06886869b4b23e43a34da38f1e2d226d0c61f0331360633088b28cc7198c29946c98d861b245474b8997120bf2685c46b0b451f260a88d0a82a7054c6c0478b8e1e1f243c54cf58116145a071c0e319e9367e6a9873e93bb277439f40dd81ba367610a825e9b3731ac39986350dc9) (ReplayFast.packedGroup 6 0x263a6f8c2191be11a1634288e911c210544654e39830a07da71bc51115e138d62888b168cf7086433d825e9b0f060c6c34e33883a0972718cbd70bf20f641804e2f829e05da716c77f172d38ae51381769c530c1460d82c316ba389e3de87468b3b0404084859c9c4b20cc6314a4d833e06746978a4c9c472a3c5774e218dfa16e44a58dac958b0ff4457480190022b1270fc937128e250c54c4e1d983e29e254cc80d0f5225b44c08a99145e0b1270dc6770a3a151a3f7c51f0fde15ca70cc7830e7d00ae4c3802b0611385e131825f045207744eb818f1331340e681835a9c2b040c1bb86aa9c271b8c46645b58b6e16d43254237846e0e3a708c77109c909ce70182729c1f1d5401c41a18422083c0d08d2295af226c44c878515ad38363d387d29c17049c032816e9c131cfc5b5c85d0a2121f64678775123a1984336886f10e630841c7884510fa10ca49fc93f16d50466004800d02312136620884d174d35ae3198d6a8bb7176c28a4b7587120eac5ba4e0781fa0c12702c65911c108c6118826e9c071a6435285b89c0322dc4854df5899a351a6f9c99501ca310a1d3c9810eee0e9a373c5910dcd372e52e8dca9bbb12c42a24dcb951e18746f34ac9896614023caca3515921e526e0c95d022936e600a807e9b671a544734d859b0a040a6c6c5fb0a2d361607589b88d4f19d42a386a69af7216c36e891099cb06dc4354799946a2b243cc442d8b663392121c2190dae0a52068c42d01a2090a562cac5071d2b364bc8acd185d35be18a835a968f10245a3499581d2303203fc2a1132a01fa67fc96d06b533460d981f2987311bc23a80b2841b07841064c2b9aae140a60ec78f104d28460d98296861f1cfc508830e81531a4c0544bf79656243a5cdc31517d91db642c876c889f10fc2278a2496af10e42218a2495a71d8c0218ad28f9f1f3c40c4b4d852a0f0414843c585822b0c1e24b47909e0f1222bc457071d2ca622586aa961b1f9436f857495eb17140108ce295c7132c5a64acb8da21b3c40e4a4d85560ab41178dca85cf0d9c17340d381a60aba4bdc00d09b22fda173c379101e02240238d070b1a05f454f808502f6031c0648d3d18f2160c1c484d705cd23d6344854a8b9b145c2e685129043026c6e9479d96f605ea0acc15915e91cbe3ac871883fb07f46dc46e18dc2040a37dc5c10e6917a642d85e912211b8628b8091181d15f64a189b88a570b046aa42c9897e0b2401c40898112135c0af8df68a1711046c243658a12294c25a4299853209ba0afc15f0b1a0dd447a808909ae374c004817d02fe15f40a7802f1062011c6aa415f82be203c28583651bf20222285c15f0b1a23d4044857d02f90da61b4872f0d3216e21b4c6a50e5d027e04f8a4282bf022426b8df706ea057a0d4c229096a29344eb415f82be163404484d709aa23d428c84bf097a1d1c2dc87bb0a561b84571415f8112135c6fb850b0b1a0dd40be817f029e0d8c08440898b1a00ac0af808913c21b841b486690afe14ac3a384bf0a2606a447a43698b1a002c1b446f38cde09da044c58d001602241b4c80f02ce12fc289824506d223d2318c689125a1c62044c58d0056022447a86310a26161c33484bd185500d601a80270a2518c60af858d11ea18c428986f30afd02262c6800b0f3a1634044857f02be1bce25f87ab0e8d18c62c6802b0be6057c00588f5029a144c01b84bd0b721bcc4188821165102260af858d0056002c37d808917c218c43798831104320544c046fb8b1a00ac00586fb0f3b144c1bc82448df717cc005858d006e12f437d864d1651057e2c6802b0c0e002c0818745100e208428984ad006e12f401a8031161a25ec2dc8b5702be1e745a3857e8f3b040c40387450a36198c337827102061e74565415f96ae16344108513097a040c0158745100e25ec2dc8b0d006200d425686070016057c37d857f0a36198c3378271128e2b2e34580e91595057e2c688071042144c25e810300561d144bd85b90cd22d5c01b800b0012057c1bc8ac28cd319a42c34b578b1a2084289803102fd2d1e37d8b299062011c4538b48961b16344108513006200dc403802b13c21b842c3817f001600241bc8b0d02be2b0a586c36d02b92086005824506f223d23cec927106100ae28b802b0a1d0bbe22589b880d70de41b8810900d60bbc5588c1f09be2a9c61e8075008e1d6451887c50f761d1c3ce84ab11d20f841fd88331add1e7600586b1086a112c0cd817704de04845cd406b85de2aac3e88ab1183e137c0d18aa7175a0044023810307f212ac1b38379147e0dc4311807b07d207ec0fc81b703661e743ac8a310d5a01ac12382948f3b165457543e38b1a2baa177c04702060bbc1bc8a3f10420f8a03ac047126e1b4403a8cdb154a1e7451f88218c461c5a3cec9370da201d466d8aa505de040c1bc83e3833600245bd87150cea1a2413c837108c10bbe081868b0e2901d61b887590206004449b86d100ea025414b837906e204240238a3f0362084c38a8ab10346307c17783e307f234040da81b30c4601ec25581fb08260e645128b0d18710f8e00586b1033609bc5eb843507c212aa177caa5188e2ac460f86d100ea0a5c04a89370022085410c821705de088c58988210bbe0f8c1e384ab121a2444225879d119120861f6844309550bbe03a8095042e)) (q (ReplayFast.packedGroup 6 0xf8456247c388a236ca3c8c953159919864958d528c671b646e645d58f22368a097c12f1a7d153e496854e8b3b11f458e420b820a082a2bec9491c3d14de2348d98891f163c41044898b423532213c0091af10f4e40e8bbe876b20745e1436b88120ed20acc58d02b10c4e2c78aa085d7302c67e403380660c4a0ffc43117d506be36786cd029620346a041898dea040c03a8aeb130e169403d8623137237dc3ac882b07f2250c3ae8719154e2ac45558bad187a068c60f87d103f607e40d081e1035e16ac25781890b8e21d42a088e9016a147c21d81b90e7d07862228c70835f1d740d7884111d22384225843b03c226c462881990036152a0f0c8b50eba28cc61988b7036a12546d841af95d22bbc5788a33040e147c2a385410036314422580df0956239c20c81b8834312c43c6850680eb06bc0ff836b084e07840d0808d0d620b2c3198aeb0b4a1b3c2be8075062e26146fb882b0b4631e41e98777151a22ac1758b4e884f07841b3842683fb08ac0fe80a4884f07fc04c85a503420234184836b035e1ac404081e1062e109c48b8489105637dc4178c790eee22aa244c2eb075a2d3a213c5a306b220b44068bdd07b60f646ae8ba688171f6c3f48405862e168a18dc7e719bd08ee61e859d11d108ce3ed87e512da168a118c9530de21cd20d7c1a10d62020404681e10a6e102c2028367035d082e22a8230835f0c6c4c281af181608cc5a741af853a2f742d141a183c2068429b81ff02060dac0d78427091e1a2c2ea89370d9a1c545538b7d06ce064c2448da91b7a0364109823b1b86082a2eac42703fe068429b81e106ce1752247c455091d1756246880d062a287a247c10d045a05dc6be826e884f068429b81ff035e07842be836b0d9e123c23e84271371123e0d0853703fe06bc0f080470afa0dac367810313721a2438a8aa7187a123c213846b1bee21bc48e88b511a623846b58e24884f040c34487151562307c1f084270956112c086448f86ce2032213c7151562307c1f0806b09560d9c21a8315091d06be0ff836b0342102c32285a512ba371c11b8d1301321cd40868109195a198421681af0b710dae0f085950dea0264165c04712b9096e5f682338eae0b2a0eacce716a205f20d7c5b303aa06bc104420b84b635ac2ea41a183c20dec1b581a103c2011c37a86cf0afa0dac0d0823300eb078402381030d161c5455884df154a311c5a58aab15022a9c61e882b137237dc35c844b11d220cc62088ab1ad621bc43b877708fa01d410583670d7a31e4213849a8deb1654491463f901a202444145dd866a31e21d5c47902720a5a1b5c2330c8a083c10881ff1b8e175c5d841ff86f607820d0c1a10c8a083c0e68cad03fe08de2d2817e83ff0684322820f039a32b41b541a1846618fc18485dd0c7e0c241d582370c7e0c240d086f50c8e05dc08889b90b4e02620d0c181046e07fc366863f061208cc346892d13ea068430381770e1e03645538b7d0896098a0ffc63f061207fc37ac9f5034107fe31f830903c207fc1d5cb7f17ad07fe6b586f703fe0ab41b384948533252c61042378c7e0c2411981170d161bd437f82371802083c6dd8bd70f860a9c30386710cce06041d583b304260a6406c825b16fa2a9c38c89271286308214cc17905321652600c63f06122dfa11bcd2f1cb20aac0e681cf046e003a37ac2330c7e0c2437a85dc96ff07344fa800e8deb08cc08b868b0c7e0c24600800f034207343038d6b17ae1bd40c08d79042605dc06c893716fe096a600c63f061227d608081768c7f04240c9863386ce07821b5c29903250b7e131825d016208a214cc36b03c108ce08681e102ee08cc1b38984846704340bb81e1033608445eb8d6b0c8a08cc2308a8d08aa073c1ea894307ba0dec0cd810d1bae011c36789f508fa01aa119c19b05e20a62106c857115d0786513840d063a306c18282c105860afc106810d1b6e05dc0bf8309130a01640f0800f041e36ec1198633105e18fc16f8df68c7f2a3417482750eee1abc42a88aa841b289c2068305057e0b0410683090bbb05dc72c81011a450b864ae85a5123d0836513840d063a306c72f85b30c7e0b8472e88af0bba300410642e1881a0b8460d4e5f944e103418e8c1b060a0b0415f82c3035e07845eb42e185c237da72ec7771bed078602e83d903c2181431988af174e21544ab4e5b860a0b0455d8595067605e272ccbd7041e18fc0d7459d9066310218ec40d06de16742068a2718360dbc5af8ccf05b6396416082c3057e26140078747071e0c743d387ab0b4610a406b4e59881a289c1824e4b84c6097c7228cc699bf1f6c3f28cdf18f1389e47c8e26908b1abc7254673908e2114424887110de21cc2dc86af0e8e1eac475838f046a19ca678ccf10a81395e4a5887110e616e4357845f119e3082682c4591a09392e22f8c20889b113460ac18504c52a6e1bd81028b17305438b43738c3a061c0fd4117822e162c081836b029e0dca08bc58b1cae392c54d8117157d395e2c5810f1535392e2c58e4a9cab053c0be465391c6194c4654e53829a11e40a74e518c4e346a716c7871c59393e3bc82fe9c9b04440bc4e4b82222a6a724c7fb104d391e2e382629c8b0864329825e86e7040c1b9811102f5390e02780551159390657788409c7f137c1494e3d86362fb271dc1f718b6) (q (ReplayFast.packedGroup 6 0x1894044800f015a31ac1728d1112ae1a242c68d130c0e1864306850f095a148c0b38583067a1afc3688d071052161a2c1caa7175a15020b3c0890b1a146c61286510f8a059c26285830afe16cc3828d068a47188c2c686250c0e143c2568c6b05ca34444ab86891a26022460786190e7622dc36485410a36148c67e8aef18221c545538c3d11c224244734c118d7e1b446cb46c9916e1cec3448bad14ee2a9c590833d11c2239c364839b1c812f6e17286230c0e13645ed858d05ce33d25edc37d09a92ade0ad82db18360bfc51782c3062a25ee2ac8c78900328bc400452b81ca075a26ac6070c46163c26a82e50c46181c295897b05cf0b9c688497b8c460b9465688068a5732b42c7852a900f163c1bd836f156d14ae04e8b6d0a2e05e426b852b15750b961bb82e489ab02145ed42e58c0e188c6358c1105ca1354303862318d6304404482e509b2003c061858d100e0dd40be48078c460b9c1ba809c85cb0b942c685170a1e11a43eb87550e8e059c3d5858285cb02242c682e50a2e11a42c689810f6e201c4bd84990b05303e4938943126e2524172858d13021f044378dad181d30461bb8c109a7f027428c4c118c460dc42c6837506c62ade04e8b6c89ab188c2c68c110c0e18943a98c4118c6188c26b84d50b1a0f444418ab698d7040c1be811692130e6c42046f78dee3882450c8f9103121f63ba887d0bfa1c0a006c00d027e0d72293c8d10d5e149c37e8c2e8a4f22844388844817315b42ba80b90a4d21463f187df172d08364848833041911463458451125a214454bc6cd06790d9670d83650a9518a66358d9b0c52380a541c51f116e2a5454b8b21150627d4470857308761b4c2604d31922e35bc1c74d2380ce35d264ec60f0c66327268dc18103e506be15f81ae9a1303c40708b9299fb18643068a8e882b105448742e987b61ddc1744cdf8f5a2fb266bc09d05860c12659cc3b04b9322e43581b7052531c6189858f1956042454f8abb02f91a161168c091a09033641b86848197032c066827504de2fb435282bf0359312e28e86d50ae5302e70186291b1a1cd2600c7df0a3e15ca176c4c1113a0fd417685110a0e12bc2d845bd8db616f25f5c7a10cb2202a5e1c8631135106647488e7107220d434e80b3042e106414a4bbf8aea15cc26684c90a3a2f24356850701de186c5a54bb199ce075408086b0927324e43c28826827b0a4c14b82150279134642c885d144a297443a84d090a730843a98852824f049c0918b92971f0cc4066835a8e6f2df45d68c3d04c6152c34988e9073a36520cec211041e06740e7838e8c7316dc66b45d18c721cda019ca27060a2f5c10785d1006523263d088c88dd719c433582a8889f1a542a3852104462e4c059844f195109ce37286eb033e09ca5b9c1071915185e3058617151d2d2e28e8521171d29ae5728c8a93f30aec4fc8a6a937b0aa415680cb04811e9e56087a70b45173e0fb81fb007e072a242c1d1039e0734357845f16f634221a4c51f0a8d062657086db0daa2a3a0b8cb871779013e0c485cf02e21694027816586ce32c2027c5cf02e226f40c486f50b4a344c56b8391069226f42d286f502c604340bf8bbb009e02440538165035a032c1058271071e28bc5b98e0286930fbc24286df02721fdc1c08443095629045228cdb17f2311c62d83ab052a090c48881b3036e08541a449bd8b4a1cbe32087c5168a1b821a4c575099621ac55e8af30c3a3454003417195ae06240b8872f0b9e06240b8847915ae0fbc4c38d1313720d242228c888e5f11e41f786230e5d05c656b85cf07de2dfc0b8862308d61cbe3978ab1183e2d2c255417195ae173c1f7810303122dfc3118bb10e5e2ac45a5810d0346307c255836708f615444de806304d605d40fc822b036205c24dec1770612051416082ff1aaa2f1c3bb8773137a2474217c42f17d92ec631183ef07060e040c2868b08861c645538ab116fa068c131825d03f607dc68a80df00d2001c52889bf13ae072c5c1c5af04512dfe4c38bfe96a31b0438a4b4b888a26e237dc5910df52d263fb8c0295af01d42e7c36d031106be6fb89b910de2e9c2e788aa83130e440d78189022a2bac4c685a516922b5c6fb89b916ba2b345a58645081a310460d809118952d2e03b83ef088a04b41c1839102060d6c46c846b0dbe12ac5218a41148e30f466d8c7f052a37640b786551be52d260c4839115ae24a258ecccf071d24a648b8d41178a37dc0a88b5d001e0d6c160831512512b5e4158aea83130de40c442e385c60cc20d7cad706f206ba56bcaeb10562b5a58dc40d1c0d2b5e08187591bee26e45ae87d506b62b3618a832f125328bc17e47d5888a0e44235896d122e1b443ea47d9937211146fb8b5d0eb20e4408185a90e860d6c46c846b122e1b7c3eac33d154e2ac461e8c1f1ba212aa3a1c315062e0cbc5178b48835f040c1c886f500ea06240d783ef15d6261c3118717154e2ac461e8c1f105626e422286891bee12ac4738b5d08d622d45c18db0823f24a458d411b8236002c08f449f8fb21d0c3ea449d893a0e3424f4ac5925234c2550c9291a91287e49c8ad6815324a405446858b5a1a124fac92919651e2e49d878a92571b646af49239252346a43ec94b10f921de0068d588e17174c38540f991a203e2119c7e9046520064a588009043) (ReplayFast.packedGroup 6 0x2ca40818c0d086a2a6c1bb810f821e32c46ba817704d608ac2a982749aeb1534658810f061204fc1608bed19be154c6c183228a9b32c4087814b02ee09ac11583170a9a035a6afc15705b6357c66e426584ca08226b7c29d1a99357e2038d4d1ab3245c14e439b873622726a6c401080e0e3a594c4471651352647488e70cb213020fec14b032607f43584d3982fe05ec01389849a571324265886a998f132c34e4c97917602ca62bc25f04c625446634bf38fba1f8434e4bcd90de21c42724bc7857e0e2c5e34b8988b6337a5c2c2f518f12d26131825d0162105c32b81dc91e723cc38c49bd907e26622e2cc510b8a315a375c2a90dd610c44de443f887e1a8e10b825e8c5b0a3c14981370db62f322e8c95b0c5a1a8c2e84ad7944a077410385211b7d02ee20d80bb03b9130e49b847b16910fb65c48304872f06bc182439387da2e141ba894307e20fbc1c98c97105e2b5a1c9c393072e0fb45c283750986250c34483f1192e2fca632ccdd1a552fce5f98d12970b130c1f689430d120fc41f780751ba22c8c63283770e2a12a636786d10b2a2f9a1f6c3f107de0fb42548b849a53261471544a986fa0fb61f083ef07e20fb425444c387da0fc41f783e10986325c254c95d05c20dd42548ad699fb1a5413142e1944e0b8264bc3f107de31f2261c3f107de130c63ec37d1709313600c807e970b0ddc03a44c392861a241f683f107de0e5c1c9839507220f845c28a2700ea306c4748b2513d231f464b80d901e6064c2618db705d220bc6264c9786c62d8c1318b7a98fb0d8c66e4b8586da0fc44a183ef06ea2b5c4b283ed0d120e445e78b85152d304e160800e979f05744078d40970b2e146e848cf89621d42371c86f119e1ba43718e131b5616e2467c86f1716233c47588cd18c52d7e5be8bad04be150c32d8228925b040c344892d19c22054688462380e63792073c62306fa039a3ecc47b18050e9e1d389b881cf188c0738cc28c4b00241608e4f1aa9188e07386230c4a1f6430c886786c626e23ecc0e706ee0dec1b78623013a389c5af82ff06760b044c281768e872e5c4338b568cc70e3c5178c968c33255c4c38c5882cf03946f540e781ce1894311816706e20de451f82cb16fd183618b88290b45059e312862301ce040c0b386190c1a181c331837506c602744c38519095a1d0c4b28afc8e8711243448943152e2a9c5588bad187a137c47a854111ce036407988bb02f231546e489608cc7039c08181670c4a188c303866306da02744c385171a26131c3668a970fee2aac5408575024205f2331c0e702061a240b386250c46250c30c860d0c0e198c6008aa7179e1f645758c130c0e189431180e7181e059c4a18c011562307c5538c3d02061a2430c860d1bee1d0c414854f11ce2d741ad85b1117611ac2aa84aa9827189431180e70c0e183430c81671286040c344866318022a9c55884df181e2f3c3ec8aeb0876111451283b71bee20a463e8b5d1a6206d42f14bcf981e040c52a8a8f117214745e747d995f2059c30386250c46039c60786cd128630045528c471562137c33186190c1a31f441587d91252178c23e81b501ee304a67ac2db0116306a63ec62501ce28e2635c84f1bed303e4b28df70e8621bc5ae8ba708122362600c1030d121c5454b86cf101a24a451ccdf70f57102442746638c46261c60740e78c46039c344837d06f60dbc1bb8597181d15561f783e50a21148e5a38d4087b7333c546423391f628e424340e78466250c0b386230c4a181c1be837b06de0ddc04e85230aaa198c07389171a8230441ed835905b62d7c667838f13a2108c70687550a2a139c2fd8c6a87b70c541a88a2f1835039e4a182330cc6181c311837d06f60dbc1bb86250aaa027429181670d9e1c545538c3d18020f6c225843b088a128c08687ab12da039c4e8ce0d13a20b0c5cd8a2e8f57250c0b386cf0e2a2a946238ab109be08cc30c860d0fca300c45c80f7078e323414b80b718f90f6e1be837b06de0ddc30386230c4a15544a182330cc6059c3678715154e30f46008b7d013a148c474883307b60c5467a810d17da0b041618e0d0fa6039c63c87ab08520b6c06b800e99eb18340bb80d9195a00ec7254c018c46027429186251286181c21a88e910660f6c2108cf48cc7181c311837d06f60dbc1bb8555181e02740b386190c1a04840a58985028205cc36782c10cc61c5417f8aa715622aac667834f16fa137c60f8a8117da10d454684ab08fa334c6008df099a709740f482908467250c0b386230c4a181c1be837b06de0ddc04e8523181e08cc0a5898502e61b3c160871505fe2a9c1a78c3d19a62fb2119c37d06f60dbc1bb8555013a250c67e86cf0e2a2a9c5528c3d188e23844738833086a112c25183db021a0c545f682330586243c7068d0792da039a67ec09d122e33d6608817698d7180c1574c11995a2cec16d832d06b1303e64d898502122b422aac09d0b2e15547264bdb8876111428844d58fc61f7c34e416789aa0df40b34bcf975a151c2a08bcf0e9f2eb461e85410e9e23825e7c0e509691cee3a6874b1c0a1502382c43b1bd91bce5ae8e268d9323e42ac44539866114a331c3e107f209146944583862e34e2291c38b057e2f3a287c5330cc61bca1edca2f071e306c1ed88ae85cb37e428b41678c460b946fc8bdb0c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fc3108a0708762ac45558aa50ef6068c3e88c47098e07e40fd850118a226c45198c33116e21740de890d0d86171238dcc4f0cea37dc5ae882b105e34ac03187250b22024438d897107120e4415f83a9109e2fb41f08409080e0c1c49e8a930b7213a4332877b10fe12541924a938172281c3138b5d0eba178443d852b98d204840928129066211ac29584ab02d210ec43a8a7114ea311c5d087bf190e2a4c58e889911b6242a549c0b90a3e22dc5494c8781721fac2b58569154212bc280452b8172290c5238bad1bb614ac43a4c698172281c3138c690876321c23b885d1ae203946508a950fd622dc597890a9ae332dc0b74ca181722e5c06d8167099a3282503c0b90c4e12c45dc89b5140d328605c86270e7e06e40fc89cd139e2a043e88b070a0214ec257856f0da62cda643c0b918d210ec3138bdb016627ec541873f19421d4407282b495072a0c05c4c69990e11dc2558a43187a31a2643c62713ea241c59284cd0346307c0fc891b095525c605c8b5d0eba018c48b89291a6204bc18c8b8f06b624f41db80110582024c0138971060e0bf431383d103221dec26384e90bc2241c222843b17b602cc4fd82b50ea21cfc541c7eb15051d4605c84b10f122ee441a875115fd241e05c89f51af235c45908d3509561e244838dda989f02e46fb8b5d1056313c34485a902ba2f3c1988c790752213c5bb846b159a101c5c0844b04f1313e05c8df716ba1d74415882f1a56018c2c880910dca313c1d4884f16ee0f842048407127a189c13c80e90d2a112c65b816f024204a4198897308d6321c53c4cb7817226a44d58bad18b621d465b8972989f02e46fb8b5d0eba018c48b89291a6204bc18c835b076e0b04013833305fa09e41e880e90d2a112c0c8816f189e27d26bcc0b91af205bc4d489a713562eb45fc8ba110ea14e42b84d79817235e42808a6314c230f45fc89f50a7a15c26bcc0b90a7614fc2b88599187a29f26b8ca471ae231fc0b7490788e2241c4808511107222643df8b1f11c535c605c8a43148a30f45d089f50a7e140269ac50514d21f4460f8b050956241c44d4d2b97ee245c6fb882b186b2b0c5ae8c0d865e0d6a5fbc2bf17532b0c6fb4b798c3e248a5acc4d5187112de54f84b6968f2a044f24b1d90b238220f4c1e905252afe0558c3510952a6e4a88ba90d0129b644c88e3116e2d6a49ccb790ae524ce04584db05b6055c6b8491585b62d74273489f86ae0bfa3e7c02f1aa91f2e238851085370a6c10446ab922e34d41ac4455951a1154200819c8d1b03540a88c788b871004546459786da056a241c94b0c5e227c4994103813a245205cc10306de02e2088c483016502e60818377017230342cb81110615166e1bd809c896f051c0be44199726214208bc5730b7a2faa087c615122102e608183770d56040c1bb8c0d0172044454d810306de166a05ccc0d022202e40878a9b020612dc08b836f0011045e05c81030c42303408b810f0d9e251438b8aab0ff61e3c20c8826883f085c21f803d04b9106634680b9096e0f9c081810f181a045c20f86cf128a188438b8aab0fa22ac426f8aa7187a1e3c3ef87e3083215a45ac858b0032170a25bc41f020602e43108c0d022e043c36789450e2e2aa43df852315561fec5588c1f0f1e12ac5dc847508de02cc26a882680130f841fe8a271a520024160819b1c61107e08180b90c42303408b810f0d9e251438b8aa90f7e148c55587d10ff62ac426f878f0876129c251889b1ac62ee441387df0fc6214434e8a5501660f1c14b81310ad212dc5ac80190b150f164a2847d0fca244448788ed12721f2a05cc10306ee02e2026c1b300d2133402640b98d56040c1b78c0d15362afc54d8c0d02060dbc087811700ea25041e280b912f604442cd430f8f0e2abc18780b3042e22ec20f8bf68173303408b810f0dbe040c3f2847d12822ac45558aa5183e2a0462384ab121e0f941f788bb144a23ec5368af301710f16081836f181a01d40888a9b022e043c2518b470b362c743e783c499e70b0417f459b8b362b4258ec6df0fca111421d844b128225ec5588aab154a137c3fd8c471222243c45b88b911ba209c3bf8aaf0c2a276464682970262089a55fc7cf168e0f166838985011e0f124bdc6cf01ce1c5a05ccc0d022e043c081847d0fca1b7c488890f116e22e469580b891e30b6c0ad8cdd1a9a0c5447c897a858f10241d1830516ba0b1c3a3431f92da168c198831f1639154e160870c8a9f20742048a2f1a0e115418a815b02aa304c5f6454d96ba31e21b0caed1af1043e70a8c0d1536043c1b044b7972612dc26684fe821f040c087878f1282303408b85531536208c310854f06de0ddc2a6868d127e2e043fe8aa7155611ac42b8c3d0ff6209c47387db0fca22d448e47b980d233ca2a7cc0d1536040c513836f06ee04440c9452390720fc45b7431d91d21b1c260410f82060dbc08742d78f7205da087c103128230341bb811103262a6c6068361022e040c18e80e70a460b5c55587fb154e30f45be87e50aa6043c34686610a9e209a087c26b062e052c0878a8d08aa333c20188f105f90d862cd83610aa2020c55f452382961f3c2914d7d97e602ca2e1c1030fbe23a441a85c28a9f1e1c7168aaf0a9e23a447389db15da22ec6bccc3b05bd35d640e815d1a0d2ca62aa873e8aa7) (ReplayFast.packedGroup 6 0x2e229fc53f01711a2634880b88d071a3c05c44af895e02e233fc6830171147628e80b88cfb19fc05c46778cfa02e22a3c6770171038607080b881bf037c05c45258a4a02e2290c5210171036e06d80b8896312c405c451f8a3e02e2078c0f1017103be07780b881cb039405c44b3896602e2079c0f30171151634480b88a871a2c05c45418a8202e229cc543017113f62a280b889f31a5405c44c58a8e02e2234cbc901710b4626280b8818702e40dd881f0236030c4dc42af8da619744874229999e073c60d846901221b94156421b8172183c26486d90a71030e1b680c2838f0afc2038304818702e440f844b0d2a06ec08d811901b2071c06189550de2203424a8325032222d410d80770c4e0ff44b883ff0452279c59188e6845302e424a844b0d2a33f412f81850426105c157823302420f046d3816e843728b437587c908d222140178ac2838f02e440f81bb023605744078bcf0b82164415f85850192028c5d440c38172207c22586950376046c06c80c3094a11c423b800100ee019c037816b043628944e281c70452351467e89df0c661c7a114c5ab0e3d086e05c844b0d2a20e410d89e313ce1efc59188e511fe226427e8896843702e441c847708e2112c34a825f043608a43c084cb10b2225c57f8b05187a2a0447289030ae908a605c806708961a542a482290a421c7c307885b099222644d98570845301bc0338d230446283c5cb89d9061a2e0c541421b8172019c03b86950a921fc43f58901146a2e5c47289bf1a462c8458c81c70a42086c27c4001817211dc238844b0376036434a85490236000409481250452289428888fb070e280450582d1061a241c4f289e90eda376a483c0b90d2a2e4c07189070e3d08a605c844b0376036434a8549107208a44f189e70f7e2c8c47288ff1132225c30d860f0f020efa114c0b903760494094847708e2112c34a80d919fa097c0c6822313b208a42d7871e800302e423b8471089606ec06c816f1352269c5be8c3d19fa29840008ac9144a27140e386331525000605c869508962df412f8c3d00022b2456b85ad1a892b2605c869503c1298605c89ab17421a543138ccb196d030e05c881f0376036408d80c300c605ac10189b587c221fe60d856b96ba37da27cc87f14ee150a101c0b900de019c22586950a9212ac5218a4516fa2eb43df825f040624ac356420381721a543f887eb0e7e075c290821b0a8613e427d8922818702e40dd80d9103e25c422580c3122e0e445b5816f025204944da84ab0ad6277c5308b1919fa2e1c2d5860f09922b241014b8787ce112c549456b81720f9c094844b0d2a1524623856b0e3e1ca662385e90c6515ae09487f10fd615ac39f85110e5222ec446890c96d702e40dd811b122e0afc06c8971080e112c34a89a918fe26bc61e8a4709560f9c17e82cf13ea1db63c087f109961db2549c0b90d2a1662061c0b90376036440f89710896046c061816f024204a40928a2d0f6226d416184ab07c2319418280c501220cca516cd410b46101c18b8c64936b02e422586950e6e290a061c0b90376036440f897108961a5408d89a918fe2df45238cfd04be12ac0c0821307c2030c3728bb301220842061c2ab018631924b8c0b908961a5403b862707fa12ac5218a45148e2eb45d08c7f199605bc0948972903f0db440f492d8c3620dc5dc88e1113222dc58e4921817219f434788dd0b622dac4854907817213244e28b93038e12cc64e45398a7215ba43fc7f10fd618cc38d481f86ea202a38fc0b90b321c7c356480b8376044c57287c905b60cd463c87c50f611ca605c81250aca15a40eb84b30a86324c28041bb86da06ea392c07701ce07ea2a5c54b0171072e07381fb03f217b462881cb009614022f6c1fb03f231442f685008df7257432286fa8e3702e425884af10151b0e05c85990d1e03dc48586b99112238a295c0b90a7a1662287c2bf17110f7e66f8c82875317040ae82aa8713333c22f43338dca0aaa171cb87058b0b144c041bb86ea06ea0ecc72904f1018615f82c100c2245c3e48d3280c3333c48b82c305821f246a083591032156418b833f00c2207a0ddc37d00f10186007877103b20f7c17c806080f301e44dc40e98f02332c4da889c80f31ae403c8aeb1bee20a45ae8acd06b61eac48b4079817201e434486b9124218846c78aa715622aa461e81a30f7e1f146fb87b10eba2d744188815092a2f145c7835b0662003c199832f024205740088ac305fa018c013827b07c235c450381f903f6036c074824703c209e424b84e90ef6215c44c8837033226c451981bb0a3e1b0445e8a2c80f31ae403c812f92ba2baa03cc0b90d7224843e287bb1bee1ec45ae80790b8205745e7858506620ea44278b770a361a34287846b07c21b0c074844b095638742a3407981721ae43e287b1106225546fb8b5d0eba248403c838907220afc5fb83a9109e2ddc0318bed07c2101c1838627140e1b0c09785e10a5504be2748d0c80f337dc5ae875d0f8a1ec435c8921122e0b8c0978d31171e0d6c3e483b700f20c1c199832f15860bf413d802707c20f44313877b098e13a42f086c318d2111448346c3817219d434a82788d7302e469580631bee20ac3ae8b5d189e19d438d85a912861ae424b815d179e0cc463c83890722213c2358495159a0f842038b81125a)) (q (ReplayFast.packedGroup 6 0xb541e445e9825a1b7c23e8cdb17f2178c14a856f036a14742908c188b57059c51244d1931a190c07e85190e160cce3e28df7173a0b42139c43500ca0de41b68273122e0afc5fb8245062e04145f64273931a18a40dc8097048a02443e4822b066506e66fb88291869067632180fd04e61c1c0ce8369122e08b45d5418d83e636840fc406586ea1cec65d88150a8a0db41f18a97154e2ac45528c3d183e311c1bc8065089630a426885e908e211dc62581b91aa632ec2a28a97154e30f46148b7d132a098c5528c47175a06342d6851d149e008429c418d824a32ec2a28a97154e30f4614899516fa097c1318aa5188e385c0ee85ab031a293a0dcc995037232ea2f4c545089612ac1f38a931896216c60141b988962a5c55487bf15562a045538c3d16fa1b342a284a508e211dc6258b8d0ae6182c28e85211c2d019665d873b102a0db41f18a971562137c5538bad0a8a019409685e3012a134421d8445037206cc0da8387144a275c0b38a0f098a148411344d18e7632ec40a836d07c61b3454b8aa5188e11f44768ab1183e2a9c61e854509560f9c4fa41b98e7632ec40a836d07c61b3454b8aa5188e019423e88ed025a2ac426f80950bc60de45558aa70a8a10ec22281b901b603946a889d71416089c18685af0b5a22e428e89710e9e2a820dcccbb0e762a5c55889af154e2eb42a2816f007e13142a585211899019639d8cbb102a0db41f1837915d62a5c55487bf15562a045538c3d09a23164032816901ca036c65d84450876039c1fe873b102a0db41f18a9715521efc5528c4715562a0455881a3154e30f42a28df70eba128c0b68b8303f606e42f487eb0e7e20d44ce88e08bd31b342ba804b0bd131a63ed87b10e922e3262cc0e707fa205457583e30d9a15146148b8108d611dc6258b8d024220ac6344c4b8fe227d25c6c5730aea147428f8cd51245019639d8cbb102a0db41f1837915d62a5c5528c471562068c2a284a7094601940b58125025213440738b8303f617a42b28bae8bd31b34601890f0bd2217445c8d7e89a303f45c640658e7632ec40a836d07c61b3454b8aa5188e128c47684a7088a10ec1bc8aeb15521efc5558a81156226bc5538bad0a8a05bc0318b8d01ce01b403284d10fd6283c2a587d30e9a248a268c6cd0a8a300c2ba885b09a12e365fb882b122e2f4202bc05707fd1cee39d8b8c97eb26344aa84e28e770dd439d8cbb09f2312c1b6880d06f231645fa83e298b326541b6812d0d9e316438a4c4b86da203424a837918960484634c56b0661312e65d873b06da0de44ca8c4b01ce21d462ccab1135e31560b78c4f80c62f62625c36d092a20341bc8bd08e771cec5c6c955131a02ba39dc37506da203439d83e3171a011c5fac0891bee2f645ae84d70632244c3bd4b8d8b1a37e41da473b86da32ec2a2873b025a1b3c38a8ab1155226bc0d187bf06f237dc3ae8bd900c603f41228b8d02de0ff405680e512cd2f666fb8b5d101a0e8c561832f19fd1cee1b6880d092a0de45e28df716ba1cea5e8ca2d01fa1f241608ba8900b1ffc40282c31aa92f2629084fc977f2ae4198419d9a9a06725d9c40f05892e0e07381f896a32bc42d8885b11362e0c44c461796a2185c5d94b518a8e2d425d9c7170e321b04363867f151d2ebe38c8baf09890a6e1ad83151a9909ce3728273033e0a6a5d1c22313852e761608ac280b7016c28b4b8989ae25ca5c3c543132a1b3438a8aa7175a1314290854b1562307c26f89af16fa04b423e85e302de00fc5ec801900fe110c12a495b92b63162527c9950a862df412f8129024a2e4c52882a1172e275c5278859096a300c20b8b4a97071d2c42147858efa1e145cb4b018de6018417f473b971e003c16083b288af117422b43d7857e0bea1d9cb8f17e90bee5618e26823706ec39d811b06da0bec40684951bee0cd45ae835a85f7030c4ae81bb0e76046c1b68aeb0452028c4158928845325742068645174a31945d38537018a08a41eb8917109e0ecc17d8882845308a4580863f145924a649487bb058d028e0f180a28e77030c0dd836d06ea044e0898ae50f920b6c2ee87b105860bf42048d59145d02e639d80b887270e4c05c4b6b99fa02e23a7c74f0171059e0b380b896bf342405c49d193a202e256bcad701712d2e5af80b891eb23d405c44d189a202e2467c8cf0171114622880b885db0bb405c4a97952e02e21b2c36501712cd662580b88c47188c05c4ae1977e02e2564ccf1017106860d080b88fab1f5405c4a95969602e20c4c18901711cde39b80b886930d2405c4119823202e2227c44f0171046e08d80b8893f127c05c4a619c1a02e2507ce1b0171278e6e580b89367377405c47ef8fde02e24b9cbd101711f0e3e180b892e32a5405c49079bb602e2442cde7017121d665f80b88c6318c405c481f998a02e219ec33d017104ce09980b884c3098405c4025804a02e2356c6ad0171205e62a80b8825704ac05c47d78fae02e23e9cca501711ad635a80b88edb25cc05c45498a9202e2299c53301711c7e59a80b8823b047405c40a3814602e22d3c5a7017116a62d480b88a6314c405c46b38d6602e235dc6bb0171125e24b80b88dd721d405c46d98fa602e22c0c58101711a5640b80b88d232b8405c468f973a02e2345cba3017114ee29d80b881d703ac05c453d8a7a) (q (ReplayFast.packedGroup 6 0x1eec6fb8b5d0a190a2600c862700ee316c3df81f9113a06d441c8c3313620a62095c37d0906006449e847d06ea04542c8880f07fa189c03b8df70e8a2d742868c5b025607e421d88bb0956290c5208a47187a311c63f88e302de221c144890c8a1b26ac0b781210af60cc418b8315065e126c3d782fc825711f400c8077127a0ff4503862718b61efc05581f9036a04ac61e84d70cee1a0c26085b117b629b2095c3fd0032189c03b8c5b03f206d45d0893d06ea26a4521816f0956048c0958445031a131c259850089af0ff400c862700ee07e40da80ab03f624f45d68c3d098a152c0f084b30b8a14940c644838032189c03b837d09f2120c49e83fd08960dd408a895508fa12ac5218a4516fa316c21f8cfb04bd120e27c80190c4e01dc096816f135226ac5be8bad18b62e8421f881f190a332c64c845381660d2434e4415882a114a154c6f305f90a6600c862700ee316c5d087bf03f6188c6b18198848b359c6c840578556015c154401999760df400c89430a2d05565d68b4b0a4214e207cc2990e12211c5674065929601942868daf1092359c697867309062e9a032c94b080610245178d2f0a4e03e200cc01901d6019407ec37d137102f6364815d1c4e1eac6a0409782aa01fe18b854c80cb0db41be801901d6019403f8379017901fe1b6837906fa0064075806500fe103407e887e80ff01941be801901d6161c26b8a97154a311c5588c1f09be1b3407280db0b1a03ac4ca807f012e09146fb880916ba1a322c6c47d0bc6200c1c98445095511564a584950b1a03e434f86af0c5e21c437e84548b1b117c22c840310e6200428686f7090503e607c82990e12211c6b3450d929636bc72b88aa88ab25a44004125824a14842b743a7874e2e9a00cc01919750a7648b86f3053900661bc8018879f2574639401986da0064032837d06ea02f64b2880d1062303c2868bd880330db400c858d079e2a5c5538bad017a0df42a284c50a36025e1ba807f012e09143e4822b020a0c5c06b407f80ca0dd422a8929105602ba00cc37d0b1a0f3c54b8ab109be26bc5538bad0d9a019405e8545025a11f42f1816f06ea00fc0318bf70cc61044507854b098a00642908c4300fd16361be8516879f0db41be83ce817b0de405e42e58b1a0b922c3c98d025d15fe5768c3a879f0dd426b41a98a362eba071c95d18ed02f6032837d017a191c2068b1b06ea0db428b8c0f05860afc63284d70f620c5c5c38d3c817b0df427c83cf0896145c0738baf0e3223cc553865916fa2eb461e80e304be19e42a58bd5017a10740d443cf86fa13e4225851701ce1c645538ab116fa2eb461e89af01c6097c33c854b17aa382c10a83ce8a2f01944c6895d015d135e0328089101e37dc1e484d196ba12fe5668c7887c71d343cc4065997624f403241118fc22fcc0888aa087ab055420243c982aa165c0074333999e0d3c157ca8d17d909ce0228b82846b039c43a419d8fbe147c2b8415b8a8a378a050c51d0da622e41578a2a80cb0df4032408b916e22e4294406586ea0192036c24516710196032898d00da022c1b6880f0339022e036806506da022a036ccbb00da112c27c899500ca263439d8379014211f436f812d02b60ff42558a43148e33e45be8c7f0c26382c62b415b88fa0db432180fd1ab614640ad84ab07c2319460d83050016245416181b98b660b420adc9950dbe04b423e8cf7042a290c5208a4716fa336c63f82630bc605bc01f8db8814301b44ca8cbb08960db4032837909f202841fe81b90956290c5238b7d175a30f463f826301c630a40c3815b00c609140b780ad0252075c52b84b50a95056e0ad8bf7122d06e64c68aeb08d6056c04b82450f9218320adc98d03722baa067cc351bed028607e80a1038e245a050cbd1131a190c07e85191ab61ec44048877097e12ec27387c90dca3482045c5e9101e0f8c4c68df701120f2404584d70e4202840ad858680db01944c6806d019d06766fb83c90116135c4f0824502aa19a2045cdf701121d045c4406d84e6019439d8cbb01160db423e86df025a0de426883fd0956290c5208a47187a336c5fc8c4718fe178c47681b3036e06d40368063048a05bc05680e50a56075c52f856e80db0db4268812d0dbe263465d806d046a2a34667833905fd01b665d85170a32131c2b7852b02de01b419985bb1529022e032898d0c520de41b6819d08aa025c122808b01221f241158317020a035c37287bb054e0aac29883d503bf16dc0ef445597ee245c0dc419d8c86067407e845484e701944c68273019f0db41f1880f06f237dc04483c90e82135c4f0872112e615fc33480cf048917a632183c9931a37dc3a084d70dc109ce21a8065131a1cec139836d06f22bac26883c9012e091418b810517da20a417a80cb18f10f2621a836d09a20ff4096847d1976111421d898d17ee0f2411a85170c16131c06d80e502da17a44e3818c846b2fdc268898d15d61b7c30389e10c6a1c9c61f8213046a0a541c789f113de333c54087bf18360bfc63483cb1819182e65d84450876145c28c84c7095a17a453889a70c150f261fe847d076e06d442e840f0bc6306c4f782cf079106360598c33044626c40d9818c8c170ff409686df08fa0db4222843b1c1605bc03684fd0a3a14846218223172627bc4f980b3140a2cc40da885d11da) (ReplayFast.packedGroup 6 0x19c31088751562307c2a28aa7175a26bc26f8aa5188e2aa43df86d1023e12ac1f3839307c20dd41d7816f052e01bc1448ac4823f11f400c893d0876111408f84a7010e2174059812b12e9047e222843b08fa00641d7893d052e129c043885b10ba235a043c90d11b62262033c0e906fa049c033837517b2047c043827b12da2b9418b845b1921047e4068bd9010e024c13d8ae505b20c6418b8a8d05ea2fb2033c11f01d224f4093801908fa081409686df00ce05bc4d489a7135631fc61e8cdb17f2311c5d08a470bc60a5447684ab07260f9c09288bb04422434487888b10b622343f5820b8e36141a092c93d00320e1c4eb865513ea089c341821b000a2f92033c0e9023e08141ba820b0dbe11f449e88bb024a090c5208b190956019c4f98b310d722432033c385003201bc03386df025a11f42f18295039208745d1424387060e1400c806f00ce1b7c096847d19b6311c2f18295043a2b12092c8bb0706006403780670dbe04b4264892b10b61fc44868b33165a2cbc26f8a81052a049420d8d2303ae241c4fe84b10f1220d415a8a8884170064037806701d224f408f820506ea11f4093820b048612ac1f083930166088c144c0ad18c9090e00c806f00ce1b7c096847d148629045d68cdb17f2178c14a8243039226fc0038521024a13bc27e4243803201bc03385af0992049465e420b803201bc03386df025a11f449e83e710ba12ac5218a41175a336c62385e3052a23b448681c3116e22e438d8bc919790816074837d024e0dd40b3411f824e03a41be84350892047c5ec808704f62b9418b8df717da2d7415f88d8823f0df407481270892059c0968445087624f400c847d0dbe047c0b789a9134e26ac5d68cdb17f2311c5d085e311da08145ed820b09621e2440f850309fa179c2ae89208417006439f84530fd6086c49042058dbe11f449e885d037e070c48688dd0d59080e43b87b0823f0064033806306fa03a4093844902ce1b7c23e812d088a10ec49e8df70eba20245ae8ac318360ac419d832f07c20d6c17586751c061db42f08a7914e229d453b84df17f21efc5908295125a205c2b78be309ea13cc3f5811f0ea21a720b3c6e7012e059c6a6827b040a082a0b3cdf716ba2b0c160832f079215ea093c37d024e330a095c4b30a95049e00c812701d2251c2a18ce1156226bc1d78aa716fa112c095825e824f0de41be8cc301d20df449e8167040604b4121812706ea0a22093c3e7072613e4225893d003205bc4d489ab16fa30f45d0843f024e0a8c474428986fa313a121c375025a20342258c4f02de31fc52384ab08d62f64049856b0631080e4aa8c7682cf03a4101837502cd080e23e801909f224f42258549025a1b7c67b821704060e4c1f3824302de26a44d38bad188e23b42294203889624f400c820318bd059e074837d02ce0f8404b4127803212bc259844b144a35140938b6b190205ba04bc80f1bee025c632424387ce0e4c23e84f9089624f400c806700de373c2ef89df13ce336c591816b19ee090c14786dd03922f944df88371a5a23ea0b3c47d09f2112c49e80190956290c5238b7d18fe097c1d7812b842a1cda074c37d025603ac07489b907fa251c4ca80e501b600643138077046a104c5588aa90346307c3df848312ce1e0414440e986f204ac4ca80eb01ca036c00c862700ee0df41fe89b9127a104c4aa811501d227344e38c5b0fa2336c5228ccb0906135c255844502ce06d40968019051e0a5c32b8cbd0db6089c26689d70a0212bc4cc44d787fa0df409580eb137224f40748c5b148a120c00c80770c4e27343e88ccb139e2c1c4e48c3d0826203423584750946059c41c889910ae362c48e4167825a006451280b302ce280c169804c81d304b4209801900ee0ff449e8a07132a039406d862703f607e40d9816709ae29fc5228b1f0906134c2228839031603a465a8b970cee2b6459a44d78032189c03b8ba10f7e332c4b3441388fa24c41fe80e501b600643138077140e135c62d8ba1082607ec0fc812d19961b7c12381b3052a059c0eb89f1172e2a0448387a30fd62f8a26bc47d12620ff44ca80e501b600643138077148a27bc255848302d2111426989cf160e135c1c38a2513ae059c0d9828f052e195c11344d7836a217414782971132195c36e8837193d134e0fc81b50319104e49883fd132a039406d80190c4e01dc62d8ba103f602ac0fc82470366088c00389b714b2330429f853b08d2314436b88b903c209f632f8b2282570de41be812b198609f41fe8947046a15145538ab10346307c24184d684fb0ff44a380190c4e01dc2a18ce1154e2ac45be89af034605bc5c18d1504fa049c0da8b5704bd0a663d4898104022eca095c37d1986006403b837d127a0ff40958955053204b40b78c7f148e120c1ba8412890711bc21d84aa88270df41fe80190c4e01dc0958955053204b40b789ab18b607e40da8ba1199602ac3df880d127a37dc5ec8cb710f62d7427486770ef613046b0429986fa1644057412b803201dc49e83fd140e189c23e812b025a1b7c0b789a9134e26ac63f8bad19b6311c62d8a47052a23b40558a370956104c5ed84450e7e114c3f5892082570df42418019127a0dd41fe862700ee203c08a812b157e0a6462d8ba10f7e0a240fd81f90a0e141444d83830366314442c84d28533)))) (q (q (ReplayFast.packedGroup 6 0x232a04bc37906fa000400c8097019e16a46898bd306da2bac4ab8545152e2a9c61e80c3117610ec47340c386fa033c04b80190b522f4c0008d1306da2bac4ab8a97156226bc09680c3081a21fc031816f01b215146328829132a0c5c03c82f5171e1f546fb875d01ca11f436784df052a2aac5408aa7015a35444eb8a0b044e0c342d785ad1172196c4b8874f1bea15ba067c37d00022574061840d0c8a2e941b683a71bee1f145ae884f1836024442a40c3812e04b41be8001003201dc06786cf0b52039c6898bd30e2e030c59e40cf812e0df4067836d01b700044ae8019137220346fb8bd910de21ec5ae8b94819f00041be895d012e0db457580cf1b0a24bc027882b1bee2d74566835b18f203a45618c1b0672036a074c01903c6058206dc99501b2006403b800107c228bc208842901b6178c4f7826f18b6346a06dc1b5036616aa067c37d137211f404b86df025a006403b816f134e336c14b81b7036606d462389a9175a0df4000892f009e033c3f886ad0d0619dc07b8abd1219033e497847d0dbe04b466d8297188e2fe40008019121e15d448888bb09961852057c4f90896315a04bc001015e10341be836d012d02be000837d1b8202bc06c899501860db44b28df70a9e2d740d782fc81870df44dc8169126e039c00c871d154a311c55884df03461b4423e80e501b601dc000809501f6091c40183930e4902be000837d1b82039c00c8077015e26e450a8545128637dc38c8ab1135e05bc1b6812109a102be1be89b9003201dc000837d1b8224dc073871d156226bc0b781231c162a9c61e8bad17d2006440f893700022ebc2a584b3095e075c5378af10116238448488f28127254c47c8e270d6e1b8a03cc2fd07b62fb2000c36d0001008e240890f05ba244445b818b163900061ba801900460df400080d906f201e2000c37906fa00044dc406789460e6420a4001804600640dd837d00ce000457282db02ae024c40a880d092a2f12049c06706fa006405785dd0b52203a000c0670032188443a8ab1135e2a9c5be854500460df4225825f0426024c0b78121018600041f080cf102a203424a8a2c819f0df400c8067004602bc2d4806f98d62f3a000c44b00ce006431088751562307c1be8947004612ac235806f145a000440640c38896019c00c862110ea2ac40d1854500460ff45c08b8308d63462049c37d00c6112c4da801900ee018c033862110ea2ac460f894700460df4255846b00de16a40578815101a033a037c80f02ba28b2033c37906ea008c00c837d00ce030a011c36d06f2008a033c93d1371008e1be802301d62654074806700de2a3422d8401199e0cac46c406f901a03ac06c8df716ba2f64049827b06320c5c648896c80cf0df401180eb132a26e449e80db003211f403386210a8a1c743688aa715622a9461e84df183e311c03784ab02d20e4c1f38125012a22e445d8c1880df008c0b480e9088a10ec49e80190c421c745528c4715561f4455884df154e30f4368854508fa008c4ca80e501b6025414b8d5113ae089c45c890d10ba289456288e11a46012c443850480cf008c0b6837d004603ac4ca80e9137211f449e806702ce049c255839301b6039409686df00de00640b589ed13e227cc61e8a810fa22cc408f80b31176049433b86830436142208fc0e908fa0df4011899501d6059c36f89b900ce05ac4f98b3111da27c454089ed187a27bc06d80e5025a01bc00c8a0304460b4c266811f131505ae074847d127a049c255802301b603944ca812d0dbe01bc2f1829502d622ec0ca81c1121a2cac5978c3d1502047a0e0c019099a04b44458889111a14143458a6317f230f408f4195872624f400c8223158a270c5958b2d165e072461e8ba11502086c2f3889111c905ae1c9899501ca036c00c80b3070e088c4eb84cd044e147433b88b90ade29f45408c3d165e0492093c0e90046036c0728995025a1b7c037847d127a290c5208c3d19b62fe462385e3052a047c1118ac513b20e0c32a8226823f1b7c0968019099a0704295856e80df11f449e838507ce21742558a4119b6311c14a81bf121a22e465e406786fa03a4011899501d6059c4dc806f07ce019a037c37d004603ac4dc84450876039406d801917b602cc1c38a0d13f6275c18682b51bee1d7403789f113e6241c2588789106a2a2a037c0190046036c0728223099a03ac506830d0dbe04b423e893d132a178c14a81c1044e147433b88b90ade2a0c53e874f0d39019e36f812d08fa24f4011899501d6039406d837d0032217403389ef13e61efc59888ed010e243430d860f11b60efc3c4889680cf111421d86df08fa0a546a881bf141632f40eb830d0a3a19dc45c890d16562cbc3a789070eba37da011c379197603a41be8019127a019c3108875156226bc60f8023101a01bc08f84ab06ea0f8462a812118d6341a08fc80d089231540908d07080e31aa037c37d0046203400c80670c4221d455889af01d211ac1ba806f00c609ec0b7812d07a901be1ba837d17b1008e00c80670c4221d455889af075e15145538bad103e2aa43df8aa5188e307c26f8c3d155603a449e812708fa1b4440a811f09560dd4057839307ce01bc0b581250b5222ec011412599722392011c7d1003202cc61989fb14b625d44d882b7110a12cc0ca802280df03a423e893d0032) (ReplayFast.packedGroup 6 0x30f431086d108fa0ff45c08483177211140438b1d10b6217445b870501662384487892d151e286c443879f06fe188c514807b043e0632088c0010046151403b816719c22aa43df8aa5188e2aac3fd8ab1183e188408686d106de0dec3c785230012358c31e882709062ee43ee811082cf0004086881502ce28fc0008d11130e02740bc8aeb0f8a2eec5a2897282cf000408686d10a8a11f45598aa715562a9461e87fb188e0c4c1e288ed070211144fa40778002008c36888150a8a11f4225807719c22a9c5588aa5187a307c6238c29095604941f383f1116e22ec0598b1d0d3a24444768bf30de901de000847d00461514368844b0096205404d807706de261c6888a97156228fc60f84ab07c2247a03bc0010896008c36888150a8a11f438a8aa715622a9461e8c1f188e30a42558125147e0f9c1f888b711762c74059891114362fcc1bf404b87fa039c6334023800201dc2d2804b021a08dc0118d1f17610166000810d1a76096a011c00100b2012c03b810d046e018c0b185a508fa0ff4313816702d61b7c3fb8c751776281c13380cb086a12ac2488a43148212bc3418c4700460a020b5c00119560d9c13541678002016431383fd009601dc086823700c6058c09085a508fa05a45688d39130a1b7c3c980110052281c55f805b086a12ac0b58a41148a1fac3f88d3519b61efc26682951ac6351a02dc001021a2fb413782790d32034202cc001009601dc08682370a6a047a025c00100ee16940b38bb1194e016c02c804a82d712ac2488a450f7e358a025c47d02721fdc49586df09f2112c0b58b2516422c6426f8c1f14ee2a043e88c470aae0eac55184ab0aea23b457083bb00960fc437580130bbd05ae27c844b18521a4c2cc83e709210166000807702ce016c2d28bb1194e04e436f849d0fee13e4225847d0f121e4c5138c9b046e03646568cf700b2084c17f8c1b066e0cb41f08d4d095612442198a43106e22d461e88e480b700042d2809b0c8608dc0be805b1959059e225847d07fa12ac5218a45183e30f462d87bf02ce02a60b587810c4e13e461488e913ea02a444381b50dba34720b5c627187a13e442581130b31059e000807700e231c20b0c001013a0b92038c44b09f211f41fe84ab148630f46148a450f7e290462386df11da01c442580a880e311f422583fd0956290462386df11da336c2ab84f9148630f46148a4518b6307c47388b7117228cc563879709f230a447489f501521bbc44781b507d217c40388ad280ef0dbc000881b00ee05840b3878f021a11f40b486df0fca209c56e8adb15be30f4623872917421efc4878911116e22e445d885d0dde05ac16e8a8f01ee233c3828523056630a43038d290cea1cc4005819b0c1219b46a5416b8002043430d8d6305da00220b3c0010b42026c605848882c301dc1fe81610f1e189c0b3836f02d3000408680da82cf11f436f87e5104e2b9c56d8adf183e311c3df84ab121e236c44e416186de047a03bc00108fa01dc09e81610b26329a0b0c78f09f2112c23e86df0fca209c56e8adb187a311c3948c290d26239c47683be827b1e3c27c844b07fa12ac5218a45187a1efc33086811ca101de00085a100ee026c1b781d480ef13e4225847d07fa12ac5218a41148a307c61e8cdb188e316c61480770efa04f405487e71af501de000844b09f211f41fe84ab148630f44748839148a1efc5be884b00ee04b4403413d800213e4330868118521a4c5ad88e90efa1e1444780a9134a1b746bd81b70be202ac3f28043027905767168aaf13b60d820abc6331aee07ac4254151815227d40de8632825b000427c80d9195a00ec62b41298cde0a9a093c78f0c4e13e43f2882715ba2b6c56f8c3d17421efc61488e911ce19843408693117639443778ae307d6167c28281eb0c65047e00085a10146040425b8cac8233000406c8cad00761db2089c3eb19d5041606f8b9281fb000404e82ff058625ca06dc001029e164c0bd40a3800216841854097800216845ff40778dbe1f944138adb15be1fec62387bf014224444878d7b10ba22dc5bc80f680df00040a78593193500061ba837906da000200cc6031c21000600c8097037603640008077081a036c1be8be901fa250c03785a91802344c43f8aa715622a943668063175a26bc623816f0252028c25281230fe21db2051c37d00de006404b81bb01b2000403b840d01b616a443f806301fa250c6008ab1135e05bc0948c65020a2fa42258aa716fa097c5b58aa5188e307c61e8d130d9a054405684ab16ce11ac23b8a2d0fb60894328865d0d1e35ac106406f812e01dc000840d00dd01de1b6837500ee025c000801906fa0de440681bb1252028c089407786ea0db407e80db01ce18c45538ab116fa26bc1ba807706f2047a03bc01906ea036c2a28077012e00044ca844b04be05bc109812106f206ec08c80a3178e245c331838d06b9048e1c9890f122222ec1de887881b70dd41bc80da823714845c941158f061e346cf40fb8d2a15b206dc36d012e03ec000837d0df600640dd822901b503ee1be811506da03ea08ac37d0032025c0dd80a306da00044ae8115012e006449480db0f6223e4497811a823f0df407dc0191016025e1ba809681d7292c4558ba7182e1ffc2f988eb171503a63d480e593021f045ae8302819f233442640c38692)) (q (ReplayFast.packedGroup 6 0x43f286df021a008c03a847d15a202341358175015a059c2558a41148e336c62387fb1222359448788271c5a2abc45c88bb0efe276c57b8227052606d46724167800209ac18b843517da1d5c096c2f514c231e2046c001021a05dc4c282c1010f0ccc17f40778002008c03a847d0896047c1bd80770fca021c1f283ef02ce023409680ad04d5059e3f286df09f2209c56e8ae715be30f426f8ba111ce155c45d8a2502ae35dc07b8165895e1874283415780e604f60348b92825b0f841bd808d18360c1405682db1825021e00087e50dbe13e4225802300ea11f42558a43148229145238b7d187a336c62d87fb0cc223a42ab8827155e1dfc3c38aed0e7e30ec13180ef03ae01a466840778002047c03b837b0b262db4031826b011e02b418b8087024e2b74096831b12be333c17a849b08422d3a096c08d104d049e000802300ea0fbc27c844b175a30f4340866111ce23a445d855514de2bc42948541096204662578840811b0004011807507de0f9427c844b011a2cac61e866111ce2abc64b408d80021e1c3bf802300ea0fbc1f284f9089611f404686d70dba04642aa88bb042e242c4738abd164a061c4f4825c82332bec39f886b1c0102363bf844b08fa353c1874087800213e4225802300ea11f42558a43148a291c5d68c3d18b61fec340866111ce0dcc45d8ced0c2230942848541155e12c45f9882680ef0004011847d08960dec0808cad04d60b6c02c87e500ee301c255407780021b7c27c844b08fa008c03a8a4314822df45d68c47025a0464432891080b30004656810104d62ada020c001100d008e00080230082151403b810d011a2dfc310805908f6049c6eb86cd0fee1c3c5538aa5155230f462387290f7e130c0b787c7090221742b188e90d9a23b445c871b175a188440a8545088a021c07b86eb007a0a02093c00108f615146708367154a154462385950d9a05bc09e4059800201040118077011a2dfc310810d0a8a052c0bb817b0b2a1b343878aa5188e049c6b28059027b1514310870f15521efc5528c4707fa2e042228156811b0dbc000802300ee0434020814b02ee049c09e405983fa38ac358808d122e0c5c115845b00b104f60008545027a1e3c3108ce115562a94554837b0ff6311c3df8a27104e148c1fe8b810ffa1f7448281578876021a09ec0010b35049e0008077021a008c0a5817700c601042a2846b08ee11c40fe83fd01ce08d45538ab1155630f40d187d103f207ec0d881e1014a30cc47d822b136226fc0e58a9e80ef000402085450046112c03b809919c22a9c5588aa5187a307c6238c29024e11ec5c084ab06ce0fc45138dd71baa130c3fb816f09022c72093c00100821514011844b00ee02646708ab1183e049c5c084ab07c20fec5138b6319b232b2093c0010046052c0208545089601dc04c8ce115521efc5538c3d08d611dc093813d02ae0fec5168b63040632b20abc63d0b3104f6000814b0f2630445b141278082205403b812508ee112c2a28023013233845538c3d18522aa43df8aa507fa049c4258598824f1e040a8412580021bd204cc00116fd01de020844b0a8a0dbc03b862119c21e3c4798aa715562aa445b88b9117630f43fd87bf124630a4413852307ce35f203bc0010082112c40a85450046052c03b8b810136064c6568a3f05b62f7c35540778002008c0a58041102a11ac03b809b091e064c6de8101195a370c51f8933054901de2388477089615141fe80e71a4a23cc55488b7117223fc3df89230efa287a020c0010046010404c8076813f0004086826f045a0f7a04cc36f00830004020810d0046052c051816902c605dc031878f0fca209c56d8c4715ce307c56e8c3d0132027c39484ab07ce0fc4361409f80021e3c3f2882715be1efc5d08ae703462b6c086802308d607f41fe862702ae1ee40fc852312350266000878f0fca209c56f87bf17422b6c6238ae703461fec0868023088a10ec04c87291242028404f837b16c5027e1fe86270f7207e40898d6317f50266000810d08d612840fe863d0c4e1ee45cf404180020104011836f00ef16940b2404180020104011814b09f2112c03b85a5195e32c40bd809107f6036465686e50956014404f82a680ef0004020844b00ee13e4011813d0f1e02642c987e5104e2b745738adb187a307c39484ab07ce1662020c02300820446000814b0b4a32bc0bd8091195a1b940288a72808300042388477089601dc27c80230f1e044404c85930fca209c56e8adb15be2df45d68c3d17f22e843df86810d2630a433088e911ce27d42cc863d16b62b8c41c88931206332c27f8a91008212cc1304111889601dc093837b00dd01de04b8023800211f401185450da201dc0b38ce1154e2ac45528c3d183e311c088816b02de062c0258c2909560fc40928dd711762c74261418b88fa008c368854500ee059c6708aa5188e05ac0b78aa90f7e1884222843b094e021e5dc8b1d010d05be3f68d4e82d70004011854500ee059c6708ab1183e043423e816b09560fec004416b800204440b580771bae008c2a2816719c22aa43df8aa5188e2ac426f86210da211f421a8445087605b41fd87930f16021c6b18b1d0fd60b720b6c001021a38ac694814712c2084c535416b80020444011854500ee059c6708aa90f7e2a946238aab0fa22ac460f81a3154e) (q (ReplayFast.packedGroup 6 0x32c453812105ea24340b08d01002222e438d8c430a9602d42a0412f8122008c09282cb0896043405b843b088a0874030854500ea039c3688713154a311c55587d11562137c0d1847d1222243c45c80cb00c6078c04e80ad025e2e0c64683e5044e276c382412f836a06cc0db89e30e09032e03a812d0242052417a8297058218543ae8d54816f08740a7880f040637dc03f81e281230244086836f016e0dec0658127884e064a065c061004601d4073863115561fec05b87e5104e1b345528c47154e30f42a2847d121e049c474874b0195049e011807500c2039c3188aa5188e02dc3f286cd08fa243c45d8aab0ff6209c48887611aca0dec55881a3154e2eb42a28445024e129c30a83e3191a07dc123854a816f0184011807501ce18c41b78091021a2a9c61e88950a8a053c05b817b02ee0dec04181e302ce160c47485790aee20cc6a0815308120ffc45540b786f60244086802300ea0184073863115561f445588c1f154e30f45d6854508fa02dc4798661095622ec1f283ef0082289405989a1155e2a743118bf30962207c2a080b501e902de1b7814f012204340b382030486049c3f0843b088a10d4030836f08fa0244086802300ea039c3188aab0fa22ac40d18aa5154e129c4128623016e236c47e812f0e92233c36c82b119bd04be3f087dd17e61cfc059897d036a26445c1806905a902de03086d108fa008c03a80e70c622a946238ab109be068c5538c3d175a1514470890d0c2a2e0c64681f7052e01a412380b70b8e2e4c40f8e40824f10ec22280610da211f4011807501ce18c45528c4715561fec55884df034615144138911121e129c3bf87870c2a22dc5cb8b83191a0a5c05b81568123008c03a806101ce18c455587fb15022ac40d18aa7187a2df42a2844b06de1a0447988e90cc222ec1bd80910d9a1f94413874b019611ac189847d08ee12940b58413025a169c3cc87630ada1484087818505be07ec13181f713ae00fc0778a50821f14440ee8af11965032e5528c471562307c0118075095624443b0818a8123008c03a80610a8a039c22588f3117618c45538c3d0cc223a4340836f15561fec5588c1f175a2df402c8091019624043f084ab0082049c0c580df103d032e41380410f0e0572048c02300c201d41b78059029e112c07386311562307c553847d095605dc1e48127015a078a030c02300ea0184097822912ba0494087810d02c60f3c11b8c750122099c3974091821a08dc0488229079e2574092816318ea2eec03a883101961f1422d8a8d1bee2154201876f1155043e0308367025e08a4159812f0452008c4ae88311bee1dbc3ae807509f2112c03081250fee013c23d86df093a312445a88bb02d2018c0f180ad021e23a441987cd1862181c2558c5d19d9043e36f87f708f62c9458c84df188e043c1d54169906237dc3b98125123e0bfc1f08a2f06720cbc25584331482084c66d8aa2825f0dbc030407784b60274050406180460184114812e80c301dc0a58061021a05a40bb837b084f052c0f1816b122e0afc004c45b03810006000800885af000416b41038002040a210c0011a7d106e0008618882b000466b441380023042006c00100190fae0008bb087bf000469443c9800231c21e2c00109510b8600082e0875f000472a43a7800232b203ac00100e900ce0008032873300045b943858002396a1c1c001090908de000823680570004015437f800238aa1bec0011c5d0de60008e5286eb0004304436d80021e721b0c00119d10cee0008a9e85e3000417843378002374a195c0011b690c6e0008dc286330004213431380023722187c0011b790c2e0008dd68613000435e42f580022aea176c00115a10bae0008b0e85cb000465542dd8002329a16cc00119cd0ade0008cae856b000464d42b3800232c2042c001010905260008148828f00040a342a3800212e20a6c00102990516000814485130004184408180020202083c001020d0a0600086b0821b000408640838002020a04dc00101350276000809c84f700045bd426b800229ea130c0010b25096e00085a0848700042c7422980021692112c001130d0876000859482eb00040ba421b8002258a106c0010aa108160008b62840700045b641fd8002289a0f1c00104d505ee000817a83ab00044c241438002050a0e5c0011359058e0008162838300045a741bd80022cea0a7c001029d052e000814a832700040c941bb800229ca03ec00100f906560008a6681eb000407a418d80020dfa0a0c001028104fe000813e82e700040b941018002040207fc00101fd05fe00089888277000409d417d80022582047c001011d05de000817682f300040be410980020422096c00102f10286000817e80c30dec000802300ee112c03a812d0fca13e408f814b19620184031826b015a05ac23589170722102415f8b4f075a06341f28195104e2b7456d8adf0ff62df461e8c47174202844738d771176264c07b41958002008c03a877f0f0e062c4738b19188e242c42b88af0e5622aa0c6c001004601d427c844b0956290c5228a47187a316c3fd88e90cc20dcc267882682d7000413583170f4d01860008193195a0b6c0308b3a825b036c1bd805880ef000403b810d004601d40b4811f02d60fe40468ad102ea09ac18b83e100f20b0c096418b916e22ec594416b86f6) (ReplayFast.packedGroup 6 0x1d243a9875702d2052410681510106078c06280c702a6245c1aa8b7706d5052627c80230892006423e86df0956290c5be8c3d01ba05220b4c3e118622a1c17e8ccf0c7d052622484f911d203cc5218a4116fa336c13180ed0292078412a8ae9026e0a820a8c89f02f102a60308229006e13e401180f3003200c4224862707fa02a42a4814b041a05e4031808303c60314063815308d612ac5218a41148a30f45d08ccb02a1054e0a5835d0277333c1ac403785da03fc13d81e3028e05e2018c02306e2006401886cd0a8a008c224809d00c2089419e8aa7187a23a441980370276191c2068be1115e306c30089148277008c22480310a8a00643668061044a0cf45538c3d11d22aac540809d102a30a441b8831123e1f6c1f0849108fa054a01bc023089200c42a280190d9a0184112833d154e30f447388bb1562307c5d68b7d013a04ec5c084ab07c215541828c1b19ea2bc40b1827b025a075401b85f5122a144a0b1c54511d203cc0a48bd511e904ee18981788063008c1b8803080e3268c09d403184b6006404e806102c2028c018807112ba19044ea4031813a096c32182d9022a146401881d482c3052c08a413f813a096c1f0813f07fa040c6298c1b060a1d6c48a8037037104fe12d864305b214dc08a410786c204fc144833b020e02820a9c225013a08340bc812102960a243fb8031199215d20a4c0f31876098a08ac25b013a05e207bc1310ae5028e12d80a306c2041c0ea401980320dc401140cb843a0b6419b80ff050102fe2598b928123027404482f502f1022e10e809080330064011836306ee0874024c0cb05d9006601183630032008c030880f043a053417683af004a020c04e80c90fae343a00cc019004603cc2a280490da22a6c1b1833d154e2df45098bad187a098c06e843d11ea13143e181e100422f5405f808b13f20ca200cc023003203da048c14d022a020c1b64019812205342e08261004608340bc80250106027406280c918460a9c00c88ac822b02840bc814904f50246011809101ef0d8c071c26101b6032e1d780b5810609ea048c02306c6098402480610122038c05481fd075d02a623e83fd0956290c5228c1f187a316c3df80a88123098404e83ae80c3127c01140498892008e011807500c215140738091016a032c1fc8049152e2a9c5588c3d0346026403d81fb03c2018405a802300ea032c1fc8049152e2ac460f80f7095611ac2a283670296068c0738091013201ec0fc81b1054a178423b8b6715561f445538c3d0a22246c08a87b8826730f45be85450cf2098c0c181850a22289452b89db1bde055207bc0610092008c03a8a97154a311c55587d11562068c36680cb07f202d404880e7086a112c222810d013201ec0fc81fb034206c40c0827904de125c1178d810b7206ec2dd8d6501ee1fc439f89bb17b617b41e384e081ef02d42258435021a008c03a806101ce032c1fc8049152e2ac40d18091013201ec0fd818104de08bc13c84970b7216ec0fc81b11b0206ec2228aa5188e1b34601890f078e17bc07b4049804601d406583f9016a024403080e70a8a08740a682e700f618c45538ab1155630f40d18a09183e1f440d0812f08960fcc68a8b67095611dc28880b313f6239c15e88b706ce012470c82f2825f04340bd40cb816a0244011807500c2039c065812f0d9a2a5c5588aab154a307c3e88c4702ba11ec3fb87c70fb212ac240855515f604cc031809d02c21d840a9416187ca062c43584b10bd61402099c133004601840978a971562307c0658091016a057423d84ab07c20b5a099c02300ea01840978a971562307c0658091016a057423d84ab07de0f945528c4715562a045538b7d0d9a151406c810d074e098c01d8183026505760ae8a39122d05760a5841302ba078c18b856b06b105760a58bc7025a20ac6a0412f812202d410e82b28197024401180b500ea01840738545086a112c065810d08f6083404c821d0c621b343fb8aa715622aac55281a31502311c6b287c70fb222e446d8857025e018c0f1808f045609bc13a81810bae1c0424b81fb0c962082097c10d05ae05dc5178121051208b42ba8573002209bc26484cd0ed22a540c0871b0b9102d6048802300ea0184073854508fa1b443898ab115562a940d18c1f0fa2311c05a8d65025e0fe416584ab147e01ec1f481a117b61cfc3c181538996162a097c061016a1514011807501ce1b443898aa5188e2aac5408ab1183e137c23e809102a612ac1f7815d031a04e41d587c70fee1f6445d812e82bb008c03a80610a8a039c36887131562307c23e84ab07de0f9450c88fb117623ca0a9c061016a1514011807501ce1b443898aa5188e2aac5408ab109be0244222843b019604e41d587f70fb204be2ba87690c29032e0658317062a078c5fb86628197112c086843517da37dc160880916ba075463c40b580c21514011807501ce1b443898ab1183e11f40488125043a0b2c05a84ab07c20e1417281e2816b024401181250596112c08680b7025e02d403181e3015a1fcc21d8445089601842a2802300ea039c3688713154a311c55884df034611f4253834703f207ec04a8d01199a1854622890c816b024410e8023024a0b2c097844b021a02dc3f9847d00c2151403a80e70da21c4c5528c4702de10ec2228ab109be2a9c5d68385025a))))) (q (q (q (ReplayFast.packedGroup 6 0x104410b88c50cc60a4c716806313e22a043e885bd0a0204dc05f41d1836e13240a980b3144a1a740ab851f0ada29f45428b7d0346137c0fa82970526060c1258247037704dc6e741b98dbe054c00c891116562cb45d6813d0316086410b81c5027d062e59984df16562df414981e704ba096433e868901de176209fc0b3141a1a74186851f0f4904f62648611036e288a08bc6df0fca12ac5208a45148e2fe46238c5b0ff6244408b890e82470104230813c822f1b7c3f28153104e1b7c3f287870efe048c1b98117026e04fc68a81f9036e2ad209fc5e509e22fac2b6407f803201044ac800d04b6027409f810318a612ac263866314820e345fc88f90aea01fc090812c8083098402c804080df0064037816f88ba0afc0e081e307ad01be03787e501f600640068111023e1e3c0b7810d0002062a0b7c01900de044400680fb023e1b7c3f281b903fa05bc25583e707e21e3c4138add15ce2b6c56f8b7d175a137c623872917422d0c488890f111a06ec0e28411042e23141c7817d05261c6c6678177036213fc5a083a6838b28941c38a8f162212bc34488c90a8105be3f2878f02dd06ee10c8e4502fa03640bb41b98f1e1f941fe818b895605be7248a4682db03640964023813a008c101416b90b2289458e8a5d09622d4a0b4c19b07bd03f66af83a7040903ee03784350032003425387a9023e044407e807501f604f20a9c5210aae04c449c415182ae33b44e687d10f72188c5c9413d92b201d408686a9011a09e404781ad19de10b439840fb8dbe1f9421c844301f6209c56e8ae715b62b7c5d681a309be2fe46238ba10aae244409e85e50c3a054c39c861502a20a5a0a9c44308721b7c0a9873d09961d0c2b6851d151d054e30a869102a30a4c09b8251049a1ab209ec6df0f7234545c98b57036a21a40a940fb888610e436f87e500321e1c3bf80fb1222243c30a8151027a054e0a989ed13de2eb462d81f903ee01a412b82530d59054e14b8293026e0944124824d0d5a07dc0d18a7882a3179427b84f10c3a1a542b68a7d150a2eb426f84fd049a0a4a09ec44308721b7c2d784c910d22d5c1c38b11119215b454281a309be34540fc8557027903ee3bf878716662cbc0d184df1502155c0918ced06e613c430880fa824713d40ab856d0233147c71641118296245c0b58b0081fb047c3c784a700de1f9421a800d104e2b745738adb175a137c5fc8c470e5203f40b681fd022204840a5817d161a094412684cd0d5904463f28019001a05dc58080d9074e1b7c01d89110d5a217433e8689178103f63f2878f104e2b9c26f81a3086a006431380fd021a1aa41958279042606040be81fb00c605da07ec78f0fca209c07e872915b503f63f2878f104e2b7c3df8ba115ce068c56e8bad088610e400c86271a2a2dbc44d81130f7221645ab851117262bc406f85210dd613f425885be81770b040ea407f874e042426d84dd05a2220c6d64071813a01840ea81410582175417f83cd081d018604e812d074e104c6378cf48083053c364820311f21ef40f1807f0e8d00ce0208023874e042416d84d901f9003600c846b00460c4c23e80330452174410681791302078c4048201018a0032019c377004500c606d826107520ebc06281e2804711ac189847d022201bc0b58413032500660118363003100b63c0869c8033008c1b88019005a1b342a280310046112403881fd00c2046420681230296081438f8cdd18360c1413d8ccf16ba0ac4017845100660ec419e81b103a22a9c5588aa511062df45098bad187a307c457826304be0ca41a48a0f11ea207c255860703c2171c05d8af515c60ef4510412380c204640388019005a1b342a280310046112419e8aa715622a945d68c3d09be307c62388e7095622ec1c9812310f21fc41dd8297024204dc3b680d906fd046600c802d0d9a15140188023089218843878aa7154a2eb461e8c4711ce23a46148d6511da20dc4fa8b97077e18cc0e28b5f0ed9018603881fd004611ac189847d08ee0dfc03081790232103466e8c1b060a09ec6678b5d005e00cc00783b103a2031c44185a3105a22aa08cc019005a1b342a2803100461124310870f154e2a9461e85990bc218cc0d882a480e3006401686cd0a8a00c4011844901ce0cf44798aa715622aac55488b7117222ec5d68c3d183e1f443df88e902a201c425583930aaa0f945128af102a603845af8157099a1ee4280874d023101c60b48023089200c400c802d0a8a039c47988b90d9a0cf45538aab15022ac40d18bad16fa22ec2358477120205bc252814b00e21c7c03181e3170608ac68c407181ce151447a8baf103e12cc25785210d6a01c4034827282df1514079867904c6097c40f86b5030a37120b4c023089200c400c802d0a8a039c47988b711721b3419e8aa7187a2aa43df815111d22ac460f84df175a2df445d847d09560e4c2aa83e515e228940b1815301c203c45af81371885054e2a288f5103e04620a8c0e70a8a2e041fe847712461e044fa41498296168c1ac80a507b22f72054c4770f9500b601183710032008c2248061045200dc07984f9015207f416c81790242052c18981d5028e1b7c008802d005e33dc7188217042a0f8420684ab148629045be8c3d0e6e336c1318693037e07846a240a980460184114803708ce02a44ae88310f62) (ReplayFast.packedGroup 6 0x2df460f825f04260aac05285ff0362073c459838f082202a4001847707ce12aa054c40d05c5000e32885430d9a1c545538b7d04c606045d6834904be2aa43df8aa50c4218cc31c8e170422000c29083e115ae26cc0c78b3680ff006400387a900ce245c0a5807f006e02544158330812b245c0a58ccf071e08b4232407f801a006400380490d9a039c38b8aa5188e2ac460f87a900ce26e448b8543088e01fc2558b8107c2255c05d82c480ff1b340738717154e2eb42a180f30692111c5be825f00462aac540801908ee11c40548a2513b6055403f841b09621cfc3f884cb0ada148428e81dc80ff1b340738717154e2df42a1802301522eb407984470cf22aa43df801907fa283c5a840678032019c04a807f081a02f203fc00700ce025401b82250032003423e80490d9a188438b8ab1183e01fc25583e1017b07f40728389183501fe00680490d9a001c0338095006e089431087171562137c03f801908fa10d405e40e585e2337413d83de817b00dc0fe89810f821edc4158b5d059a002c1cc8bf1042605f204ac07f00320034003847d0f5201244bd8ab1183e025425583e101c902ee3ed87b11222215c5254095800e006405d841b12ae0124006897b154a311c55884df154e2eb4554806700fe11f43668435088210dc4c080bd0eba19d433f8547064e03ec36687eb012a26cc27e873f0e361444434813c812b11f42b28d01102e025207dc0191222243c30a88b5052630841098c08817b001c00c80bb08360124006897b1562137c5538bad00fe11f44c0875d064e1bac3b681371a0102ee03f8019000e1ea44c087c110122d74181840f07960802033c07f00320034003847d00921b342a184470e2a2a9c5588b7d09be307c25583e1017607f403340bb888e03cc131839501da0f940dd825480ff006400389b88093001c00c814f101e01243d48917177d0126003821d009200340038543003208744078bbd0da211f44dc8447009607f438a8ab1183e12ac1f080679572306a003c377000d00ce0d981f6804703cc22640078032008c019846102de01fc0888019004600cc230807f0fca23e43de874716ba1d74006807501ce1b4423e871715622aac55284df183e2a043fd8c4700822444487800709560f841f28c1b013a209c3c38067083a23145578af71915019e1f783e508fa155451286150e7e276c14988c3044d001e006802300ea006407386d10e2e2a946238ab1034600cc086846100fe1f9447c87bd0e8e2d7400385a70026018c25381fb03f206d4033401385fe02ec0964007801a1b4400c802308fa01d40738717154a311c019810d08c201fc3f2891115562a0402087fb1562137c0d188f90f7a1d1c5ae875d02de02743318c1b05fe0c541f082c103aa209c5608c7908521dc400380bd0cea09dc0d68cef0bb5001e23e891100ea006405f81b5036e06cc033886b03f62bcc0098006817f07dc123829280ff23e43de874716ba05bc0a786c9017e31e418a866280670064019807f00660034011807501ce00642a187191562307c23e81130b4e027407d84ab07c238a2089c2b505da051c1d340fb8046006404e816f0cc60c5407d817701762fba07dc02300661f94006807501ce150c38c8aa5188e1b3423e891115561fec06c8827017b1c645538bad0ec22ebc2a5851f07c500ce006802300ea039c00c85430e322ac460f80bd00b2053c00c847d06fa078c18b803309560f8405f8457199e31e468b8558817f078c18b814f0d922e140e0403383c60c5c0a78bef0d922e12011c019004604340198127001a008c00c810d0f7a23e43a38b5d006603dc23e800112f602fc64440f7821a07f467983de817f008c086800108fa003400c80330d9a1f943de88f90e8e2d74073897b0f522ac455281a3188e300c42e806703f6018c60d82ff081e0b041e581d5065e2b02019c10d0f7a23e43a38b5d029e1b2463c831703c60df2011c00d0032008c019807f0a861b3438a8aa5188e2aac3fd8ab1183e1f9423e8c030956222c41340338032053c01987a90d923502019c14f004600342a1801908fa2acc5588c1f09560f843648e2716ba1c341978c7880470064011803300ff05bc08840338046052c00c80330fb605bc6a04033801a150c019878f155a3382019c2430065008e2218439001a150c00c86d108fa2acc5538aab154a2eb45408c4700461f940208c0311da35ec487885d16ae144452e8b1700fe15b46fd84cd172612cc077853880ff1474464402395561fec0068019029e008c3c78c1d0fb61f7403f88f111f21ef43a38b5d18f20c5c18a800f1a9a154a03fc62115521efc55587d107fa044c3fe884b02d5008e121802280df0fdc0c281f704fe0972006c019001a08a44ad400d86ee0032020c52101ed003600c89b9003201bc02087e512b201d407d800d0f52044436f807f0246045c1f283ef0fca006408886df02a601d405f882715ba2b9c56d8adf16fa2eb426f8bf9188e2e84488890f027e132c432856d0aea147409b81c51b0e085c12e853d04b104fe36f813f042e231c4628293036e07b40f5820a827f14445128afb02ae35dc43540bf87c21f9400c81110dbe054c03a87870efe06e442b8ba70c0e02fc4878b2b0316085c09f40bf8efe1e1c05f886b15e623ec4628a34817f1dfc3c387e50dbe054c26481b703a2)) (q (ReplayFast.packedGroup 6 0x345432885d8839f01d44a9806303c602b46208d770c0e23343dc85070ca211a2080c3e50aaa040439f85b10a3e12bc2a0410387ca27244f68a630206085c0b581f501fa06dc0d989e508d229dc28085410abe156c14a416b83ce18b2081c3e50aaa1cfc28f81010b6212bc0c38541167e03f2080c6db03a103f60fa826304ba06cc07785de81f723a40548137009902a627c844b0eda03bc15081d704462ba461c8c3b107e09742d882830b7901de001814f103a0f5402c81e30259004e00189530c82096c081809d0842004c5e3896c8027000c0248077013a096c05486e9159e245425e84bb05fe004c0ea8819065a168a054c003013a096c39685d30d7616dc33289150eea0bfc4098c04812f12d42a0401f80061bc424a814b003e0aac115833a803f000c12d86290de204b415680fb04f6076c1b44017802e007c0fd4001800602a44aa837b000602a44aa836f000100c6080831a8003000c0548955012e1e3c493894f104e2b7c3df8ba115ce068c56e8bad00021bc424a814b06ee00c415580fd07fa189c3dc889b02d604340bec22b03c6064a0b5c003092a00c407e862707fa1bc40a582ad036213e40e781f901b2018c0c9409780060004054895506ee025a000c003015225541b78003015225541bd8003015225541bb800302d6038c05180a912aa00044a7416b800602a44aa836f000602a44a784f912aa249c0b5878f104e2b7456f8bad17420ddc1bd817d0dda09840a7821b103a161403384c70a36189c28284c500c60364101416b800602a40b58954841b000c0a5849503c6064c13d810d05b62f141ac8813064105861fd8627194502a600180a902c208a450b416186f6000c054816104522c9a0b0c36f02c103fe01b80ff03aa05cc0cd827881ff000c1bf80ff04f60b6c1ac833110260c8434388d110a5071e0fe81c7041908464e681f7104e0a1c145821082c30ddc05487a902c208360018113041a25b412581d502e60b040bd824905360c02125c00312da05dc1d382db1ade306a124c0031141058605487a906ee044c106816084232b9c56d81a317f2001c2de8a950ae5083600181e302ea228418f417b83aa0b04667834f08ae2fb20b0c0a90f520ddc08a414793ca273412f81231a2a177a08ac00312da02d40ea82c1018b0c1417f8ccf081d02d620981768153051c054837b06ce009600186f104521ccc24a814b101a0aac0bd8179064a199c0628269004a10c43dd88d48153000c0a386f1042208a450e87350e6608342e5811502c2092435d80b50151092600185cb041a28742db86670c9e0c640fe824902f1058600186f1092a052c01b82ab0cce1aea08ac229041a045404e8161028a09263e7828884230ddc0a3893d012e1e3c4138adf0f7e0dbc108422f94a2267c07a421180061bc449e8495029603f415583fd0c4e226c42b8191185e204c218867111a9051e0a3822f06ce000c10842378c4e24f422584f90d4212ac1008a43148a03bc06f8c3d18b6239c67688c1196908be1bd814683171e4c6fe818a828f051c117822906c605c2117c36f028f000c0a3821184522bf2100c3fd0c4e12ac5218a4516fa2eb462d87bf022e001c0c5c1cf1135051e1bb814682db2dd42314147927a05b43c7882715be1efc5d08ae7183e068c56e8c3d175a062c130817d0003043400081b900b704340fe837f02d20f7c0a382c100b6170c71841b9927a1e3c4138ae7183e120c56f87bf1ac62e8456d8bf909be068c56e8bad0c4e1ee42918623113622745dc81b9038a12ac43188df03ba1ab20e2c0b3044604c40e241dd836a218c43080bf03ee1a5436a85c50a81073e3b6885f0d5906e623a8c39144a088c103804103320a2c0fb417d927a1e3c4138adf17422b6c5fc8ae7183e137c0d18add187a2eb45be844b09f21a4c47488e7107205f40dc84ab07ce073c10b81171182097407780df19c61b6c5b441cf907213e42888b17035a03641bf8121038b16f40ddcb35098106e623784751872144458b81ad01b203bc06f837f1a8a088c090825d099a0a142ba41ad80063914061417d927a112c27c88e910721e3c1fe86270956120c003862308ea05f20c5c0030f1e24f401b83eb089613e41fe862711ce12ac24180070a46188c45a846b08ea25dc0bec0bd01be113a0b8c00309c505b60b6836300060dbc5fa416d84b605ac0a94071813a01c415f83a3037a0c1409683a1069e2fb2024c003013a096c10d8049040505ae1bb811e82a7000c57e413f914a1e4209ac0030cce199402b8c2e800704d409f8003126a24bc114886702e104fe4988002826b24dc00141298cfa147426241278e2e2ff40d041238886305208bc4390d4504461d3812c820f2ac40d18aa716fa0614642826300c605b200cc10d0325000e0018019146103ee4f08721045e0aaa06dc61b0d12391c44e40558296170413082e501b60adc1d3805500a2390c0948580817b054451240bb84521a5a054c20d02f2051413d40a5844a041a03fc1810329000e001836300fe00644dc40a1821a028203fc36f000501de086807680cf098416e404989b20e9a006c1351421001e0028c2c8007006400680490f52019c0a5891700fe07f40c98003070602946ae82648007001c033814b00fe07f40bc8225003200343d489b90e3e245c02486cd0a86111c38a8aa71562) (q (ReplayFast.packedGroup 6 0x2a4001806900e6112c27c80bf08de11d407d8bad187a1db447380df12dd03ee0348073139227b409f81d701f6046209fc2150262040c0f282908233176471c80bc817f12ac5218a41148a2eb466d8c5b0eda155c2ec81d7017e03ee30885b0804b112c4a087e30fbe1fa427c87db104a04fc01282190a3a059407780df02d611bc23a8119139203ec6764119889613e45be8bad187a09742a084b1039d03ee00189c914fa04641c881851a0e03ec09089e50ade29dc275854082d7112c3ef87e3128200940b280df01de147410c84f9095607a45228ba103e50096001844b09f200945318a6916fa30f40d18c1f11ce12ac241847501f6232c0c28e34827f209422589410fc61f7c27c83ef07ca12940f883e507de112c27c802503b6298c5348b7d0346137c07e8557030605ac12a81370bbd033e00180010fd2004c22589410fc61f7c27c8953104a033c039806903da04fc054c2190a3a059406f815704462e5c258854114f227a460f825d015212aa09fc0030fb613e4225813f00d201cc0f784ab08d61dd40c888b510ae239c5908b1f14ee04f438d85410aba2a5430e84fe83df000c034807309f2290c5228bad187a1db447488e701be22d40ab822317162e5c42b883d027a14220f6c06900e60fbc1f284a503de07ac2ef810304ba055c4ef89e5172e336c53b84b1052615842a040cf8006033c00087e90026112c4a087e30fbe13e44a9882504160f84252823b13da298c01286d5043214740b28557052603bc0f681f28417000c22589410fc61f7c27c87db027e009436a82190a3a059407780df03e607a42358775116a09f447341e98956290c5208b7d19b607a412e41f395921ee4258841882cb04a459f8950804b000c6bb816509f2009438d85030aba159c2b4854114f229dc4f484df16422c0c66941f1843214740f884b1159215040f68e3f14f107c628e85ad09aa2bb40598841118209f447441db8c3a18440f8871b0b62040c2aa821703b6097428189e50aba29dc2a041db94c629a45be84df02d60972067c00300021fa40fa801312a61f6c4668e130ca2076c18280630fc61f7c3ed8825019d076e0018a2f114a122c469891c819f181c225894109f200945318a69027e2df45d68c3d0346137c1f083ef07ca129407e80cf060904fe0018a6314d230f460f88e7186e12aa067c1e3015a05ac10b8247103e073a012cd770415000600080cf045204d41b880248277000c4a9813e826b000c68940cf86f6009205dc00304c2254c63040a9830a30e2012c0030002254c05486f1019e08a405d8a1d027608c44f58025106223343ff81350eae34bc249840907d9033e1bb800101520dbc00186f112a612540a582ab016a078c14f8239145e033a0e8c0031026377a054c0030002254c05482291a2620c41b1880c827f27ac3528e03159e18aa09dc40d05c102a61b780a88127000c0494119944a02cc0ab8b93140604dc0d984cd05a625aa054c001015203e61bb800312a607d40808403145e115c245831511a210cc07c81c112f22994333823d108904060fa82a881530ddc00181f5015200dc04681e302ea0c5c0e0845b151a25b409d40a989f2112c000801300ea25040898261020202a44138add16fa046406f8d9c8233112c4a0882715ce307c2558475090613e456e8c3d11d22b7c5d081a316fa1fec08c807300d2055c1118a25107e061412e821104321844284411988ea13e422580fb03c2060c0e78c39096230aa07dc25d04fe07ca054c0030202112c0fa8001002601d44a08953037a02a4235896d0956102442788f7148a0c146208c5b03b502a600181f5037a000400987870efe0404089826109f2112c03a894112a6074424184ab01f60c1417f8a2f059e0c545f68425027e02a45928b21034629dc08c800501be1db208cc7870efe092427d815702321502124cced0c221bac06f837319da1a5427b8540815311d43c3877f09f2112c4a088e911ce20cc6318857039e040c054807300d213ec0ab82231c5a289428f88bd107e15042848a75027b1b6c09e4103800a037c1318b3f0ed902a627c844b020627244e689c716fa2eb4540825d043209fc1418d370151073e27c844b11d2078471b8c3a82070dcc676861109e2073c5f58a7117f215b4146857081f7000c13084f908960004009807512a6078c0ba80ad062e0d642d182cf05ee20643a98103188227244e688cd16fa2eb461e8a810ca203ea0e8c0130f0e1dfc13084f903ea01d45218a4516fa2eb461e8c5b11d2239c4198103060a28bc20881d100d213ec3b6854101be1e840ab8e2c83a313e41b981cf19da07e400380df036e315a0e7c61109ee2fac2a0413f800618dc09f4103800601d44a9806303c605d40e84101822613e42258001002625041f084a50202209c56e8adf187a23a44198ba103ea0c1400181cf04c10406001839307c2098427c844b03ea000400980751282254c3bf8787060a018c0f18103015a07044b683ad020107d600182c105860afc0ea88191a0d040e001800100261e1c3bf839307c2098427c844b00ea25044a9806303c605d405683170b4620643a981019882181c466865102062df45d68c3d020223a44738217117e0974557857e83b7181c466806303c607e468a865106e602b42ec41d186e602b418b835905ee310430388cd03f2) (ReplayFast.packedGroup 6 0x20346fb8bd916ba05d425f4013800600040738943022605fc5588c1f09be068c5538c3d175a2df4225854511d220cc00f80130486053c40e80591a0e0df41c583910812018c0f1831707aa11ac48984ab115e0f942da80fd047e061c0f380d70a362ebc2a0824709620a4c42086c50d96388a009c0010006007c22585451286039c089817f154e30f447388b511d22ac460f81a3175a07d42d3809d05fe06f4182817707c2102445188a703aa0d5c1a98483095600444928475002616cc2f085fb0356145416484ad0db215043cd865911962c444de838680270004001809d01ce004a00fc0030002250c22580e7022605fc5538c3d0a8a23a441988e7116a2ac460f81a316fa07d400f8243029e207402c8d070df20df41c8840900c6020c0f1870d07aa139423584ab11560f9448c80fd0b1200f40d4401f8002000c22585451286039c089817f154e30f447388b51562307c0d18bad03ea169c04e82ff037a0c140bb83e103aa0d5c1a984830956004448e87750bfa11d445280138e0624543288515095a152c2a080df0a3e232c5888a51070e06cc71c40018006004c114895500021f6c418401386de0ddc001801f0de2004c24a814b055a0aac000805508160a0418d401f86de0ddc00f4049928a1f7c26a80be804f07f40b6401f8026007c1bd805a803f0dec00981c70006004c0fe81f50002019c3f187df00ea047c3c783eb128a1f6c27c844b003e0f842008d4d080e122c18a824b19fe04840ea817316ba00445f684250bee1c8c395892510ae22042f086050412060408180270c36012441a8c29176a225a024cb970d2a2e4c54784cd0daa08642b78b4704b9009e3f187df0f1e25145db889b106a2bfc5848b97187a307c06084aa803f07f40fa830480270dbc009804906ee000c378814b092a0aac116822b003e0ab400087db021a04bc0bb8331041a014405383d907fe009c54681d9032101261bb800300261bc424a814b055a0aac00087db00aa102c2d18331062a0f6402e81df0481004e1bd836f0025005e00b82ba8067081c0788b5f033200ca009c049002610d41bb810d03ea07040f1808702ed004e1bb80030026012405186270f1e038c00087e30fbe0ff44a287db021a07d40498b1515f22e5c25880cf148a29d458f84ab08d611bc23a8a25072220ec683889d06662c141ad87d109fe15742a086750176000c05e8d72819f000c258878f00021f8c4a28ba10f7e13fc5b7889b17721324419894f0d521ea44368d051a4d024e00181f50092043400980a30c4e038c1fe894500021f6c0498a45163e12ac23580c10d5211844bf832b01a22fb2060c78f0fbe25140548b050fa202fc26a84b1185213fc33b868309922a3a05fc00308de2c4c61c88390ca623a205ec6771195024e0fa8049021a004c05186270f1e038c00087e30fbe0ff44a28c5b17421efc3dc862311362e4c05681310a42078c0bb8333017a12ac0498a43042602c410f8bad0d4e0cac1388d63177206045b281f6817b000c05180010fb611ac1ad80a90d5202ee4bf80d1065502a64a28bb90a462d62049c4ab1482336c1478295036e1b542b3871b09fd01261bd804880bf053c2c283d500be074419883a70a661de410185b709ca0cea026c0ef020901261b78013009a0ddc00186ed04c200043ed814f0b0a146c10d84c70092341c030846b0126112c0b740938c4e1e3c1fe89450956290c5228bad17421414031820301b2131427c87a880c320441ea83a703c6080a026c37700021fa40fa8061009a027417d404d80c200043f487db009a1ea400181f5086a07040f18d0703aa04240bd82fe809b000c00986270f1e01844a783fd128a00043f481f50fb61ea44b68d0702420754008808f021205ec67f8301060e103c1db83d103221afc56785bb009a024c2558a41148a336c3df825510762dba049c4b10c4e0ff423780930cfa02a405d81851076227457f8b0916fa068c12c8215023102ee28880bd0b620854290898f09922e8427f40a98cfa037c12781190bb2272a049c46f0c4e0ff404980bd000a037c10a85210182051a049c83b113a2bfc5848b7d034601ba026c6270f1e0ff44a287e30fbe1fa442884d5146a2804169804d0cfa2a3c0db8a4908de30e40a8818501be08542908e3a809b189c1fe8093040212ac06f8a47009a2e4a049c46f187205440c2810280c3000c00983fd128a00043f487e309f2112c049825b00e2018441a8c29176e2c9458f86130c3e27a460f87bf0956225c23a859d10da0614579825d0432265a030c093013a112c27c83fd128a1fa43f187df10a213545198a55162627dc0308c390956290c5208b7d175a30f466d869311ce02a408b81ac81530364077812d096a04842a0856104a9018622584f907fa0e4441c818500c223a40ea8b2500220ae41cf4093889613e41fe89450f1e189c5db88351072214426a8c39046e080406f815680270dec009800101761fa409d87db06ee002600181f5011a078c0ba8009063d009610c867d02522cfc12f401386f6004c0128377012501ce0f18304804b004c00087e901f1004e1bd802506de0ddc00186ed04c200043ed814f0b0a086c4a9801300b2080c04181e3179a14b4297842a804b0dec1bb800300021fa400980cf0d7e2b3c2dd802500d201cc22589410fc61f7c27c882503da)))) (q (q (ReplayFast.packedGroup 6 0x1a1c6678464801b000c000800702961254073815d03ea07444a4870d0e2e1d1c17e8305154e2aac3a48415199e0b6c0f18b7d175a30f454085a706da102c0e0854308ae239c4748a9d0efe01545198aaf15d202cc61d8e32800f001c1b8800d00c2087404880030002005c36586c5000e0034030821d164e11242a28041128e33845c08aa708de11d461e8c948067087404e808909b21264101401780060004003800d00c2087459384490a8a2854020894707fa039c389804b154e2ac4235846f08ea11e41bc8a13187a068c2d18c2911d20c1c41c8837187228944fd8033002e0ca2030c00700ce0d8c03040678002000c020894712f62ac460f81a3154e30f45d683fd000e039c2a2844911e623a42418b81107220dc23a8387144a2c440198a0f018500ce000804107fa001c07380f300650186001800d101a010400387a912da0a6202dc21d17cd01060208363000d0166000800312ca03aa020c04106e2001a020c003000200344b2880d000e039c1e28a990afa20c438b8545089223cc10e8225154e2aac55488b5175a30f43e888e9106601043dc80590d5a178409e885718c62e2c2da870280b3000400384490a8a039c4798717154e2eb461e8aab15021f443dc80590c4623a45588c1f03462d7c577805b0a7612bc2588b971082132c1c9839d0ade12ac14381f680b700042a284ff0a8213242658a95107a2e5a02cc0010a8a147c1a48ad9117a15b42a080e1099211a2020c0010006001c00684490a8a039c38b8aa7187a23a455587d115022ac460f84df175a2aa4479874b00aa1e543af87610ec6010409e85750ada04dc28e86ad08d203c45af8501152a088c58a883f1872232c255841d03d60a4a02ac0010a8a147c56c856d09da1502021c1870b6100765858ae8801b0ddc003c007003a26e2003c001001a250c1fc801d0086011c11a8ab1183e120c0038055044a05c202ac001046a2aa43df8aab0fa22ac40d180e700f61e4c1f481fb1ac6188c1fa8c8e800f00041fc8943046a2ac460f848303462a9c5be854501ce112c5c0806f147e11d40b08007144a06dc02d40438006000400e800d07f2250c2a280e70596344c0928225009e072c367807b154e2ac4555812716fa2eb40d18c1f0fa20fa40fd81f9090628940db81b30166081c02d8c510a0e1e0c34e851f0a8100761bd800c8027000455487bf0a86039c1fb839b020d0036006801300370dbc4dc40138006000400680130226006c4dc85a7029e20743d48d06803702740b781148027000400181f5129604042018a2f0812115c24588d1062a23e45f6881910fa0162006c043021a004c006836f0036089404e812d0242007404482f4803b000423c893b0a8a1b3c0ad8b8115622aac21d844509be2a046808aa307561fbc0da8c33070e1c144cd8b110006000449d815b154e30f45d68545019a2a3c40b8a0f043e150400e80f48037004c1b7800d00aa0874000801306de003402a854508f22e0421a83fd008604343dd8df70eba006c1c2812d05ea050c16082ff17da0f345b083228037000400185451b1e2aa43df8ab103462a9c5d6893b01ce018c0f181fb015a259c00d812a80ab0004001893b07fa039c2a28d8f15521efc5dc8aab15022ac426f84791702111421d81390d9e1fbc68083ab036a23ec2888af30e7e35b43fa81ba8087004c00680010a8a112c23c8b808027004c086800d008602dc089822500aa018c0f180ad00020ff449d815b1562068c07381fb01562aac3e88ccb183e120c5538c3d175a151437581e10036134a02ac1f517ee0312028c1e302ea1012021c0030002004c08681f5001a24ec2a280e71046010c02a805100c2090c0a7878f1a0e1ff422d885703822fb402e81e3069a0bfa030c00100260034021805500a204340fa85a7013a0bfc1828ccf16ba2a34207874703820e94707806c80ab000c000810d03ea20742d3809d05fe333c1a882ae80870004009810d001a1514021806700aa053c030820308d6059c5c04067821a07d404e80870259015600083fd1276151407387191562307c2418aa90f7e2aac3e884df03462a9c5d6878f0a4606e431180a90f722ee43fe8d6309aa1f8c3e981dd0165010e0008003001a24ec2a280e70e322aac3fd83fd00261f6c40e8827037201c2009c001000607d4006893b0a8a039c22583fd022605fc5c08aa715622aac235846f08ea2df45d68c3d03462a043fd806f185230e42888a2514362c5c0c6882311e622d4009891d0eea215c35f835f0f1e0ecc6678b5d0bed004e001800101ce1f6c40e8acb0082209c0d68ced0efa013434e813700860672006c00100061514073801300aa250c23c836f1a26259409283c5044a072c09c8aa715622aac5d68c3d09be307c54087d115460eac0068d010fde06d46fb86ad0eba21bc058806708762f6c382873f13b62e4c11380b90c45019e00089430a8a23a46c984aa80bb000c0008545123a064445a866b11e6235421a842e80ab004c02a800101ce250c225847902fe2a9c5588b7d09be307c1b784ab043a0f141f783e50272003423f8a251a02016e02680ae80ab004c1b78134802707d4009810d007a01e4182831703c50146001810d03ea0cfc66f850f07b633fa00fc01f007b04340fa8403145e2a345cd401f821a07d403c835105f9004e00181130026) (ReplayFast.packedGroup 6 0x6c0118435001a00241fe80e7021a00e403181e303f608ac63d403980060acc086817705120b0404f882f105637dc0d381a505fe1ddc122402b8002000c019801b004600244a380e70c2e08d438c89b9129a1ea433a850b076e00aa019c36f0019006e011800d088e112c00d4023801a001c0118033006b0dbc04540338002000c2a18007004605340068009128e039c5c0871908d611b42398aa7154a2eb41b1836f06860d0410e8107144a00cc0ac809d022100ce0008003000e087450a82eb0a36053437f8bcb098e150c2628003000e053437f80d901be013409681571306078c0d880d2804700341b180228057000c003838f08be1a12011c001001200341b78947000e008c4dc80a50a8a08d45c08aa7155611b42398c3d15020d0c1a2801f9952007a011c00300020024006836f128e001c073854317021c642368473154e2eb461e8343068a008c112809d164e04cc06c812d05120b043128035007200ac2e684ad0c9a15042f08d48804700044a380e70a861c645558a811562068c5538b7d17020ff40038d1500460614642812300d2037c11189c313b2173c2d782de804700042a180070a22289401186c10d8e010a011c5750ae6133408d401f800230a405980130d820c72009c5750fde331a006c003000e12540a5800d0026111c2248377101a1ea404a83308027000c006800702961254009881d178a168c1988b5d06ee08741e983b50f6a035429980330b6e1392009c003000e052c24a8013101a2f141988ccf003e09ec0be835c803f000c0008013001a001c004894707fa039c2a180f317021c645538ab115522df45d681a30f7e008c076867904be0d2420b823307820f0c5c187fd11321d2c00f8cd506ca1b1c511401f8002150c27d878113ba0552009c377001b00040018007029612540e88013003e003401e85a70dfe207400b833108962d746d2403d800e0aca006c003000200240098007003e1e3c24a800d0dfe20746ba80170a861ff442b819110461ea200fc003092a052c4068d41022601445fb400d8002001c0a5800d0b4e04ba009c003000e12540a581d103ea002404e830505fe104c1e682db16ba103c3a383a1074a0b240e0800e801b0004001894701ce150c38c8aa90f7e2aac3e88aa716fa2e04003814b07fa1e3c2d387b90ffa004c1e18233082e097c06c804d025a2be40318dfe80130024006836f0081003600483630002000c004800701ce00f435f86c10d8e00344b28171137208942a289430e322a9c5588b7d187a068c60f801f086a112c086804502ee0b5c5e38145145e34bc402822d00ae064200fc0030002259400489b91286013c2a286bf000e007c2018a2f00aa2a34246822d021a09d424b826a803f00044dc8545003d0156004800707c228bc255841108e61444021c043169100f600080030012001c073800d12ca05c411289b90a8a250c3888ab1034600f421a844b021a01145e381771a5e051414488050582355466f804b90de0172022c001000e039c03181e3011e08ac13782750302175c380849703f6192c636403d8002000c0738009001a26e42a28711154e30f44a1896502e2001c01e810d008a0514144817505822f1c40282ff1aaa34bc174874500b90116000810d1372151400f8177080628bc0f182f9151a38f201ec0010006039c2a18711154e30f4006896502e20894004804f003e000407385430e222aac5408ab1183e068c00483e1145e12ac68a8411068611cc1a280b30ae615d42908d56803f000c4b28171044a06bc1cb82fd01060ba46138058801b0dbc004c007007a00040018007001a1afc00b854301ce1b0436380090afa03cc2238719154e2df45d68c3d0cf22a3c577816306ee2a6200bc00302961254155822b045a0832004c0070296005c00f8009025d005e001800100aa001c24a814b03a2104c0ae8949002e07d400686c70d82039c2a18719154e2ac45558c3d0346307c54087d10956011404e830505fe0b1c5178b5d1a820a7418a874711d227443aa842300950116000800701ce169c096806303f20dcc1e08bfb0a12133402287b9033a2aba02ac0030002001c24a814b03a205744a4801703ea003436386c101ce0f841f783e500aa1c3417e83050e8e333c0f1809d0e922a3422b80ad0816150c49f88f3153a2a9c5be8c3d11d2043c45f841d1c5a378412e400d800e003401ec03d00b70ddc020c00300b500f6001881d0296125403b81d11aea0144163400d80060004003814b092a003421a8017088e112403280611531005e21a81f500aa28bc01e8413062a2fba006c0410002000c00b800702961254073815d03ea07444a4871708262a9c5588c3d0346307c255800d0b4e027418282ff058e28bc01e82db16ba350414e83150a861d1c47489d10eaa108c02585e109ce0a8c28a863b1acd012e000809d05fe2d743a38749060a28bc20880070296039c02583c103ee06040c38c3b00722ba40368b7101ae1944298404b8002000c00380e7090e073c51d89c10b9d0036001800101ce001c0ae89490e2e2ac40d184950296104c097812d00c6078c0fc81fb062e0f040c2835905ee003200bc0030002001c1f0804b086a015400b844708921154030c5a7006d01560fa81c100e5012e1f283ef07c20034020c377002f000c003814b092a20342d183310f5a)) (q (ReplayFast.packedGroup 6 0xac00781fd081a006460d8cdd0036333c2fc400f80160d8c00583710002001c001802b001e08940098947001603cc2238543164e00240ad86cf004a2a9c5588b7d175a30f426f826301ba045c1a488f50f86078439b8021119604dc6a88b10801f002c1b883630002002c07984470a86004c4a38ce1154e2df412f8ab1183e30f40078417083a12ac3e1801c801f00040018543001603cc009894719c22a9c5d68349088e2df4131825f15521efc5558a811562307c310802b001e0e041f8818f073a12ac44e87890f0200b451a8b97147a2b5424387f905060622007c0010006001c015880d0a86002c22380f30026251c6708aa716fa097c1098bad0692098c55487bf1562307c310801f095611ac00a814b040a2f1411985a305560f0c0638d671136003c2dd802d002226dc0cb40158002001c00989470a8633845588c1f0016111c25580f3154e2eb41a48b7d04c62aa43df8475187223ec0168af301b6011400a8d44803f0004001800b01e6150c5d68349187a004c4a383e70a222c5c00e87c30252232a00ec3e1005603a4005401380160d8c005802b00260dc400cc007081a000c0038495101a052c2d181fd040a2f14182802f1731004e00583630006004c005802b06e22a62009c0010006002c07984470a86250c0ad8025154e2df45d68c3d04c6045c47a83490f8623a40f085c717aa232c00e88408017000401587590056002c009801f06ce001c086801303fa00642e18038803f00ac4dc80070002002c015809900ea251c6708aab15022ac460f8aa7187a004c225802309560d0c1a2846d08e6007a011c001000e01d40098099128e33841b3844b154e2df41f0801901b20e9c13181cd00fd006600381fd05ad004e0038003101a12540a585a3062e0c541408019006222c4187400b800e01d4015803d021a002c1b381fd014208944dc8007000218844a380231562137c3678aa304260eac09c8aa90f7e2aac3e88a81006610d421d844504de09d4020819f17721acc009865101660f1c0e18d43113100ce0038001128e008c5588c1f06ce07f426f86cf075606c4551847902722aac3e88a81154e30f461484ab00260f840208195041e1074110864911ca17846a1400b805626e40018001000e01d4015803d00860fec08682d9044a18844a3802315521efc3c9889b10ae2aac3e88dfd101a2a9c5d686cf006610d40c5800b006a018c1408507015a12cc117400b800e0004001804700160e6403581ff1721011600080030c422aa43df8aab0fa2251c6ff4043800e07f40464033800e00040018075005600f408682d9044a1884406894700462aa43df8aab0fa22a045588c1f154e30f43678033006a004404683fb0f2637f41fa806b0906226c44e8475187207141dc8ad90ece1fe201ec02b007a26e2020c001000e18843f783f107ce02cc51289c5005a004c258850709fe00fc26481c880271fbc6c48012805b1e24016403d800e00043678075128e008c55884df007a11e42ab8aab150204e43f7847f183e1a6c5538c3d089630a425583f107ce02cc506869d06221fd41a5876b0ae900f601589b9000e000c000802b101a01d44a380231562307c2258033007a011c51f80010896251c0118ab1183e0fec255847509062a9c61e8c2915521efc55587d1175a2df431087931bfa0fd46b1889b144a013433d845310be2a3a01ec1f5175100ce000800700ea251c0fe828107f6050418b8d0b095500ae1bb8007000200ac2a185450cea00cc04d8461021a09e40cd836f006b07540bb402b86ee00ac019837b06de001c04d81f505f500ae003802b021a00cc04d836f06f605dc0fa833301ed00ae01580348063000c00384950296064c1878031055900d6019837b06de001c001809b092a052c05a402b8002112c015894900462a9c5558c3d0ff623a401e8827111e00d201ec001005625242258023154e30f4474883918522ac460f8b7d10461f8c3ef80490e7e12ac1f3841f0a2100d6000802b1292112c0118aa7187a23a441c8c290d262aa43df8ab1183e2eb4019877d1122221c255848308ea30e42298a1f14a603bc28f8096801b001c006807d05020e0c5eb84011a9a117c6b4400d800e067c006403386de00041bb85a706f6044a015c00718f900a606c827b00761ab2011cde30001006e003816919ba09ea006c0070006066c6b382891499002600381fd029605e2003c00906e200241b3800100060034086801b128e001c00480e7092a052c0e88023025e05dc1bd8267101a0cc4029800f005226e44178df70eee0172011c003000e125408680070012052c0bb833b010a0c5c1158148801b008c2258447001a26e2011c0030002001c011814d0a86003437f821d17962854015800917020dc41b3846b00bd00ae0118009001a0dc410e8134804700241b8800d05de0004001800d0a86039c00d89470e322aa43df8aab0fa22ac450481a300120fe40038b8106ce11ac0a5880d0b460cc418b82cf00461e4c03d81611a2a0bcc66583f303420af44ff83c115f6042a011c22506760cd4096401b8002006c4a1800d13a6002200dc00906ce00340008003000e12540a5880d0b46259400480e706e2274c0e88df7066a0cbc025400d86f60026003800d0046002401a800308960dbc10e8b26801300341b1800100562ac40d18033000e) (q (ReplayFast.packedGroup 5 0x2c22380f304be2df45538371007e00a40044003806e00ec01c8031009e00b2000c02f00020ddc1bd803b003a00840fa8003006a0c12000c02f001601140038001007e009c00e802b025a001c01d800c800f009c00e8179000e0102000caa7187a2df4022802f004e00ec00e800b088e03cc21e83710092098c0108023003e1f0c0f08001001b01340a9811d0192031c00680250b45000655487bf154e30f45d68001098a011c3d0801480a3009c00f402f86c60dbc0224007805e09ea002c007000a032a027c00507a90136002815e800323d400040038006341a025c00506f9012633d8000808f001c57a4045800e00141854043800a0bd2020c00705b100fe6708000807b00140018a148077000c002881c8073000c00286fe806f000c24a4035800e101a019c005029900be0038080805b001c140402b800e026a014c0050485009e002821c804b000c4544023800a080a010c00703f9007e0018b26803b00140a7401b800e066a00cc5450001005e2a180008027251c000401192860002007c94900010036002858480170014003805b00e90016005836300560014112800f001a00da002c005001b0dc4005400580160d8c003800300560044007800b101a001421a8449129a1ea400b896d0bfa23bc07f400580060004003800f0056203400c80110c42251c009800d0e1e2aa43df8aab15022a9c61e800b000a17842648017003600542088d4d004e039200dc0010022251c28f8ad90ad900660018007092a08145e2827a802f001c001802b101a07f4008800f001625343d486af12da03fc22f845903a6333c20081691a062f5c1ee826c802b000400185af0c42251c47488e71072232c5888b13070e00b41f38bc2800b000400380110c42251c009800d0e1e2ac426f8aa7175a07f40078015040a0dfc0b48121000a10442378d4d052e06c45eb4015801e00a2006c001000e000c015880d0022003c00586750a8a00344a687a912da03fc22f8459199e23641848d030f660dd43b2866d01a10016000800300260044310894700161c3c0028aa715562aa42d6851d175a30f454087bf0ade15042b984c5099a132c27684ef09622d7c5778af9172e2d5456c8843003a0e0402240138002003c35f86cf002d00160038001002218844a3870f15521efc55587d115022ac426f8aa7187a003c009803b099a09ec2b78575040a147c0df8d49003a001438d875f0ece226a002c001099a00140088621001e140427f803f005a0a444ec82268027000400380110c42251c3878ab109be2a9c5d6800f00161ab406c80e101e2081465e8223169a37a4148401180160d8c0058371000e) (ReplayFast.packedGroup 2 0x200841bd800680030014001800100160d8c004810d08c2010c00d82788017001c1bb8005021a012a004c363000a04340bb400780a2000600c8000800b005c00040038cea00060008013001e00f4013801117790006000802f0006001c1bb8004800f00040178003006600e401b82ab0426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700452 : (runProg 6 (evenMask 217) (s700452,get4 s700452 0) p700452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  intro h16 h24 h32 h40 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u25 := Z1254
  have u89 := Z1255
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z599,Z3500,Z599,Z599⟩,Z1428,(R u105 Z2210 105)⟩,⟨⟨Z172,(R Z3049 u121 121),Z172,Z172⟩,⟨Z737,Z3684,Z737,Z737⟩,Z1568,Z2339⟩,⟨⟨Z276,Z3226,Z276,Z276⟩,⟨(R Z1039 u116 116),Z3860,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z1840 u40 40),Z2429⟩,⟨⟨Z459,Z3333,Z459,Z459⟩,(R u25 Z1256 25),Z2025,Z2636⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2839,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z634,Z3557,Z634,Z634⟩,(R u89 Z1474 89),Z2240⟩,⟨⟨Z188,Z3082,Z188,Z188⟩,⟨Z766,Z3739,Z766,Z766⟩,(R u32 Z1607 32),Z2366⟩,⟨⟨Z300,Z3261,Z300,Z300⟩,⟨(R Z1093 u81 81),Z3877,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1875,Z2467⟩,⟨⟨Z499,Z3378,Z499,Z499⟩,(R u89 Z1315 89),Z2074,(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2970 u57 57),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z669 u73 73),Z3614,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u32 Z1511 32),Z2266⟩,⟨⟨Z218,Z3115,Z218,Z218⟩,⟨Z921,Z3782,Z921,Z921⟩,(R Z1759 u97 97),Z2384⟩,⟨⟨Z329,(R u32 Z3279 32),Z329,Z329⟩,⟨(R u24 Z1153 24),Z3903,(R u24 Z1153 24),(R u24 Z1153 24)⟩,(R (R Z1945 u40 40) u54 54),(R u113 Z2506 113)⟩,⟨⟨Z530,Z3425,Z530,Z530⟩,(R u25 Z1353 25),(R u41 Z2124 41),(R u118 Z2771 118)⟩⟩,⟨⟨⟨Z139,Z3008,Z139,Z139⟩,⟨Z696,Z3652,Z696,Z696⟩,Z1546,(R u105 Z2303 105)⟩,⟨⟨Z257,(R Z3179 u54 54),Z257,Z257⟩,⟨Z972,Z3829,Z972,Z972⟩,Z1810,Z2410⟩,⟨⟨Z348,(R Z3313 u96 96),Z348,Z348⟩,(R Z1199 u88 88),Z1991,(R u49 Z2577 49)⟩,⟨⟨(R Z564 u73 73),Z3452,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1394,Z2170,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z613 u80 80),Z3515,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1435,Z2228⟩,⟨⟨Z176,Z3056,Z176,Z176⟩,⟨Z742,Z3699,Z742,Z742⟩,Z1593,Z2343⟩,⟨⟨Z285,Z3232,Z285,Z285⟩,⟨Z1044,Z3864,Z1044,Z1044⟩,Z1848,Z2433⟩,⟨⟨Z474,Z3339,Z474,Z474⟩,(R u89 Z1272 89),Z2029,Z2642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u118 Z2868 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z644 u9 9),Z3570,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1485 89),Z2254⟩,⟨⟨Z192,(R Z3099 u116 116),Z192,Z192⟩,⟨(R Z773 u80 80),Z3760,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u32 (R u24 Z1624 24) 32),Z2371⟩,⟨⟨Z307,Z3265,Z307,Z307⟩,⟨(R Z1120 u54 54),Z3881,(R Z1120 u54 54),(R Z1120 u54 54)⟩,(R Z1897 u33 33),Z2475⟩,⟨⟨Z504,Z3393,Z504,Z504⟩,(R u89 Z1319 89),Z2078,(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2985,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z677,Z3618,Z677,Z677⟩,(R u32 Z1515 32),Z2270⟩,⟨⟨(R u65 Z227 65),(R Z3130 u57 57),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z928,Z3794,Z928,Z928⟩,Z1770,Z2388⟩,⟨⟨Z333,(R u32 Z3284 32),Z333,Z333⟩,⟨Z1166,Z3910,Z1166,Z1166⟩,(R Z1949 u54 54),Z2522⟩,⟨⟨(R Z536 u9 9),Z3433,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1366,Z2143,(R u118 Z2775 118)⟩⟩,⟨⟨⟨Z150,Z3018,Z150,Z150⟩,⟨Z706,Z3660,Z706,Z706⟩,(R Z1552 u96 96),(R u105 Z2313 105)⟩,⟨⟨Z262,(R Z3184 u54 54),Z262,Z262⟩,⟨(R Z988 u81 81),Z3842,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1818,Z2414⟩,⟨⟨(R u24 Z356 24),Z3318,(R u24 Z356 24),(R u24 Z356 24)⟩,(R u24 Z1207 24),Z1996,(R u49 Z2589 49)⟩,⟨⟨Z569,Z3458,Z569,Z569⟩,Z1402,(R u41 Z2183 41),Z2797⟩⟩⟩,⟨⟨⟨⟨Z35,Z2827,Z35,Z35⟩,⟨(R Z617 u80 80),Z3525,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1447,Z2232⟩,⟨⟨Z180,Z3067,Z180,Z180⟩,⟨(R Z746 u16 16),Z3706,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1597,Z2347⟩,⟨⟨Z289,Z3236,Z289,Z289⟩,⟨(R Z1067 u17 17),Z3869,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1866,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨(R Z480 u9 9),Z3343,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1288,Z2064,Z2646⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2891 u88 88) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z652,Z3582,Z652,Z652⟩,(R u89 Z1492 89),Z2258⟩,⟨⟨(R u1 Z199 1),(R Z3103 u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z883,Z3764,Z883,Z883⟩,Z1724,Z2375⟩,⟨⟨Z315,(R u32 Z3271 32),Z315,Z315⟩,⟨Z1129,Z3885,Z1129,Z1129⟩,(R Z1918 u97 97),(R Z2484 u80 80)⟩,⟨⟨Z512,Z3412,Z512,Z512⟩,(R u89 Z1323 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2995 u121 121),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z681,Z3635,Z681,Z681⟩,Z1520,Z2276⟩,⟨⟨(R u65 Z237 65),Z3135,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z957 u17 17),Z3808,(R Z957 u17 17),(R Z957 u17 17)⟩,(R Z1789 u33 33),Z2392⟩,⟨⟨Z340,Z3295,Z340,Z340⟩,⟨Z1187,Z3916,Z1187,Z1187⟩,Z1961,(R Z2548 u54 54)⟩,⟨⟨Z545,Z3439,Z545,Z545⟩,(R u89 Z1371 89),(R u105 Z2147 105),(R u118 Z2780 118)⟩⟩,⟨⟨⟨Z155,Z3031,Z155,Z155⟩,⟨(R Z719 u80 80),Z3671,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u32 Z1557 32),(R u105 Z2321 105)⟩,⟨⟨Z266,Z3194,Z266,Z266⟩,⟨(R u24 Z1008 24),Z3849,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z1826,Z2418⟩,⟨⟨Z380,Z3322,Z380,Z380⟩,(R u32 (R u24 Z1212 24) 32),(R Z2000 u40 40),(R u113 Z2613 113)⟩,⟨⟨Z581,Z3464,Z581,Z581⟩,(R u32 Z1407 32),Z2195,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z622,Z3546,Z622,Z622⟩,(R u25 Z1460 25),Z2236⟩,⟨⟨Z184,Z3075,Z184,Z184⟩,⟨Z761,Z3724,Z761,Z761⟩,(R Z1601 u96 96),Z2359⟩,⟨⟨Z295,Z3256,Z295,Z295⟩,⟨Z1072,Z3873,Z1072,Z1072⟩,(R Z1870 u116 116),(R (R Z2461 u16 16) u40 40)⟩,⟨⟨(R Z484 u9 9),Z3366,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u25 Z1294 25),Z2070,Z2652⟩⟩,⟨⟨⟨Z87,Z2959,Z87,Z87⟩,⟨Z659,Z3608,Z659,Z659⟩,(R u32 Z1503 32),Z2262⟩,⟨⟨(R u1 Z207 1),Z3108,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z906 u17 17),Z3773,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1751,Z2379⟩,⟨⟨Z320,Z3275,Z320,Z320⟩,⟨(R u118 Z1139 118),Z3897,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1929,(R u49 Z2490 49)⟩,⟨⟨Z520,Z3418,Z520,Z520⟩,(R u25 Z1342 25),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R u118 Z2763 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3004,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z692 u16 16),Z3644,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1536,(R u41 Z2293 41)⟩,⟨⟨Z247,Z3158,Z247,Z247⟩,⟨Z967,Z3823,Z967,Z967⟩,Z1798,Z2399⟩,⟨⟨Z344,Z3302,Z344,Z344⟩,(R Z1195 u88 88),Z1977,(R u113 Z2557 113)⟩,⟨⟨Z555,Z3446,Z555,Z555⟩,(R u89 Z1381 89),(R u105 Z2151 105),(R u118 Z2786 118)⟩⟩,⟨⟨⟨Z160,Z3035,Z160,Z160⟩,⟨(R Z723 u80 80),Z3679,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u32 Z1561 32),Z2332⟩,⟨⟨Z270,Z3207,Z270,Z270⟩,⟨Z1029,Z3856,Z1029,Z1029⟩,Z1833,Z2425⟩,⟨⟨(R Z402 u88 88),Z3326,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u32 (R u24 Z1218 24) 32),Z2006,(R u113 Z2617 113)⟩,⟨⟨(R Z590 u16 16),Z3491,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u32 Z1411 32),(R u105 Z2200 105),Z2809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2817,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z600,Z3503,Z600,Z600⟩,Z1429,(R u105 Z2211 105)⟩,⟨⟨Z173,(R Z3051 u121 121),Z173,Z173⟩,⟨Z738,Z3686,Z738,Z738⟩,Z1572,Z2340⟩,⟨⟨Z277,Z3227,Z277,Z277⟩,⟨(R (R Z1040 u88 88) u116 116),Z3861,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R Z1841 u40 40),Z2430⟩,⟨⟨Z470,Z3334,Z470,Z470⟩,(R u25 Z1257 25),Z2026,Z2638⟩⟩,⟨⟨⟨Z61,Z2840,Z61,Z61⟩,⟨(R Z639 u9 9),Z3559,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u89 Z1479 89),Z2241⟩,⟨⟨Z189,Z3085,Z189,Z189⟩,⟨Z769,Z3756,Z769,Z769⟩,(R u32 (R u24 Z1608 24) 32),Z2367⟩,⟨⟨Z302,Z3262,Z302,Z302⟩,⟨(R Z1094 u81 81),Z3878,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1879,Z2469⟩,⟨⟨Z501,Z3385,Z501,Z501⟩,(R u89 Z1316 89),Z2075,(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2971 u57 57),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z670 u73 73),Z3615,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u32 Z1512 32),Z2267⟩,⟨⟨(R u65 Z221 65),Z3119,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z922,Z3784,Z922,Z922⟩,(R Z1761 u97 97),Z2385⟩,⟨⟨Z330,(R u32 Z3280 32),Z330,Z330⟩,⟨(R u24 Z1156 24),Z3907,(R u24 Z1156 24),(R u24 Z1156 24)⟩,(R Z1946 u40 40),(R u113 Z2507 113)⟩,⟨⟨Z531,Z3427,Z531,Z531⟩,(R u25 Z1354 25),(R u41 Z2125 41),(R u118 Z2772 118)⟩⟩,⟨⟨⟨Z141,Z3009,Z141,Z141⟩,⟨(R Z697 u16 16),Z3653,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1548 u96 96),(R u105 Z2307 105)⟩,⟨⟨Z258,(R Z3180 u54 54),Z258,Z258⟩,⟨Z980,Z3830,Z980,Z980⟩,(R Z1813 u97 97),Z2411⟩,⟨⟨Z349,(R Z3314 u96 96),Z349,Z349⟩,(R u32 (R u24 Z1203 24) 32),Z1992,(R u49 Z2578 49)⟩,⟨⟨Z565,Z3454,Z565,Z565⟩,(R u32 Z1399 32),(R u41 Z2171 41),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z614 u80 80),Z3521,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1436,Z2229⟩,⟨⟨Z177,Z3061,Z177,Z177⟩,⟨Z743,Z3701,Z743,Z743⟩,Z1594,Z2344⟩,⟨⟨Z286,Z3233,Z286,Z286⟩,⟨Z1050,Z3865,Z1050,Z1050⟩,Z1853,Z2434⟩,⟨⟨Z475,Z3340,Z475,Z475⟩,(R u89 Z1273 89),Z2060,Z2643⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u118 Z2869 118),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z646,Z3572,Z646,Z646⟩,(R u89 Z1486 89),Z2255⟩,⟨⟨Z193,(R Z3100 u116 116),Z193,Z193⟩,⟨(R Z774 u80 80),Z3761,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u32 (R Z1629 u16 16) 32),Z2372⟩,⟨⟨Z308,Z3266,Z308,Z308⟩,⟨Z1126,Z3882,Z1126,Z1126⟩,Z1911,Z2478⟩,⟨⟨(R Z508 u73 73),Z3394,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u89 Z1320 89),(R u41 Z2085 41),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2987,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z678,Z3619,Z678,Z678⟩,(R u32 Z1516 32),Z2271⟩,⟨⟨(R u65 Z231 65),(R Z3131 u57 57),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z933 u81 81),Z3801,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1771,Z2389⟩,⟨⟨Z334,Z3291,Z334,Z334⟩,⟨Z1174,Z3911,Z1174,Z1174⟩,(R (R Z1950 u40 40) u54 54),(R u49 Z2524 49)⟩,⟨⟨(R Z538 u9 9),Z3434,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1368 89),(R u105 Z2144 105),(R u118 Z2776 118)⟩⟩,⟨⟨⟨Z151,(R Z3023 u57 57),Z151,Z151⟩,⟨Z707,Z3665,Z707,Z707⟩,Z1553,(R u105 Z2314 105)⟩,⟨⟨Z263,(R u118 Z3189 118),Z263,Z263⟩,⟨Z989,Z3845,Z989,Z989⟩,Z1820,Z2415⟩,⟨⟨(R u24 Z359 24),Z3319,(R u24 Z359 24),(R u24 Z359 24)⟩,(R u24 Z1208 24),Z1997,(R u49 Z2591 49)⟩,⟨⟨Z573,Z3460,Z573,Z573⟩,Z1404,(R u41 Z2184 41),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z618,Z3528,Z618,Z618⟩,(R u25 Z1453 25),Z2233⟩,⟨⟨Z181,Z3068,Z181,Z181⟩,⟨(R Z747 u16 16),Z3708,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1598,Z2348⟩,⟨⟨Z290,Z3244,Z290,Z290⟩,⟨(R Z1068 u17 17),Z3870,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1867 u116 116),(R Z2458 u16 16)⟩,⟨⟨(R Z481 u9 9),Z3345,(R Z481 u9 9),(R Z481 u9 9)⟩,(R u25 Z1289 25),Z2065,Z2648⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2946,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z653,Z3589,Z653,Z653⟩,Z1497,Z2259⟩,⟨⟨(R u1 Z200 1),(R Z3104 u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z898,Z3765,Z898,Z898⟩,Z1725,Z2376⟩,⟨⟨Z316,Z3272,Z316,Z316⟩,⟨(R u118 Z1130 118),Z3886,(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R Z1922 u97 97),(R Z2485 u80 80)⟩,⟨⟨Z517,Z3413,Z517,Z517⟩,(R u89 Z1324 89),(R u105 Z2101 105),(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2996 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z688,Z3637,Z688,Z688⟩,Z1525,(R u41 Z2282 41)⟩,⟨⟨(R u65 Z238 65),Z3147,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z958 u17 17),Z3818,(R Z958 u17 17),(R Z958 u17 17)⟩,(R Z1791 u33 33),Z2396⟩,⟨⟨Z341,Z3296,Z341,Z341⟩,Z1191,(R u118 Z1964 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨⟨Z546,Z3441,Z546,Z546⟩,(R u89 Z1378 89),(R u105 Z2148 105),(R u118 Z2781 118)⟩⟩,⟨⟨⟨Z156,Z3032,Z156,Z156⟩,⟨(R Z720 u80 80),Z3672,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u32 Z1558 32),Z2326⟩,⟨⟨Z267,Z3200,Z267,Z267⟩,⟨Z1013,Z3852,Z1013,Z1013⟩,Z1827,Z2422⟩,⟨⟨Z383,Z3323,Z383,Z383⟩,(R u24 Z1214 24),(R Z2001 u40 40),(R u113 Z2614 113)⟩,⟨⟨(R Z586 u16 16),Z3465,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1408,(R u105 Z2197 105),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z627,Z3548,Z627,Z627⟩,(R u25 Z1464 25),Z2237⟩,⟨⟨Z185,Z3077,Z185,Z185⟩,⟨Z763,Z3733,Z763,Z763⟩,(R Z1602 u96 96),Z2363⟩,⟨⟨Z297,Z3258,Z297,Z297⟩,⟨Z1076,Z3874,Z1076,Z1076⟩,Z1871,Z2463⟩,⟨⟨Z496,Z3372,Z496,Z496⟩,(R u25 Z1295 25),Z2071,Z2681⟩⟩,⟨⟨⟨Z88,Z2961,Z88,Z88⟩,⟨Z660,Z3609,Z660,Z660⟩,(R u32 Z1504 32),Z2263⟩,⟨⟨(R u1 Z211 1),Z3109,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z907 u17 17),Z3774,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1752,Z2380⟩,⟨⟨Z321,Z3276,Z321,Z321⟩,⟨(R u118 Z1140 118),Z3898,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1931,(R u49 Z2491 49)⟩,⟨⟨Z521,Z3420,Z521,Z521⟩,(R u25 Z1344 25),Z2117,(R u118 Z2764 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3005,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z693 u16 16),Z3647,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1543,(R u41 Z2294 41)⟩,⟨⟨Z251,Z3165,Z251,Z251⟩,⟨Z968,Z3826,Z968,Z968⟩,Z1800,Z2400⟩,⟨⟨Z345,Z3304,Z345,Z345⟩,(R Z1196 u88 88),Z1988,(R u113 Z2558 113)⟩,⟨⟨Z556,Z3447,Z556,Z556⟩,(R u89 Z1382 89),(R u105 Z2152 105),Z2787⟩⟩,⟨⟨⟨Z161,Z3042,Z161,Z161⟩,⟨Z724,Z3680,Z724,Z724⟩,(R u32 Z1562 32),Z2333⟩,⟨⟨Z272,Z3211,Z272,Z272⟩,⟨(R Z1036 u88 88),Z3857,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1834,Z2426⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3327,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u32 (R u24 Z1219 24) 32),Z2021,(R Z2626 u116 116)⟩,⟨⟨(R Z591 u16 16),Z3493,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u32 Z1412 32),(R u105 Z2207 105),Z2810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2818,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z605,Z3505,Z605,Z605⟩,Z1430,(R u105 Z2212 105)⟩,⟨⟨Z174,Z3052,Z174,Z174⟩,⟨Z740,Z3688,Z740,Z740⟩,Z1573,Z2341⟩,⟨⟨Z281,Z3228,Z281,Z281⟩,⟨(R (R Z1041 u88 88) u116 116),Z3862,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R Z1843 u40 40),Z2431⟩,⟨⟨Z471,Z3335,Z471,Z471⟩,(R u25 Z1261 25),Z2027,Z2639⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u24 Z2847 24),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z640 u9 9),Z3560,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u89 Z1480 89),Z2242⟩,⟨⟨Z190,Z3088,Z190,Z190⟩,⟨(R Z771 u80 80),Z3758,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u32 (R u24 Z1611 24) 32),Z2368⟩,⟨⟨Z304,Z3263,Z304,Z304⟩,⟨Z1095,Z3879,Z1095,Z1095⟩,Z1880,Z2472⟩,⟨⟨Z502,Z3388,Z502,Z502⟩,(R u89 Z1317 89),Z2076,(R Z2705 u54 54)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2983,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z671,Z3616,Z671,Z671⟩,(R u32 Z1513 32),Z2268⟩,⟨⟨(R u65 Z225 65),Z3120,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z923,Z3792,Z923,Z923⟩,(R Z1763 u97 97),Z2386⟩,⟨⟨Z331,(R u32 Z3282 32),Z331,Z331⟩,⟨(R u24 Z1157 24),Z3908,(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R (R Z1947 u40 40) u54 54),(R u113 Z2511 113)⟩,⟨⟨Z532,Z3428,Z532,Z532⟩,(R u25 Z1355 25),(R u41 Z2126 41),(R u118 Z2773 118)⟩⟩,⟨⟨⟨Z146,Z3016,Z146,Z146⟩,⟨Z702,Z3654,Z702,Z702⟩,(R Z1549 u96 96),(R u105 Z2308 105)⟩,⟨⟨Z260,Z3181,Z260,Z260⟩,⟨Z981,Z3831,Z981,Z981⟩,(R Z1815 u97 97),Z2412⟩,⟨⟨Z352,(R Z3316 u96 96),Z352,Z352⟩,(R u24 Z1204 24),Z1993,(R u49 Z2579 49)⟩,⟨⟨Z567,Z3455,Z567,Z567⟩,(R u32 Z1400 32),(R u41 Z2173 41),Z2795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2822,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z615,Z3522,Z615,Z615⟩,Z1440,Z2230⟩,⟨⟨Z178,Z3062,Z178,Z178⟩,⟨Z744,Z3703,Z744,Z744⟩,Z1595,Z2345⟩,⟨⟨Z287,Z3234,Z287,Z287⟩,⟨(R Z1063 u17 17),Z3866,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1862,Z2435⟩,⟨⟨Z476,Z3341,Z476,Z476⟩,(R u89 Z1277 89),Z2062,Z2644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z647,Z3575,Z647,Z647⟩,(R u89 Z1490 89),Z2256⟩,⟨⟨Z194,Z3101,Z194,Z194⟩,⟨(R Z775 u80 80),Z3762,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1712,Z2373⟩,⟨⟨Z309,Z3267,Z309,Z309⟩,⟨Z1127,Z3883,Z1127,Z1127⟩,Z1912,Z2482⟩,⟨⟨(R Z509 u73 73),Z3395,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u89 Z1321 89),(R u41 Z2086 41),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨⟨Z113,Z2988,Z113,Z113⟩,⟨Z679,Z3620,Z679,Z679⟩,Z1517,Z2272⟩,⟨⟨(R u65 Z232 65),Z3133,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z934 u81 81),Z3803,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1772,Z2390⟩,⟨⟨Z335,Z3292,Z335,Z335⟩,⟨Z1185,Z3914,Z1185,Z1185⟩,(R u118 Z1953 118),(R u49 Z2525 49)⟩,⟨⟨Z543,Z3436,Z543,Z543⟩,(R u89 Z1369 89),(R u105 Z2145 105),(R u118 Z2778 118)⟩⟩,⟨⟨⟨Z152,(R Z3025 u57 57),Z152,Z152⟩,⟨Z714,Z3668,Z714,Z714⟩,(R u32 Z1555 32),(R u105 Z2315 105)⟩,⟨⟨Z264,Z3190,Z264,Z264⟩,⟨(R u24 Z1006 24),Z3847,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1821,Z2416⟩,⟨⟨(R u24 Z365 24),Z3320,(R u24 Z365 24),(R u24 Z365 24)⟩,(R u32 (R u24 Z1209 24) 32),(R Z1998 u40 40),Z2600⟩,⟨⟨Z575,Z3462,Z575,Z575⟩,(R u32 Z1405 32),(R u41 Z2185 41),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z620,Z3543,Z620,Z620⟩,(R u25 Z1454 25),Z2234⟩,⟨⟨Z182,Z3073,Z182,Z182⟩,⟨(R Z748 u16 16),Z3716,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1599,Z2349⟩,⟨⟨Z293,Z3247,Z293,Z293⟩,⟨Z1070,Z3871,Z1070,Z1070⟩,(R Z1868 u116 116),(R (R Z2459 u16 16) u40 40)⟩,⟨⟨(R Z482 u9 9),Z3351,(R Z482 u9 9),(R Z482 u9 9)⟩,(R u25 Z1291 25),Z2066,Z2650⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2957,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z654,Z3591,Z654,Z654⟩,Z1500,Z2260⟩,⟨⟨(R u1 Z201 1),Z3105,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z904 u17 17),Z3767,(R Z904 u17 17),(R Z904 u17 17)⟩,(R Z1736 u33 33),Z2377⟩,⟨⟨Z317,(R u32 Z3273 32),Z317,Z317⟩,⟨(R u118 Z1131 118),Z3893,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R Z1923 u97 97),(R Z2486 u80 80)⟩,⟨⟨Z518,Z3415,Z518,Z518⟩,Z1340,(R u105 Z2102 105),(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z2997 u121 121),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z689,Z3639,Z689,Z689⟩,Z1534,(R u41 Z2283 41)⟩,⟨⟨(R u65 Z239 65),(R Z3156 u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z959 u17 17),Z3820,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1796,Z2397⟩,⟨⟨Z342,Z3298,Z342,Z342⟩,Z1192,(R u118 Z1969 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨⟨Z547,Z3443,Z547,Z547⟩,(R u89 Z1379 89),(R u105 Z2149 105),(R u118 Z2784 118)⟩⟩,⟨⟨⟨Z157,Z3033,Z157,Z157⟩,⟨(R Z721 u80 80),Z3674,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u32 Z1559 32),Z2329⟩,⟨⟨Z268,(R u118 Z3201 118),Z268,Z268⟩,⟨Z1018,Z3854,Z1018,Z1018⟩,Z1828,Z2423⟩,⟨⟨Z386,Z3324,Z386,Z386⟩,(R u32 (R u24 Z1215 24) 32),(R Z2002 u40 40),(R u113 Z2615 113)⟩,⟨⟨(R Z587 u16 16),Z3467,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1409,(R u105 Z2198 105),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z632,Z3553,Z632,Z632⟩,(R u25 Z1466 25),Z2238⟩,⟨⟨Z186,Z3078,Z186,Z186⟩,⟨Z764,Z3735,Z764,Z764⟩,(R Z1603 u96 96),Z2364⟩,⟨⟨Z298,Z3259,Z298,Z298⟩,⟨Z1078,Z3875,Z1078,Z1078⟩,Z1873,Z2464⟩,⟨⟨Z497,Z3373,Z497,Z497⟩,(R u25 Z1298 25),Z2072,(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2963,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z666 u73 73),Z3610,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1508,Z2264⟩,⟨⟨(R u1 Z212 1),Z3113,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z908 u17 17),Z3776,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1753,Z2381⟩,⟨⟨Z323,(R u32 Z3277 32),Z323,Z323⟩,⟨(R Z1142 u88 88),Z3901,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z1933,(R u49 Z2495 49)⟩,⟨⟨Z522,Z3422,Z522,Z522⟩,(R u25 Z1345 25),(R u41 Z2121 41),(R u118 Z2769 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3006,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z694 u16 16),Z3649,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1544,(R u41 Z2295 41)⟩,⟨⟨Z255,Z3168,Z255,Z255⟩,⟨Z969,Z3827,Z969,Z969⟩,Z1801,Z2401⟩,⟨⟨Z346,Z3307,Z346,Z346⟩,(R Z1197 u88 88),Z1989,Z2575⟩,⟨⟨Z557,Z3449,Z557,Z557⟩,(R u89 Z1383 89),(R u105 Z2153 105),Z2789⟩⟩,⟨⟨⟨Z162,Z3044,Z162,Z162⟩,⟨Z735,Z3682,Z735,Z735⟩,(R u32 Z1563 32),Z2337⟩,⟨⟨Z273,Z3222,Z273,Z273⟩,⟨(R (R Z1037 u88 88) u116 116),Z3858,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,Z1838,Z2427⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3328,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u32 (R u24 Z1221 24) 32),Z2022,Z2633⟩,⟨⟨Z593,Z3495,Z593,Z593⟩,(R u32 Z1413 32),(R u105 Z2208 105),Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2819,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z612 u80 80),Z3506,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1434,Z2223⟩,⟨⟨Z175,Z3054,Z175,Z175⟩,⟨Z741,Z3697,Z741,Z741⟩,Z1579,Z2342⟩,⟨⟨Z284,Z3229,Z284,Z284⟩,⟨Z1042,Z3863,Z1042,Z1042⟩,(R Z1844 u40 40),Z2432⟩,⟨⟨Z472,Z3337,Z472,Z472⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2028,Z2640⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z2861 u40 40) u54 54),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z643 u9 9),Z3561,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1484 89),Z2243⟩,⟨⟨Z191,Z3097,Z191,Z191⟩,⟨(R Z772 u80 80),Z3759,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u32 (R u24 Z1617 24) 32),Z2370⟩,⟨⟨Z305,Z3264,Z305,Z305⟩,⟨(R u24 Z1109 24),Z3880,(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R Z1896 u33 33),Z2473⟩,⟨⟨Z503,Z3392,Z503,Z503⟩,(R u89 Z1318 89),Z2077,(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2984,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z676,Z3617,Z676,Z676⟩,(R u32 Z1514 32),Z2269⟩,⟨⟨(R u65 Z226 65),Z3121,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z924,Z3793,Z924,Z924⟩,Z1765,Z2387⟩,⟨⟨Z332,(R u32 Z3283 32),Z332,Z332⟩,⟨(R u24 Z1158 24),Z3909,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R (R Z1948 u40 40) u54 54),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R Z533 u9 9),Z3432,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u25 Z1357 25),(R u41 Z2127 41),(R u118 Z2774 118)⟩⟩,⟨⟨⟨Z148,Z3017,Z148,Z148⟩,⟨Z703,Z3656,Z703,Z703⟩,(R Z1550 u96 96),(R u105 Z2309 105)⟩,⟨⟨Z261,(R Z3182 u54 54),Z261,Z261⟩,⟨(R Z986 u81 81),Z3832,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1817 u97 97),Z2413⟩,⟨⟨Z353,Z3317,Z353,Z353⟩,(R u32 (R u24 Z1206 24) 32),Z1994,(R u49 Z2586 49)⟩,⟨⟨Z568,Z3456,Z568,Z568⟩,(R u32 Z1401 32),(R u41 Z2174 41),Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2823,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z616 u80 80),Z3524,(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1443 u96 96),Z2231⟩,⟨⟨Z179,Z3066,Z179,Z179⟩,⟨(R Z745 u16 16),Z3704,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1596,Z2346⟩,⟨⟨Z288,Z3235,Z288,Z288⟩,⟨(R Z1065 u17 17),Z3868,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R Z1865 u116 116),(R Z2456 u40 40)⟩,⟨⟨Z478,Z3342,Z478,Z478⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2063,Z2645⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u118 Z2880 118),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z648,Z3581,Z648,Z648⟩,(R u89 Z1491 89),Z2257⟩,⟨⟨(R u1 Z195 1),(R Z3102 u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z776,Z3763,Z776,Z776⟩,Z1723,Z2374⟩,⟨⟨Z310,(R u32 Z3268 32),Z310,Z310⟩,⟨(R u118 Z1128 118),Z3884,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1913,(R Z2483 u80 80)⟩,⟨⟨(R Z510 u73 73),Z3399,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1322 89),(R u41 Z2090 41),(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2994 u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z680,Z3632,Z680,Z680⟩,Z1519,Z2273⟩,⟨⟨(R u65 Z233 65),Z3134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z936,Z3806,Z936,Z936⟩,Z1774,Z2391⟩,⟨⟨Z336,Z3293,Z336,Z336⟩,⟨Z1186,Z3915,Z1186,Z1186⟩,(R u118 Z1960 118),(R u49 Z2530 49)⟩,⟨⟨Z544,Z3437,Z544,Z544⟩,(R u89 Z1370 89),(R u105 Z2146 105),(R u118 Z2779 118)⟩⟩,⟨⟨⟨Z154,Z3030,Z154,Z154⟩,⟨(R Z718 u80 80),Z3670,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u32 Z1556 32),(R u105 Z2320 105)⟩,⟨⟨Z265,(R u118 Z3192 118),Z265,Z265⟩,⟨(R u24 Z1007 24),Z3848,(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z1822,Z2417⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3321,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R u32 (R u24 Z1210 24) 32),(R Z1999 u40 40),(R u113 Z2612 113)⟩,⟨⟨Z579,Z3463,Z579,Z579⟩,(R u32 Z1406 32),(R u41 Z2186 41),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z621,Z3545,Z621,Z621⟩,(R u25 Z1459 25),Z2235⟩,⟨⟨Z183,Z3074,Z183,Z183⟩,⟨(R Z749 u16 16),Z3719,(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1600 u96 96),Z2358⟩,⟨⟨Z294,Z3249,Z294,Z294⟩,⟨Z1071,Z3872,Z1071,Z1071⟩,(R Z1869 u116 116),(R (R Z2460 u16 16) u40 40)⟩,⟨⟨(R Z483 u9 9),Z3365,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u25 Z1292 25),Z2069,Z2651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2958,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z658,Z3598,Z658,Z658⟩,(R u32 Z1502 32),Z2261⟩,⟨⟨(R u1 Z205 1),Z3107,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z905 u17 17),Z3771,(R Z905 u17 17),(R Z905 u17 17)⟩,(R Z1737 u33 33),Z2378⟩,⟨⟨Z318,(R u32 Z3274 32),Z318,Z318⟩,⟨Z1138,Z3896,Z1138,Z1138⟩,Z1924,(R Z2487 u80 80)⟩,⟨⟨Z519,Z3417,Z519,Z519⟩,Z1341,(R u105 Z2106 105),(R u118 Z2762 118)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2999,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z690,Z3641,Z690,Z690⟩,Z1535,(R u41 Z2289 41)⟩,⟨⟨Z244,(R Z3157 u121 121),Z244,Z244⟩,⟨(R Z962 u17 17),Z3822,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1797,Z2398⟩,⟨⟨Z343,Z3301,Z343,Z343⟩,Z1193,Z1972,(R u118 (R u113 Z2555 113) 118)⟩,⟨⟨Z548,Z3445,Z548,Z548⟩,(R u89 Z1380 89),(R u105 Z2150 105),(R u118 Z2785 118)⟩⟩,⟨⟨⟨Z159,Z3034,Z159,Z159⟩,⟨Z722,Z3675,Z722,Z722⟩,(R u32 Z1560 32),Z2331⟩,⟨⟨Z269,Z3203,Z269,Z269⟩,⟨Z1023,Z3855,Z1023,Z1023⟩,Z1832,Z2424⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3325,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u32 (R u24 Z1216 24) 32),Z2005,(R u113 Z2616 113)⟩,⟨⟨(R Z588 u16 16),Z3488,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1410,(R u105 Z2199 105),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2834,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z633,Z3555,Z633,Z633⟩,Z1471,Z2239⟩,⟨⟨Z187,Z3081,Z187,Z187⟩,⟨Z765,Z3738,Z765,Z765⟩,(R Z1604 u96 96),Z2365⟩,⟨⟨Z299,Z3260,Z299,Z299⟩,⟨Z1082,Z3876,Z1082,Z1082⟩,Z1874,Z2466⟩,⟨⟨Z498,Z3375,Z498,Z498⟩,Z1314,Z2073,(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2965,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z667 u73 73),Z3613,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1510,Z2265⟩,⟨⟨(R u1 Z213 1),Z3114,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z920,Z3778,Z920,Z920⟩,Z1754,Z2382⟩,⟨⟨Z328,Z3278,Z328,Z328⟩,⟨Z1148,Z3902,Z1148,Z1148⟩,Z1942,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z529,Z3424,Z529,Z529⟩,(R u25 Z1352 25),(R u41 Z2123 41),(R u118 Z2770 118)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3007,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z695 u16 16),Z3651,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1545,Z2300⟩,⟨⟨Z256,Z3177,Z256,Z256⟩,⟨Z971,Z3828,Z971,Z971⟩,Z1808,Z2402⟩,⟨⟨Z347,(R Z3312 u96 96),Z347,Z347⟩,(R Z1198 u88 88),Z1990,(R u49 Z2576 49)⟩,⟨⟨(R Z562 u73 73),Z3451,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1392,Z2169,Z2790⟩⟩,⟨⟨⟨Z165,(R Z3048 u121 121),Z165,Z165⟩,⟨Z736,Z3683,Z736,Z736⟩,Z1567,Z2338⟩,⟨⟨Z275,Z3224,Z275,Z275⟩,⟨(R (R Z1038 u88 88) u116 116),Z3859,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R Z1839 u40 40),Z2428⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3331,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u24 Z1224 24),Z2024,Z2634⟩,⟨⟨Z595,Z3496,Z595,Z595⟩,Z1418,(R u105 Z2209 105),Z2815⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
