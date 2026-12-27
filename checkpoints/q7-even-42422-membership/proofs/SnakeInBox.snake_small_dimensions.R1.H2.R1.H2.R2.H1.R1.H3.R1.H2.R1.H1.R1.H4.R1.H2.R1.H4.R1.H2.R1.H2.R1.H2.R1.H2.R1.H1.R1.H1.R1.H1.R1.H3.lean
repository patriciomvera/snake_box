import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s700168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14832804037) (lf 57349) (lf 57349)) (node (lf 47830836371463) (lf 16980517069) (lf 47830836371463) (lf 47830836371463)) (node (lf 1400875) (lf 3506473) (lf 1400875) (lf 1400875)) (lf 35738356244527)) (node (node (lf 40134926016521) (lf 1794139) (lf 40134926016521) (lf 40134926016521)) (node (lf 10404224882845128286218) (lf 1135043461982748884) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 131404458762415) (lf 3424585) (lf 131404458762415) (lf 131404458762415)) (lf 125907571875973)) (node (node (lf 95117487743115) (lf 53332690001951) (lf 95117487743115) (lf 95117487743115)) (node (lf 10551816850382935736334) (lf 16980599029) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12148056213) (lf 3457383) (lf 12148056213) (lf 12148056213)) (lf 58829174317131)) (node (node (lf 1224988445433233416) (lf 16443547813) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 125905692598437) (lf 3408135) (lf 125905692598437) (lf 125905692598437)) (node (lf 9150418326558640242840) (lf 2064508) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 122609573945487))) (node (node (node (lf 4630814725) (lf 14564384967) (lf 4630814725) (lf 4630814725)) (node (lf 963870386419851398) (lf 62129856897103) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 129204227498123) (lf 3457327) (lf 129204227498123) (lf 129204227498123)) (lf 106115691307167)) (node (node (lf 110512261177481) (lf 14967070875) (lf 110512261177481) (lf 110512261177481)) (node (lf 981886983818403978) (lf 136905775308983) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 97318524526737) (lf 3440975) (lf 97318524526737) (lf 97318524526737)) (lf 56630151012359)) (node (node (lf 7526974222789667537028) (lf 14967070927) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 122606218076303) (lf 16846151871) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416639127) (lf 3539313) (lf 12416639127) (lf 12416639127)) (lf 129206509461643)) (node (node (lf 114909770817677) (lf 16577781927) (lf 114909770817677) (lf 114909770817677)) (node (lf 56627600613383) (lf 3522833) (lf 56627600613383) (lf 56627600613383)) (lf 12550758555) (lf 114912858317001))) (node (node (node (lf 1543626759) (lf 66526426882073) (lf 1543626759) (lf 1543626759)) (node (lf 10330573028832560971784) (lf 16040943823) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1351112876580175884) (lf 3506487) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 106115691421881)) (node (node (lf 5033385995) (lf 68725987057693) (lf 5033385995) (lf 5033385995)) (node (lf 10478164998020038606860) (lf 136905775554777) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 132503030800529) (lf 3473751) (lf 132503030800529) (lf 132503030800529)) (lf 1035945575462789254)) (node (node (lf 43432789794827) (lf 123710025179345) (lf 43432789794827) (lf 43432789794827)) (node (lf 123705863954585) (lf 8389402689) (lf 123705863954585) (lf 123705863954585)) (node (lf 35737953542185) (lf 3162491) (lf 35737953542185) (lf 35737953542185)) (lf 14027432139)) (node (node (lf 29138736029701) (lf 66528037642281) (lf 29138736029701) (lf 29138736029701)) (node (lf 1035923583082487942) (lf 3490073) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 68723839311901) (lf 132506252353737))) (node (node (node (lf 7305658333200028598407) (lf 119311441666201) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6789122479188201341064) (lf 2007157) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 61027123585067) (lf 3440961) (lf 61027123585067) (lf 61027123585067)) (lf 1613893)) (node (node (lf 24740152582155) (lf 139103322218701) (lf 24740152582155) (lf 24740152582155)) (node (lf 121508719730829) (lf 16980599019) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094107701) (lf 3473761) (lf 4094107701) (lf 4094107701)) (lf 12101532535098123534344)) (node (node (lf 113811198713999) (lf 194620672491620) (lf 113811198713999) (lf 113811198713999)) (node (lf 8265006124671624773784) (lf 3285391) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 101717107875993) (lf 3309953) (lf 101717107875993) (lf 101717107875993)) (lf 61028197556295)) (node (node (lf 117110136316053) (lf 1925291) (lf 117110136316053) (lf 117110136316053)) (node (lf 10920940888539839889416) (lf 3473695) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115557138589) (lf 1794263)))) (node (node (node (node (lf 1106053) (lf 14295802005) (lf 1106053) (lf 1106053)) (node (lf 10256777044239291965446) (lf 16980418733) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 32438613270539) (lf 3260715) (lf 32438613270539) (lf 32438613270539)) (lf 35738356146207)) (node (node (lf 110510650499207) (lf 6376087627) (lf 110510650499207) (lf 110510650499207)) (node (lf 87421711769739) (lf 2023543) (lf 87421711769739) (lf 87421711769739)) (node (lf 131404458746027) (lf 3244363) (lf 131404458746027) (lf 131404458746027)) (lf 1026932878649892996)) (node (node (lf 112711552835723) (lf 12913153249393756520526) (lf 112711552835723) (lf 112711552835723)) (node (lf 10551960982613777367054) (lf 16980598973) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1499191) (lf 3211625) (lf 1499191) (lf 1499191)) (lf 58829040082955)) (node (node (lf 149534722326536) (lf 7047274567) (lf 149534722326536) (lf 149534722326536)) (node (lf 99517413499013) (lf 3358987) (lf 99517413499013) (lf 99517413499013)) (lf 4228341803) (lf 113813078204559))) (node (node (node (lf 11074084997) (lf 16577716439) (lf 11074084997) (lf 11074084997)) (node (lf 48929945346069) (lf 61029808201775) (lf 48929945346069) (lf 48929945346069)) (node (lf 1053937981860438154) (lf 3195187) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 12819325103)) (node (node (lf 7379454313395251101828) (lf 9224371956933029609626) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33537051025429) (lf 135805189939383) (lf 33537051025429) (lf 33537051025429)) (node (lf 132503030849705) (lf 3162451) (lf 132503030849705) (lf 132503030849705)) (lf 12027736550504854511622)) (node (node (lf 7527046286980976582788) (lf 122609976598687) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7010483411371519295630) (lf 16040845503) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16577454263) (lf 3277173) (lf 16577454263) (lf 16577454263)) (lf 1053962173398212746)) (node (node (lf 114910844559497) (lf 62129454243913) (lf 114910844559497) (lf 114910844559497)) (node (lf 56628540137479) (lf 3277077) (lf 56628540137479) (lf 56628540137479)) (lf 1548349) (lf 123709085573321))) (node (node (node (lf 4765048839) (lf 66526426865737) (lf 4765048839) (lf 4765048839)) (node (lf 119307817394327) (lf 16040911023) (lf 119307817394327) (lf 119307817394327)) (node (lf 12684992683) (lf 3309881) (lf 12684992683) (lf 12684992683)) (lf 106115691389089)) (node (node (lf 10403029131) (lf 68725718491165) (lf 10403029131) (lf 10403029131)) (node (lf 88521223397517) (lf 136905708437720) (lf 88521223397517) (lf 88521223397517)) (node (lf 8855234388183685070992) (lf 3391835) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 57729259987013)) (node (node (lf 43433863536647) (lf 123709890961569) (lf 43433863536647) (lf 43433863536647)) (node (lf 88521223381137) (lf 7584096321) (lf 88521223381137) (lf 88521223381137)) (node (lf 66524279119913) (lf 3277179) (lf 66524279119913) (lf 66524279119913)) (lf 121509793849485)) (node (node (lf 46731190509573) (lf 108807456308923179341512744) (lf 46731190509573) (lf 46731190509573)) (node (lf 31338833174565) (lf 3277083) (lf 31338833174565) (lf 31338833174565)) (lf 68723570745373) (lf 8855446076609906966728))) (node (node (node (lf 40133315338247) (lf 123709622493337) (lf 40133315338247) (lf 40133315338247)) (node (lf 7969822190145161576584) (lf 13724936103172250566708) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 61026049777679) (lf 3547567) (lf 61026049777679) (lf 61026049777679)) (lf 46734143692805)) (node (node (lf 42334217674763) (lf 121510330736797) (lf 42334217674763) (lf 42334217674763)) (node (lf 8117414157133615939724) (lf 139105067163835) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094074917) (lf 3162467) (lf 4094074917) (lf 4094074917)) (lf 119311039013063)) (node (node (lf 96217938911367) (lf 15705358564) (lf 96217938911367) (lf 96217938911367)) (node (lf 29140078370853) (lf 3350935) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288703129) (lf 1277980) (lf 106115288703129) (lf 106115288703129)) (lf 61028197556239)) (node (node (lf 954848893111279748) (lf 16846250187) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 92919941079177) (lf 3227941) (lf 92919941079177) (lf 92919941079177)) (lf 139101174472861) (lf 7852466261)))) (node (node (node (node (lf 1089541) (lf 5973401671) (lf 1089541) (lf 1089541)) (node (lf 100615582834823) (lf 1135039063198040236) (lf 100615582834823) (lf 100615582834823)) (node (lf 58827831894059) (lf 3391789) (lf 58827831894059) (lf 58827831894059)) (lf 11732417495893935570974)) (node (node (lf 84122371432581) (lf 8255135771) (lf 84122371432581) (lf 84122371432581)) (node (lf 120407060603019) (lf 1684412239321022518) (lf 120407060603019) (lf 120407060603019)) (node (lf 7010555477762724118670) (lf 3375437) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 47834058006599)) (node (node (lf 95118293082253) (lf 15101321435) (lf 95118293082253) (lf 95118293082253)) (node (lf 88521357582479) (lf 139104664395965) (lf 88521357582479) (lf 88521357582479)) (node (lf 7986421815) (lf 3244399) (lf 7986421815) (lf 7986421815)) (lf 12175328519691929477130)) (node (node (lf 97316511015049) (lf 7449927719) (lf 97316511015049) (lf 97316511015049)) (node (lf 1026919682362613892) (lf 3522827) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 94905178124558541550600218) (lf 122609439662223))) (node (node (node (lf 13221601413) (lf 16577650839) (lf 13221601413) (lf 13221601413)) (node (lf 31337759285257) (lf 132507192090831) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538124898341) (lf 3326259) (lf 33538124898341) (lf 33538124898341)) (lf 12819292319)) (node (node (lf 1138699) (lf 68725718605901) (lf 1138699) (lf 1138699)) (node (lf 51131384569883) (lf 66528440295513) (lf 51131384569883) (lf 51131384569883)) (node (lf 106114751766697) (lf 3293523) (lf 106114751766697) (lf 106114751766697)) (lf 127008023060679)) (node (node (lf 43431850270731) (lf 1843297) (lf 43431850270731) (lf 43431850270731)) (node (lf 8191210140627843072142) (lf 137454927200446) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9076653869361651826838) (lf 3211639) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 51132458688525)) (node (node (lf 7674638247921714299016) (lf 57731273269289) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 100617059377319) (lf 3211543) (lf 100617059377319) (lf 100617059377319)) (lf 33539064438813) (lf 123709085573265))) (node (node (node (lf 11208302727) (lf 53332287234073) (lf 11208302727) (lf 11208302727)) (node (lf 101715631349909) (lf 1974385) (lf 101715631349909) (lf 101715631349909)) (node (lf 11879686285) (lf 3178813) (lf 11879686285) (lf 11879686285)) (lf 106115557105825)) (node (node (lf 11476787339) (lf 139103322218715) (lf 11476787339) (lf 11476787339)) (node (lf 103914386186381) (lf 136905708208312) (lf 103914386186381) (lf 103914386186381)) (node (lf 483381) (lf 3211615) (lf 483381) (lf 483381)) (lf 57729259986953)) (node (node (lf 87420906365067) (lf 8302034753247350751392) (lf 87420906365067) (lf 87420906365067)) (node (lf 123705863938193) (lf 1729448235124916288) (lf 123705863938193) (lf 123705863938193)) (node (lf 66524816023577) (lf 3416479) (lf 66524816023577) (lf 66524816023577)) (lf 14027432077)) (node (node (lf 10182981059645553180693) (lf 7449960491) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 57728185999399) (lf 3391773) (lf 57728185999399) (lf 57728185999399)) (lf 95509714816837451367415836) (lf 8855446076609906933904))) (node (node (node (lf 13745036271621) (lf 136904298930377) (lf 13745036271621) (lf 13745036271621)) (node (lf 32437673631771) (lf 139104933028069) (lf 32437673631771) (lf 32437673631771)) (node (lf 11142328842320922066958) (lf 3342661) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 55530505150469)) (node (node (lf 24740957921293) (lf 8265136760400524181660) (lf 24740957921293) (lf 24740957921293)) (node (lf 17044242358287) (lf 16846119099) (lf 17044242358287) (lf 17044242358287)) (node (lf 93091568025198314593222676) (lf 3309923) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 972891882211819716)) (node (node (lf 6420178585566483398790) (lf 7047258149) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 55528088969221) (lf 3449251) (lf 55528088969221) (lf 55528088969221)) (node (lf 136901614280857) (lf 1425454) (lf 136901614280857) (lf 136901614280857)) (lf 12322920488879339946054)) (node (node (lf 1237015) (lf 16175161549) (lf 1237015) (lf 1237015)) (node (lf 101716168319113) (lf 3211559) (lf 101716168319113) (lf 101716168319113)) (lf 139100905906333) (lf 7852433477)))) (node (node (node (node (lf 1409392645) (lf 6376054807) (lf 1409392645) (lf 1409392645)) (node (lf 118209782210711) (lf 1135039062795190444) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816082665643) (lf 3522861) (lf 102816082665643) (lf 102816082665643)) (lf 12953575611)) (node (node (lf 110511187370117) (lf 16846135515) (lf 110511187370117) (lf 110511187370117)) (node (lf 120409073901723) (lf 16712130775) (lf 120409073901723) (lf 120409073901723)) (node (lf 8781505959783715618958) (lf 3490125) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 47833655336967)) (node (node (lf 112710479093893) (lf 123710025162911) (lf 112710479093893) (lf 112710479093893)) (node (lf 87421577519247) (lf 16846348511) (lf 87421577519247) (lf 87421577519247)) (node (lf 7986405399) (lf 3441009) (lf 7986405399) (lf 7986405399)) (lf 113813212455051)) (node (node (lf 114910844559503) (lf 16577847527) (lf 114910844559503) (lf 114910844559503)) (node (lf 25841275035655) (lf 3408145) (lf 25841275035655) (lf 25841275035655)) (lf 16845873339) (lf 8781587041621250719886))) (node (node (node (lf 7231862348606289805445) (lf 66526963769431) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10330573011789929414664) (lf 132507192058031) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1351112876580225060) (lf 3359031) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 4362592317)) (node (node (lf 1812062219) (lf 68725987057749) (lf 1812062219) (lf 1812062219)) (node (lf 51131384569869) (lf 8121032793) (lf 51131384569869) (lf 51131384569869)) (node (lf 132504104607917) (lf 3473749) (lf 132504104607917) (lf 132504104607917)) (lf 118211393151111)) (node (node (lf 25840603766799) (lf 1585320401457348696) (lf 25840603766799) (lf 25840603766799)) (node (lf 106113677910173) (lf 8389599329) (lf 106113677910173) (lf 106113677910173)) (node (lf 66524816023607) (lf 3342711) (lf 66524816023607) (lf 66524816023607)) (lf 1495237412451287052)) (node (node (lf 1220629) (lf 66527500738633) (lf 1220629) (lf 1220629)) (node (lf 127004935774343) (lf 3375385) (lf 127004935774343) (lf 127004935774343)) (lf 35738221977629) (lf 114912724066449))) (node (node (node (lf 13355835527) (lf 123709622509769) (lf 13355835527) (lf 13355835527)) (node (lf 101715631349897) (lf 16175194289) (lf 101715631349897) (lf 101715631349897)) (node (lf 1433647) (lf 3309887) (lf 1433647) (lf 1433647)) (lf 869299194305118368)) (node (node (lf 13624500363) (lf 139103053766813) (lf 13624500363) (lf 13624500363)) (node (lf 103914654638221) (lf 1702428837122228314) (lf 103914654638221) (lf 103914654638221)) (node (lf 1532085) (lf 3342687) (lf 1532085) (lf 1532085)) (lf 57730333745161)) (node (node (lf 96216999387271) (lf 1013430876934635680) (lf 96216999387271) (lf 96216999387271)) (node (lf 123708011454617) (lf 3219847) (lf 123708011454617) (lf 123708011454617)) (node (lf 94300641405253634983526424) (lf 3178881) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 14832738445)) (node (node (lf 99516339658901) (lf 13355992209000575352874) (lf 99516339658901) (lf 99516339658901)) (node (lf 57727112224777) (lf 3522845) (lf 57727112224777) (lf 57727112224777)) (lf 103916399599773) (lf 745559))) (node (node (node (lf 40133852209157) (lf 9150593986187843240136) (lf 40133852209157) (lf 40133852209157)) (node (lf 50031738724379) (lf 136905641205941) (lf 50031738724379) (lf 50031738724379)) (node (lf 131403519221931) (lf 3293511) (lf 131403519221931) (lf 131403519221931)) (lf 125907840344261)) (node (node (lf 42333143932933) (lf 1826911) (lf 42333143932933) (lf 42333143932933)) (node (lf 52228882915343) (lf 68727731888189) (lf 52228882915343) (lf 52228882915343)) (node (lf 16443187381) (lf 3506533) (lf 16443187381) (lf 16443187381)) (lf 972891882211819656)) (node (node (lf 7600842271574514024582) (lf 2007269) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 10773348927599102173188) (lf 3522821) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 136901614182553) (lf 1687630) (lf 136901614182553) (lf 136901614182553)) (lf 12322920488879339913230)) (node (node (lf 30238247673863) (lf 15772262573) (lf 30238247673863) (lf 30238247673863)) (node (lf 792726454291169416) (lf 3375401) (lf 792726454291169416) (lf 792726454291169416)) (lf 9298023808194401632412) (lf 14832836821))))) (node (node (node (node (node (lf 90117) (lf 16443482325) (lf 90117) (lf 90117)) (node (lf 47832447049751) (lf 16980517037) (lf 47832447049751) (lf 47832447049751)) (node (lf 32438747504683) (lf 3522857) (lf 32438747504683) (lf 32438747504683)) (lf 35738356244511)) (node (node (lf 40134926082057) (lf 6376104027) (lf 40134926082057) (lf 40134926082057)) (node (lf 10404368998033204142090) (lf 1135043461982748852) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 131403519221903) (lf 3457353) (lf 131403519221903) (lf 131403519221903)) (lf 125908377247941)) (node (node (lf 112709673787531) (lf 53332689936415) (lf 112709673787531) (lf 112709673787531)) (node (lf 10551960965571011592206) (lf 139105067245789) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16443154597) (lf 3506535) (lf 16443154597) (lf 16443154597)) (lf 43435877294091)) (node (node (lf 1224988445433233416) (lf 15369543845) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 99517145063557) (lf 3424519) (lf 99517145063557) (lf 99517145063557)) (lf 1531963) (lf 131405666967695))) (node (node (node (lf 78582687194285503361908741) (lf 16577667287) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1253401) (lf 62129856897071) (lf 1253401) (lf 1253401)) (node (lf 102816082649227) (lf 3506479) (lf 102816082649227) (lf 102816082649227)) (lf 12953575599)) (node (node (lf 110512261243017) (lf 16846119115) (lf 110512261243017) (lf 110512261243017)) (node (lf 981886983952621706) (lf 16577781975) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 132503030849709) (lf 3457359) (lf 132503030849709) (lf 132503030849709)) (lf 56630687883271)) (node (node (lf 7527046280383705464964) (lf 122610245034143) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105014031999119) (lf 16577847519) (lf 105014031999119) (lf 105014031999119)) (node (lf 16577405111) (lf 3178869) (lf 16577405111) (lf 16577405111)) (lf 1053962173398221003)) (node (node (lf 114910844559501) (lf 15503777959) (lf 114910844559501) (lf 114910844559501)) (node (lf 30239724199943) (lf 3178773) (lf 30239724199943) (lf 30239724199943)) (lf 16845856939) (lf 123709085573325))) (node (node (node (lf 4764852231) (lf 53332287332425) (lf 4764852231) (lf 4764852231)) (node (lf 84122774184073) (lf 16040943791) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879686315) (lf 3522871) (lf 11879686315) (lf 11879686315)) (lf 106115691421873)) (node (node (lf 5033517067) (lf 68725718556749) (lf 5033517067) (lf 5033517067)) (node (lf 85837127663780156267462668) (lf 136905775554745) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 132504104607889) (lf 3539287) (lf 132504104607889) (lf 132504104607889)) (lf 1035945575865442438)) (node (node (lf 43433863536651) (lf 123710025179297) (lf 43433863536651) (lf 43433863536651)) (node (lf 106113677910161) (lf 8121098337) (lf 106113677910161) (lf 106113677910161)) (node (lf 35737953542169) (lf 3187075) (lf 35737953542169) (lf 35737953542169)) (lf 114912724082829)) (node (node (lf 46730922074117) (lf 62129453998121) (lf 46730922074117) (lf 46730922074117)) (node (lf 1035927981128999046) (lf 3522841) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 33538661785629) (lf 123709085524113))) (node (node (node (lf 1122313) (lf 136903762043033) (lf 1122313) (lf 1122313)) (node (lf 7969714099905612644488) (lf 68727597867093) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 61026049810447) (lf 3473729) (lf 61026049810447) (lf 61026049810447)) (lf 46734412161093)) (node (node (lf 42332338626571) (lf 123709890863261) (lf 42332338626571) (lf 42332338626571)) (node (lf 6936696433977169445004) (lf 16980599003) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 3825639461) (lf 3490145) (lf 3825639461) (lf 3825639461)) (lf 12101532535098123517960)) (node (node (lf 96217938911371) (lf 1892581) (lf 96217938911371) (lf 96217938911371)) (node (lf 8265006124671624741008) (lf 3293443) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136901614297257) (lf 3342721) (lf 136901614297257) (lf 136901614297257)) (lf 43435743043599)) (node (node (lf 99516339626117) (lf 16846282987) (lf 99516339626117) (lf 99516339626117)) (node (lf 10920940896786378440712) (lf 3490079) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 139101174472885) (lf 14631485652)))) (node (node (node (node (lf 1138821) (lf 16443416725) (lf 1138821) (lf 1138821)) (node (lf 87421443301511) (lf 15369609389) (lf 87421443301511) (lf 87421443301511)) (node (lf 58827831877675) (lf 3309867) (lf 58827831877675) (lf 58827831877675)) (lf 34638576082975)) (node (node (lf 92919001325703) (lf 6376087579) (lf 92919001325703) (lf 92919001325703)) (node (lf 102815008792731) (lf 66528440279127) (lf 102815008792731) (lf 102815008792731)) (node (lf 131403384971407) (lf 3260747) (lf 131403384971407) (lf 131403384971407)) (lf 1026937276696404100)) (node (node (lf 86321394720901) (lf 12913153249393756520478) (lf 86321394720901) (lf 86321394720901)) (node (lf 88521357615247) (lf 139105067049149) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325431) (lf 3391851) (lf 4228325431) (lf 4228325431)) (lf 58829979639883)) (node (node (lf 88520417992845) (lf 7047274535) (lf 88520417992845) (lf 88520417992845)) (node (lf 125905692565637) (lf 3391755) (lf 125905692565637) (lf 125905692565637)) (lf 4228341787) (lf 122609439694991))) (node (node (node (lf 13221568645) (lf 14967038103) (lf 13221568645) (lf 13221568645)) (node (lf 31337759301641) (lf 13503521126143666995246) (lf 31337759301641) (lf 31337759301641)) (node (lf 1053944578930204810) (lf 3227955) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 12819325087)) (node (node (lf 7379454317793297612932) (lf 1810525) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 51129237069845) (lf 1117028512710705334) (lf 51129237069845) (lf 51129237069845)) (node (lf 106114751783057) (lf 3195219) (lf 106114751783057) (lf 106114751783057)) (lf 118211393167559)) (node (node (lf 1171471) (lf 14967038111) (lf 1171471) (lf 1171471)) (node (lf 8191075032088930599054) (lf 137455464202462) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12282290327) (lf 3309941) (lf 12282290327) (lf 12282290327)) (lf 1679437)) (node (node (lf 114910844690577) (lf 62129454243881) (lf 114910844690577) (lf 114910844690577)) (node (lf 10847144912193109426215) (lf 3293461) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 35738222026797) (lf 132505178595529))) (node (node (node (lf 79187223900077411688054791) (lf 48933972287513) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 101715094462601) (lf 131407143362735) (lf 101715094462601) (lf 101715094462601)) (node (lf 11611234445) (lf 3359035) (lf 11611234445) (lf 11611234445)) (lf 106115691323553)) (node (node (lf 11476770955) (lf 105181121531399715726983196) (lf 11476770955) (lf 11476770955)) (node (lf 86322065875085) (lf 136905708437688) (lf 86322065875085) (lf 86322065875085)) (node (lf 8855301943827497320592) (lf 3473755) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 40136939708425)) (node (node (lf 43433863667727) (lf 123709890896033) (lf 43433863667727) (lf 43433863667727)) (node (lf 106113677893785) (lf 1729450434685173856) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524279119897) (lf 3309947) (lf 66524279119897) (lf 66524279119897)) (lf 13758980237)) (node (node (lf 46732801187861) (lf 108807751456828358694338600) (lf 46732801187861) (lf 46732801187861)) (node (lf 22542605918217) (lf 3293467) (lf 22542605918217) (lf 22542605918217)) (lf 95507501207548606221221916) (lf 8265082710607389065360))) (node (node (node (lf 22541666164743) (lf 136903762026697) (lf 22541666164743) (lf 22541666164743)) (node (lf 7969822190145161560200) (lf 13724936103172250435636) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 61027123585039) (lf 3178821) (lf 61027123585039) (lf 61027123585039)) (lf 55530236715013)) (node (node (lf 15944059559941) (lf 139103053717661) (lf 15944059559941) (lf 15944059559941)) (node (lf 8117414155484147122316) (lf 139105067032763) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074901) (lf 3195235) (lf 4094074901) (lf 4094074901)) (lf 119310502125705)) (node (node (lf 113810124955783) (lf 1876069) (lf 113810124955783) (lf 113810124955783)) (node (lf 24741763391493) (lf 3391749) (lf 24741763391493) (lf 24741763391493)) (node (lf 136902151184565) (lf 1294366) (lf 136902151184565) (lf 136902151184565)) (lf 61029271330887)) (node (node (lf 954862087519273109) (lf 16846250155) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 101716705222823) (lf 3260709) (lf 101716705222823) (lf 101716705222823)) (lf 103915996946589) (lf 5973385237)))) (node (node (node (node (lf 1409359877) (lf 5973401623) (lf 1409359877) (lf 1409359877)) (node (lf 118207768879239) (lf 1080992568731861164) (lf 118207768879239) (lf 118207768879239)) (node (lf 58827026554891) (lf 3440941) (lf 58827026554891) (lf 58827026554891)) (lf 11732412989545260630046)) (node (node (lf 92918464454789) (lf 104576584825608357357895706) (lf 92918464454789) (lf 92918464454789)) (node (lf 120409073885339) (lf 1684412239320891446) (lf 120409073885339) (lf 120409073885339)) (node (lf 8781505959783715651750) (lf 3391821) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807)) (node (node (lf 112710479126669) (lf 123710025195679) (lf 112710479126669) (lf 112710479126669)) (node (lf 122606352326807) (lf 16980353213) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228309031) (lf 3285391) (lf 4228309031) (lf 4228309031)) (lf 12175328519692063694858)) (node (node (lf 114908697059465) (lf 7986798663) (lf 114908697059465) (lf 114908697059465)) (node (lf 1026919682631049348) (lf 3211535) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12819341499) (lf 131405532684431))) (node (node (node (lf 11074183301) (lf 9076798002144061472918) (lf 11074183301) (lf 11074183301)) (node (lf 48929945329673) (lf 132507192090799) (lf 48929945329673) (lf 48929945329673)) (node (lf 24741897609229) (lf 3391797) (lf 24741897609229) (lf 24741897609229)) (lf 12819226783)) (node (node (lf 1006739467) (lf 51133398229021) (lf 1006739467) (lf 1006739467)) (node (lf 33537050976269) (lf 66528440295481) (lf 33537050976269) (lf 33537050976269)) (node (lf 97318390276241) (lf 3342675) (lf 97318390276241) (lf 97318390276241)) (lf 118210990497927)) (node (node (lf 17043571204103) (lf 6510338141) (lf 17043571204103) (lf 17043571204103)) (node (lf 8191210140077751713934) (lf 135255903944894) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1515577) (lf 3252619) (lf 1515577) (lf 1515577)) (lf 51132458639373)) (node (node (lf 7674638256168252850316) (lf 66528037642341) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 96218610196615) (lf 3277079) (lf 96218610196615) (lf 96218610196615)) (lf 68723570860077) (lf 132505178595473))) (node (node (node (lf 13355786375) (lf 66526963769369) (lf 13355786375) (lf 13355786375)) (node (lf 119307817394325) (lf 7584211049) (lf 119307817394325) (lf 119307817394325)) (node (lf 12684992677) (lf 3244349) (lf 12684992677) (lf 12684992677)) (lf 106115288670369)) (node (node (lf 13624270987) (lf 123709890977949) (lf 13624270987) (lf 13624270987)) (node (lf 121506572230797) (lf 136905573990584) (lf 121506572230797) (lf 121506572230797)) (node (lf 483383) (lf 3244383) (lf 483383) (lf 483383)) (lf 57730333745221)) (node (node (lf 96216999387275) (lf 1013431976714764448) (lf 96216999387275) (lf 96216999387275)) (node (lf 123708011454621) (lf 3162371) (lf 123708011454621) (lf 123708011454621)) (node (lf 66524279021593) (lf 3473789) (lf 66524279021593) (lf 66524279021593)) (lf 14832738501)) (node (node (lf 10182981059645284720644) (lf 8255266891) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 57727112241161) (lf 3440925) (lf 57727112241161) (lf 57727112241161)) (lf 106115557187757) (lf 8855446076609772716176))) (node (node (node (lf 22541129293829) (lf 123709622395033) (lf 22541129293829) (lf 22541129293829)) (node (lf 50029859676187) (lf 139104933028053) (lf 50029859676187) (lf 50029859676187)) (node (lf 11142328850567594852366) (lf 3162439) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 11953940565910847266820)) (node (node (lf 42333143965709) (lf 9298167940976811278492) (lf 42333143965709) (lf 42333143965709)) (node (lf 34636696870935) (lf 1135045110511911098) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685090997) (lf 3342691) (lf 12685090997) (lf 12685090997)) (lf 7969930299079227113608)) (node (node (lf 7600770206283894702214) (lf 7852564517) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 29140078338053) (lf 3457285) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115288604825) (lf 1572928) (lf 106115288604825) (lf 106115288604825)) (lf 12322848423038629232654)) (node (node (lf 17044108140551) (lf 16175161517) (lf 17044108140551) (lf 17044108140551)) (node (lf 101716705222793) (lf 3260711) (lf 101716705222793) (lf 101716705222793)) (lf 7084401006900703232156) (lf 5704818709)))) (node (node (node (node (lf 4630618117) (lf 5839052823) (lf 4630618117) (lf 4630618117)) (node (lf 819742003801809030) (lf 1957999) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 96218878664843) (lf 3359023) (lf 96218878664843) (lf 96218878664843)) (lf 106115691372719)) (node (node (lf 110512261111941) (lf 14832853147) (lf 110512261111941) (lf 110512261111941)) (node (lf 120409073868939) (lf 16712130743) (lf 120409073868939) (lf 120409073868939)) (node (lf 8781505959233624260750) (lf 3539277) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 56629748359175)) (node (node (lf 112711552835717) (lf 15101321423) (lf 112711552835717) (lf 112711552835717)) (node (lf 105014032031895) (lf 16846348479) (lf 105014032031895) (lf 105014032031895)) (node (lf 93696104730989123407757334) (lf 3457393) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 129207314784459)) (node (node (lf 97316510998665) (lf 16040911047) (lf 97316510998665) (lf 97316510998665)) (node (lf 56628003282983) (lf 3440913) (lf 56628003282983) (lf 56628003282983)) (lf 12819325099) (lf 8781650092566125297806))) (node (node (node (lf 1105927) (lf 53332287348761) (lf 1105927) (lf 1105927)) (node (lf 10330573028832560988180) (lf 16175194319) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1351104630041640972) (lf 3408183) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 4362592313)) (node (node (lf 2885804043) (lf 53332555767837) (lf 2885804043) (lf 2885804043)) (node (lf 10478020865789331144716) (lf 8121032761) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 132503030833297) (lf 3359063) (lf 132503030833297) (lf 132503030833297)) (lf 127007486173319)) (node (node (lf 43432789811215) (lf 123710025212121) (lf 43432789811215) (lf 43432789811215)) (node (lf 123705863954589) (lf 8389599297) (lf 123705863954589) (lf 123705863954589)) (node (lf 31339772715033) (lf 3424633) (lf 31339772715033) (lf 31339772715033)) (lf 1495245658989871116)) (node (node (lf 15944596496389) (lf 66527500738601) (lf 15944596496389) (lf 15944596496389)) (node (lf 127005875364007) (lf 3408153) (lf 127005875364007) (lf 127005875364007)) (lf 68723839311925) (lf 132506252353741))) (node (node (node (lf 11208417415) (lf 136904298930391) (lf 11208417415) (lf 11208417415)) (node (lf 119307817394313) (lf 132507191877809) (lf 119307817394313) (lf 119307817394313)) (node (lf 34637770743847) (lf 3350935) (lf 34637770743847) (lf 34637770743847)) (lf 869299194305052832)) (node (node (lf 7453250302387237781643) (lf 123709890928845) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 121508719763613) (lf 1702428837122228282) (lf 121508719763613) (lf 121508719763613)) (node (lf 1532087) (lf 3375457) (lf 1532087) (lf 1532087)) (lf 12101532535098123534404)) (node (node (lf 113809185431687) (lf 843877) (lf 113809185431687) (lf 113809185431687)) (node (lf 123708011454609) (lf 3227907) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288719529) (lf 3211649) (lf 106115288719529) (lf 106115288719529)) (lf 8117504253868195217548)) (node (node (lf 117108525703317) (lf 1958123) (lf 117108525703317) (lf 117108525703317)) (node (lf 57728185999369) (lf 3359007) (lf 57728185999369) (lf 57728185999369)) (lf 139100906021037) (lf 185823505596500))) (node (node (node (lf 40134925950981) (lf 8265118743802991411352) (lf 40134925950981) (lf 40134925950981)) (node (lf 32437673615371) (lf 136905641074869) (lf 32437673615371) (lf 32437673615371)) (node (lf 97318524477583) (lf 3342663) (lf 97318524477583) (lf 97318524477583)) (lf 112713432342661)) (node (node (lf 42334217674757) (lf 53332690034767) (lf 42334217674757) (lf 42334217674757)) (node (lf 52231030431771) (lf 8389566557) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058213) (lf 3539301) (lf 12685058213) (lf 12685058213)) (lf 972891882211803272)) (node (node (lf 1187857) (lf 1876165) (lf 1187857) (lf 1187857)) (node (lf 10773348927599370608644) (lf 3547567) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7084382990303170461848) (lf 1835104) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 114912858300615)) (node (node (lf 47830433718279) (lf 16980517093) (lf 47830433718279) (lf 47830433718279)) (node (lf 828755251310133384) (lf 3408169) (lf 828755251310133384) (lf 828755251310133384)) (lf 9298010295745849426076) (lf 14564368581))))) (node (node (node (node (node (lf 90119) (lf 14832803989) (lf 90119) (lf 90119)) (node (lf 10256777044239291973655) (lf 16174915757) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 25841543503883) (lf 3162411) (lf 25841543503883) (lf 25841543503883)) (lf 35738356211759)) (node (node (lf 84122371432583) (lf 6241869899) (lf 84122371432583) (lf 84122371432583)) (node (lf 10404369013426366930954) (lf 1117027413064843444) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 105015105904807) (lf 3490121) (lf 105015105904807) (lf 105015105904807)) (lf 117111747289221)) (node (node (lf 95118293049483) (lf 52232909873183) (lf 95118293049483) (lf 95118293049483)) (node (lf 10551960982613777399830) (lf 139105067245757) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16443154581) (lf 3539303) (lf 16443154581) (lf 16443154581)) (lf 58829979623499)) (node (node (lf 149534722342924) (lf 1892455) (lf 149534722342924) (lf 149534722342924)) (node (lf 125906229469349) (lf 3457287) (lf 125906229469349) (lf 125906229469349)) (lf 4094124075) (lf 122609439695047))) (node (node (node (lf 9463472261) (lf 14564384919) (lf 9463472261) (lf 9463472261)) (node (lf 13745439023113) (lf 62129856700463) (lf 13745439023113) (lf 13745439023113)) (node (lf 129205167055019) (lf 3522863) (lf 129205167055019) (lf 129205167055019)) (lf 12953575583)) (node (node (lf 6198790635083801870468) (lf 14698504347) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1286173) (lf 16577781943) (lf 1286173) (lf 1286173)) (node (lf 106114751783081) (lf 3490127) (lf 106114751783081) (lf 106114751783081)) (lf 12027736550504854519879)) (node (node (lf 7527046286980976582794) (lf 14967070879) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 122606218043535) (lf 16577847487) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292327) (lf 3195253) (lf 12819292327) (lf 12819292327)) (lf 1053955576194228362)) (node (node (lf 97317584773257) (lf 1108016365720617126) (lf 97317584773257) (lf 97317584773257)) (node (lf 56628540203047) (lf 3195157) (lf 56628540203047) (lf 56628540203047)) (lf 16845856923) (lf 132505178595533))) (node (node (node (lf 2617434119) (lf 66526963769429) (lf 2617434119) (lf 2617434119)) (node (lf 101715094462613) (lf 131407411798191) (lf 101715094462613) (lf 101715094462613)) (node (lf 95119232770189) (lf 3178809) (lf 95119232770189) (lf 95119232770189)) (lf 106115691421857)) (node (node (lf 80396297311661228071944203) (lf 51132995575837) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10478164998020038557708) (lf 136905775325369) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 7084346957107568115856) (lf 3211609) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1646665)) (node (node (lf 25840603750407) (lf 123710025113761) (lf 25840603750407) (lf 25840603750407)) (node (lf 123705863954577) (lf 8121098305) (lf 123705863954577) (lf 123705863954577)) (node (lf 66524816023605) (lf 3219847) (lf 66524816023605) (lf 66524816023605)) (lf 121509793849541)) (node (node (lf 46732801155093) (lf 66527500509225) (lf 46732801155093) (lf 46732801155093)) (node (lf 1035927981531652230) (lf 3162395) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 68723570810925) (lf 132505178546321))) (node (node (node (lf 13745036271623) (lf 123709622493385) (lf 13745036271623) (lf 13745036271623)) (node (lf 7969822190145161576596) (lf 68727597867061) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34637770711055) (lf 3506497) (lf 34637770711055) (lf 34637770711055)) (lf 55530505183301)) (node (node (lf 24740957888523) (lf 139103322218653) (lf 24740957888523) (lf 24740957888523)) (node (lf 8117288054694580748428) (lf 16980598971) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3825639445) (lf 3514795) (lf 3825639445) (lf 3825639445)) (lf 119310502125765)) (node (node (lf 113810124955787) (lf 1925349) (lf 113810124955787) (lf 113810124955787)) (node (lf 8265006124671490523280) (lf 3318163) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 136901614297241) (lf 1179664) (lf 136901614297241) (lf 136901614297241)) (lf 61029271330891)) (node (node (lf 117108525670533) (lf 16040943819) (lf 117108525670533) (lf 117108525670533)) (node (lf 10920940896786378424328) (lf 3522847) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 106115557073053) (lf 1744981)))) (node (node (node (node (lf 1138823) (lf 9003002018649834291348) (lf 1138823) (lf 1138823)) (node (lf 100615985504407) (lf 16980222125) (lf 100615985504407) (lf 100615985504407)) (node (lf 58826892337163) (lf 3326251) (lf 58826892337163) (lf 58826892337163)) (lf 34638307647519)) (node (node (lf 110511187370119) (lf 8255135819) (lf 110511187370119) (lf 110511187370119)) (node (lf 120407194837147) (lf 65427854778423) (lf 120407194837147) (lf 120407194837147)) (node (lf 131404458746023) (lf 3293515) (lf 131404458746023) (lf 131404458746023)) (lf 1026937276964839556)) (node (node (lf 95117487743109) (lf 12913148743045081579550) (lf 95117487743109) (lf 95117487743109)) (node (lf 105014166282395) (lf 16980549853) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825655847) (lf 3441003) (lf 3825655847) (lf 3825655847)) (lf 58829174300683)) (node (node (lf 97316511015053) (lf 7986864231) (lf 97316511015053) (lf 97316511015053)) (node (lf 1026919682631073957) (lf 3457291) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 3959775259) (lf 131405532717199))) (node (node (node (lf 10000375941) (lf 16577650887) (lf 10000375941) (lf 10000375941)) (node (lf 48929945346057) (lf 13503516619794991923246) (lf 48929945346057) (lf 48929945346057)) (node (lf 1053944579064422538) (lf 3277107) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 105015642808479)) (node (node (lf 7379454317793767399558) (lf 53332555817037) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33537051025421) (lf 2039929) (lf 33537051025421) (lf 33537051025421)) (node (lf 132504104607919) (lf 3227987) (lf 132504104607919) (lf 132504104607919)) (lf 127007486189767)) (node (node (lf 17043571204107) (lf 14966972575) (lf 17043571204107) (lf 17043571204107)) (node (lf 8191210140627843104918) (lf 137455464202430) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16577388711) (lf 3342709) (lf 16577388711) (lf 16577388711)) (lf 51132458688581)) (node (node (lf 6493974569610265067656) (lf 66527500755017) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 10847144912192706764806) (lf 3326229) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 35738222026781) (lf 114912858284177))) (node (node (node (lf 9597689991) (lf 66526426865689) (lf 9597689991) (lf 9597689991)) (node (lf 119307280507017) (lf 16040714415) (lf 119307280507017) (lf 119307280507017)) (node (lf 11879686309) (lf 3391803) (lf 11879686309) (lf 11879686309)) (lf 106115557171377)) (node (node (lf 13624254603) (lf 105181121517887267174711324) (lf 13624254603) (lf 13624254603)) (node (lf 103914386186389) (lf 1121531563521802424) (lf 103914386186389) (lf 103914386186389)) (node (lf 8855301943827363070096) (lf 3244381) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 57730333745223)) (node (node (lf 81605370651179753903570950) (lf 123709622460577) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 123705863938201) (lf 1729450434685042752) (lf 123705863938201) (lf 123705863938201)) (node (lf 35737953443865) (lf 3342715) (lf 35737953443865) (lf 35737953443865)) (lf 14027432133)) (node (node (lf 10182836931263069331460) (lf 1925227) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 57727112241189) (lf 3326235) (lf 57727112241189) (lf 57727112241189)) (lf 95509714830349899919687724) (lf 8855378520966094717072))) (node (node (node (lf 40133852209159) (lf 119311307448473) (lf 40133852209159) (lf 40133852209159)) (node (lf 1269787) (lf 13724918087123332661300) (lf 1269787) (lf 1269787)) (node (lf 11142112669538808283150) (lf 3260741) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 55531042086981)) (node (node (lf 24740152582149) (lf 139103053652125) (lf 24740152582149) (lf 24740152582149)) (node (lf 8117414157133615890572) (lf 16846250203) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 3557072917) (lf 3228003) (lf 3557072917) (lf 3557072917)) (lf 119310502109321)) (node (node (lf 113811198697607) (lf 7852597349) (lf 113811198697607) (lf 113811198697607)) (node (lf 55528357437477) (lf 3416479) (lf 55528357437477) (lf 55528357437477)) (node (lf 101716973658265) (lf 1376296) (lf 101716973658265) (lf 101716973658265)) (lf 52232104501263)) (node (node (lf 954862087250813060) (lf 15772246187) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716168335497) (lf 3309861) (lf 101716168335497) (lf 101716168335497)) (lf 139100905971885) (lf 6241820741)))) (node (node (node (node (lf 2483101701) (lf 6376054855) (lf 2483101701) (lf 2483101701)) (node (lf 118209782161559) (lf 1135039063197843628) (lf 118209782161559) (lf 118209782161559)) (node (lf 10994736881380184383498) (lf 3457325) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 106115691405487)) (node (node (lf 110510650499205) (lf 14967087323) (lf 110510650499205) (lf 110510650499205)) (node (lf 102815008776331) (lf 1684411688424226870) (lf 102815008776331) (lf 102815008776331)) (node (lf 8781442908838841073806) (lf 3440973) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 43435608825863)) (node (node (lf 112711552868493) (lf 123710025162959) (lf 112711552868493) (lf 112711552868493)) (node (lf 105014166282383) (lf 1139548161054572732) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228309015) (lf 3375473) (lf 4228309015) (lf 4228309015)) (lf 120410416455883)) (node (node (lf 97317584773263) (lf 6912794663) (lf 97317584773263) (lf 97317584773263)) (node (lf 1368103) (lf 3244303) (lf 1368103) (lf 1368103)) (lf 12685107371) (lf 8781650092566125297862))) (node (node (node (lf 13221666949) (lf 1777753) (lf 13221666949) (lf 13221666949)) (node (lf 48932092846101) (lf 16175194343) (lf 48932092846101) (lf 48932092846101)) (node (lf 33538124849165) (lf 3424565) (lf 33538124849165) (lf 33538124849165)) (lf 7084410014100092207262)) (node (node (lf 1812045835) (lf 68725718605853) (lf 1812045835) (lf 1812045835)) (node (lf 51129237020685) (lf 8121131097) (lf 51129237020685) (lf 51129237020685)) (node (lf 132503030833321) (lf 3391829) (lf 132503030833321) (lf 132503030833321)) (lf 127007083520135)) (node (node (lf 25839664226311) (lf 6510338137) (lf 25839664226311) (lf 25839664226311)) (node (lf 88521357631641) (lf 1126035162746568894) (lf 88521357631641) (lf 88521357631641)) (node (lf 35737953558569) (lf 3277175) (lf 35737953558569) (lf 35737953558569)) (lf 1495245658989871172)) (node (node (lf 7674638256168252850312) (lf 62129454227529) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 127005338443943) (lf 3293463) (lf 127005338443943) (lf 127005338443943)) (lf 68723570860061) (lf 123709085556937))) (node (node (node (lf 10134610055) (lf 66526426767385) (lf 10134610055) (lf 10134610055)) (node (lf 119307280490633) (lf 202317723713640) (lf 119307280490633) (lf 119307280490633)) (node (lf 11611185293) (lf 3211583) (lf 11611185293) (lf 11611185293)) (lf 7121298999747529801888)) (node (node (lf 11476885643) (lf 139103053766861) (lf 11476885643) (lf 11476885643)) (node (lf 121508719730843) (lf 2056315) (lf 121508719730843) (lf 121508719730843)) (node (lf 168229171806260) (lf 3277151) (lf 168229171806260) (lf 168229171806260)) (lf 48933166948361)) (node (node (lf 113809185431691) (lf 1013431976714698912) (lf 113809185431691) (lf 113809185431691)) (node (lf 106113677861009) (lf 3187075) (lf 106113677861009) (lf 106113677861009)) (node (lf 94300641436780481776877608) (lf 3506557) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 121509793800333)) (node (node (lf 10182981059645553156100) (lf 8255266859) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 31338833158153) (lf 3473693) (lf 31338833158153) (lf 31338833158153)) (lf 106115557187741) (lf 712789))) (node (node (node (lf 40133315338245) (lf 136904298930329) (lf 40133315338245) (lf 40133315338245)) (node (lf 32437539397643) (lf 139104933028021) (lf 32437539397643) (lf 32437539397643)) (node (lf 11142328850567594819598) (lf 3211591) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 11953940565911115702276)) (node (node (lf 42334217707533) (lf 9298154428528259072156) (lf 42334217707533) (lf 42334217707533)) (node (lf 52228882915351) (lf 2072701) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416622757) (lf 3391845) (lf 12416622757) (lf 12416622757)) (lf 936859236700815496)) (node (node (lf 7600842263877932630150) (lf 6778560549) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 55528894341157) (lf 3482023) (lf 55528894341157) (lf 55528894341157)) (node (lf 136902151184553) (lf 1638472) (lf 136902151184553) (lf 136902151184553)) (lf 12322920480632667160590)) (node (node (lf 30238650343447) (lf 16980467917) (lf 30238650343447) (lf 30238650343447)) (node (lf 6789194545579406164104) (lf 3309863) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9298023808194401697964) (lf 7852433429)))) (node (node (node (node (lf 2483200005) (lf 103367511432038939215052822) (lf 2483200005) (lf 2483200005)) (node (lf 963857191877664902) (lf 62129856929871) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 129204361732267) (lf 3408175) (lf 129204361732267) (lf 129204361732267)) (lf 106115691372703)) (node (node (lf 92919001391241) (lf 14967070923) (lf 92919001391241) (lf 92919001391241)) (node (lf 837756402579759242) (lf 136905775440087) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 97318524526761) (lf 3359055) (lf 97318524526761) (lf 97318524526761)) (lf 56630687948871)) (node (node (lf 112711552966797) (lf 123710025097375) (lf 112711552966797) (lf 112711552966797)) (node (lf 122606218076311) (lf 16846282975) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819308727) (lf 3482023) (lf 12819308727) (lf 12819308727)) (lf 129207314800843)) (node (node (lf 114908697043081) (lf 16040911015) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239321546759) (lf 3457297) (lf 30239321546759) (lf 30239321546759)) (lf 12819325083) (lf 8781650092566125265038))) (node (node (node (lf 1543577607) (lf 66526426882121) (lf 1543577607) (lf 1543577607)) (node (lf 84628054252196339615170568) (lf 16175194287) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1351112876580225036) (lf 3424567) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 4362575929)) (node (node (lf 5033287691) (lf 68725987057741) (lf 5033287691) (lf 5033287691)) (node (lf 10478164980977407000588) (lf 8120901689) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106114751733905) (lf 3408215) (lf 106114751733905) (lf 106114751733905)) (lf 963883583378350214)) (node (node (lf 43433863553039) (lf 123710025212113) (lf 43433863553039) (lf 43433863553039)) (node (lf 88521357598865) (lf 8389533793) (lf 88521357598865) (lf 88521357598865)) (node (lf 66524279136297) (lf 3449251) (lf 66524279136297) (lf 66524279136297)) (lf 12249052438445024641036)) (node (node (lf 29139004497941) (lf 57731139051561) (lf 29139004497941) (lf 29139004497941)) (node (lf 127005338427527) (lf 3424537) (lf 127005338427527) (lf 127005338427527)) (lf 35738221912093) (lf 123709085556881))) (node (node (node (lf 13355901063) (lf 123709622509721) (lf 13355901063) (lf 13355901063)) (node (lf 119309428072601) (lf 16174948529) (lf 119309428072601) (lf 119309428072601)) (node (lf 61026049810471) (lf 3375425) (lf 61026049810471) (lf 61026049810471)) (lf 869299194036617376)) (node (node (lf 1155085) (lf 139103322218709) (lf 1155085) (lf 1155085)) (node (lf 103914386137229) (lf 1702428837122097210) (lf 103914386137229) (lf 103914386137229)) (node (lf 12483739828) (lf 3408225) (lf 12483739828) (lf 12483739828)) (lf 12101460469257547055112)) (node (node (lf 96217938927759) (lf 876645) (lf 96217938927759) (lf 96217938927759)) (node (lf 7084274890716363292816) (lf 3252619) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288719513) (lf 3244417) (lf 106115288719513) (lf 106115288719513)) (lf 1695823)) (node (node (lf 99516071190661) (lf 2056427) (lf 99516071190661) (lf 99516071190661)) (node (lf 10920724715757726105608) (lf 3408159) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 139100906021021) (lf 1761493))) (node (node (node (lf 22541666230281) (lf 9150593986187843240088) (lf 22541666230281) (lf 22541666230281)) (node (lf 50029859659787) (lf 139104664461493) (lf 50029859659787) (lf 50029859659787)) (node (lf 131403519221927) (lf 3375433) (lf 131403519221927) (lf 131403519221927)) (lf 125908377215173)) (node (node (lf 42334217805837) (lf 53332690034719) (lf 42334217805837) (lf 42334217805837)) (node (lf 52228882882575) (lf 8389369917) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685058197) (lf 3359079) (lf 12685058197) (lf 12685058197)) (lf 1663051)) (node (node (lf 9346855575561) (lf 1876133) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517413531813) (lf 3358983) (lf 99517413531813) (lf 99517413531813)) (node (lf 9150449853405433594024) (lf 1966192) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 131405666967755)) (node (node (lf 47832447000599) (lf 16175112397) (lf 47832447000599) (lf 47832447000599)) (node (lf 828759099802173576) (lf 3424553) (lf 828759099802173576) (lf 828759099802173576)) (lf 9298023808193998979228) (lf 16443449557))))) (node (node (node (node (node (lf 141837671120900) (lf 16443416773) (lf 141837671120900) (lf 141837671120900)) (node (lf 10256777044238889312262) (lf 16980418765) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 58827026571307) (lf 3244331) (lf 58827026571307) (lf 58827026571307)) (lf 35738356211743)) (node (node (lf 92918464454791) (lf 6241869851) (lf 92918464454791) (lf 92918464454791)) (node (lf 10404369013426501148682) (lf 1135041811574325428) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 131403384971431) (lf 3539273) (lf 131403384971431) (lf 131403384971431)) (lf 125907840311429)) (node (node (lf 112710479093899) (lf 52232641437727) (lf 112710479093899) (lf 112710479093899)) (node (lf 10551960982613777399822) (lf 16980599005) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9002857885867424645268) (lf 3178857) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 50032947060747)) (node (node (lf 149534722342920) (lf 7449944167) (lf 149534722342920) (lf 149534722342920)) (node (lf 125905424130181) (lf 3490055) (lf 125905424130181) (lf 125905424130181)) (lf 4094124059) (lf 131405532717255))) (node (node (node (lf 10000343173) (lf 14967038151) (lf 10000343173) (lf 10000343173)) (node (lf 31337759301653) (lf 61030076637231) (lf 31337759301653) (lf 31337759301653)) (node (lf 1053944579064430763) (lf 3162419) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 105015911243935)) (node (node (lf 7379382255801213173892) (lf 16846119067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15944730714125) (lf 16577650871) (lf 15944730714125) (lf 15944730714125)) (node (lf 97318524493969) (lf 3539279) (lf 97318524493969) (lf 97318524493969)) (lf 12027736550504451858438)) (node (node (lf 7527046286980775231620) (lf 14967038159) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 122608365592727) (lf 16577716415) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819292311) (lf 3228021) (lf 12819292311) (lf 12819292311)) (lf 1053962173263995018)) (node (node (lf 114909770817673) (lf 66528037642343) (lf 114909770817673) (lf 114909770817673)) (node (lf 56628003266567) (lf 3227925) (lf 56628003266567) (lf 56628003266567)) (lf 9224227824150619963546) (lf 114912858316945))) (node (node (node (lf 4764917767) (lf 53332287332377) (lf 4764917767) (lf 4764917767)) (node (lf 119307280507029) (lf 16040911055) (lf 119307280507029) (lf 119307280507029)) (node (lf 11611234469) (lf 3211577) (lf 11611234469) (lf 11611234469)) (lf 106115691389105)) (node (node (lf 9597722763) (lf 68725718556701) (lf 9597722763) (lf 9597722763)) (node (lf 88521223397525) (lf 136905641107641) (lf 88521223397525) (lf 88521223397525)) (node (lf 8855301943827497320616) (lf 3359067) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 48933166964805)) (node (node (lf 43432789794823) (lf 123709890961617) (lf 43432789794823) (lf 43432789794823)) (node (lf 123708011454623) (lf 8120967233) (lf 123708011454623) (lf 123708011454623)) (node (lf 31339638497305) (lf 3244411) (lf 31339638497305) (lf 31339638497305)) (lf 13758980293)) (node (node (lf 29139004465157) (lf 108807751488355205487820840) (lf 29139004465157) (lf 29139004465157)) (node (lf 1384489) (lf 3244315) (lf 1384489) (lf 1384489)) (lf 68723570810909) (lf 132506252353681))) (node (node (node (lf 22541129293831) (lf 136904298930389) (lf 22541129293831) (lf 22541129293831)) (node (lf 7969822186296669536392) (lf 13724936103172250566740) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 61027123585063) (lf 3522881) (lf 61027123585063) (lf 61027123585063)) (lf 42336097181701)) (node (node (lf 42333143932939) (lf 139103053717709) (lf 42333143932939) (lf 42333143932939)) (node (lf 8117414157133615939732) (lf 139105067163867) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7852204085) (lf 3539297) (lf 7852204085) (lf 7852204085)) (lf 110514274869385)) (node (node (lf 113811198697611) (lf 1925351) (lf 113811198697611) (lf 113811198697611)) (node (lf 1351717) (lf 3326211) (lf 1351717) (lf 1351717)) (node (lf 106115288703145) (lf 1245208) (lf 106115288703145) (lf 106115288703145)) (lf 52232104534031)) (node (node (lf 117110136348821) (lf 16040943787) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318121824421) (lf 3178789) (lf 97318121824421) (lf 97318121824421)) (lf 139101174472877) (lf 5973385285)))) (node (node (node (node (lf 9262121092) (lf 1761367) (lf 9262121092) (lf 9262121092)) (node (lf 118208171548823) (lf 1135039063198040268) (lf 118208171548823) (lf 118208171548823)) (node (lf 32438747488267) (lf 3375405) (lf 32438747488267) (lf 32438747488267)) (lf 11732417495893935570990)) (node (node (lf 110512261111943) (lf 6107521051) (lf 110512261111943) (lf 110512261111943)) (node (lf 102814874558603) (lf 1684412239321022550) (lf 102814874558603) (lf 102814874558603)) (node (lf 131403384938639) (lf 3342667) (lf 131403384938639) (lf 131403384938639)) (lf 1630279)) (node (node (lf 112709673787525) (lf 123710025195727) (lf 112709673787525) (lf 112709673787525)) (node (lf 122606352326811) (lf 16980549821) (lf 122606352326811) (lf 122606352326811)) (node (lf 3825655831) (lf 3211631) (lf 3825655831) (lf 3825655831)) (lf 58829979607051)) (node (node (lf 88520417992841) (lf 7449927751) (lf 88520417992841) (lf 88520417992841)) (node (lf 1026915284316102788) (lf 3490059) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8254873627) (lf 131406606491847))) (node (node (node (lf 11074117765) (lf 14430036119) (lf 11074117765) (lf 11074117765)) (node (lf 48932092846103) (lf 16175194347) (lf 48932092846103) (lf 48932092846103)) (node (lf 1417261) (lf 3309875) (lf 1417261) (lf 1417261)) (lf 12819292335)) (node (node (lf 7379454317793767399556) (lf 53332555816989) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 51129237069837) (lf 8121147481) (lf 51129237069837) (lf 51129237069837)) (node (lf 132503030849681) (lf 3277139) (lf 132503030849681) (lf 132503030849681)) (lf 113812943986823)) (node (node (lf 25839664226315) (lf 8265145767599913156766) (lf 25839664226315) (lf 25839664226315)) (node (lf 8191210140627843104910) (lf 137455464071358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16577388695) (lf 3162487) (lf 16577388695) (lf 16577388695)) (lf 42336231399437)) (node (node (lf 7674566190327676371080) (lf 66527500754985) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 10847144912193109417990) (lf 3162391) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 68723839311931) (lf 132506252353743))) (node (node (node (lf 10134560903) (lf 66526963769417) (lf 10134560903) (lf 10134560903)) (node (lf 119309428007063) (lf 8855513644349823500462) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685025453) (lf 3473723) (lf 12685025453) (lf 12685025453)) (lf 106115557171361)) (node (node (lf 10403045515) (lf 123709890977997) (lf 10403045515) (lf 10403045515)) (node (lf 121506572230805) (lf 1121531563521802424) (lf 121506572230805) (lf 121506572230805)) (node (lf 450613) (lf 3342685) (lf 450613) (lf 450613)) (lf 48933166964745)) (node (node (lf 81605370723245044522893318) (lf 1013431976714764496) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106113677893777) (lf 1729450434148171840) (lf 106113677893777) (lf 106113677893777)) (node (lf 66524816023593) (lf 3391869) (lf 66524816023593) (lf 66524816023593)) (lf 14832771277)) (node (node (lf 10182981046451145187332) (lf 7449960523) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 31338833174537) (lf 3375389) (lf 31338833174537) (lf 31338833174537)) (lf 95509714830349899919687708) (lf 8855446076609906966672))) (node (node (node (lf 40134925950983) (lf 136903762026649) (lf 40134925950983) (lf 40134925950983)) (node (lf 17044376608779) (lf 13724936101521842143284) (lf 17044376608779) (lf 17044376608779)) (node (lf 11142328850567594852390) (lf 3293509) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 46734412128261)) (node (node (lf 42332338626565) (lf 9298167940976811344076) (lf 42332338626565) (lf 42332338626565)) (node (lf 1302559) (lf 16846250171) (lf 1302559) (lf 1302559)) (node (lf 7852171285) (lf 3260771) (lf 7852171285) (lf 7852171285)) (lf 119311039013001)) (node (node (lf 113811198828687) (lf 7047258181) (lf 113811198828687) (lf 113811198828687)) (node (lf 55528894308389) (lf 3424517) (lf 55528894308389) (lf 55528894308389)) (node (lf 136901614280873) (lf 1409068) (lf 136901614280873) (lf 136901614280873)) (lf 61029271330831)) (node (node (lf 954862087519248516) (lf 16980517099) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716705222821) (lf 3326245) (lf 101716705222821) (lf 101716705222821)) (lf 139100905971869) (lf 6241820693)))) (node (node (node (node (lf 4630585349) (lf 7986733143) (lf 4630585349) (lf 4630585349)) (node (lf 118208171532423) (lf 1135035764260307116) (lf 118208171532423) (lf 118208171532423)) (node (lf 10994736881380318601226) (lf 3506477) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 106115691405471)) (node (node (lf 92919001325701) (lf 14832853195) (lf 92919001325701) (lf 92919001325701)) (node (lf 120407194820747) (lf 16712130791) (lf 120407194820747) (lf 120407194820747)) (node (lf 8781505959783715651726) (lf 3457357) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 56630687899719)) (node (node (lf 95118293049477) (lf 15101321431) (lf 95118293049477) (lf 95118293049477)) (node (lf 122606352326799) (lf 16846348527) (lf 122606352326799) (lf 122606352326799)) (node (lf 3691307031) (lf 3408241) (lf 3691307031) (lf 3691307031)) (lf 129206509478091)) (node (node (lf 114909770817679) (lf 108203214782563847118569510) (lf 114909770817679) (lf 114909770817679)) (node (lf 30239724216359) (lf 3375377) (lf 30239724216359) (lf 30239724216359)) (lf 12685107355) (lf 8191291231262545068174))) (node (node (node (lf 13221798021) (lf 53332287348809) (lf 13221798021) (lf 13221798021)) (node (lf 10330428896601853558792) (lf 132507192058063) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11068316684945203691532) (lf 3473717) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1581121)) (node (node (lf 5033271307) (lf 53332555767885) (lf 5033271307) (lf 5033271307)) (node (lf 51131384569877) (lf 66528305946681) (lf 51131384569877) (lf 51131384569877)) (node (lf 106114751766673) (lf 3424597) (lf 106114751766673) (lf 106114751766673)) (lf 127008023109831)) (node (node (lf 43431850270727) (lf 6510321753) (lf 43431850270727) (lf 43431850270727)) (node (lf 88521357631633) (lf 8389599345) (lf 88521357631633) (lf 88521357631633)) (node (lf 35737953558553) (lf 3309943) (lf 35737953558553) (lf 35737953558553)) (lf 12249052438445024641036)) (node (node (lf 7674638256168252833928) (lf 62129454227497) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127005875314855) (lf 3326231) (lf 127005875314855) (lf 127005875314855)) (lf 35738221977645) (lf 132505178579145))) (node (node (node (lf 11208351879) (lf 103972048106303450790821912) (lf 11208351879) (lf 11208351879)) (node (lf 119309428007061) (lf 16175194321) (lf 119309428007061) (lf 119309428007061)) (node (lf 6936768500368374268044) (lf 3277119) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 869299194305118384)) (node (node (lf 13624369291) (lf 121510733389981) (lf 13624369291) (lf 13624369291)) (node (lf 88521223348365) (lf 67627146502203) (lf 88521223348365) (lf 88521223348365)) (node (lf 1499317) (lf 3318163) (lf 1499317) (lf 1499317)) (lf 57729259970569)) (node (node (lf 87420906365063) (lf 1013431976446263456) (lf 87420906365063) (lf 87420906365063)) (node (lf 123705863905425) (lf 3195139) (lf 123705863905425) (lf 123705863905425)) (node (lf 94300641436780481776877592) (lf 3383707) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 13758931085)) (node (node (lf 86321931657349) (lf 7181262891) (lf 86321931657349) (lf 86321931657349)) (node (lf 57728185999397) (lf 3490077) (lf 57728185999397) (lf 57728185999397)) (lf 139101174472891) (lf 745557))) (node (node (node (lf 22541666164741) (lf 136903761928345) (lf 22541666164741) (lf 22541666164741)) (node (lf 50029725442059) (lf 136905641205973) (lf 50029725442059) (lf 50029725442059)) (node (lf 97318524510351) (lf 3260743) (lf 97318524510351) (lf 97318524510351)) (lf 117111747322053)) (node (node (lf 24740957888517) (lf 9298167940976408625308) (lf 24740957888517) (lf 24740957888517)) (node (lf 34636696870927) (lf 8389615677) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416622741) (lf 3457381) (lf 12416622741) (lf 12416622741)) (lf 972888033719779464)) (node (node (lf 7600842271574581174406) (lf 13134604255219358924836) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 55528357404677) (lf 3514795) (lf 55528357404677) (lf 55528357404677)) (node (lf 136902151184537) (lf 1671244) (lf 136902151184537) (lf 136902151184537)) (lf 12322920488879339945998)) (node (node (lf 47830836387863) (lf 16980467885) (lf 47830836387863) (lf 47830836387863)) (node (lf 828759099802173604) (lf 3326247) (lf 828759099802173604) (lf 828759099802173604)) (lf 9298023808194401697948) (lf 102762974726248130400518164)))) (node (node (node (node (lf 4630683653) (lf 14967054551) (lf 4630683653) (lf 4630683653)) (node (lf 963870386017198214) (lf 62129856929839) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 102815948431499) (lf 3440943) (lf 102815948431499) (lf 102815948431499)) (lf 12953575607)) (node (node (lf 110511187435657) (lf 16846151899) (lf 110511187435657) (lf 110511187435657)) (node (lf 981871590655615114) (lf 136905775440055) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106114751783085) (lf 3408207) (lf 106114751783085) (lf 106114751783085)) (lf 47834057990151)) (node (node (lf 6346382602072256233604) (lf 15101321375) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105014032031887) (lf 16846282943) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416639143) (lf 3506545) (lf 12416639143) (lf 12416639143)) (lf 120410416439435)) (node (node (lf 97317584773261) (lf 16577781959) (lf 97317584773261) (lf 97317584773261)) (node (lf 56628540153895) (lf 3490065) (lf 56628540153895) (lf 56628540153895)) (lf 16845889723) (lf 8781650092016033906830))) (node (node (node (lf 4764803079) (lf 48934106505241) (lf 4764803079) (lf 4764803079)) (node (lf 10330573028832560988168) (lf 132507191861423) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11068316684945203691532) (lf 3473719) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1441187619047702584)) (node (node (lf 2885902347) (lf 53332555702301) (lf 2885902347) (lf 2885902347)) (node (lf 10478164998020038606868) (lf 113643491687329514818043960) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 132504104607913) (lf 3424599) (lf 132504104607913) (lf 132504104607913)) (lf 1035941177416278150)) (node (node (lf 25840603750411) (lf 123710025212065) (lf 25840603750411) (lf 25840603750411)) (node (lf 106113677910169) (lf 8389533761) (lf 106113677910169) (lf 106113677910169)) (node (lf 66524279136281) (lf 3473785) (lf 66524279136281) (lf 66524279136281)) (lf 1495245658989821964)) (node (node (lf 46731190542357) (lf 66528037642313) (lf 46731190542357) (lf 46731190542357)) (node (lf 819750800968704134) (lf 3473689) (lf 819750800968704134) (lf 819750800968704134)) (lf 68723839311917) (lf 132505178579089))) (node (node (node (lf 13356032135) (lf 136903762043081) (lf 13356032135) (lf 13356032135)) (node (lf 119309428007049) (lf 132507124760752) (lf 119309428007049) (lf 119309428007049)) (node (lf 34637770743823) (lf 3408193) (lf 34637770743823) (lf 34637770743823)) (lf 869298094524989600)) (node (node (lf 15944059559947) (lf 123709890928797) (lf 15944059559947) (lf 15944059559947)) (node (lf 121508719730837) (lf 1702428286225432634) (lf 121508719730837) (lf 121508719730837)) (node (lf 1482805) (lf 3440993) (lf 1482805) (lf 1482805)) (lf 12101532526851584983048)) (node (node (lf 113810124972175) (lf 876647) (lf 113810124972175) (lf 113810124972175)) (node (lf 8264866511433774596240) (lf 3260675) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136902151184567) (lf 3277185) (lf 136902151184567) (lf 136902151184567)) (lf 52232104534087)) (node (node (lf 117108257235077) (lf 1925323) (lf 117108257235077) (lf 117108257235077)) (node (lf 10920940896786378440740) (lf 3440927) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 106115557138605) (lf 1794261))) (node (node (node (lf 40133852274697) (lf 9150562459341049888920) (lf 40133852274697) (lf 40133852274697)) (node (lf 50031738740763) (lf 139104664330421) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015240155279) (lf 3408201) (lf 105015240155279) (lf 105015240155279)) (lf 117111478853765)) (node (node (lf 86321394720907) (lf 53332690001999) (lf 86321394720907) (lf 86321394720907)) (node (lf 52231030431767) (lf 14020088513050675216444) (lf 52231030431767) (lf 52231030431767)) (node (lf 16443220149) (lf 3424615) (lf 16443220149) (lf 16443220149)) (lf 50033081294923)) (node (node (lf 1224988445433233416) (lf 16443547845) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 95119098552453) (lf 3383707) (lf 95119098552453) (lf 95119098552453)) (node (lf 9150449853405433594008) (lf 2031736) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 131405666967751)) (node (node (lf 30238650327047) (lf 16175112365) (lf 30238650327047) (lf 30238650327047)) (node (lf 828759099802157192) (lf 3457321) (lf 828759099802157192) (lf 828759099802157192)) (lf 1564735) (lf 14564368533))))))
set_option maxRecDepth 524288 in
private def p700168 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e466d8cdf16fe2dc45ed8bbd061208fc0958f00876b2a64184823f0296020c6b88d6d147a37d458383b516563c2e41389a49ddb3c1c4558eed1272376448182f505f636bc6bc863f1ada3bd463086ab16e235d45de8f09810608fa776cce316ee319431f86091dda35c2783ca990a6638745688acb103e2c0c5958eb5946a3ad2782ca99106a3c0e5868ac89e03018c0d84eff9d960a1477eccad1df734cc5e34ef98d561be277bca3b14bd3bd647c8a3b1dc6277c6c24ef38a6615346b680a10982370a6a0cd431a8139ee27585871cf53bc63e28d749ddf280c6b74eed8bfe2a6451e8b0716593b265aa85831d7b309c26a4e8989aa39ee6138c2b16aa2d745d18bc71cf60752588cd7b054e35a413681b901ba0b941718ebd1d922c442f285d50bc235bc07a8d7711d2235c74487e29dd713bc3fa81d517462d546138ca909aa09fc3ed4e8989ba360459c8d7f0abe2a8430f8e85103e3a22774cba91dcf36e40034ee590be1bc25f1cb7717c53b8e4938a3b0f293b8630381ff06113b7e3ed8edd9746350c6544a33947228cc76dc9ff12d13b66131852104d53b5e6a18c269dab114c1fb4ed3947228cc4b44ed19cc20a12767cd431789028e0518d6c9d9b35146684ecb9076211c3ed4ec98be223b46b78ec781ea35da762c83110520cb2761cacb10462b4a760cce11d7f34745ce4e919d222e72633cb7b18cd3af60dc80dd054e35a413682e31af6359458885e90baa17846c084dd167a2ce46be8d7f0986157c30f865c9d7701ac1cc823f1d730f8c75bcbbf17ff34745ff4ea995a235fa750cb5519521f6a588c1b901ba0a9c6b4826d05c60b946bd8d731d423aa46c088eb11b22c2c58887e3168e35fc5508acb1cb6207c5644eb5945e25a2759cac91afd3ac65698d7e9d5f355c60d4ead8126003a755cd811d532d046b94ea7978e3a966998c2a91df1f743f088ee9d4335ec6b981b901ba0a9c6b4826d1d420b8a68dcd1d1a353a8e6bc8a3b1af93a867128e9f9682360274ec5eb0bb2137274dc32d065e055c10f4e9984ca09ac02782209d2f319474acce519c53a4e68d8e919a3a318a747cc611d1b34f45de4e8b922e3a265978b3313c62bca743cb7b18053a165508ad09d07157410a8e8190ba099273fcd511a9d39f60e681cf09a239ee3eb82849cf3234c46f87e3043224641964095812a35d273bc61d041a157419682651ceb22543fc8e73903e1f8a738c091001d39be550856510c62b32736cd6d09820ff2735c51d09b939a604e8d6c9ccf1a543b94e6595322b42731c28503aa39865e28d431745397e5718e5d9c022b4272dc5230a3a2cba72cc4d909b615ea72bcb3f1b02245c71f4e558fc638fc46f8d810b8235a2729c65b0cbe185c30e856b09b93946728895712aa23447004e51922624647008e3f12b1393e4ab895511363802726c91b149a05843d8879c9c97115c6b74e4986ae09a2718ca9b1c621372723ca7314ea29c43f184dd1be2245c54c862f1665391658a8a751c5638563148e149c87245c7034e419b0e1ca406c849a9c532b8c7144e3f91ba23443f14e3d922e38ee54c8b2e9c5729c47158df115322cb271cc7c311ca0d446ca4e378f8621c437c4e35923638ce5268b309c6313cc5694a09941235ba6ffc5bd1bfe0dec6138d4317cd38be5958df114e22b22716c62915ca2cba715ca7314e21f8c6f88e2992222cc2713c91b0f62253a712c5ef0bba1372711c1f103720894710c2611acd387e70f8a711c3a2b246d189430b322cba70fcdf116662cb44a18b05159138765388aca9c37290c5708b2c9c3338044a08ae3165d380642d8e009c2f2cac5998ae51c2b18bc26e4e13962a2b4c5728da29c23180c31f4e0f837606fc6dd4e0d8cce198c6ddc0071b761f6a705c99b165638265818ac89c0f2a644194e0592aa256440f89111c01380e4708715129e2084700c8670fc537fe2dc85ad09a937f60ac8153001d37ee207813f08e537e6031807d00fe35b46ba84b514be27cc4ff8a051bd225a44cd899d0dea0fe43fd80370d1937de31f86091ae212bc6e94daf898236ba6fac9fb13de25a26f9cac307fd37c65218a4912d137be5ea8c159a3a30526f6c6fb0df219e433d89690d6a003a6f5c7b51b421bec37c894f0cee209c3f14de993b61bec37c897b1bcf266c4b44de58c4635c26f1c9391bc31cfc66e8ddf9aa2324a6eec1610361376e1b6843a9bb31ecc49c89031af1375e6c08dd5940235da6e9ca3d14bd3746200843c9b9f240c49c4dcd99e225826e5c40308e5372648d894e9b8f233c3f14dc593220eb26e1cdb514bd37064b984409b7f001c5b28b629b7b100c21b4d9f9b3e001c6ddccaf1b73344c5af4db7917e23044facd7713ea36026dac9db07fe0ff44be899d12d136ce2ad856709b936c659c8d811b5f27bc4fd8dad92d236ae51a8a5e9b5335445e84da797b6355c66d4da595a62b4453a8a9f09b9368e2b7856309b9368642c88650fc5367e45788bb0fb50d161a28d649b3b27f46bb4d9b835635926ccc7b70f5635dc3818d789b2f21c443a8d751ace020c1204d9590e225626c9c60311fa09fc18283070082081a6c8c52f041e2aaa6c7c80b0a0a2a126c6cd6d076a35c26c5c8fb11fe1f6a6c4c5330a9e0fee1fd8d6c9b0f034c3944d858f2a1e7406987269b071b8c36d803f0d51) (ReplayFast.packedGroup 6 0x17fc6bf8d691d120754284860d0a262e8c5d58f1d1ae22d545b284ad178a34ac32b82850aea22446b68aff07c625b45364a3b827204ec6b88d79095a28f43d58a5e8ba3018c03e807f1ada35d425f85751b861edc1ff8d7701ea35bc2f2837d1e42195a2c7ca1b14761ddc6bc4281803202d41538d7b0356073c6b48b110696359c19c8d6b1b02134c2c3858f0b163b741408187172e2e645ce8b7f16da2dd45ed8d4f19c2311c0038df70ba224e2623c1f3061224cc2e8c9011dd62bfa141c623095a2ccc32b8a9b1e390a0600c82a71af635a458881cf0696359c19c8d6b1dba163c2c384d1035602d409982f9000e2d4c6fb8b5512722e8c66e81d516da1fd46a78afe839f06ac0bd8b111af60a9c05a8019037203746b98b4916822d1c6be8d811afe0a04177836304463c6414180070266382473e8187172e2e745bf8b7517b633842e88c4709ca3c9c17d89390fde221c76881ce988f0a0c00381cd1d122e8c7708b5511fa2f1414245d1837235fc1778e7d044635a426881cd17462e945aa8b591952311c2e84e7d8076018c03380691ada35d42bc887715a2099c29788310441174613f858b0b1a134c2688133044635fc0dc826d030e3c9c5cb8b9d0a6615645bf8b75183633842e888f9120624046bc87db14761f947308d711cde0bac46c87e31532218c70b8a75159939be71285ef1e1939861cc846c8ba317443f789389c13088c141800702662d246be8b411b022d1c6bf81b904da35a441a89350fd6073c5d18ba516aa2d645e28ca9188e33142e882850fb2220442b8069030e2e5c5bf8bdb1dc23a2426f84e51e4e17fc3048d71147a382417588eb0fc62a645968ae5160639bc26e4e099c4a2a6c2b28ce3959a2c1459645d182661344269858b04fe1f6c100830917b62dfc5cb8c5d030e18fc033855885072d4c5ad8b5516ba2e8c5e38e7c850306ac6bd8b491afa2d046c08b471afe037413682a71ad22c4405a80191ad6174419a8d671e2e0a0c1408bc716ba2d6c656800700ca061c5cd8b9d16e22dd45de8ce119c6382431d823f0a2a07ec74481c50fb6221c44589389c130a0c1408bc716ba2d6c00380651e0e13947934ce3837220d411a8ecb1e4e22042ff8ce305d623ac3f18a99125638245974ce39e023892141cd6b09a2162c7308f251e0e08c4032863f000e31945ad8b7716ba338c5e3893911160a0a78bc2a71ad22c446b583351af62d246be81ab016a09b400c812b1e2e0a045e38b5d16b6001c01d8135026e35c46bc8633147a24b41998b330a5e20c410f4f079cc206e41368d691ad63c940c38f27173a14cc5ba8ce1127223e44458283178a2d545d181d50fca3c1c1758e25153618c45658b05165d39863f7888703aa39841414f17803202d41538d7b03562d246be8b411b022d1c6bf81b904da35a46b585d116220cd46b384d10b163c940be8f170c7e3ca4630888b16e20a0c5de8bc7047e2d740208f2d96b6001a78bcd7b168e35fc5a08d81169235f406e8f171aee03d46b785f105d63cae4758f0791b23c1c3f14f298c7e31846328b7116ee2ef4671823f127201046fb80069e2f35ec5a08d8116923c5a792c847046a08cc0ea8ba316aa2d4c0038f251e4f061c748ce910c7d3c9609a81371ae235e43198a3f125a2ccc54b8df49e472dd45ce81869e43186430f84dc9b8b11cc6e2846c9e3f1b8c36e89890d513b7642384d104fe075476e8eca9df7001c1428efb16b528c65188a3712d13c762ea85e109b92f365b48bcc9e3707d4184850b047d17466c082a71ad202d413681b901ba16a42c384eb05d60a044768bc51aee2d5407a8c510ba1233666688cc9e3336041538d6904da00640dc80dd0b52161c27582eb039a23b45d38d7716ba03d462985d09e2f28046be4f159a6632b2789c1fb047d39ee51e8e1509250ed62c5828483570a9c6b481b901ba09b41da82eb1af62c446b2834f1ae62d046c083491ace38945a48d7d1e022d1c6bf8a9b0bde0cdc6b580b5003206ac3f788871df224cc3ed81f71bee001c73d87bf0f661f146bb8d791aea1ccc3988691028e01b4788c7730dba3c3e64e8d5718f939ee2d48daf1ada1534035823f177a2dc4630863f0bfe18246b88a3d16122cb26fbc8870fde2d4c73d8b5a83572d046c08b491afa3c045a38d7f0b5237dc6ec81a70356065c3d987c519b6337c6718d791aea2dfc5b88b7712062f6c5de8c651e1e18ec1798609047e35c40418ef5076235b2787c63f0a66089c2a683091ada052c6b883b107f937de7808a9b0b5236bc6b6854d1bee24e447c89031af228ec5958b33160a14745654df799c62ddc6328df69e1b2a6c70b4f01906a214c6bf8a9b15a22b2428e8a71160a3ad45964ef9910e1fbc6548cad1cf72d545ae8ba3178e39ea77ace15147a1262776ca3d1ae127f64fe89689cf70a1426881d4876b2c441538d691aca0cdc6b5834f1ae60d246b38d7b016a006406e88ab16922d045a38d7d1b0235fc47588ed11b21f8c7828f071dda18e42c384eb1cf6135428481f51dea22ac6ec87b30f8a336c66f8d791aea2dfc5b8890317b62ef41da4ef5953235ac6d78d6d1dea12bc0d28d711df223e44818d7914762ccc5958ae50c693be649c8cdb19be2dfc5b88bdb177a0c2411f814b010635e46ba885f1df13bd678089031af23bd435b8df49e03)) (q (ReplayFast.packedGroup 6 0x327279dcd4316a5364e3018f3b1b261f6a79fc819040d3cf65028d7c9e77240410083049e731a5479bc6911c193cd61328e991e6714bc5684f2b9aee398e07e8eee8bfb398c04281b68bf317f426c85f8883b10746b84f2593c225a2783c1d512c22e8c782cd4319d11e5e3cb8d789e071fcc0ea4f018b222f746a88c4c9ce302147384e899d123a62775cd691af635cc5a48b41168e35f46c08f2b1afd39f673e8d669da3055c0074ead810e3ab2744c7f90fc53a165978b311332364273ec863041e099273ccc1b1aae3452732c6990dc1398e0d981b702a239c272fc533054f1fe44018ad282fb037415381ab02fa35a40dc826d06a60b9447288df11a61f8c1718f1d0bc217d270fce010abe3a122facf21154e28ea16dc3530c3a39e20e7ce9d1add05f60e78d7303560a9c6b480b504da00640dc80dd1cfa3c9419d8d6b1c3e05f4175894b127e234c47288e311be36046bb87e316762cfc07a8d7f1afa35bc54c8df905b617d42ff86091dda2cca2facf27030e161c2758b9717363a245bf8b7103ea2f6c5de8309047e222c3f58e6285b704ac09c813b1ae235e451e879b16662cac31489e915e505f61538d691ae6073c0be8d7f16762d146c08d7d0be235bc07a8dd482fb0a9c6b480dd037209b40d58d731e4a0b6c2d48e1f067635ac73e81cf02fa36042f88e251ade03d46bb8a9b0bea397c2ff82f30c120bdc6b8818717362dc45de823f106a2b245828e2a9cbf18fc7938c6517823c122fac07d00fe35b46ba85631e0d05f60d58d73039e39f41538d6901ba06e41368f25067635ac70f85a905b62cfc6be817d15ea02d400c8e5f0bfe162c30386091d1235c426f8a3d1cca35bc2fa80f505e23cc46bb4e658bb23a7454d8eea9cbf16a46b98e5f0f823c0272fcd730b5218fc62e8b7f17b6397c03f82251aea0c244388f029cbf35cc2d48f2685e316642c98b2c82fb04ec0be82f71af218fc3d78c6517820bc270fc0dd037209b41538d69035635cc7928e7d0a6615446bf8e1f05d6252446988df1cca1f8a70fc019016a0a9c73e8d730a6e150c74485830a9a35b42a88d7f1ad206ac06e81b904da3c940e78e1f1da236046b485511afe08c431d833b1ad6061c5cb8b7f17b6306c72f4ed19ae615446bf853315ea2cfc6be8ed11ade17d407a84ff1aee2b2c798ca9713fb27c44fe4f2f830e11cc794ceaf172d3b462a88ed11afd387e19d8d6b027204ec6b88d791e52360471285ef1536387a794cb3f1afa293425487af14bd3c9617282e311a6239446f8d810fc62cec7048d7e9e3335c4519ca3314bd3c5e4f989689e1b15447934f0790e22b42782c13b02fa35e43d182f09cbf35a47128a9b0a1217bc2998543044e15347448d6d0b1a387c6b8813908e60c2450d88f91cbe2caa70fce151c3d3c066ba807f1e4d2f066728bc09da317ac74e8a9b1da10bc6178813b1e0208fa781c8f9129d3c066bc88351b913bf666b8bca9dd728f45998b2d122227745794edd8276061a768c53315a22b2c4338979150d3b1e3e08d749cfb073c6b981ab054e35a413681b901ba359c1a682e505c6234c47288e311be1f8c6c08d7701ea35bc74e82151d021594588cb3b1afd073e1538d69035606e406e826d1aca0d4417288e51b0235cc58881ce9cd720d442a89570f8635d2704ce0115322b4451d8b5d89e6164c7354b1183560a9c6b481b901ba09b46b2835105ca23946c088df11a61f8c3e38b3b1afe245c70089569477245c59785991d15172e62e82819aae2f6a0e7cb3f1af906ae1538d69016a09b400c81b901ba35ec58881ab039e0d2c19c8d671ad60a042f482eb11d623b446c8d770fc603d46b78a3b1afa2d0c6bf8a991c122d74325849f096235c46b6813900fa061c2e58b9709ca089c29d8b7f1d122f6c60d858d0b160c2423988f914362cca5aecd69037209b42f482eb11d623643f18d7b067235ac1a58d671cfa01fc6ba885f16b939f66b485e90b9614cc32b8f2114ea3b0a704cd69037209b42f482eb11d623643f18d7b1afa2d0c7828d7e9bef2dfc5cb4b5d95323c0a51dc1ab05020a9c6b481b901ba09b40e785e905d623b46bb80f51ddd25b61428efd0fb5188e29885d19ada0ec46b8458f9272336c66f8b7f16e22f6c5de8f1a8503163c1538d690356073c588834b1ace35ec6c08b3d1afa2ce46bf85d103720a0419c8d6b016a00643118e8909ca172e2e5818717362e745b88b75177a338411f81f305ea001c6fb89388b9704cc1788007047e37dc5de8d3d0b95188e6b485d1016a09b406e850903ea3c7417588ab0b962dc45de823f0a66142c29d850d1ada12fc32b86231ae204e40c38b9716fe2f6c60d846d1e3611d44e8890311fa286c6bc828514be1e945e48d7716c203d460484148b972e6c66f818705f224e22c7c0b5054e35ec6b48b11039e0d2c6b381ab1b022cf46be8b391afe174406e81b904da0a0477f888f067235ac4288d75147608a449a88470c6e00640c38b9716fe2f6c64e83090b1e25b42d484eb05d63a240ea860d174e35c45ae84ad18a6297c2e5874f1d8d25b66bd8d81167a35f41538d69162206ac0e78b391afe24d419c8d6b0696359c4288d75147602d42e882811dfe061c5cb8b7f04522f6c1848b9b16e22ff45cc8b6d1a9e224411a8937108e00644b684ef15fd311e4f98eda92db) (ReplayFast.packedGroup 6 0x35dc6b28d6d04c2360416d87e112263a044a9895510ea21cc3d78d7f1aea27140408625156a229c5988b2f146a296c555855d0cb92ad63128d7910e635d441a891311020d1c6b28ab5065e082c106824f0256196432e8f1d095a35a40ba80f3119202c40c18b9917362db45b88c9319021cfc79c86e09d03244c1a3889911362ad41068f9310ea15dc4ab8e8109ba185c32e8a5b16613e4e3128e849d032ad4740856904160d1c4ab826b0f821ebc054800b0c4a0cbc32e84ad02e93a0e34887789d0315a41a384fd0c4a196255ac3470c4a0cb216dcd7704c20d1c48f8ab50fc62174107895311ea3cdc74081d9059e0b6c26e4e819d063a047c6c56909b93cde30b828b06592ad66b682611b02247c1a3886912a6255c45588df0f821ebc6b48d751f1a14cc2b4855d0aee13746bf8617156a196c2cb85991d0a0cb255ac9c50c2e359404080f31af212b425c8a5b1ae235bc598813d0b922b542d28183065e0cb45cc8b9b00aa05d45b68b710162324c6a78bfd19021cfc39d8aff07c61bfc55a83991e6e1b827c6c80504ca09ac10580a900160a9c3128e850cba19642cc84ad054205d41974f8b8dfe1c0c70643278c3a1972130c3471f1638fc130895912aa21a448987e284c30d1c13085690aba13742eb861714ba196a130c7af0f823e2c1a38f8f064e21a44a087e304c2083426e85e31f1909867c78f9304c23e5427e8f8c9f2b137430e865d065a0cc4256828d052e07bc00481749f273e3c7c685e309ba187432e832d066212b414b8f91809a05d27c6ca5d0cbd0c9e1a38f8f1c7e254c48987e3064e3e3413443279f1e083419384dd0bc619627c6c265004e076c0f080a9001a01347c64f8f8bae185c32c4f8d8542137430e83289f170d1c3ee87e110ba2464107895312ae23943e087af1f1609a41328027015207bc006804d09b20a841954f8b8ad2157426e85d70c2e196c1968331095a0a540ba8009009a07bc1314f89836606dc0a88eac91cf239c46a87e29f0f023404c800e9f0b2d945d54f838d52001c63a8d4516ad3e0626a8b65185d3dfe0408186986330c47a9c7db16d232ca00ccd7b00323d4a7becb611ef730b426a4eeb9dd631b27bcc4030b213d4e6b98a019ea628046bb4e9f9a662e9a500ca011d3d3bae5b08ba8826f04dc34a81870dba3aae7ac8b9a9cc735bc7318f52803335ec6b98f53003203d46b78d7b1cc635ca6dccdb909a9398e5a081cd9406360200cce631d5635cc0e68d651dd635ec00c8f529bbb129c6ee4f7794ea0df42f685069edf3dbc38c871710be37b27bac9011ec73b7c0ea4f51800e3d440ea4ed1852a169a3e2c1511da100662a68d6d046208d411384e50a6635ec0be8019140213046bb8dc30f8a1ecc6ba8d791ec635ac481863b060a280c5ed8d6f16fe03f463e8cdb1eea37625f2cb7b17c93d8e2a68d6d0a6613041fe8a011aee06e406e8f63066e0bb471283b71be92d9e0038b6916cd398e6b28d73039a3aac7758d7b1cc63d4a7b9cb5918e918b631684dc9ee313544b08c2d1ecf344c6774e638a9a35b40508d751d5a024c2a88d7f046208d411384e50a6635ec50084c11aee3dc46b58f730f66069c6bc8e63120605f400c81b901ba35a47b38bdb16fe31f466d89391eeb1fbc456873303aa1b745d186911d413dce52f8a0313f637d44ce899907ee2b2c53a83929ee315346b68a011aee3ab40dc80dd1e963d8a7b7c7190e2e1c546f68f6d90d61f8a7b5cb7519053da6319892d06613d2e19b8f4a9b73001c6dc8c2c9ecf0b9406780d503661ecc6bc890306060c140a585ff1b263d8624b8d709eab14bc10f4f4b85120b920e6cd73039a2d246bd409d813a129c7ae4f4996c6335c6784eed96e232043714dd590de29cc40641cd9afa3aac7758d73039a3752736c86f14e62b4a0e6cd7d1aca398c0e64d938c123bb20e6cf611ad6359c27285331af600640dc80dd1ad207341a482e505da2e8c71285f116aa14246b78b53175e309c65480e9000e3d546c9826b04c22094295852f0a4e39b46b3854f1afe21bc3f188a1114e2cba6c9c0e91ace05f400c80dd00c6027c04e8e711aea35b40678f4b1ae212bc0d987b31e9235e43f787311206051c34a8d930ee63d965f08ca39a3a328a7a5c4d5028a100c7308c1b18422dfc5ba8c7d17c20c047a58d93008e24d43f986dc9e931ecc6bc8903028e1a541838bdb17c22dfc5ba8cdb194637643b986ff1e913d866b38533037203747b08f639cc635a27b0c33d05ca3d5c1764eab9d5635ea7afc33d02be06ba7aec33d02ba06b22fec33d0bf9364e6c984d49e633cc45994f5b99be3d6669e8c809eaf165c1a48289051a39c413582610416083c106800f0fc613743fd84fb00713d56285860309a938ee2ff86091c7635aa1d8c49d0932125c1d8841909b93cee0038f3b18d53d4e5a48d7c8f4b1e946bc4ed78dc61b843f986951dd115662ac84d51dae3112506ca0d1add3cf66bb8f3d1add3ba677481d29ea33cec5d14f2b85022e5a775cd731dd635ec5a48b411afa36045008f2a9c7724ac71d4f4d82ba0ec41d98f4c9e9f13545b48c309e9b087c1994f4b860a0c1c020800716a62d5c5aa8b5917462ec40e987d5040d23de3f588391e8923ce47b87df11e538ce4818d711c6635e27a4c7eb1e8f20dc7a2cedf03a53d0e66d8f419aae))) (q (q (ReplayFast.packedGroup 6 0x3f0e031894f1fb23f0c6b84fdb93e626644b44fd9894628ca7e1c8f905da0cec6b583531ae60d446b282eb04da182409c830717b62dfc5cb8edd1f7f246c6bc491d9ace1ff44038d7f1f8612e425a84bb094635cc6b28d710aa202bc3e0891d014a2a0e02986f0923b201c2be87c110161ff43ef87dd00c600240058fbf0b522a0c4b186f10d863f646b5833b12393f6630481391e4d073659d81cc815f02bc00480ac9f8715f440587df1f863ef627f8fbc9faf08247eac7db17623f1e6a28caa9e9325847a480069f8b0d440d94fc385d63efc06a84570a063ef27dfc2eb05da0cec15184d91f792fde42a89b90dc515f62be8025020a003c02981110ffa201c5fb8fbe9f5f140c1c84bf797ee0094082800f00a2115425a83f6950713fc2f88a8297ef15f40128105001e014c0268051009e044440587fd100e018c7df8fc31ae63f1c5fb8e9d0bb20b64168856306523eba5fbc4f90ffa3f144ff89f31f7a25a456189a514ae25625b4cb6917ed3f4e26a82091fa330a46a28bb09f9f06045cb8b7f193a1de43bb86931f9b1a447b34fc5896a202c7e18fc70222359427c80dd06760b246b58fc51b463ef27e2cd7309f2136c2bf8a7715863f246b881390c1206245cb8b7f18363f2c2d38aef1f893f2e20085a308e6286c5964fc9883212427e3c4f90a3a15fc53b8ac313e63f164b48a3513493f0e25a83530bca196c6d9859d05cd3efe05787c10de115f60128105001e013402781111aca037440587fd00c6022c1a68fa90afa3a742ec82d10bca14742b283291ae63ebe7d78d7e8afb0d3440582e704da1ff43ef895912a61ebc47c8d790afa12e425181891ae635c45cb813d16fe2f6c7df828b1ad63f0630483069f7f247c151457d8ffa0d344ac880b05ce13e47df84f909b616742d2865b0afa2b0c52b8b2c9f7f13742b28fbd940627fc5414fbb8eee37de0c18df719393ee62518d7c9f6f0ebc26a8bf11a8a30a27d7c80310161ff43ef82a312b21eec090812305ce17c459d8d809f530994135804f1f4700940074f9f8116025c0074f9b84ca359a7c5c341123b24744a84f678dfe1c0472fc7db12c23d9c6574e55868e1972727c91f166135665128a549a4b23e45984baf8fc6395472f8f26945f26544c586e084c335ac6bb89311afa35946b9834704c2359c7cf8e4f1f5e35c45178aad1c0221c444089131aea255403f8a5d1f3a394c79c86170b523c747d584dd1ad235bc2f18d8111923e8a52eca5d1af92d562e28440969f230c39f4afb99de2d7c2398475080a101c1cc839b000e25841bb89bd07c928be6be8d6b1ae63ebc6b888351ace0d1c6bf8fa91b4235d403f8a2f097e35b42a9891f1afa35cc57d84b91ade03d425f8d6d138a0d1c49889550f5e296c6bc813d03062e6c5b88bfd190234ec1f286e306d225d43318625169e2ccc6ad8a8916b22afc6928a6e95f712e46b780f5097e35b44e28347123e18944aa87af14b635e4599813d1512060c5cc8b9b16da2dc46498bfd190234ec1f186e30dc22afc1cc869115f63e2a517cd7f1ad635cc1a389311afa247c4aa8f9b0f5e35e45aa8af50c4a197432d84f30b02136c2918e5b166628bc5794b559afe35b44e28d670aa601fc6be8d81140635bc07a818917362dc45de8bfd19020f8c370839707321a445a78d5916aa2ebc7dac209047d3ece20284729f5f0d1c31084ad1f3a247c7d74fb196da324c39d4faf9afe12b4310865b0cba13cc7cd85810a4628f45994fa98fbe1f84489887f0f8225527cec3470cb619742798e011e72216c48984dd0b2e3eba727cf9f1ace35ac6b983471aee24c46be88ab1276251c7d48f9d155a380472788711ca63ce442d888111a635d42d48d6900fe3eac6b78fa31ae218847d7c32d065e015410f4fa381e606245cc8b6d17a23044160843d080a100c7d14fad83f20e6429d851a9f57174c2ef84dc9f3b24ec6b583471f393ea63fc893b1ad635cc1a38d771afa12b425f84b91ae235b46b78fa91afe3eac3128fad0fc6226444d8b31165e0cb451a852f15553eb631287f912760d1c3f08825104623d479b8e8a9f57154c07a807d106a38fc472880f10b235a46ba89c503122e5c5cd8b7f16e22e245de8bfd190208fc12083e30dc2145c02281bb037e0e6c1048bb117662d645b08b57195631dc00387db0d5209dc3818131080a03127d4cd7d1ae612e46b780f5097e35b403e8947115635ac1a38931155a39447008d811102234c6b485c903122e645b68bd118220b0421e80bf0b1a3e8e1438bc516aa35645a84f0592c23c146ac4f9d9f3a35fa7cfcd6b1ae618946be8d6b1ae60d1c7cc895712a63e7c7d18d7e9f4f1bfc3818e0d0e7d3e9639f8ddf17313e8e1a38fa514b6394c79c865d0ad613742cc8597165e38f47d14fa596662cc454d8a9911321f8c153856b09ba16947d1c32d065e01547aa4f9f94ba3e7a7c5cf8b0e753e8671f8ae1154625a27cfc3471f3b3e6c7ce86250cb53e7655686250cba13cc2c084db0a420cb4198889b05aa033c1504f9b955a3e54312865d1b66156c2cb859916622cbc51a8ec515553e6648f8d6a9f2f3e542f185d709ba36cc1934f958cbe196c30b8db29f2733bc4b04f398c3a157c32e4e8199da258255ac6fb0de22b24029899f0d850b6e48e8d7884c309841a38573097e189432e4261868e) (ReplayFast.packedGroup 6 0x28ce25a80631b421f040508a5f1f8635945198d79140a27cc50189ff1ae235dc6c08969027a03cc4648c47030219847d2408d8fbe02346878da10f822562687cd0f015e1f1c25d8dac9fdf1f6c6578d1303e62d7c0034f0f8ef23c3c3704fb18d261a447f18f671f62327a7f6c27304de38327f5c1f71ecd3fa63328bf70e7e3f9e6ef8c7e9fc71ddc7e687789fb73f642ae85691f563c8432d4fd98cbe19742ef8f209e571a446dd4d0f811a21a44ac87c7015a35a43dd8d770f5e254c6878f989e2f2c546c04d0f9aca03cc6bc88f91aea35b452887e500c604ec0c08b9717322dfc5b68b7d192627cc50189ff12d236044c288c90e761cfc38187010cca199c4b08fcf1ece33ac678876116b22d946878b631456001c1cc820100950fa650d8eb512d63f3a046c3e91e2e02343e080af04b20d646b98dc993e6280c4ff89691b022cec0bb42c7809a05ca046cdc907d23c5c6b282c71af235b40568d6900c6253c04680af04b20d041ac8d6b1ae604ec5684ed58d22204c3704ad194be27cc50189ff094625a46c08d710b821824793854f02ef35fc54b8ad0811b297c2518d71097235cc47c8d651af202b43ef8063123e35ac09d835d011a0264304818702ee003c5cb8b7f17b60c1c1368a0513e61144221872301b537264ff8eb4988f266c3784b118b823c9c2a78d7f1d6a29de53b8ad2959312646b843e9834a1f1c6d642d796a6001a165c66517ed0b1e3d782c7034a3e4a055c00b001a02aa163c7af1e2e37220e6c6ad188d0476005800d015102b60568ed5162204743d78fc31e5504760568ed5039a0fa45018d81058e1f7c08e82d705920b2c168880d1c023c5c6bf84b515920a8c2ce865b1db52b2625a82d10592280c6c08f951db50b5e05681cd058e0094007804f05ae0cec48f832a8c5b35c42bec6270c590b5e6bc80ad1daa35940e68b111aea03741f487df00c635ac09d857d0372076c3ff82dd05ae359c05789531fb206045cd8b71177a090442a8d7f15922b4c6d18b19164e112c2d3457d823a0fa45018d810fbe20347008d7f0afa0b9c1a98eda8afb179476d411d9622073408e80250af93cce32d8d729d3b15942b884dc962307341f487df1b421f044ac82d7101a19f475a845114bd0fc65bd8ba0839b3ccc3dd87c107d207346b3886903b62034015857c839b3ccc3e080ad1daa088c05784b5039a35cc1a985e50cb63f8c174859d1b6507363ef80ad1daa3ccc3e08223015e12d45018d810fba1ebc7ee82c7039a0fb41f88b111d3a115c4f98a5708323f6c24c84dd03ce18cc15182ea9d3b0b1c0568f330fba1ebc3e08fdd04463b5405783ed07e22c4474e85eb0a3a295c1d84b119fce3a742b18b109fcf18dc25a845713e627fc52b8fdb12d210b44d284d9152e15fa0e6c7df07d23f940e68d7e9fcb38045694fd9896a14cc7f18d731fb215447008d7e9fc70d4c2f2865e9e673ccc7f0c4b51b5b27cc4ff8dac9fbf026c047800e9fbb014c35e4fdb89ae136c28e83b10859125624a8d709fb314cc2a88eb09f8712d47c9ca5f13fe28c2799c0ad1daa0b1c78b8f3303b6079440480af1506003a799c0ad1daa3c5c6b282c707d21f7c031880d0056003c0288f931e6635e44ac894f06a60cec47c8d731ad604ec76e8b9716fe2f6c7e182eb04da0a8c183859d0b4218246c9849b893635c27e1c95906a635cc74e81cd1afe2a6c5644f338cee0b1c05687df1e6627cc3934f93815a3b54795cf171e5602ba78bc7df1b4221a40574ed582223b52056c2c707d21f7c026800f00560094013880d1c0235fc056833b05da17c42f28d811db72cec6b94de794ae124a056c3e9058e0134007802b004e203443487df1b4200946f38351015a05c425a894d1465379e17282ed0bb20a8a163c105058e379c1a887c705ca1ffc4ac4de7820a0b1c78b800d00160fa43ef80a7014a3b6c6d087c1096a3e4c19d8de7101a19f47e18a3114bd3f16184830703e63bea7e1c4b51ba605da6f3c7c10fbe368440486f113fe379a7dec1f503e636e27c9c7c10fbe36844ac4f17869a076c1724edb801a002c05380a51e2e108476d800b001a029c05287c1146a12d452f4f17896a1f043ef8da1058e041406d8f170cee19f44f9872312d228dc52f4f17940a1bc44f989ff0e461ab44b442c7820a003400580d5019e0a3c76a82c71d3a13740f382ed069a029425a837d08ad0b1e0828a05019e3b543ef8f17058e003400580a70ac202a278bca05020a033c76a87df1e2e0b1e6d082c69e6719f43738a310f313cae1a689589e2f003400583e9014e02a4434834d03b6099425a880d0a561a241c083f69dab1f1c25d8fc4858f003400583e91daa20340ed82c712b21f043e380a69dab00340058ed512b20d441a680a7014a19f425a8dab1e2d3b5600587c10afb27fc34443e98ffa202c2be83e9069a0bb474e8fbd0aca3ccc1324d25923e2cba48ecb611f250fa62be880b0ffa201c3ef891d14ee0fa474e85d91a4a25641a88ed5015e1bc42278de794be27cc6f34ed5896a368c52f8fdb15a134963e087c7015e12d46d18ad10a5a3b521f4c2eb05da0d4419d83e90546002c00680a70f823f0a1f4c2ed067635ac1a98d7306a23594175826d00c616742d285a11f861f043d780af1af212d409d845707d2295c2498d251ae2182476e8f2b060d)) (q (ReplayFast.packedGroup 6 0x2a6c5998b2d1596207c44f87fd0fc52c565978b31162a2a5c5388f6d93b625a2737cae115c639bc5388a7312d21f8c42f8da49cdf3b0c7b68e12959b17747128da315362b3248dc8e5123629347378e4515ca2b8c6d18e471c022b3458d9006a01b06240c2807d027a12966b684a51ae1402e434885d0fc54026040807d1aea21ce4398d66a00f2cc47148ae51b46391c569500595ca099432c85e3161613744a98aa710d21f8a801c07f031140065708a4116613ffe3d4887112ad3ff63d4835910e63fee4ab8959122a38fa7fcc4ed03a53f1e43888751aea01fc6b34ce38bae178c26e8a9b19c53e8e470887306b225627c8c13b030937de6fb87789f1b15ac2af84dc9b8f3f1c63a4b779c7e25525b6c12d1b8d2d8603e80f10b9205fc5b08b9f07c62ddc6004b6597a235445dd4b6180fa05fc5cc8b6d17a20b04162827304e206fc0de87db195e32c45b08b6516be30bc003839d09a9371e06f826f02fe03145cb8d57171130961cd83991e912dee5bd8c2493f327e46b7426384c6359a618cce5173d2ebe5318a650f812dfe0638fa296eb236c6e34b718f6a25544ab88cf1b410ca632d805b06512a0e0db810f0f8a06d23e0cc3109a9196e194832f1056087a2bec4190c2a124a0d5ccdb19be2dfc5b88bdb177a0c0c0d5823889470134068800e8933018c1fe445787fa0fdc0148392865b259c1dd84930932034421542a7887a1104201840706d20db47b842658aba3e320e6c5ff0c1202be1948d6a811b02343fc8805039a1f043e3894b0afa047405782a7065a00a4007804f15060992153c1cd0f821f1c2be80af011a236c6bb88df1ad2359407987af1af2252c49e87dd1c7e360445580630972128c6b98d710b8204f40c48b9916da2f441608b3b04da35fc153853304963c9c2ff860914ed0cb604688db11be07343e387c10afa047424b80af129635a43ee8e3f1b020cb42d485c108ae35cc32f855d0ad2196c2cd84dc892f0094090432d839a1f043e3857d015e047404688db1aee237c6b48d6501e6252c3d7893d0fba38fc6c088ab175e0cb47ed8d72865b092c2998d6500c62cec0c48d7f17322e7474e8b6d16ea2f4463182c10c7e09b42ff832d1ad60b1c3048d931ae2106424b4baf839a1f043e3857d015e02344a587dd1c7e36045d78d7316763b6e1538d7e975f1fe440282650fbe1f7432e8b630a4e3a222bec08d0fba38fc6c088030fbe15f47c88d7f1ff21f7c0468803039a15f47c88d7f175e252c25a87dd1c7e360432f8eda9fcb0df42834f918af23f925d7c57d011a237c0e6894b096a236c3ee8e3f1b0220143fc8baf1bce3e447fcc5731db53e4640287f90fbe1f741328e890a4e136c32e85f69bcf135c2b68e98975f1f1c6c08a5105de3fd2313c163052a189c197457d811a07343e387dd1c7e360446d8a511ff20bbc2be8ff51afd15f604688df1ad21f7471f8d81039a12d44a58ff9146635cc2e087c10f8e236c6428d651aee03cc3d78d79127a200c45587df00c63f942b78da307da15f46b8813d03022ebc5cc85ff16da2f44160826d1f220cba2bec57d0832379a7fcc08d039a1f043e38c851aca12d43d78d790fba38fc6c088030fbe018c6b582c702763fe46b98b3b1afe3f946d183ed1ff62eba77acef51ae13fee2ff86091f933f246b84ff9811a07344a584b51fef3f646d985d30c32196a5b1c65f16c619727f0cfb11e1d07360e68dac9f872dec5e14fa58abe3eaa697c27104de36e2623c1f71fdd2c466a18d2e95a332bc3ed4ab588ae2a0e4ff84f507210cae1958d6a94ef0cb46b5491f94ee35fa1f4c34712ad07360e68d75011a237c6b488db1aee1f7471f8d810ff21f9403184b9096a12ec2518d731ada35946b885c11506255c48d8d79027a23e40798189173a2dd4631891f07d235ac304863f0a662b42541c063097235cc25d8d65094635c404688df1ad21f7471f8d81039a12d40578d6d0ff20d0412c8d6b0c1204e45888ad0839b023440087f9150602343fc8801156a35e40e686f0956b02343ee8e3f1b0220043fc88030eba2ad46bf8b3b1ae612e462340a38146359a623ca5f188e1b0c378484183ee210411f45fd8bfa35aa753c8b504e60b02687c12b02fd32160058d0e96b303e40738006940b2ddc64240ad89aa3a9c143408d811a280c6bc8a05015928ce1938fa494071ebc7e140ad811a02b46b287c71fc102b63ef80ad1ad202345198d7516b238046bf87e51aee03cc0bd83c714a2018c4f98a0313fe25a46c0898511920eac7facb3b04c13e967d58f949b933f1c5f843278ab60c9a5b1c61d1f552d660568d691f4a1eec6bb8a031b0223244ff89f312d2261452b8b630f8e359407987dd0fbe023451987af1fba35e46ba84b5078e1f9403183ab1ad62d646b98f950ba63eac2298db3076e0fda5b1cfa50f7635dc0568d690f8e359407987dd0fbe023451987af1fba35e46ba83c70fca018c4f98a0313fe295c4b48d81130a23241d58d6b068e35cc5acca031b0227fc4f989691b922cec1f68d7f152e26921d5c13b03022e5c5cc8b7f16da2df45ed8c930e761cfc38187010cca199c4b08f6719d633c4483869116b22d947e78bf116c6001c100804b0612144c23383aa9d9b1f6c4858ecd19553fce34989ad0dc129de2ba8a769fe3199439f4fa59fc20232687c00d014d) (ReplayFast.packedGroup 6 0xefa555caad155508861778220843f088c10f421b84460bbc10d41eb84460a940f545fb854a2bd421785fa9c2b38546b845f995ea18dc152842f0bf115ee1118637078e15ea2bfcaad044618dc2bf4581955a0f1c11185808bb736042ed8d6e8ba735bc2e98d72883335c420c8d6e8baf36042eb8d729c5b36047168d7095d72bac6c04293852635a214cc2991ad5187e30f8d728c8f191c6b946438c8635ca314c6291ae119063208d728c3318646b9447f88fe35c230acd710c2a35ca30dcd730c3635c218ac3151ad50c361868d6a86470c8c6b5431f863e35aa325c64b1ae519263248d728c8b19146b9463588b218dc17786348c6735ac3198d708c5718ac6b546259ae618946b54de59bca35ca310cd731ad618846b8461d9ae618746b546179ae6185c6b5435d854a18dc111817b05de0d72721cd7f1c8635ea3cac7951af11e763ce8d788f3f1e7c6bc4e4d9af635946b88e4d1af11a1e3438d768cf335dc33c8d748eaf1d5c6bb46838d0635da33bcd770cee35d2342c6851aed19fe33f8d748cf735dc33d8d748cfb19f46ba46818d0235d26e9cd7d1ba635c26d8cdb11af90ffe1ff8d6c84d709ac6b3426784ce359a134c2691acd39266b38d7b1c9235926e1cd6d1b8635f232ac6551ae5197632e8d72959f2b3c6bf4acb959635fa37bc6f71ae936966bf8da51b011bd637a8d748df71bec6ba46f98df235d271bcd7f1aea359471b8d7a8de31bc46ba4e139afe35b47098d8094bf297c6be4e459afe35c46c08e451af528265048d808cbf197c6b946598cb235ca32bc6571ae51f363ae8a510d8a1cac0bd87cc8f9324c43ae872b14a21b143e447d1926205ec3ae8a510d8a1f423e5c93102f61cac362875d0f951f4e4988a510d8a1cac0bd87d28dcf1b9c6ba408f9aea023c6b640a19aea35940508d6c833b06746b241938326359204ccd750132359a126c24d1acd096e12d8d66813f35d46b2809f1acd025604a8d64812335940488d66813735d404d8d6c812f35b404b8d668337066c6b2418f831e3592051c0a31ae9024e6b680931ac9021e6b280871ad906960d28d64835306a46b240a5878e088c0bd80a4814f05ec11186c5014d132622c8a5102f60f1c21784c8898f0f1c31b8459085e29442634391878e0e421c7c3c7085e0e3a6cbcd7b1b2e35fa3a2c7451aed1d0e3a18d768e431c846bc47258eba1cac392477b8ef635e2393c72b0e4d380e6bd8d7f1aee35e47018d809c831d747208d708e531d74394471b8e3635da3a3c7471aed1c7e38f8d788e971d2c6bb47238eba1cac39147199aee1c646bc47418e8235da054c17b0d8a0f1c054421d84460bbc10e4127885e0a943958126823f0a94217817b023d048e217872b02f6048a0b9c75d02f60bbc0b9417188b20bbc0bd817082eb11643ae817b02e906b60d68d64865f0cbc6b54333866635aa198c3311ad506be0d78d64836b06d46b2479b8f3635e2346c72b0d1907be15281ee83db088c0f641e9854a088c0f4468b8d8a1a2a42fcd7510be35fa42dcd7b10b635fa10bc2171ad5086610c8d6a841f35ac1078d66941b35dc5068d80889311246b745e59ae635bc2f28d688bd735a42f58d6e8be335a46b785f11b01179e6c08d730bce35ba08bcd6f022e35a2088c1111ad104566bb8d65022a35ba259cd6f1ada12cc6b2449d9ae235bc24e8d6c897335bc6b984b91af912de6b98d65096e35ba24fcd6f1ae6127c6b8411b9ade046c6bb410d9aca04346b744a19ade35942508d7082f311643ae82ef02f1132e22c8a510c6e05ec21784ca898b116431b83c702f610bc26241b3836635920d8c1b11ac906de0db8d649ca735fc6b58e531ae51d3e3a78d76823335dc08c8d688f4f35dc6b287a71af11e8e6bb8d7b0f4635e23a6c74d1aed1d463a88d76821335dc0848d6e820735dc0818d64821f35dc0878d649b3b36746be47b99aea35943dc8d768f7b35dc6bd87bd1ac9375e6eb8d7c8f6f35f46ba87b71aed1eee6bb8d7d0f7635ea3dfcd7d1aca1efc6bb4e019afe38046bd47598eb235da476c8ed1ad11d263a48d768eab1d546bb47538ea635da46ecd7b11ba3602475cd8111d635a2472cd691b0223946bd4e3f9b0238fc6bd4947928e35ea46acd7711aa3602467cd77119e35ea474cd7711d235a246dcd7711b635ea470cd771af623846c048f1854a1cac49888f091b3360446c8d6891af35dc46b8d6891c735dc6b488e31af523ce57a82a512621cac4794927924e35e248acd79122a35ea48bc9171af524ae4958d6a922324446bd493b927635ea49ec93d1af525064a08d7a928b25146bd493f927e35ea4a1c9431af524be49882ef0eba24ba491cd6b124635e2494cd6b125235e2496cd79125a35aa492c9251ad50c3e1878d6a862f0c5c6b54325864a35aa7cccf991af50b6e6bd82db1ad524666b589191af5244e6b589131af525664ac8d7a92a325446bd494f929e35ea4abc9571af523d657a82a50e5623d2728cd6b1afe36047288d7a895b35c46b984ad1af912962528d72895735cc6b284ab1ae10d1e6b98d6b068e35ea25fcd731afa12fc6b644c39afa35942618d7286b735946bd835b1ae5292e3cc89450f3d29165228a4b12d1404e4bd8688822335940888d6e95a729d45694d3b9a7a34ea808cb310a522caa476cd8111da35da807c6431e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c6bc416d9af205b46b841679ae2059c6bc41519aca05446b541639ae2058c6b541699ae205a46b541579aca055c6b5416b9af205ac6b5430b861635aa0b2cd6b02ca35e2188c3111ad505766b58d7102ba3592189c3131ad5237e6bd88df1ad129ce6bf8a731b0121b66ba886d1acd21be6bf886f1acd21a66b388691af51af63ae86c50d7917ce1528637085e17ca778cfbf1af51aae6bc86ab1ae91c7638e8d788e2f35e438b8d768f0f1e1c6bc47858f0a35e23c5c78b1af11e363c68d788efb1df46bc46af9aea1abc6bc46b98d7235e20b0cd791ae205846b24a379af228dc6be4a3f9af235f451f8d7082df35e46b8816f1ad5057e6bc8d6502be35aa51ecd71147a35f20ccc1991ac912062408d7087e70fcc6b64195832a35920c8c1911ac9129e6b88d6d094e359225dcd6f1aca12ec6be44b19ade35cc2588d6c9ddf35bc7dc8d70895335c46be84a91ad913066be8d6d09823592257cd711afa12bc6b244bd9ae6359425e8d6c896b35bc6be84b51ad9194e3298d728ca319446b948d39af6234c6b447159aee1c546bc4921924235e2487cd79121e35ea148c2911ad11d6e3ad8d769bd735dc6bd8deb1ae9389e6bd8d651c4e35e26cacd7b1afe36546ba4e059afe38146bd4e079c0e35fa4a9c9531af525564aa8d7a84af095c6b3425584aa359a439cd7510e635ea123c2471acd094e1298d6684bf097c6b3425d84ba359a374c6e91ae921866b388611ae9218e6b388631afd21766bd885d1acd21666bd88591ae936866ba8da11af51bbe3778d748ddb1bb46ba46eb8dd635d243acd7f1af621d46b3486b9afe21ac6ba48679af6219c6bf46e58dca35d2432cd7b10ca35d2438cd751af621c46bf487b9262088c362887a90fb088c4988aad10f921e649886c5155a21e2503cd77140e3602505cd6f141635da4fcc9f91aed37a66f48d74889f113c6b74b1396263602586cb0d1b012c1e5838d80961f2c3c6c04b0996123602580cb011b0127de6b789f71b0136d66da8d6c888f111c6b7445388a635ba226c44d1add27c66be89f11aed27be6be89ef1b0127ee6be89fb1b01296652c8d7c94af295c6be49ff9afa27fc6b749f39afa27cc6b741139ad235dc0898d6485c30b846b4444b889635ba222c4451add0b7616e8d6885a30b446b4445588aa35ba228c4511add04166b781051ad104066b781011ac90b4e1698d688347068c6b2410b9ad2042c6b2418d831a35920cfc19f1ac903fe6b480ff1ac9041e6bb81071ad123466c088d11af53b1e6be8eef1b01296e52d8d7c8f5b35d46b287ad1af11ea66bd8d790f5235d23c0c7811af11e866bb8d750f4235e26eccd7d1bb235923dacd771af61ed46ba47c39af635d43e18d649bfb35ec7638d7c8f5735f46ba87ab1af11e966be87a51aed1ebe6be8d7b0f5e35e23e3cd7d1af61f1c6b247b19af635e43d88d6494a335f47788d648f6735f46b287b31af11f3e498817b0e561d7452887ce867335cc6b583391ad10d0e6b58d65068635ca19fcd731ad60cfc6b343419ad6359c1a08d7a867b35ac6b2833d1acd0cee6b58d69067635ea19bcd691ad60cdc6b243359ad235ac19a8d66929325246bd43539ad235cc1a98d7a869735a46b3834b1ae50d3e6b48d65069e35ca1aacd651ace0d546b943599ace35cc1ac8d7a868b35ec1a28d6a929b25346bd425184a2359a0c5c18b1ac90b261648d6884b309646b342d985b235a21a6cd691ace0d346bd43499ad2359c1a48d6486af35ec6b383571ac90d466bd8d6906a235920cbc1971ac906860d08d649297252c6bd41a7834e35926c7caad1b1d2a0657a8aad150121fe55686c5044621fa1c9c42f072504a621782a502f61cac0944121854a1cac0bd8120949f35c46fe8d64899b10bc1e3817b14a218dc2664125854a10bc395817b02490d8e11189310c6e05ec177836286bf0a94498822305de05ec1af4365854a24c40bd82230c6e0d92360c6c50d811b0e3ae86c28d7f1d7436286be88b31164528875d149d37d66be8df51b0137c66f88d70943310bc57a8a510e562862507caf514a21cac5074a1795ea10bc3958a1694232bd42178a5114212a1e57a8a86871b0f1c217838c8d131cac3628688950b2ab454247998f3235e2714cd811c5235ea249c4931ae10bb61768d689bdb35d46f68d769b0b1cac6c28d789c6338c46bf4a13885e1cac5288a1295e72bd45794d878eba361a50acaf50e5610bc5288a149c7b35fc71e8d7a9c6b35c46bc8e351af50a8615282a08bef2bd415286370bed0a7e17782a5053d0d8649882a5044618dc17783609c2f360470b8d709c5f35fc6b88e2f1b01382e6c08e0b1afd386e6b88e1b1b0138666bf8d811c3235ea175c2eb1ad10b9e1738d6885c70b8c6b442e585ca35a2174c2e91ad110962128d70885710bc215442788b210bc213441d883a35ba245c48b1ae111e623c8d708887110c6b74489891235c223bc4771ae110862108d6e883735bc20d8d708847108c6b8441f883e35ba214c459085e10a2216c4590859123e2478d70891b12346b84487890e35c2242c4851ae10fb61f68d6c876735c41d98d6c87870f1c1e143e787ce35b223dc47b1ae10ef61de8d7088fb11f46b843b9877235b21e2c45907890eee1dd8d70876f0edc6b643c188b20f1c1e043eb87d635b21dfc459078e) (ReplayFast.packedGroup 6 0x35bc0468d7a835724c40d54ed39afa3b4c6b84e9d9ace3a746bf491f9ada247c6b94d6b9afe35ac79c8d72844735ac6bd82231afe3e746b943e99ae635ac1f48d7a9e6f35d47ef8d6c84c335cc6b68d811f2e35aa0bdc72b1af605ec1304a319ad235cc79b8d6a892f35e45188d7c854b0a940bd872b092d3ea60bd872b1fea35ea3aec75d0d8a3f72642c22302f61b146424eb59d6a35f26f3cfa91acd0bbe6b382ef1bce35b2692cd7b1a4a35aa32dc2230cb635aa194c223065235aa316c62d1ad53eae6b68fe51add3b467688d6a8afb35c46b9857d1add3e867e48d6e9f3f35cc7d58d6e893312646b64f959ae635b47fb8d6e946735bc6b98d6b146635b27c9cd7d1ade3e4c6bc4a039afa35bc6b68d79140635ea6d6cd7d1b5a35ba727cd6f1fb235ca217cd6b1c9e35ea196cd71085e0cb255acd7d1ade0f1c55a46279ae2189c6b54b639ade35cc5b18d6a864f35cc6b583271ad93e3e6b98d6b1f2a35b27c3cd751f0e359a22bc42f08ae35b272acd731b023e3c6b54d659ae635ec72a8d6a950735ac6bb8a831ac909966b382651ae53e2e6b38f9f1ad93e266b78d731fb6359a7bbcd7b1ad6359c7c58d7896eb35dc5ba8d7a9eaf36047d08d7a81570f1c3628223015504761e386c502f60472163c17b05de1d741634b719aee35ec5b88d749d13359c6b58d651eae35a270fcd6705de3a2257acd7f1af6387c6b945f595ea35cc2fa8d7a9bab35fc6b38dd51b010ec66b78d71076235b27b4cd6d1afe36047bb8d6e9b27364c6be4f4b9af235c47b48d6a9d5b35947568d6c9ce335947388d669d0b35ac6b48f4b1ac918de6b28d6d1f1235aa00cc9310c6e006271dce3b1afd2ab65568d671d0a35aa736cd7f1b0239b46b345fd9ace17f46b24f6f9afe35dc6ba8f6f1af13d561118f549bbb35e46b68d651bba35c204ecd671ae235b46b2809d1ad53d7e6b28d671ad63d7c6bc4f5d9ace35946b88f5d1ad53d366b28d711ad635b41118f4c9e6b35fc1778f351acd39f66bf8e7d1ad5239e6bb88e71b011f166b287c51ad53cc66bf8d771e6235f274ccd6705de3a62771cd7d1dc635e24fecd7d13fa35da772cd7f1dca35d2779cd7d1aca3bcc6ba4e779ad6359c73b8d729e433c846b94e099afe2bd47048d7a9e3b35a478e8d729d172bd47458d7a94772bd451d8d7a9d8b3b146b54e6b9aca39ac6bd4f199afa3c646b74ed99db2359a77bcd7d1dee35e272ecd7f1cba35ea0e7c1cf1ad13b0e7618d7e850735fc6b48d711ae60a0c6be4e9b9aca088c74d8d6a9cb30f1c11186371cb139ee6be8e7b1ae1395e72b8d7a91df24c43958af511dd3bd677a8d7c9bf335f46fc8d6e948f291c6bc4a49949235c251aca351af928e66be8a391ae129065208d789487290c6b84ae795ce3602574cae91b012b865708d80859b0b346b442df85be35a2167c2cf1ad1078e0f18d6883cf079c6b441e583ca35a254eca9d1afd2a7e54f8d7e952f2a5c6bf428b9ad20a2c6b5428d9ad20a346b54ac1958235fa6f9cd7f1be635b2561cac31afd29e653c8d7e94fb29f46c04a719afe29c46c04b05960a3602581cb031b010c6618c8d6a863b0c746b5431b863635aa248c4911ae12a865508d7e95372a6c6bf45ef9ad217bc6c04a759afe29d46c04a7f94fe360253dca7b1afd17866b985e11ad10a7615282ef05390a8e17782a283bf077c6b341d79ace075c6b441db9ace076c6b441d99ad207646b341e183c2359a0eec1dd1acd085610a8d669b23359c6b58aad1b21082e6b3820b1ad5090e1218d66841b359c1068d6a8ac335b42b08d66849309246b347938f2635e23c7c78f1af11dfe3bf8d788d631ac46ba46ad9aea1ab46bc46b78d6e35e254cca991afd38ae6c08d7f1af638ac6b84ae395c63602526cd79149a35c2723cd7f1ae235ec7238d8095cb2b946c046318c6235aa317c62f1ae12b1e5638d7e958b2b146bf455d9ae615746b345739ace35cc2b98d6c8ac735fc2b18d6c8acb35fc2b28d668adf35fc2b78d6c8ad3359c2b48d728adb359c2b68d6c8ae335fc2b88d668af335fc6b685791acd092e1258d668ad735fc2b58d728abf35fc2af8d72848b09146b3424f849e359a2bbcd7f1ace15dc6b945ed9b0217b46b745df9ade177c6b945e39b02178c6b94e259ad238946c045e99b0235a42f48d7296172c2c6c042d585aa35a2326c64d1ae517666b485d91add17766c085dd1ad117566b485d51ae5193e3278d729c7335fc6ba8d811ad2359471c8d7a9b3335d46cc8d7c90ef35d46bf88771acd0e2e1c58d6e870335bc1c08d6c870f0e1c6b64385870a35b21c4c3891add0fbe1f78d6c8de71bcc6ba4e1d9b0238746bf43f787ee35b21fcc3f91ad90fd61fa8d6c86fb35b41be8d6e86ff35bc1bf8d6c87fb0ff46b64383870635b22b3cd6d0ace35ca2adcd730ab635b26d9cd6d1b6635ca6d1cd7f1b4635b2734cd671cd235922bacd7f1ada15d46b94dab9b5635f26d7cd7d1aca35b46d78d80842308446b346b38d6635d2109c2131acd1ad635a8d748d771aec6bc40899aea02246b2408b9ace022c6b640859ace02146b2428f851e35a214ac2951ad50a5e14b8d6a851335a41448d6a8907120c6b847898f1235e2190c3211ad51e463c88d7882a735c40a98d6482b335c40ac8d6482b735e40ad8d6482ab35e40aa8d648f07)) (q (ReplayFast.packedGroup 6 0x1cfa86aceb5152e2b9459650d39ece0db4868c96f07c9433e4288dd90f6633746738d5118d2324c5e18fdd219b07dc11f50cb83f23832859c56b1bea27ec8598b07218d43263fc887b0fc223c2863ceb5152e3c8459650c58016003405286faa18700ac34650c1958e38044688aeb1e2d42ce6b785d7216542fe120823f12721fbc0fb81f5115a1f6c6588cd7185e135427590bd86d2110285dc07d030142e617482e7005a35ca859cdf513f63ad454b90b31e2e42de59690b594ea3c82859cb0121632b94857cd6f159542b669e8bfca157260c3454c219a3a3082854ca9b1595429e1fe852b04cd429676388bd1e79425622384192129422644e879889130ecc20c84891b660fdc1be838109ba42244b450a38e5a1b72850c50313020e4a84ec6152139427e3ce8799113a1c9a84ec61b09b942066f28ac8a0ff41fc2f48df513f6363451c90810cae124c6d985750b46168478b8d8f05d6048c5bf802f07f141fe2f480c71bea27ec6c68a3920fd426e19c8260a13327ac2d1842ca12f229c15150959b660fda849c0271f5504160828117001d424620c84451b660fd25bfc04d16fd423e22b898107ed42366d9861b0cad0f1e4c083c69fab3f5410344a38926128c564508b809a003a844c99907fa421e02785309b8f1f6c6e386a8a10b17842ea90839b66115a840c6150c3636cc26e83fd07ee0e0c79b8f8b009a029a83fc0cf01a20ba417584930c923fec22b507d9592125430a861b085636cc78e84dd01aa0fdc28082eaa0f704ec3bb507987d63ac27dec17f17322e746a88d1d17a22f8416282c1061206f40dd826f1f79004e00987eb1dd141de4ce83c2a0eb3c5c5958a991c7d41ce2b58ad2a0e3335c5f6506f93560e7c1f1506d8d5e1be2835cde914bd41a66ce8eb514bd419e4fd8eb4a0cb2d245a09030a0c71bd437c87fb0d194186751879ca0bf368c1ff505d925a1e7282dc36708814166496879aa0af2ff469e8d18a0ab1c5c829c6bb12d1414666e904f9aa23042826cc5f209735446088440a09310146125047901207a2822c835109e1bea821c9131acd41064158e3ea07f083c53b503d90ea3ac281dc28905c540e6330873ea06f046400750338196003a816c6fd0f31408e6348ba1030940161be83f68ebb1d744d242cb859640125cfcb9f0882339460b42cb968e0b2a803c63516653c1e2ff8609125a2cca5d3c2ed14ff032417342ef85120cd417342cb859640c426b84d91bea2c2452b902d204626845958b2d0c6a3e62165d0310f5e1eec6fe900709be29fc1778df51d8e295c03f855110aa03d40c48b99173a2e6c6a88d1d1a7a30446318bbf190208fc1208ba70b7a06ec31f8441087a14542c484d5184e350c5f382cb06f12e9e03f855110aa03d40c48b9d1a3a2efc1208b991aa2324c4c284df174e3f747f4873b0e7e1f5438086671e0d2e9e07a8189173634f46408b971aae327460d8b9d1a3a34fc5cc8d51192630444c284df0fde2e9c37186650cce07545d5903319ae2a24695903594de2afa819c6e10d1e40cc2ff89a5166636343048f98974f1fbc4dc8ba71f9b1b747e68738974f1fbc333872d0d9207545d18ba71756350c6998cd719d233345f6896111960de4441843b13a21dc2819c9850dc21b8c34786650cce26940ea83951b1a2e8c09e8d4308da33a4203896094ff29fc818cdab1be929fe71f89171bea2c1c52b8aa316550bbe2b6900709ae1364177834d0682375c6fa8ec701e628d46d585bd1bfa1ebc4a28f9117323544608903108820d9c1fb8d8d129a29fc3f186351c5140c626b84d91bea3b1c52b8aa30b7a2ccc220863506ce35ea53fc56d14fe0784283880d07061b12177d0311ace254c7cc89170fc60784177503195c6244478b89551bea295c81089a1165540be09e8184a05b3634811502b80a20f12814c8eb204f23643f150258f56297c51b8df4a00f401c6d7502389e613ec1fb502189f2140c1fb501f868a0cc280ec9fb1da5406e3f0881f1b09406641a884f0df1405e07f810b001d405627984fb07e9404e5558b2aa01f0764710500d96f611d2805c289065d40262de8ec6a00f1f1c5a3900589b229d46d1900195963ffe54b8df49ffb0fe427a83fc9ff713dc28083f69fef0c0c155823a9feb106c0808e4a9fcb3cdc1ff4d019a3a34044cb4fdf86021dbc1824fdd8e7e198c6c04fdb8d7239327ecce8d04753f465ea8fc99a3a325a7e3c10d1d5a003c1d983f89853351461484d49f7f1a541038e6f9fa213526c0c73f0e7619947b34d7f86fa35ee6c683f69af3217c43587e29aeb3ad48084d738a0a202c0f64d7181ba03d407888ed05d1292e799865f0c2a36ca522cd7b149635e2395cd79148a35c2362c72b0d8a404a569cd7f15a636026b4cd7f1ae6403c6b44b159afe2c546c04d6d9afe35d46b68e6f1b012b366bf8d811ad22b346b6491b9afe36046b48d7b1ada35c448d8d789f7340346b94d679ace402c6bd4fafa01235ea7d2cd711ada36046bd90071afd3e8e6b98d7b1b0240146b34f9d9af240046c04f979af635fc6bc8fff1ae93e366b38d811aea35ec6b98ffd1af13ce66bc8d811ff635ea6becd7f1f8e35ea671cd811afe338c6b94d779aee36046b98d7b1ace3e8c6ba4d6f9afe3e346b94b779af62ddc6c043c7878e3eba498cd731ade3e946bf408d9afa) (ReplayFast.packedGroup 6 0x192c596889f16653786859896712c6285c34d910d1bc22a1c27c81769bc305dc3ef87dd1bc235bc56191250ca6192419c8a3520d22ccc49787a4a24b17544018a7b12c642e42d290c6a23f0ba4173802d03d9447614982e89bc315dc0bb489190163a6234dd0b31122130c34d896712c6285c3df90689b1706f40df8a6c8d37362c44884c3216623044fe80fd0d36294452f89db12d225ac4bc897b223a20d48928de10986294488f8a5ea24b44746bc8881106a130c5288a5f01fa1724460911f19ba339c6a88c6917a2304462182c1058a110421e81bd037606fc2038403080a448e5e28672a23b130c5288a5f1d661bec3788089105a1b0c75151159f621de234dd0b3118222446c589fd10a2445466e8d51182203f426185c908820d9c34d91198aea0fdc1ff902b09b6135c29290cb8bf6195a34dc9fd01fa42cc2e488c11122362c428911519ba3544608843d080a101c2208bd10582324c39d888f0e7e339c6348bc301061a6c4d883d7054e08fc0fe90caa22b130c88f8a5f1bb20d0c88c86251ca6166488e469b9b16020c42889fd01fa224426190b30b92230488a8a57223e1a6c88d834302be06d40d980ab22430094093511f898624e447c8ea312060d0c6b586251ca619746b785990b2e2cbc54c8e9aa22b020c42880fd098617244608a5f0f6644541a18e53223644642cc8625223b35bc32e511b99ba33846a88d1d1926320c37086930d223f7288cc93911f2445e3128b30a22b020c428869b1bb144461b4854716aa442e1f28c111aa22fea873c53b07c5300e0ad86c08d3703f466e8ce719c235446348d1d17a230446498c0319060b0416284410e7e1b8413781bb06da30941f1853b054e1a6c34b8fec9d7b350c75e4d8b9122130c85985c9118215dc1aa865f0cba164c2fd84ff1b1627f407e88f321cd388e0318e2285af350c16b50e7898615dc1aa865d1d622b2c761883510de1f8c3128b27164a2c6c52f8dd919ba35445e88c930582439c39d4d8b92ce258c50b8acb0f7e266452f4891a166172446080f11b1627f44488577221644448898c6919ce05dc41a893911f22a5c51a86251665444e60c8ba1088206241b38063010212fc1ff51118aee443e43b8176a21703c409c9101a2022f446a88b990309440607885c911820b041628273030a2e645ce8d511a3a30446a78ce1088200742768177106a24e447c8901152e28d47a28b2b0fea3d1e56a8afe9123362c4fe90b31e8e22442e480f111823d1c160827304e20b148808b99173a354468e8d4f19c2442c49c88f912062a5c51a87a516562ccc52f8ad50c8e2bfc5308acaa21704e40de80f10b92230476582331962335c61784d50c1a24d47de4891a166172446080f1058a06fc0dd81bd0582362c4fe910117322e745cb8d511a3a355c6088d4f19c22df421e8403080a442c445889112722bfc41a8a61221b2a5c759510b850e02b45e38d3316b632b40038ecb0fb607e409a8065074624e440a804aa21319dc37851059af21bc27a3c0f117a235445cc91009b1703c485985c911823d1c8808b99173a354468e8bd11822324c61f8ce105820b14220843d0e761cfc44780c1037a06ec0df8975080e100c5e2867310a224e48818287178e2f246998d13195a322c6c58712a207240c4808fad8e263c563ed8f1519112f166358c6f1a86335c6748b53184e32a45e28bed12c2001c26a87db050e0de43068a8d1f5944068018189030a018c03e813d0aea12fc3d58dc29e8f03c485985c9118215dc8829101097e29747588a6112f2285c4e68f47220635445cc90ff03120cfc03186fb04d6201c01a868ca20703c42e488c122113d1e0788f46a20342cc46085c9220a15dc078910122163d1e0408189173235445e88c1119260b0416284410e761cfc44787f3003e0da47a39102a21703c42e488c11d6229844bc8a17139a276c52f87ab027a06145cc8d5122132f446088c931a9e0b041628441087a1cec39f8aff111e1fcc00f8ff908062b7c6a08ba2a20342cc46085c9220a15dc7588ea912f2285c4b3910101460ff41ff852d078a002485051018aee03c48848b991aa22f446088c9305820b14220873b0e7e223c3f9801f09da3d1c88051098aee43fc19f91078c4a1972882c57701e220d443b886310de1f8c4409103097e440487f8189067e018c32f8d6b0cba0ffc2c984fb09b944060788b99173a2e5c6a88d1d1aae2f446088c9319c22df416082c508821cec39f893901821fcc00f836709da0fdc1ff8f451dd20e540319100a20703c4040818917322e745cb8d511a3a355c5e88c11192633845be82c1058a110421e873b0e7e24e406087f3003e0db41b484071e8a3ba46129101902a206409a804aa1ff04e40c2504988ea101c82450fd9f3643ee0f790f984d2009c7cd50f786b2256287ac87512b143ce4508e00a1e3243c3f150ef920e07dc18450ed827601fc0c083ab17321f546a88c931fb9435e30b90d69d4b13547528c52a1d722ac49c50e98bd20d3c32f50e78dfa439613688a8a19f294404190cea1c70d0c32f8d6b1caa178c26e50e1908e214441d90d30f55437e47c90dd952e2caa86dc73b12721bf447c8794a1b32b2c7548a7310f5409e78b8ec31db6409a859c9fb1bea42cc54b8acb160229d486350d78c3a1372861c6f121861be2869c73b21a6))) (q (q (ReplayFast.packedGroup 6 0x354468e8d5717a230446498c3f16fa0b04162914b088210f439f826f04e606f40dd81bf080e19844ba8bc50d3619cc8b88b519a6635745a85175827245d28b9d0b322a6172446480290f8e29746fe87af200601fc09e8b99173a2e5c6a88d1d1aae2f446088c93177e2f8460d82c1058a110421e873f037606fc1b38407080a19940bd917322eb3f74876883f120e3c6c1535173827a261451491191f9e309417d8474a2e333b45ad8c2b12c2001c26a83a90d2645be0f9804aa2db45a470088d322d7244c4aa516992b2255c46f88d322cf24643f1516587c60e6c7ee4e7389861f1c7395163a2ba38048b0c8d322bf243c4aa515d92b2255c46f88d3122a1f8a8adc56b0cbd454e8a9802906a62974894d15722b244a432f51598ad63c828abc65d1e66157c78e51558dfe1c0c4b6515380520d4c897d12f12b245464ab889511be453e48b87e2a25f38044698e049ce700a41a990b314be276c50b8979225e219c70088d31ce544be4ac89571d66378644a88df10521f8a6e7c8710df5313626187c714bd1a6e0318d7d00fe37f437d4029a1661a6c6f089fd117a00a41a5834f067203d409c90ff17322e745cb8b9b1aa234746ab8d3d1822324c5df8be119c22df460d8bfd0e7e1cec897914b189a12fc8a78dcf00c601fc03883ff1b860d9c3d58d9908821bfc48185a91f8a17fc32b514f897e452c5aa914f06ce00844ba83f707fe0de48158be70a123af28a7c4bf229622f4220843b0b52101c20286570bfe453c49c890311123bdc88186630f55453e117914d1dfe0c025aac4e316a9373e07a90ff173a34745f08bbf173235446088dcf16aa0d9c27683f707fe090481588350a5a3aa26e7c1391b9e13546138c2f1a86335c5d18cb11ef209044288ecb0dfe1eac77b4f798fe6007c0ea4dcf83ea183411f914d0602030477f4c4d81ea43fc5cc8d511822452c45e8c930e761cfc5cd8d3d17fa2e5c6ab8c1b16fa2e7468e8ce117c22efc626813900fa35a46e784d50a760e5c7bc8f0386d60f726e7cc27185630b46178d431a66344c66b8ba318d632247c08cb11e06101c2028dcf1112453411789389b9f3b2c6e78712a29b223c44483029e0710ec1b5836d07923c0c236914d0472211c4288672a29b08bc17f8938a29716cc8a3c40308793de66b48f811a2630b45d48caf1e0608dc12081f51d961354447888d0b66182c7bc512f827203d429985751ade01f42c18d691f02344c6168ba909aa0e5c0fa83dd046e0dac7814f8199de2d7c7c0836b06da444489783e307320e6c003870912c144be1e68471139e261c4b05111880e10144b08007184a07cc1f1898900953e0621d83dd07ca101c1cd896f12c135a61b48b54805342cc6f089fd117a1a6c89780291ad214cc2b585751ade17547908f3314b2130c52e807d01ea44945cc8b9d1aa234746498bbf19c21cfc39d86610dfa451c7c08939048208fc86d88f9037207c4598879b1462169402c8171018e0b8a7c0c8bd01ea01f48928b991aa2324c39f86610e762e7468e8be11822160c41a884710a21bc435786fb014a0044012802705c609b42d2828b166204e447c830303ea07cc88880070e0e1014765843d196217147c05149985e1352888cb5316be350c6898c6b185a19cc26a896f2221451e8a388f9127220d4428912ca28f15ac7908d6f0a662ccc562912d10a224e411f890303e228c2896c6f10df6014c3614d69a25a35a401490b31bc227f445e869b15363c7432f865914b212fc2618a5d0bfe1894593807d01ea449409c8b99173a354468e8c93177e338439f873b12721bf448190db0f3601640b880b1019e031c17181b9047207cc8a28407139e3cba8a2c8891206440c389866f22872d9c647512d9ad200a434d8de113fa44bc85988bd106a21447588979142e277c4ed8a9b227a3c7453d85050cbe19643f1913b097e130c52e862500fa03d489290c317323544649873f0cc21bec02980a50d86002c0b8879a9ad31a6c6f089fd225e44b48598a591d522b2c6b489790ffa285c3f1913513ba141489d8b2aa283197c6b58f1c80531a6c85985770052197c32e85e11e3a14a4293914110de44d45655141959e3e6c0ed9134805315dc34d8de113fa44bc8598a59097e00a44378eb11d5229ec89e40298aee1f8c0149135227a2b2a89fc28d14ed44f67908a9b22733c7432c40298aee135c2f081d90cb244e489d913d0a0e25f4312838f001200a41108e20a27b25e450b89dd15822caa89dc89511420b9a89cc5771d32189289bc1d91f3544d64bc8a86a25f44bc3ee90b3153244ce7598ea9226325e42b58a86a25f42cc47787dd10c6207c4118e7314b244ac4ee8b2a9ce739cc6b7912d8cbe1974894c5e11e41449607a81889ce713642ea911f0b3a3cca6f0c69b2166259c4b18a171bc239cc4b18967152e28d4892912b0fc644a446b857715962a1c28285e105ce229c4508b2aa2571f8440f9126a253449451a8a9712c621ec3f187b714be235c89590c7165617842b588a1225144ae46b889f15e2229c7988d6f0c8644a685c8acaa24b2a5c4b187f90ffa1ffc565856b1ade431c2ea85a505cd39ce6f090b312ce258c50b869b06960ce454b8a35224a39cc52f87a5224e207c497512796562ccc2cf8af29ce7194c3258acb16661ff473951258fc21f7c43d87b714be) (ReplayFast.packedGroup 6 0x23cc03e8189173235445e88c1119260b0421e873b0b1a02fc44789d7050e105c5e58cd7181523ce859817b04461edc4798029095a0eac51e8a5f0c4215d4760865721c245043e5816f15923d842e8859513c2137421584fb190a417a8a0cd790dde0ffc4be84fb142e17ec4ee89df13c2165c45483171ec1438631085751d6225e450b89dd13c23d8477fc31716611ede859802902f6125c2568223075628f452f8621118227f43db885100fe06245ce8d1d19c2378649c88f9152e2cca1d5d0b3044617240bd88c1005212b424b835f1bc2295c1d58ec11dfe01f40c487ab17322e745cd89031aa2347469e8bd11822324c6708bfd058a10f449c8de5046a1004870898522813bfe428807f03122e645ce8d511a3a2f446088c9319c20b14160843d0e7624e40df826f04e63b2e4eb91029d8312b42ba843f9bca19721d5c7b70f4a214403f890302760604141cec11271088e01484ad075605ec24b80292166378452b8223117a10fc03e818917322e746a88d1d1822324c5df8be119c235a439d873f050614cc6b785831eea1eac6cc890302761bfc49c8ecb1dfe32ac18183071a8a07d48bdcc550c1d3dd642886670cc624e412088891ee90a0e45e84ad050620d47548de515363c7432b4283927223e4141443f805212b42ba843f210b379432b443f9e3a174421f90848447378452b817b005242cc4fe8d9d13e2088c3d24de1805212b46e94497892e37828b8c34b0aee455c32f916f8c363c726f0c029095a2d4407e8d5d93fa1efc64bca3914bd2d461a78de0892f05ec01484ad216603c407a89fd1b3a27c451c8a5f0f4a088c1d5c3390c42455a111cde5152e2ccc596889f15e624bc26c87dd22562a1c759417b805212b4859817b13fa446411180fd0755088e8598029095a05ec1a386211ca635942ba8d6f0aee16548a08a5704450eae01484ad223242cc1d5857710ea0d6432e865f0c2a186c24b85fa8d3720c456743ab805212b488c90b316a215d41d5835b189a1974769848d087f25f41fb43ab8756018c03f8dfd1b850eae2e4817b13fa23248c1813b0d360b041378271058a06fc0dd81bd03022e645cb8d511aae30446498b7d0e761cfc3808a3d14be37f433283ab22e21a4c6998c071aba10fc1b3837907ee2f9c1ca8d4316a645bc003469b97a22f546a88d1d1732325c0c0873f0cc21a6a5a8c029095a2d44095917b0276460e3d79181947e297a8bdc029095a4464859817b13fa0d6c3e381b3036a009409380ab230645ea5a8c029147a2d428b9c6630e7d2d465a88bd11aa22e6485d8c4ca2a7326c60ccc691831450632e84931ec2157c02b83c296a32d4401484ad223242cc2e48a3d2267313452f807d0f5e3b74898c43d16b7413c5cc4b51805212b488c90b30b9205ec4fe88c9058209bc13882c5037606f42008b51095a2d6c615800709aa00ec28483c31bca28f4249511986a637868ab86150c3635bc78e865e9abb2324160827104de105a0bdc96712c628e450b87bb14bd00a6859802902f61eec4fe8d9d130a35746f0835906b60d4c1a381390b92446403e817f17322e745cb8d511a3a355c6088bbf17c230fc60d9130a23315d488c5131854e07d4306853b072e146c184823f08ea2a2447c883514363aa48ac8f309bc305ec01487bb1bc238044678e04a23312fc52f8999133a2b2c8108456a223413c5dd4e7386da26f48854de193fa1eec859895916ea236c54e91329abb05ec4fe8d9d00521eec85980dd1aba03c41ad84c3189a06dc0d98a37133201346f089591d663aa446d91309bc321c44338e01119e2554489889d02f21d6c005868a9abb0d4c471895512b221c44338e01113a22843ad82e5006a1a2a0bdc0291aba05ec07a80fd1ce5357601490b30aee0d646ae8de12222394c32e86170bf613fc81e511190ea44426f0c3590aee37848a04d5d80520d642bb8d5d2252378643a8a5d21ea255c6f08ea89abb00a41ac88750aee42cc6ae911194ba43d44ab88951db623d26aec5770cbe19742c985fb09ae125e27e84ff1d322a64567417b805242cc8a9917302f60d6c1a38d5d222221c43518575097e3ac452f8979092d1a8e88881390b92232403e817f17322e745cb8d511a3a355c5e88c11192630fc5be82c1058a452c220843d1ad209bc13981bb037e0db42038bc5184a19cc39e8713191234cc6768b5b195a258400387db03e61a8c025417b805244648c0817b098546068b991190052088a7d8cfb1222a3c3c64f8c9d107e45966a88d5719262fe48b2510787360f8a111ce53220e190411191799f32255a88cd17322a600a48599179098646048c1918b231231344ed8a1712c625f488c518b836e06d40638127001205e28c4c0ab2242461e0d99185809a05e28c1d0b310e231344ac895713b6225450b88f512c625ec3ee912ca30300a4859915322f24602885d10b088146060148ea3189941268248472a2ff2f3c5dc82c105ea08fa8becd57181d2f6e5ed8c1b060e11cc23a826f080e30928bdc8711f2e31343c7849712f61bc28bccd5d222245de7788f96a22304e42e488c900fe400c5cc8b97173635446ab8d3d17a230446498b7d17fa0b04162914b088210f439f873b04de09cc0de81bb080e25d43898c891a6633b45ad8c2b17d213541bc853b2221357609c85c911923e445cc8b9d172e)) (q (ReplayFast.packedGroup 6 0x46965ac8dd69e773cec3395143827604cc8a18712a347001c38387daa343018c0c4519f92ce258c50b519d903e21f28cdc5d5054546666c68ac9092a185421551679226459a8cbc1b5232e06da8a0c6372282465e08687c4a32b04340075193820205540d9519199ae21248b8ccb10fb52eae5d58ec7005245c48c7cb390f8d4636778879ca2e327cc4ff8969097236aa8abc73b0e061c047a45141836a06cc0808eaca21f14fc870c1f5047d432e19f8b6304ca174c30b8f3297572eac76384b900523e2459c8358877b011c40d8fd48447088c13285d3077931367c887aa975727cc4ff896909722eac3128a35189a0d1c7cc8f3316662a947cf50b38bca41c619c8f329efb0a2c6d94bab93e627fc4b489851e7a3b1c25c8029189a2eac46480f31bf236b46fe87af21da04ec2a9818117322e746a88d1d19262efc4208fdc9bf337e403f8dfc975712e46268d5d0a660d4c2f28f33005236b47ca8f211bfa1ebc03e84df10aa271476e8b9d1736347469e8bbf17fa320412083e50dc6007c7bc897506f641c45d54c4d9d8e2d6659c80288f4b01f40c441ab86fa0ffa0bdcdb31b1a15f2014c02913e627fc4b481ab0aee443c01484b9035642cc4ff89f312d215dc3d2835506b205ec19f81391e7a0d2c07988c91d82195c2ff8b59010206245cc8b9d172e354468e8d5717a2324c6708c1b0e761cfc33186671e422a5c26f8ea9106a24e444489011e8a0af40608fed2206275c7304b59805212e40d590b313fe27cc4b485770f4a3b0432b86e98aee3c8454b837d21963aa20d5c02909721ba40d58343220106ae374802913fe06ac75a8c4c956b1cec39f87010e0619943338f488f4b3b0432f41ab8dd205ec01484b90f4a14cc2ba8d6f0b062ad485289f313fe25a44c28f3d1b5a29443d990cf10a2020c0a589031bb2163c67381ab18d207cc5e18b5904822d7c0de8f7c956b24c46b7857509720d3c08891570b3a166c1718e4b00662ad23d2c0290dd227cc4ff8969097242cc75a8a5f0f4a2942374c02909721ba4870834722032d8c4988e52a1c300a479e84b90dd2330407989ff214a438429985751ade01f430b818917322e6c6a88d3d19262ff439f90d11d6a429479e8b991aa2324c39d8b9d1a3a33844f989ff12d2261454b8b3311f224b449c884710763d9a868c97521a1438601484b90dd227cc4ff896921663b043128656a18f0df482f4ecb93460fda760cf9f0bbe2a7c7548acb0ffa2a1a660c5e50672394a374c17b005227cc4ff8969130a3cf425c90b30dd236b46f088c901e633026f0c35322511ba6374857500fa05ec014856b027227cc4ff8969030e2e7468e8ce11e4228d401489f30972297c85289ff12d242cc6f087ab120624e454b8b33218e20d444f8eb3125e1f745434de190a23782374c17b005227cc4ff8969130a3cf425c90b30dd2357446480f31b5a330609c8dfd0f5e01fc0c08b99173a354468e8c93177e2f84660873b0e7e3f74380866503ee241c41f869112c23c6c40e8cef1522344c69a4d5d8bca0d4c32f46e9805227fc75a8029097227cc4ff89692166297c6ae835f1d82197c32e8f9f0a4a14a44d286e91d51357601489f30972297c852817b027227fc4b490b31aba3b043d58903152e3aa441a89392046339a760c9f313fe1e944b44d5d805212e42f2865713e6297c0bd89ff12d242cc06e87a50c3e3c8454b86191d522b2c37486ef0a06269472583ff085a00341df47a5952e3aa4565912b0ffa21ea0bdc02913e627fc4b484b91da605ec2bb87a482f700a425c849713e63c644ff8ed312d205ec0cb87a51ade1924479c4191ec11e966f287a50cad05ee01484b9092e27cc4ff8ed312d205ec31087a50cae35bc2be841913423d8418b8b328f4b11247cf83bb092505ee01484b9092e27cc78c89ff12d2261479e90b302f644648c18dfd129a2324079813b00fe06045cc8b9d1aa234746498bbf19823f740fb8907107e1a4411f881d0a662a24754417b805212e424b89ff1da627cc4b4835f02f5125e1118d6f12620ef630a8f328447197c32e861b1f3d05ee25c8f190bca05ec2ba8d6f0c2a15f420c8f61077a26840828ab5001605cc3c08b3282f7179425c9084805300a425682230aee05ec1aa843e82f700a451e8029095a088c2bb8d5d0f4a05ec8b890b311e61724460849714be3b043e588771d6225e450b89cd13c23b2c7c88b991aa22f446088c93058a0b046b4843d0e7e1fcc00f81d304e209bc20b8ba3180b350c6024ecb81460ffc1fe850321420ecc26e800b0c2a05cc7b04ec1805212b452f82230aee35743d2817b22e242cc2e488c1092e1eac6f2865d1d82285c4bc90e11d623b0c040883510de449488987e3173231a44408d511936339c5e88c110e761cfc49c82c1087a03043318ecaa1c325e44be8eb12197096c1ff4ec193ba27847b08781166135763108bcb867e1972479c4db09ae186c86547a582f600a4256822322e215dc24b90b313fa28e452f87a5027644021d5cda91731088e01484ad04460eac1a1862102ba28f4729865d1ec216546b743ab805212b41118d5d02f62d4485985c91182125c51e84ad14be29443d988511bb233746a88c110756020c88d89b1219e1ede1eb8440875712b42ba8ec1034e416c1ff4223892e05ec01490b3044623042e483ab0f6e) (q (ReplayFast.packedGroup 6 0x479e2b9865ea3cb45bc525855b1e39478e59c87ba85c30b8481845c595c62caa170c5c505c22d641ad4d418ce62b7c6a08c6aa39f208437a4fe18bc6175c26e42e18b8a3f845d5906905c2474c80691cf1e39459649087e2a01b197c79985691e413f8681890691756171417091d3010a39c48f180fd013e3bdc05880291cd227140318dd30296297c50d8eb512d623248b291db16723f8447c8905120e255c706825f07321a5432e86e10bfe40346434fe1a3b6198c7f0516594362714424883d23ba23e459491150cba327c64e853322c9478e80b8f1d0366033c8e851d38aba474a8f0d0f712aa477e4878d66a3bb20d44278956a3af3c5c6c782e6947722ac45e887321ed0b862e28a3b175641a417091cf9ba6462c77b42e185c240c28e2d1c505cd46264ac8955202b24446d042e1947617140da81b7202e015c80a805902b605648348bab0052297c75a896b12f61bd404182e0a02b3ec480a8f1d1e42156c32e517f906a214c4ac511180ee0dac8854bdb85820c1c1408bce947728ec8184bbd85ce425c78b4a3ba0d217145d580291ba628ec5de917d0bfe2f6c8c48ef697b7154c2e488c901fa467c0318089012a003c0588ef70296297c50d8eb512d625ec59c91cf17b645fc6ab8c1b08ea11cc1cd839708060a9c88891c8a2fb3ccc32e84f30bf6136c2c04bdb8b92475c12091c90376452c8be8bdaa3af2eec5dc8d511aae2f445ed91b383760b128c3c241108206fc7b34bbd975628ec2e49069119203f46e9919f00c6171401480a11d5a021c42a80b11dee052c7f48a5f14363ad44be91d7230e2eec5df8bbd1aa234744838c93190646ca8ebc65d07ee187c1e251878a6636cc2c191c8977b2eec5de8d511a7a2f4465082c5037e44527d8c65f1e66159c7904f818d2a1b8251dd0691ba62eac03185c5005228ec8eb80ab14be3a8c75a896b230e0b860a58a1b138a154c42a80dd202e00ec7c08b3923b6198c7d8890523ba23e479982e112a9477650d85ff1652255446f88d30fc6203c70684050e0611cc39d8ddf1839476e39f91d99fce1b8a7c0ca1b115622f4461895511f22ca47878f330d2616a478e8fe30a123e0465351d79d5a03fc0d980cf23a2475678e855b23a7187c32e4a3b8b8a00a40448095202e003c0d980cf1672474478e85e10c3e197429191d311be234c51d87e2a3a70b948e68958a3a3197c79982e309ee3c828e7c8351cd6245c89651cd8ffe07b28e5cfc3239308fc12081f503e606f40dd8db89f4f3e9c39d51c78cc61b8a8e2c95511420a8a616cc2d09a9468e32f8e2109fa07ba8bac1b70366054c7384f8198320a9a6d8cb750eb5325e3ab86f495f3022404a86ed001e040c3ad45c58052171457c8db106b12be657c903096a72e8c5d48d431a262d4c6138f81000e135413d80c4978b325c6fa4af9a0d217146e98a5f175603d40148a1b1d463ad459c896b21fe0d4c5cc8b9d173623242e48d511a3a34f45e88c111926342c5df8be1187e320416082c52296110439f8af904de09cc0de81bf03762f14339807f10aa3fcc8ba4f539ea62fba616cc2d185e344c66b8b5f1962468a8e1cde5234e2cb456480d10b4610aa8e0d1bd061146fe6c683f707fa115c1c184a2a37b2ef469e8bdea37719745988b2d0aba20a455551b9a2de099430a85d51e6546de30d861504ca13742f1865ea36b25544ac8baf9222359a2e2cef7027617145d5802920d203d452f8a1b146a3ad451e8df512d625ec4be8baf167246c4040818317322e6c6a88d3d192632045a788f9120e25544ab88ab106a46ce7f98fdc969f060c6fb8fbb17321a4c34886950e061bfc6a88e0d1ece324c5a751b190e6255c89691af904e1bc28d6c87321ee237486151a993461ad45649123892603440b94d4f8ae6028c6c683fc99df16542154ceda2ba45846b34baf8ae6370c32e83f70a4a40aa532c08b07660ff2531c7df10f127262018e611fa9264e33d86f48b8b2eac014906901ea46a452f8a1b146a3ad451e8ea31bea25ac09c818517322e745cd8d511a3a34f46498bbf1902171403f88551fe6264c8768fdd0aa621024c9c8ab1186255447c8fce8b8b2eac83480f514be286c51e8ea3146a37d409c8185173235446088c931a162be48a58b9b1a7a2ff45cb8d57193a306c5ce8d1d1a7e30fc5e88eb512f625ac8d4802913921de434786f500c617144b08989132626542a983e29393452c47c890512aa255c4558da10e7e1cec46987030b92110416082c5003a06f43f99122932704e46fb8fbb0d1e272434e8993132a1bfc3788475106a17fc306865d175e14cc55f45c581ea06145cc8d511a9e33b46778d331a26351c65785c511f22414483895512ae2b7c3ed88ab1b42298c46985c915fd17166778d13185a33b46998d4701ea06145ce8d1d17c22efc5cc8d511a9e37dc7dd868f0dfe1bc456f88351b423c6c48884d512aa171453288ab15fd2be62038701087a1cec57c89d89ee725843538f7319d527264c48961139233a46a18d06a3570e6c1cb8f70a2df197c8b7865ca35336c40144afb8bd23de47998ba3175217fc6f28d431a2604e46748c7315f6258451386a8a34f37942494eeb80fa238c4aa89111de2245c3f1813b0fca061c5ce8b9b1a3a34f45df8bfd190209041f286e3003a13b40ea836d1dd619d2636cd1318d9) (ReplayFast.packedGroup 6 0x295c0148de520fa23e43c087cb1a9e31348d48b99173a2e6c6a88d1d1a7a324c6708bfd0e7e24e43308abd106a20e442286f700c6434a3c0c8f90f561e044278ac912723634673808118d22e848924ab38c821efc5ac83588f7f19041708bab00521efc6eb8df5130a2bec3e38a510f660d3c42988bf120603f46ec8cdd19ce338466d8d5118d234746ab8c931786320c65d8ab51fba07cc34a806d10821b84559881c95f71efc6fa898513de375c32082e114ae2eac01480f516a60d4c6fe87af128a252c42a807f027606045cc8b9d1aa234746088c93177e2f8469f907d1b4e43b47f48afb0e75369e42a8985116623148778b311666369c5728aa50aa6137426f9112a1df44cc2ff8f2109be444c29f84d5185e335c65890ef0fb544ce2d89146a227210411f82410fb607d415b8cb1087a335c874c4032291369e42a8b311612369a83ecde516622ccc57289a1234e3be656480d108552d4e3df8dd7175603d432082e114ae00a4429835f16a641f43d589031272339c6348ba121fe1e9477c507d96a600a442987bf1bae2eac07a8df5130a01fc7f4907d027243fc5cc8b9d172e354468e8d571822324c6708c1b0e7e1cec49c86630cce23f448087db1962335c6788bed12c2101c38489cf087a10ec706847109d2420e1cc8378a0fb01fc5a987bf0c820d7c2f4802910a6375c5d580f505c2295c6f286570a663be43d289c517322e745cd91db1aa2347469e8c93177e33845fe873b1eea3c0e1b483e49df337d44f78bab20fa363447588d923862a8c3f14b538f7e19041af85e90052214c6eb8bab01ea37d44c289fb05c2295c45588ad116e2d4c09d8903030a2e645ce8b971aa234746ab8c11177e2f846708c1b1df23c0c03e8553217e3c6c3059133054d3c0e48189851e0617fc79090cf0612137c3ed81f3195632c46a28cd717e230bc0fa83ad09aa100c2364f038cae36cc2b38ae51e2e2cc45968a8515461f7c4974ef98f7e375c5d580f505c219045a9813b030a2e6c69e8bfd173a34746708be1177e2e646a88c11120622dc45688ab06be00a44298df5130a295c83e807d0aa642fc78d8841047e090426887db03e632ac6548d451a862fc45d183af1e0607525a9c7bf1bae22dc456864106be00a44298bab01ea37d44c282e114ae1eac03f912517322e745cb8b9b1aa234746ab8d3d18222efc5f08d3f18362ff46408b5302723be42a989c507ca0da48414ef9916e22b445585e910a6369c2ff8f2109be420c29f90cf0fb632ac6588d4519ae2fc463a8c2f1df20eb478f84d508da103c7064ef9800200140f982391df20c02867c1f712020c22841c841047e09043ed81f3195632a46a28d4318ea2e8c6e4cf791e3d369e32b85331b66210411f82410b062b943ed81f51e2e2cb46588a611512335c55f8cf1185e26e44b084d5080e13ac21e4b5397561efc6eb82e10c8201fc8928b9b1a7a2ff45ce8d1d177e22dc45688ab06be00a44298df5130a295c83e8553138a210411f83e30fb607d40f98dc9075d1efe1708029231e00a45d582e123c6190407a8b5906a637f43d788c916a5190617080290f7e29fc320918e94ff40348f885e31e41190617087bf23a6403478e8bab01e216a452b802916b237f43d787bb0276467c4648a7f0bfe3794790864121fe137c8898b99173a31a46a88d1d19362f445f0873f0e760b1433186670dfe1c0c7a28ee9120e08041844a7fa01a46ec32e859904c91efe1708a57175600a453f87bf0f8e1ecc429918713f637d47d889852106154c0a58da701fa22fc8674da79f621f1c3df90e90bd23ccc790861909ee13e46d380dd01fe433c4558bbc9b4f3ccc2ff87c70f66240c8e882ed04da22ac1838da71bb1461e01482e1231e29fe1708a57175600a453f80f1230e27ec6eb8df5130a420c87f8b99173a354468e8c1119262efc8cc8dfd0f5e215403f8fb10aa6210411f82411fba07d415b82a69f633ec42f185d71e4236cc32e5199975629fc07882e10052295c8c389fb1bea420c87f8b971aae306c5ce8d1d19c22e646a88c93182204e44c28dd710a622fc39f873b1272240c47e89010f5601fc7f486630fb632c466b8cf112c2101c4e7843d08e616a42ff8f32a10737948418f330cba178c2eb832d0b01461e5d58a7f01e20b8401491e311922d646fe87af16a7215403f813b1fd206045cc8b9d1736354468e8d3d19262efc640873b1fe643b457dc553230d29fe5a985e90cbe3ccc790861909ee13e457d88e523da29fc5de4afb80520b848b7855300fa2eac5a98dd7224a2e7468e8bbf10822e6c69e8c8117fa2e5c6ab8c1b19c22f845cc8d51182217a47998f2109be379409c85ff1bea261407a8853047e09040fa81f3054e44cc48187ab138a1b841f286e306da2bea899c3070b0e42fa5a9c02905c245bc2a98bab23c603d48f48b99173a2e5c5cd8d511a3a355c69e8c1117162efc5be8c1b17fa320459c8dfd0f5e215403f813b1fe644cc6b489c5047e09041f286e303ea07cc00f8f79054e10c45a9516fa3aa3ec2899c2e114ae2eac6f2916f23ca3ccc2d48f1d0bc244cc28f907f880239ea83ecdf51b1a27bc6eb8bab20fe12548cc80cb20f947c6799865d0bae09928f7c39307f147b628e82e905da167427b84dca107292c6c685e30bae420a8f5c26d05cd47a63d290ff23c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36061a591b89a9f12cc8a04223893e088a24bc49f092d2d462558b509a7f0cec8b64cf1867645a2009c233002532c63d58f92995f12c47ca4a33896228ca654c16f1e9515f624f857c993b216c7214a31867228c2649ceef1e31320e2508ff4990315bc7b44c5381fe3a12626c01d1ff130be5a48e56985b00d48234c2790623d5260dc6211ec130461458bfd925640fa5e8c89f15e52e86799865f0c2e09925cec169001d2d3e0b5800e95f7041c81b48e983b61f8a46bc8e911ae1f8a55bc439079211b2557c2ed05d2075c144800e9073059400745cf848206e417643bd8e961e62170c2e1097e130c52e85cf077a0d6441c806301023ebc37c86fb21ee255c4138801147722543f148398b9e0ef41ac82e109862eac5d080f5095a04e452e883913f637d44c28183173235446498a3b1ace23448da4a3b92760d6487b8957115638fc40788271fba46b249dc35915f63ce44688d669073173c1de835905c2130c5d58ba101ea12b409c8a5d097e2964014919f1072060c5cc8b9b1aa234f46498c81127628ec4e28ff30dc21a5455a88ab236928ee1ac8a3b207246c249dc183173235446498359106a43dc4ab88ab11f21cfc33087e7236220f43328d8114522d3a41cc35915f620e44398d6710ba24ec44b88458f361e5402c86c090733bc44ab43bd85c2130c5d58ba101ea173c256813914ba12fc52c802921fe2e645ce8b971736354468e8d571a7a30446498cf517c2338464e8bfd077a018c0408b3913f627bc6fa8985155e240c41c8939115622fc1a585e9184e1964132856915ca3c5c5968a850ffa267c37c4839906a20e442290452032306c7b386610d1e26ec1b689770ef210ec55b845d07bd0ef65d582e109862e8407a84ad21fe2e7468e8ce117c2173c09c8a5d097e296401483bd12062ce44fd8df5130a2f4449c88ab117e0d2c2f48c270cb2099457291d716622cb44508829125d309e1a585ff1e420c1c0ec91ea97a3240c07a90ff173634f45fe8b971aae32745cc8d51192604e441a884f1072211460d8bd1157a434a60dc7390ee6198434786f097a32e6c69e8bfd1732354467a872d1ece26ec1b68977156e0f921decbab05c2130c5d080f5095a43fc5cd8d3d19022e7468e8ce117c22e646a88c930b9e04e452e84bf14b200a459c89fb13de37d45e88aaf138a1b84371868f0cc6436c45588bf115a0d2c2f48c1b11f2248449387e303b60b9c1368303060e14541de4aaf97a21ab455788ab117e0d2c2f48c1b1242249c3f1886d03b61be417682e701923e1a60dc7951b0a229445191d697a320d442786ad2186406437886611012200439f8739117e1bf41a585e90f322dfc1764bc3872e0f8a5d0c5cf05c229748d283591742359c46791b497430d6487b895716c3245c5ba4b5f86b22bec5ba885d122a255a551c9171546449a57dc35923c12ace64487108d470e5c23645cf85c2130c256813914ba12fc52c8bab005201f42a985cf0d46375c6fa80f521762e645ce8d511a3a30446498bbf10822acc8998afb047e09048e481f503e606f40df81bb080a30b45b64afb8aa601f409c80f521762e7468e8bbf10822e6c69e8bfd17c22e646a88c931822261441a8855109a2bec86986ad0de21be4330802b014a1cf4026902c95f744cc45588b3129e1f6c47c8cb119ae30bc57d860d054e170c26a4afb860e0c2415881f5054d2ace1a985e911ca2acc4ac89550482207c0dc82e705da44ec06487e3238a1ff4558cae51e2d1a8e2e782e1098600a425f855300fa12b409c8a5d17562ac407a90bb17322e745cd8d511a3a34f45e88c1119262efc5fe914b1ad2210457d85c911921a8c21e8441058a10141b581bf21a626bc5b04afb90820d4c559823f048207d426a8c27185e350c66b8ba319623de457d873e96a745748b08da095f722c446187da956720d442a917f12ae22ac46f88d30e7e1f8c33091ae9563173c17084c3005212fc2a9807d095a04e452e8a59175627f44f88985156642ec5cc8b9d1736354468e8d3d18222efc61f8bfd15f6172415381f50c1a0e5c11f83e31562146a57dc13921762e7468e8bbf17323544608855300fa0d4c471917f12b2255411f824103ea06e415385a9227636844e28eea956704e4078835311c645fc4aa8f2301ba2efc12081b905ca0bb42cb88a11e3a190c5798aa51659173e17084c3005212fc2a9807d095a04e452e8a591756214c5ac8dd71bea03d44c290bb17322e745cd8d511a3a34f46088c93177e33845fe8841047e09040fa81f3054e13ac2e788bf226606fc0dd8c2d0e75173e1208985047e07d415384eb0b9e1cfc39d90d10fe63dd47b38aaf8d5a436a2e7c4eb115a22dc3ed8cad195234cc6a18c531746173c0ea840306d610ea3dfc7ff0fc51e064208fef047d1906026817100160292170cbab00520b8432087bf06aa0d2c1ac80f11566375c6fa88bf130a1e0409c90ff17322e745cb8d511a3a355c6088c93187e338460d91330e7e1cec57d87ab1b32240c37f89391072211455e8aaf0fb63d9c6588caf12ea19c466b8d13088230bc5af85c3000e135430683a303fe146a57dc8bf109e198c3328667127223f448087db1962335c6788bed12c2101c38489cf087a10ec70684710b86420a3c0cab31bea261432087bf06b20d2c6eb88bf13de2eac1aa80f105c2) (ReplayFast.packedGroup 6 0x2fc290bc4190b4d48560ec84dca4271a4472f4a6594ca003a908c7190f35483e60a8c62a41b482c5ba885b1232255a905c95912aa244c700520996f64122903c209075e2fcc5d9520581ee46ca901c5a1085533160df88bb0589215e6628856a2eb0d5c8ba5201828247fe1378306a3fb243c70051fb92aa1d243cb51f9837e231c16251f7837601e412051f5880a039421e51f384de383a8f7cea11746313422051eb8a9647a60de824082f300240058178a3cb101405a843ca3c70dac22051e1945211ca8eac407144e11ca8e9cffd23dd47467cc8954a38b3d3c69c8a94a0b3057c82c51bf9676375a8ddc9fd146a375c5518b74a37306dc0d981531d5946de1b583e4a36321744ab51af8806101c7b851ad86a645ba8d4c94f2337245c8ccc9110fc5465e1ac91b4a31f3234605518796ce323c388517199921a84663516d906a21442bb8eb0a2d335bc32b51619bca37c456451438cee36843f19141922e253a895c07f10aa43b288ec05700aa14c2889cfe122072a6c754508780a2421a877cd8d07f143b64df86e293db3d8406c8f6113da1ca4451889d1661435609f840504de2e24855cc2308e142565118a1f1b99423e6f285d1211b3f8432b5083917622bc3ed411f8012003408f507d8012003408f87a702b6021c0da4103821e040c007416d82da0ecc5644b8d9532249c5998e890f2a3c8458188210ad62b3a533cccb1a5645245338369037a151c5c68bff07c9411e52a82a7208b30646904fa98bae35bc2f18f2119c6218c7d4503f9c3a40e45968b05159540e65238a4112d140de32f865d0bae14a426e502d887610e407285b11b714066183830904de09c40fa8db89617178c2eb8b0b202213727fcc35514fd3fd65728d6e9fdf018c0418355036d3f2e23a83e3215a307a7e3c15b02aa003a7e0cda1129d28b65168cc91a213ea62eb85e309ba2a6c2bb8ce310de45945994eed9dda2e6a7d1c7ef19953dbe2ba8ec29e5b2b946d94ec19bca338c32b4e899532249c5954e85936a26a448e4e818aea3aa48398eb11aa229c429689a1078a40ac004839307fd380e1a5821304221f8c78e911d09b90a3e14784dc9aaf0bb48cd82e49aa33bac7584d459c02046e4ac811b12ad350e0d981b702b6055469ec095001d34ce0d981b702aa3ab2693c871129d34763a291049a2703ac0dd817f07560b12030c00f12d220944ce80609a1b38044ab4d0b937e270c682c57507fd0dc66658ad11b9a0dc4773411b922a2dd2084c1090236003a681c0372155218643688610fc533fe32e89311e6533f654d8f9e99f705b4564805f0f3933e6590879a870b0e1453c850699ef21ac8844cf596323e8a679c9631d81122624f84888ef71dec7014aa392ce2a8a675c96321a933a60808f6e99cb2cdc7d44cd785a23a2262dc4a51d092eb662d8bac97df316c5f74c0d98b630325dbcc5b176d332e66b9170991b335c6464c7999ae31e2637ccd718dd2ed666b8bb49917344c6454c779a2631da5f5cd1317d530266898c0897e7344c5f94cc99a663a0261dcd331875135669984d4998f34cc7964cb39a66349a5f4cd3317d132b66a28cb29873351461c40079a8a001a5d2cd45174931ce6a18cac98d3350c639451b98d2146a062cc690189008e634802297b331a45ec4b8999ca2e22025cce5009532666728c98994b33946524bd799ca2f5a65bcd1d196d2e1e68e8b86970334745c04b6f9a3a2dba65ecd3d1979312e69e8c4a987b34f461e4c2b9a7a30aa5c5cd3d17152df669e8b7c96af34f45ab4cc39aa2330a4bbcd5112ed224e6a888928fef35443fb44f19aa213c25c2cd5117092dae6a88b6a9977355c65d4c4f9aae313a621cd57188530de6ab8c369723355c5c84b839aae2e0a5bccd5716f1276668689d89987342c4ec49979a06265a65fcd05132d32f667f8996997733f44cb497799ea25da65cccf912ed32de67b8976996b33ec4bb496199e62582659cceb12c132b66748960912733244494cab9996224a627ccc711252076661881c989732fc40e4c4399762072620ccbd10391fde65a87f6987f32e43fb4c3d996e1fda3edccb30fb530ee65687da987332ac3ed4591989e164261bcc4b0b21146e621851a986b310428d4c33987e146a615cc3d0a352e4661c851a971f30ec28d44f1986613c25c6cc3709e12e2e61a84f089ab30ac26a40c5972203125c4cb8f01892e1e5c680c4970b2e2c0624b8397120312025cb8700952e065c2804a96fb2e0c0254b7996fa012a5b9cb810095008e5bc802296d72dac0114b6f96e6008a5abcb6f0045001e5ab80068bfb17f4080833d1ce2465a374c4b10dd135b66d18d6c9f2b166c7e54f7592c646fa760cec10bcd12264f384889c17267c7054af58fc22bd2701c7851c0517d626b85f4826f01a409b4aa38fc22a8a221c44321293a2e3f08e8a9c131f847044dd99bb21f1a7b7c4a71f8d3a261668e889b2f20d46cb4af98dde2be27b4d1b723e13d5605e914282f712740bd4d7f893a35fa7a5c82322553c8e44491029e331e847b74d778f6a35da779ca511de53bae810908e9d0b136c8464e77894e35ea735c1391f810cb626d832c91ef214c47b4e57867e39da721c8531cd537ee3058dfa9bff13a46ff4da7967e374a5d0c33f17412d7e3d18b5e96a71ea45a94d99894a4792525c4a51495)) (q (ReplayFast.packedGroup 6 0xd048d8536790620cca41cc16b10714d9653b847f06554d868d287bb23764d829b1d1a50f764d8617091d1868e47429afc2e125570d1c95551bba34a46ea974c63325d14d7631292e8a6b718242de85350a823c04139830717b62f7400c8da9057d3c066658d4b22922b6420182711e024c1a9acc3e307ca0e6c1b68dcc8cd334bc8a4866919954d5e0dd8ee6a6ab2a5c4b4535394ea49229a8c62b1d394d3e47d88af12714d36302839708e94d2e1068fe0a693248438a8b3308fe1e6a9a3c76b0db54d169248b32a6870a2c6b75341880a11b299fc33f041629da99ec8631dc94cd644e9334a677027c43b86faa67328a448e51cfa39e1bea99bcd791d654cd64518b2aa6672cc44148b2c95432a843f1533182920e6423a532f9d523acc27c8a86a65b16ac8a4532b869607642f082eca6530a2c17452c980d204d40c3505386da0f9269ec28906551a1e0448d3c8d0b32346e646838d0e1f8c342868320a6003a554c9bd25911ae61db8aa913491a1e35b86b90d0e25a2993c7c504160cf41955325a46205ac10b8330a6471ab44b4532187ca0f8c98fc39924f94c7653987e2a63738545938a7b0ae22b3a984c691107e1b82983c2710c160c1a97bcb75127e405654c8b3296e317249628ea71cbd2d8680a8b6116e11d663498df68d6b46943dd80dd20d24c1c35a92f71bae3cf44fe80290eb216fc4c28e05152e067c9849317095202040c48b99172e3afc8278f4118c610f4220836906da4c644a78ea911f23e64299813b0c7e180c3038f4f12c227444eb8776a63321d44a1854d166617fc31f53179c0a16fc09e818517322e6c75f904f1eb2318c8a58441258a4c5c4a78ea91f3214cc304863ea62f20d443a8d7d12862ccc2ff863f0a8614dc7a7896112e225d4371531594e6459a989cb7512923b9654c8ea88eaf38145ba891710b6255a3aac7151c011ad683493070eaa067c8d288710f7627f43ab8dcf0de21ad44cf8ee4a62309bc8c34ee5804a3aa400783f3251609623aad1a510e21eec5b8895916ea1d544138ee4a60f4c1c6eb530fa36a25544ac891710fd4c3659d84c2a60f46949838b3b26170b841a35309a34a1eec8348ea31de227f43a5879b0f2a031c02c899f166611fc0b88314a60f46943dd875912aa3e64982cb3b05c140565b8901512b14c0e48b89111b4244b2980c3690a920f9297fc13523f704bc773411b823625548fd882116e94bf66bc8deca5f7135c2f952f984e23d3a97bca5920d13c2e5398a7514e24bcc3f184dd12d2385c1dd8f0aa5eb21bc3f152f395322a6c3f18a7b09b94bc61dc8a9707f6014c4d252ef95e2227c26e8a9b16654bb659889250fc54bae15b8240a0330c240f99018a5d324ac59952e7847e08e427281bb1e9e45243ed869f1b7d4b965828a711d6a2cb25e1c53d17854b8e2d282a0a1f739b47618863041e39f453a90faa5c33f8432c52df9d421a6416b52dd8a6635bc11f81f114614b6e49587e2a5b32494146913f00aa0cba96bc3330c960caa96aca2907361ddc23880c30e214b4e1318ed904414b46492913ea59f031c0ba40a5804a0292966c52d07854af695e9148a59707c418052c986da25da963c52d07f54b16203843ca5870db422052c183e24afe47c8a76a57b10146df52bb886e4aa4236528398324a0a111c35904454ae61ac8f88a56f21cc05186f8a56b34bc15d52b3991a1c42958c88b0581103e003840f18514abe33c86f0a2d745ac6b352ad864e3c747c752ab85b62552954d04f183941a68d287bb20d14a9e5b381f91e9d4a96095813905b61e6a951c3f907fe147c1e252a183723e6a94fc1b900714a766638ee109a9486690c83aca53719dc3a3879521e3245487852998de21d6c38a8da0a52f21cc4ac5295868e2dc448c891316ea36844ac505d82de4172949cea103f60b5a948c90d19a730ec669528f8a4a0f0a946cf6100ae124a945c00b001a02922b4c5e10ad207642835289886e10147734e6f840e16dc2d58e6ea50f2dec236528587ca0f8c1b68c24a5072dec21b83cb08d94a0648e8dcd15a209f46df527f9d7a2e8c0e9527d86d60da46dc527b88ea30845f05279880e11ba93bccc5240a36ea93ac1bb047149ce2ba8656a4e318b41d8526f825604ec3168ac8a4db2bec557526b8a662b2a934c6930d2a37341b683e507c214341d75267989a10da7dfc88f04fe3efc3b952659762081a874cfd5199643a473051e98a8e47a2931cbcd191d498613784070e21497e31681631ec1497641a8268a4b720d475852599f16003c0eb826aa4af138c21c52558d2a2de2929cda3159546968d28b411bad49466eb89fd152e2b2c75484ff249f1ff489a4d9f92061de46cf86cf127149367758aca9e2b3c54388524b880a10da924c62b0c621372923d219075d49161f290ad1735490e05f82c0a4830dfc1ff4aaf866a2aba91fc33505d23894318820d14ed48f61358e21104a088291dc3af0cea31bc5fa5239967217a47994d9f8ef211c434884051b3d48de203891ca46b083c49483308d0f1a1c00752338416003a918c92312521f8a917c2650ca948b619f91f1174248ae30e8fe0a45307bc0048174a44f06e4171522598da2b42911c3b302d22b22910c28b09b9487e198859d06553d0e7a18772a43b3dec90dcbeb06f144c609780e1080a44c40c25219800e) (ReplayFast.packedGroup 6 0x2e6c746807d15322a6c6f88b230fc613745388b15113641cc199883512fa07c428381b904714e2e96d848b9ade122c7548ae31af14b6e57292daa6cf20a49b352db89b60c5c18584ab094a122431092db271619642bb8ac3158a01f478b88ab272a38fc47380f5224a2e646ef873f0cc24e5c24d85a10cb602bc02e804f0ded4e5e4cc8a4d0f9e44b29cac82910620cc29c5d2db06161884329938327164ccc976538b88f2169c54c82990fc54e0e435937194e63ac296dd3931c5a11de49292da862f0c2c3108483062e11dc19085a516610c5e18584830c4235bc32c831716662cc4245cae31ade35e49798eb088ef0c2c23b86212705108e75989a514e225a2185c62127160c2c9b8916908460c5c9c185a309162cc2901d3930fc5108e310937122d249cc9c5833f0912480c19c80f10f4a2e6c8568b991bbe195c299807d09b60c2c2118c1b159210942d1839507c60f744db89ab06d62cb45988ac3152e24b478b89690786281c455803b22ad4e4e435925f94e63aca211c42301e21e946188d1f1732377c827925f00764e0c50d84010b4629346f8896b14e23c5c50388ab14aa10ec4d5836b22ad497e50d80f10f4a30c468f8b9b1d1a2e646ef904f00fa160c26d800f20ee004424884010b4629346f8896b14e23c5c50388ab14aa10ec39f873b138626ac1b487010e0625846e692a718de08dc0df86728847136c26c800d02c6108c92f9391a0ee12429b8c62126e14e062a99380a71f1abc007536393c213d2185c62126c60c2c5a191688e9b01940388dbe86174e2c185862109b6168414c84911836195c9018489271618849b1874d271b2d0c2ba474d8a660e5419c80f1067e01f49c287a520ee2e6c028805f215a0f8c4e18d790df21bdc4ed897b14261d329c5c6211e654e0603e885303124dfe11f8e8d173548be06e80f101ea0a2c47684dd09ee0bb2901c621245d13d606a9202891318842f3849f245e122424f862127024dfc2488c1b133a0e542f386572166147c1e18009001a13d426c8d7b024228329c3d0ad06ce0f726bdce4b14120e4227ac5e709ba35ec27a80dd1c954dfe24f85e70c4210649bf536181e62832917c3431e6535ee8b4922f138229f62a9807d26c20f8a244d381093e188453e8d7b0836003c2449222a1230a841994d7b893e18842488c1b1b1a424253ec49f06fe35ec012938714fa306c848c9db1f5728244b44a7d8c420dfc6bd8025212217449c3802d0bce106420e848709ba25a453e8faaa123127c84884909af7127c2f38e4b141227dc20c89691b6635ea9c4c8ff12714e1e6c6849f07f14e0624f85e70c424e049bf538596860d1a9c0c49f0bce188420c938106164e0e57285a6a703179c799537fa6e245a2917c33f245d4df603e8186a6e32d0c9b1c3471e653eae9388db31f554d866008c3103114d2659d8df4a63322ac4ac52c983ea07cc7db52998d1a00243615245912e1c9a8fdd2c901ea44942d5818500ea47ec7bd51bf938a020437151bba0560fda8d2c7f910f12e760b18b9c9a7b059469e5069818e4b3c72bc00902450b7e78e82df1cad3cf6039836b248a060a798cdd7229139065e193209baf31bc3394b8b88b60f7228dc3970a3527f633086fa93e31fe443e47bb9e3a195235ad069234a1eec8df89f1098612ec25784c11b3a18248dd8e0526ee06941a8854d0b7a18fc62f8c5d18c2413c1408e8d1bae27f452c91f5152e2a8c35a814b148a020c72088f91222250c183930706121f8c7598273239207cc0fa81f70fca2984114927d0fb62e2c7a74e41929e2cac41a8ad52392100c1388c36948b21c46f587859222253a35ad1a50f7646fc8dd906914b227c48fe819526f61ad43c28915121e1f8c4a189fd23be13042618eb31d52269453d851f0af51ad68d287bb237e46ec8348a5913e247f40ca937b122a243c3f1894313fa1ad43ad8a45100e267c7594d9d868a48324f8d1a5237e1eec35a90692376381494c8f310276367425684a91dde28f479e8081030e2e5c5cd8ebf1e8242b46318dd713fa27c42df8a9726323acc754894f0a6613e447c89111e4e385489a86070c06201c3ad86fd0e5239043b980b1072a1a5498bd27d07b949462a683e49e7b367483484a9253246943dd91bf2376381435a8871129e27f44f88911152e37ac8a18ea90eb64dc412c4d9da5323cc409d91a50f7646fc8dd8e050d6a41a49a493610c12375c79e89fd1b3a29642df8985152e4c5c078834d00fe3c9c29992511d522b2c4338e0112862a1c2828b2b114e0baa9a4d299237646948df87bb20d221c49b18f3d129e13144888deb22860fcc0bb93029e6346948df8f99269228f43198f30a69346948df87bb23763e644a788711a7e38141a3929920d2375c79e89fd14b203c44c28a97262d4a668d287bb237e46ec70286b520d24a647518ef113fa36744a78a971c022ccc99a93490f361a2c18a537b929e1d543cd468b929e219c70087150d161d6a8fec95523fa256272ec85b12ae20a472e537981d646ca345c68b0f3600240058170a6ef0d5c8da51df86ae25548ef8958a6eb0d5c6b38956a52f0d5c94b537381ca09bc1605371a5161ca29b7c34d252d4db619d8cf126d725544329166a6d30154007529b93460fea94cd06914b246943dd86b513fa1ab494d9298a37f46fc9b051b19232))) (q (q (ReplayFast.packedGroup 6 0x99c54d81e109b94ebe5da8ccb040e23f418253ad920220dc49c53ab91fa332a9d4c305060224040598dbaa74b020c2a793a4a74f2f5c63253a58a664cf29d1c9031d453b8e59589e91dc54e865a48356a73f07640eb939d89ba003c2c180b11b714b964c783e507c2143402486a9144a0eba81fc8830fda1f6a6f3c7bd16c21d0e9878e048933275c389918f082d123e19a82ef1bcd0b6606e90290b5238942ee82d105ba17a42f882d9091e12643a18ed91f36379c0318b7f03e2149c106852b0a5e032c0838189172e0a0481f8b4925ca126c59981390c1223e418452e59d46364c09d8903061140fe8da895311f23bc409d83090c12126c2488a3d099a1f3405147438b5238942ee82d105ba17a42f882d92052123c24c85ef0e86149c297903ea1231ebc5bb5087825a3b9a81fd03f168e2d249728acaa07f359c488887d95c62cba3a1ce2110fa21d46b3886910e62444571930f115240443be8743019a2794392487d804a2dfc06e887d2122018c0c48b971d5e2d1c54d886f10ee14c484387e3072a02a457185d1207e387459681cd027211d45128eb4a12314a45a38b0f159521f692480ae893303742998e9d0a3e148c29085610a3a12640958b7f04c621f453b8b47208521f60c28ebf18c618fc5a28b471b2638a46b3449981ba02bc24c81cd0c7e318c75f90fe893312640658e1b0855126624d8491099a28f2247ce2505b217a416e85dd01fe405c73882111c423a745a28b470f8e4dda244c47507360a9a193cb2d26662aaa188c9f9141625a210bcde5094a195a08cc311042e0464193864d09110c9e08c8fe1042e0c9c327831109132d0c8894327968635aa188c1191fc2085c18887df0fc218844928ae3165e2a6c43e833f212229fa188c1190bd2178c7f085a9091218842478521041a14ac297938501e24e742528327062212446e88c17186212640c4539d81e207c441a807d0f4a2e645cd8c31209e3a3468f823f0aa635e49ce8e171ba20c9424d539d938643aa9c2c62109560d0c32e448f842e04647f0939d0c9e0cfc247881f16864e82247d39d0232193c32882170bd23f842eb8621091e0ccc15080d5092214b49c2939e891f123c5a18a9a891f14c42478b32a73b04642f485d70c424e741988a7702c60a829cec1191fc2085c2eb881f273a2d0c6b793a19af22a6c86c539d903e1f8c9cdcb4310dd085e7cc8216a72b29cc5674217891204647f08347064e17a4310821703e2148410c820d0a5e359471f84ab12a62554078807d106a1e945cd8e8d047e154c70c5269a612332c917cbf524d1085e08c8fe1068e17a42f185d70c420cc453b81630542229c10b4327894a0c9a81bc9c314a9085e1a38621085e2cbc72d8483206d0466310922f068e085c08c9395173a0cc29cad22f1f310c2e7b38776823348bc7cc800b042e0c2c08c922f068e18841988a7709060c4e2178e2925c5085e1858119245e0d1c3108659094a0c4c29082170012002c7cc93650b02087c61384d90fc20a849ce832ea6cb083c12784259c7e254a10bd22f1f3248bc1a386210cb2148408c830b094a0c4c4e084ab0912085c00681630c4e0cbc13280d500fa087c412895311c244942128c310936347c87542178a42003c0b4820b042e0cbc2c08e3f09b213e415088a71e2d046691783470c421964189830b0956129424488e5272a4d9414493a105da0464290831d12a62554412821f1cae1d4208cd22f11ca0d1c310830b094a0c4c32c939526ca0a249cd922f11ca0d1c310830b094a12ac1898659272a4e841769365051a04647cc833112a625540b787cd1b414e869b2828d051213dc2c085230a424e6c0f291670fc60cc49cec48325d14e6e00781691f320cc29b2c8e505ce13dc2c085211f324d929cac62104ca0a2c17381d7048a2e74057522f96860c4a848cb31155a120c1984fb997b234826b8c0c9005a003a23dc7ef048110961ca8a7d01e235c419c86590a3e48ba189c30b062611f423d84a50956188496d807d091210945988b2d266610bc492892d0a5a26843f1939b078622ac47588e70ff2200401d805f00a203c47dc87cf17322e6c3798ddf1eb2270c9848fa6884b2b945718d6f0cb20ce4212892b16321f8c5398aca884b2ccc29689a10786003402d90908627188496d8313084a35bc32c8347272a2b8c570939d273e2a6454d8a9725e61f8c26e89691d621ffc4be8506a73f2b2c5998a711be14e764958b1921b14e56310939527332c54492939aa72b122418584ab062618842128d6f0cb20d1c96d833901e2400c4288ebf19c222ac76d893911f22cbc59884832729109618584a50626270c255862125b61224572842505160a6407890031d7e30c46708d1f27364e6471e8e3ea73321449cc539b962a3c5c495931ca7332b94455893911f24e5e59890eb94362952212cae50c424b6c25584a50b4e35c42128479165a2cc42178a9711f221444b487a514e23afc78b8ce121d54e2e85c8f16a6cf0d1c16d832ea6c71f34976c2db12a535c607883391ae13f4e28b80451fa53ede11f8a2f0a2e01147db52db8aee0cfc32c43179862347c52a43138c424b6c6b7865927160c5c5658a7509ba14c41898b2e862f4e2c31092db1ade12249c18317272a126c9b1936725d94e563108d6f0cb20cfc244830b094a12ac19c80f10f4a) (ReplayFast.packedGroup 6 0x77c9ce84ab098612dc51d87b10f7a289407e8a551a2e413c22085a9268d28ee87b8a3b12ad4e7632f865d0b26149c26e528381060204009835500c614cc135806f00f64a0c107820b0f8a003c9ce81e122ce1f8c14b8625065d4e76105800f041a14cc86b84dd052a0cbc8b3880b207a14f42a4939ca507020c040801306aa018c299826b07b60f549cf928309be13842a493a521ee255c4028a3b905628ea9d2c7c70f621ef479093a4a753345452a53a586aa196432e84ab096e289452a8d17209e110407e8f1d0a5e3aa29cfc0830102004c1aa80630a6609ac1ed83cf0a12142c29e93c709ba4e7c2ea859303de197440284ab0986389c0a58a2514aa39e423a539f86aa4d1e7908658a08b03f46ac904508814a0e041808100260d54031853304d60f6c1e783d500de01ec9a381d903c213f494187e31056255c32f87c70f6212ac25b814b257a289423892a920594a0e041808106aa01bc03d90df11a2233c44a89570cbe19643e387b1095612dc2ff8d5902964af42e480fd250634829a3c0830102004c1aa80630a6609ac1e783d500de01ec9d281db273e4d1a9d2c3550a6609ac0dc8d2f03de20149d283551e42465c32e86590f7a12dc2d488c901fa11046f782c2a74b0d5487b87c70f621ef47908ff90cb212ac25b85a902964af451280fd08824aa423840138102020c03185330a6a153c2a093a5002621d413593a9277a20148ca8b3f1cd94e76106820b27394f26007829f04154ef6041806310ea09ac0408e4927824ef49e3c50520794f1610787e2a78321d435a87c7232a41044ab889511e94ef6041806310ea09ac0dc80811c9201bc03d93bd27821ec49e28b3f1a5e21d49e38dbf2292160c26e82150fc638fc86f53c781ce05049e3882b23314f1e0f88953115638fc15e8831179e2b3c1408b03060238ec71753c590ea459c1078b3f08494f0e64c8d1ea7832cfc82053bf9a5e0afa820c87521ea41044ab53bd8f7a2cfc9ddc8e121e94ea604185330026018c2a78875274a01ec03785350a824ea492e93478fc648fe46990de84ff0a44149827ea32b1f1c4ac50df9222254a009cb49002533564929249065d24362508f5c803304048ca401380324e942a0854f0a6a0f54040806f00f6020c031853321be48fc009826d0c7a2d0476386b501fa0b045ea8c15086e100495e84af02ba28f43198f60802718ec00940b99b52377c16287370cc6074a009c063010601ec037808107aa0f3c29a854f0a824e9400c923f0a66437c35a83db277216f407e93bb257a10dc6078c13182e3abc7ac8bd71d2a11b423782c5058202e47738ee9002633543ea87d70fe624e49a3890ca7771ad4257815d147a18cc057832f1592083c106820b124a0f0c3f1919f1cd94ee65a08ec6a76b388413487ff10c61f8a91fc533275249743f1923f16822362993c2e3041a073a91fcb410169437e35a88ab117e22f49d4925d0fc602d61468925247e405c0859326803314cc031808300f601bc29a854f0a824e9404083db00324ea492e87e3079e0f5405a88ab0c7a2d045a4863b12663b1c57193b921be389454d89fb1d6a35d459689210c5e052c9da92bd88064af286fd25d0fc60bb4174906703b20a4c45090df09b94ee65718ec701ba0b648338f171bea29d42208a97181e2cac59682811d5e248470a93af02964edc23653a38d221dca05ac08300f601bc29a854f0a824e9404083db079e0f545a480b4a4bb076c437826aa1bf2a6c8088b3315c6149c3f181db1c4109fe007821109b902d6299806300324ea431e8b410c7640a405a827f274637d454b90df1b732c04565427f96823b1c13d93a904fe36fc8a485831b7227ec4f78df508723ad454b840315963c2c53a88a11c2d36e68148df508822a5c56580dd161e0ba213fc6b501d2110213dcc0f182e0a0474a8305127207c492e40b584da02d495d93b9182e3a549d6827b04fe09f46dc53b988724ede2c680bf1b714aee08885f105d109ee95d884319961f6c8a4827b16cd4aee95d8bb1040e24e466e8ce7209e2f9418480b91b7e45242c684391d8d4aee614827b000d02d648193a305f21ecc52f84af09764edc05a80bf25754ede6df91490b1a4ed623693b3983a413c21c53af8c12052c18353a990c609a4135939f842608549cf401980c614cc00c886304d2388e4188ea880332d2435a88bf1a5e018c299801917ba31fc66e93a90372388c1358e21168218ec41a886f060a0c046ec87e311f2240c9d1812b15c64044830805d24794ea65a486b5117e34bc9d488430cc624e46ec863d0db623e448193a3057e1a3c52f8bd50f2a12ec7e486fd01fa1cda00cc6b5117e34bc6d480190c7a0afa00ccda90d6a22fc69780190c7a0b029d2c5410a9e14d41ed808100de01ec041806306ae4e945a493b306ae1ad41a488bf067a34bc299863d168218ec00c82c1179e2f546d482811f9233749d693b51e8a4ebc9d8858322914ed635a88430fe624e46ec873711f2240c9d18a5f0dfa06543cd53b386ae0d2419e8b490d6a22fc69793a91086198c31e82bf17a636a47ac8cdd0db624e46ec868f11f2240c9d18a5f032a1e729d4c8bf1a5e14cc31e8b410c760afc5e78bd51b520a047e48cdd275a4ebc8a4858327621f6c7ea8b6727520c0405e873aa763220447e87e3060a29cc43781f1159e)) (q (ReplayFast.packedGroup 6 0x2e4c7738d1f1d2a34845bd8d171b522a2c284850b1fc211d432c814d1e4229d465e82bd0372141c503838e997b4eb413982f915a2210c49c4c5986aa06bc06e82c4977b34845bd8d17209e11bc23885ff025619640d785a901ba10da545c5571686152229ec65926960cc2288c5570a922d0c2ab85490102004c299827b1fde12dc03d806f07aa12ac0c688bf01fa0f3c1ed851115162cf466e8a1b0422020c1aa80631f5219643128f2114ea4eb429e8e21276a077457189211f8e3c5c44b879a9517413c6ef843b0e7e10143328dbf2129144607e8a551a2e34648278ddf0876110439f8405080e170c33286cb1b7e4af42888dcc8423063404080130a6609ec7f784b70956155c2a483db079e0f54037807b144a084445f80fd208a35642e18d171a32413c6ef843b156a4af434985118a2232f2108c2110bfe004c040853304f63fbc2558557144a01ec03783db0a9212dc0c683cf151604ac23a8c2317c618947908903273e137c183850f1a5d2a2e009853304f63fbc10885ff010212ac2ab8a2500f601bc1ea83db0a9212dc0c68b3d01060d541e78063035e043c0818a8b1c4209a43ff81ef09be03745128d591a2e34848278b7b08764c3c95e4a8b83e2082c481814b0c2349ec184421187aa0f6c2a485570102004c299827b1fde12dc0c68b3d0956020c1aa80630cb216a47f090450c2206bc16e82110205184609583db0a92155c04080130a6609ec7f78b3d01060d5432c8fe10956289452a8013010214cc13d8fef0956155c512818d096e15241e7806f00f6348468a8d1f16f63d0474a847508e210142018d9f1b7e31642848610831b020400985330aae152404183551ed20204009853304f63fbc25585570a92020c1aa83db079e018c95c865915162cf40c64a8b8bfe0d545128d591a422dec23a812b029606bc86b90170416403a0c6c0130a66020c04083550aae09ec7f784b7257219642a48063031a403c790418d8a4e2a2c0c680ff202e082c02e821320523d7c13582e70b3a0a8c26e8bbd0fbe21e453a4f5fa052076c0ec87e309ba167c78b897914261c744ed8798951706bc7af80551f8e075c91e427b951614cc040801301060d5413d855700c64ae432c865f03464ea479081d9265609ac4129028a7532cf42a452b98a92004c59e85e89ed3044c59e85e911da19649958f20951714cc040801301060d5413d934703e2155c2a483db079e01bc03d8a8b0f4e2cf47b492b9273f28949cf93a59a4229529cfc14b120628945f28b7b060611c4139826f080e461c3bb8f4127513da61aa8f68a61f14cc284850b1fc211d432c814b0c492a2e2ab8549167a14cc040801301060d5413d85490aae1f241ed83d5151614f495cc20d1fc24a0e31286588a7b14cc040801301060d549a380fd0a9222fc2ab83db07aa01bc03d80632506196432f84ab261e110421d85c3080a4af46df8b670a7a34ac63d92b91a3e295451190950d52199465c8fe7108629aa95ccc9925721cfc3318ee8a61f17fc45f8533181e305c1408c9925721cfc0dc84e50cc63fb430c826b16863d1441293b0a50703f42d48fe10882142460b8bd725720b04624c4e51a5d2a2e2998355268e03f445f81f1151616a47f08441041a305c74a93ac951703f445f85330cb2197c2ff84ab0c4a4eb44808cdd19ce33848278be51a3610ec184846314a909ee2ab854901060204009835507b60f54037807b00c614cc7108269037220d454584ab096e066462486590bfe2d0c59e8f210c4a4ed453a886315c6403c4408f171156239c44a88970f9203f49418a551436288c50f879f0d1e3f9c33286631b9a36fc665826f080a240413d843a9fcf1cfc7f386daa5732f5c64c82bd1fda1cfa941cd171a3e36a46ef8e95057a1cfc9d68fec9893004c2a485571892468e59e8fe09893018c29980830102004c1aa8e2109fa15242ab8a8b0c8612ac13487ff16862cf49da8a9b0bd22b8c29881ef165a00244ce83c095170d54710865f151619722abc54901060204009835507aa01bc03d80630a661ad4261865f0cba3fbc3d985571c422a2e27e8f208aaf14cc1aa865f0b52018c0f89347273a137c27e85e30bc209ac46080fd106a11046098c1719321cec39f8fa7156a1c0c36588ff1b7e312c62485111516155a7f7c08301020d5432e865f00c63fbc0da82dd273a149c191805509fa48f216ece2104d21ffc27e802d03de0b722a4c0830102004c1aa83db079e0f5403185332506388413487ff10ea14f42a492b90f8e130c7f7865f005a468c16e52b98106020498784b725714c3e041806301020d5471082691ace21d4037807b261e1ec49d28d171a42413c5bd93bd270a189495e902d25a14c3e0418d6710ea1ffc98752838106004c1ed83cf07aa14cc94188750a7a15240418869048e359c43a808106aa018c9a3939f041a4e149e587c70986359419181b4a79701ec037808310d2359c43a808106aa4c3c95e87b1128e289452a8d17209e40b41468f1d05cd4e7e040808306aa4d1c037807b00c64e7c98787b1274a34845bd93bda77a12ac21f53bda57a052c5128470a74b0d546ac8b371ed312ac7b4530f810602041aa930f166e23429cfc3550f8e130c32e81b50a4e015491e5347896e197c2ef939ca507020c040801306aa0f6c1ea80630a6609ac94181d703ba) (q (ReplayFast.packedGroup 6 0x402a121c243264d4a7e16d929ea11729649f480250f561ad49ed89ff0d5a422c6d086f9011a430a845c7df121e4224346879501a6422c37a53e9a77212e29afca9727b51e3e3c7879326bd4cb62db932ca6bf0cac293832e8b9f16a42e7509b897e426a9a4c85300514c365688c6d0ce54c2e18c82e2a54b0cdc2608636a22f07d411d404b83e601ac1cc8145009541763ed8bcd005747d48998286804b00ac7d793df00493ebe59c8b41005100ae751802a8f170cec88b895111a61f8a340ce3f129d00ae01286ab00161eac015878b0d021f8c33f86fb01323cdc0468faf05b60fa435a8a5f098a05bc82e879aa22f0cec46f89509f5f1eac1708ef1129e255c1ae88de8d0300ac3d5890f0d020b841f44681921e1e2c01587ab004a1ab400580091f5e3e1c37d868112d2445c94fc34112ad498e9318712a22f243c38e879b02e2297c487871d0f3611fc4ee8b30a0b7234c14693ec9f5f1e2c487802b0f5600943568df520b62cec48787ab1f2e3ebc4a7505ba0b61e6c44b894ea0b7243c3c4894f121e1e6c44c842f062a255a7d7c35d11a51e2e01587ab004a1ab435580950df61a0433f89690fc61c74487879b14be06544ab402b8f5600943568df510e2297c98687ab14be009435693db1b42243c37286eb1bea1ad407a878b26be12fc98584ad11a6225c7d792a50b9205fc5cc8da9209e416c015478b967621c239ec8a3266a4044555402b81ea002c4aa8b531156049494f82c4804b1eac015873d004a21c46d0890f1d461e5444b934926bd0096751878b0f5628dc012505d93be1c9a51bc035004e1bd23c5c73d0f5602543c586f520ba1e52012c7ab004a1cf40158835146e1e5488b86f500c61ad46fa89df117a25a49f589fea22f1eac0128a370f2a1cf482ec68113be25a2012c02500621bd23c5c7ab0056207c04a878b0de928de3d5802b146e24844304a378f5600ac41a8a370dea018c9f4892c946f207c3c5c67f22c91cf63d5802b0d6a259c51b905d0dea19fc80d87e321121cf43c589210f291e2e51b878b1146437239ec7ab20ba1bd433f86b50056259c51b901b0fc61cf49fa92310f2a228c5a39116a7eb4fc439e5089a1121e729f8cb4705c11cf63d5905d0dea00c401a80370cc228dc4b3802b00161ad46d0890f0f3a1e5437e9245114a1cf452f819512a91cf643987ab146e3684487800b00121ad439e807d21de05c49f984b527e225529f9c7ab14bd1cf600580090e7a4fcc0b890ef895243ba9f9ca37121e1ad44aa8a0327e30c549f9473d946e4d7c09586b527e24fd49f680f302fe2e646ef873ca0bb28dc4b387ab005620d400586b500c6026479b8095004e009482e8da1121e1e743ca924511464fd44aa831516614fd6005800902e24fd435a53f1946e002c00486b527e205c49faca5f192611fc9f9d19f1c514fc635a816f27da232452f84c51d8d4fb619d82e4a0bb28dc35a93e927da4fbc52f90a5098a41729f7c8bf1156316419c82eca7db28dc35a93ed27d63b1a9f6c6b5233e2d045d553e980161ad4170836327d24ee49f5d12501ea2e6475f8ddf19c2436a9f4c8ab117a22fc17682e5161238942ee82a312424042015c6f900561bc29f3c6ad0f394f962e08ec6a7c71eac649417782ee37d29f0c009202e075c1a482e4a47b075c00580091ce2405c1a4923d05da0b8c26d889b05454f7e3568df4a7bb01bc7c053db93e627fc4b44d4b84e2332c6a58ade94db35a46e08a6ca7b3452493e8dbf01f611029ebc5bb22914f560718dbea7a701cc0778188a7a301f42a453cf8a7643828b7c4bf22dd4f365388eb4a7970f8c1ee897106d23dc24b6c0bf0b1a25b29dec82d0ded4ec649c87e70e7d421e099908690af30e442b50bd8b8642f29d4c7d50cc63c7a9cfc38f0a0d4e766048416a6d3199c371534b80d20602987c50103dd4ae64d1805f0d8523c644a88f08933030c24c527b8d52199436f4bb7976e081c7a78271060146965d68b6704de0b0415e85c303a52e361388b8c9fdf13947a24fa9857a0bd411c4f89a60e06f41148303061209cc30687c09ed33d3c6b14f5f80da47223fbc1bf0fed367e1358269018e00b49b44cf9836a06cc0449016997b350c80b808902b606d262cc8bd117e17a2624c27315a12ef67e882c497271a440fb8c428d3715dc32f8f9b04d6013c9ce8527044213fc34d4b8d8b620b02545c35511df15dc32e4749829641222abc2c118920b122a4c139030d09ee47791a4842321d4754418d89723e220a6d2bd2059004e2a4818d029a2304455851104220204009853304f63fbc2ab808306aa018c5c686591e422a2c3a48a75163e3c5a5c6cb430a15053628882110102004c299827b1fde155c2a4808306aa018c545814d14361d2432c8b3d1f511d261aa86431e42187c1e781af167a3c8453a87491e2e1d2c67c414d8aae0f6c0a68a548e93239c3a48b8c879f057c7e3815b03ba48f20a6ca8b0a22084404080130a6609ec7f784ab0aae15240418355079e34845bd8b3d029a04ac23a85ff0cb2142e7d483d5940e40e20a6c53300c602041ea83cf0026020c1aa827b1fde12ac25b8bbd1a2e36a40c6806f00f606bc0a692bd09ca138462c414d8102144408780dd0aae1524031808300f601bc1e7801304f614cc7f784ab031a084425b83d506aa2ef42028b3d000e) (ReplayFast.packedGroup 6 0xb12a5dc7390e761fb433954b990363dca3acc0810eb152de1ce8b7896af0dac3338b56a96b52c431f8535229152ce0fb8238a963150431f54af89a60e5ca1654ad837e08e21b7c54706de0f9293dcdbf16ce373463d89bd24f5463e2c6888f231d52ae2d482a6a95323140df82bca75331e49d454a7a2e64522a52d3ed0e7d45ce66588c522e5528e3328738a9430d9c1fb549f8a8616dc31f53a99996212c9d4549d84fa221c4478dbf0cce1cdaa4dc7af19db0d34676549984fa2e0a684c98b132a1b7a4e3ccad1a12271aa4bcdbf1815525646482c4a927170c614508b904e1be2658d08b19615246455873b11c5523e134826b03b6075c3f18213001d52364fa948b940e25a2a44c8e925a5521e0ed826aa90b09b41805483860205f411b5481855608e2a3fc98b03e607d46df921928fb26dc6e64ccd93ae1ce439d87ed18763334465547b8ce61cdaa3cccad19f951de0df81bd0f8151d651786e1195a31d4354547392e2262ca38ccad1a12272aa37c58d060151b626b81e11d3151ae06e80f50be20bb248ac90f122a51a673687e2a8cf27d45039322a8cb0d4c5a954638a1a145c11b518f93ae10548c7871295432a847545461a5de391aa2fc5a101aa0a8a10ac1ed0fc6359c10a545d96f6329a10ac21504d12ba62818a8495cf28146114aa1a8ba25a45748ae715421372a2eca9d15d6369258ecb1d1065036607980f10d6a036459f8a0ca48f1a543499246a8b72b8c5728e011b46516688184dca33338f48cc8b2ea8af2a6ca0a54558832124aa29c999062151460df8c4695d72bac3f1544f87fa11341fd544d9c2a124aa25c6030c0e3deaa24c22104cd22d645a88c71995511e29f854b2291447688e821c81b303cc0788a0d28820362a1cc1f306111a2e7b58be088a7241c3488f0e81b3036407880f3141a1a2c229540195ea2dd2229c575284212c41fb837d213a114c93943a788e611d420a8c0719920e9c66340df981a1f6a06cc0f32802037406f80f1141a1a2c06c87b5195e511c2ba943910e24c4c7788911122e3aa48a18a972259511e07986b501e22cdc5065445988e0c02a21cc091ef5479e0f9921899fb2fc41d640d9941a479ca208ef1280a32bc2ba84b101b22ccc67e9272a8832cdc35a51e78d6a12c48f38f9f0ab6114c18883b707ed479e51281390962479ca2184012881510e2588e4b06fa479c03f81871862347c6ac89bf1e4249ca8f3c35923cd510609c807f030e3cbc5cd85ff0c163a3432b92730a6621548e4468b81e61ad459b868a96c31ed45b0543f86f650f65f789609cbb21046654cbf9d0e32fa68ec6ab1a391ca643887b506b215dc87b8b75119e3972345d40101d603c406f80f301ba1a2c7788911122e1f8c5ba943d287e1ed43949196a87f380409d86b51efe270c6188d1f1ab2127c6f29434a87b1ad429989310aee35bc03e8edd173630c48568d1f0e52270c1f283671ab250da394c7b50cee1d6c4fc8729251637aa345c68b0f6a21c4a1c8d270ad62dd446d8cb7953244d4759468b996e1ad47bf89c301022e6c61890ad1a3e1a2c29989311ade0f8c1f2858306ce50dc1cc83971b7e3b9c7bd8a5506de4252a1bc49f0832392a345d4370d6a32dc7bf8c311a3e2e6c8568081138629546ac8a1b1446287c3d18757287625ac989868aa87731cc6128be7283950e63da8871129e3b945ba5437893e379432b8f9f1536508c59954358cae50ce8818f9ea8631d3c4a94cb7825604ec09c940f0f46125c6f292f726f51fa63f487e7196d50be1d0891ca85b11b423a89d1082950ae5f28d20a8531ad45128b5ea84f16d42e39148a84b16b42dc9148a2e32cf435a403f931200fc7a44ab3a2e22acaa11ca0b1be150866c68310a83f0c1c28a8302a83b0f8c1f084e306f5506e54d8b2ca8334ccc7facff50cb1505e2bb933ca82b176c26e541395c6480aa08cd792819503e09d8139149950365388eb2a6c303c49b0540b92720abc18154099862501e68f8d58840f0c1c28a8206a80b291c188540397d63dea7c1c99500923e0aa00c0f301e23b2a9ffc5c1141903666f286191e42191406c4ecb8d6a2cf450640d989620df472589f9141610b44b480d101b23b2c3cf526588ea11cc1cb8399276e103c9328300a7fb379424f8f3283930b14160827304de09c456881cb03923dec61293fb8c1a11d29fcc4b520614fb63f9801f1e8942ee2a7854d10e91ede09d85bd01e21edc2a68e9121751ede07885bd02764fe40c28b991d7e30c48278c631a3e4b0c31f93ed0f6e4fd29fcc0f10b7a04ec35a818517322e5c6d4904f1bbe0a049fd8307061209cc13782711e9e4fe410093d8a7f31ad40c28b991bbe36a49fc53fb8d6a241448393f704e23d3c9fcc7db118a1cfc3f982c4a7ef0b0418082bb118a3f540008f44a7db03c42de813b030a2e645cb8c311b52413c1408d1f27da3e8c4d58a54a7eb287452a4fa39b9a24747bd8271171a0c1c15d8905120e3e8a9f6ca211b9a247421e84411f0a3dec2c6836b171a0aec3f781d2a7d70d0497dcf9912a5484e26d92fa931b1a4c909466984e219a240bc817131a397a9f4c90314994f1633e86f6a71f0cd41978331051a4f121c6c00b071a049401c47218f361e74390938ea13f0034357909e8ff71be43fd86f4a64f0eac160506d801e3e1c836500b82ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3ddc92c877d2016167e2cf88a8969f388469e832b03ae2d3aa43cd67290e1f8aa6dc5990b2622a43c6832ea997018c03f825707ea0b6c1a08e3f29b6083426e94dd29963952a6ecd7d12a5532e03f834105b6018c12b94caa9b701fc9b280630682095c134887505b6532e1fa8b4521214d9616d834121ae24ec97ac78306610fd61a0820f10ba09a212bc2db010201fc031856109ba0fd43c192f526ca095c94f53658682098c6b382990c5629da97ac24f253d0fd616d807f0682487c127824500fe02042b985790682018c1fa8262995352fc17343f585b62cec1a0936487d70b6c03f83410102018c0b783f50c5a48d4198832f041a082c26e86270b420a640078d670fc6077c1358a4d1ec20fac24d43f580fe0d0465482db02de01fc03180810682083c10594dd29be21a42b694db001e0e0c1fa938f25ea1e5c3d1879f0e56091ca65812512f600e2a6dc07f00c602041a082db041e082ca6e94df1ace05bc14b94da87eb4bd41fa879ea9bf15b40b7826b262214040f092f50fc61e7c14b83f5065d537603f820f010215b41a0806329ba09ac98881e10e3e1f8aa6ec07f02de0b6c1a08d67114a536e319832ea99712741ff448d85ae12062048ebc87eb123424083f4a62309ac13481dd24654bd63608d8d07f548863168331065e083491052ef910a223c15e5261a29a4c44181507993b6283a802cee70e1a24727b6c13300ca06027aacb2d1bca469c56480d113d610aa719c8f91c65096e21d843d09d20de20ffc1ff06b20b845a1825a9e4b0b04422cdef08811f467aa87130ce21a12374d09d141227dc930443f917e28321f3c417053730344b0425b8dd210fc3f081ff06b20b842b983e71eda2b8c802821721fe2e6475f904f19c2096c53a8f1711562254758883504a621dc49c8385108a240c81c425b95c60d642b98f211a061f447c5825b1d523ac454b8a9b14e213744b4829b13cf279c2d34d0395c62cc4596889511422a5c54d8f1709ba29c479285a68fa32b8c3e88b15165e226c54d84dd0b4e10041fd836708751f463ef8895113a24845918e1d13b6284c75483fb10ee0e4c68187d1005e1d6a802cf6d07ce07fc37485730ca2178c7f08a9b1c3a115a7b6c1ff1a0e0d621f3c1ff06b20b842b983e7094a2cf484743e79eda135c21f87e103fe0d64170857321fe3afc67092ef167a29d47f08f17112a0f9c758825b10ee36d442243e787ce41e412985069edb07fc1ac82e1087e15cc7908b0b172e3abc802821702723db4977cb3d15c53db61ca92ef112a22844908b3d144a3c5c2388a710802169c26e8a9b076e3db459652ef872a2cbc5988a9b1436137423884010b4e226c59e8b14961743fc7c88a4d12422c2a802c1ff1e420d6417086e9087e0d2c2b991a309b62a6c1db85fb1c3a25a457189db16591ba60ff835905c215cc25892f5027243fc5cb8eaf200a1ba47908657167a179a374c39509620d2c2b984d70bbe0df432b85ff08da100472586e9078a0c44090c009001a0482802c4b10ae64014790865725de3e7a97ac5731bca085c7cf85d125df2a6c29882491d5149866bf896893973ac49798ea8887f07fc1ac82e1167a22e42b9843f1d6122e643192f4887f29cc99e87e283ff15cc21f8caf03fe272c17090ff172e3afc1408eaf1e82338497788b924c12246758933d1d521f8c54d8890a4c32cf46bb48b991f20b8409c8573106a21dc431886f12721f8c59e88ab1102227c4908a250ef241ec34a86930d2222e47f08fd58cb242d478b48b9917230ec6448c3917e215cc284861f1faa0eb432c830308e217a462c9260a5df15cc977887710c621bc3f18d0714fe2b8ca6586431fc2535e54d8b2ea9970b844228659164a52f6790942994ea2b2a422cae3106a2cac54b8ac11e2e22ac44b88e712721f4c4818844a5df15cc6838d76a5c3017402a879e9f1b444c32c4d77a0e63aa47908a9b25c1341e59e82e096174bbc59849cb887e07fc657857310ea43fc5cc8da91396254c4558b0b1a0e3cd4a5e94be9a0f15cc99e4b0b8ae64cf471f49cb8ae607fc21f891712221f8c4178ef110ea23e409c8caf21fe2e5c7a0946d1e42197425f8a250ef219642d48c311a3e0a045cc904f258a3564220898912e231cc1038d07139520be43a88051e6907fe170843f027232bc87f8b9705022e646ef8da9259615cc59b8a7f105e286ca148a251de207fc4a98d6710ba2b8c7148b2b2022190ca6541ff944a3e347788a23143e50a450d88ab11ca38fc5858b8d0e7e1cec40786590cce198c3328f21212a258448e84df199646947bd81ff229920be21f8139259643fc6188d1f166e2e5c7a08b991bbe15cc52a89bf10e6028c7c68d7704d609a4a6b88ab1c7e1cfc41794d98cc21bdaa6bd0df12a623e448b87790fc61a3c40486f6840f437c4a988f9122e1de483d87e30d2a1a4c34887e51b9a26345da914d111e081aa6ac7a912ad4b2e5a182e0917315cc45588bb117217a432c85ff1e4207645d382e71f1609b4965900ea9a7286c24954d1937e31e46df86670dbe43b441e86a8887f12942b9843e9ba316a46e854cf8f462542a66c2a305c5532e78b8aab12f253264b38a12a98f48fc13581d903b6075c10a8f21227153168a890f6a9871ea4a60c6ab0df152fe46994be820f041c3ad54bf91be1f8aa5ec1b90b92) (ReplayFast.packedGroup 6 0x18643128de51e4235bc1708ad3141225f48b690c9117203f42838881112e06e412982550cbe0f3c0ff84bc879f2ef42d880fd138613247f58bd519c20af449c93ad12060f3c3cf868f0d823f9c01d8fec9fd7137c7e48d1b0e7e1cec6ac8a550cc6273c1e78a23212a1e7c4b08ccb0d1e3d3c9d689010406312c66f4bbd81fa0b145ea8da91f92305466e873f0e7610f48fa89390cc6275c791481d95322a2454d8a9712d22c9459384811c7e2d246fa44818bfe25aca458f1713f628244be85a91fc2164c5ae8e2509ba3ac407e84df106a2d244388e0110ea2204934863f0a9a14dc77684811352294c5de900325be538440e8c7f190e36a48278ddf1f86110421e94f70c662dcc5f383790cce06ec9028739047223147f54b7398e6102c75e481d81fa2d2426e84df14a62ef480194e113522dcc5dd8fc3209e377c220843d29b653dc36e8633094e198c33383ff06f23ab45f380b11d424a4c483881ca9c3137426f806300da01e41ff84a7257a10f495494fc96e703f426e84df177a400c52989a9169253846078c17209e3abc64c94fb29fa2dcc36486910e7e1ce44628f6696e72dcc36e54fd8bfe18d42378345072a39441fd81a907ed53ee07e94db0dba46bc5b9c6670cc618cc25383f707fe0e5475680b1188e53c4706814716e553c64838c40a9c303f45de90031352110421e94f129c2326c348869517b253dc31984a707fe3ab40588e0f058a0aec46294f984e21f02a7bd133080e53ce7428f7a977b03f45cc8b9b209e377c7468f59088253c421e44819692137426f84811d562ef496f4eab80fe449475586e09ddb1b04029805f07f52ef607e8bbd0cce53dc2208eed29e628847ac8d1914a953de609904f1eb2345c3708d5900c6129c1ff4eed888253cc1bc8f5917ce34649fa8c72977b03f42ff86db18fe321c7ac8da91bbe2f9468c873914aa4fd46ac876914423e8c3194481969203f434784811dda4b7c34a869329ee23140df8bbd15693bb603f8eed224953de4c6870127ea4f0c39c44818d1e137426f80fd0cc6199c2408c17209e30c468b900325be53d69fa898ca5bf39343d8863502be1e72240c441087a0de45f3848125bd49a641a8b4901fa317c6308c63209e42b47ac8ebf1a3610f480194f51386020c85d8a5507c61b8c37089d108ba198c34792691c9953d607e8c631d7e400c62f904f087a110468d8c611eb23a346ef94f114aa2744a79898f12c22fbc1bc801526d153ce36d86e1002e018c036837907fe2f9c25391f505ad53c607e89a929b6538403c86d706f21ce45f389d718e5538636e866706f22f9c5f58c73080e102c2068633239214dc7bd54db8d921cfc39c88c513ae030c6e6898d291b3234389548b93ea523454b948aa91b538435a948d15c653c4759548da91a53845658b5d1e2e2804470548da91a536a749ce930c7d3be677c8492a9db0d443de8756a91b5234a7086b529da2b8ca78cb491c0153be4e19252a9db538435a8b2f169253ae4888e00a9c35234a7085d7215d53a6512869111fe1de2a73c60b22913ade1b48eb6a9c35384a6d4eb9872e14ec75c93cea1ab039486a54e1a91a42bc57286191e2e538459754e5880a03941378b8717aa0af2a71c39903e60f846008bc104713ade2a391e91d6e0f92816c397073211a422e8467205a40645f18c16a9c3207c47354df95ca186459654db9d66523654b948ca99715d47584d3d8fc21f7c43d495195c638023c5cf992689167e27d85f284af28f470a8e2882cb140c27d8f16805b01fc1a0808100c6095c0b2859f0ae6435c5a78d3d0fbe0a6444d88a509ba08341348e2110ea07bc01a802d29b63394714459f82ca0b6c03f834100c6167c1fa878b12a238fc5a294dc9a7b2d3c1fa83411ace1f8c135826903be08349e4829509b92d3e1fa8341051a521a4a8c06300fe05942cf8b3f0f170fd416d83410d6a1ebc5bb878b1ace226c4aa478b87ea0d0413589510f16201444d88f48b3f059403f80810ac2137414c8d67169e01fc040859e82cb01fc0408d3d02ca15cc2cfcb450af105962cf807f0682018c0b2826a8b3f34f416d807f068221d42cf820d049e13745a28b371ca934f603f8b4f10ba34f443a4f77868215cc86b84bf0cb934f635a82db0f5e01fc1a08ce516ed2d3e3d7807f253d0fae079818482cb0b6c03f834100c60fd41f594bf290e2d3c0eb820d0416003c0b284dc87d7018c03f83f505b60d041f590911c7e254c03f834105b653741238a77168a435a1f5c07f05b60d041f582470b3d0fae031807f07ea095c16d8341010209a4106820b09ba0fac3f181ef006634f44a888970f2a4a6c3604d3d85b61ebc7bb895311322cc21f5c2db068234f212bc2db00fe0d04031825707ea0fac6b387e304d634f6402895287d7018c03f808104ae34f4a6583410fbe0fac14c889b114a13741068e2104d207bc43a8035005a3394a6dc7a30eb50fae03f82db06820fac2cfd24914ed0fae3ef806300fe020412b8d3d0682167c13581ef010201fc1a0806304d600cc105820d07d61df492cc3c507f53dde59f86168efb26741fd459f80c601fc12b83f5299621d42cf8ce516e9167e03f820d09ba0b6c1a08af111521df44aa416582ca1c7c2cf832e9a7b0fd416d8341297e521c1468b4f041a082c26e94db1952091c14682db0682)) (q (ReplayFast.packedGroup 6 0x3aa4418852f0442015400680090d3612dc70187c30e52049c0d74a3b8d36130c59e8a3a8e23275c202871094772a2c34d857706aa21d451d8e031d5220c441482690352255a701c8750d3615dc1aa94bf12b206a40d18e4924ba3aa4701852f044128ee43a8a8b0d3615dc1aa8e9928da3aa487e852f06aa43f451d81ef00120882a36c3550aee2a2c43a8e990d3612dc2e484c3097a270c25587e5105e254c4ac88f90f621ef40a58a251ab2411407e88c91a2a0db47a091149d331f74754883121f928ee1aa826b1f363a640d487dd14752a2e34d84c306aa2a2c0d48b3d28d9541e45c8890a8db15dc43a90f712ae245c44a946d0fc52a2e2bb8355296a21d454554b58d363fe659e84c2951709ac2828eb08d370b841aa857727623fe4545865f09fa1a6ca2ecb3d10e9516602d83fca7633c84545535b907e332a90ec44122a61cfa901c1db03b249249c751c5872e0e6c8e251ef94de332c69551d59256480a828cad328b13d161eb84e324393a5e3038f7091ef3b84774481d968e2d0467547b7803e13b44ba921c8b97172c07e88bf1d2e0b041378273171a0b141708903103a1edc17b86071b260bcc47b8b9917f633740c28939095e2d1c5a0863b19d6297c5288851106e1f6c5d68f4f189a071c2208b67181e305c34a806f19322de41d090d291ef413c6ef8441087a1cec2768701273a3dea3dbc2e116820b842e587b7168e33aa3dbc0fd117e3a5c160826f04e62e3416282e11206207447b87b7127123de66e8ce711ee413c6338147088218fc29a927c8f6f172c45f82e1147a03f474b82c104e62e34481881d0f6e04ec0a384af14be294441b8ccb1f4e52d46338c9a8f6f172c45f82e1147a03f474b82c104e62e341628903103a2d1c5a08ceb1e8a18fca5a94b10a6a332c3db8837095e294452f4f4598be31748278ddf0502110439f830906d2204c11493ec99d728f425482cb1c2a37d46758da31ee9172e07e88bf1d2e0b041378273171a0b141708903103a052c34e860911ee24e45a085ca91ef3374673904f17ca319c22083090c7e13b400e8c470a1e49fa2e5c2e10c1203f440e88bf0b96303c60b904f0502326462f83090e7e18fc4098229003e3fba2e5c83505c2110421e836709da007420388f70b9620dc41d80a30af249fc77483fb1d52142401d8f01952e0f122e5c6091e023d1429b8f890b9618fa74bc2e101fa240c40e88bf179e2f546d482811f92305462f8cdd29fe1cec49c870116823a5c0a586090612110431f88130a1e138c7804e9785c2240c45f8da919ba28f407e8bd51f921cec380870312721cfca7f8c151d7e20747c8843d095e297c52888370fb638346068147082e180c2c68bda9bc715d48898216903b22fc6f1469d8296240c07e88bf103a1834304860b05c22894a808f410eee1bfc34e8de39bc60b145ea8da91f9233749d8481d8296240c07e88bf17b609c440e935b06122f741408da919b60b143f58938903b22fc07e890302962f6c139950923de475445f80fd28ba0b14a8495071206052c5ed826f04e23a5c1cc927d20a2110460b904f18623a5462f881d1271517674b839b2a0e03f4a2e55099d2e0e6ca8388bf01fa5424162945d97aa30541534e97aa0e22fc07e890302962f6c139827128ba3a5ca8482c5179e2f547578c1508ea28a41535509920603f445f8de38fd61fcc6f15507a0a20b8445f80fd1206052c5ed827304e20e5c96f945d18be31746328da905023a54162830912721fac74b5051917e03f4481814b17b609bc1398271144a41441cb8475183a308c6d48ddf17c60b1439f83090fe647ba828ca25029603f4a8082811d5e3d04184933108ea53f43bc927d0736206c82289c3136e3dca34ec14b120603f445f860d0c120b8451295011e821ddc3bc950710221a7449c9051054d541e3ed8f4f06d24114a82c9b72a0726ac7b35501981e345415389ab1ab14d6e0a5890301fa22fc1848bdd17c20a046d4904f1d7e328c68d8c2118ba336c16294fd127220745128d5908820f3423a481d81fa40bc0a58903117e0b8431f8b4729624b7c5a085330a9a4d6c93f883700222074528938314e21a3499d4e978296240c07e88bf05e647bc23a8a29144a0b8474b836d0882305c8278e9518be2d0449c863f10264d6a74bc91d12c22b4410188131e9e24e474b94b0a3df03f445f8c1d184636a48278e95058a24e4409822923dd53fe45686ff0e75517620394fd28ba11b2a7ec701144e1dda54eca9d29f7218c75454e195c62494595445f88c2117c3bb54db8cc626329c4c83727114d06302863f0a1a11d298fc39908e14b7e29a86050c7d45b6095814b06660cbc10f833c9fd726c44b0405d8d86016402e83329fcf0b141608287015a2f1c0e58c3a9de710dc98f8470903b14cc7588877046244947794481952e25a454c8a9b15122c9459384811c7e40a440e8df5141225ac4be8b131692522c07e88ab0bfe18643128de51e4235bc26f8ad30a0e4e0c41a8d7910ee06e40f48881112e00240088027078a0fec17a8ebf1f923054610873b22663f9c87f8bbc9fcf28943a44bbd8f5a1e6c0959049143e288c84a8961191a3d3c389839726810bd65ea8bbf19c20af449c82f51f5208ec035853b1a5d207654c8a8915362a5c4b48b25164e12048148e3f115625aca45881d1fc2) (ReplayFast.packedGroup 6 0x58235dc9e1085114be38a890f0f350fbe08d87a713f21e6c3ce9055001d07ae4da852e831f28040f58161032a062c0ad8fc71de2063c03087a707de1aec3c4875b006e1d2c35b92a28e971b0438bc9a307f11aee778811b0f4e1ad43ca87151c4e2d1470046838a42086a1f7c6b507832cfc47041eb94023bc408d87a70f361d2c5008ef113f21e9c08d879b0e2e463438a868306a2063c1e086b506ae01846ee86bb001e0fbc0f5838714222d143bd41eb86a20d5c01c929b12d2258c36083fb0fba0f1426b81ea87df3bc44fc800f0f4e06c408d879b0e2e463438a868307de00e427b81eb11b61ffc71346bb8f4e2804778811b0f361c5c8c686bb1e3225a24fcc11b0f4e0554908418f82361e9c0c792111d590f062598a0102361e9c35a83c11f8e0dfc1ff8b451de228346d1831113f22a5c8938af116551ae67448ae115ca25a426e86b70d7152d6539948aa8db15d41fe51b384aa0cf21e0c1150781046e523811a9a8b12f469947539a8a243c46789548037006c8d940438092010c23a411b82361d4aa1fc577276948de23a8473073648da7b8c7a7097a06dc081907d02291d4e3a98f7128171e9c35a835b1a8a2cdc9cfc8e1233b3bc44aa5187875e45965b48960a20f0f8c1f2839b09da0074a1f4cd399a62422878c2730f81409e53890388dcb0134029879682371b943a9811b1ee340e478cc6b5167e2d146f6ca712915046e3ef90f1021e3f1c3d3835b02352be625383f88ea740e435a8b3d140d1b9e5028d1e8dcb1e9c35a87e10e2a2be43ad89db12f625a2129c3c50a4a14ac19940619bda1ad43a986ab0f4e094c03086af02061b9c3728b3d16e91b963ad86e51bd137b6a3387528dcf1d4c35781030d5601843d386b50dce1d6c57cd02716e927c611f89939f8634823fdc3430c4a3acc61383308ea701843d389931f8e1d4c3fd91090ff22be24c9c09513250d860d781b106c212f23c6c9b713563dc23a9c0610f4e1e5c3a991648f0f26ac883475380c21e9c49387968e8f170c8a440f781ee170c0a64677936e0dba213c34f05d9018612987a70e2a1c5c3c687190f0e1a1c37a8ded0ff619ec33c80610fc5094e12987a70e8e461c21387170e3227c478c86870f3a37b43fd919c884f109c8c387a70f321abc35581030eb619ec33c86770ea61f8a78cc6af02061ab435587a70e2a1c5c38c87e312d21a0c343800f12fa1bec3ff803893e31c643438f18884f461c3a382530f4e1ad49cf8895084e27c437886ab204d27c644a881f13e235e29cfd1870f4e1e743cd86ab0e2a1c5c38c87e30d0e1fe46f651878e8e1e9c35a8fc7012a043c33d86f5239e1e24813875aa1ef135c1c1856f24b136c67908b308e8f1e9c87b8747230e3f1c087867b239e36c28c3c7a721ee1d1c3cc86af0d56040c5ba91868e8f1c543a38da10df5461e3cd875b0cee43c287bc7a7012a02243438fc702061c643cc86ab0dce36c275dc1f31d751df60fb877ca1130dac07b884524091df695e8d2f1b7e04fc072877c9d330aa411d4d4b84e6352a64bc6ab0f292e060358b80970f332c84a48d5837a08ea457c04b18011df61818b8717c11d16610846e88f33d3c6a6425d84e622bc16042538f4e43dc12984790e2a1d143ad867b0cf209743a9d0890f361abc35688a1001e25a44f080da84bb11e438a82530f4e1d143ad86790cf643dc04f81b11d3206bc1aa86b513b61cac6f48a1112d2131c372825d0f2e1df444f816507251d1604f87a702061abc64b4479813e1e9c43084790cee53043f14479813e1e9c37d425384a6218404f87a70ea61bea213c6770e8a1f8c355879884a743dc04f87a70e2a225444d88d50f361e5c35786ad020606bc0d883551d321ad43a989db142225f437d825d04a600e400780db08f2131c21383fb09b60f1287bc09f0f4e3f1c33d86f50d563f1c087867b0f4e1e243ad8b750d6a409e59e88e69d331ad425b87a7022a027c9d081ae951723e44819039165529965728e9c8e532c14596452f93523732288c9f712d10f3e080810d14c90f0625981b0871f04fc14242559692084634d84ab098612f425b857706aa1ca41088a8b106a218c43b88b910de270c4408ae30a5e3a644b289670782190c790861f09be29d4a458f171596409c45f80fd13b6277c44a8a89071e06e412a83cf06da199439f91db1936144403d806f18323a1c1ef839702990e3e710850701220e3a1e0c57706aa19642f18fe10bd22a6c29883c1001202140f78e209d332b8c74c86591fc22a6c2988b2d165e267422c89209d333c8453a8e0389022b2a297c8b915c6220443b89c310c620d42bb82471c0614bc3218f2114ea141ca45897d142514be0f88ae30cb216a47f085e90a1214bc5968b2f143623e44908a55029611646908d1f130a2f9474a940b208d380e4e18835139a259474c8acb1c0629d450d90391e422954481814b0cb2345c68a8d190b523f842f4904f1e823d648fa869d0a121ddc3bc93dd230e1a4c07b90469d332b042978fe1044219647908009273d380e85b8aca951715dc1aa87291aed20a6567848196361202108c7290d3615dc1aa8875105206a41348211106214bc71f8fe112a62c9c32c42118aee0842414c8750aee410487b895711ca237471f882921fa28ee53a8ace8e532a2c51d94b50aee21dc1aa809f04d2))) (q (q (ReplayFast.packedGroup 6 0x34cc2e1874524fa10ec60b8bd721191d1630683970e8a30ca846c8bf1826305c60a8e8d215a326461991c90e7e3d3c423883b242134ce21e8c13182e3a345eb91c9107649da680cd01207250345658d791ade2b8c30c8b2e8d6f40a435b4d0196562b8c99b45258a5e149453a8a711a662c7e81c8b331f3a4d52292cb1f16923acc54d8fe11a021494428862525b5340658f8d010a5e423403050af8cca198c5c34defa26637bc5c6508d81fa22fc75890730a6635bc2bb85750b062b9404189c31b623adc8ed8a1b0cc6295468b8d211a3236a46ef8fc31d0e3d6439d823f07c61b8440d8517008a433258fcd010a5e01848468b1f15322a5c54d8ac516923f848578f9d0cb225a41aa90c910f63c5c572897d216313743ff8506a15f2a6c7f08b1b0c4a42bc78b4b1f96922c7a84fcae5165d2c7e2978d01211a427c58f90b1165d2c7e0308b1f0c4a2f04857d0c90421427ea6f90aea11b29d45388ac120722ccc699cb491e4134062978d0114ea29c453990390a4e2ccc5958e171e4249245708ae315ca18d44b487e3031634ca293ca7314e229d454c8a9715361f8c814896913be2c0426e82931151046e81c8b331656385c5708ae315ca18d44b487e30a4e046a2e2cac10b8a22e2680c52f213e502c6808ae5211947668ec87349a032cbc5658d0116921862a05ca9915361f8c855d0291c4a2b8c78b509f91d6177484f8a971536389426e8f1703ce2b844b4897b12fa20345628506a13f23ac2ee908d959634065a48d6e97832cbc5c7cf1713c32d74565452f969214ba2eec5dd15611d2e58c8a9b0d6f389478b452f9242249c3f18a73125a23e403082110d6e27842978d7916de1eb43a58fc70f22025433f86f296df24846bc9039164650324f0c921124e1f8c5398575097a2b2c5938a9b21191d2e030892712421f8c53986b7117e24b410887e511f214bc6bc8f7115122c9c54d8fe10e962c6454b883b1e2e20044f08a13220a427c4b5868f20e63b6c37d83c309ba14cc03186870b0602c445784ab210122be07e8b8f115e101c50f804b26ae03f468082bd04e61f6c7a78b6718662f041b58b6e809705140258399215534060dd8e0f1b7e1c148a4873b1f9230ca5c7c0fd179e2f4c5ea8da926f642b47e48c150e7642f45c7839723563d3c38287da971f0f7493e860d03ea2e3a4f0c0fd1242249c3f187e5125a23e44e689df13c21e6434786af0786126c4578bcf17aa36a47e48c150e7e1cec89990bd26f63404306853b03ea0e5c5c74d019e9e45247bd87db0e0e36fc338891d235626ac5118d00a6f701ac0a281f307322de2457c0fd171a313c64d873f0e762f0445793578b8649360de82c49783183429d81f5072e30cc61a8bff17822f8c025921106120c1409f827316ce383c03b8236915f3d3c86688af2421313e07e8b8d18322f9474390bd0a363d3c6a687db24222b6c139873f057a32447c48c4f028a433228dc60d0a7607d428d521198e21f6c13982bd037608d4119919da1a219ca866cf4f1ef61f6c977870726ad30ce306853b03ea0e5c619474b9242249c3f18a7300c223e449682110d6e14bc6bc80fd117e24e466e8ce71b52377c7e18b8d0e7e19843a5907d9db61bec299905580c61a1c80ac0b123913dc6a6f87a79ade2b3a3a5c0fd14e620340dc82c50b523c5c58c8ae1281a284a297c5250a5d1ade1a790290bd23c5c5908ff48a5f020c4e188bf01fa3adc49c91db19ba339c67086651b52377c7e18d1b1ed62e3439d93cf14aa1b847a789cf131e25821f7c0830aa62104072d47507c5018635a80e51692018208dc6b7106501861f7800900c2039408d87a70a5e1d2a699c6b71349284653a948a8e971ad45a1874b291652d453a87e31e42243e49390148e9724843f0871515c61e54595899f0d8114be8b880e48a4b213c428821087df1ad40728b3d1f8e039450383ef0d6a249c49087e3168652d2263c92712424c74a4540e58f4e0394471835123390ef642581bf0481063e41f90cc81cb03940c78387967e1ad20c7c7a706b61d4ca2080e58f4e03941ad939e81cb1e9c08d88e101ca1ad45a281559de24dea072c15500c20e1c041854d031e1ad44e1812b1f8e05843a58011141a16f4072863f18ba318475790ad07ca4a141b68a1f20910e1e1ab87a706c24eea0c7c18f070716f4506418f941a055435a818f00c2270c3d3838302563f1c0b0874b0022131c1c3854d010618fc62f8c5d18c2413c75790ad1ce610f41f1845d20910e1e1ab8091036d0e0e3d3811b0a5e1ad45a288e10705063e35a818f168a1ad408d810f1f8e063c59f88e10f4e14bc1c1ce011c4d0d865a286b4831f1e9c08d810f1f8e14bca0541558f4e063c25e836102aa0d6c4878d4520fa040a1b0c18f0f4e044c1a78d4482ab1ad45a18154831714942968b3282ab063c0aa8f7106aa0d0c25e811b0f4e15d450883ff07fa062c1b08fc7070e0e0c4b483b7134213745658ea90ffa2a1ca6f418b82361e9c081818b00be0ef2508c6b5167a27d24fccb430d6905560c784bd023601843d386b51d5a021c0aa871913f21e6441386c11346267c5a1857514220fdc1be8f2119e6195a508c4bd0aea49320c7c6b51692063c3d386b5168a1d5a487c7a7022a12cc69948db82c2129c0da4789a57a4864236477b83e608fa3a5c15f0c12) (ReplayFast.packedGroup 6 0x270c54e93a4964b039c38187770eea1cdc48294da953b2f945bd8c6724ca16e431f482b8fba098c70381ef1c16002435f4293842a10fc1ab88750aca0a4c0048a9d04c620ac1108f98953b0a4c21f835710ea08542bb81df0d1330bc344490d944a1f265728e448d13437c8a74293842a3a742ed868905261f240ed4293842a1a2408a8e9d0bb610fc1ab857103de239417491ed0526169471e87e28d1310fc1ab887504c620ac8208e3f0f861a243de4115842a10fc1ab88750ae2044408680191122045421248918fba084c0f78262822b08540888e9d087e176c086811506ae21d43e482631056410471f87c30d1328243448dd521be1f8a3e4c5711d3a07bc402880b156110fe10a8b490aed09562258b2e842b09541088215169210fa32ac44b1d5117de4908b2a889f2b2c225ca970a2110fe10a825527720842216c4bb0f663e4a1e7c44b09290ee6304814b0611085610a887506ae392413583b9232a20149e043b984aa084459f933d06ae21d412a84251222224212ac25510ea39241fa833d1f324d1c4a989571c7e2cfc3e34255867a085412a87c5077210b459243b984aa1f1419e83cf07724c421e7c2550f8a0cf41e78e21085b082c00783b982020ee40d643cf9172249412383310656229c44d84fd0a0a18941c4cb411e2d0c8e45c87e303c30784135427fa49213742cb832e84ab09fc227825484ff432c5a4827e851f230421f427f84aa043419e8215097606dc8658a571d8e4f6c54b8acb05e213fc2fb4255821a243419e8255097606b40db827f1c96295c9ed838900662a5c9248e21064a2cca13fc00b2132295c4f993db085a2a5c3158b2c84ab043419e8255035a2d2432a90d7064607747104255969212da10ac34904aa12ec25b821503ae0f3c135421584aa113c08887c90692497443a8e49042a0ba471194be842b09ac0ec827f291e085414747c984aa0ee625b8b49097509561a48111035a0ee43e28fc7149e084412a805504d220d443188750f922a745a085f0953b240c174826d275e0a0466d8939169242923e4cb41205109561dc8349022206b40078255019e07642f582e287730d2408881ad03ae09ac7108875077217c45a085e48773075c1a4923d261509561a48111035a003c0688349022206b43e28fc7036e49740d5821104aa04441dc83911c962cfc2f843b992c625e4188903d1d621f2443b4255822227fc1c88e4b0be2073c54390a8835712cc734857903560ff41ff837f07020df41dc8111069249740d687c5149e015c12a800f04d24ed41488863153a0edc9ed4a9d839e0f1417489a1153a40a21dcc4b31cd215e41ff837d06fe0ee419e87c5035a2c94080923297031f1c6e143b99cd215e425981ab07fa2e043ee886f07722ef4567880b214e51221dcc57907720ff25c0ce690af212cc0d583fd17020ffa1dcc3b927b52e065de837d07022e025dec9a127b52e067638a9d950e2b2a12ac05b0a56088441894fa83572a7410893a104aa04445c08101001e15e473484b303565164592ce2104d221bc0f741ab8af206aa54ecb8104aa040400781110af239a4259833d04163884134886f261e0ffa1e7cb4910e909565c083cf0af239a42598b25035a1f1412a887504d201541fe852b078a2a741104b818af239a42599240879f0f3c592d1b306ad0f3e2bc8e6909660f3c0d69241149d0f3e2bc84b3079d290634d90e2926b0d6c32f48af8cc6212c0df8c3e8a23282428847fb8f620d6c342d1fd1e722344700452f9e2e277450945258ba23f8217ac52f16920bd453a8a711e422c7a17acb490a4a14bc6808a9b05ea2b8c5728d7920e6137217acb490a5e14946808a9b15321adc17a8b311b6217fc31284811bca27344ef85250a5e1eb43cd8fc7012a004409587950d5e1a3c03088bf1692084407e8def09be2a5c544907321ee35e444086850ff61cec3898c89191e135466392a7072e2e0461947fb9936324460c851b26f649f40a646858f5a1e6c095806101fa22fc13784050d0a031464d873a8d0b018407e88bf1bde1eb43cd812b080a1fec13780051f8e0044342846d177a0e5c1b68ddb205a305c4808bd729524332342c26f000a30746118c211b522f8c61986848ff709bc002874508e630746118da9170a2f8c342d4a9219e433217ac0610a5e14945a48d0115322a6c35b80fd117e3f8478b8a890f5a286c81c8a41149a2c944b5897b12fa4cec3fd93831d62196432b87e3106a0d0c0cf8195097a0694440889b112e37bc37a868f0d5e1a140588003080a04fc214800f0b4e00e426e81b909be539417a8709184246ac238468581fa22fc4578401080e169c06d84dd001e137c283801103720bd47e48d1b0e76295438989ab0d0922be6f7804b0e8a49f421d8c13182e3a345eb8e95127224047079277057a3ea42e180771a5d1fee29785251692340454c8a9b0d6e40e43d68fe112f64cec526896b164a286c03080fd117e3c5c5448533158a35bc2ba86f11bd2160c34787930d5e018c34387fb016234cc3f187e5115e42f449a860d03ea0e5c6198745186a3f24200840717c61cec2d38f2304da0c1249acf4f18e224d41b5927d0ce64dec648873e926b10ec20391ab12c20f744d58cbe915f1f94378868f267622fc6098e8d20fa20ec49a88ae9a67160c07e88bf1102226c2d384010096)) (q (ReplayFast.packedGroup 6 0x3e1c430826aa5ab01340ba52978fba083c87e4891912205d294ac86911ba254a936d23f24da09347cc83e8a4db0d64936523f86b249b491f83590496297432e523f86b248fc936cf9914ed48fe1ac820f041a092c126926d0cba19647cf84c9247e3e1c0b18f99065d49bea4b8416a4db028c126820f247f1f345ba93ea83c31f8c6b381e0a45315cc1ac82691c42410c6b38869247e189432c8a77066213f414b9228a4cb08341058f1d24d9498e50d8625085d4906931802a9e030d6497d83590ae609a4105820d04d60fd4a5f8e3f100a459c0c987e3113249046fe923f166e18945978f0107f5493e0058174a48315cc1ac826b100a459c4ab523f8c4212942b98d64a46727048db51fb961a3aca8f6ce5109b614242af8d6b244219648f685a90bce48cc4a991fb106a21c443a81f1138612f407894dd20062e645cd904f1d1a110421e823909da53da919d16712824dc28fdc55f0cb2179c2d484db244247b46b585091ca2254c1988a7710e221d40cc826d138603c48fd8b991b52413c15d843d037a53da8fdc4db23f6157c9108d6b066212f409580f1030948862f49211867219628fdc5e7096245a230ec61d09b60cfc1068a77113646928f6c61d068e234446e8e3f22ce08648d2ca770662033c1504c71927223e45a194d68fa303c45c682c50fa22e648278441217a0dac93f47d1a6e603c41628b8d224a06149e9808100ce49fc8d2927d217a31c490e8c170ce632644ad895d0fa21cea8efcb8d05820b141399476a31f1e8c4a7514f872a534a558d4cb068e2ac41a9835b01b20d64014807d291606246188d1f14aa286c7b88a97153614447f08f170a5e2b946b790ca95630b848a7918f1d62193c5588d6ea31f0b848a78a7316022c3c839918f0fc646e67908911162946ce3d4894ea31f1f748c78b0115323aa43249198a31f2a64759514f961a38fc4a58eb31ede20b44e186f081b70b9c5d380daa287248498e403d8476090401e8208886710cc39f50f78806180423950e3841e083410590291c4a405c55750cb94e23ac2855c39b135e0f8a854c7010e75429e47f883b12713b167628b2ea14b1a540378b78a1333acc56588631172159485550979fc6241c4828ccaa11f130c9d84cc189723302846ca990f1541f652b8dac87d73afc1f550778f5e4a7a820d4bf22ce254a815c3f707fe14b4815502d8af2406e9ed8ec7152e3aa49278aca89d718b4777927124464f6c0b18d8d001e124c1bf841909d53ef619d8953065e0a347004a198832111c275cda307ed0fbe4e283ee82530af40df82c109d61f02092c125001604a250aca1912ca2852592c14116493ebe4af92d49f2703647de4f918b6e47ea3e8c13b0fa13d16a5585e49cab29d4a304e49a5ba15da718d2f31c6110fe26d843e9c473bbc1e74a458f6a291267acb1b19e9224600488909bcf002487b4b5780f62d5a6e1c359298d1cf63f0873c9a3b225c68e486f90de4c6a6d8d3031de1367e3da91429adb2b946b6468996921a225c0c4c1170122be46288ae9b3b0d34a624d7b869a521a6a1c9bf29dd34ce19a92209a03208480d4cf381e651aa672cb17282502d646c80b4997f23846f34cbd827a49ba61fc4a5211d304e4988cf296ff03647c845f58fc217d212fcb4504bd2d8e3d1939e95d30d1c72a4a7b86a648fa53cc9711e8920765a4881c9483174ca1b475396fe367a391c7ad19791a6e3de8d9c8bfb1f0c94b45298fba4c9216fc7b123bd0b5616a82de88431ed494a43858ade0e1220fc7a30ea50f1e25391b8877f1eb46a1439196ba47b212ccb3919c9090e05f918e83572cf47d7419380664c3a08ac98115d1036e2d2909681ab19944de86e2810b064c25d8391010a08440c993b8810b045404f8193085a12ec12c8e710202021404881ab067a17f43e290cb0f8e090c1df80d5041a093410783c7065e036c20f842109ba3aa47588a7926a9036e35a80db113a27cc39143c7852a0a5c26e87e314f63ac206ac0af01aa0a5c45c8b4118250efe92484d7077e295c9ed8a97267a1af44d24243832612ec2fe811501221f1412c8e710356106c121862d078e295c9ed849513422b2a1e3c3c709fe320a121ca3d1ec1064e0c98b3d0326045434d81a904b22d245204193822a1a6c0c981a7035209647388101012206ac43a8c3f04862d8c609841f01aa2b4c26e820d015e43f4294939498272b4c6098eb096c71a6c08a8259187e069c0d48b3f16c530fe12c8211167e30d643a865498272c3c1494bbd91f2254a121c3491ce2040404887c50512090c7cd832b03b6459a34dc69b2742097c34d4a9d94ea113a4f2c87512ad20ae38087388d3712dc34d85fc84bf2d2443a89e484b304542bb825f04b220ac25d81a913cb2d2487a8c2f12ad20ae2bb81ab022a02447388e9d0ae2107c08082930bb62cfc0d58115012239c474e85710202107c1498dad0aee3a742ed8b3f16821f1a2cdc7c5015d10fe7d090771ec10856249928d152e0f0a08ac2150aee04549dc811509760e463e38dac822b08542bb8b3f02290a4e725897d0721084e4ed8458822b10fc1ab8875042a3a742b885770a6606ac2ed81150526255c21289530f861ef43d887dd0fc2203c4728ae5153238b459591991c7649242ce859b1056084c54e80111af6003c0cc80db13ca1c8a54ec14b144a) (q (ReplayFast.packedGroup 6 0x32c132833f245a035c31292210cb23f842f185e7041a03c419287df21fa20d416e88bf03be23e44508939015e339c095902283bf00b406582650c4a488416e88bf245a035c19f86590bce03c47f0820d0b52077c53b8319825609b4993818485bb00b419287e10196099419f86250cb2178c9108fe1041a1f7c87e831910f248b406b8b130bce1ad408c92f301460b7471081ef0012002c33d843f03be29dc0ba88a50f421d6a21fc8a1124605d40574325863248b406b80cb04ca1894910833f0cb2179c0788fe1041a16a401691a5064a31644fc432591f20c8441a881f12721f8c67387ff07e2468471043219f3609a40dc8063058a0eac0c44319819609943129221067e19647f0820d0bc60c6445c8e6d21f90c6619f80cb04ca189432c8fe1041a0b0c189ca9b124a2cba161c8a7113e29da127c28d03b223641734157827a060a06bc0cb04ca4e14016833f097a12dc2618625244219642d48fe10bc608340ab91a51256093c49687e327363e6c13490f9037220240d4809f1ce2066c2cd89c304da035c3ad88bf01fa0b0c7dc8d5882af0cfc06582650c4a19647f0820d0bc6488401687e10fbe2b8c49290fd165e077c5528a9b0f8a055c0af819903221b0c43c8a371c41093e73a8f9b100a43f2016c33f005a0c4c8b3824f0632066431281de863300b40658265067e47c49158934862721a446e93ea805b3e6419f80cb04ca00b4941424fa3622dda016c33f049e098425f9295019609947f085e90bc6190c106936121fa077c53b91a510ea21cc09580cf114e26fc7c59263245200b418b8182849f032c132833f0c4a29fc910865903be3f842f38b13041a4bcc8da8a7714b6033c18941df8196099419f853c8197077c065861709b6136419f8f9904fe0cc419792db0b4a2ab2122c419087d077e06581df0532165c1908d67048a0cfc5d0819912ad091606581df0532359c18c83210b2e0a542d282450c2e136419f865912a6093c1118325246238fc217936525aa2242192c24f0c2e077c19085a525b9093e30b833f03be165c32c857325b6093c5d08b3725e5093e0ef832101960a646b3833f12a6165c5d08319052a091426c9077095a4b540ba8263001220140f741df83be093c2cc833f0c2e032c8218a77155a21d20efc0cb067e2bac7809167064a077a780caeb049e032c30b833f14ee3c044ab81990cb93c062cc8617155a15da575c4db049e3f847cf85a90256091406586170b06136419f80f115d6459c99f8a77041e1f8c440895312ae22ac5ba8f0120ee49b47bb8dfd0102060c5cc8da9209e377c21e873b211e48c41354f0181960cfc575916712ae185c53b820f12a62dd445587e311024cfc26d824f1f3e09140788fe10b52160c26c92310cba3c045cc8da9209e377c21e873b211e09ac91f816f1072132404b508f93ae030c0dc81ef0586002c1438bc91812322c20b81750e253c0630b833f0256136c7f08f9f246219740658957048a03c42cc84d90306018c8478f010992120c598523184b215da847c7cd00592bae12785990196185c57582db253e1e0c5984aeb8196185c19f8aeb211e20147cd826b064a48fc4ab508f8196185c19f895312b20c9491f826895d7093c2bb85990c2e0cfc5758aad14ed2bae0658f98849f032c7cc824e83bf05443e28e7103be098a127c0cb0c2e0cfc53b8aeb0cb2093c4a94aeb8c2e0cfc53b820f019638fc5ba8aeb04b24b6a575c0cb0c2e0cfc79981990cb2093c4ab42458196185c26d833f1e3a0a2c2e98a31065e083ca5f8ca905d2091412387528ba7459c48c81db1951032e0658617067e2bac2e984c31e65174e57585d296b3185c5128ae5125a19fa575c4db1fc22ce406584d9211e136c8d145d38c2e4a5a065c0cb0d6a185c5758b3d0ba52bae06589f892532cf408c45d38bae4b6a1c6c99f1b09032e30b8b5909b63c740658b3925b5032e26d8b591e3a174c1c68617067e4c0c575922d095a24a40ed81d72462032c1748bfd205124a6494930295d7185c5ac84db1e3a4a5a494c2e305ce40a4107892920d202ba065d069024602bc065820f15d6169a981c32f14ee083c81482e705d2075c063812296b3185c5ac93030bae4a5a981cb3d16b34c0c5ac800b0ba60e3430b84db0bae48b496d84ad15ca29642d3832712ce10a2981c617067e2d642eb8659245a12b496d85d3071a136c5728a590b4e4c0c1938b2d12ce258c4cf842901a22974057824b20c549967a08c909b771bfc3818dba8ba7185c19f85d31e66174c30b92970971235e10788d724c94a5e5a192da871b136419f828b052a0a64985930f252e15dc1c68b4309714b765989453165d19fe50d8b30871b0cfc26c828b052a0a6498592970ae64c3c1c688c1117e4bcc35a438d85160a5414c930b067e136494b857716860a2c078833f09b20a5414c930b252e15dc987857310c23e1c2cb85a504da185c256838d0fc6083c13181b9057a2f5475f8185205e04ac91a438d90c23e1c1c693c904c620144058b391e2d0e363ee86b50012077c33f838d12c64f143618024a52f21847c392dd252e09a43f181df27914c3e2cb8617067e3cca985c5970c2e0cfc799828b0b2e169430b9303867e196496d8573109e02049818b4314b21ad425c8b31224a23e41415303918222fc35a8a0d167a4bce2648118a5bb) (ReplayFast.packedGroup 6 0x37f2065c08106b200b40ee80b101ae036410380cb0d6a063446485c903122e645cb8da9209e377c5c68ea7058a35a439f8569003e1fcc774820124fe04cc34c94b68197081c01680d701b20774058808106b2270c0c48b99172e30c46d48ddf0502347c2828ef116be091c06582cf049a2cdc7f881390bfe1cec52a857705de273c84a827329191416040802d01ae03640c48c311a3e2e6c7ac8b99209e36a410387d104460cfe2e48441087a4b0c1b5882e840f035c103833e81af077408e8359005a21e42828de5048e3604256813b1efe30c468f80d711ca21b48cb40d794aa286c59b80d70c3914160ee811d0a0a0b3c19f949b166e18762bb8dc28a0b020401687bb0a9107760408359005a077409d88610c3a23948cb81871862347c282886d8bd229fc6f284ad0cb21f34503875104ca15dc1768d8f0bb918764308879005a077409d83590c3a3dfc6188d1f1ab2379452a8a1b166e035c2bb886c90f30d6401689c50aee21d4436ca7b2a0d218601681dd0276020406c818117322e6c6188da9209e3d6468f87d10446379410385c9088210f41b5836d080220bc51e84ad1ec24a340b9482f8b923a9c4e193f514aa28846398cc918d6301c4178b8d26e6105a417c8c9118e263433a86de840f1f446f2802d0276020406c81811862347c1ac8a7f095a270c1038d6721d638a2103c7d106b229fc25688091222245c103480992ae254c3e688e0840f1f44111802d0276020406c81811862347c1ac8a7f095a270c9fa8de5173634ec8568b9705021f8c71f87e5252a465c47c87cd296a4c041038659140e14cc1328a551be20f942c18ae529be28841b68f17151224745308abf1ef620f4624941e840f1f44111802d0276020406c81811862347c1ac8a7f095a270c9fa8b971e820a045cc904f1b5216a47f092c30a12081c5108c73123a3e8c5d18f7b04e2162493382ba8a0b1414170432395c60c8a3e8c02d0276020406c81810f7730c468f85050c3b0b8401645fb922e0d649998cf5166515a635a818d1ad25292282c9c31ab107760408359005a3bc45af8247027215245cc8b97186236a46ef82811a3e032c2ff86191e420994167895312ae22ac3d789c3067e2cdca838a550fc229ec79a80d903ba3fc4177873f001e42541378667007636fa19fc3591de20b3c4ab87af1386254c45580cb1e42137c30c82650bfe020401682470a922e6c8568b9705022e646ef8da902722d7c71f8d7711ca203c5e180d905de09c413994a685df0c0415e81f125410b3e0658f210c3e17fc040802d048e15246188d1f17363d648568b9705022d7c7788359106a21d46b3885d237e03544e288810cce1b841678a7f21222b8c71f8fe109923c5c28284510a220bb452a8985143e42bca1d881b102a09bc18242cf96be020401682470a922e6c7ac8875106a46fc3318d67110242b44e28bc3173236a41ac8b372936063446485c90fa1032e1238ef1059e21d46b3885d05de2cdc3d78ea301962cc2177cef106b229fc8488e2909920b765238510859f020401682470a9230c468f8ef106b2254c4ab87af13860b3c59b8b130cb209945729396859f0d642bb88ef220619642648f9e848f3bc41ac802d1bca293471a8b3305c2035c4a9889919ea2cdc2bb8a99105e1f8a06bc8751ace2cdc71440cb96be3bc41ac893b232e33b44ab87f90123226447a402d8c4a0cfc0658265048e19647cc809101ae254c30e8f9f005a17ec26e84fd1f36083c50a8b7483c31a4c65d416384d20fd4167820d02c613740f0829712260cba167c26926220b72166c2bd0b6a0a1a13dcdbf03d5093645588c9299d091e0168b3d0bf5035e2fd802d166e035a0ecc07500421b8a06bc5fb28ba00b2048c8d70c4a076440485fb012200b40658265067e27e4106820b048e093426e8f1d0f764b6c06b886110da0a3449282e705c64e3c1668899024600bc2b48a8112c6364459a84830992496206bc625067e032c01680910bf620240ec88d713f2083478e92db048e0b3c26e820b041e09ec43c8aaf05de1ff406b812291af18940ec85fb005a0cfc46b89f9967a2292491c02101da1102452d043227e359a167cd6710ba0a3465441d98c4a0cfc065826503b2083489c42cd85120b8c063832e83b30cfc065826503b217ec0168f9b03b6013459e9166809b3e6c1988a770ea6013416682cf155d077e107820b03bd22468218d6710ba44fc1468247195120262f2833f0196099494147a198ee1aa22fdc6b5012200b412c80288b372a9c9ae43239ace254a18dc13526950766135826903b20b7610684dc85ab1f8453140918196099419f86250122130c32e409185aa1894048859b010a00b40658265067e2cf432e865922f217ec0d484fd04d50b562cd802d10ea18940658265067e3fe432e40918196099419f809121ae07642f082d5201e39c407f903a85ab082c18d901705c502462cd80cb04ca0cfc16a8091041e083410584dd202e0764171828d051239c419140918b36032c132833f0122388416e943e85ab032c132833f05aa3c720efd4bf155d024604881df1ce1166e0168b370b3519ee8b589588b37189426180cb04ca2f2a29ece6907fe388413487ff03250b5616a8cd7041a4f842cd443f9d9e00aa192c0bd1f650b760eb828d0b35077e144859a81af00bc2b4402d805a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c42a89c505aa0b82172c6632092425ca7342df8046154c68b8d21209e3a1c5bd90ab17860f947a2836b1e6617fc82442d58046020c0a58a2508a6356468b8d151a32377c7a08f591f4e1b8c455872d12aa23e43bb428f805a008c1a780990aa6052c0db84c3144a270414788550106114c6ac8d211a323a1c5bd8f591a764c045e1923307ca0f8c9ee86e3257a0db4239860b238a3d3c55f8d2d166e1fc4537428f869e05e4011821112aa25646d0886511420ba417285e103d90846a5f88592116255a0bcc10b02f206ba04cc34f225d00b625e91ac804700b41708023005a026459b821084cb241c74141e180920eb206bc0c30829008e016809904220d5453f84c31686008c2f480d701320d5453f88e514f636744a981a3122e23a4213402381ae02641aa8a7f03c2008c46890de804702641aa8a7f03c2035c261802d042212f44e084ab096e008c94a895712a61f8c65f87c30f6222ac40780fd029628946ac8d171a42345468c8ddf16f63d047ac8fa70e7e3fc41cc933127ba1f9c88a82ff2149078604c84c303c200b2123cfaf0e224c7c353402381320d5453f84c3005a08445a188f901ae02641aa8a7f098600b410884bd138212ac25b8ef1048e245c0a58a250f7a1f0c3f180fd0fca295468b8d211a2a413c6ef8f410eee53f43bc86ff0e061a4434a8693131a38347d38dbb06e24b0c03d82b70045035e04c835514fe130c016821101ae2d0c5d741ff9e2e25e48eb41dd81b63c5a06bc09906aa29fc261802d0422035c57181dc81af02641aa8a7f098612dc016821101ae187c32181ff252a359c42e8cbf11a23c5c4bc8a1312ce276c80941ff805a02640f0cb430421035e04c835514fe130c0168211097a12ac25b867f165e2cc4544882313322aac284855d0cb216a42f480d7168621ca06bc0d703bb2d0c6b340d793821f7c16a8cbf11a203f416f90472a020e6c0f04099805a02640ee80d903fe0994147835901ae3794227883510ee22e40408ae303123afc6708e331271113e1ac80d70aee113c2858927124251a2285c35901ae15dc865844f051e026401682e11bca0d6406b85771be2505c6718ec1125e127c6818895142229d4297444f851e37941ac80d70aee432c6f88b3316622a5c5708968851f00b404c82e116860a3a1a5c9e90f290a3e1478577005a026417081dd01b243fc75f8ce104ca2cf4285834b0cda113c5728a710caa20d45608a8b127119b626e9051106a22e45718c708a170a3c2bb802d01320b841a58f20851f15dc016809905c2077406c90ff1d7e33845cb8eaf05022e646ef904f1b5204e413281ff167a1324147873b0e7e42f428586570bfe18647908a750c3a1eec15e92ef04de1f443368939106a41423e8c407143e11ca336c9030e263c8c646866d0cde425482447bb85520c1c47e890127d918768278da9058a11040dc83670a0d142e827802d03ba03640ff90bd04ca36a45c685a91fc20b1449185090fe649fa147c02d01320b840ee80d903fe132413290ff173236a45c68b3d0aee3afc6708b971e823abc827813903de522c32b8b050b523f84285825d26e64b0c2848c711206289477987770ef2101c388881119160722132c02d03ba03640ff809905c222fc46083590aee0a3c13284c903de522c1ddcb0f0cad09960ee8099117e230450383590c3a09946f28a11296a37c43f18fe11a0509960ee8099117e23045038db712d20d642bb826509b6186c1dd8a9f0a6209246d247299bda522c54d8df10e5118761ac9416851f026414781dc8bf7427432b4265805a02641708b4304c915ce13882ba84cb035c132802d01320b840ee80d903fe15dc6f286590bc63f8454d9113106a21dc45c89c301022b8c5858b2f165a2e6c75f88f91242286ca078df11eb233847dd8ded0dc61cb449c4569826604b46df426584ca00b404c81dd05c203640ff8b3d14fe13242f38659168615da132c02d0132077417080d903fe18647908265049a40342648b3d06972d0c54e424d9e420b8459e85e283bb00b41a5824d06b20772282c5e90cb10d6604c92cb00590bbe520836712fa0f7c6f883950af9093604c802d05c22d0c12642cf98762332126c34b005a02641708577167a088e2f488d915c63f520f7ca111e41035e0168d070131032e56480d1092502660168359013215cc0ff80dd01b245bc65780f511c64cac79086590bd2175459b887514f6272a04cc359019621cc04c8ef129a90266016809901ae063659b82e081af026406b835901962d840168a7f16fe30c468f818d03de0994323855d15ca0b844e082231c7e234487585fa84473c5c4bc8d591be2088ca648326848f0d648cb820792ae080648b8e3e83df0634016835901ae2dfc6188d1f013219646f282e1138235620c6c02d01ae2dfc6188d1f172e0a045cc904f1b52026406c813b019616a45898fe10bce465c2848dfd13824b0c9fa8a55217a10f4510891d1f4616247bd40998aee00b41ac95070aee032c439835901ae0264135910304d200b43f087df044200240f740998aee21cc1ac802d013206343f087df1e6a07be9e381ee831b15dc1ac95070059035e065887306b200b453d818d01ae07762bb9506831b032c4398a7b06b22d840168a7f11ca17a44a989170fc6076c5d382ed1f0e114472b948881af032c4398d9d166e) (ReplayFast.packedGroup 6 0x16fc09e818517322e5c75f8da9209e377c7578c63258a11048a5825311920b1442f8ff109da00749a08379145250f2129c0270b7e1ad407a813d030a2e646d48ddf17363a3475f8c63209e11048a58253076e22ac46188bd11620cec43085ff0f763e644a98fbd1c02219c834828d25b20ba482d817509fa002c0f64861867616fc07a81851732413c2208ebf18c62e6c7ac863f16aa1eec7cc807f0a6e254c8a4883519964c243488a7912461b721dbc0270b7e1ad407a813d030a2e646d48ddf17363a3475f8c63209e11048a582531fe21cfc33383b70c7e2d045aa87bb06f214dca0143b78d6a009c07a813d030a2e646ef873b0dfe1cfc33186671fe216fc6d48b9b1d1a3afc631904f0882452c129843d1eb22e5c7a0860508c21edc88a8b410f763b3403f9309107e29e412042538d6a14cc2bc8da30c7e01fc5a085ff0c0a3e641db885f05160cec53b895303e222ac129823690bf232416282538f6e1cfa013c13d0d6a12d401385c101e623240c28b991b520b041368dad0f961fc4129856f26be295c3c543b79c022b145788d2484a71ad425a8dad0f963e6441383f707fe014464283bf25aa3aa4129885b129a0edc10f832a8fe31ad407984b50af240b41a08875207a0c84754902104160efa013c7f1027a01fc0c38b9b1d1a2d0419d807f096a3e6442f8827004e0fdc1ff80510209217e299856f0ac6368c92481cf051629dc19781f100aa4b3c9138236804f12d441383f707fe014405383bf004e3aa482d8e00904f0df480d47f1968215e43ddc875267a52fc9f5479398de302a3c8c2e11a0e0d6c59b91768e4703ec0748dbe8deb211c41d8cca8d4319648818f1c8abb0d3c39184c30aba2d4c08682f5069e1c8c2618b3d16a519b6312892d201515761a78b53069e1c8c5a184c2806312f405087ad00623f1c0da834305c20d6c965810d167a0bd2296c1bb25dd0efe29689a1078900c605084bd0f5a00240128031006e00bc6a28ddd03620d6c37a86ad0f261e445a1946d03160f12018c0250012028425e87ad0aba0d6c1df88db00624a8c35686f48abb12f40508b431a09043625b810d06b60d0c1708b430ab9191e1c083fe8abb12dc08683430aba0b822bbd0391d662cb4543880715de4c8c378455d8aba2cf41ad455d8bce144454b8a4729be35bca5e9168821b0efc3d69193021a1a1c7e381b48a171abc10f45019e3a008c32c8d6f0ad60a2c17482e30cb6201400481ec851f26ac4db8960848f11d42c48470833b42e42ee419b944a066c5688ccb18da0674380950526b1067639d873501f646720cdc6ff29fe1ddc39a80b301f605248688f3a807f348468a8b7b1e821de43bb888518722b4463a8c8b048d00b601682e101322894481814b069e008c5a19129096e00fc42889c301063c3c349819b1ab2348468a8d191d0e2dec7a08f5906b253f406a896083370264011803f010600b417089c310a22cf42f48b43069e044c47681ef084e19640dc8533048202565df8d1b1ab100fe01682e1167a17a45a1834f004600fc08987b911da2844a5a842703da02540bc403f869e00b41708b43225212dc59e85e90336191c2af8d6f15ca00fc4b2896314e21164a0c86b6807f00b41708b3d16860d3c89484b7033635bc2f4803f0a5e2b0c50989db29bd00fe01682e1167a2d0c1a79129096e066c6b78ae50b06191c29985e90132240c0a58023115640a4475880f10be2a6459788271d66298486181a903461bdc330868d002200d4171826d007e1c04a7e92650e6900fe5128903029600fc49c8847033a327c6538ddf17ca1cd418181f31b7506763bc877705aa1c0c6dd8ad1188e1a8448e8303136e0db45f18cb8807f28940a58cdd19ce33846ef8be51d0e328c68d873f283e0c0c3bc8d5901d207cca3f89b7007e4c5a0cdc5e90cb2088c7908d7914ea432c567852f153240a204cc02d097a0b841a78b43225100b6170802d033646b2016c34f033600b404c80950d0e03fc3e18cf9019e03440ce80b1144a018c0a580230a1634847438b7b089e1574894419d8bca0a4c17185011c950266016834f004602ac04c87bd033a0a3c2f291291aba3ccc1c8851d11a6160426c84f729990a3e011828f225102660168023015646141a781b302220264089419b8336348401681a9097a142e1a78d59138244ba0cdc02d033606a425b84bd144a018c0a5834f00463a1c5bd844f0a161a1c058912f0abb154c4e08e408a17008c055809911c625644aa874312221ffc6ab409980460a3c897402d8296008c01687c70f7a1f0c5128099097a12dc04189c31ab2348468a8d191d0e2dec7a08f5904ca0b541ac87db1096471a1acc44f05be0d6429d8f4e889f182c6e5435987ca0f8c1b6836b072e4124172c60b1e9d0b7e2a38f0285ab1bfc4828776851f270c6ac8d191eb234547a08d2116f63a1c0418a250296154c42a9301178642ac91980d505ca43b204cc02d0f8e28943e187bd02960d3c0118099235a020c4e18d591a4234647438b7b1eb244a42a988552466035416f904901d2182c7204099869e04440d68099235908462ba893481330d3c89481110bca0d3c0118d5d1e660e4428e88d30b02136427b82e3019e0a8a016c34f005a12dc08881b6805b0d3c0168099051e0b54108918886ab0db48d542d5a02e00ec08980dd0046)) (q (ReplayFast.packedGroup 6 0x35bc2af856b2692214459e8f2115ca37b4a458fe11586537c5978df109923ccc1af851b924a47520cdc853118215d402f807d269219dc6b785830a662144423883b106a22fc079818917322e6c6d4904f1bbe42b449d819b217a1cfc39d90d1052a4524278906f1b9913c64eb870508763a841b5886c852b31bc665852d0ce5066e2ba80f3031230c468f8b9b215a35bc2b5853303363c84572819704aa2c8c47c8b6f281a37c43c3813d1f763d9c4db8a548337286c0cbcd6f15ca112c531405fa6922cf402f8a0d00be12dc42988c10abe3f8414a819b0cee35bc2b5857526922144423883b106a22fc0cb8c9f1e82377c68a8f2115ca13c467f82550d7628242888d591646266c4c289b72726430c7b381a729b21cd2278d09d06172b9435d822d941237c20cbc67700be214c460855f1fc2066c14a89031ade15ac2ba85332692211c41d819701f23c8457286bb1412144450d8df1130a052c3bb87791ece36ec02489b700d60c2c1f141978cee22fc02f88531182157c7f08295033635bc2ba853326922144423883b032e377c39f873b29fe1c0c568822d10f23d9c03b8021144226ac1f2830ba0ae2952116c903136e19c47738c47028e01ac8688bf9215a0a0468c8309060635642ff826d15ca485a0cbc05f10a623042af8fe103360a544818d6f0ad615d49a488471076345c7908ae50d76286c504851114aa37c44c289b702960c2a02fc8531182157c7f0819b052a240c33b8d6f0ad615d49a48851108e20ec41a8f2115ca1aec50d8937045a03f427884ab149237c4799896b281a2a644bd912d034e065c37b868f0d86017c24884010a36327c68b87712a06295228dd04f1bbe10ec1b5887889e308b442988c10ad6066c14a855f1fc23c846b78ae50d76286c2ba89030cee160c0a5869d0b8613c416a86f5229207d41cb860d0c2113c614a819b120624dc116867701fa052c2788853118215d434e85c30ad6157c7f08f211ade2b9435d8a1b0b062144423883b193e329c6d48ddf17ca2dec627873b1f1247149fd874689e342a493294fc845b24dc42988c10ad6066c14a855f1fc23c846b78ae50d76286c2ba9349120619dc2c1853310a2211c41d8ded291637c4530814b045a101c2788c9f194e3d048278b7b1a2a11c41cc839701ee0f3452a40f7887203dc21d44f1880e257c14a819b0296214c4608575120619dc6b785830a662144423883b0ef21ddc38586f5187234dc63a8a8f0d4e1d141cc914908e206f41b485c309e23072116c14b045a26ac4db828f195a37346988ccb151e09cc28d8ca70ef23dcc02481f3060618445f0860d17fe01ac9e5451b97b22f9428d8f891e9e170c15f422d845a295235dcb311a064ccc49742958336214c9a48851021a1e4417a419b90a64d24428819b021a24ec17a419b90a623042af93492346066a119ca99165d066e9a48b3d10a2214c54e93491182157c6b786770ad6435c1a18e53095612dc51286bb0aea211c41d883515ca169c768826d052a1a1c45f80fd142625ac4b1897b08b21bdc598868f11f2066c52a89ab04652a7642993491182157c6b786770ad6435c1a18e53095612dc51286bb0aea2144423883b106a2bbc2d38ed104da0a64343893b13b627d46db8b31165a4ccc07e88f915861f8c78b88010dee1a3c0cd8a55135626dc119cf670e7649943b8419b8cee03f442988c10aea14cc9a48851108e20ec68b8d211a2a36a46ef8e871e820af4119819a8d77168435d8a81801a054432d42958f720a6414a868725f919de5408853118219dc19c8d6f0516157c78e934921722cf42ee4a81a692214c460856b0cee435c6b7855f167a24ae5729029153a24ac5974677a6922cf44298aa1225223042b58f210abe3c746b785750a664d244288847107620d45728a81153e2a7450d8df120722a2c016814b00fa13249e88b9717360a047578f41215a1ddc3bc86770b4e09b418180470f0e1a9c63a8c390dfe2832550c853118215ac790855f1e3a35bc2ba934910a2211c41d8835069e01f449d8ae51502286ca078187153e2e5c5cd8c311be240e41408eaf1e8242b468f89030eee1de454e86770b4e09b418180471ab226ac4db86a71ee631d43858c388cef160c2008f9508e218341cd83990d4e31d461c8c290e1619dc6564a9d95862a7254fca71281a2a7654c86b6950335bc572856b1e42157c531933315861ada53fc4190afa3d849468395025604140c38e4b270e2e6a537c6252421298e85b8f70845b052c6908d1517ca3a1c7a08777260e08b4181914d04de3c52116c22f045a21823a3c83b25de477c37a874694b718944968f9c8d430ce431286a093f3288450e8dcc93d33aa4865938320e635dc8288f21152e2a6417a85d70cae25a46cd81a5225a1be494c89f493cf26aca3e493b967a4d222fdc49f20e6179c2fd48ef80a24b32474c3fd25721bda46dc4b1286a3aa46f28f21152e0df481548c1a6922cf446048d791ae038407692ff1dce01940c348d78312061403892fe919b0ce435048c190a2214c41a90732706432c7548f2115362a6454b8fe10fc625a44ed8d02912b4e0c865907321ae2a847548a9b15322a5c8288fe10fc625a414c89e71a0521e6a7f930d0e7d21b6635867290c30b7c1aac3e506aa0f8a1dbc4b92165094e316945509b9009e01386b501ea) (ReplayFast.packedGroup 6 0x3f48018d810bfe18245989199068a26644ed920b08b21ec26c0ca551a323d646908b7b1b0201b402186e09b37216c71f8e01143628944908e2917820a7464cc96509010c7ea75867f10e2270c43a88671c02216c41a919929d638a4a458ac513b603f44b4845912fa3bb418f902b0f6225541a281a5032a18241fd8797072a0efc37e803b21aa326431f8c5f18c2413c6ef8e8d22661ce436b91c8993303f429b85431b22303c60b8eaf193211bc39c866725793646a7b843c9b03295468b8d211a32413c6338f59087a527c31f88510a6e4af26bbc9c30a9a3a4c52a431fa006132c61888271a3e40da14ec85b1c7e3bc47008ae31aee360454b8ac11bea2a6c78b8fe10a22522c35b80fd10ea16a44389039163e284c2ff85930e3a167c454826d053a400c5cc8b971d7e36a41408c63057618fc113854d1dda1e7c0958301063d0a7677887b120b21e6c31a8153053936065659027165535de5628ac717811fee3fd8ef10f623ce44a783451c7e237454c8eb31d5213e4538811a9aab16e40de854304763a3c31f4d53920e1dda33dd1b11c7e19ea69bd1b10cf638fc59d887522f1244e3f0834110ea244c2124d0f88de1da42364b8188de11b451481491e9102e68a480ad1f0a1c0c05c49d38b1a02fc056488d80060dac6de80ac908b2d1c496883b2001209e8dd83fe8133222c3ed408b896a209c04c8ea907ee022c1df4099896a209c1ff4017802e2d0404c47f192061ecc77b4099802e2cfc04c44eb92a63b94a5f44e7869a21d499e9507297e437a04cc099002e15042a2854309c6138426f853311ae139ca4d813b1a4a406a273c533002e150c2a088d70132138c27084e501e652545ea8ebf182a110429985430a82235c5bf8a028133005c2a085450a86138c27084e509be14cc04c84e711ae1eec46488450fe228f42754845911a2114a4a48d79cd22e02446c0dd01ea03f43e392a489cf2cfc00b43eb8116082c13440999682005e27184e709c2134426f85330046152c2a3801701322cf40144099a1ae0d1c6b28a33094a12f407a8441182e30546188c991aa603d486b83471f32026445588c912a63ef46be8d0e813303d4011873b15fe274c4468adf11ae352200bc0230a8e152c27184e709c2139426884df0a66026468383eb213a129432e911906b603cc1628bd517ae3afc7e48d5515fe3db439f873b15aa274c4468e3515be04ec3818d490302005c77343eb8a66008c683854707d612f41ad865d09be3c821f5c53309be138427180230a96151c04c84e51a0e04e469b80f3058a0fac5ea4d57888232ba69bc353195e349607a8b5b88822d6c0c24099915622f446483531b32026489e8d2510e23aa2692c02300fe15246578b9901ea412a04cc3531b3202643d891fc93174d8c33d49778cca25da415c6b501ea06245cd8f591d1a2e5c7a08eaf1732377c09e90f71f9e20ac3338d2513161bfc44587750d2a1a4c4b08b6716f310145c2498b9e821ad44c687750e063b34984883f103208fc2a885430a9a14dc7bd89c71dce262c5bc4d25827a03d40c48b971e822e646ef90a90e02220c3ba86911d9920ae69b882b1a4934de37f88830e6d34964c686dd107e3b3258ec347163934169e58961075e19944de8cf58d2a1b7a676ca9719da245c48894eb24be1f8a676ca9716562b8c5808ce2947337d451c8ce9952e3bc470b8b2b14ea2b8c671ce011d6511ee425847a99af00741b481d517463a8494986910e0604c43b94cb990ea46525abc0fb16ad322e6d48ddf05821cdc4478286973f1eac012906c96bf130c1a18b1d9ca635ac7f0485386724ab2428c07926d1172e53a8e1b1be22cb46818ae51e1515de09d813d1be24ba2211c05f16922d7c4298851106a2e7ca0693931d523acc75a8a750aee2b8c5728ae10fc613744b486b10a3e108a2bbcb5f10a620d45cf8eb314ea503475a8ea90d6a2c742bb805f165a3854924851d16ba0d8c31a859d1d8e2c3485c85bd0b952e7e5af88531ffd2c765af8853163a2a5c5cf8df4963b20d44298b5f10a2503458e805f1d523acc53a8b4914a23ad46d78b2d0a3a15ea58ec85316be214441a8ae315ca2b848288c8b2726503475987e312d229d435884dd0a3e148458e89a4991720d44298b5f10a22b845718577152e2a644b487e30cfa2e7c528912c98e337c458b940c98ab2c3c6814c4f941237c46248e1528361372624ca751797112c7594baf965a4a342498a9715360f0a5d0c44b27251c5e004837f0e2e4a8a5cfcb4900bd2dbe52884af17892d7e5a0805e96ab03bc9ea4b53947a27cc4ff93db152e3acc7548e5909f238545438b2d0fbe2bca59ad3db0ade35fa585c5430a6e3d3a575c0ed06ee2e7c0c44613944a11ca222cc2918aa184a1d8ce150761006600c8ce9076611142484aad8b5e16ec7a74aa79442287448e457780be214442988350e0a15da550c5af27ad2a7e6c68510953b282439549a3a0723a2249dcda320a1230648e8c7315a231ac444947a90db17b4a2b48479ec212543ce89a3251d20ee53a8a7124922c7a3a3ca09163d1c2e6d4904f1bbe0b0490284410e7e1cec4ba8673111e4892382cb4116924f7c3d58df513f62a5c9c990c28deb028437d467781f6478a2bbca0100bd14b64b48a970aed017e49d805f0336283202fc19b10a623042ba805f0cee))) (q (q (ReplayFast.packedGroup 6 0x3d6468f8441087a1b849ee930927ea076491788b5248636fa7bbcf990c420d1c01188e32232254c7de8e01090605a49688c2716653d8e8b88347241a20d47cc943094ff195c2998a7f1add3d361cb90e6930315d470482168a07140c4c08a868e9f2dd448b874f119e23845ba86b5166e379442d8d0d15324bdc6f889791d650c6653b83190661275606f841682670364160826f1d4e0b142da8f3b037e04cc0328ccb1a5605fc5cc904f1cfe10f420b89d5166e25747a2cd8b15fd0e7629d839d07c53cee16082c51d4e47ca493c9271c0d1b0654b8a990d813cd607990029e172cb45ae8f169e07108c07e88bf0b7a24e466e8ce71b523f0c9b98b8d23913bce49389210fc6008c5a388b914e63bcc58c8eb29de7008c5a48b47124222e449387e314e63bcc7518f019ffe2cb2779cb271d653b967518b311dbf2b94768ce9d20a13a4e0de8e8f89c60902494cb4912513a0e5a48b3d168639d60f78e57898e37b458f4e5389da00747b14e419ef21fcc76f4d1d873201ac1f1490980fa03640bf4641860e0c040fb890881cb289450d80231c2e065c778824d00fa036409c817f17322e6c6ef8e8d215a3d64072864112e6232439d873f0dfa198468e87a910e21e6c3ca86af218a05c268ece17143628940cb824d01b20394011807d027205fc5cc8da917363a348568f590c8225cc46485b51bbe1cfc39d8b971446287c4e18ff10cce258484a8c030d8e325e8f493cf1e9d300e9bd86e116ce20fc38393a892e72894778802314361e8c3fa841f05ea253c97b864926251fd63d18d2716ea347464b4641966e03960118a1b144a385c0cb824d00fa036409c817f17363d648568e8d1de2039447087a3129e0bd46938da110b22b8c38a8b2b20221e543568aaa85eb20d451287a300fa3bc450f8a1b13861b8c370868f0f2a463438c871502e2380401d855321a20fba072ce17143628940cb824d01b23bc40118a1f01ca19044e182f5152e2a6c54c8fe11c7e1fd43f18a7320ea2b9458d8511099245a23facae3237229d483a46419c2e065c50d8a25049a03640728ef10c8221c454c8db68c83385c0cb8a1b144a093406c80e51512008c03e813902fe2e6c69d90ad1d1a154c4e0884107ca190441a8da123d2090455f8881037e25cc8f74641944a1ea47788a1b1b6e1aaca61864123190396011807d027205fc5cd8f59215a3a345128ef1143e286c5958b3315c22b8c79080e50fea270417a87a91b6e1aac6c247f594ea3dc217ac07d027205fc5cd8f591d1a21542a9884114fa035475d947481cb287c51288351c0236842a989c11082035475d80e4849b3bc41ad80610f62255c4aa824d1c7e34044118ae1165509363fc806100461e4447a87e11132225c43f8b2b0f361e5454b8c02832f2cf41268a25032e17fc3fa8b4305e91fd6512824d00c222fc011805f1c2e288c50f810d1386020c7208939275a23f485791db23b21b8c07c80e7190e3dac79187131d0e22bc3fa8c89287625cca718cc69c83020c4e18a23143e28946738ce117ca3a1c7b5885101aa1b84a1d9095000a04fc63c90cf0d51065e512824d14362d0c17a8e410bce12dca6f8657158a065a720c2f51ade179c25b86569c672b948b4424d8046017c70b8a23143e289450d807d01b24f445cc8b9b1d7e36a46ef8e8d19c22cf45a1824d121e11343f187e5296a22fc39f893911f23ea447e8901163e06ec857896b11811136512892115c619fa126cb430046017c70b93d11d7e338459e8b9b1d1a2e646d4835f01b201f40f786191e42093445f8d6f14ea24e432f8fa9099206e422685069c2f008c31288a306860d1c70b8b4316b32894496862516b2286c5998b1f1ade2a6c7f086570992282270bc0230c4a228c59e8346914728944968a1b0cfe2ccc6ee8c27001a4b840b588a325c60cba6eeca77058616948d24dcb8a6619622dac5b51b8709c41604d8190e2238c3da835312b1310e2a785331886153c2998e891b022a5c54d8dc314e229cc53a89690fc61374490871d1662167458688a89b87153c2998eb09b6f38fc8d94d819d122b3c8a18b2a98872b8c57289ca90c7218c45c902912422b8c2e28f168b2703f443889b51352270c43a8e011102216c41a85931b52413c4f094a9057610f45f381bb18e62dcc750840d0e0214dc0fe869105ae00ec036821f047e2efc5dc8ebf1946310c8018775120e04ac80f459381fa26d44d489c311022e645dd8bdd2006129c1ff83f700c63ab40588db70b261c046c081bb0cce36f615d8fd10e7136066de82bb04722f540fb8d81188d36f60df8c47047e18ec6d2c3011b4a0c126dbc2971e9936960a389071c1d164e07e8dcd18e62f9c6918a6913c22e645dd8c7f2006129c1ff80631b4a0de46df844103e6164c11f4da58376199c15d82390dba2f540fb898d1b033f244628fdc93c336a482782bb088206ec1bc4593982e413c60a8bd7115e0aec4c68ccb044e53c218fcb09161e3804440885b1c7e21c443a85a929d6522c6ce8da51c4a278454b8ac50a22360407e831f135226d42ff8593090213742cf89cd13be137c7428961115249a46a4826d0c7e2b6429b8b0b1b22100c61b8c0e93c327845974da59536396c5654d9d9fc22a6c30f8b2e9b370d6c25e865c9b0321c46cd8a551a420fc443a885b1c7e219c41a94eb2916) (ReplayFast.packedGroup 6 0xbd40308b3f1e322d24a458a1106b253b44918609144a0e0c6bb4809a916284449143598f7a0d5c9dd42f587de1ad400089c301020d6478c8b492916284449185491862347c17a8a548d132d24344880885eb1ad404083ef06b2000478c8b4929162844491854917363d648568e8d11c2289426387a3129e0bd443a49239c2a37c4491490d94ea2b9470a8e548b0f161c44387c087df000435a890d00020fbc04186b513862cfc33a882f0e1d2c4635a8b3f169234fc476948b14223e6419d8527249238644a9490d96921a6a387d4b5291618cc23b8b0d16022c3c58a46759422492472b43ef86b20fbc470812c87df1ad45a4800086b31ad459f8000817702dc3bb80b3817602cc21e40b7816e030c21e412d90ea4faa000c6b5138600041ac812d00c224341ad89f5141a281c4b483ef0cea34646ac467586b204b4000890d06b6018447087bd12aa32ac0118959103e21fc50689f5140e25a41f7885501061ad44e1802d1d72052c51284531d6e26143f285531d1a42b47ac8d3b23ee0f94876836d0cea31ac6368b111a522a5481a43ef804612ac6f28df10cba0cb479984f30b0104b6655802306b2154c42a80830d6a270c0968ebb27a23ae45cb8b9b1d5e3a348568f5904820f9489581d909da43443f9867518d631bc16b8ebd212a37ea096ccab0d6a008c1ac855310aa020c4e1812d0276061c5cd8e8d215a3d649e7824107ca0f8c8958ff327ba076486887f3247504b64868de50002238465586b500460d642a988550106270c3d18a4d16c63bc41a98b33129e03648018a89104621fc53e8b9917361f9474690ad1eb234ec5068841047e47ac7db91f707ca1b8455f81f304e20db47c191ef07de04b4206870f170932ae1ac80010d6a32ac5a188e10f7a4742655c0010d6a046448683470c4a3e6450684c90cba3ccc7f085e90a42377472d490d8d6a2d0c1acc0010d6a24347b1806119563e8c01694b506b20d6c65f43598046052c51280831386017c481845314aa348468f8e8716f63a541ac908312713e8e7b1800106861894a5a948b08ee3e5432c8b051b393e566b78ac3213d3d8e35a890d0002008c04189c3195613247b18b1d27a204e40f78b971736395c75790ad144a0d646b18b4c9ec71ad448680010046270c7b193d103de30c4a038e569f131a4c48e4f638046243435a80010106270c5ac8e83027a0c5c0c34cab80022832486c001121a01842558cab12e53c5679986158cba175c6b745078c2a186c84e8d6f1fc229d42834cab8d6a04646f28ded142237c4394916915ca1aea394cde50e523f82486c001121a25ce6f68df11bca522c491ce291c562b94723490d8d6a000408c80230106243406c81891862347c75f8ce117363d6485689c300be0d7c37084971d06240c984934f27ea48bc49c88bb1995243600086b50232008c04189c311da17a44918353083e04ec0c38c311a3e295450d890d1bca522c72a8e449247000444fc5e90d6a04647418de51bda522c5088df116021aea000c6b5166e45c419f91710d6a000401189c3113e4f445cd8c311d1a42b47ac8d1f12e6295244fd1710d6a0004011808313860d1c20f882f827a50240c340018d6a2cdc000466997520752000d17100020cfe3de835b0ead00068b88f630046020c35a89c30cd23794000835301b217248018b99173630c46d4904f1eb2347c21e8441258629541b58a1b105e4bdc3d18ef10eaa055459980590d8100063348f630d6a45c40118083083e04ec0c38b99173630c46d4904f1eb2347c00080d9067d000635a866913863d8c011808322e2107c09d81871862347c52a8a1b27ea2e6c85682df1eb23a346f280010dc61b849178f851ef209042998dcb0baa178489e8b2d1666227ca7589ca8003238c35a841f1386008c041813b030e30c468f8a5514424fd45cd90ad05be3a345cb82811732413c6f2883512a62ef448b8cab1f12000434a892307c60f941d7836d22c9248e0118dcb045e16a4181843d08820dac9db400180461ad44e180830276061c6188d1f14aa28847c4884b27ea2e6c7ac9309215a2e5c1408b99209e1b7c4918001000a3c52491cde512460f8c86891869247008c6e5822f0b520c0c49192c325013e2635a89c3010604ec0c38c311a3e4fd45cd90ad01da038478a86951b7e48ba78ac84b0d6a020c4e1813b030e2e6c7ac9309215a2e5c7a082810dbe1dcc78a914d03e608bc5b390d112c132ae011850903ea14eca0f8f1d15ef08dc13687ed837232a2334cf630d6a45c401180831386125c1a980d920062e645cd8ebf186236a474690ad1eb2347c7c493cf23d21b8c370868f1bca1d549ee930914aa2bdc3eb87ed0fe619a415e4af78ec21dac50e80d913862bdc7538ccb15a226345fa8c7712ea4b9257bcafd15ee509c665827319551d563d18ef1149a3dfc3aa87949f13008c7b19171092e0d4c06c86b5200630c468f8b9b215a2e646d4849f0106270c41a883f109637947bf8a5514363e247ca83e3072a032c564857d02e635bc02a86571f3e2a6c2984f95804614cc2a382350cae16a475394f905753e2624f80230a1214ec7cf83e30cae0e542be8d6e9eff1e8c7788a4d25ee253a7b1d4411ec53dde6ee8b2e9ec745c41a3802301061ad44e18497083e1a6c7b18f7701e217240c48b99173630c46d4904f215a)) (q (ReplayFast.packedGroup 6 0x3c4011807f00a215246188d1f17363a345cc904f1b5205340008575083e0d4c06c85c923ea44cc753843d258a11040998a55136a26a49898961129e2fbc41a8e93239253dc1bc850f24e904ce03f854917363d64746813914a6118409986e303b225d46558bef1d260de2099cef100fe20d441f884b129e334c4558f9280a31ad40a68113004601fc0788001094a379459e91ad01b217240c48b99172e2e6c6188da9209e3d047468d1f1d4e10f42208367166e15d40b6813b0622295413289b51a160fdc02880a700220d64749837917ce2fb460288b502650d6642586cd19961dd44eb81ea862304ec2e480d900fe06245cc904f087a10042208da91d4e2e6c7ac8b970502286c529928d1ec24c240b980b10622212c46386371e750c4650e8c3b1996301c4fc841706ee09c42c4944482db044c6f28001094a15d432e8a4d1de21d540b686c1166505562e88ef8829b28340a686b50226000459e835b195d053650686b501e2044c01183590002053459b8575195e05542f28f9f0c8a0d7c54d8c1311b6250c7008b33165e2bb422c41558226000435a80f1004601fc1ac8549029a2cdc2ba8a25172e3abc09c84b124e617fc790847506fa0e541fb414d822600040a68ef1195e51040aa8f9f0c8a2a6ca028b3282ab044c00084b124e63c841be8311148e044c000857501e20d6465787a30962008c18883ff25e24c4c642817102a90d665068113000212c435a917106b23e7c2fa8b370002044c2ad861b284212c401180f114162a6c8b0911d0c450d6635a81130002379459b927284f709c418082270575099e614917a829b3a0c35a41138d6a2d14133806101e2000435a83610b96052c3048a25070e52d46f6948b142228043de835911c253b4a2d8cbf02261a0c4fa896919da2674594894f106a3804563888108ae06940cf83fb06ce0e4c01b80110eb61bf43a0814d18be3174631904f1e82346c8fa877514aa1a5413d414d829618243a08a250c7e527c29b85911ab2345c68c904f1eb218dc0a64741880e4ecc3e845919d0a35247bd8ad90806113c1388c210b211a0e8cc8e3d15821e143f141138f7a16a42de811306a225544ac90f305d1172e1c385ca898f52b497342678d6a2d1435a80f1101204e43048b3f1e322d241b084cb0d06099c03f81871e4e2e5c61885370a863abc68f87d1098e289487b8f7b1d0a3562263c29d098d099e35a880906c2132c0788001167e2d24a458609027215e443a84c7144a099c5cb8eaf08ea0e5477544c791c2131c8c7468380022844a2d88e1291652d407885a90b7a27d44b48ced152e26744cd91991dd62ca42bc8da3158e253c2ce87510e820bac4548d730fc600243418c9c8ae72b447bd81bf0ae52026000838706c23c6440e88088b9752d46f6948b142238546f88c550fc62a649998b050b950d861c38a0c84cf03c409d8875000215e45bf818711c60d34031895324ba466a119c83504cd03c61b0800101e212f41a1826106c2000407884bd22e208ca1b0c0f106c119d654b899d166518de0368f8084671ef41a28a830c6e021c08140f180021ad44528b110cea008c1a38e55146603c48018c311a3e08cc4df8b371ab22d8a119cb110cea0d1c0008575241a08cc4708ae90c4a284497d838309b908ce33a8b11068e107c00085750046229435a8e55146603c48018c311a3e2e6c7468b99209e01fc11992c50c4a355c8988d5922663a1432c89b513522f244b08bef1c124bec41a8e011d26220414389e09c1338245ba4e558cea2c4400086b5169f046459b871b894a18842ba8d648ceb1ad45a286748db71a4436d46759622000435a870f167e23847cc94b52916284433a924928b646645608e3d16622c5454b893b0fc6165c22c871b11511c3e35a8b3f0e1d2c4635a8afb1402008c03f805f114a08cc59e8e83141a04f451280f1030e2e645cb8ebf186236a48278f4119c2347c66294e9269e2b4452a92c51d092bee49486b4914b000458888a515f617a47d74afb914a238c58880230672000435a86251f5e36647d985e1166e238c7cc895311ce380496c8afa91cf254c7de8e0110ce416c89f81ed00aa493a0f1c2e905da0a340f148a59622000435a91710bd24e34537438395363862026cf9906761584106863114ee22940268b4e866b0cd4106863125a24ed445c8f9b07060132294cf992405078e0f381e30fc614a4007469b86760ba41448f8b1ec508ce00085a904661a6c25e83431f1d1a6e11983618d6a28045a2869a84671ad41b080231f4608cc47389bf1caa046447093611f6650248014e55a882239e1b08233068e16a40008575250508ce35a8b4306c216a435a8b3d296a522c31284771caa239c58182329cab11dc72a4fa386c216a40008fa31f5f238c19c86251f323ebc32c4fb38f464aaa7d7cdb30c2f0ce430b828b14620ba4197805515f53e8e35a8b4306c216a4000857514dd0d861b08b109f430d0443a895296231ad45a28b108fdb0a343f64f83851a0ba27b1c33b05d2395c2b08b4e87d715e443a83ea9e5318b47d045158a2a111272bc33505d20bb414592148adb15842b684dc9cab2c0458a4cab943e288c4b040eb97e63cbc09a92ff075a03ac2378f2903110d862de93fe85eb116c21c400180020d8417a43ef940e37c21c1c1db08ed0bd635a800107de) (q (ReplayFast.packedGroup 6 0x101c3e884710c1a0e641e680f687a71ad495989e6878347a49e791491e9e332c14781f70e1a131a157c3870d6a014c765810700c2000410c9171296a522c0f782cf02962894011806b00ee0f4c1e08ca716f611c42038405014900fe02888bb070e1ad40298ecb020e0184000821922e252d4a4581ef059e052c4818023144a2954690803f17ca07dc86783030c1a0abc15890468783041c0308053000208648b894b5291607bc167814b12061ad451287770ef2008c1c3807700d6014445d805f136e0f041ed9005183e308c5688e8d17c607dc7fb44e1870e1ad40298ecb020e0184000821922e252d4a4581ef059e052c481802300a2289402f8ce719c23f0c5f28b7b1946346c98387790eee35641e08f1b23d245247a78c8d051e1c44386847107a247221e0c3870d6a26dc0298ecb020e0184000821922e252d4a4581ef059e052c512802300ee0f4c2388407080a2aca1c3c21922e207bca458107097a2c3c93942cf868611dc7ca841f1f1901468b894b5020e018410c8053005a17a44768050820f086401186b500a645c40f781071d960b3c1af838709923c521c3c21903de522c2ba8b0f0cb10b3e10c81ef291652d400084771f2a107c44a410780a608648b88e75027a1ad451281ef296a008c02f85e911da28341c38903020e132403e93d10cae2e5c5cd8ebf0a663d047468ce10eee090411f8939110a1fbc0fb82ce820f52d410c85e911da0e1c50681ef1422522c6f68e75000215d46b686bb162a27d459189691d5226746bc88a1113a00cc1fd8f370dde1bb40834033a14200cc01782ea870f0864028c47700a1086600082190f7228044388387296a0f02230c9111b3d107e6bc8ac110f9086600086b50432107c5a487b50eae0d7435a8b49000221c43da88e3129e245c48887e3167e52d220fc6b5000221dc59f94b516921ed41e0c8e123510cd62ac850d0a1e184210cc6b51692000435a87b510e20f04076414d84321372089c565066904260508e36814b36fc4f340538002044c0a687b510e2172c011841f16c237944b98f7f00a62dd4467940125ee2a644c08e3d1be23a2c75485a30cf244143298dcf0d664a2c163939080a705342e5800116c221c46f28f7f083e360401187b51a4e245c4888d9f0fc6014c0848461023e02945224461883e044c0a685cb00022d844388de51efe04ec6c080d9030a2e5c7a087b51a4e24446cf88f90eb61bf43b9868f220904266f28575094a247c8968df11ee9014e0a685cb00021ed469389111b3e2d844388de51efe127c2308109029a00043da8d27122e24443f18871148a014c88444618eb6277c6c3942313d9115e2ba88da883f172c000814d0f6a0d6c3a78d948777301c20b414d8d6a28040a684ab167a37943948ded2916195c8b48df11586537a0a6ca010046044c35a814d06be2cf439494b51bda28446f28df11a0650643f14267894a292c32e861b1fc1053650086b5167a227a099cd8713d9044e57d870f01e3000421040ed9f32253a028ca6f0c2e35ba000c6b5000203c4089802300a204cc0768267029a0eec25e835b1f610eee4df807f2812152219fcf4f152a152c12084ef157d0536089802304ce1ad44df813301e2018403f85491862347c52a86b50226008c030807f04ce21544df80f1026615245cd8f590dc21a3c89580ed00a22d8c1a98e8d23d62e5c1408b99209e036409c8ef10f46053450d8a230f3a1e5437e871902e200ec899833f102a1aa463a8c791852511c870433f94463c6c6148f4f229231d465586a90cd61df2133c05101da23840898001296a28440f7945b1c7a46643f18a9b1fc246e2076c6b516860144a45811303de00042ba8e7501da12f41dd40ed81e2240c09986b5144a052c089802300be0534000807f0a922e645cb8b9b1d7e30c482782811d5e3d047468ce11a3e3c6c227907b0ef224e4349869514aa099c203870d08e248641d680ed17e210ec21e84e91851099e35a89b5110a05340998113004607ac742898d191a3dec23d871109c2495a099c11300021294133833f0265099e000811300a2053401180f10d6a01fc19f836101b2400c5cc8b97173630c482782811d1a3d6468f841f0276115c4df885523d61b8452a802310aa129450d876b1e36099c61f82171ba2469a133c0230a6636cc8fb858304ce406222bc113067e01444b9441f8002044c19f8051029a12944fa8de5149a38d45728db3187e3be21b0c3531b310cfe35a811300a200045a187290aea085a028c6b5166e044c02886b5167a0cfa099c7bd06b60f1c081808702b206d2070cdbf13f101460a68113004603c435a807f00a204e42a48b99172e30c46d4904f1e82347c59b81331ab228944da89a904ca038406c85c923f22dc2070c14d0d6a03c4089802300fe01442a48b971d5e04e459b8133144a113c6188d1f1ab200042ba917117363a347a08b99209e0d4c471816d01c20c4432c85a91e3a4b1422085091d0a3dec2768e8e8623113c01185ff1e421f4423a84df1d0a3dec0fa850d047d03868b888e3022600048d683530d6a053402880f1004601fc2a48c311a3e04e459b81331ab228942ba8b971d5e0a0406e80ed01c20c4432c85e1227a3aa4565886722690c4601185ff0c861f4423a82e928fe52120b6c8350d9a2ef43bc4133a2e23bc43d181130d6a) (ReplayFast.packedGroup 6 0x38d45628e3f0f9a03b21e9c001162a2ccc5728ae116022a6ca05893b142613743ff83848783000404888e5067634fc14687cd1c024bb2161d01d04a73dd46fa41ef807240740008039059618b401f81031732413c07a881d1bea27bc6c6849301963be420085a119de10f42de809191ca0cec1744039967e00e40f78a3d00022d0459d903d0c6604b43dd8803012210ba0f7c00104b215e201cc001167e00fc2df80f502062e64827844106ce00e41fb83b316822cec6d38633147a00047cc842f13ba2ccc50b8c2712f23ac4700894d0585043e05b84168073000401f80f50b7e040c5cc904f08820d9c21e84011d7e318c6d485330c7e2d0459d85ff147a10bc7cc8da3251a124c7b085a513ba2ccc1f68b9d142e309c4bd8a7700720cec0dc94948207000403f9124807f00fc08185111b1a043c08c849d03de094a087c37d021d094e72583f70bb62d146d141ef820614446c6803f023212745a28a18821f0e041bf8b9d1be249c2081c03f0206000424e810f20f20e045208db307ee174424381ee821f188424e9223021e306c2498b9d0ba20dfc0f7cf9f1c95043e000849d0836107420c84490886111c0078a0f1b6617444bc83ff21261372081cb3f007f00fc76340f180023d9c7068e0f1b7900fe01f8c9280af03c40c0403f80024f6c6c68a571756127401f87cb02de12545a38a18807f00049ed8a57007e02348b380571afe09642b740f180022e645cd8ddf1d1a3f747898ab481b30cec1764057a7b6363424e862d04a6128c1bf83f70a462cca01fc49d007e18b49ed8a5721de36342238492807f0df487793da8003000407883c107de0f04011803f00ae154c35a89c101b2185c1e980f1000210840a58a2508c22dfc03e8b97173630c475790ad1a3e113c9fa886080af185c1e080f10b9600043da859103de0d6c05084bd0206043c0da8a0700ae474a2c8c3c1000203c43da81ef06b6028425e81b683df1ad406c861707a603c400083c10842052c0118a2508c200fc5bf8b9717363abc746844f0b222ae455d81ef0c1f018c80a8f3683df03c42e588e1140e27d44b483c100022d840f78ae30c1e3c84325864902ca0ffa307c5cb15c603c44888e2913322cba2c8c3d30d6a036423080f100020f04210940916fd0366078800101b20f041f7c35b16c107be07888e1000237aa08fcaa7289503661e98461007e1ad42c88b7f1862347c08f89c101b22952099cde50c35036608f8617007e1ad44e083d308c216445bf8b9b215a0f04011855300fa0f941b693011862347c9fa80d914fa04ec79e8b97050203c42e588e11bca00043da8a1b14422a9c7148c571b42253c47c90190a26461c30781f304e20c0a08fc5cb07de16441e084a50c2e172c6f283d308c203c47148133023e07bc30dd123210107be00080f10f6a172c4708da1129e367c6c68db0826703c41e080010b9623846f28e291b3e0f4c3da81ef02661d6a30bc5cb14190f5603580771b7d0f4e2e583d307aa03c447080010f6a253c6d0871528ce1e522e5c6b5166e00fa2d1c1bd057516460788001078210822a5c43d08820ddc1f344ef84de13846238b7c89c309c4137926e898f16b42dc8c2888c30f04078800106a62d821e9c0f11de10f0635a8b45007d0e1e70a8df116662cc45768af112d22a9426e431d9eca1dda167c4a51f610abe77e828484330ccc164833083df277c3ad41c98766363436140f7863a098a078c6b5168600fa030d3071e9d014e24e944c80a3289409e8778807f000435a80530432008c01f87b501e236043ab835b0272036402880e512122e645cb8c31209e3abc68f806101ee0724a5a88e12336349a0e4c44f0b92356485e92c5258626ac8d593fb054d03de506803f043200043da875706b6018435a805300463604078813900a224245cb8f41173236a403e80e501b221c407b89cd03921a3c9bd87751bee22244eb870d11f2241c797894f1c1e0bec45582bc8393000401f88710f6a1bc467b867912d22a5c99740f78d6a00fc10c80010f6a1d5c1ad8d8100a6008c078805101ca018409c8909172e3abc5cc8da91d7e036407b89b71356279c147891d181a34d40838907116a2a3c2da81c91866171c7a74107827224245cd8e8d172e3abc140807d01b237dc7dd930701ae11c41cc91ab1ee620448f440f782720c5c4844061807e000443887b51de2253c3fa8b7520721aac9574051800200fc3da875710e208642ba8ea926262a5c69384611b6100fe083806100a6000410c9171296a522c0f782cf0296240c01180511bda1ad451287b900be03dc2998d6f158e2b0c2c194df055e4d3c49c89f512d237a44c2803f00c61a1c1e080b12396329a157cce719c23f0c65187790d1e415437c40f7870e3b2c083806100a6000410c9171296a522c0f782cf0296240c01180511bda1ad4512805f13ea25a44f489851af222042708939007e0abc1e08c9f194e413c7e18be516f603dc8f493cf260e1e321e0c0510432008c02f810700c200048b894b5291607bc16789030d6a138449c88bb070e014c0a58a250ef21ddc1e98c1f18463a345f1930707810f4e083806100a6000410c9171296a522c0f782cf0296240c35a8a250eee1de4028802300be138449c88bb070e3b2c22783c117762ee4827828101ee279c1e98ccb000600140fb926081ef))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2434987db0dfe1dd209ac00101e6400c6188d1f17363d645cc8ddf209e01fc7cc81351e9e452432989b51352294c6c8867f107619e42b786b28cff04f430d4135800201fc079900317363a341de8c311a3e2e5c7a08b991b523e6426f81bd28b619fc15d82c5048208dc2178a5504da221c4558835107e07c47eb86cd06663b3407681350ef21e0a34dc5cf09fa036401c86230b821a6c1d1c00101e6188c2dc85ad1f32400c5cd8e8d0c7a01fc2e085bd074620ec359856f190206e492d82408d673e64924874681d7000407990031862347c5cd8f591d1a2e646ef85b90b5a18f403f94251ef63d3c32989a914a63a1407589d70e721cec36992ea8747000407990031862347c5cd8e8d172e3abc5cc8ddf00fe289409e8d5908ea26d44d4861b1e9e518c1d182b715691a6e0008579068221d44c590fb1c7d188e00080f3167e3e643118579068221d409684251156083c1904623800203cc8018ebf18c618fc29b85430a6630c468f8b9b1eb22e646ef904f00fe3e6459f8623107619e452a8a1b0d0644cc33f85ed20ea2b8c7008eb08cff3e64a2d92490cfd1a0e29b85431616194c8a446799b223ac4335ca090539194e0008a5519563fc433288b3118a4d6c3714623800203cc8018c311a3e2e6c7ac8b971e823abc5cc8ddf1b5201fc512813d0c26356423a89b51352186c5b48f4f075a160c2c6869512760b04a548775106a1cb47e6461b80022e5c7a08b991bbe258438094fd0e721cec3ba8815207d173e27e80d90adb0cec59f8d3f11ca0f0497d85198bde3894924838289fb2d1406c42c3851615b206cc0390586036427e82db0f5e103c69f85190bfe27ec58f45199406040c75f8c631732377c82785bd293e18fc29985370a323804440800101ea37d44c29131087a44cc2038f4f1ef624746478713294514663d78eb1161a253a27ec00101b20b0c01c84fd01e640bc5cc8b9b1b523a3428c85ff0c0a180476385bd0c3614cc2e785788c3705dc2d0c5a11c01173e000807f01e60ef45a58d5b1ac230a40de82bb058a0904443935a8a3300e427e80d90586173c28c4617922639b487d87e28b9f0004079902f1d7e318c2de863f0a6640045388a7514e6459c75a92491ffe2cca27ec0d9058600e419d88e51a7e185c04885ef1c4a158c2e78875128213f42ff88e689fb03641618617012238942b185cf10ea35f42d48039027a13f4793461785160a346d18e010b9d13f601c82c301b234fc472833b0a66173c7008941051a416c04884fd2492239a2e7c8e50676254c1c6d3151d61036600082c301b20b6c3d78a0308fa16f42e584a30bfe3e747518e2916660e346fa45cb868219ea251c1030aa23a4223ec33b11ca255206cc001058600e428c80f501b216f48178b991b523e6423e85ff0c0a180425183410b26254c6b385a1a0ce38a22c9c341115638fc160826d17f9128e2a884a288fb000407a902f1d7e318c5cd8f59172e3abc5cc904f0b7a04f431f8545157a2aec29c847d00d201d42c8d2bd087911f60008ff30dc61b8433286670cc61a4434a8f67257a077c3c48a27170a09dc05e40d98002146407a8039027a0b0c19d88e51f32254c41a859300fe040c2a8859117322e5c5cd85ff0c0a18048278f411d1a3d6411f824103e206e453b833101b20a242d48175007616845d882090d22206423e86dd0ee6199c3818b668b4330a40e084ed2496001a2c9c8e50d360134712459180fe040c2a88b9b1e4e3a342e7451985863b1a251c00117363a345cb8f41173236a4079813d00fe21548f583bd047e3d3c6148bb108fa1f6c10486ff11661a54958877288fb000442a8b9b1eb23fcc5cb8f41261220644dc94fd12c111268d287e10fbe234443f89528587000401c814f004e1ebc5018d3f01ea16fc4649131058644945cc8da9209e377c16092c50e76223c920440f90ea41da161c07f1afa41da0efc47308ea103c67e40bd800219943318e5e807f08340e781de807300fc01c804112522d3c020c0010c42129407a8029029e0b0c000909b094a09841a388bf004600a442a86211b66010449c88f9147a2b945984041800214cc1a388bf004600a442a807f19ba339c6708ddf07e23f0c7b58181047e47dc020800110aa3fa405e414f84b2000205ec0010e7602f46638b95029e3fcc8ab44438c663e646f8841c83df37346398bb51a4608242678519206900e601c84a903de2cfc22441ef800200fc01c84a901ea01fc0818b3f17322e6c618904f1d1a347c5a28b490c663e641f7841d143611f45268a431be229543e690cb1c3a394469f88351c0225245448a9b162e16f4220897d1d260fec2c98c8504da1c944544039807207bc2218449968a2d243198448812f025c25144878ba25282230c87515a51126000834110ea39444c587cd1c7e05bc91a444383de00e401f881d089215b451e844288930b2c316834104a6295c33d44438002460c165862d01ea37d44f78d8d0926032c65e84f50b2a3e2c04883f90b7a10861b38b5a83df000401c803f03de2d145a486331f320fbc20e8a1b149a290c6f887cd219638747288d3f12922a2458b85bd0002040c6188d1f168a380441a8a5517363a345cc904f00fe03d4220836707ee0ffc2e88c850e4a3a4c8728592883b38a47008fa487df00047cc86330ade368ca2d8e2d1c7a) (ReplayFast.packedGroup 6 0x2a9666b8000952b2d5400047238e46000242fc85f000102e605c80009507322c000470b8e160002460c8c1000129165ab800089e313c40004a199f9a00024bbc9770001285e6018000942b3414000498b9316000243cc87900010b5616a80009427462c000485190a20002508cf35000119de33b8000941f476400044338866000206ac0d5000128368578000915f22bc0004a0b9b760002503d09700012806866800093eb42a4000412182420002478c8f1000114be2978000824b049400049ed964a00024f4ca150001277ea4e8000938f53fc00049b9a95200024c0d3a9000125cea518000929349ec0004943a9fa00024a0d0630001247e8b98000923352ec0004913a43a000234ec69d000123d6a68800091db3aac00048e79a020002471d3ef000123869ec800091b733cc00048cf9fe20002466d3f7000123266668000918f411400048c5a48a0002461d069000122fe62c8000917b451400048bba236000245bd121000122d689280009167436c00048b19f4e0002456d155000122968cf8000913f42fc000489da2ae0002448d0d30001221e861800090fb2ad4000485da3b60002393c7270001049e0938000854b0a9400046c58d8a00023e9c7d300011f363e680008f971f2c00047cf8f9e0002429c8f5000121167ee80009013283c00047f5942600023f7ca170001048e09180008f7b3fb400047bb9ece00023dccfe300011ed67e780008e5f1cbc00040f381e6000207ac0f500011cb639680008e631cc400047338e6600023d1c8c500011e7646180008cc7198c000478d916e000237fc6ff00011e1645980008efb22c4000475b915a0002074c0e90001039e07380008e0f1c1c00047038e060002071c0e30001199633280008e131c2400047018e02000207dc0fb000103e607c80008ce319c400040ef81de0002333c667000119be337800081fb03f40004757917a000239fc8bf00011cd639a80008e6f1cdc00047398e72000239dc8c900011a366c28000891f1cec000443f9c1a0002174c68d00010b6600081251d8d0b0e6c693da809b0cec4728f9912a601341618d671c4a093c9244155895228f431982cb085e488c5728ae1020a055426e42c391ca0cec161895310ba0b6444842c391ca0cec48c916720860b640ed85d30586123a12cc00103062e5c5cd8f411eb2428c3b9419b8002317c62e8ddf170a3d04a51840d131a1dd201cc0010072036401182e9033610fc07988bf04b22d0c59e90030aea18945cc8b971d7e30c46d4904f1bbe3d046708d1f127223e432191330e761cfc44486630e321c9452a89a90eae2c7c9488e1d2196203c54d90c910f62c543ff8ae5070a13723abc001027a53a47ee4755888210f47498379080e50f2392c00114a642bc40a8eaa8e3316a47f08441058a14243db46438962179c939425981b200a400080d9097e0ba412c862520621f2c751892d16622b946d98b090cad10fe19c830d16862cf42ba86250a090ba600080d9004600e41a38a3301ea1c6417490031862347c3928575087e2c743128659114629541a38fe10c8647b221fc00101b20d1c51980f5004600e417490031732377c8278da91192172421f475186f22fa45e34725804626fc3928a5485d31c6406c83470ea22cdc47285e905d23df4537475180021c6406c85751a7e1f343a7471981b21c64186474f9a7e0d1c3128a6f119a3c742f08e0115361e2c146878319a91ca61a389531f7a38043218f828e4b18944514719800203cc06c8347004601fc01c84bf04c228cc46485c9224a2e646d4904f1bbe10fe9bc82c5058211047f8873b037a0de4447843f17cd0c3625f885281b303645a4830c8e2304f4309469b80fe108c120430d81b200e41868b411d8e16f4000869b1d7e33846318b9b1d1a2e5c7578b99209e36a45a08b471d8e22fc07982c50e2214cc31d87191cda4cf43f187250a1a1ca409e847514363ffca70472996822112392c4e52266156238cc00101e622fc16284e50582108c49c853711161c564e9843c8e23000407988bf1b520b04136863f0bfe1aec2bc8e6d267a11dc3f18ae31ffe2cba35dc001117e01fc2118365047e4b0449c469b80022d045a380f31e6a40bc2bc88448b9f0e048158e1c861b000406c80390b9e16a434d8b410c7a3b1c07a85b70d7601fc211870f02062e645cb8b9b1d7e377c7468f5919c2090411f81fd03f20c3449c830f0cce3de47208ba31752222444582d725fe10145c1430f8e7e0002186c001037222ac45682ed05d63904186830f1bea1b7433a8a35152e1a3c4d2470f800201fc2d585b71f223af46148b9b17462ec47468f59008d1aee2bc86ba808f108c120823f0e1a3de410480470db91c36120823f1ef2206c36e46ed800216ac2db8f9118523dec95e8b9717e24bfc7578dc48b9f03642e785ff168e2d046fa8a35152e2cb45728b0124a5173e06c85cf0d3615e45a086bb82264cf471290291cad1a6e5a380d88b9f000406c803900fe2d1c5a08ec701ea44945cc8b9b1d7e413c7ac8c630c7e527c8a38537084613f60008f7b17d6110421e840709fa1b8c428866506f113f6000897114f2271c33389890db9036601c80d909fa173c34d8639026b000407981350af20d0443a812d11560c8410786b5967e38fa09ac6010c0a17fc59f863b02691ace000807f027a)) (q (ReplayFast.packedGroup 6 0x42ac76380f30b7a4b7c15343159f323a8c18b8ad9062a12fa377c11507d2153c09980f30c122d14377902f1d7e318c804863e8de7136431a46ef9bfa3a8c778831706ba21cc6db87dd0fc21aac8c687950d1a034c4b28f8702e21bcc328c00905d10c5e6fe831687d304cc08a82951bfa19447cc91d115f60fa2328c11502660a541704421837e21341204317a122216479c4295804601f407989c101ca0c5c0c44133822a03cc099854f052a37f43288ec70b7a10842e58b7f17323afc6d4904f1bbe318c31f86070c061bbc039806712821e8c220836924fe4ad24a0c2c126e627d493e84e1086d1bbe5bf8b9b215a2e5c7a08b991bbe413c6d4813b10e637f407986ef11561e8c4a788f912824c041f183e51e7a3dec93f836d057634bc1d08049123a37dc4e78772928303cc4d789bb16b642f433b83cd22924f2c63789098e022462377d37313ea1bbc98083e307ca3dec1b6942f24f91bbe4d789bb07ce10f2210c133052a3b1c2de81150a9e28f4079807d03123afc631863f0bfe108409981150a9e0a5432880f300fa06245cd8e8d1bfa3b1c51e813b10820d740798189173236a42de8f270bfe181c71491df1b424c62328ca3d1bfa3bc432893e30dd616f42ff863f18c63afc3778873129e36dc46886ab13de1a32377c909025612fa14acb4502670454079802304c237942a9807d138204640c48a7d173630c41ca8e8d215a347c42083e50dd60a543c287a3199621942f393fd0dde2534875802301e601f40c48c311a3e332c432849f1732377c08c8de52102032c09982c7007601644a086f68ddf098401180f300fa06246188d1f1bca1bac66588650ddd2506288866114aa261439c8a1d0e060dc2432c36d13f2295214ac0f3022a008c130807d023206245cc8da91bbe2e6c7468c311a3e27042a990ad07ca3794375829514fa179c9fe826102323794375802301e601f40c48c311a3e2e646ef83950dde2534875849f1bca03cc84080cb02660b1c02c86f70cc20c3a377c49f045a37943758261023238a484080cb0266368416380590df10a562a9884113822e341b6848f061e29544fc8703052a21348e446eb949a2b62328ca3f02de0b6c25f42619bfa0b842568621068e3ccc589936b12b104561308b470229183e3d580251bea27ec3568940822b183c130811501e637f49fc85bd014617fc304906708433e646fe8df5085e38a459989631eae3f02051c64b205e3afc631813d1bfa4fe431f85330aa2028c95b8df508424a6a325cdfd1d463bc40128df513de27ec35689410f2a1a3438f8f36897f37f49f38df484c3183c08a82e1097e09841a3864b027a40c43128a570046017c39f84bf01e63b1c0c28b991d7e36a48278ddf19c244cc18789390e3223e432b8f2d1661192e25f90248c1f04543078b470c8b12a46fe8bc48c1f045425482e10c42098451e817b04a637d46d985671b1a2b9477f8ef4890f28fc9f941158c96183c3d187851156121c5a28023168603cc08a8a25205e2e645cb8b9b186236a48278f411d1a347c6ac89a713662ae455d867f17de2f343228347146600ac15d81bd13c119166ef8da9027a03cc322807100ca2d9c1378703170a1dd46a984131ee519168f58241047e21040dd81f303ea15cc5058c6d123104563d48b111de204544aa894f0272179c32886450c9e36845ad8ad915c60d9c523902b165d192e30788ab090e2d145a180f30b520adc1588115205e30c468f8b9b1d1a2e5c7a08b99027a28945a280231ab2269c4d98ab9157619fc120823b00e201945b38703170a1ddc3ba841310323dca08ac7a91de225544a78da110ca2b8c78b811512f240e45428ad90dd6159c325871f1fc9183e2438b45168603cc30785a90bce2c4c7f0861f0ab61d341a38b111f3247444a9813d1b421bbc5ad8ae306ce4b1c597474d8bce03cc87f8def173236a48278ddf0e320c3a307c487168a2d0c079860f068e2c443128f991f1e40bc32c8b991b66156c1f98ddf15ca0c3c2178b2f0cc2266455588592779183e2438b45004603cc09c90ff17322e5c5cd8c311bbe3abc7468d1f061e123c33086fd0c1e356437f87010e06269c4d98ab9157637343a68241047e06eca28460f968a008c5a187a90dd6286c81c8a55134e2ae455d8ae900c6183c8f58241047e134c30581bb03e6077a574c6fb239e368471f8ae3169d1bae77887a915b21e54790861f0d561ab435785671c7e36dc1e289550dd6192c1fe4487968a2d0c079817b02321294167852502762c944558ae90b523f84327848716b52ba66f284a502f6195c5748db31be22b945a7c9791e2d2c965a2817b02322d0c2928b7f1862347c5cd8e8d1732377c8278da91bca129401180f3171a0c3c24789f50e321c0c32b8ae90a66286c6f88a5512d6269c55c8c7307ce47245f3807104b51cf639e8da0964717b4a0a4ad99de21ea47ce8e2915b12c461a387a905b64aac584c95715f723446d04aed92f22a1443288070df514962528de51de2293471a8f9d15d22b942928ef895d3379462d82171b662b94193896712c61fd20bdc5e718b6379410b8db315ca28246f8817b064d2b666d0868d0d5636da152cc8505492afe2548117020a2e741d98e231da60e041fb856f1e52368a000cd250001005e00b8000956b3c0c0004ab3a92a0002382c7050001) (ReplayFast.packedGroup 6 0x5ca5abc62514de0ce42af8d6f12564ca25aac5f110e22394722822d169f24345e54ad995b22ae49c18a7508ee4924293841f1d512b662b1856f1b4649244958ad8962715d432190b51571259e24f91189013124c725928d05260f0c1c58967101129fe07980f50046179424f8de500fa29fa355c8711de21ea44a794bf11a61aac54c8e890696449a588c03505d12bee8338ced1be92bb643b8ede95d3432c29746c38ae22b4a328c6510d852b666b6939895734e0c542d40b159527f62258a8a89172b9424549ef86be0b3a4e0c87111ca0d344ddc953233629cc2ee8ed0936721c41a08f990c661094309ca991c7a31c4599410780fa06245cb8f41144a04f416a8eaf173236a40838907199626e413882fb04de105430947c99bca179c24f84970f9245a449f8e3f15ca2a64717478f93ea2e34247830f13ce0a3c64b87030fce31bc1f3878f0ce51f266f285e7093e1f248b449af90e23bc43d4894f1b6e23443558a99281a40e44d18ae10d1904c609887030ee5269e5ce8490933337f469f48e98b7e1102281cdf30a0623a242bcef1121e52fc4a747eb8fce215a241cf9925f61a84a5f856b1ade42341458483065d16ce6b48de5004616a42d98dcb1ef607d49e782370fd60754001836b082e10ea4b7ccb3180d24661a0917891c7326c32248a9814600a2426cdfd192520be25491828fbb16a42e484b124e50c5e18b8b988f2f26244b7947082ff0b040bf82c48a07201c28140a38146053e59d818d029d1a9e00182cd0ce501c64af8a1d02761c042478c9b19220fc45ec8f411eda060416a86f91aa601c43538c75000e30e4166c26f1371006e00f82cd00351e3e010843a807f041401f46f9943a1c043ba46eb94160e843dd450b912e226c285464b868e28ca285c79b06561e5c3c7850a8c3b187462f464593fa0c3a30dd04f077611046b4867712ea3cc21ddd04f1bbe35a421e873909aa02dc38083ba8ba71f741744447952a45221dbc70123550a464e3848f0e060a1202ac055184d09866fe84b51b5905fe0de8d2e822b21cc1a6915126dd014e9ed8d8d1dde28f47fe90ef088e014a051c11504c2174c0bf8b471bfa0edc09c86091d8e03d481884c50c96028c8178b99172e2e6c6ef82811e823a3447285a91bfa11fc76385ab0b6e192c9b78551076e27ec30d80631e6e2104322891115c60a4478b88a91b1e03341754645a6de36843f1894f0fca23e49d783b9115a07d42c3848e8c3737f4472847f20ce27ec1db84bf12222b8c7148f171aea1bcc57644bfa6de36843f1894f0df21f9447c868f275e0ee43b981f7115911fe42c9140876f23946fe936c82ff174c1308115168e19144728dfd0a9e4dbc9b68ec700fa0edc07a817f17322e5c5cd8ebf1bbe0a0474690ad18c6210430d863f293e11fc25f894f106a3684120823f279e220472081f30dd61c0c39c44bf8b5623e48cd8309060e1f940f981f50dd6452413e8cca88ff37f451e8a5f15b23bc423f84be8c37174c1308b470c8a153c08a8dfd11ca4dbc03e8ec701ea4db41db817f173642b443c8e8d10822e646ef904f147a17fc31c86070c3638a46d0894f23361f946fa8677088210f44c2836916e61eec63589188f572fd41d7457f884601f412042538afe094a39ec423047d094e25482528ddf1d6c37f87348dd7153c2db85ab1ef649f45f983e507ba26bc1d7461b8bfe1baa2e9cb4504c10fa623b938e81ef459c2e981db01ed0ede095813b281e3bc43d4918d0f36253c356873c84c3098430d802300fa154c08a85e90dde1eac02f82e1067218941db8f3301ea1e9452c938117322e5c5cd8ebf03e2377c7a08e8d215a33849688241215606e441788ab0eb624cc3c688e3174e048c00883e9027a250c42688799376414a426cdcd12c231bc665891903f61c0c5b343e9925a296c1f4482f8f560b8419c862503e24b442f48f3314b20edc07a8a6f0046017c49c88f9103228c45998b310a462b8426e83e909be23ec720830e8f5723941a98dfd23111bbe5a1861b13820984011807d022a20bca32461b822a1bbc5a1861a8ddf098408a85e928ca239431082e10619188609e83530046289465780f5030a2e645cd8c31209e3a3468f8a55134e26cc55d8ab90cfe2fbc3108241047e06e40f882ed174e230c091801104b610145b381f30c4a3e6410c462197de03d4032807116ce121e202825a838b113c5b48241047e07cc0fa83ad1e9e11c40e281c1080a311a130c11504c22d0c2f482e1095a188483842618046121c03e8553022a17a4a3288e506a609844e081191dba2e645cd8c311bbe3a348568d1f10820f946f293fd01ea48cc1b6886514aa31bc50d8a21123238a43dd8da10fca466c4a94487822a121c30dc2e12135121e08a813396860d8208ac133168e045218bcddf061d0456099873f022a03cc011805f0aa601f45a1831705c218949c0818917322e6c75f8ddf1d1a42b46708421048242ac49c81bb1032121c7518eb512d621e2243c8f916622b8457183e911222eaa1f4c7ab27be1a3218bc0f3022a04cc39f8023168612b403e855300be4e040c48b9917363afc6ef8e8d215a338421089391032121c6fa8ec7130a224218ac0f3205e04f42dc85ad1e9e186a099c0f3022a04cc1f486ef168a37f418a902f1732413c75f8c630b9601f42a78b9b215a))) (q (q (ReplayFast.packedGroup 6 0xe2e7f08d9d0abe2a6c9ca919a842b2b946b7905082ff3c5c53a8a731e42466c58a405d81e6003c051805d02fe24a408c89b30c663e6443883b50a9a01f40c48b991d7e413c631838b099a16f421e90bd0c7e10042c484450a1208546f88c71219639141f6c4f30af5085610a8b32871708b42258b3282ff0174079800f014605fc5a48871135e2dfc5cc8ebf1862413c6ef8c631a3e0ed41c5835d15da39142d483ed099a10f496190bd0cee10041f990cb1be211845d7886f2335118643890cb1be22bb459884611c290fce2d4853316ba3a7431f8baf0b06181ca258a1b1e9e31b452a8909051d0fb62ed8c4e876b2d244388c2f11a238fc54c8e2d1c8e3aca1c5c05d0146003c0bf8b49135e2dfc6188d1f1d7e318c5cb8f4105022e64827813b10e203cc4a98bbd23362e8426685bd217a110421e92c30cee1004143863f203214cc576886f219637c45d742878c06512c5538050848b466c5d08a7310e239142978b19281905fe02e80f3001e028c011807d03122e645cd8ebf1b523a34670817f0e7e017c1af89391f52125c47e8901037e2e3464b87da82ff379443880bb048a05fc71f893f0c250916327911282ff21c43e48e4518e22b944868d6f15d102ee6f281070cb202ec6b788dd1c7e2b9454c9198820f3f842af9112817737947fa8e4480bb003c02e8b49125227bc011405d8146003c43889af1bc624ec2c18ae50c5238f47158e3f1d663ac47098a970a6615e42d485db0b2e165405d8f99088601744bd86f701360fb41f989a6817703cc09d8b7f06ba2d6c5cc8b971d7e30c45de8da9209e377c1408f4118c6347c21e863f0c0e01445108a1d00e209bc38182bb0f6e1ce2038c43d082e0f9c2a58c0706ea4a72028c13b20f61de405d8a550e0226244b883e680370b143db830e801f028c59f8b3d10e201c4007946506a629ec894801b09921794028862525f629bc46f94bf0ad62a648468e3d13c611647598963150d014659f800f01462cf41a9912900e221c453d801b09925194512813d00464f445cc8b971862377c7578f411a3e295402880e301de029483d877511f22ef434794bf1c0e2bd410d804f11561bdc3308734814b26dc5128701051e30946068471048e035a028c0a3167e2cf4438800f06a629ec00d807128ca289401193d11862347c52a89b7135604f45cb8f4105aa0a0433f8bcd00a222ac3ce8bbd20f61c0c3dd81f706060ed4184405181462cfc59e8871001e0d4c53d801b00e25194512802327a230c468f8a55136e26ac09e8b971e820b545cd8e8d1732377c03e848f061e1c044f38c6f014a52fc3f18bbd0fca01443398ccb1022007ca5940a5901e2a643dd8ea90fe61f9c2998240803715d4754913d09b2272a007c071167e008c079873b001e172400d80e50f4a42245cc8c311b52413c6ef8d1f058a4b14961830f14aa06fc6eb89e6803701c40518b3d10e22cfc2ba94cb1d52298454d8a9700363e64312834725f63e5c32c8edb09fe214c54384dd15e2259422c842e8037003c2e48b3f00461cec0798071027243fc6f78b5b173236a48278ddf1cfe0b149bc8ea7258a0c3c57f81bf12ea3502007cb3f00461cec079807101462cf4438845700fa03940c48b99172e30c46d48ddf1d5e347c247830f14aa26ac4db800f1f320d1c7cb813d0e021bfc381867f13ce2f34637801b0ce630944dc8247050d003e0518b3d10e22cfc22b807100460394079807d031230c468f8a55136e26ac39d8b991bbe123c00787010cfe279c6068106801f2cfc038802301ca03cc03e81891862347c52a89b70e762e646ef830f0cc2123c37e8b9701462cf44388ef10f52373c378928b0dca1a3c007937b002205fc4eb80c3014905fe39d80f300fa06245cc8da90b6a04e45cb8eaf1e5e11c4306817f0b8e509c8d587091b7d01c60518b3d10e22cfc6f2807106a644642418b3f167a01c4051911910e2091478e864d220509161228b3d167e01c4a32802306c201f476e8b9b1d1a2e646ef835301ea37946e5849911560c3c1c584a58fe61f9c120449981462cfc6f28b3d00e20d4c32c8d6f0b060d846e5824528ca008c03e8edd17363a345cb8281173204ec07a887112a62ef448b919b0fca0e2c57e861b03ea2bdca0f438b81462cfc6f28b3d00e20d4c32c8d6f0b060d846e5824528ca008c03e8edd1862347c5cd90ad1d1a2e646ef904f027603d4247830f13ea1c0c868838b14aa3cf46eb89f8871726ac147891d07ce30345d685b3087901c612280f5167e008c39d85c9071601c43d29089173236a48278ddf058a0b0421e92c3061e27d40df858d017e105c3c9867280e30e2c12285c9167e008c39d80f501462cf443885750e361294a658ea91aa22dfc09d807114c22a641ca8b991736140c6d4904f1cfe018c9bc82c505823a9c21e8aff037e13bc270869f1a950e2e12285c9167e008c39d80f51bca028c59e88711de21ea471a8f97129e22641a388531006532c3d28b991b52413c6ef85b51d4e10f424c848e848b2cfc0518b3d10e209144989432848b028c59f8b3d12ce03cc39d887108ae008c03e81891732377c24786fd048a125c1a3849f1bca195c2af856b1ade10640908e4b052620241c58df0848b21c422b849f1bca293477887a90f2a2ccc67d86ad15360f0c7cf857d22d104860908245018e) (ReplayFast.packedGroup 6 0x52fc896894f100e466a01ac0a3001e00940108b411332023c09d8dfd022a14cc01a80f50b7e06145cc8b9b1d7e413c7468c63087a18fc2c486091b26181c52f84a900fa0eec252861a811f3a8c35540358a66028c007802500422d044cc8dfd022a32c442682611bf204ec9e88609172e3c9c1408f410b5e37f46d6884d1962266443893db13fe296454b8aa31d6652fc27c894f150e244404684be804b028c00780f30e7600d40108b411bfa023c7548a99152e026c068835d004a44b45bf8661062d00966fe8eb11d522a5c9ed8a9b004a3a8c7788b9f12f21fbc4a789dd0e423b6c59881670de644d2068cea9152e2a647588dfd1f3203b476d8853112e0344896897f0ca2221a068c0251d4620e43cd409b9c0a255c76d919a811f00845a085c10a66028c01a800f1bfa023c48c809b1d3a160c2bc873b01e603445cc8ebf1b52413c6ef8c63058a19dc6b4830f0c7e1fcc303927e81a300845a085c10a6600d40078dfd011e246404d80f3116a06145bf80630256503c0128ef10df61c844bd87ee8137003c658884d16fe1824748408f8e7600845a085c10a66023c079809b17323afc6d4904f1bbe318c90282c50582110421e848f061e18fc0de81bf12ea02fc2c689d7111e19cc6358c6d180a3b3ca25802b082d026e39d802116821704299808f001e37f401a80f301461e9445a81851b4615bc031906b0df612a409e90ff1d46492421789dd12f614b2047c00f01e632c44268df904c2055c09e8f2717322e6c68986010c1218146d490ad058a06f40df84d51d7a2f1c635919d00bf377c54187030e6d00d605181ab10e10086454800f8146003c01080350bd217c47128b491536017c570808e80bf008400780350bd2028c5a488711c4a2a6ca0688e50be2017c539919b1cb63aa202fcacf1e16276c3fa40358042003c05180351692008c02f809b01ea034410a81e9115640a454c940d14c6268c6f8902f1d7e338449c88f91206189459741e99e2e25e43fa8a7514e6276c7908d0326661f8a068cd7915c6236478b89790fea29d44ed8f211a05026e051800f004200d45a4802300be2c4c03e809b042a282406888ab20522a644d18577030e2e6c75f8e8d19c224e447c89031c921a82068c09b0146003c0108035169208545048f170a2229cc54b8a63148e266c3e788868137028c0078021006a2d24011886b1af22b8c46c8f170a2229d45638f211a06195c20f8a471336114445087cf05d628dc0f6403590e2239401a805d15ca2b8c57089cb011e2a6c54c8a97158613743f1896909ee19f4406408f90e250343fa405d91ca3c5c5388a730fea466c4ed8527165500d64388a09006a2b945718ae112d2272c54b93931d661f8c53a86b109ba148464e403593822d5447283f310e2019478b810714ea29cc288919b152e2cac754899b133a396c2bd86350b3a00d4175810508a2115404783f8806b07b404d80350ded008600780a301e601740108b4910e226bc09e8a25205e2e5c75f8c311d5e318c68f80d10b520c542658b5b1ab207a41c28ae515c62c147188eb2870b18247cc85ff165e10bc109ca9704250c562d489af10e217b45918a9b06263e64318878b165e440c4f18ce508b214843588c9c8627182431f85331d51034602e80f30042028c0078b49135e40bc6188d1f1d7e318c5cb8eaf1732413c512813d10e2034426585bd1ab22d6c9a081e906262b9449d89ab054d0c4e2ff8e3b04ab38fc03241e988ea18fc1ca83cd0a6635420a6cb031d65034601080a3001e2d240688e3f153221c48fd40d1814600845a48871001e28240688f99020e2b945718ae112d22a5c9c98eb30fc629d4358814d1c0d041e78b935300c90346051800f141201740798021169226bc8178c311a3e3afc6318b971d5e289409e88710c12034478b8a730a22466c6ac8985152e254c754835d0a6615e431f934d136e0c52068c0a300422d24438800f15c23b7c4b4835d152e254c9c9919a80cb3c5c58a8a732335008600780a30042019444a80d10046028c00783f300be1cfc02e80f30a6615d403e87a517322e6c75f904f1bbe3a348568ce1091e0c3c2bf823f0f0e24e486881bf0376206427888c081a3019431280a3001e008410a802307e6017c39f80f308ae01f40c48ebf19c224e447c825480cb028c007805d07e60084032802300be1cfc07990ff06be3afc670893901a2041c30c8f211ade29d432f84c92995041e0518f330cb213242ba40d187e6085450489fc80cb028c00781070043028c00783f3004601744358d7915c6120c23088f11136112c010862506262cbc5988a97158a195c4ed92f312d201942d384dd070a07a404d8de680cb008c214800d01a2309c96b40218146003c6bc848308c20fcc43588f108962b8c440802300be1cfc02e80f3027243fc1af8b99172e2e6c75f8da9209e377c7578e8d19c2123c18789391206240424c85ff0c323c843e88d6f09be197c2648021080a3eb445e81bf00ca3ea2010c43b08e600844ba84ef86f22fbc6554499965e2b1432c444b9af22b8c2258b2f0c323c846b794288907003c57180a307e61cfc02e85a90bce3f846ce861f0626248434e874c88c3003c0518d7915c621ac1f980231e2e29d45638f210cb22c541af847687e721c410a838b871605fc71f8a991c7a18647908d6f1475)) (q (ReplayFast.packedGroup 6 0x20f44b08ccb0f0a27d214ac0230b7a250469787a324fe0aea141c0070146094e011823d96763b1a0f1c023147e1ebc7638ef10b7a18fc2ff8e291f3a2ccc6b3868d129e20b471f41838146008c00384a902f60b2c4178ec70b7a2dfc5cc904f1bea10f46c6907e82f7028c59d8022825f003c3318667004617048a4927f0ad22acc1d581808147001c09780f501463b1a099c13b001e0c04184888b1df6241c1428695178e1b743318c3a825f04bc2a9800f138a215403f8133031229f45cd8e8d215a3d649e78241047e0f948df8a2f03e613b41d78f79174a2fc20b3c4ad1bca28f432e8f331e3a17842f285230a3e39ec59689eb238504ce0978553001e271442a807f022e062453e8b9b1d7e3a348568f5918c64f3c8f591f707ca03547db8dff1c2104be00393f1000e12a4051812f06c20b2c51e8e151d8e12a41658df5065a094a097c007014612a4007885500fe045c2a890310f5e04ec0c08b9717363afc7468f5918c647ac1de91f7108208fc7f981f503e6282c697812f0c0616b431f412f9e8213548a491c91a22332c5c182d513a228aa08bc00705c1028e003930481231cec007885500fe04ec0c08b99173636a46ef8e8d1eb216d446791eb1fe6443c03ecf7b13ea2472003cb451686001c0798b3701ea17c403e8a6f0c4a0ce4051802301ba003c47280911f32236c8e892fb051a13dc3e687ff0b021f8c29092f50b3501f601180a30aa601f4007885500fe001c07980ef01c626fc2a48ebb17363b9c74690ad1eb22ea412083e521da13b47bc40a3800e03cc07a84b1168646b203ec00701e62cdc07a85f101ba127c5a188e506a635741c88f3280c30d047cc9295085e2ccc7148ddd10621f8a003cb451686008c03e8553166e001c08c800f00fe26fc0308c871eb20fc47438d1903060f8c2348a5480c3001c59b807d00c20ce42f4800f1f3211f43e686251e664bcc3368a6f14b6239401185530232215403f89bf10a21b8406a868f0146295469083f11f863a1c0c1831b07ca04ac09783311b7e07c45f6823d09da0dea051ca1b089a2ccc39385230f3e160441c811703c5023e007807f03122e6c6188e8d215a3d6468f824101aa295450f910680fb2d0c59b80610bd2001c19c802311ca01f453790b90bba36ca030cb37000e04640078295007204942f384b116860d1c7c74007801e008c42a807f166e26fc0c48b9b1d1a42b47ac912b10a2198c00385e900c2154c9e7884104820f945a181b909da394c1a988e505ce2e9c0ea888105463b245d14061966e018400385e9001e008c03f818917363d648958665137e215437088511862347c69d8e8d1732413c5a1835311ca32bc3108a551446287c84a8cab123a2fbc69a825b080a100c47a81f30d3208fc29f833e80c32cdc00385e9001e008c03f818917363d648958663215a3a3442a89bf02662d0c2a98a7d06a623944208241047e0f9451781b909da394c96482e7174e22042c182a2800f003c011807f03122e6c7ac912b0cca26fc42a86e110a230c468f8e8d00c20a5453e93cf145e01248c383af17e2295400389d1139e2db2030c023011e04e4007807f10aa06245cd8e8d23d63d6489586630cca26fc3708c311a3e2e5c1408b991bbe29545a18d591956028c78d80608147205466987851112123a047c00f004601fc0c48b9b1eb244ac3318665137e21543708c311a3e2cdc00789bf16862c940bd878529ea149203ec28b001e00e46d982d114dd01ce4c78a2c804b04aca0783b10ace177c10b4021847207cc0fb86a8801f028c0078025011e3ffca068eb327263ad453a806700423aa2033c4772689008604780250146003ca068eb327263ad453a802115ca2b8c57084dd0fc625a428f86b1134900860518025001e023c759940d1d6a2cb4051802514ea147426e859d0b0638545ae85ff0042003c57d808f0e0a240c09d853300fa37d47638b0d130a03d487f8b99172e3afc8278ddf05023d046318ce1138e4ebc1dc89430c7e16dc0b3857905061e340338073050a2f1c74f929d199207441b5867116d501ce07a80210146003c0128afb011e1c14002831480cf03d401080a3001e009457d808f0e0a01f403980671df60c5620281311bb652e2141c939061e204c3f5416780fa0084051800f004a2bec1b190b8811f01f401080a3001e009457d887710d635e457188d913f63ad40478ab914ea2b04a708b2b06c62284587911e811f2b1c5628f0a80fb0094051800f00fa05dc051800f004a35e404d808f02ce37d202ac32f00aa29da130cacb279a53820b3ca35152e538204dcae31ffe00d2047c0a3106a003c0128afb0e7e023a03ec0250146003c04d80d100fa2bb476890670c563c0203ec0a3001e009404d80d10a662bec39f80f30042108c1b281670b7a0984572893b00fa1e945cc8b9b1d7e36a47468c6319c20b0411f863f127209b40f885ff257d0986051800f004a026c83382151ffe146a10acfff1655059e00780251d8d045653a8eb281db312472d84dc81a335e4562906729c1026e29980a3001e009457d873f0042026c382890316fe3afc6318ce11272108c5768ec70b7a18fc2ff8d931e01026e051800f004a2bec39f88351af22b145718035011f240c1418b7e806b3a8c2fb40258146003c0128021168221c46fe808f006a3aa47588a99152e) (q (ReplayFast.packedGroup 6 0x213c0228041012e03d40c48b39173634ec7ac90ad1732377c0348023000e27142a990ab01aa46fc9c08f4d11da3474331881b1fae08240f7875b176627d43d040078092003c04b8b3900d2001c01c812521350116024800f00fe078a020c049168e003c024884f00d2001c011807f00ea03d402087a5138a2e6c476938114fa3d6440d8045145e145c903404da48e1b82024c069000e003c0268081138a025c07a8f990092034c2a7814f02ce0cec472847d25f61ebc41a813d02ae2e5c5cd8f41215a3d6443c8123237e1b84331817b1ace22047668943131905ee007804d029e01a40b3833b11ca4bec41a804901a6020404b80f5000e3e6423e87af02ae2e6c7ac91bf0cc627149ee81230a9e42b485588791a763a3411f882b144e07ba0b3c04d01a6153c024809701ea003c4e28081116a16f45cc8b9b209e42b45e1817a81a7001c0348f99068e18940a780d308fa17a452e8f3281a7008c0a7804d0aa6003c42a80690c4a0d1c7cc809701ea271404088b517363adc4768a7d1d1a08fc0f8881b1fa6160c2244049800e01a47cc804d012e03d400789c5010228f43198b3302ce153c0a78e29039e0cec47292fb106a359c411810301a621fc4768a7d17361f944ca80491d1a42b47ac83af04820b7c4288bf1174a07520e7c14f009a001c034809702ce153c07a800f138a020404888b50b7a21540698b9917363adc25188ed14fa11146d48e8d0b160124210823f0582206c3c28fd682cf3e6451e86331666008c1a384ad02ce3594799917d0a463f820bdd0ab054d055619d8f990f5e3a8c6788955297e208c4108ee31e95048e00789c5010220f434886e0807f082c01f40f7867621a446f81db011a254c76c81cf01ed045e8b3938e81a7003c42a854f138a020453e81890a2e4dfa051ceef2305025e003823d00e9024651e863300c101d60038baa809b01a4003800f007201d459d8f99012204940aa804d08fa01fc42a855102061ebc5cd88c31d1a08fc0f88219249229741654091814601d6034800f0072001c1a3830d024a28ca034c00727e2003c0348081012e15245cd90ad172e3abc4e28139000e05ec07a93010122008c03a86090a9e526c7938f3d07c621e42d59049144e46aa048c00f00d2271404080970a922e6c856930101ea2f0c7ac8e8d1732413c6d48b97027221542a988511a3a23b442082410dc642ac95e866301a6024415340d383aa39045d18c6905ae1aa43819498812303d42d88a0116da472203ac069012e003c04089c50a922e6c856854f07c60e641f281390c123c9c2748bc31eb22e5c1409425176a01d41398d2f03b220f48c840758c1204e47358f3f060101a600393f10122025c09c8007001e05ec07a90ff172e2e6c75f8eaf1eb2318c08b860903fe18fc55e85390a8a2aec069949b00d23fcc37086e30d221a5433286670cc6282c95e81df0f12289c9408b8280d3025c0488117001e05ec07a90ff1d7e318c304863f0a8a14e45cb8eaf1732413c09c806300d201d495e843708da0d9c1ca8d8881a7025c007817b01ea43fc75f8c630122045c304863f1576151429c8abd03fe2e6c7ac8b9705022e648278da9000e048c3d78ef11d460c5437086e30d1e199c8c6879501a605c401d8590862b182409c800f00d201d42ab8d2f0f0a39ac1808253903223320ffc0970c1204e4007807f1e1905ee05181168247025c00780910c1240bc75f8c630c7e2aec2a28539157a15445cd8f59172e3abc140813902463fcc37086e30d221a543328667176e077c5138960824718248178ebf18c618fc5cb8281173236a409c800f00d201d42ab8d2f0f0a39ac48388cc8123001c9f8809101e603d4003823d02f5024600393f10b52025c09c80070122008c0c28b970502094c09185bf069a239417389531ace07fc8338ae320210b9e1a6802311f2245c8cd8e6b03b609b465441ff91ca0d340118d6720ce2b8c71481ff0b3a18d2129c091000e094a12bc9070fb5060e68483ac8123025c09c8007001e01fc42a8181172e2e6c7a08e8d1eb20244091817b0aa218242d585b70482210411f81f503e63dec8a48f4f0dda31dc333885103862fdc78f89ad12c2289c503417b86a645ba091c5bd05c1024600384b5012208f48d64091800e280c0488ec68147001c11e40978146008c003809701ea08f204bc0a300462d1c0518023012e003c0408189000e05ec51e89c50a9e2e6c85683e31eb22e5c7a08183069a2394a4d813b02463c9c2ff86030c0e38a46b3895311f2466c3f28ec710f24c043da944b1e9e26445f98a15075e1c0473341238146008c04b800f01020624003817b0306526c09d88e5069a27142a78b9b215a0f8c7ac8b97050216a4763863902460c04184826d11f20c8c0ff41238046003c28b8ed5008a39ba04bc1830146008c0bd8b47000e028c01184a90596385451e834d11ca095c0918d671c4a254c2b085d1122e025c6bd4123800e028c01184a905960d3447282571d8e359c4a989172336076c1768ba71f16048c004948885a302f43714131801e01d403487d90d2204c477d42838cce0c3a0c1c1830146078e5a380228307028c0118007001e060c04089c50a9e06245cc8b9b1d7e36a48278ddf215a3d6463183e507c62cec0f182830b7a21e4980836b0c7e180c3038f4f22920a549ee83a11092) (ReplayFast.packedGroup 6 0x3afc6708b991bbe413c21180f512720c3c24793ad120623f433386630e4a3a8452a8be70246101c12d40bb804a003c04b802300fe0b8445a8c311a3e3afc6708b9b1d1a2e5c7578b991bbe36a42118007009203d439f835f171a24e418793ad11fa199c33187db15a2325c8438575059e1d3432c87250622295204bc0070052001c0248025001e025c1a38b1d1ca24bcc3e68575007204943a74097804a0124007802300fe001c45a8c311a3e025c4e18a55143602ec07284c91bc102ee6f28e291c0202ec1c5890d15c23dc454c8a971c7e25a44bd8ab0812f001c02480250aea025c2f4835300ba088c282945b1636380408a4097800e012404b8139004a003c011807f116a2e5c7578b99209e03d4899814f080e1f445a6843d0c1a524c6ad414f800e012404b8025001e008c03f88b517363d647468b99209e03d40ab87850f46059c0a78b4d0cca356c371883f1871059e3d18785136a26a40f58ccb107e07dc11c81bb056e1d520abc025001e008c03f88b5173203d40038049012e377c467814f1d0a357c5a6414f804a003c011807f116a30c468f8049000e29545a68a231e09048e4d481eb12c232345f784870e25025e2ba8de3042e3804a758ae31b3901d65998a9900aa52fc1468e0125f501260038049005101a66e6896119963d3c41f93ce809327a4012404591562112012c023000e009402480970bce011419c8cc11466125c3128b571b96037403a4045812e001c0248023001e03cc31280450c8601a408c4097804a2cf4022404980460094211800f00fe001c17080970092048c4e1814f02ae4f445cd8ebf18623d646708d1f0dc61ccc52a8939275a23f45064157829e001c04b8049024608b453f414f801e00941708007012e012409189c30046108c03f818917363a348568f59279e03540a780750a8e04e4007842300fe06245cd8f590dc21a3c3718c311a3e3afc6708b9705022e646ef8a5502ae32ac17290ce82af003c3e98d5914aa286c506875b116501d6007842300e9053e09185e5093e125c6f291690cae106457285330b4e0b2417741238aea190c7908c8114ea079c5424121953e3fea04bc02505c2008c211800f00fe001c079873f06be048429980490bce125c32c9003195e04e40cb85ff17322e5c5cd89c31b520a047578f590dc61b8404b90cf00861ef2090c023004a0d7c07982e10846003c0038497195e01d64e1808e8093341c012c00f000e01241a39101097200942f28d3f0f9a0b6c69f80230c4a29bc03a856b1ade05ac3c18a31184e1e2a03ac3470cb24d0c9b3402581e600940038049068e125c011800f00d3400c6188d1f1c2e40da024c025000e008c024806906a6179489484b9024214cc6e585ff1e42048c472822314ea05fc70080748247003c4e193d11862347c5cd8f59215a2e5c1408b991bbe04e403f8a551ab2288c50f8ef10246030407180ef2876199406a8735109620fc117914d1f59048e09c800f00fe22ac3be8953106a1b8c3708a0d03ee205418440c1801e270c9e88c311a3e295450f8a231ab22e6c8568b9705022e646ef813900fe233c247830f195a199c668943b01821c1c3204121804a0124034800706a644a425c8023001e270c9e88b9b215a347403f87871862347c7ac8a551ab2287c09080e301de50ec4a4883f01a9048600793d11862347c4e18d591de229545cd8f591732377c5cb807f011e20d44a988ab2922233c18790951956199c3638a1680d3008c012804927a230c468f800700d200a2069c00f119e3d3c03e89b114521aca034c00f01ca40da024c0070052008c01280490a8e14ec299800712ce03cc24f800f00fe400c5cc8b9b186236a46ef90ad1a3e01a42f39084812f0af4113830080d3003c4e180f30e76233c2da848f061e29547bd8f4f0cce273c5f5896113225072024c0070052001c4b380f3092e127c012800f004601fc4e1900317363a3485683e307ca0e541b380490bce01a432b85070372365c2fd4069893e001c3248d6f148215f40908a9c8093003c03f89c301e6400c5cd90ad07c63a341de8c311a3e2e646ef873b119e0104247830f14aa20fc3338991139e1bac51640259756003c25880070aea3574011807f01e60094325813903022e5c7578b991b5232bc03480970bce190c2ff8f2109be29d464081b9185a0124455817f12a22ac2024c2c5057a09bc13880490b9a14346288c052859025e007802300fe03cc09c8181172e3abc1408b991bbe36a4003873b002e16d4247804903ea1834286830108da11d4512824280d3009425880070aea3574079800f004601fc09c818117363a3404b80691755025e2ba80230c863c8453a8c810372090441a838b00eb2c6c5674069801e01fc0798139030230c468f8b9705022e646ef8da90e760104247830f107e1b4c52a8a0d25de08a48a64025800e12c42ba8d5d0e3601a40124045800e00a2012c007096215d46ae80450e761c6c079800f004601fc01282171bca1f740c08f9f173201042e88a9b0bea36a441f85311e7600ec10e4069808a005c39d80f3000e15d4007802300fe009410b81811f3e2e642848da90b6a012675e8c450aa9011600384b10aea179c374927280831cec079800f00fe2e645cd8da91bbe3a342da848f04820ef411f81bd03ea07cc0fb8a00800f01245a38049001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd34173848f061e233c4a987030e02199c33194bf074e203c51487ba82e3001c0778875008a05c4299935f1d5105c60228007004a022c0078081014604ec0b88f270b82053e0a784e70ae238520b8c045000e17fc0a7ceef1b5a28f443a93db152e2a8c7598ea916663a748cd894508320234405928d25a503be0228ec7004a022c2a6800f0102028c76e8b971d5e2e646ef813b008218247938afd0b5e015c467848f061e257c51487030cce0e9a020c045000e3bbc6d68a3d004a022c2a6800f0102028c76e8b9b1d1a2d4c4ff93db106a3804a758d97128e253454b8041070e06e459585eb01b5028e022808b004a003c04080a3027215243048b9717360a047468ec701de03cca4d854d02473c9c2dd85af024503be022808b1d8e003c04080a30a923afc6318b991bbe36a401286090f5e3bc4077949b0e7617042da92df296204bc18740ef8272003c012808b010218242a68f270a922e5c7578b991bbe01147518afd091e0c3c37e86670f2a1e6c347805902e24dec0588dbf181652bc550408b808a009400784b501de0604003814f0af203bc02288750116014a0a7c0ef008a12d4012800f029e06063e59064829f003c03f80ef02760114003802500a618240e78187172e2e6c76382811d1a053c0c085331b463c9c2c185bb0247048ca4141cf804a011407780530c1204ec0a793db130a0604763853300ad0606003804527b62a5c012901b1d52136426b94eb200d015e007807f03022e646ef80251e4e2bf4422883f00ad053e25a907c80a7001c0078ec7147a4f6c0298a97154636343ae414d801e3214163413785d6252c171412383ea07cc223411b8e76170479d40ef808a280c9dc8024808b00945a4800f02460204012811b1dba30c468f8b9b215a1f3402280f301de00e42f880071386038c4728a091c0a0d342a683e31ab2003c0128edd17363d649848c311a3e2e5c7a0828102761f340038e4515c22b8c4b48e01130a253c47c919b14aa1f9450e81370c0e07d41844137801e491c0a786650dbd046e0128b490072001c0128ef113ee282481c8969163e2a5c5958ae515c63804674863509ae14749ca811a82672b8c09b4123804a2d2402280f3000e048c0a6813b000e011407980ef01c60094007807f1dba2e5c5cd8c3105023abc7a08f591a3e00e45048511130a33b450d8df114aa0b5413286090e2211d41ac817f28de04ca0bfc1f523cd053600380390181048e2bc84e681832824288903919d901160128b49008a003c04081891862347c01c80c1024605ec512814c82f740dc007414d800e27dc7788a1b141221d476f90dd12d1048e00380c1008a003c04081891862347c01c8b9b1eb22e646ef8123001e1f3401c89c30102001c52a8049144205ac330814d115638fc4078844829b21d44a7919b1baa094461a412393ee048c43a8e150ae229d441441239de21d1a060c025169200940078045010206245cd90ad138649442a68c311a3e3afc6318e8d172e0a0409186091e9a18fc27480c1011e11ec41f85871cd6220c6ac8cd28247001c01c800f008a270c040802503122e6c856854d07c630c468f8f591d1a2e5c7a08b991bbe048c3e6813b2612053447285f1141239146f88ae115c624344b48e01130a253c47c919b14aa1f9450e816b0cc21994406814f0372518a0b5c00f02cf1ce40abc7610dbd053e00787bb1cce461a0a6c039004a0d740244123800e00e47788a4d024623942f88a091c8a2c7c5718b1b026f24346714123949a001c01c89f7004a0d7408c4121a59231cc11b8be703760dea08cc11911a238fc7008a99029a3a2208ccef112a60a747008a7115c638a42408bc0808b00945a48007008a15e401c8c3481d721d481e8ad32196248a022c007004a003c03f818917322e5c6188ddf1d5e3d0468f8039008a2824288898519da286c6f8940f148e295430482650e220b544da847506b2232405e8cad199204dc39c8bf1180e0eb426980d68177332448e8c071ef610540fa826f060101260128007001e1f3470288dd11a238043444045804a0d7401c800f00fe06246188d1f17363d647468b9705022e646ef8da9000e02ec52a8045009204e430480eb1e4e09ec34140eb804a182409c800f00fe03ac31e81f506020aa411b4045801e01fc00387cd14424c240228e04817700941ae8039001e01fc0c48ebf18c62e6c7468b971d5e0a045cc904f000e26a452980bb1de2012409c860908ea04649a08f270a66150c33c8a7114ea0a7481c86b90849046601286090272003c03f80eb03ea518c15483008093012404b40bb972e3d045cc8ddf000e003c3e6813b1c0a099402240979de2293420e4049893a38540908c8080732cfc012c007005200e404b800700920094007802300fe046445a8c311a3e270c5ac8a548073025c3128007009200940078575007204949104097800e012404b82e1017617a4012800f01ea008c21187d300fe22d45cc8ddf1d7e33846188d1f0246270c52a8a1b11da1a3c0a788ab03d22b946b78ae116021fd44be90511d862b2c43d8a9b2161053e49c89031165048e012800f004601fc45a8b991bbe03d40a788ab119e048a0a7c0070aea012405d85e905c200940f48b0115962c6c58b8b1907a5048e02480bb0bd2001c2ba8217004a003c04b802300fe0b8445a8c311a3e) (ReplayFast.packedGroup 6 0x2e6c7ac90ad1732377c8278da9000e014443a8001004a270c52a80490b7a42f4220843d2586274408c8865144205ac5538f8512c2198ca258c4d0c7e0aec29a92f88233286c6218a2d13220f8a024c00710ea23941a6895300923bc2087c00700a20004077c57901d501c6003800f11ca0d3403887cd21e901c64728875069a254c2bc891480a3001c00080250082003c03f810317322e6c75f8c31209e42b46318d1f00a21534038863f0bfe033c6c985a11ffe2cb44868eb2819f009407a800f1386133421e83e314aa10048a74071800e000402080250b5216f447280711ffe28f40998e44813300040038a3880e3000402080250b7a16a4028854d001e040c6188d1f173642b403f80071386133402e83e314aa2b945708ae3072a286c7008e471df21204759405180820094000800719d6033c04c800f008200940818b9b1eb22e5c1408b991bbe413c03f800101ea001c21e891b027603bc31d80510b1a1024180830703e607dc482843f0e721d7c11786dc80a3003c020802502062e64827809901de18ec2a18537019e001c000891b01ea10f46ef8b0b09aa301c0638051120a241c81f88c9021e1ce2028c13b008203d40128b99209e10f42208c311a3e2e5c7a0828100a20c1c5108a1d017e01c2077c025001e01040818ebf18c62e64827807f013203d422080cf17363a3400380010c7e17fc07784df09da516c120805d1c5620d456640ef804a003c02081031d7e318c04c863f0c0e180c0678007000230c468f8b99209e01fc48d80f5087a11045cd8e8d172e3d046ef944b1e9e302466780c708f6232c48286ff12e60a1a067c041004a0004003835d19d6001c0008049012e293470a856f02322b4c4b2829c813301040128001000e33ac022c041004a16f42d480070002007602e945b15ca2b8c2b7800b9c02272a000c025008203d400785bf0016007409c90ff0c1200045cc8b971d7e2cfc6d4904f1bbe3abc631843d0c7e005c04c808125be0dac1b682a7008a4124514949a8133009400e8609008216fc00780f521fe3afc631863f002e14cc5cc904f22962e5c75782811bbe04e40008367167e001c00588750ab24cf42738ea90a1e4d0439d8a970612286c2478eed11f21bf43b287af0f29007600e804101ea003c0408189000e3afc63180250b7e026431f853300162e646d48ddf209e23a421e8d690a6a139c022c04101ea1cec2da80448133007402080f5001e02040c48039004a16fc5cc904f0cee35a45cb8f411bbe001c00588750c06181ca258f4f1812421c04c949b069a0eec33180c711561df43968bbd27461f6a063c43d091e27d40874099804a181c301804101ea003c04081891732413c6b485bf087a23a46ef873b008b04bc219401d800e002c2bc8875004a01042df80f5001e026401c84a92306354409d8395000206141b38b99172e0ffc6d4904f1bbe018c21e84e70e76011455982c113ea143c00e925509c10266003800b0af2009402085bf01ea00e42549183027600040c28b991d7e36a46ef8c630c7e180c303885f09cd002e01280410b7e03d4003800f00fe2cfc0818b99172e2e6c75f904f05023d64631800b027218248a58f27293e2c2c29b854d09fa08bc425883f06120264180400b8016009402080f5001e040c5cc904f11d23afc6318b9b1d1a2e5c7a0807f0b7e15346b4867706da18fc301860728963af426a90871746348c6a380c70776198c0678f79046e09040f981f705fe1b1c5058772819f003c020802502062e6473f8ddf1b5216fc07a873b1d4e029c4fa8ade818f010407a800f004a040c5cc904f1ad23afc63185bf0a9a18fc30386031d7a348c5d191490bfe23a41b68b3f00fe28f45cd8f591d1a39fc6d480070f5e38d456a80a710ae20d4700823f0e1a22040f98980814f001c39d8f451565002e007802500822cfc03f8a3d01ea16fc0818b99209e10f420088e906ce2e5c14084a9230604ec00585330a6e150c1fb83ff072a0ecc0a680a71ec200442ff80c7060249549db40c7808203d401285bf001e040c5cc904f087a23a46ef81f303ee22c4246879d17ce282c4b98378808b1cec2da801a80170104003800f004a2cfc03f88a50952460c51e8a5f01ea16fc0818b99209e10f420088e906ce3afc6318b9b1d1a377c6d4863f0bfe180c3038f6109264a3442f814d0ba205cc35f821b07fe417c00580b1018e033c64e856f0d8a52fc022859905e22cc45618ac523361f9440681b9046e07cc0fb88b10efa1f6c62383731e9d0116012800f0082040c75f8c630b7e18fc30185ff027601fc07a8b99209e10f42008b9b1d1a377c2d3813715de06e40f687ef046e1f944b581f303ee0bfc3da88b113a21df44ea4041808a010476340a3923e4522020c04101172d040124041808a3b1c09180ef01e601041a6800710ea022c007808101463b745cb828109ce15c474e85d905ce254c46f8cb7297d048e02080ef01e6001c022814e808303bc012808b001e02040518edd17363a345cb8281027615340208609024503be0228ec7004a022c0c085410a6a14cc0b8800701de21d4007808101463b745cc8ddf1b5230c42738ea90e7616d454488cf00fa26c41cd8a290d26265a0c0c02502e2182400380ef10ea022c007808101463b745cb8eaf05022e646ef813b1e4e16a42e08afd0b5e)) (q (ReplayFast.packedGroup 6 0xb6c0b786331f79011601280410a9a003c4e18081000203cc59f900317322e6c75f8da91d1a42b47ac8c63077a0f8c92880450c7e3e6428980510f9a014c4a788ab05820b142c584ed0889014e00793090002001c41a8e01047e18dc4408fd680a300043198f99000e1d1a022c00f1386009404080f320062e6c85692510a9a0f8c7ac8e8d1732377c00085b90b5a3edc41f8fd3046e06ec15b88cf06f637fc5f38bef073a0e7c16b89610e12123a020c001004a001c00780d900820d042bc83eb020a01142078051004e185a028c0010082001c0228053081d0116012800f00020364020800706820fac2bc8875007201444c54041800e01045018025001e0004038805314050106012800f0002001c0208d3f0f9a2cfc0604041804a003c00080d9008a001c1528039008204d43114045804a003c00080d9000e01141a088750af20fac08285c100a20e347d0405180020d040038e5110ea1d4c71f893d1cfa083c6b8832a808b00040128007001e01140288a0300e3009c76340518002014419d800f000e00e472887cd0181014601285c11d8e001c012800f0002011431c83a2808b0094007800101b2001c24e8045067604141d9816900a200e47288a090f9a1cac1e74051804a003c00080d9000e2afa022c025001e000406c85c1054a0b64020c007093a0004007844307de191a000c025000e003c02080f50002011487f86091d7e318c03884c5011604bc02881330c7e419429987cb1d463bcc0518fff02622cac5718b0511723ac2051c001001e0114020802500e203d4099860921fe3afc63194b125be33845cc8ddf1b521cfc12e8b8d275a028a099c051025e011400380710116010401284c50002003c2d485bd1ffe41943e58ea31de604c45328b2a82633ffc75188631d5104be0228041004a01c4262800f010203d487f8ebf18c62e6c7ac8e8d172e0a0430481390002108c2a690cf293e4f3c832869b0e7a18fc99687cb03e616f47c28c791b9101c602080f5008a43fc75f8c63172e0a045cc904f004a1824000800700e215e4097863f16822d24736933d0fc62b8c7ff8e1d006a2a2c1dc850f088210f427184030ab104be00380710af2010400780f5008a43fc75f8ce1172e3d047578281004a182409c80010b5216fc2de85ab00a23ffc736933d15963aa481490670fc620d443185c51102228448180331cd624e46fa878d25e21af44d2839508da25b4098869104b101c6020800f01ea011487f8ebf18c600943048001000e01c431f8b41169214cc7ff81199c3a2b2c75490d91d6a207c5808b2a80e30094020800f01ea011487f8ebf18c61824a4f800102722e5c14090cf00fe2e6c7468b991bbe16ac31e869b0e7a07d40f986ed1e9e199c0e1830f0eb61f6a022c00700a2022c097804500820144038800101ea003c0408189011604bc08c8ebf19c2318c5cc8ddf1b52009439f825d171a4eb4099863f296214d40514133808203d4038800f010206245cc8da900a20004045812f02321cfc1608ebf19c24eb45c6825d209e009430382fb1272210c3ed90bd1e9d046608c8024825f010403880f5001e02040c48ebf19c2318c5cd8e8d1732413c00080250846153411f812f0c7e180c17f889e825f003c0388081004a153402080f503122e6c7468001084608fc0fb81f304823d6406a93cf215a2e646ef85bd0b5616dc9968f7b1f6e3e1463c83e307ba3de44d8836b1e3e401439c41239ffe026208cc0070b7a01167ff80991c2a18bc2b88044813328f45968ae515c622e4768408b81160002038c001004a2074020405180022d240124045800e4cf473687e315c61adc5388a751be2385462a4001808203d4003800100a243fc5cb828100e221d404c804511ca0d347ff895305ce466c7128a730aca2b3a022c099008a010407a805121fe3afc6318b99209e00943048001000e16f496f94b11696356c8998c288133001c0388875008a010400780f500a243fc6188d1f1d7e318c01286090002270c0bd80491ab2286c2de8c430c7d01c60288041004a0114007808101ea43fc75f8c63173642b45cb8eaf0c1204e400080070a9a18fc2d58afb13861f4443040458002001c04c8afb00e20094020800f01ea014487f8ebf18c61824a4f8c311a3e2e5c7578b991bbe413c09c87d1008a18fc21e91310a6e100c26a8f7b161632247428d5914aa32ac4678973110a1c4a04cc04101ea014487f8ebf18c62e6482780250c12001c00085bd0c7e14cc04c8b4b1ac644cc585887502ed026602080f500a243fc75f8c63004a18242de863f0a6630c468f8b9b1eb22e646ef904f0272001c2658b5b22660d9c271809910ea15642848ea9021f2a5c413409981ea009489985bd087a003c03f853729ee1a0a028c0070002014443a8119013223941a689531ffe466c5398acf0bba3a7204cc1230082043c07a800f010206245cb8281173236a40288025013204ec09784d309a2180c5c682710f0a0c041298306825f001c000810f0232048c02080f5001e02040c48ebf18c6009409794b10c7e14d47b48b4a825f00040878119008203d4007808103122e6482780250c0e03d40038b4b1ab642f4614409982320262091c00700a221d40008041004a16a42de88e5069a254c8cd8e4503b6036a08cc041021e03d40078081031230c468f8ebf18c6) (ReplayFast.packedGroup 6 0x15c9c489f511f602f402cc9851be9015e003800f004a01240818ebf008a3ffc631803900023a8c41d8f07159614cc31f4053801e199c01f80250092040c5cd8e8d173203d401c807f002e00042db863d0e1e1a6c39e81fd03f23de47208ba31752222c44482d725fe2de201fc00f004a01240818ebf19c2318c5cd8e8d173236a407a8017000204942de873f01b20b042a6803e8093005c012804516923b1a01fc63f04da17fc35d4039802e108c007807f000200940038633007203d40818b99172e2e6c75f904f1e823a348568f5919c200fc2a6869b0e7a01140248929147a3ffca7092e916661f8c47c892d0fca24e43ad8aa507ba10ec22085850b6e3eda024c00f00fe005c012803902062e6c746803f0a9a1cf40f88ebf19c203d40008633084616f41b2873f127223e418c4045804a2d0400b403f804a00e440e80168073005c000802512524ee2013c4d9218d005e0008007004e0d0443a8017025a044ca5f820f00a2492460884dc802f003c01f8081000e009c43a80010682009400b80f50b7a22d45cc8da91f3204b445582c5037200e4212859326a239f201cc025002e003c01f8081116a3afc63185bd008a4b7c07a8b991b52001c0008027025a22ac1608ddf209e00e42078d692296479403e4045802e03d4012800f007e020445a8b991b5216f40038001004e04b445582c11cfe377c8278039081e18cc51e8091085e2b5421e830f15fe16343318a6d12de031a01cc007004e21d40008341001e04b448c87cd0072237ca5f820f124e2a64028877f00cd00e601f8027002e00942de8038807f001c013887500020d0400b8025001e03642bc81250ea63e6409692031cfa52fa013c0170002001c007810317363a3401f833b008a009c69f804900a623947ff92fb1c3238040388b5d04c1014e012854d001e040c75f8c63173642b45cc904f00fe03d42df914b25be0102024c025004e15340228001007e0cec007801702062e6c8568e8d1732413c03f80f5167e270c3c388e51e9a4bec15385a900e1009e022803f00020094003800f1a7e01243d7802715f5012601f8001000e34fc7cc833b004a003c59f87cd11ca20ec97d85dd10ce0a746d1940b1c39011601f805300e900fe0078017004a040c75f8c63173642b45cc904f00fe03d400081250b7a03642a6863f007e4b7c3008041a58a0a9c4d88860807f009400b85bd001e040c75f8c630002049406c854d0c7e17fc6188d1f173642b45cc904f00fe001c0678f99147a2ccc2178ad51ffe00942de800f02063afc6318001024a03642a6863f173239fc6ef904f1b5203d439d88cf087a029c160848f017e162469189d7180a105a00bc001000e015c43a8341002e011407b9041007e0144207800f2492423464e8117146a016435f4017808a3b1c020808b004a003c04080f303123afc631804925be2e5c7578b991bbe36a40008045000e015c207813d10ea0d0439d8ab30582233c7cc81b904da034c29980171f3639f4135820b023a023405492d50fc6004419788810bfe02e44e982751e5e11b45138c2481a703cc012800f010206245cc8da90e760b041368ddf15663afc63192df173642b4000863f0bfe180453b832f041605d4058807d09da0f941ee89b1073221f203ec00f119e04f4000807d015a28a4445875880af022c0038045004a0104007808100021534082833b1a7e1ebc09e937d17363afc7468c6300ae18fc2ff8f9901a64beca5f8a991d5239647458ec681a7000419d8007106a380411f81f1227d015e0208025011601140038001020a34fc3d7813d26fa2e6c856854d1d8e16ec2d7805701c6034c5508f7b176a2a540978d1c81a7003c012813d26fa2e6c8568b971d5e02043028f4d269a52bc4d889bd144e0a6a02bc10500020cec020800f004a022c02280071a7e1ebc09e937d17363a342d480711d8e4beca5f880f115616bc2dd8f59172e3d045cc8ddf119e015c55680d300fa33643eb8a2912161d6202bc00f004a04f49be8b9b215a153404086051e9a26c402b4105808a0414763412f97363a345cb8f41004a15340078081000226c44de891d144e250c3808775102a1a543668fb4820b0094020854d001e0204079900317363a341de8ebf18c63d645cb8f41173239fc6ef8da90116001c02280010b821cec559863f25be233c0de85ff0c02034c7a78ea31a5a10bc6c58f4681473bf402f808f8cce198c93f407580020cec0038f99147a18cc03a408b800e011400089f31f3228f431989ff26aa2cca038c001067600942a680071c02216c3f68d96809301149f28024808b01040228071009200e6003887500020d04007808101e606245cc8da900723e6409684251156164c10792490ae20c82038c04500e2012601c804880e3001c022887500020d0400780250b8239444c58e3f127a083c64e8e0b0a2101462b89136808b0094020800f01020004003804500a201c4508818901ba15b2038c0250a9a003c4e1808117363afc61890ad18c6347c1f1863f08ce2952028c045004a01042a6800f1386000400385a90072014419d88e5078234fc06e87cd05b6254c41a808e80a3009400789c3010203cc80185b90b5a2e645cd8c311bbe42b47ac8d1f1e9a50947a78652808b0004003800f008a0cec028405380020cec007800700a300e44728e510f9a))) (q (q (ReplayFast.packedGroup 6 0x26f44d883d1235e11ba028c5ef00a10e7e3648738871b3a1c5bd83dd086211ba127c7790ee2050c3808f4880a3094c0b0824f117201421c5c9bd13623d221c3c691106e1b821c2cbb51f0a011a1bdc137027644021b9c0fd22661f041b2c7850dfe123a1b1c13901c60d8484e85e322b50d8609c8615039d0d7e0ba811723010d760c381af10ea3ce21adc5b924990d5e2d68dc286a704e40c38684868704e41a1435182863b9a05fc263017e06921a7c36d1b82199465a434d92b60a9a1a4c11717890d1e09e8071015622da1a2d1e916ca0c82062c0fd1ef60c44137814105fe1c0c7878ca7018a1a4c206891c8687061479c8da111a2457a188c31122910d0675285cc863305ec18c4057825e05dc02b433f837e00f219ec1a9030e394219dcc791b050ce609f91fe866f052c42a8f0f0d2a0c5419b8be117be328c7b58e8d05aa21442108780866f0c1c98387bd23921b8c199cf6b177d0cb60a29438865700147af432380361102190c0fd26ad0c7607e91df0ae61e8c48e8ccb0816452218dc0fb06f10bfe38182fe863306a472842ab83ee1a4418a8f7b2292247402487010ee2327c6538da91f862f9411c8309060a06ec155817d028e155a18bc691107e07dc62543158e0648040a0831c862301248e48bbf1ed618dc4288dbe861b1c040f5426782a204e4186826716ba292a063c0c7061e123c60386630dfe30ea186c1390cba073c2ad8fe0839f04e479941b79a323d6431b4159a09e377c6b49443018d01fe0d38151039e01fc0ca815302b201c201bc0a102a2061429981b70aa200046e783fd07fe260c0e480370ba506de0a88185035e21cc0db8753061908b6332836d1225088e011802d04f602ac8c288b70279042e07484050879015e1168093035a088c0858056861b0614050807085ff05043bb42ef828a3982173c1a70587061c8b1425191a63802061c43d091e030c1f34067823a067c128807f032a054c0ad8070804f009c59a862c804f034c0818019004e054c20d82c30921009e0698103004e019c52b927085cb18dc21f41b5834606d40a9805682134dec1378dbe80030004084424d80020932171c0010f210436000810c85b700043fd42d980022d7a167c0010de900c60008030859300045b74179800205e200cc00100310b1e0008a808423000410842bd80021572152c0011b350a6e0008cb8850f00043f8402d800200b213dc0011425098600088d6810b0004042425d800214f212cc0011269094e00090e284a300046a2424980022be2121c00122d908f60008426845b000467c422380021a1a10ec0012479086e00092ba816b000405a421980024dda104c0010bf907fe000938483c700049ba41d980024cea0e7c001078d070e0009058836f00048ba41b58002464a0d9c00116a106c60008d4e81130004044415b8002056a0acc00102b106be000835682bf00040af41ad80021f120d4c0010689069e00083508217000408541a5800239c2088c0010221068e00084b283430004250419f800212f2043c001010d027e000809e814300040504199800206920c8c0010321065600090168313000474d418780021ec20c2c0010f85060600087ac82f700043e34177800229420bac0010f6505ce00081a082e300040d3416f800206a20b5c0011c9905a6000819482c3000419e409d800202720aec0011cd1054e0008eac82a30004253414f800213020a6c001035d04f600081b28277000425b413980020d6a09bc001068504d60008a4e82670004713413180020d22097c001066d04960008e38823b00041a74117800212ba082c0011bb1040e00084ba8203000426140ff800236ba07bc0011fb503d60008c8281e7000473b40e3800212aa06cc00102c1034e000815c819f00047ae40bf8002314a054c0011c85029e0008152812700040a8409180020662046c0010201022e00081a2810300040cf407f800203fa03ec001012501d600081ac80e300040da4067800206c202bc001036d014e331884b0dc5012603c806d1b7d0116000842c807f07cc11c40398fc2214a012c83f08a5005e000835b096e4402007cd171a4236a46ef8fc3091e4f3c500400780020d6c24b4001801e001c0128001002e00e4024803f0f962d045a49065008a13142bc8fff1cda4cf413087e2808b005c0128b491682001c7ff8017004a2d245a080390002001c3198098807f00e400b8001004a001c01f8b4116923bcc41d8fff213100fe012804901ea005c000800f024a16f439f80d9010222d45cc8ebf1b52413c6318ce1058200fc96f8045127242f44458049116a2e6482780f500021c52022c017004a000401c8b411de62d2400388351dca1b0c924403f802e009401c8b411de62d2402480f50e7e16f40078001024a036404088b5173236a4160826d000e05bc319832f066609247724039801e01240818b971e822e646ef80f50072005c211807f008a1e343ad8933007e014c09e825912861a4434a898d12e62bac5054053807e005c0128b49000224b402b403f802e01143ad878d007e108c00780250092040c5cd8f591d1a2e5c7578b991bbe03d401c807f000216dc31e86390d361cf438781f90a2e07f45688e4118ee1ce436e8f1f0ec21d8c23a4045802e108c00780250092040c75f8ce1008a2e646ef80f512722d2447c830f00a6) (ReplayFast.packedGroup 6 0x8040d4818d00e208040cc81a7000e05642a8813d021e0b2408186090b7a03f431f8c5f18ba413c757860f02964d342444201844608040c44015a39200546df837903e6355211ec52903ae06b2111c18516120622108c54f10aa3c22104c63f18ba31847a090ad10f21ee2103c0fd0b7a0e2c31f8c5f18ba3184633904f1d5e3a341e0834f047e0bf482441cf8432234446e919b03c50636038810f02f640c20c4c185231105660d7818510e6081c104413d80e2043c0bd80fe821f2d1400340c984ca332a045c2d504ca263450587748033006403a40719676001a033cf99035229dc1458e8a807306a47cc817b12aa18cc0698a3d065e04f4038842f1136032416988b70b4a27cc579401789262cb4599841917a1003e10c94bf11a6245c0f14007804604e4007800706a60d8c1f982670106005c09d81011386295468b8d211a32413c6ef8e871eb23d34029803905be4c247288f9906e6024404588e50e5100e60118083029600b407e8025217a0dca00bc3610c3e18647f08d6f04b1001e00781390046001c00b8f990c4a0d0c0c4827f02f6061c0c280831386295468b8d211a32413c6ef8e871eb23d3416f930900a60dcc894809101161ca428089470abe440a003c023000e05ec0c38185007204ec071819f005a1cec0334039800e05ec0c28187001e04e40119129031a1cec07e85c90072020c4e18a5500ce345c68c8da9209e377c7ac85b52612031a01cc139001e063489485c901fa008c39d800702f606140c3857504220a942ff8de50c3e1864790814b09fe13ec6f7810f14aa231c68b8d211a2a36a48278ddf16f63d0442f82c51d4e4dcc962830f08ea099470783a90179001e0078139004638144558039000e04ec08080e3033e019c016825122b9019e04189c314aa348474382df1e9a345c6d48d191a2a03f42e483c11bde411c16091df22921a5c08440078072003c09c8e051156008c8948067000e063407e85c9068e088c844812b1de200a4686895713861f7c44c822d14aa056469085ff2411063667f91591c9d056609c865d01532b148cc40078072008c0338083001e04e48948e051156379400380290cba03f42e48347138635bc09580d914aa00942c18d171a4205646d48e87073a3cea033c00f027244a401c8023195e15d4108802901fa0a946f2861f0c323c8427f84fb0152052c13d806302a602c40878d59004a34647ac818d29d6019a0c6c1391c0a22ac0118d0d12ae220441a82e510b9043e0878d42815308442ba82a51e4213ec30f8de5027244a41268a47104d00e600781391c0a21c44ab919b1006200401c40678c322c9c3d3403990e244346d8400f827206340078f990c4a025401c85e911ca3ccc97d809101160cbc198823d051a20943df40398272003c7cc827f031a099c04a817b0046019c04189c5007202a43128553039e02441988d5903e227c20e7c0670c4a3e6409c80231aca073c7f085d70a42112204ac6251f3204e48e8847d12ae38fc41288231eed019e0c28066801f008c09c818d04ce154c01c800f02f606144df885501060254053802d0296009475c831d02763adc6ac8d171a42413c6ef8fc308420dca18ec139031a099c0118039001e05ec0c28095014e00b44df808310aa3ae40a58553039e17fc7908fcb09be0e6c18e80fd208e35642d88d1f06221014137870317110c7604189bf029600942a98337120a21546ac8d211a323f0c7438b7b1eb247dc11f8241084211cc06a8c470826441a053cde501c63cca04ac023010621544df85530b5217a42f38fe101fa3adc2848a551ce6345c6908d191b52413c6ef8fc31eb210f41b288410639003e17080230072029c016818d00ce04e413389c50296020c01288550aa6003c45587850f4625543ed88f9066e182c04a8c96801f029c09c818d04ce019c4e2802310aa00e401685531d76052c0418025078e04ec07e8eb71bde21740078d58878f029c09c818d04ce019c4e2802310aa00e401685531d76052c04180250446179c0e785ff066e24146ac8d171a42377c7e188b123ee08fc21080e7188d099e0cf8fb0814f00e40c680670046215409c8de501c6099c799865d138a020c2d485e90bce3f842f180fd068e1424291851f0256029c70d802519de470c73d8df112d6295475b8d171a3236a48278ddf1eb210f41b2831d9fe60c72033c13900ce234446e8da12336255a0c6c18d06862cdc0bd41898c4a3e6409c8023033e0a946d9855b1f1e165c2cc8ec5031109fe31280e303fe034c799833109e6148413f43438c4a3e6409c802323a2255c3fc82dd10a61f8c412882314623a2a16ec89b1132055602a8b2e80cf04e48c4403982723bc40c3895512ae019c47288d11c7e20940aa824d00723a8a0aac62502be487c8d2403980ce0d0c09c81871de2255c4aa8e3f104205ac01c880f0046020c4e288e50aa622ac054824d1d760b7407e8eb714aa21746f7800f8cc6003a033c139030e3bc44aa89570ff2008c033887f0fc2214c59b82e102a9019e09c81871de2255c4aa802305c6368442c815f0a1500e63fc80230062019c0cf887f00723ec21c5c54d0b7a03f431f8c5f18ba31848278281215a0f04962808306720cb41c59284878306ec52243bb810615340fa93cf1e9a4d3411b883f136204fc0a281bb12910eae7ad83868747)) (q (ReplayFast.packedGroup 6 0x6bc0038bdd077223e499e842481771f4495492c480ff052c05985bd04461e143d1807e816703f489992a9089d01fe304807f1ab21b9c078408b800601c40d1830d011621c40c2800101420b3c49d871714120ba457285db11ba29cc78b408b80e2000c003830d018202cc0a580850c12022c26984d104e216b431f8c5d18c2318c1408eaf1e823a3468d830108e60b541328a5503e60d644d491f703bd022e0a580850c1204f46ef808b1ab2348468a8be516f6319c7a0847308ea18fc16a82650b7202ec07780bd021e0c3c39c87a301be035a087c0f901ce0ab40bf830081df0e943498f7b0eea302406b40bb8e021be42098695087e043a045c085027a377c0a58609135226d4045863f0b7203bc6538fc317ca2dec23984750176104c38082ab05620ae418087390cce05fa077c9b51352377c0c18e8501de34a453441838e021be4364810f8e6a0ae439c408b936a052c62e8c611d5e3d04746847305aa09941ac832b23ee043c1d3808b0f4627b2087c14b021d04f60a5860917762f7460e8c5f193e345c239863f05aa099452a85b9135226d41ac80bb021f1be420986d1239102ce001830d034601c429980b305b60a744b185ce81df373416a8265140e02f442587a30fed02ce003863d0006052c0038071010a14dc2a186090166356468b8d211a2a34646d48be516f63d047ac847505aa099407780f10fb609c46fd8b69060207cc115843f030503be42587a3037e18dc42893be8167000c0a5800700e2021429b8609061a26a44da807f0b0609c449d88351c0222040598da901de0aec15f80f901ce1e8c3988c4706022f845ef8ca31d1a1dd4368823881df09c44da89a9029606fc113830117c2328c6108a0708e610440f540b397ba30741808473048e07cc208947880ff26d44d4814b0a6e150c3048b0b1ef625845f9870100fe377c05987850f460632059c9b513522c2c4b087010a8614dc8a4814b0c1227d439a80f901ce198c6df8a07031a329c4828be5065901fe60e8c9f08ea07843ba400380e20c340798003034e239403f803712a6466c539874b159e17746d140379c022b8c02e8e250c5e0e0a001c071061a00dc00180ee806f01c41868151000e26bc43881850002028449d862915ca0ed471e8e45039216546f48492800700dc038830d01e603f400385bd02a2000c04b816b0bfe3854314863f14ea15bc62f8c63209e346c2208a5506ce350c1ff80870d81000e2de80f50f0a1e8c0018a551a2e348468a904f1bbe319c7a0863f016e04f405982fb05ee1a4c3bc40b78b7a03f421e8589088225741ba8973289602dc9ce40b384a204f2001c0fd0b7a26a44da800309a6134430182710c7e317c82789e1087a2dcc5f34003936a26a407e85bd016618fc303819b1b52413c6ef8441087a043c001800504de0504206813d194e022a087c10f07ce2efc3808ca30e7209443db82ba833726d44d480fd1776327c128813d1936066c001800502821c0c045839f0df1066e128860701fa16f4087843d182e2f5c15d81bd0376512c8a48ee7028e281a09ec0fd0b7a2f6460c82bb088206f40dd921b289502ce07e8c5f18c2413c6ef8e8d087a043c13780b70166066a087c3e70e0204f439c40f581fa16f413d80f514aa345c6908d151b52413c6ef8c671e820b04063810f0c7d09ee07e85bd0c062e349d3863e81eb26d44d480fd0b7a00fc5dd8c5f0c7e181c07a8f4f037a0c8412c8bd51f920aaa01fd04f1bbe27d4061403780e20c342998037007e03aa01bc071000e00dc4d7403f800e14dc038830d01e616f401f8ef1012e061c06c8a4d0f36385437e8a7504f622ac0998e01266a1c74240427b81fa123c64d8ddf17b2306468b9205171a110453c8a54807f001c31d8071061a03cc07e85bd04461e143d1803f14aa345c6908d191b52413c5f28f59087a03c4138840904120aea078c5370a862c2c8a487db120e4c2418a8048807f001c038830d01e6088c3d187851156150c29b863b0a6603f42de8151135226d40c6858304e224ec41a8e0115c639142f984fb14ea0ffc565806302a62a240588283179e2f4c1408e8d04f6082401f80f0850703f415d820917ba2f7c4f0827b17d615ca0c6c5370a862c2c3ed883f0319088e29b80fd0b7a088c52a8d171b52413c6ef8b8d0645088e29b854301fa16f44d489b501ea2fbc5858271171a3c945ea83791f920a0a07ac0fd1a72258454889f5193632545ec827b23bd03ce11180f30ac6368c591862908322b942d3806501ea38f4715889b053e1ada079c22301e61442186cb3f000d0b9615f82f3046d0b4e00280e710f90aae4da89a905561b5c024830d0e690aae8e4883f108a039c1de91c90f761b4c39a427b920e0c5a12cc00501ce0b147e8887c84a30bec17b87b88153219c054422386fe0e041be81351be20ec2104c2271b49063648382aa827b1b5c36991c8821f0bdc1324071800e06341118071027a153c4e2820903523e64087817b0206045c2e58b7708fa47744ab8083101e209441185bd01fa3ddc2ff863f18be3184633904f1d1a42b469d834f258a08441de8d1d215607ba104c223027a2714003854f00e20634087817b0206045c0e7860910aa020c10381a711ca25543a1895911f23bc43f287ff0ffa052c0ee8f0f0b521a4c104420781061824103422380e2) (q (ReplayFast.packedGroup 6 0x2ef417689c304da24448cd945f03ce079414981a114aa50ac9d7405d8222069c00180070a9a01c4700887111a6270c18685f115c60bb472281b91ab2264c6cb4025800e2cfc01285bd00ba01fc6178071233629cc001800700fa3acc54d8b27163215ec279806480ff01740038003004a2cfc038807f0c12021c0c283b5129d021e30486070c0616f407e8b3f0a9a270c0418e7301ea29543c287a31a32299c7ac930880ff017400380030a9a00942de80fd167e01c46bb863f030a317c62e894f209e3abc1da867725861d2203ec007000601c400d8eb115a6432c6bb86091245017600380250b7a03f4001854d00e220d470088711102270c0418d771ce6081c75b86030c0e03d406291490f46241c665402580ba001c59f8071004a53ac48b919b16522c8459386551c7e29cc785402580ba001c0018b3f00e2009432a8e590a3a03b42bd8b1b0229009602e85ff000e000c59f8071106a3804438888111a22b8c4e1808300fa2a5c5958a4902963ae4012807f14c22e3a03fc9c314aa35dc68d9425115e332a03ec007167e144202ec00700062cfc03880191cb200e202aca55278622c201cc00b0072245c8cd8e3f14e63acc54d8b191646019201cc00b01da2b84571803916663acc5388a7514e625a426e87e313361484419403995c22a5c7d5401980e2002c754905115322b942ed825480173804a7588d115c601944368b2e800701c400181a91f32002c0bd8319029e36ac00e91791c0a00e452f8e011d6a0b744be92490c6215bc413400b800601c4003800b002b2cfc19e400b800601c4003800b0af204b40ae83f50d69002e00181a900e2002c00a8d3f061a239497d8e0115c6146402e4015800e000c0388b3f00323e640d48da315ca18ac0548014803301c4001800b000e2cfc00c81a91ca201549248a7515a62b2c4a38b1b063e3c5a02ac071000606a4003800b167e394402a816f012200647cc807f06620cbc54c807d184e38fc212896500b63804560852f07f60a642cf405580e2000c0058007167e00640d48e5100aa492453a8ad31596251c54b8b1b02ca40aa02ac0710006002c0038b3f003206a47288f9900fe2a6454b8055205601f471f842512ca2b847008ac10a5e059414c85f280ff3864754407d9f3206a454c8a97084a11647148e0080333e640d4863301a6054420e844306620cbc5218a7109ea12442e883b3043e309c42d8eb28017000c038830d1f3206a400585631b462c8c572862b2182005671e8424801727dc00a800b034606a40d883ff07ee021c1df8acb1d5229d49248e18802b3e641c0837d12d24924a2d8a97165d002e0d18f99035218cc069832f0032054c31382971b46002a001c071000e000c0bd814f1b5603fc6d68ef714be28f475a8d9312d625e44be801d002a01260d3912e803b15e4130401581fa1cec0a585bf002a18fc62f8c5d1b52413c140835b058a3a9c9028441037e40641bc89071ea50056299902b24d5000e0388015034e007400182c2803b069c2bc808a800701f400a800700e22cfc00185a90039000e00a80070006182403e8b3f11ca069c100807f029618fc62f8c5d18c2318c8278eaf1e823a3468d810b0fa20b5452a81eb135226d40b68049038a258203fc015034e01c4299807f011721d40ae925d233613aa03fc53300fa00540d38007000601c459f820100fe16a402e8ae515c6002a03fc6090a8614dc03f904f0296042c0458403089e10f421c8c231d5e03ec6528d1514aa26a44da837917ce31cc16b86950df1022e30485430a6e01fc827810b02962c2c7bd914917d601240458e851ab2009468a8d191e823d6416a80530fb5022e4ae874106364b1203fc14b183a345c22787d129e6295203ec015034e044403e8187036901f603f800700e2021400a81110346069c04585a9167e2394176851119da26747fd945b1e2e01946b9839100fa513a045c0030296001c0388085002a04440d181a70c122cfc31f88e50be2317410d82ed05023abc136847308ea4ebc2008395177a392c7fd837f239901fe00a8007167e14cc08881a300e202140d388e50be20bb42888a9724d633b46b9807d1b6900560038071002a01fc59f89ae80ff01c400a808b01fa001c2de80030c12052c05d8b3f003614cc31f8c5f18ba318c8278eaf1a36110423a947314a9006e0c2887127063aa48cd8a990d01005604580fd000e16f4001860900e22cfc00d863f18be31746308c63209e377c7a08e8d1a36042c9628441226629540f589a9136a31cc5f3807f06ba0b6c41a801480ff052c13288450f46281a00dc0070116000c59f80fd0b7a1824038807f06ba14dc00d8271080644cc0598c0f182e413c09f81451d5e2f5c68b846f057629540dd89a92431006e00380710116000c59f807f06ba14dc2a180fd0b7a182458591491ef6323c00d813f028a36fc33380d71b52413c6ef9205258a1ce43c2871281af2fcc60e8d1714aa26a474283ad24f1006e03880070116000c59f807f06ba2c2c66c85370a863dec8a480fd0b7a182405d8e8514aa345c6908d191b52413c6ef8fc317ca3d6408584410092006c02987850fb6190441f81f7290101fe29980070116000c59f80fd0b7a1824038814b016601fc0d7887502ba09ac13481b903e2035c6d4904f058a110445584e3177a0cd206bc07110ea) (ReplayFast.packedGroup 6 0x1c403c88ab026638042268ae316560a745608c9880f316f407e8a5300f236a48278ddf240a0c8422088cf09dd01e607e8def0c1216f462f8c7f0c7e14dc5858cab0cca233c4898c9b06ee2f642ab82c523be01b411a8e6480e3009400080c1135e0d4c0c38ef10006286c06c816b02a2025c3cd868f0bfe18a470a86fd1b46006445581331c022b8c38f816502a60ffa00cc5bd01fa123c64d8c9517b2319c7ac82c50c7e08d452982310dc100060128003144a2874510836301e603f42de801911561e143d1800114a601c46d4904f1bbe10f403c8603016e2a9c1f3944b04de168a03cc5bd01fa01f462e8c6105023d6403f807900da138415d82251fbd01fe98480bd02cd01f62de80fd0c7e527c29b807d00f201b411892b480fb16f407e807f1616095c03e407f81fa09c420482bb046a0824345800680fb14dc585807d1a721f6c63e8a91107e2e4a038c003144a2874510802506c603cc00c88ab0002294c3d187850b7a03f450d8c7f00e217fc3018607083a23e403e807900da01fc332808b107e1b6a045cccb141645244b9837519363064220407f944228744fc8aa7131a332c69a883f03ee2a44620407da612332c05e8dcd22921b7c1ba87610882454c4b9407198be2f742de863f293e14dc038807900da08ac6978fde80e331fc5ee9309000e332c05e822f22921b7c13880678ed60c12000c003144a054450d8871030a000423f893b129e072431482450b2a124a00cc025000628941b180f30b7a03f400c8871030a000405082cf076a198423f891303920d9c12440198006294c0128a2506c603cc2de8a21143a286c0338bdd18be31fc03e85ff0c76180c303841d00e223e43ea87d900324c2203ec5bd0c7e527c29b8071107e07dc48388510c6e34bc182407181fa477c7e8884480cf03f46d4904f1bbe2e3446780c2804b000c50d8025167e0932012c003143628940128b3f0272379407180a70cba35bc2cc8595175d00960018a25167e37942ba82a4803301b403c8bbb17ba019c5b380190049019e137814104b208941814025988e23541884019907e1f6a00ac6c70e69002e50786370cca0382003d30905a1000e0038071000600940d48f99001605ec18c8d3f22f2019470285c10e7620d4700887510e242ec03e80fd1102422416e8083068a17fc31f8c5f18c236a48278e8d058247d4899823f077a02b40fe92a70fb5002e0128071000e005401281a900e2002c0968019047a2394a5f8e7d041e2a642b8924900cd0066001800700e2002c042802510ea24640c289c314aa345c6ef812d11563e640d480fd167e1094407820f00aa2114703803b130a1afa005c025035201c40058d3f061a239497d8e01051a2b8c28c938a8017000c003854d004a06a40388b3f0402270c041800b01fa16f452a8e731aee345c6908d19209e377c7e18e871eb210f41b283bd07c64c242c4851314cd002e00180250352001c59f82010a9a3e6403f800b25f61094455880f003235dc2d685b90106270c52a8d211f863a1c1f18d1d1fa6015401cc2b3046d006603880251f3206a40058425000e17fc71d801915ca00e2005c071004a06a47288e010016251c57192490bda041a03fc071004a06a41008f990006001c31980d30342002c00c832f25f6396444d82a10156023403a402580e200940bd807f1de2022c059c1af13c9022e0038071004a01fc04586091de205ec03280490b7a03f4001854d0c7e317c62e8c611b52413c7578e8d215a3d6496280b3135e020c1c583bb077a02ec4a788ab1c7e203c8ef40bb906a380411f888103ee334a059c5bd01fa1534304863f18be413c9628c5d1d5e36a4630873b1d4e23a46b4914b0cee47d4162836d184a06fc8248c47028a046c6df88e11b9a2a34615408b822e460a03fc071004a05ec0328007009216f407e800300fe06bc43a829b039e255c45588f9122e24448cd87e510062014045860902962f6c13780a90a6618fc62f8c5d1b52413c75782c50cee35a49988ee881532b3c54d8e1e81170094043c17b00f901fe038802502f6001c024800315f601942df854d0e7603f4844807d0c12052c31f8c5f18ba36a4757832105824cc49a68d2e80fb045c6e94065820636b2012c071004a06bc43a80651de2061c4ab406580e2009443a81af00ca0c3447289ba80cb01c401280850006001c07e85bd167e05644e18a551a2e34846d4904f1bbe2dec33b92c300ca01f44558e3f171a203c063407d800e000c0388025010a2cfc0ac89c314aa34845bd85bd01fa345c82792c30cee01946ef8365217a34547a08c671b5221d40d7895323361f945398eb10a663a7431f85830c0e0a548a4814701910096001800700e20094173807d0b7a2cfc4d78d770bfe182471a8a4d15c6243c7008e3f026501f601281871de2000c0038071167e26bc4fb866b026638fc40780831386153452a8d211a323a1c7ac83e507c60e5402e86090f0e3d3468e8d77098e31d435486df0cce19946ff405d8342036452684950f36106c46240258006001c2a68071004a069c02e8b3f11ca049470289c3010629546908d151a323f0c7438b7b1e823d6416f83e507c6014c984836d06d61bac0328037177a0bfc3b88695248e3b9c334946280cb18243a4405d804a069c003800300e2044402e830d11ca049410d85f112a6))))) (q (q (q (ReplayFast.packedGroup 6 0x36a48278281058a35a433b88f7054d0066003800102f6073c02d8b3b0039003e000817b001d001e02d800102f6000c00280370c12006407f854d0036069c02488e5007e25543a1895922fe271404188f91de21ffc3fe8a27145207742d4863f18ba318414090ad1eb24ebc02e928504fa001a00dc00102f6006407f8037000a016c03080650036409410081990c1d006e07e85bd0a9a182431f8c5f209e4b1463090ad1d1a36a410889c5010607d40fb935900361e148ef40658002006457d4061800a03f401b805b0b7a00040bd801901fe1534304863f18be413c9628c5d0502000c514814b0cee42f422082a720320db40fa876b1b9a0424180405d80ee46da00cc05b000205ec00c8b3b009100fe0d3800102f60624a5f891710b2255a00cc00500b616fc01b8609000603f439d803b1bde422401f854d0c7e317c62e8c611b52413c1408ea706420b149b992c5087a11040df8c4708ba118c1b68309102e334c40a8c2b0032452202dc00105c100fe39d85c9211203f40a58a29144e18242a6863f18be31746d4904f05023a9c19082c526e610f422082a7203206fc623845d06da205c5c8403b800205ec0018a1b029e297a01bc001010d0016000817b00c900060028003006e28940008023030e06bc69b4037800a00040018a1b0c6600ec01b8060807700040028f99035e18cc06983310416083c19783e91a660a2414594bf032a2abc43481a509e6058a002c001035e008c0018005144a061c12f4025830e3bc405940058002008c5a28005000206bc43a803711ca00944a98e9d233629cc2ee403780022cfc01140178e5a1dca002c00100462d140008023035e00140c2825e800b005c0008875000a008c2de80fd035e000c50d89c3167e073c1ae8a1d1442009429985711d3a159470a8ae51c562cb49998a971c7e3c5c2ca8baf012205bc24d83950786019c01d805b1b52413c1318677087a06e427082ba804b000407540178002008c2bc8b3f01d500160008023168a0212000c003000206a47cc800504fe28940c3800b86860252002c001000600145128b450006286c0c381c3035245e470288971c0100160008b451f3206a431980d306620cbc0018a1b085e2ccc45385a51532309c70087e3001a4bec15088de8003000c50d8001034e00140058a251de2061c8ae8955297e208c41088e706962caa005cde501c6029c32e85e51e3a175428f85231ea9000600080031436002c002813901ca029c6f280e30cba13cc2c084db0a3e148c8d380cb165a27ac21580170bcd006e2108e5c80330b1416081bb0211002e0018a1b00160014126400b8002000c50d8a2502a22d1409c8de514960a946d9855b0b320bc42ca83271342469a002cb450003000c00081a705ce012451281b3000a2cfc472803712a6466c539874b1d650016000800305ce28940d98a1b167e28244fb8ced12d100060018025000200141a989af0a9a270c041800b1446182400c88350cd63ae407e85bd054e483c31f401986a6000c50d81331c7e2a644878e8915ca2c0c31a851d159d002e0128005135e0d4c0c38ef10002000c50d80d902d61e6c37e800b003222ac0998e011c521c7499a8ac1090100662de80fd0d1e153450d827b0032123c2ff860719362ccc034803b0d81002e06c81871de2000c50d89f70cd606840998e3f00ba243c07b8485108d00160008025000628941b1800b01fa16f401c800510e2061401f88ab129e091490983ed0035019e5fd8c5f07be18fc1b683690c063a5a01fc025000628941b1800b0b7a03f4000854d144209ec033904f258600fa033c0030002009451283630a9a002c529827b0b7a03f401c8005030a21c45fd8c5f0c7e181c033806300d6238c034cbd918324dcc19088e080cf153488582df06da047a01cc2730f0a0d947e882c08017000c5128001004a002c43883630006286c00d8e59169e313a005c001004a000c51283630a9a288450e89c30106002c3c28069000a16b42dc82b700ce377c03f8c871f863a1c11b92c907c500162a689c3010601f45108a1d144a00146ef854d010601f401c807f18c2321c31f8fc31d0e180c3038071031e332a038cdcd06de4522034c785010601f407c80e7056a311c11b8bbf17fe3dac1f2930900f100e604190ad1eb20f94984807f01ce01e2002c0830a9a2fec62f8c7f07c60f9431f930900f2181c66580050f55002e51281a1001616e42d6854d143a019c6ef8039120a09cc37f88930e6a2b6c3328aa71a9100e64e1808300fa288450e8a250116321c7e18e8700d20f8c46792c90071019e2dc85ad0106270c2a68a21143a28945dd8bdd17f631fc1f183e502424b2431c8665046e1b7c15480668017020c4e1854d144228745128a1b00e236a46ef800b0c06181c04b82d30119025e6d4890504e61bfc15f8893037a11e456d408d80fa022c6438fc305ca47240de883f0f81022e98480bd02ae1cd203ec3bd0666014a005ca1d1442020c4e1854d0c7e317463082811d1a42b47ac83bd07ca4c2442280f901ce01e448282730dfe0afc1828229001501e605e8cf506e101c6041854d17762fec62f8c7f193e0ef41f1863f26120e542ff86030c0e2b240958135002201c44228c9b17b20d6c87882c080e3039c92386df0e5e02f44828772800300940018a1b00023bc41a989af0182) (ReplayFast.packedGroup 6 0x37bc0038197003226ac4db801b12c2279c6568c8d18de34c45478037061e123c38984050d4e1d145ea8f4f182a42f201bc0010e7e000c64d8fc917b230cc1908f4e8037000400589b71356240447e8003003a1cfc07e8def000e065c00c8423080e006c2e1802119360c3c2478709006e009403b806b07b63b9c70791171ef500de0008003080e240407e8bbb177e36a48278c21087613c41e689b900630bec23740258002240447e890308464f3c64b914918f61f6c352866f009636fa010c00100061cfc07e8def08463f0c60c8b7b08760f341eb83d908e204fc8e4401d8002006400580070006038c0d9873f01fa007466e8ddf091e1bf401082e30302036452690810f361e6449086af0d5a35e41e1855f1d810086000800703661cfc00180fd003a33746ef848f1b522e341908ce11a36339c5f28fc3209e3794071800b120627d40108b3d14aa286c5108769004a376c96184010b5238cc5d740258002000c07e873f084625840618f4f0a7607d474c941e8043000400381b30e7e000c07e801d19ba377c247870313ea339c7e1904f1b52006400589ab136e1e3c1ea89e6803b000400381b30e7e3794071842312722cf447c890327d2036400e908080330004001800b000e108c4e18083004a0064018803b006e339c6708fc31d0e346c7b582df14aa035437086e3144642547c28c791ef2008201dc001023a22ac3ab88bf03d22b946b785051e422c6ca144037800200c44e180830846000c75c8939275a23f401b885d0cc628343ed8a551a423f0c7438b7b05be39047a7823905fa113a01bc0010062270c04180190846000c75c80e901f600dc52a8a1f141a1b8c5078c870e263a1c5bd8c8905be1354663860b08060bba01bc001000603ec07480830846348468c8fc31d0e3d6416f80530dc639046238238806300044e180830846000c75c80070e7e03f475b819710ba37bc52a86632292347c74a8939275a4eaa00cc007003200b2012c0010016020c4e18003000e108c0718de503661cfc07e8b3d10ba199400c80d9149a420400e88f9127233746708ddf1a363dac2478a550dc2273c039401d9662062c5728fe122d10066000800301fa1cfc2118903117624e2005c001000e000c2118575033e001439f80fd167a002c01880a128da240c61f89390296289466e8ce11bbe328c68d830f13ea1de43cb8a548017000459e8003000e067c00280fd0e7e15d400580191bde009466e8ce719c236a48278ddf17ca346c18788cf0cc6199c38c92730bfe00dc47e8901003a332c0f5803e806f000c07e8339065a2d9c16b8dbf19562f9c52a825b080e07aa012c0010006001c2ba8b3d001600640cf800501fa1cfc2118939275a23f4012801d006e16a493985ff007e326c64a803b17b23d644ad866510a2360c42e8c7518f601b461c82cd16cd00fe00088fd01fa1cfc187848f0cc628347918a551cf20c9201dcc951bbe3d6468b8a5514464254506833a806f000447e800301fa1cfc211803b193600dc5ec866526e649dc036885c8077000447e80fd0e7e0c3c2478663141a3c8c52a8fb926e500de0008c9b1bbe2f6468b8cc5170e295200ec001000e15d459e800b0032007400140258002001c0cf800508461cfc49c88fd275a15d459e800b0032000c07e89a91d0234f400e8e85017a2b4418787e5037e32543f18c3d14c23dba00ec19f000a15d44e6801b0b5249cc79087f514ea120470e401b800203f439f92c5181e305c7578bd705820bec17c87d08033067c06c8a4d187e4202005c0010006001c0cf800501fa1cfc2ba8423120624e466e8ce71b52377c5f28321061e199c0059273042e17fc00d400b80021cfc00180fd0846240c49c8cdd1bbe0c3c6d48b8d209e2cf400387188007000c76380011686000c76380010006002c21180070276001439f8019021a240c49c8ce11946346c00e814b01ca1ddc17f8d590002108c39f89031272339c5f2814b260e3384651894300162dec7e1828f014a01dc64b401d8002179c09d8de522d213641854019800e04ec00280030016270c00c801d01ca00946708d1b14a90096000800b0006001c00c801d02760014072808313861cfc2118939275a23e447e8a090a222c7c52a89850bfe348468c8b7b1eb21b8402980431b8d00762f3813b1bca036452688f322d10066000800b0106270c003813b000a1cfc2118903127233746738ce11b523f0c5f28f6b23d24f3c42893dd1a5e00642ff8de50037052c80c40198002002c21193cf027600148f4873f0006179c8b486570b0614cc1a091c901ce0b02007c001084601ac3bd400b8002002c00182e11686190c2ba8f2114ea27dc701400b80063b1c003cb490001001608e9128800700046838b410003000c50d800102f6001c0d48f9912aa255c002867b2362078c43a8899165640445558a5f114a040a002c00102f6001c0d48f9912ae25540018a1b000a2ddc4118b0716550016000817b000e002c59d8005000205ec003800b0b7e00ec2a681a91f32255445589570006286c69f8e0101fa17e416e88990bfe4924595863f158a2b0430e4007800205ec02d8007039e2cec00c8005000e003c07e805b006e00040bd81cf0b7e182410c88ab035e000c43a802512ae28a40a588f9122e24448cd8bdb0fca200c402826f015214cc31f8c5f18ba)) (q (ReplayFast.packedGroup 6 0x3c0018007029e00642d485bd0b7e2b6409782cb1ffe49240188563004a368a00cc001000e053c0018019025e015c5a082cb1ffe492401885631b463894012c28b1256067200ecfff0061006600084230016003c39f80fd127233746ef89c700021cfc07e8423127233746d482c1240a0c846ef904f0006004600080fd0e7e1104187802b12ea1d42007ce630001002e000881d0002000c49480268007000400582e1168e000c47c800b003a3a8c00c82e1004a3ffc5958b3315ca18d428e8db88007000400e80110016003c3ab8043009a00040fb800f0eb61cfc00582e10022153400180190c1200dc39e802d027e05145df8e8d17fe3184a4f863f0b560a1477d8bc706d613541cb83dc80870004005801d001e1d5c3ad878d00220b840018c3b15a2332c5e3804b0b564cb4021804d80c6020c3074043800207d4007875b0e7e002c17080110a9a00643048043071e00b2025c00b05c200442a680030032182402d40438002004400582e10032182421181f523824f3a007c001003a002c17080110a9a108c01080831272339c7e1823f03ee000400582e10022153400e80210106108c49c8ce71f86090400c860900060e2c633949f279e18fc9968f851ef231e46708f6b001e051478f402180022d04382809b1af1003e000801d00160b84008854d000600643048423010624e42c78cdd19ce33846ef8fc317ca319c7b5800f04820c1c31f817d265a277c4c0401d8086000400e800b00220094010873f1ffe4e4c45582e1003218240bb906502961534211880f03ee433c3f18bdf05022b8c7468c5d13f608ec31f8eb5037216a459588a122760204175404380020064211800b05c2000c008854d00863aec010875b0f1a052c481860918722b446658d3100924cb40fa8397077218445ef8a290095010e000804300421cfc3c680190296002c17080110a9a000c3048423009a07dc867803717ba2f7c140807700d60f648278e8d18ba10ec11d949f080a3d42026c00100421d6c3c6890300160b84008854d000600643048ad119960134996805b8c7e012462e82810659013600080210f1a1d6c61c8d310032052c481800b05c200442a6860903ea0e5c1dc861117be261c025ca8f1855012631f8c5f209e042c33b8ee680870004010875b0e7e1e34481800b05c200442a680030032182421180e901f6311c1dc8bdf05023a3462e800f0476527c7a84021800200640a5890300160b84008854d00061824211893919ba339c6ef8fc317ca319c0078307061218fc0fa85bd0b564cb477e87230522000200ec0010032052c481800b05c200442a680030c12108c04180210f1a1d6c00e8037199600fc75c932d0c7e317c630904f215a4b149ac403f937a26c401940378002002c17080110a9a0064304842303ee433c8de823e806700043ad878d19962b446e68943144e329c5bd92368043000400880830032052c481800b05c215343048423127233746738ddf1f862f940078241060e433c0be88b08023002c0a78011003705d477b401180220004005814f05c205dc8324011800200640a5800b029e0a1c17080030c12006c45587570f1a1cfc3ad903105963ffc00e80310a66158c6d18e250b06177452b8df5004229cc4c2859d217200cc0b8817307f20bac1ca81b903da004401b84050e0611b460e8c231bbe32945f187391286433c05e40378002108c7e28c471fb22f7a018c11900010076000875b0f1a052c00582e1000603a407d8731188e0ee45f08ca30ee61a54795401b8002052c00582e100061824211893919ba339c6ef8be516f6319c184832d219e527c0fa88b101d203ec3c492bd23c10066000800b05c200642a680250592020c1af8349003a00c401b875b0f1a22ac481801b1ffe000c51e80210bfe18bc3148e151c4a29d478b8acb15c613dc06d817305d609b4151802d016207d40fb8c4719964cb4888403780021d6c3c68003084603a407d8733188e1b8c199823e806300040058019004a0b241af8349003a1d6c3c688ab1206020c00d8fff05c215340018a3d137a26c401085ff0c5e18a470a8e2509be29d41c48acb15aa2b8c27b80db02e60bac13682a3016200b40fa81f703e6311c66587bb087e03ec9968dcd22921ce42058c37192100b60008423047e46f4182402180022cb45998ae3160224bc40f8eb2803b007401040258002002c5a082e080430004041800b05c215340018423120624e46738ce111763f0c7438f6b01d203ec9e7804d07c50076000800b05c215340018a3d022e108c52f817502ee041404189b119ba339c6ef8fc31d0e319c00793cf10fa03a407d87231dce2fd499683af0c7e0f741b4944a8037000400582e1000600642a68b4105920d7c041890315690066000800300162074170400b80022d0c0038019003a002c01682bc8017000400e80030016001c211873f01fa065c6f7801b1272339c6708fc31a3629540108405080e279c14783d5192d006e00080030016007439f80fd1bde001c0cb801911fa240400d8a551a2e34846d4904f1bbe3f0c5bd830f091e0094018806b117a09bc192860d025100c6000890111fa000c07e873f0846325c7d481bf0fb5009600080030e7e0c8448080fd1bde257c4ae84070e1213c421d802513720f2c018401b8002240447e89030006002c00e873f01fa) (ReplayFast.packedGroup 6 0x2d0401081c31ffe4cd45958ae10e4e02ac066814c803b00045a38001004a0064001800f0b7e00745a48fff004d00760008025001e16fc005854d0846020c00e8031005a2efc6518bff18423dac06a80370c0a0e5c7a683dd13620dac218846d08de050c0a48a271e9100de00084230016020c06a875b0f1a00942db85ab265a3d3c66588ff0d220e1c36e89b10e5a25845138770805b0004018875b0f1a22ac003800f004a16fc2db801d0016020c2d48003003204bc2a68423048208fc0dc82ed01ba00b41cb81fd199639047298df51a560f744c28a6b17f630045548ddf140a2862016c001003200c4012800b0a9a020c21182410eb61e3400785bf0b5616dc00e932d1e9e00b47c28d4d190e3d640ea8add1d0e0dac02e83dd137a46ac3808a27080e2762018c001001e00942df85ab0b6e007400580830a9a108c0188bbb177e3a346ef8bff19be24e485388fb006e198c6659149072e3d341ee89b1086a224201bc0010846002c0418031177e3dac06a8bbb1bbe003c01285bf0b5616dc00e8037076e1cd2018c001004a003c2db86390b7e00740058083003215342118241047e00c41cb81fd03f200dc3338e411ef223ec5d1893905ae339c2028143250d00de0008025001e18e42df801d0016020c2a68423006e24e401e8c8719361b743af8734807b3a1c5bd838d07ba1dbc218846c806f00040058083084633746738ce11bbe0e347b587350ec21b72018c0010016020c2a68423047e0904012800f0b5616dc31c85bf003a0064001932d005a3e1463f8c871eb23de46ef8b7b19be1cd449c90a70ece1d947e98474803b000c00c812f000e3ffc00e402580022d1c00080070032000c01287571ffe009c0008003003204bc003800f004a1d5c7ff801d0eb61e34005854d0846020c018839725be318474690ad047e09041ee81fd1ca500c600080251266002c0418003003204bc003800f0eae3ffc00e875b0f1a153421180310c7e317c630904f1d1a3d6411f8241006e1a4401e40378032002c2a6800315a23f5c72980428063000401289330016020c0018019025e001c00787571ffe00743ad878d0a9a00dc1b48045008e2eec5df904f17fe00c2023c0010016003c1b480251266020c0018019025e001c3ab8fff003a1534211823f048207ec0e0804718fe321c8278e870061011e00086910016020c21180d5070e1b744d8872d0e6611046078f41049e11ac3b940458002002c041854d0006108c56880431fae1cf45df8ca317fe3dac1ee80d508ce119400840438002002c041842307321a540a483dd17f230047a08a050ef2250c06a86e1130e247201bc001000600640978007001e00943ab8fff003a180400580830eb61e34211914919961a4401b8bbb177e413c7b5803d870e1b744d88733054d00de000860122923e14005808300321534211823f048200b40fd81d518fe321c391836b209e3a1c5c58436804b0004003801900062d047ff8025004f146c013924914ea2ae40688eb2804f2cbc5998ae328223ad2012c001000600640978007001e2d047ff801d001615342118083006e24e4853802711f617fc924863f09be31746308eaf1d1a3d641208e410dba1db43b590f7269a009201bc00b0106153466e8ce719c2413c7e18e8718ce3dac31f92df0c0200b41b4803185ea0f72016c0010016020c00c854d00060e148a440278002001c5a08fff084624e447c90671665009600091491f0a2ed40058083003215340018423047e011c7e98c7f190e377c7438b7b07ba10cc238401d800618cc0698a3d022e3d845648e1b09ea02bc2958328803300045a38001003200742de8b4900890076000801900061cfc0038ea302ea070c37e815f125a4184347800b008a03f42a68423168200841af8083003a17fc31f8c5f18c231946d4904f1bbe3a347ac8e9505824b1439b823f0dc224e44458819136202f200ecb3116663e7457186c1001a1c9a00cc001168e00040038b412012000400580190e7e1534001800f01fa00740128cdd19ce36a48278c67240a0c84662863f25be18048a48c6f1dfa017c1a68672804b000407e800b0e7e15340018423269e429c0138bbb18be009496f81bd06420da41a2803d17aa01dc0358bb3182a4a22013c0010e7e429c00e80fd1b523314385401d800203f4005873f0a9a108c0418345003a33746738ce1209e3a1c6338f6b258a18fc96f80d50c023d3c7f58860803b0004005873f0846020c1a280fd0a9a000c9a790a7004a36a48278cc520ba0b0200cc0011682001c39f800b0a9a000c211863301a6045c51e82c91d8e2b2404180fd0b7a0d1400c88f9127233746738da91f86319c160823f0c7e162c28a40198cea37d2005c0010006002c09b8267033e189432e8b390ae9002e0008b47001500463bc89431f11002e000800b1692053c00d400b8002003c00c88f9001616f42df8b490021002e000801911f2001c0058b410023053c001805705963ffc9248031165e2b946d1400b8002002c0078007029e006447f88fb0006108c39f80fd168241940bb801d0022133c0de832117a62f547468fc923ee090411d803d00da2ecc7738fd70e06198c39b4011800203f439f8003004a36a48278ddf240a004416040258002000c2118bbb18be18fc300860518523d3c5d8833f0fb50076299801c8033))) (q (q (ReplayFast.packedGroup 6 0x4e22011c0030016006c0b080190a6600840118025800621dc0bb9383219609ac58886fa80470004002800b0036002400c8533001a150429a8cdd001e03f42de873f271218ec01282c517aa3f2460a83730002004c42186630045009600280010006337439f93890016006c00480190a66003400980210a8205840dc826b106a4d3c9f680228043001400180010016006c00480190a6600342a0800f01fa16f439f8063013e069405880210c02100c0128da9209e377c16082c5086e09e41b583d70792009c7f783ab2711009e0008003001e03f439f88430cc63b5c39b8c8716f6343a012c00100060014004800f0042100c30081a50162002c00d80190a66003407e85bd0e7e30740128bd51f9230544fa84371bb60dac1e48b80804b00140008003013e1cfc66e938900120084300858300c6002c00d80190a6600342a0800f01fa16f416082c504f24fb401188351da1008e002800119ba31fc60e85410a6a003c39f89390dc61b743b583a2804300040028003013e002c00d8009003214cc00685410a6a003c07e85bd0e7e452477e80211b52017c04782c48043001400080030016006c00480190a6600342a0853522922ed40d280b1013e003c07e85bd0e7e33749c4820500420b145e78bd3148a36fc1cc81492149008600080050006027c39f800b0036002400c8533001a150429a91490042210c7c2800f01fa16f493f8c4d003e244a010c003000a000439f800b0036002400c8533001a150429a9149013e337431d938918fe30740d280b100c6003c07e85bd12724d3c7f38ccb17aa198c7e486e30e6e1d941d1400d800a000c0b0815d029e0b2c73683fd04ba492423b8675041608341e240098006006c005800f022e28f431980d31592008400c809915362a5c47783c3019e002400681268043000c2bc80030c6628f408b80d31ec2057404e922307fe00bc819401b8002000c002800f01fa16f4005801b0c121a740ae8579029e0ffc1b38021209a18fa010c0010006001400780fd0b7a1cfc00d869d0af2002c0a7815d07fe0064736819300420b141b386091206052c5ed827109ca156428783b920962f72010c0050002000c00785bd0d3a0574481873f179e36a41408cdd077224e40f88232803700040028019001e03f42de873f00160b24675801b04f6007426f802119ba339c66d8da9209e377c63382c126e627d431f860705ee0bcca258c09082e376c21b891d24fa0e8485240218002000c00c801d0ae21cfc4818939106a2b4a00ec00300163854091401b800a000c000800f0016006467582c901fa16f439f85410a6a004c00d8cdd19c236a48278ddf1ed60b149b9835713ea3dec8a48c091f0a105c21b836b07ae31344218ed6803700140008003001600640078ceb0a6a150416489030e7e4eb449c88351086006c2c18ed08037001400780fd0b7a452401c8cca803306ac000400f801e0012008c94326720042003c00303b6001a005c00116920012003c00303ae11dc0d69202800b008c001c007000a000c080801a800700045a180010006001449680070c4a04dc0af832f0052002c1458d6f167a4882005c001000e00140148003125a04dc312815f06622cf4005818109162cbc5988d9d184e12640448de88017000400180070c4a04dc0028029125a09fc451837b01fa1cfc005815f065e09b419881f10106270c52a8d171a4236a47e182c10e7a16a46e540058002000c0038625026e001400e8019020248e200ec0050006001c312813700160064080801d22fa00840bb903080430004211873f0006001c3128019020204dc32e800b000a3ccc27985810a4614847bb88f9127233746ef801d01fa27d48be8cdf1a7633847b58ce71f8611dc3f28553010627141c38ff30c6e1cf406a81ee803b000400180070c4a00640808137000a3ccc59c85e6803300045a18005800e00140108007000a00a400c800306f6007423b80250bd223ac0f44025967a000200ec01d004900860008029167a122a00ec00700060a341458d791ade1a8200cc001000e000c1bd800b0052108c39f80fd0032008400e88f9127233746708da9209e377c68d82c1258a0d946ac802b1dfa279a00ec001000a001c0148b3d0916367400e402180020064003800306f603f439f800b000a00a43128137084616a42d885c31b96007447c847712721f9466e8ce719c2377c7e18d1b061e123c4fa8d59135626dc14789e70f763d3c63781fd0ce601dc11f401d8002001c014800300322cf431281370cb235bc5728b2f04262cc200cc00700060dec09b80d301c6029c0ff8d6b1ade165c01040058002001c001837b0c4a04dc00584230106006408082d91e66001432e87570b9203f42998d6f0b0616542cb8599003a009447c893919ba339c45d904f1bbe3f0c74389b100821cf40fc887c804b000c0038625026e0552010c003000e04dc31282c7015e196c004804f024e01d200ec0070202000c0698a3d18350066000800b0106001c001837b0846270c00c803b036628946ac8d171a4234646ef8e871eb23d3416f86e10dc6214431b80d5070e014c34992bd141622740748723087e45246e68ad719850066000800b1386020c00184230e7e03f445d885d12524d3c8538a0d1ab206dc02a400780022d1c000800b000600740af892d003204bc00381751d46) (ReplayFast.packedGroup 6 0x746ef801f0296240c011806f00f6282c39a86d50d963d0c49c4023800a00040068013001e16fc00d85ab0b6e005c00e8ddf003e18240a5890300461bbc3338665004a329c7a08be51d0e2dec66d93af209224e413e8a270da64a12012c0010dfe052c481894300220b543b98d4914521a5456d92811125008e0008003000a0034009800f0b7e006c2d585b7002e00746ef801f0c12052c481800915a23a846658ba31a464cb40e88a6b072e00840088ca719422f941c68a45275e3b845138a29250100864de836d12ed007e0008005001e16dc2d5814b120600243eb88430cc624e439a8ce719c21c0c5f28ca31ed64ebc1428bc717924a74008807b01a9007600280010296240c007800917ba2fec64f8cdd275e250c9c48939108622b43b986cd0d9e0d5200bc63d0009004e001800d0016002409880191ffe004c00ac09f10ee05dc9c9940d03b205e4174401380020014006800f1206006400d814b002a1e343ad8017209e007462e8c6118c60a047578f411eb20ee49d78013003e1a4413282030ee628a439882a6803f0014304814b001e0024568896d1cc20122009c0050006000400d800d0c12052c00780130a6a150401090e908060e1c1e8846c803b0014000800d001e240c00c801b002a005c8278609029618fc49b8013003a100c00f8691004610dc1e483d708da2b9c1c340238e621ccc788401f800a00043ad878d0c12052c481800f007e10f400780e901f6007a00ec001000a003400789030032006c304863f00260054a5892df002e413c3ad80092292008477e8be1275e042c1424017800a000c000875b0f1a18240a58903001e2f7460e8c5f18fe327c1dc92df0c7e52c4874893700261a4400b86dc802b0014006800f0032006c304814b003a413c00a8ce719c22dec63392df0c7e52c4009802108062ada010c0011ed6328c00d800d0296240c0078f7b1e9e004469689bd06da03543f48a6b12ed005600080050006003400789030032006c00e8ddf0c12052c00493891272210c0108c5d05023abc7a083b9275e005437f88ad09a6272200ac0150ee500860008005120624e441a800d0032002c7ff8312803f000400286090296240c00787db15a22d9c1cc8e61183e308c8568ca507c20db4008401d800a000400186090296240c0078bdd183a317c64f8cdd07724ebc96f94b1271224e44218fbf21d1006e0028003001600247ff800f02ba15e40a783ff0596387484c8393161e0872006c0190006002c7ff801d0ae250a2004c00500022d1c0008003001e03f439f800b0046377c004809f10ee05dc3224009800a0004001800f01fa16f439f80231b520b141608ddf209e0024012800b003600640068021004e007c26984d10c02100c13c82750c7e22346128c5d18ca3abc74a8d0f27124fb439b401f800a0004013800f01fa16f439f80231b520b148278009004a002c00d8019001a008400f84cf06d2071c21b8405184a00a45fc8c01215a3d0474a8c61271218fc7f386ff11f6117a014c3df07ba26c40378f48803f00040028003001e03f42de873f004636a416280090036007c30280a32291007e000800500120094013801f123a28a4005801b003200344d891ab0042003c2de873f0c7e31746308c651d5e42b474a938900520f7c9a6933106d60d4200fc001000a000c00780fd0b7a1cfc0118da9058a006c5d48bc900be198c00f81d28047001400180210032003c00585bd18be18fc2ff802315da419c7804023800a00040048021001e16f462f863f0c02002c00d8019001a4b7c66e8bfb004a03f439f9389004e008c5e78bd5182a00a41b48437080a116c1ef83dd136201bc03d8f4880533dec61491ab123a34c44d88a290d262a4c65d4023800200140138cdd0e7e4e2400480250016006c00c800d001e03f42de82c1058a008c0e581c700520e6c612891d04ee2b42014c0050002003c07e85bd0e7e0b1401181cb0016006c0048019001a0da40138cdd27122fec012802107be0f744d886d9123a4d3c5684023800a009c0048021001e16f462f863f0c020094005801b003200348d58022804f0004002800b0036002400c800d001e03f42de873f0459008e00280010006008c01380090042003c2de8c5f0c7e1804005801b0032003496f91491f0a03f439f82c519ba4e245fd8029108649fc626807b07b900a600280030002006474e8ae50e7e003c2de80fd058200240108c5f0c7e1804005801b001a4b7c66e8c1d269e24e47f389d311f2050c10a8a1b08e1009e00280030002006c0b08021001e16f40048c5f0c7e17fc39f80fd058209b45fe82c5037218040058019001a4b7c66e8c1d004a09ac71088351172082c106934f124a2b8c4e98b310486286c75a847112d646aa012c001000a003c07e85bd0e7e27d48a992c480470004002800319ba1cfc9c480090042003c2de8c5f0c7e1804005801b0032003496f8bfb01fa018c0d280b1264226c40118bd51f9230544fa93cb079a0bd2011c001000a000c0d28093016218042ff81610e7e0b047f3826d110207345fe824b28d1003600185790019008600280030002006400780090036058407e85bd0e7e002c299800d0a6a150401080250026008c6d4904f1bbe0b0416281b904d620d445c8881111a274c05c84370c0209d41eb83c91dae009c7ac8fef19be)) (q (ReplayFast.packedGroup 4 0x2c00b80090032297c0068169000e000400f8ae304290036003800b00120064000800380060032003c00b002e0064000800500262b9410a40038016001400c8015003a37d43f1899f15c6001c01a4001800e00040018ef28043000ca83401f80064ed200ec0032679006e0038e88802f001c7514015800639b2009c0031d390046003815a801f001c0af400d800e4182004c00702e900160028b470001001e0008005168e00140008009001a2d040018007022604c402880b504a6492426e88b9017e24ac7cd400d800a000c006800b001204c400780130b7e3ffc00a8001000a000c00780130b7e006c00580091ffe16dc2d5800d0c12052c481801d0f1a005c00f8023106e1a44008839704060ee43088be1144e328c5ff8c211ed642643b9846d14c21cb4381843100421b7403d8028802300340078f4f1ef634b453580210022329c5bd9237144e4ce2011c001000a1d6c3c6800f0b6e16fc006800b1d42348c535802100b200ca00fc001000a1d6c00785b70b5618240a5890300122f7460e8c9f07724ebc0118691003d008e000875b0f1a161c4b686a2803b0004002800f002616ac006814b1206002400e87d9275a1a446738ce117ca328c1dc93af003f1dcc1018703055e4cb200ec00500020034009800f0b7e006c2d585b7002e) (q (ReplayFast.packedGroup 1 0x6452f80010322000a002c007000a002c00b80090032297c006816900222b8c010401180260034008800b002e00640008005003640441104013800a) (ReplayFast.packedGroup 0 0x20034002800e8003001c00580170012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700168 : (runProg 6 (evenMask 217) (s700168,get4 s700168 0) p700168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  intro h16 h24 h40 h63 h64 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s700168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u105 Z2148 105),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z530,(R u118 Z2774 118),Z530,Z530⟩,⟨Z1042,Z3514,Z1042,Z1042⟩,Z1555⟩,⟨⟨Z160,Z2276,Z160,Z160⟩,⟨(R Z639 u9 9),(R Z2993 u121 121),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1183,Z3654,Z1183,Z1183⟩,Z1754⟩,⟨⟨Z276,Z2389,Z276,Z276⟩,⟨(R Z745 u16 16),(R u118 Z3189 118),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u89 Z1322 89),Z3789,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1874⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R u113 Z2557 113),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z922,Z3342,Z922,Z922⟩,⟨Z1444,Z3915,Z1444,Z1444⟩,Z2012⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u105 Z2198 105),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z564 u73 73),Z2793,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1078,Z3540,Z1078,Z1078⟩,Z1587⟩,⟨⟨Z186,(R u105 Z2315 105),Z186,Z186⟩,⟨(R Z669 u73 73),Z3035,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1230,Z3683,Z1230,Z1230⟩,Z1784⟩,⟨⟨Z295,(R u127 Z2422 127),Z295,Z295⟩,⟨Z765,(R u127 Z3253 127),Z765,Z765⟩,⟨(R u89 Z1370 89),Z3832,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1913⟩,⟨⟨Z394,(R u113 Z2616 113),Z394,Z394⟩,⟨Z946,Z3399,Z946,Z946⟩,(R u89 Z1490 89),Z2057⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2233,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z591 u16 16),(R u127 Z2827 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1121 u24 24) u54 54),Z3578,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,Z1633⟩,⟨⟨(R u1 Z212 1),Z2345,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z695 u16 16),Z3081,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1246,Z3721,Z1246,Z1246⟩,(R Z1815 u97 97)⟩,⟨⟨Z315,Z2466,Z315,Z315⟩,⟨Z810,(R u64 Z3280 64),Z810,Z810⟩,⟨Z1405,Z3865,Z1405,Z1405⟩,(R u118 Z1953 118)⟩,⟨⟨Z473,Z2646,Z473,Z473⟩,⟨(R Z985 u81 81),Z3437,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1516,Z2073⟩⟩,⟨⟨⟨Z139,Z2258,Z139,Z139⟩,⟨Z612,Z2946,Z612,Z612⟩,⟨Z1163,Z3616,Z1163,Z1163⟩,Z1712⟩,⟨⟨Z250,Z2369,Z250,Z250⟩,⟨Z717,(R u127 Z3133 127),Z717,Z717⟩,⟨(R u25 Z1289 25),Z3761,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R Z1843 u40 40)⟩,⟨⟨Z336,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z336,Z336⟩,⟨Z826,Z3324,Z826,Z826⟩,⟨Z1428,Z3891,Z1428,Z1428⟩,Z1989⟩,⟨⟨Z501,(R u118 (R u113 Z2714 113) 118),Z501,Z501⟩,⟨(R Z1012 u24 24),Z3464,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1538,(R u105 Z2106 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u105 Z2152 105),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z538 u9 9),(R u118 Z2778 118),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1050,Z3522,Z1050,Z1050⟩,Z1561⟩,⟨⟨Z174,(R u41 Z2287 41),Z174,Z174⟩,⟨Z646,Z2999,Z646,Z646⟩,⟨Z1189,Z3665,Z1189,Z1189⟩,(R Z1761 u97 97)⟩,⟨⟨Z283,(R Z2403 u63 63),Z283,Z283⟩,⟨(R Z749 u16 16),(R u118 Z3193 118),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1341,Z3794,Z1341,Z1341⟩,Z1881⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R u49 Z2578 49),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z926,Z3361,Z926,Z926⟩,(R u25 Z1458 25),Z2016⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u105 Z2208 105),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z569,Z2806,Z569,Z569⟩,⟨(R Z1091 u81 81),Z3555,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u127 Z1594 127)⟩,⟨⟨Z190,Z2326,Z190,Z190⟩,⟨Z677,Z3045,Z677,Z677⟩,⟨Z1234,Z3697,Z1234,Z1234⟩,(R Z1791 u33 33)⟩,⟨⟨Z299,Z2426,Z299,Z299⟩,⟨Z771,(R u127 Z3257 127),Z771,Z771⟩,⟨(R u89 Z1380 89),Z3847,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1923 u97 97)⟩,⟨⟨Z398,Z2634,Z398,Z398⟩,⟨Z956,Z3417,Z956,Z956⟩,Z1500,Z2061⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2237,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z598,(R u127 Z2831 127),Z598,Z598⟩,⟨(R u118 Z1130 118),Z3586,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1638⟩,⟨⟨(R u65 Z225 65),Z2349,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z699,(R (R Z3099 u116 116) u128 128),Z699,Z699⟩,⟨Z1250,Z3735,Z1250,Z1250⟩,Z1821⟩,⟨⟨Z319,Z2474,Z319,Z319⟩,⟨Z814,(R u64 Z3284 64),Z814,Z814⟩,⟨Z1409,Z3870,Z1409,Z1409⟩,Z1959⟩,⟨⟨Z477,Z2651,Z477,Z477⟩,⟨Z991,Z3446,Z991,Z991⟩,Z1520,Z2077⟩⟩,⟨⟨⟨Z148,Z2262,Z148,Z148⟩,⟨Z616,(R Z2968 u57 57),Z616,Z616⟩,⟨Z1167,Z3620,Z1167,Z1167⟩,Z1727⟩,⟨⟨Z257,Z2373,Z257,Z257⟩,⟨Z721,Z3140,Z721,Z721⟩,⟨(R u25 Z1293 25),Z3765,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1849⟩,⟨⟨Z343,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z343,Z343⟩,⟨Z894,Z3328,Z894,Z894⟩,⟨Z1432,Z3897,Z1432,Z1432⟩,Z1993⟩,⟨⟨(R Z507 u73 73),(R u113 Z2724 113),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1018,Z3491,Z1018,Z1018⟩,Z1542,(R u41 Z2120 41)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u41 Z2172 41),Z35,Z35⟩,⟨Z546,(R u118 Z2782 118),Z546,Z546⟩,⟨Z1057,Z3528,Z1057,Z1057⟩,(R Z1576 u63 63)⟩,⟨⟨Z178,(R u41 Z2295 41),Z178,Z178⟩,⟨Z653,(R (R Z3021 u57 57) u63 63),Z653,Z653⟩,⟨Z1195,Z3671,Z1195,Z1195⟩,Z1770⟩,⟨⟨Z287,(R u127 Z2411 127),Z287,Z287⟩,⟨Z755,Z3203,Z755,Z755⟩,⟨(R u25 Z1345 25),Z3821,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1896 u33 33)⟩,⟨⟨Z385,(R u49 Z2588 49),Z385,Z385⟩,⟨(R Z933 u81 81),Z3370,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1471,Z2021⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u105 Z2212 105),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z579,Z2816,Z579,Z579⟩,⟨Z1100,Z3561,Z1100,Z1100⟩,(R u127 Z1598 127)⟩,⟨⟨Z194,Z2337,Z194,Z194⟩,⟨Z681,Z3060,Z681,Z681⟩,⟨Z1238,Z3704,Z1238,Z1238⟩,Z1799⟩,⟨⟨Z304,Z2435,Z304,Z304⟩,⟨Z775,(R (R u127 Z3261 127) u128 128),Z775,Z775⟩,⟨Z1392,Z3852,Z1392,Z1392⟩,Z1933⟩,⟨⟨Z402,Z2638,Z402,Z402⟩,⟨Z967,Z3424,Z967,Z967⟩,Z1508,Z2065⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2241,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z603,Z2840,Z603,Z603⟩,⟨(R u118 Z1137 118),Z3598,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1646⟩,⟨⟨(R u65 Z232 65),Z2358,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z705,(R (R Z3103 u116 116) u128 128),Z705,Z705⟩,⟨(R u25 Z1257 25),Z3752,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1828⟩,⟨⟨Z328,Z2483,Z328,Z328⟩,⟨Z818,(R u64 (R Z3289 u63 63) 64),Z818,Z818⟩,⟨Z1413,Z3875,Z1413,Z1413⟩,(R u118 Z1966 118)⟩,⟨⟨(R Z482 u9 9),(R u49 Z2694 49),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z998,Z3452,Z998,Z998⟩,Z1525,Z2081⟩⟩,⟨⟨⟨Z152,Z2266,Z152,Z152⟩,⟨Z621,Z2983,Z621,Z621⟩,⟨(R Z1171 u24 24),Z3641,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1731⟩,⟨⟨Z261,Z2377,Z261,Z261⟩,⟨Z735,(R u127 Z3147 127),Z735,Z735⟩,⟨Z1314,Z3773,Z1314,Z1314⟩,(R Z1865 u116 116)⟩,⟨⟨Z347,(R u49 Z2526 49),Z347,Z347⟩,⟨Z899,Z3333,Z899,Z899⟩,⟨Z1436,Z3903,Z1436,Z1436⟩,(R Z1998 u40 40)⟩,⟨⟨Z512,(R u118 Z2763 118),Z512,Z512⟩,⟨Z1029,Z3500,Z1029,Z1029⟩,Z1546,(R u41 Z2125 41)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u41 Z2183 41),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z557,(R u118 Z2786 118),Z557,Z557⟩,⟨Z1070,Z3534,Z1070,Z1070⟩,(R u127 Z1583 127)⟩,⟨⟨Z182,(R u105 Z2308 105),Z182,Z182⟩,⟨Z660,(R u127 Z3031 127),Z660,Z660⟩,⟨Z1199,Z3677,Z1199,Z1199⟩,Z1774⟩,⟨⟨Z291,Z2415,Z291,Z291⟩,⟨Z761,(R u127 Z3249 127),Z761,Z761⟩,⟨(R u25 Z1357 25),Z3828,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1901⟩,⟨⟨Z389,(R u113 Z2612 113),Z389,Z389⟩,⟨Z942,Z3393,Z942,Z942⟩,(R u89 Z1480 89),Z2026⟩⟩,⟨⟨⟨Z87,Z2229,Z87,Z87⟩,⟨(R Z587 u16 16),Z2820,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1117 u24 24) u54 54),Z3572,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,(R u64 Z1610 64)⟩,⟨⟨(R u1 Z205 1),Z2341,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z691,(R u64 Z3069 64),Z691,Z691⟩,⟨Z1242,Z3712,Z1242,Z1242⟩,Z1809⟩,⟨⟨Z308,(R (R Z2457 u16 16) u40 40),Z308,Z308⟩,⟨Z806,(R u64 Z3276 64),Z806,Z806⟩,⟨Z1401,Z3857,Z1401,Z1401⟩,(R (R Z1947 u40 40) u54 54)⟩,⟨⟨Z459,Z2642,Z459,Z459⟩,⟨Z972,Z3432,Z972,Z972⟩,Z1512,Z2069⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2254,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z608,(R u118 Z2870 118),Z608,Z608⟩,⟨Z1148,Z3611,Z1148,Z1148⟩,(R Z1655 u128 128)⟩,⟨⟨(R u65 Z239 65),Z2365,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z711,(R (R Z3126 u57 57) u63 63),Z711,Z711⟩,⟨(R u89 Z1273 89),Z3757,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1838⟩,⟨⟨Z332,(R Z2487 u128 128),Z332,Z332⟩,⟨Z822,Z3320,Z822,Z822⟩,⟨Z1418,Z3887,Z1418,Z1418⟩,(R u118 Z1970 118)⟩,⟨⟨Z497,(R Z2705 u54 54),Z497,Z497⟩,⟨Z1005,Z3458,Z1005,Z1005⟩,Z1534,(R u41 Z2090 41)⟩⟩,⟨⟨⟨Z156,Z2270,Z156,Z156⟩,⟨Z628,Z2987,Z628,Z628⟩,⟨Z1178,Z3649,Z1178,Z1178⟩,Z1750⟩,⟨⟨Z265,Z2382,Z265,Z265⟩,⟨Z739,Z3168,Z739,Z739⟩,⟨(R u89 Z1318 89),Z3782,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1869 u116 116)⟩,⟨⟨Z352,(R u118 (R u113 Z2553 113) 118),Z352,Z352⟩,⟨(R Z907 u17 17),Z3338,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1440,Z3909,Z1440,Z1440⟩,(R Z2002 u40 40)⟩,⟨⟨Z520,(R u118 Z2770 118),Z520,Z520⟩,⟨(R Z1038 u116 116),Z3508,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1550,(R u105 Z2144 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u105 Z2149 105),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z531,(R u118 Z2775 118),Z531,Z531⟩,⟨Z1044,Z3515,Z1044,Z1044⟩,Z1556⟩,⟨⟨Z161,(R u41 Z2277 41),Z161,Z161⟩,⟨(R Z640 u9 9),(R Z2994 u121 121),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1184,Z3656,Z1184,Z1184⟩,Z1755⟩,⟨⟨Z277,Z2391,Z277,Z277⟩,⟨(R Z746 u16 16),Z3190,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u89 Z1323 89),Z3791,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1875⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u113 Z2558 113),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z923,Z3343,Z923,Z923⟩,Z1447,Z2013⟩⟩,⟨⟨⟨Z61,(R u105 Z2199 105),Z61,Z61⟩,⟨Z565,Z2794,Z565,Z565⟩,⟨Z1082,Z3542,Z1082,Z1082⟩,(R u127 Z1588 127)⟩,⟨⟨Z187,(R u105 Z2319 105),Z187,Z187⟩,⟨(R Z670 u73 73),(R u127 Z3042 127),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1231,Z3684,Z1231,Z1231⟩,Z1785⟩,⟨⟨Z296,Z2423,Z296,Z296⟩,⟨Z767,(R u127 Z3254 127),Z767,Z767⟩,⟨(R u89 Z1371 89),Z3842,(R u89 Z1371 89),(R u89 Z1371 89)⟩,(R Z1918 u97 97)⟩,⟨⟨Z395,(R u113 Z2617 113),Z395,Z395⟩,⟨Z953,Z3412,Z953,Z953⟩,(R u89 Z1491 89),Z2058⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2234,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z593,(R u127 Z2828 127),Z593,Z593⟩,⟨(R u118 Z1125 118),Z3579,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z1634⟩,⟨⟨(R u1 Z213 1),Z2346,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z696,Z3082,Z696,Z696⟩,⟨Z1247,Z3724,Z1247,Z1247⟩,(R Z1817 u97 97)⟩,⟨⟨Z316,Z2468,Z316,Z316⟩,⟨Z811,(R u64 Z3281 64),Z811,Z811⟩,⟨Z1406,Z3866,Z1406,Z1406⟩,Z1954⟩,⟨⟨Z474,Z2647,Z474,Z474⟩,⟨(R Z986 u81 81),Z3439,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1517,Z2074⟩⟩,⟨⟨⟨Z141,Z2259,Z141,Z141⟩,⟨Z613,Z2958,Z613,Z613⟩,⟨Z1164,Z3617,Z1164,Z1164⟩,Z1723⟩,⟨⟨Z251,Z2370,Z251,Z251⟩,⟨Z718,(R u127 Z3134 127),Z718,Z718⟩,⟨(R u25 Z1290 25),Z3762,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1844 u40 40)⟩,⟨⟨Z340,(R u113 Z2506 113),Z340,Z340⟩,⟨Z828,Z3325,Z828,Z828⟩,⟨Z1429,Z3892,Z1429,Z1429⟩,Z1990⟩,⟨⟨Z502,(R u113 Z2718 113),Z502,Z502⟩,⟨(R Z1014 u24 24),Z3465,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1539,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u105 Z2153 105),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z543,(R u118 Z2779 118),Z543,Z543⟩,⟨Z1051,Z3524,Z1051,Z1051⟩,Z1567⟩,⟨⟨Z175,(R u41 Z2289 41),Z175,Z175⟩,⟨Z647,Z3007,Z647,Z647⟩,⟨Z1190,Z3666,Z1190,Z1190⟩,(R Z1762 u97 97)⟩,⟨⟨Z284,(R Z2405 u63 63),Z284,Z284⟩,⟨Z752,Z3194,Z752,Z752⟩,⟨(R u25 Z1342 25),Z3803,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1885⟩,⟨⟨Z381,(R u49 Z2579 49),Z381,Z381⟩,⟨Z928,Z3363,Z928,Z928⟩,(R u25 Z1459 25),Z2018⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u105 Z2209 105),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z573,(R Z2809 u63 63),Z573,Z573⟩,⟨(R Z1093 u81 81),Z3557,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u127 Z1595 127)⟩,⟨⟨Z191,Z2329,Z191,Z191⟩,⟨Z678,(R Z3049 u121 121),Z678,Z678⟩,⟨Z1235,Z3699,Z1235,Z1235⟩,Z1796⟩,⟨⟨Z300,(R u127 Z2427 127),Z300,Z300⟩,⟨Z772,(R (R u127 Z3258 127) u128 128),Z772,Z772⟩,⟨(R u89 Z1381 89),Z3848,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z1924⟩,⟨⟨Z399,Z2635,Z399,Z399⟩,⟨(R Z958 u17 17),Z3418,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1502,Z2062⟩⟩,⟨⟨⟨Z113,Z2238,Z113,Z113⟩,⟨Z599,Z2832,Z599,Z599⟩,⟨(R u118 Z1131 118),Z3589,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1640⟩,⟨⟨(R u65 Z226 65),Z2352,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z702,(R (R Z3100 u116 116) u128 128),Z702,Z702⟩,⟨Z1251,Z3738,Z1251,Z1251⟩,Z1822⟩,⟨⟨Z320,Z2476,Z320,Z320⟩,⟨Z815,(R u64 (R Z3285 u63 63) 64),Z815,Z815⟩,⟨Z1410,Z3871,Z1410,Z1410⟩,(R u118 Z1960 118)⟩,⟨⟨Z478,Z2652,Z478,Z478⟩,⟨Z992,Z3447,Z992,Z992⟩,Z1521,Z2078⟩⟩,⟨⟨⟨Z149,Z2263,Z149,Z149⟩,⟨Z617,(R Z2969 u57 57),Z617,Z617⟩,⟨Z1168,Z3632,Z1168,Z1168⟩,Z1728⟩,⟨⟨Z258,Z2374,Z258,Z258⟩,⟨Z722,Z3141,Z722,Z722⟩,⟨(R u25 Z1294 25),Z3767,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1853⟩,⟨⟨Z344,Z2522,Z344,Z344⟩,⟨Z895,Z3330,Z895,Z895⟩,⟨Z1433,Z3898,Z1433,Z1433⟩,Z1994⟩,⟨⟨(R Z508 u73 73),(R u113 Z2725 113),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1020,Z3493,Z1020,Z1020⟩,Z1543,(R u41 Z2121 41)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u41 Z2174 41),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z547,(R u118 Z2783 118),Z547,Z547⟩,⟨Z1058,Z3530,Z1058,Z1058⟩,(R Z1579 u63 63)⟩,⟨⟨Z179,Z2300,Z179,Z179⟩,⟨Z654,(R (R Z3022 u57 57) u63 63),Z654,Z654⟩,⟨Z1196,Z3672,Z1196,Z1196⟩,Z1771⟩,⟨⟨Z288,Z2412,Z288,Z288⟩,⟨Z757,(R u118 Z3204 118),Z757,Z757⟩,⟨(R u25 Z1352 25),Z3823,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1897 u33 33)⟩,⟨⟨Z386,(R u49 Z2589 49),Z386,Z386⟩,⟨(R Z934 u81 81),Z3384,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u89 Z1474 89),Z2022⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2221,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z580,Z2817,Z580,Z580⟩,⟨Z1101,Z3564,Z1101,Z1101⟩,(R u127 Z1599 127)⟩,⟨⟨(R u1 Z195 1),Z2338,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z688,Z3061,Z688,Z688⟩,⟨Z1239,Z3706,Z1239,Z1239⟩,Z1800⟩,⟨⟨Z305,(R u64 Z2438 64),Z305,Z305⟩,⟨Z776,(R (R u127 Z3262 127) u128 128),Z776,Z776⟩,⟨Z1394,Z3854,Z1394,Z1394⟩,Z1942⟩,⟨⟨Z403,Z2639,Z403,Z403⟩,⟨Z968,Z3427,Z968,Z968⟩,Z1509,Z2066⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2242,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z604,(R u64 Z2845 64),Z604,Z604⟩,⟨(R u118 Z1139 118),Z3601,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1649⟩,⟨⟨(R u65 Z233 65),Z2359,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z706,(R (R Z3104 u116 116) u128 128),Z706,Z706⟩,⟨(R u25 Z1261 25),Z3753,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1832⟩,⟨⟨Z329,(R Z2484 u128 128),Z329,Z329⟩,⟨Z819,Z3317,Z819,Z819⟩,⟨Z1414,Z3877,Z1414,Z1414⟩,(R u118 Z1967 118)⟩,⟨⟨(R Z483 u9 9),(R u49 Z2698 49),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z999,Z3454,Z999,Z999⟩,Z1528,Z2082⟩⟩,⟨⟨⟨Z153,Z2267,Z153,Z153⟩,⟨Z622,Z2984,Z622,Z622⟩,⟨(R Z1172 u24 24),Z3642,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1736 u33 33)⟩,⟨⟨Z262,Z2379,Z262,Z262⟩,⟨Z736,(R Z3156 u121 121),Z736,Z736⟩,⟨(R u89 Z1315 89),Z3774,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1866⟩,⟨⟨Z348,(R u49 Z2531 49),Z348,Z348⟩,⟨Z900,Z3334,Z900,Z900⟩,⟨Z1437,Z3904,Z1437,Z1437⟩,(R Z1999 u40 40)⟩,⟨⟨Z517,(R u118 Z2764 118),Z517,Z517⟩,⟨Z1032,Z3503,Z1032,Z1032⟩,Z1547,(R u41 Z2126 41)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u41 Z2185 41),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z559 u73 73),Z2787,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1071,Z3536,Z1071,Z1071⟩,Z1584⟩,⟨⟨Z183,(R u105 Z2309 105),Z183,Z183⟩,⟨Z664,(R u127 Z3032 127),Z664,Z664⟩,⟨Z1200,Z3679,Z1200,Z1200⟩,Z1775⟩,⟨⟨Z292,(R u127 Z2416 127),Z292,Z292⟩,⟨Z762,(R u127 Z3250 127),Z762,Z762⟩,⟨Z1366,Z3829,Z1366,Z1366⟩,Z1905⟩,⟨⟨Z391,(R u113 Z2613 113),Z391,Z391⟩,⟨Z943,Z3394,Z943,Z943⟩,(R u89 Z1484 89),Z2027⟩⟩,⟨⟨⟨Z88,Z2230,Z88,Z88⟩,⟨(R Z588 u16 16),(R u127 Z2821 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1118 u24 24) u54 54),Z3574,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,(R u64 Z1613 64)⟩,⟨⟨(R u1 Z206 1),Z2342,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z692 u16 16),(R u64 Z3070 64),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1243,Z3716,Z1243,Z1243⟩,Z1810⟩,⟨⟨Z309,Z2462,Z309,Z309⟩,⟨Z807,(R u64 Z3277 64),Z807,Z807⟩,⟨Z1402,Z3860,Z1402,Z1402⟩,(R (R Z1948 u40 40) u54 54)⟩,⟨⟨Z470,Z2643,Z470,Z470⟩,⟨Z980,Z3433,Z980,Z980⟩,Z1513,Z2070⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2255,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z609,Z2876,Z609,Z609⟩,⟨Z1159,Z3613,Z1159,Z1159⟩,(R Z1656 u128 128)⟩,⟨⟨Z244,Z2366,Z244,Z244⟩,⟨Z713,(R (R Z3127 u57 57) u63 63),Z713,Z713⟩,⟨(R u89 Z1277 89),Z3758,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R Z1839 u40 40)⟩,⟨⟨Z333,(R u49 Z2490 49),Z333,Z333⟩,⟨Z823,Z3321,Z823,Z823⟩,⟨Z1425,Z3888,Z1425,Z1425⟩,Z1972⟩,⟨⟨Z498,(R u118 (R u113 Z2708 113) 118),Z498,Z498⟩,⟨Z1009,Z3460,Z1009,Z1009⟩,Z1535,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩⟩,⟨⟨⟨Z157,Z2271,Z157,Z157⟩,⟨Z632,Z2988,Z632,Z632⟩,⟨Z1180,Z3651,Z1180,Z1180⟩,Z1751⟩,⟨⟨Z266,Z2384,Z266,Z266⟩,⟨Z740,(R u64 Z3170 64),Z740,Z740⟩,⟨(R u89 Z1319 89),Z3783,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R Z1870 u116 116)⟩,⟨⟨Z353,(R u118 (R u113 Z2554 113) 118),Z353,Z353⟩,⟨(R Z908 u17 17),Z3339,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1441,Z3910,Z1441,Z1441⟩,Z2004⟩,⟨⟨Z521,(R u118 Z2771 118),Z521,Z521⟩,⟨(R Z1039 u116 116),Z3509,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1551,(R u105 Z2145 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u105 Z2150 105),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z535 u9 9),(R u118 Z2776 118),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1045,Z3517,Z1045,Z1045⟩,Z1558⟩,⟨⟨Z172,(R u41 Z2281 41),Z172,Z172⟩,⟨(R Z643 u9 9),(R Z2996 u121 121),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1185,Z3658,Z1185,Z1185⟩,Z1756⟩,⟨⟨Z281,Z2397,Z281,Z281⟩,⟨(R Z747 u16 16),Z3191,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u89 Z1324 89),Z3792,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1879⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z2575,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z924,Z3345,Z924,Z924⟩,(R u25 Z1452 25),Z2014⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u105 Z2200 105),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z567,Z2797,Z567,Z567⟩,⟨Z1083,Z3543,Z1083,Z1083⟩,(R u127 Z1589 127)⟩,⟨⟨Z188,(R u105 Z2320 105),Z188,Z188⟩,⟨Z671,(R u127 Z3043 127),Z671,Z671⟩,⟨Z1232,Z3686,Z1232,Z1232⟩,(R Z1786 u33 33)⟩,⟨⟨Z297,(R u127 Z2424 127),Z297,Z297⟩,⟨Z768,(R u127 Z3255 127),Z768,Z768⟩,⟨(R u89 Z1378 89),Z3843,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R Z1920 u97 97)⟩,⟨⟨Z396,(R Z2626 u116 116),Z396,Z396⟩,⟨Z954,Z3413,Z954,Z954⟩,(R u89 Z1492 89),Z2059⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2235,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z594,Z2829,Z594,Z594⟩,⟨Z1127,Z3581,Z1127,Z1127⟩,Z1635⟩,⟨⟨Z218,Z2347,Z218,Z218⟩,⟨(R Z697 u16 16),Z3088,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1248,Z3726,Z1248,Z1248⟩,Z1818⟩,⟨⟨Z317,Z2470,Z317,Z317⟩,⟨Z812,(R u64 Z3282 64),Z812,Z812⟩,⟨Z1407,Z3868,Z1407,Z1407⟩,Z1955⟩,⟨⟨Z475,Z2648,Z475,Z475⟩,⟨(R Z988 u81 81),Z3441,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1518,Z2075⟩⟩,⟨⟨⟨Z146,Z2260,Z146,Z146⟩,⟨Z614,Z2959,Z614,Z614⟩,⟨Z1165,Z3618,Z1165,Z1165⟩,Z1724⟩,⟨⟨Z255,Z2371,Z255,Z255⟩,⟨Z719,(R u127 Z3135 127),Z719,Z719⟩,⟨(R u25 Z1291 25),Z3763,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1846⟩,⟨⟨Z341,(R u113 Z2507 113),Z341,Z341⟩,⟨Z829,Z3326,Z829,Z829⟩,⟨Z1430,Z3893,Z1430,Z1430⟩,Z1991⟩,⟨⟨Z503,(R u113 Z2719 113),Z503,Z503⟩,⟨(R Z1015 u24 24),Z3467,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1540,Z2117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2169,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z544,(R u118 Z2780 118),Z544,Z544⟩,⟨Z1052,Z3525,Z1052,Z1052⟩,Z1570⟩,⟨⟨Z176,(R u41 Z2293 41),Z176,Z176⟩,⟨Z648,Z3019,Z648,Z648⟩,⟨Z1192,Z3668,Z1192,Z1192⟩,(R Z1763 u97 97)⟩,⟨⟨Z285,(R Z2408 u63 63),Z285,Z285⟩,⟨Z753,(R u118 Z3201 118),Z753,Z753⟩,⟨(R u25 Z1343 25),Z3805,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1887⟩,⟨⟨Z382,(R u49 Z2586 49),Z382,Z382⟩,⟨(R Z931 u81 81),Z3366,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u25 Z1464 25),Z2019⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u105 Z2210 105),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z574,(R Z2813 u63 63),Z574,Z574⟩,⟨(R Z1094 u81 81),Z3559,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1596⟩,⟨⟨Z192,Z2331,Z192,Z192⟩,⟨Z679,Z3052,Z679,Z679⟩,⟨Z1236,Z3701,Z1236,Z1236⟩,Z1797⟩,⟨⟨Z302,(R u127 Z2428 127),Z302,Z302⟩,⟨Z773,(R (R u127 Z3259 127) u128 128),Z773,Z773⟩,⟨(R u89 Z1382 89),Z3849,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z1929⟩,⟨⟨Z400,Z2636,Z400,Z400⟩,⟨(R Z960 u17 17),Z3420,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1503,Z2063⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2239,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z600,(R u127 Z2833 127),Z600,Z600⟩,⟨(R u118 Z1134 118),Z3591,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1643⟩,⟨⟨(R u65 Z227 65),Z2354,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z703,(R Z3101 u128 128),Z703,Z703⟩,⟨Z1253,Z3745,Z1253,Z1253⟩,Z1826⟩,⟨⟨Z322,Z2479,Z322,Z322⟩,⟨Z816,(R u64 (R Z3287 u63 63) 64),Z816,Z816⟩,⟨Z1411,Z3872,Z1411,Z1411⟩,(R u118 Z1962 118)⟩,⟨⟨(R Z480 u9 9),Z2681,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z993,Z3449,Z993,Z993⟩,Z1522,Z2079⟩⟩,⟨⟨⟨Z150,Z2264,Z150,Z150⟩,⟨Z618,(R Z2970 u57 57),Z618,Z618⟩,⟨(R Z1169 u24 24),Z3637,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1729⟩,⟨⟨Z259,Z2375,Z259,Z259⟩,⟨Z723,(R u127 Z3145 127),Z723,Z723⟩,⟨(R u25 Z1296 25),Z3769,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1859⟩,⟨⟨Z345,(R u49 Z2524 49),Z345,Z345⟩,⟨Z896,Z3331,Z896,Z896⟩,⟨Z1434,Z3901,Z1434,Z1434⟩,Z1995⟩,⟨⟨(R Z509 u73 73),(R u113 Z2726 113),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1023,Z3495,Z1023,Z1023⟩,Z1544,(R u41 Z2122 41)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u41 Z2181 41),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z548,(R u118 Z2784 118),Z548,Z548⟩,⟨(R Z1067 u17 17),Z3531,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1581⟩,⟨⟨Z180,(R u105 Z2303 105),Z180,Z180⟩,⟨Z658,(R (R Z3025 u57 57) u63 63),Z658,Z658⟩,⟨Z1197,Z3674,Z1197,Z1197⟩,Z1772⟩,⟨⟨Z289,Z2413,Z289,Z289⟩,⟨Z758,(R Z3207 u128 128),Z758,Z758⟩,⟨(R u25 Z1353 25),Z3826,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z1899⟩,⟨⟨Z387,(R u49 Z2591 49),Z387,Z387⟩,⟨Z936,Z3385,Z936,Z936⟩,(R u89 Z1478 89),Z2024⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2223,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z581,(R u127 Z2818 127),Z581,Z581⟩,⟨Z1112,Z3566,Z1112,Z1112⟩,Z1600⟩,⟨⟨(R u1 Z199 1),Z2339,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z689,(R u64 Z3064 64),Z689,Z689⟩,⟨Z1240,Z3708,Z1240,Z1240⟩,Z1801⟩,⟨⟨Z306,(R u64 Z2441 64),Z306,Z306⟩,⟨Z804,(R u127 Z3263 127),Z804,Z804⟩,⟨Z1399,Z3855,Z1399,Z1399⟩,(R (R Z1945 u40 40) u54 54)⟩,⟨⟨Z404,Z2640,Z404,Z404⟩,⟨Z969,Z3428,Z969,Z969⟩,Z1510,Z2067⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2243,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z606,(R (R (R Z2863 u24 24) u40 40) u54 54),Z606,Z606⟩,⟨(R u118 Z1140 118),Z3608,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1653⟩,⟨⟨(R u65 Z237 65),Z2363,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z707,Z3105,Z707,Z707⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3754,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1833⟩,⟨⟨Z330,(R Z2485 u128 128),Z330,Z330⟩,⟨Z820,Z3318,Z820,Z820⟩,⟨Z1416,Z3878,Z1416,Z1416⟩,Z1968⟩,⟨⟨(R Z484 u9 9),(R u49 Z2699 49),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1003,Z3455,Z1003,Z1003⟩,Z1529,(R u41 Z2085 41)⟩⟩,⟨⟨⟨Z154,Z2268,Z154,Z154⟩,⟨Z626,Z2985,Z626,Z626⟩,⟨(R Z1173 u24 24),Z3644,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1737 u33 33)⟩,⟨⟨Z263,Z2380,Z263,Z263⟩,⟨Z737,Z3158,Z737,Z737⟩,⟨(R u89 Z1316 89),Z3776,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1867 u116 116)⟩,⟨⟨Z349,(R u49 Z2532 49),Z349,Z349⟩,⟨Z901,Z3335,Z901,Z901⟩,⟨Z1438,Z3907,Z1438,Z1438⟩,(R Z2000 u40 40)⟩,⟨⟨Z518,(R u118 Z2768 118),Z518,Z518⟩,⟨Z1036,Z3505,Z1036,Z1036⟩,Z1548,(R u41 Z2127 41)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2195,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z560 u73 73),Z2790,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1072,Z3538,Z1072,Z1072⟩,Z1585⟩,⟨⟨Z184,(R u105 Z2313 105),Z184,Z184⟩,⟨(R Z665 u73 73),Z3033,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1228,Z3680,Z1228,Z1228⟩,Z1782⟩,⟨⟨Z293,Z2417,Z293,Z293⟩,⟨Z763,(R u127 Z3251 127),Z763,Z763⟩,⟨(R u89 Z1368 89),Z3830,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1911⟩,⟨⟨Z392,(R u113 Z2614 113),Z392,Z392⟩,⟨Z944,Z3395,Z944,Z944⟩,(R u89 Z1485 89),Z2028⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2231,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z589,(R u127 Z2822 127),Z589,Z589⟩,⟨(R (R Z1119 u24 24) u54 54),Z3575,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,(R u64 Z1619 64)⟩,⟨⟨(R u1 Z207 1),Z2343,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z693 u16 16),(R u64 Z3071 64),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1244,Z3718,Z1244,Z1244⟩,(R Z1813 u97 97)⟩,⟨⟨Z310,Z2463,Z310,Z310⟩,⟨Z808,(R u64 Z3278 64),Z808,Z808⟩,⟨Z1403,Z3861,Z1403,Z1403⟩,(R Z1949 u54 54)⟩,⟨⟨Z471,Z2644,Z471,Z471⟩,⟨Z981,Z3434,Z981,Z981⟩,Z1514,Z2071⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2256,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z610,(R u118 Z2882 118),Z610,Z610⟩,⟨Z1161,Z3614,Z1161,Z1161⟩,(R Z1657 u128 128)⟩,⟨⟨Z247,Z2367,Z247,Z247⟩,⟨Z714,(R (R Z3128 u57 57) u63 63),Z714,Z714⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3759,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R Z1840 u40 40)⟩,⟨⟨Z334,(R u49 Z2491 49),Z334,Z334⟩,⟨Z824,Z3322,Z824,Z824⟩,⟨Z1426,Z3889,Z1426,Z1426⟩,Z1977⟩,⟨⟨Z499,(R u118 (R u113 Z2712 113) 118),Z499,Z499⟩,⟨(R Z1010 u24 24),Z3462,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1536,(R u105 Z2101 105)⟩⟩,⟨⟨⟨Z158,Z2272,Z158,Z158⟩,⟨Z633,Z2990,Z633,Z633⟩,⟨Z1181,Z3652,Z1181,Z1181⟩,Z1752⟩,⟨⟨Z267,Z2386,Z267,Z267⟩,⟨Z742,(R u64 Z3174 64),Z742,Z742⟩,⟨(R u89 Z1320 89),Z3784,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1871⟩,⟨⟨Z354,(R u118 (R u113 Z2555 113) 118),Z354,Z354⟩,⟨Z920,Z3340,Z920,Z920⟩,⟨Z1442,Z3911,Z1442,Z1442⟩,Z2006⟩,⟨⟨Z522,(R u118 Z2772 118),Z522,Z522⟩,⟨(R Z1040 u116 116),Z3510,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1552,(R u105 Z2146 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u105 Z2151 105),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z536 u9 9),(R u118 Z2777 118),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1046,Z3521,Z1046,Z1046⟩,Z1559⟩,⟨⟨Z173,(R u41 Z2283 41),Z173,Z173⟩,⟨(R Z644 u9 9),(R Z2997 u121 121),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1187,Z3660,Z1187,Z1187⟩,Z1757⟩,⟨⟨Z282,Z2400,Z282,Z282⟩,⟨(R Z748 u16 16),(R u118 Z3192 118),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1340,Z3793,Z1340,Z1340⟩,Z1880⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R u49 Z2576 49),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z925,Z3347,Z925,Z925⟩,(R u25 Z1453 25),Z2015⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u105 Z2207 105),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z568,Z2803,Z568,Z568⟩,⟨(R Z1090 u81 81),Z3553,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1593⟩,⟨⟨Z189,(R u105 Z2321 105),Z189,Z189⟩,⟨Z676,(R u127 Z3044 127),Z676,Z676⟩,⟨Z1233,Z3688,Z1233,Z1233⟩,(R Z1789 u33 33)⟩,⟨⟨Z298,(R u127 Z2425 127),Z298,Z298⟩,⟨Z769,(R u127 Z3256 127),Z769,Z769⟩,⟨(R u89 Z1379 89),Z3845,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R Z1922 u97 97)⟩,⟨⟨Z397,Z2633,Z397,Z397⟩,⟨Z955,Z3415,Z955,Z955⟩,Z1497,Z2060⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2236,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z595,(R u127 Z2830 127),Z595,Z595⟩,⟨(R u118 Z1128 118),Z3582,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1637⟩,⟨⟨(R u65 Z221 65),Z2348,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z698,Z3094,Z698,Z698⟩,⟨Z1249,Z3733,Z1249,Z1249⟩,Z1820⟩,⟨⟨Z318,Z2472,Z318,Z318⟩,⟨Z813,(R u64 Z3283 64),Z813,Z813⟩,⟨Z1408,Z3869,Z1408,Z1408⟩,(R u118 Z1956 118)⟩,⟨⟨Z476,Z2650,Z476,Z476⟩,⟨Z989,Z3445,Z989,Z989⟩,Z1519,Z2076⟩⟩,⟨⟨⟨Z147,Z2261,Z147,Z147⟩,⟨Z615,(R Z2967 u57 57),Z615,Z615⟩,⟨Z1166,Z3619,Z1166,Z1166⟩,Z1725⟩,⟨⟨Z256,Z2372,Z256,Z256⟩,⟨Z720,Z3139,Z720,Z720⟩,⟨(R u25 Z1292 25),Z3764,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1848⟩,⟨⟨Z342,(R u113 Z2511 113),Z342,Z342⟩,⟨Z883,Z3327,Z883,Z883⟩,⟨Z1431,Z3896,Z1431,Z1431⟩,Z1992⟩,⟨⟨Z504,(R u113 Z2720 113),Z504,Z504⟩,⟨Z1016,Z3488,Z1016,Z1016⟩,Z1541,(R u41 Z2119 41)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2170,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z545,(R u118 Z2781 118),Z545,Z545⟩,⟨Z1056,Z3527,Z1056,Z1056⟩,(R Z1575 u63 63)⟩,⟨⟨Z177,(R u41 Z2294 41),Z177,Z177⟩,⟨Z652,(R (R Z3020 u57 57) u63 63),Z652,Z652⟩,⟨Z1193,Z3670,Z1193,Z1193⟩,Z1765⟩,⟨⟨Z286,Z2410,Z286,Z286⟩,⟨Z754,(R u118 Z3202 118),Z754,Z754⟩,⟨(R u25 Z1344 25),Z3820,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z1891⟩,⟨⟨Z384,(R u49 Z2587 49),Z384,Z384⟩,⟨(R Z932 u81 81),Z3368,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u25 Z1466 25),Z2020⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u105 Z2211 105),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z575,(R u127 Z2815 127),Z575,Z575⟩,⟨Z1095,Z3560,Z1095,Z1095⟩,(R u127 Z1597 127)⟩,⟨⟨Z193,Z2333,Z193,Z193⟩,⟨Z680,(R u64 Z3058 64),Z680,Z680⟩,⟨Z1237,Z3703,Z1237,Z1237⟩,Z1798⟩,⟨⟨Z303,Z2430,Z303,Z303⟩,⟨Z774,(R (R u127 Z3260 127) u128 128),Z774,Z774⟩,⟨(R u89 Z1383 89),Z3850,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1931⟩,⟨⟨Z401,Z2637,Z401,Z401⟩,⟨(R Z962 u17 17),Z3422,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1504,Z2064⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2240,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z601,Z2836,Z601,Z601⟩,⟨(R u118 Z1136 118),Z3594,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1644⟩,⟨⟨(R u65 Z231 65),Z2357,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z704,(R Z3102 u116 116),Z704,Z704⟩,⟨(R u25 Z1256 25),Z3749,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1827⟩,⟨⟨Z326,(R Z2482 u128 128),Z326,Z326⟩,⟨Z817,(R u64 (R Z3288 u63 63) 64),Z817,Z817⟩,⟨Z1412,Z3874,Z1412,Z1412⟩,(R u118 Z1964 118)⟩,⟨⟨(R Z481 u9 9),(R u49 Z2693 49),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z997,Z3451,Z997,Z997⟩,Z1523,Z2080⟩⟩,⟨⟨⟨Z151,Z2265,Z151,Z151⟩,⟨Z620,(R Z2971 u57 57),Z620,Z620⟩,⟨(R Z1170 u24 24),Z3639,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1730⟩,⟨⟨Z260,Z2376,Z260,Z260⟩,⟨Z724,(R u127 Z3146 127),Z724,Z724⟩,⟨(R u25 Z1298 25),Z3771,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1862⟩,⟨⟨Z346,(R u49 Z2525 49),Z346,Z346⟩,⟨Z898,Z3332,Z898,Z898⟩,⟨Z1435,Z3902,Z1435,Z1435⟩,Z1997⟩,⟨⟨(R Z510 u73 73),(R u118 Z2762 118),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1026,Z3496,Z1026,Z1026⟩,Z1545,(R u41 Z2124 41)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u41 Z2182 41),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z556,(R u118 Z2785 118),Z556,Z556⟩,⟨(R Z1068 u17 17),Z3533,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1582⟩,⟨⟨Z181,(R u105 Z2307 105),Z181,Z181⟩,⟨Z659,(R u127 Z3030 127),Z659,Z659⟩,⟨Z1198,Z3675,Z1198,Z1198⟩,Z1773⟩,⟨⟨Z290,(R u127 Z2414 127),Z290,Z290⟩,⟨Z759,(R u127 Z3248 127),Z759,Z759⟩,⟨(R u25 Z1355 25),Z3827,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1900⟩,⟨⟨Z388,Z2600,Z388,Z388⟩,⟨Z941,Z3392,Z941,Z941⟩,(R u89 Z1479 89),Z2025⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2228,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z586 u16 16),Z2819,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1116 u24 24),Z3568,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1606⟩,⟨⟨(R u1 Z201 1),Z2340,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z690,Z3068,Z690,Z690⟩,⟨Z1241,Z3710,Z1241,Z1241⟩,Z1808⟩,⟨⟨Z307,(R u64 Z2447 64),Z307,Z307⟩,⟨Z805,(R u64 Z3275 64),Z805,Z805⟩,⟨Z1400,Z3856,Z1400,Z1400⟩,(R Z1946 u40 40)⟩,⟨⟨Z405,Z2641,Z405,Z405⟩,⟨Z971,Z3430,Z971,Z971⟩,Z1511,Z2068⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2247,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z607,(R u118 Z2869 118),Z607,Z607⟩,⟨Z1142,Z3610,Z1142,Z1142⟩,(R Z1654 u128 128)⟩,⟨⟨(R u65 Z238 65),Z2364,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z708,Z3125,Z708,Z708⟩,⟨(R u89 Z1272 89),Z3756,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1834⟩,⟨⟨Z331,(R Z2486 u128 128),Z331,Z331⟩,⟨Z821,Z3319,Z821,Z821⟩,⟨Z1417,Z3881,Z1417,Z1417⟩,(R u118 Z1969 118)⟩,⟨⟨Z496,(R u49 Z2700 49),Z496,Z496⟩,⟨Z1004,Z3456,Z1004,Z1004⟩,Z1530,(R u41 Z2086 41)⟩⟩,⟨⟨⟨Z155,Z2269,Z155,Z155⟩,⟨Z627,Z2986,Z627,Z627⟩,⟨Z1177,Z3647,Z1177,Z1177⟩,Z1749⟩,⟨⟨Z264,Z2381,Z264,Z264⟩,⟨Z738,(R u64 Z3162 64),Z738,Z738⟩,⟨(R u89 Z1317 89),Z3780,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z1868 u116 116)⟩,⟨⟨Z351,(R Z2548 u54 54),Z351,Z351⟩,⟨Z902,Z3337,Z902,Z902⟩,⟨Z1439,Z3908,Z1439,Z1439⟩,(R Z2001 u40 40)⟩,⟨⟨Z519,(R u118 Z2769 118),Z519,Z519⟩,⟨(R Z1037 u116 116),Z3506,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1549,Z2143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u105 Z2197 105),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z562 u73 73),Z2791,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1076,Z3539,Z1076,Z1076⟩,(R u127 Z1586 127)⟩,⟨⟨Z185,(R u105 Z2314 105),Z185,Z185⟩,⟨(R Z666 u73 73),Z3034,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1229,Z3682,Z1229,Z1229⟩,Z1783⟩,⟨⟨Z294,(R u127 Z2418 127),Z294,Z294⟩,⟨Z764,(R u127 Z3252 127),Z764,Z764⟩,⟨(R u89 Z1369 89),Z3831,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1912⟩,⟨⟨Z393,(R u113 Z2615 113),Z393,Z393⟩,⟨Z945,Z3397,Z945,Z945⟩,(R u89 Z1486 89),Z2029⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2232,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z590 u16 16),Z2823,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1120 u54 54),Z3577,(R Z1120 u54 54),(R Z1120 u54 54)⟩,(R (R Z1627 u16 16) u24 24)⟩,⟨⟨(R u1 Z211 1),Z2344,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z694 u16 16),Z3076,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1245,Z3719,Z1245,Z1245⟩,(R Z1814 u97 97)⟩,⟨⟨Z314,Z2465,Z314,Z314⟩,⟨Z809,(R u64 Z3279 64),Z809,Z809⟩,⟨Z1404,Z3862,Z1404,Z1404⟩,(R (R Z1950 u40 40) u54 54)⟩,⟨⟨Z472,Z2645,Z472,Z472⟩,⟨(R Z983 u81 81),Z3436,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1515,Z2072⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2257,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z611,(R (R Z2891 u116 116) u128 128),Z611,Z611⟩,⟨Z1162,Z3615,Z1162,Z1162⟩,(R Z1658 u128 128)⟩,⟨⟨Z249,Z2368,Z249,Z249⟩,⟨Z716,(R (R Z3131 u57 57) u63 63),Z716,Z716⟩,⟨Z1288,Z3760,Z1288,Z1288⟩,(R Z1841 u40 40)⟩,⟨⟨Z335,(R u49 Z2495 49),Z335,Z335⟩,⟨Z825,Z3323,Z825,Z825⟩,⟨Z1427,Z3890,Z1427,Z1427⟩,Z1988⟩,⟨⟨Z500,(R u118 (R u113 Z2713 113) 118),Z500,Z500⟩,⟨(R Z1011 u24 24),Z3463,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1537,(R u105 Z2102 105)⟩⟩,⟨⟨⟨Z159,Z2273,Z159,Z159⟩,⟨Z634,Z2991,Z634,Z634⟩,⟨Z1182,Z3653,Z1182,Z1182⟩,Z1753⟩,⟨⟨Z275,Z2387,Z275,Z275⟩,⟨Z743,(R Z3183 u54 54),Z743,Z743⟩,⟨(R u89 Z1321 89),Z3787,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1873⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R u113 Z2556 113),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z921,Z3341,Z921,Z921⟩,⟨Z1443,Z3914,Z1443,Z1443⟩,Z2009⟩,⟨⟨Z529,(R u118 Z2773 118),Z529,Z529⟩,⟨(R Z1041 u116 116),Z3512,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1553,(R u105 Z2147 105)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700168 ok700168)
