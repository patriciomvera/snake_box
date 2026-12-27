import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135039063198040268) (lf 57349) (lf 57349)) (node (lf 48932092846103) (lf 3309875) (lf 48932092846103) (lf 48932092846103)) (lf 12416639143) (lf 14832836821)) (node (node (lf 40134925950981) (lf 2023543) (lf 40134925950981) (lf 40134925950981)) (node (lf 10551816850382935736334) (lf 3473761) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1564855) (lf 136904298930329)) (node (node (lf 81000834017453136196747268) (lf 17249034463) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 57728185999397) (lf 1835104) (lf 57728185999397) (lf 57728185999397)) (lf 57730333745223) (lf 1826911)) (node (node (lf 1224988445433233416) (lf 3375377) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 131403519221903) (lf 12322920480632667160590) (lf 7449944167))) (node (node (node (lf 2483200005) (lf 132507192090831) (lf 2483200005) (lf 2483200005)) (node (lf 119307280490633) (lf 3293509) (lf 119307280490633) (lf 119307280490633)) (lf 66524279119897) (lf 6376054807)) (node (node (lf 92919001325701) (lf 2039929) (lf 92919001325701) (lf 92919001325701)) (node (lf 999903581552427150) (lf 3391851) (lf 999903581552427150) (lf 999903581552427150)) (lf 1613893) (lf 104576584825608357357895706)) (node (node (lf 112711552966797) (lf 1153058960070918334) (lf 112711552966797) (lf 112711552966797)) (lf 828759099802157192) (lf 972891882211803272) (lf 15101321423)) (node (node (lf 7674638247921714299016) (lf 3424537) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702673) (lf 8781587041621250719886) (lf 66528037642343))) (node (node (node (lf 1006706695) (lf 202317723713640) (lf 1006706695) (lf 1006706695)) (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (lf 9150418326558640242840) (lf 53332287348809)) (node (node (lf 5033287691) (lf 1153058410315284664) (lf 5033287691) (lf 5033287691)) (node (lf 125905424130181) (lf 3228023) (lf 125905424130181) (lf 125905424130181)) (lf 125907571875973) (lf 68725718605901)) (node (node (lf 43432789794827) (lf 17248952545) (lf 43432789794827) (lf 43432789794827)) (lf 129205167055019) (lf 120410416439435) (lf 193520556818520)) (node (node (lf 117110136316053) (lf 3522847) (lf 117110136316053) (lf 117110136316053)) (lf 1532087) (lf 114912724066449) (lf 108807751456828358694338600))) (node (node (node (lf 11208417415) (lf 66528306045013) (lf 11208417415) (lf 11208417415)) (node (lf 6241361941) (lf 3342675) (lf 6241361941) (lf 6241361941)) (lf 8389091357) (lf 103971162662587912732344344)) (node (node (lf 15944059559947) (lf 139105067163835) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617059377319) (lf 3391869) (lf 100617059377319) (lf 100617059377319)) (lf 12027736550504451858438) (lf 139103053766861)) (node (node (lf 113811198713999) (lf 3522821) (lf 113811198713999) (lf 113811198713999)) (lf 11879686285) (lf 112713566560397) (lf 1892581)) (node (node (lf 10256777044239291965446) (lf 3326251) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 16443154597) (lf 185823505596500) (lf 16980517099)))) (node (node (node (node (lf 1106053) (lf 1135035764260307116) (lf 1106053) (lf 1106053)) (node (lf 10330573011789929414664) (lf 3506487) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12819292311) (lf 14832804037)) (node (node (lf 40134926082057) (lf 13798705064517816729654) (lf 40134926082057) (lf 40134926082057)) (node (lf 10551960982613777367054) (lf 3162467) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 105015911243935) (lf 9150593986187843240088)) (node (node (lf 95118293049483) (lf 16846348527) (lf 95118293049483) (lf 95118293049483)) (lf 10920940896786378440740) (lf 12101532526851584983048) (lf 53332690001951)) (node (node (lf 149534722342920) (lf 3490065) (lf 149534722342920) (lf 149534722342920)) (lf 131403384938639) (lf 122609573945487) (lf 7986864231))) (node (node (node (lf 9463472261) (lf 16175194287) (lf 9463472261) (lf 9463472261)) (node (lf 972878684850667656) (lf 3260743) (lf 972878684850667656) (lf 972878684850667656)) (lf 16711622839) (lf 14967054551)) (node (node (lf 110511187435657) (lf 66528305946681) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741763391493) (lf 3408241) (lf 24741763391493) (lf 24741763391493)) (lf 55531042054213) (lf 14832853147)) (node (node (lf 7527046286980775231620) (lf 17249050873) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 58827026571307) (lf 43435877294091) (lf 122610245034143)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 114912858317001) (lf 66527500754985))) (node (node (node (lf 4764852231) (lf 24696987752) (lf 4764852231) (lf 4764852231)) (node (lf 120409073885339) (lf 3490125) (lf 120409073885339) (lf 120409073885339)) (lf 4228341803) (lf 48934106505241)) (node (node (lf 80396297311661228071944203) (lf 1153058410180837560) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1026915284316102788) (lf 3342711) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1026937276696404100) (lf 68725987057749)) (node (node (lf 43433863536647) (lf 3219847) (lf 43433863536647) (lf 43433863536647)) (lf 1053944578930204810) (lf 51132458688581) (lf 123709890961617)) (node (node (lf 954848893111279748) (lf 3326245) (lf 954848893111279748) (lf 954848893111279748)) (lf 3825639461) (lf 132506252353737) (lf 8255266891))) (node (node (node (lf 1122313) (lf 139104933028069) (lf 1122313) (lf 1122313)) (node (lf 86321998758028) (lf 3178841) (lf 86321998758028) (lf 86321998758028)) (lf 8388976669) (lf 123709622509721)) (node (node (lf 42333143932939) (lf 16846119099) (lf 42333143932939) (lf 42333143932939)) (node (lf 819750800968704134) (lf 3539325) (lf 819750800968704134) (lf 819750800968704134)) (lf 113812943986823) (lf 139103322218709)) (node (node (lf 96217938911367) (lf 3457287) (lf 96217938911367) (lf 96217938911367)) (lf 61027123585063) (lf 14027432133) (lf 1876069)) (node (node (lf 100615582834823) (lf 3506477) (lf 100615582834823) (lf 100615582834823)) (lf 4228325431) (lf 14631485652) (lf 16980467885)))) (node (node (node (node (lf 1089541) (lf 62129856929839) (lf 1089541) (lf 1089541)) (node (lf 10330573028832560971784) (lf 3244351) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 16577388695) (lf 14295802005)) (node (node (lf 92918464454791) (lf 16712130743) (lf 92918464454791) (lf 92918464454791)) (node (lf 105014032031887) (lf 3309923) (lf 105014032031887) (lf 105014032031887)) (lf 12819226783) (lf 6376104027)) (node (node (lf 95117487743109) (lf 16846282943) (lf 95117487743109) (lf 95117487743109)) (lf 10920940896786378424328) (lf 110514274869385) (lf 12913153249393756520526)) (node (node (lf 114908697059465) (lf 3293461) (lf 114908697059465) (lf 114908697059465)) (lf 8781505959783715651726) (lf 131406606491851) (lf 108203214782563847118569510))) (node (node (node (lf 10000375941) (lf 131407411798191) (lf 10000375941) (lf 10000375941)) (node (lf 32437673631771) (lf 3408201) (lf 32437673631771) (lf 32437673631771)) (lf 12416622745) (lf 14967038151)) (node (node (lf 7379454313395251101828) (lf 113643491687329514818043960) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 55528357404677) (lf 3506545) (lf 55528357404677) (lf 55528357404677)) (lf 55530505150469) (lf 16846119115)) (node (node (lf 43431850270731) (lf 2105569) (lf 43431850270731) (lf 43431850270731)) (lf 58827026554891) (lf 58829979639883) (lf 14967038111)) (node (node (lf 46730922074117) (lf 3391773) (lf 46730922074117) (lf 46730922074117)) (lf 16174686377) (lf 123709085573321) (lf 66527500738633))) (node (node (node (lf 79187223900077411688054791) (lf 17248952529) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 981871590655615114) (lf 3457359) (lf 981871590655615114) (lf 981871590655615114)) (lf 12819325083) (lf 53332287332377)) (node (node (lf 10403045515) (lf 68727731871803) (lf 10403045515) (lf 10403045515)) (node (lf 30239724216359) (lf 3506553) (lf 30239724216359) (lf 30239724216359)) (lf 56630151028807) (lf 68725987057693)) (node (node (lf 87420906365067) (lf 3293443) (lf 87420906365067) (lf 87420906365067)) (lf 24741897609229) (lf 1495237412451287052) (lf 1153045214564942040)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (lf 958517) (lf 8855446076609906966728) (lf 2056427))) (node (node (node (lf 22541666164743) (lf 136905641205941) (lf 22541666164743) (lf 22541666164743)) (node (lf 120956816359564) (lf 3244381) (lf 120956816359564) (lf 120956816359564)) (lf 34638307647519) (lf 123709622493385)) (node (node (lf 42332338626565) (lf 8389566557) (lf 42332338626565) (lf 42332338626565)) (node (lf 1384489) (lf 1277980) (lf 1384489) (lf 1384489)) (lf 127008023109831) (lf 139103322218653)) (node (node (lf 6420178585566483398790) (lf 3358987) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11142328842320922066958) (lf 14832738501) (lf 7852564517)) (node (node (lf 118208171532423) (lf 3440943) (lf 118208171532423) (lf 118208171532423)) (lf 4228309031) (lf 5973385237) (lf 16175112365)))) (node (node (node (node (lf 4630585349) (lf 61030076637231) (lf 4630585349) (lf 4630585349)) (node (lf 101715094462601) (lf 3547567) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136297) (lf 6376071255)) (node (node (lf 110512261111943) (lf 16577781975) (lf 110512261111943) (lf 110512261111943)) (node (lf 855771350710796430) (lf 3457383) (lf 855771350710796430) (lf 855771350710796430)) (lf 140750240546992) (lf 6376087579)) (node (node (lf 112711552868493) (lf 16577716415) (lf 112711552868493) (lf 112711552868493)) (lf 828759099802173604) (lf 7969930299079227113608) (lf 123710025195679)) (node (node (lf 114910844559501) (lf 3293463) (lf 114910844559501) (lf 114910844559501)) (lf 11879702701) (lf 131405532684431) (lf 16577781959))) (node (node (node (lf 13221666949) (lf 16040714415) (lf 13221666949) (lf 13221666949)) (node (lf 50031738740763) (lf 3539273) (lf 50031738740763) (lf 50031738740763)) (lf 12416524441) (lf 14430036119)) (node (node (lf 1812045835) (lf 136905775554745) (lf 1812045835) (lf 1812045835)) (node (lf 95119098552453) (lf 3277173) (lf 95119098552453) (lf 95119098552453)) (lf 125907840344261) (lf 1810525)) (node (node (lf 25840603766799) (lf 17249050865) (lf 25840603766799) (lf 25840603766799)) (lf 96218878664843) (lf 120410416455883) (lf 53332690051161)) (node (node (lf 99516339658901) (lf 3359007) (lf 99516339658901) (lf 99516339658901)) (lf 450613) (lf 123709085573265) (lf 66528037642281))) (node (node (node (lf 13355786375) (lf 2007157) (lf 13355786375) (lf 13355786375)) (node (lf 51129237069845) (lf 3195219) (lf 51129237069845) (lf 51129237069845)) (lf 16845856923) (lf 66526963769417)) (node (node (lf 13624369291) (lf 16980599019) (lf 13624369291) (lf 13624369291)) (node (lf 56627600613383) (lf 3244411) (lf 56627600613383) (lf 56627600613383)) (lf 56630687948871) (lf 105181121517887267174711324)) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (lf 95119232770189) (lf 114912724082885) (lf 843877)) (node (node (lf 30238247673863) (lf 3457321) (lf 30238247673863) (lf 30238247673863)) (lf 12416622757) (lf 8855446076609772716176) (lf 16040943819))) (node (node (node (lf 22541129293829) (lf 1135043461982748884) (lf 22541129293829) (lf 22541129293829)) (node (lf 52228882915343) (lf 3318163) (lf 52228882915343) (lf 52228882915343)) (lf 12819325087) (lf 119311307448473)) (node (node (lf 24740957888517) (lf 139105067245789) (lf 24740957888517) (lf 24740957888517)) (node (lf 31338833174537) (lf 1425454) (lf 31338833174537) (lf 31338833174537)) (lf 1035945575865442438) (lf 139103053652125)) (node (node (lf 7600842271574581174406) (lf 3522827) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 97318524510351) (lf 1695823) (lf 1876165)) (node (node (lf 1253401) (lf 3162419) (lf 1253401) (lf 1253401)) (lf 7986405415) (lf 7852433477) (lf 16980418765))))) (node (node (node (node (node (lf 90117) (lf 1135039063198040236) (lf 90117) (lf 90117)) (node (lf 48929945329673) (lf 3326259) (lf 48929945329673) (lf 48929945329673)) (lf 12416639127) (lf 14564368581)) (node (node (lf 22541666230281) (lf 66528440279127) (lf 22541666230281) (lf 22541666230281)) (node (lf 10551960965571011592206) (lf 3490145) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12819226783) (lf 136903761928345)) (node (node (lf 86321394720907) (lf 17248936159) (lf 86321394720907) (lf 86321394720907)) (node (lf 57727112224777) (lf 1966192) (lf 57727112224777) (lf 57727112224777)) (lf 48933166948361) (lf 53332690034767)) (node (node (lf 1224988445433233416) (lf 3408145) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 105015105904807) (lf 12322920488879339945998) (lf 7986815079))) (node (node (node (lf 4630683653) (lf 16175194343) (lf 4630683653) (lf 4630683653)) (node (lf 828746454143238280) (lf 3342661) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279021593) (lf 7986667591)) (node (node (lf 110511187370117) (lf 66528440393785) (lf 110511187370117) (lf 110511187370117)) (node (lf 8191210140077751713934) (lf 3244399) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 46734412161093) (lf 14967087323)) (node (node (lf 6346382602072256233604) (lf 1153058959534047422) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1400875) (lf 1663051) (lf 123710025097375)) (node (node (lf 936845489248256140) (lf 3473689) (lf 936845489248256140) (lf 936845489248256140)) (lf 16174686383) (lf 8781650092566125297806) (lf 62129454243913))) (node (node (node (lf 1543577607) (lf 202317723713640) (lf 1543577607) (lf 1543577607)) (node (lf 120407194837147) (lf 3375437) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 66526963769431)) (node (node (lf 2885902347) (lf 9445854497302812229816) (lf 2885902347) (lf 2885902347)) (node (lf 99517413499013) (lf 3252619) (lf 99517413499013) (lf 99517413499013)) (lf 125908377247941) (lf 51133398229021)) (node (node (lf 43433863536651) (lf 3162371) (lf 43433863536651) (lf 43433863536651)) (lf 129204361715851) (lf 1053962173263995018) (lf 193520556802136)) (node (node (lf 99516339626117) (lf 3178789) (lf 99516339626117) (lf 99516339626117)) (lf 12483739828) (lf 132506252353741) (lf 1925227))) (node (node (node (lf 13355901063) (lf 68727329300565) (lf 13355901063) (lf 13355901063)) (node (lf 10478164980977407000588) (lf 3391829) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 3557138461) (lf 103972048106303450790821912)) (node (node (lf 24740152582155) (lf 139105067032763) (lf 24740152582155) (lf 24740152582155)) (node (lf 96218610196615) (lf 3416479) (lf 96218610196615) (lf 96218610196615)) (lf 12027736550504854511622) (lf 121510733389981)) (node (node (lf 96217938911371) (lf 3547567) (lf 96217938911371) (lf 96217938911371)) (lf 792728653582860428) (lf 14832738507) (lf 1925349)) (node (node (lf 87421443301511) (lf 3391789) (lf 87421443301511) (lf 87421443301511)) (lf 16443154581) (lf 1761493) (lf 16175161549)))) (node (node (node (node (lf 1138821) (lf 1135039062795190444) (lf 1138821) (lf 1138821)) (node (lf 10330573028832560988180) (lf 3522871) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16577454263) (lf 16443482325)) (node (node (lf 79791760533807327459983364) (lf 1684411688424226870) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 87421577519247) (lf 3195235) (lf 87421577519247) (lf 87421577519247)) (lf 12819325103) (lf 9150562459341049888920)) (node (node (lf 112710479093899) (lf 16846348511) (lf 112710479093899) (lf 112710479093899)) (lf 10920940888539839889416) (lf 12101532535098123534344) (lf 53332689936415)) (node (node (lf 149534722326536) (lf 3522833) (lf 149534722326536) (lf 149534722326536)) (lf 7010555477762724118670) (lf 131405666967695) (lf 7449927751))) (node (node (node (lf 10000343173) (lf 132507191861423) (lf 10000343173) (lf 10000343173)) (node (lf 972878684850651272) (lf 3293511) (lf 972878684850651272) (lf 972878684850651272)) (lf 101717107875993) (lf 14564384967)) (node (node (lf 110512261177481) (lf 13872496543863466164312) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528357437477) (lf 3441009) (lf 55528357437477) (lf 55528357437477)) (lf 46734143692805) (lf 14967070923)) (node (node (lf 1171471) (lf 2105597) (lf 1171471) (lf 1171471)) (lf 58826892337163) (lf 58829979623499) (lf 14967070879)) (node (node (lf 15944596496389) (lf 3293467) (lf 15944596496389) (lf 15944596496389)) (lf 11879686289) (lf 123709085573325) (lf 66528037642341))) (node (node (node (lf 2617434119) (lf 16175194321) (lf 2617434119) (lf 2617434119)) (node (lf 102815008776331) (lf 3539277) (lf 102815008776331) (lf 102815008776331)) (lf 4228341787) (lf 66526426882073)) (node (node (lf 9597722763) (lf 2056315) (lf 9597722763) (lf 9597722763)) (node (lf 1026919682362613892) (lf 3424633) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1026937276964839556) (lf 53332555767837)) (node (node (lf 43433863667727) (lf 3227907) (lf 43433863667727) (lf 43433863667727)) (lf 1053944579064422538) (lf 51132458639373) (lf 141302345474265)) (node (node (lf 954862087519273109) (lf 3162407) (lf 954862087519273109) (lf 954862087519273109)) (lf 3825639445) (lf 123709085524113) (lf 7181262891))) (node (node (node (lf 13745036271623) (lf 139104933028053) (lf 13745036271623) (lf 13745036271623)) (node (lf 990878240020267148) (lf 3277145) (lf 990878240020267148) (lf 990878240020267148)) (lf 1423205655862738972) (lf 136903762043081)) (node (node (lf 42334217674763) (lf 1135045110511911098) (lf 42334217674763) (lf 42334217674763)) (node (lf 1035923583082487942) (lf 3383707) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 127008023060679) (lf 123709890928797)) (node (node (lf 113810124955783) (lf 3490055) (lf 113810124955783) (lf 113810124955783)) (lf 61026049777679) (lf 114912724033677) (lf 7852597349)) (node (node (lf 118207768879239) (lf 3522861) (lf 118207768879239) (lf 118207768879239)) (lf 3825655847) (lf 1744981) (lf 15772262573)))) (node (node (node (node (lf 872488965) (lf 62129856897103) (lf 872488965) (lf 872488965)) (node (lf 84122774184073) (lf 3277119) (lf 84122774184073) (lf 84122774184073)) (lf 9076653869361651826838) (lf 16443416725)) (node (node (lf 110510650499207) (lf 136905775440087) (lf 110510650499207) (lf 110510650499207)) (node (lf 122606218076303) (lf 3342691) (lf 122606218076303) (lf 122606218076303)) (lf 12819308721) (lf 6241869899)) (node (node (lf 112709673787525) (lf 16846151871) (lf 112709673787525) (lf 112709673787525)) (lf 101716168335525) (lf 119310502109321) (lf 12913148743045081579550)) (node (node (lf 114910844559503) (lf 3326229) (lf 114910844559503) (lf 114910844559503)) (lf 8781505959783715618958) (lf 122609439694991) (lf 16577847527))) (node (node (node (lf 11074117765) (lf 16040911055) (lf 11074117765) (lf 11074117765)) (node (lf 50029859676187) (lf 3424585) (lf 50029859676187) (lf 50029859676187)) (lf 16711622837) (lf 16577716439)) (node (node (lf 7379454317793297612932) (lf 13872496543862660726840) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10773348927599102173188) (lf 3539313) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 11953940565910847266820) (lf 14698504347)) (node (node (lf 17043571204103) (lf 141304224751841) (lf 17043571204103) (lf 17043571204103)) (lf 10994736881380184383498) (lf 58829174300683) (lf 14966972575)) (node (node (lf 10182981059645284720644) (lf 3440925) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 132503030800529) (lf 132505178595529) (lf 66527500738601))) (node (node (node (lf 9597689991) (lf 17248952497) (lf 9597689991) (lf 9597689991)) (node (lf 981886983818403978) (lf 3490127) (lf 981886983818403978) (lf 981886983818403978)) (lf 16845889723) (lf 66526426865737)) (node (node (lf 11476787339) (lf 67627146502203) (lf 11476787339) (lf 11476787339)) (node (lf 25841275035655) (lf 3539321) (lf 25841275035655) (lf 25841275035655)) (lf 43435608825863) (lf 68725718556749)) (node (node (lf 96216999387275) (lf 3318163) (lf 96216999387275) (lf 96216999387275)) (lf 3020201997) (lf 1495245658989871116) (lf 1153045214564942032)) (node (node (lf 17044108140551) (lf 3326247) (lf 17044108140551) (lf 17044108140551)) (lf 3557072917) (lf 8855378520966094717072) (lf 1925323))) (node (node (node (lf 40133852209159) (lf 136905641074869) (lf 40133852209159) (lf 40133852209159)) (node (lf 1302559) (lf 3211615) (lf 1302559) (lf 1302559)) (lf 1432179320012849198) (lf 136904298930389)) (node (node (lf 24740957921293) (lf 1711436586065756252) (lf 24740957921293) (lf 24740957921293)) (node (lf 31338833174565) (lf 1294366) (lf 31338833174565) (lf 31338833174565)) (lf 118211393151111) (lf 139103053717709)) (node (node (lf 7600770206283894702214) (lf 3391755) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11142328850567594852366) (lf 13758931085) (lf 6778560549)) (node (node (lf 118209782210711) (lf 3457327) (lf 118209782210711) (lf 118209782210711)) (lf 4228309015) (lf 6241820741) (lf 16980517069)))) (node (node (node (node (lf 1409392645) (lf 61029808201775) (lf 1409392645) (lf 1409392645)) (node (lf 119307280507017) (lf 3178821) (lf 119307280507017) (lf 119307280507017)) (lf 66524279136281) (lf 7986683991)) (node (node (lf 84122371432581) (lf 16577781943) (lf 84122371432581) (lf 84122371432581)) (node (lf 999886538786652302) (lf 3539303) (lf 999886538786652302) (lf 999886538786652302)) (lf 17181425848) (lf 8255135819)) (node (node (lf 95118293049477) (lf 16040845503) (lf 95118293049477) (lf 95118293049477)) (lf 792726454291169416) (lf 936859236700815496) (lf 123710025162959)) (node (node (lf 114910844559497) (lf 3326231) (lf 114910844559497) (lf 114910844559497)) (lf 11879702697) (lf 131406606491791) (lf 16577781927))) (node (node (node (lf 13221798021) (lf 8855513644349823500462) (lf 13221798021) (lf 13221798021)) (node (lf 10404369013426366930954) (lf 3244363) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 16711622825) (lf 16577650839)) (node (node (lf 2885787659) (lf 136905775325369) (lf 2885787659) (lf 2885787659)) (node (lf 125905692598437) (lf 3309941) (lf 125905692598437) (lf 125905692598437)) (lf 112713432342661) (lf 53332555817037)) (node (node (lf 43432789811215) (lf 17249050849) (lf 43432789811215) (lf 43432789811215)) (lf 129204361732267) (lf 129206509478091) (lf 1585320401457348696)) (node (node (lf 117108525703317) (lf 3440927) (lf 117108525703317) (lf 117108525703317)) (lf 168229171806260) (lf 132505178595473) (lf 62129453998121))) (node (node (node (lf 10134610055) (lf 68727597867109) (lf 10134610055) (lf 10134610055)) (node (lf 1946378253) (lf 3227987) (lf 1946378253) (lf 1946378253)) (lf 1126004372998013082) (lf 53332287234073)) (node (node (lf 13624500363) (lf 16980599003) (lf 13624500363) (lf 13624500363)) (node (lf 10847144912193109426215) (lf 3277179) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 47834057990151) (lf 123709890977997)) (node (node (lf 113809185431687) (lf 3457285) (lf 113809185431687) (lf 113809185431687)) (lf 11611234469) (lf 14027432139) (lf 876645)) (node (node (lf 47830836371463) (lf 3506473) (lf 47830836371463) (lf 47830836371463)) (lf 12416622741) (lf 712789) (lf 16040943787))) (node (node (node (lf 40133315338245) (lf 1135043461982748852) (lf 40133315338245) (lf 40133315338245)) (node (lf 52231030431771) (lf 3375457) (lf 52231030431771) (lf 52231030431771)) (lf 1564859) (lf 136903762026649)) (node (node (lf 42333143932933) (lf 16980599005) (lf 42333143932933) (lf 42333143932933)) (node (lf 57728185999399) (lf 1638472) (lf 57728185999399) (lf 57728185999399)) (lf 1646665) (lf 9298167940976811344076)) (node (node (lf 7600842271574514024582) (lf 3178765) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 131403519221931) (lf 61028197556239) (lf 1876133)) (node (node (lf 13745439023113) (lf 3195187) (lf 13745439023113) (lf 13745439023113)) (lf 7986405399) (lf 5704818709) (lf 16980418733))))) (node (node (node (node (node (lf 90119) (lf 1080992568731861164) (lf 90119) (lf 90119)) (node (lf 48932092846101) (lf 3408183) (lf 48932092846101) (lf 48932092846101)) (lf 16577405111) (lf 16443449557)) (node (node (lf 40133852274697) (lf 66528440148023) (lf 40133852274697) (lf 40133852274697)) (node (lf 10551960982613777399830) (lf 3514795) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1564847) (lf 9150593986187843240136)) (node (node (lf 95117487743115) (lf 17248936127) (lf 95117487743115) (lf 95117487743115)) (node (lf 57728185999369) (lf 2031736) (lf 57728185999369) (lf 57728185999369)) (lf 12101532535098123534404) (lf 53332690034719)) (node (node (lf 1224988445433233416) (lf 3440913) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 96218744414351) (lf 12322920488879339913230) (lf 7047274567))) (node (node (node (lf 4630814725) (lf 132507192058063) (lf 4630814725) (lf 4630814725)) (node (lf 972861642219094152) (lf 3162439) (lf 972861642219094152) (lf 972861642219094152)) (lf 12416639145) (lf 5839052823)) (node (node (lf 110512261111941) (lf 66528306077785) (lf 110512261111941) (lf 110512261111941)) (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 14832853195)) (node (node (lf 7527046280383705464964) (lf 1153056760510791870) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 32438747504683) (lf 50033081294923) (lf 15101321375)) (node (node (lf 936845489248256136) (lf 3490073) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879686313) (lf 8781650092566125265038) (lf 62129454243881))) (node (node (node (lf 4764803079) (lf 24696987758) (lf 4764803079) (lf 4764803079)) (node (lf 102814874558603) (lf 3391821) (lf 102814874558603) (lf 102814874558603)) (lf 483355) (lf 53332287348761)) (node (node (lf 5033385995) (lf 1121531563521802424) (lf 5033385995) (lf 5033385995)) (node (lf 125905692565637) (lf 3277175) (lf 125905692565637) (lf 125905692565637)) (lf 117111747289221) (lf 68725718605853)) (node (node (lf 25840603750407) (lf 3187075) (lf 25840603750407) (lf 25840603750407)) (lf 1053944579064430763) (lf 1053962173398212746) (lf 123710025212121)) (node (node (lf 117108525670533) (lf 3195173) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 123709085556881) (lf 7449960523))) (node (node (node (lf 13356032135) (lf 13724918087123332661300) (lf 13356032135) (lf 13356032135)) (node (lf 86322065875085) (lf 3473749) (lf 86322065875085) (lf 86322065875085)) (lf 8389042221) (lf 123709622509769)) (node (node (lf 42332338626571) (lf 16846250203) (lf 42332338626571) (lf 42332338626571)) (node (lf 127005338443943) (lf 3473789) (lf 127005338443943) (lf 127005338443943)) (lf 118211393167559) (lf 139103053766813)) (node (node (lf 113810124955787) (lf 3358983) (lf 113810124955787) (lf 113810124955787)) (lf 1433647) (lf 121509793849485) (lf 1925351)) (node (node (lf 100615985504407) (lf 3440941) (lf 100615985504407) (lf 100615985504407)) (lf 1098979476296204436) (lf 1794261) (lf 16175161517)))) (node (node (node (node (lf 1138823) (lf 1957999) (lf 1138823) (lf 1138823)) (node (lf 84628054252196339615170568) (lf 3244349) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12282290327) (lf 14832803989)) (node (node (lf 79791760605869319544422404) (lf 16712130791) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105014032031895) (lf 3228003) (lf 105014032031895) (lf 105014032031895)) (lf 105015642808479) (lf 9150593986187843141784)) (node (node (lf 112711552835723) (lf 16846348479) (lf 112711552835723) (lf 112711552835723)) (lf 89464347826474012186542088) (lf 12101532535098123517960) (lf 52232909873183)) (node (node (lf 97316511015053) (lf 3178773) (lf 97316511015053) (lf 97316511015053)) (lf 8781505959783715651750) (lf 131405532717255) (lf 7986798663))) (node (node (node (lf 11074084997) (lf 16040943823) (lf 11074084997) (lf 11074084997)) (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 16577667287)) (node (node (lf 110512261243017) (lf 13872496543863466164280) (lf 110512261243017) (lf 110512261243017)) (node (lf 55528894308389) (lf 3457393) (lf 55528894308389) (lf 55528894308389)) (lf 55531042086981) (lf 16846151899)) (node (node (lf 17043571204107) (lf 2105593) (lf 17043571204107) (lf 17043571204107)) (lf 32438747488267) (lf 50032947060747) (lf 14967038159)) (node (node (lf 29139004497941) (lf 3326235) (lf 29139004497941) (lf 29139004497941)) (lf 16174686381) (lf 132505178595533) (lf 62129454227529))) (node (node (node (lf 4764917767) (lf 16175194289) (lf 4764917767) (lf 4764917767)) (node (lf 120407194820747) (lf 3359055) (lf 120407194820747) (lf 120407194820747)) (lf 3959775259) (lf 53332287332425)) (node (node (lf 10403029131) (lf 68727732002907) (lf 10403029131) (lf 10403029131)) (node (lf 1026919682631049348) (lf 3449251) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1630279) (lf 68725987057741)) (node (node (lf 81605370651179753903570950) (lf 3260675) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1417261) (lf 1495245658989871172) (lf 9445746397716005191888)) (node (node (lf 954862087250813060) (lf 3211559) (lf 954862087250813060) (lf 954862087250813060)) (lf 434213) (lf 132505178546321) (lf 13355992209000575352874))) (node (node (node (lf 22541129293831) (lf 139104933028021) (lf 22541129293831) (lf 22541129293831)) (node (lf 120956816408724) (lf 3359067) (lf 120956816408724) (lf 120956816408724)) (lf 1564735) (lf 119311441666201)) (node (node (lf 15944059559941) (lf 2072701) (lf 15944059559941) (lf 15944059559941)) (node (lf 1035927981128999046) (lf 1179664) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 118210990497927) (lf 139103322218701)) (node (node (lf 113811198697607) (lf 3178761) (lf 113811198697607) (lf 113811198697607)) (lf 11142112669538808283150) (lf 14832771277) (lf 7047258181)) (node (node (lf 118209782161559) (lf 3359023) (lf 118209782161559) (lf 118209782161559)) (lf 3825655831) (lf 5973385285) (lf 16980517093)))) (node (node (node (node (lf 1409359877) (lf 62129856897071) (lf 1409359877) (lf 1409359877)) (node (lf 101715094462613) (lf 3326271) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 9003002018649834291348)) (node (node (lf 92919001325703) (lf 136905775440055) (lf 92919001325703) (lf 92919001325703)) (node (lf 105014031999119) (lf 3391845) (lf 105014031999119) (lf 105014031999119)) (lf 17248493745) (lf 6241869851)) (node (node (lf 95118293082253) (lf 16577847519) (lf 95118293082253) (lf 95118293082253)) (lf 92919941079177) (lf 119311039013001) (lf 123710025195727)) (node (node (lf 97316510998665) (lf 3211543) (lf 97316510998665) (lf 97316510998665)) (lf 8781505959233624260750) (lf 131405532717199) (lf 16040911047))) (node (node (node (lf 13221601413) (lf 16040911023) (lf 13221601413) (lf 13221601413)) (node (lf 32437673615371) (lf 3457353) (lf 32437673615371) (lf 32437673615371)) (lf 101716973658265) (lf 14967038103)) (node (node (lf 1138699) (lf 13872496542763149099064) (lf 1138699) (lf 1138699)) (node (lf 10773348927599370608644) (lf 3178869) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 11953940565911115702276) (lf 16846119067)) (node (node (lf 25839664226311) (lf 17249050873) (lf 25839664226311) (lf 25839664226311)) (lf 10994736881380318601226) (lf 12175328519691929477130) (lf 8265145767599913156766)) (node (node (lf 10182981059645553156100) (lf 3473693) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 16174686353) (lf 114912858284177) (lf 57731139051561))) (node (node (node (lf 10134560903) (lf 16174948529) (lf 10134560903) (lf 10134560903)) (node (lf 981886983952621706) (lf 3539279) (lf 981886983952621706) (lf 981886983952621706)) (lf 12550758555) (lf 48933972287513)) (node (node (lf 13624270987) (lf 1702428837122228282) (lf 13624270987) (lf 13624270987)) (node (lf 56628003282983) (lf 3187075) (lf 56628003282983) (lf 56628003282983)) (lf 47833655336967) (lf 51132995575837)) (node (node (lf 113809185431691) (lf 3326211) (lf 113809185431691) (lf 113809185431691)) (lf 1351104630041640972) (lf 12249052438445024641036) (lf 1153045214564909264)) (node (node (lf 30238650343447) (lf 3375401) (lf 30238650343447) (lf 30238650343447)) (lf 7852171301) (lf 8855446076609906966672) (lf 1925291))) (node (node (node (lf 40134925950983) (lf 139104664461493) (lf 40134925950983) (lf 40134925950983)) (node (lf 17044242358287) (lf 3244383) (lf 17044242358287) (lf 17044242358287)) (lf 1432179320012849182) (lf 123709622493337)) (node (node (lf 42333143965709) (lf 17249050875) (lf 42333143965709) (lf 42333143965709)) (node (lf 22542605918217) (lf 1376296) (lf 22542605918217) (lf 22542605918217)) (lf 127007486173319) (lf 121510330736797)) (node (node (lf 7600842263877932630150) (lf 3457291) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11142328850567594819598) (lf 14832738445) (lf 13134604255219358924836)) (node (node (lf 963870386017198214) (lf 3506479) (lf 963870386017198214) (lf 963870386017198214)) (lf 7986470967) (lf 7852499029) (lf 16980517037)))) (node (node (node (node (lf 2483134469) (lf 13503516619794991923246) (lf 2483134469) (lf 2483134469)) (node (lf 119309428007063) (lf 3195205) (lf 119309428007063) (lf 119309428007063)) (lf 31339638497305) (lf 6376054855)) (node (node (lf 92918464454789) (lf 16577650871) (lf 92918464454789) (lf 92918464454789)) (node (lf 999903581552459926) (lf 3178857) (lf 999903581552459926) (lf 999903581552459926)) (lf 17181425840) (lf 6107521051)) (node (node (lf 112710479093893) (lf 1153058960071049438) (lf 112710479093893) (lf 112710479093893)) (lf 828755251310133384) (lf 972888033719779464) (lf 15101321431)) (node (node (lf 792713258540826760) (lf 3375385) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524493969) (lf 8781650092566125297862) (lf 15503777959))) (node (node (node (lf 7231862348606289805445) (lf 1974385) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10404369013426501148682) (lf 3260747) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 16711622809) (lf 9076798002144061472918)) (node (node (lf 5033271307) (lf 136905641107641) (lf 5033271307) (lf 5033271307)) (node (lf 99517145063557) (lf 3162487) (lf 99517145063557) (lf 99517145063557)) (lf 125908377215173) (lf 68725987057755)) (node (node (lf 43433863553039) (lf 17249018097) (lf 43433863553039) (lf 43433863553039)) (lf 102815948431499) (lf 113813212455051) (lf 1585320401457348696)) (node (node (lf 99516071190661) (lf 3473695) (lf 99516071190661) (lf 99516071190661)) (lf 1499317) (lf 123709085556937) (lf 66527500509225))) (node (node (node (lf 11208351879) (lf 68727597867093) (lf 11208351879) (lf 11208351879)) (node (lf 6241361947) (lf 3277139) (lf 6241361947) (lf 6241361947)) (lf 3959791645) (lf 66526963769369)) (node (node (lf 7453250302387237781643) (lf 16980598971) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10847144912192706764806) (lf 3309947) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 56630151012359) (lf 139103322218715)) (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (lf 97318390243469) (lf 121509793849541) (lf 876647)) (node (node (lf 47832447049751) (lf 3522857) (lf 47832447049751) (lf 47832447049751)) (lf 16443187381) (lf 745557) (lf 16846250187))) (node (node (node (lf 22541666164741) (lf 1117027413064843444) (lf 22541666164741) (lf 22541666164741)) (node (lf 52228882882575) (lf 3408225) (lf 52228882882575) (lf 52228882882575)) (lf 12819292335) (lf 136904298930377)) (node (node (lf 42334217674757) (lf 16980549853) (lf 42334217674757) (lf 42334217674757)) (node (lf 57727112241161) (lf 1671244) (lf 57727112241161) (lf 57727112241161)) (lf 48933166964805) (lf 8265136760400524181660)) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (lf 131403519221927) (lf 12322920488879339946054) (lf 16443547813)) (node (node (lf 31337759301653) (lf 3227955) (lf 31337759301653) (lf 31337759301653)) (lf 93696104730989123407757334) (lf 7852433429) (lf 15369609389))))) (node (node (node (node (node (lf 141837671120900) (lf 1135039063197843628) (lf 141837671120900) (lf 141837671120900)) (node (lf 10330428896601853558792) (lf 3473719) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819292327) (lf 14564368533)) (node (node (lf 40134926016521) (lf 1684412239321022550) (lf 40134926016521) (lf 40134926016521)) (node (lf 10551960982613777399822) (lf 3539297) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1564831) (lf 8265118743802991411352)) (node (node (lf 112709673787531) (lf 17248805055) (lf 112709673787531) (lf 112709673787531)) (node (lf 10920724715757726105608) (lf 2064508) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12101460469257547055112) (lf 53332690001999)) (node (node (lf 149534722342924) (lf 3457297) (lf 149534722342924) (lf 149534722342924)) (lf 131403384971431) (lf 114912858267791) (lf 7047274535))) (node (node (node (lf 78582687194285503361908741) (lf 16175194319) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 972878684850667668) (lf 3211591) (lf 972878684850667668) (lf 972878684850667668)) (lf 12416639129) (lf 103367511432038939215052822)) (node (node (lf 92919001391241) (lf 66528306077753) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140078370853) (lf 3375473) (lf 29140078370853) (lf 29140078370853)) (lf 42336097181701) (lf 16846135515)) (node (node (lf 7527046286980976582794) (lf 1126035162746568894) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 25841543503883) (lf 58829174317131) (lf 14967070927)) (node (node (lf 936845489248239752) (lf 3522841) (lf 936845489248239752) (lf 936845489248239752)) (lf 97318390276241) (lf 8781650092016033906830) (lf 66527500755017))) (node (node (node (lf 1543626759) (lf 202317723713640) (lf 1543626759) (lf 1543626759)) (node (lf 120407060603019) (lf 3457357) (lf 120407060603019) (lf 120407060603019)) (lf 1007675) (lf 66526426882121)) (node (node (lf 5033517067) (lf 1153058410315055288) (lf 5033517067) (lf 5033517067)) (node (lf 1026919682631073957) (lf 3309943) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 125907840311429) (lf 53332555767885)) (node (node (lf 43432789794823) (lf 3195139) (lf 43432789794823) (lf 43432789794823)) (lf 1053937981860438154) (lf 1679437) (lf 123710025212113)) (node (node (lf 117110136348821) (lf 3309861) (lf 117110136348821) (lf 117110136348821)) (lf 466997) (lf 132505178579089) (lf 7449960491))) (node (node (node (lf 7305658333200028598407) (lf 13724936101521842143284) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 121506572230805) (lf 3424599) (lf 121506572230805) (lf 121506572230805)) (lf 8389042205) (lf 136904298930391)) (node (node (lf 24740957888523) (lf 16846250171) (lf 24740957888523) (lf 24740957888523)) (node (lf 127004935774343) (lf 3506557) (lf 127004935774343) (lf 127004935774343)) (lf 127007486189767) (lf 123709890928845)) (node (node (lf 113811198697611) (lf 3383707) (lf 113811198697611) (lf 113811198697611)) (lf 61026049810471) (lf 13758980237) (lf 15705358564)) (node (node (lf 118208171548823) (lf 3457325) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 1794263) (lf 16980467917)))) (node (node (node (node (lf 9262121092) (lf 62129856929871) (lf 9262121092) (lf 9262121092)) (node (lf 10330573028832560988168) (lf 3211583) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16577388711) (lf 16443416773)) (node (node (lf 84122371432583) (lf 16712130775) (lf 84122371432583) (lf 84122371432583)) (node (lf 122606218076311) (lf 3260771) (lf 122606218076311) (lf 122606218076311)) (lf 12819292335) (lf 1794139)) (node (node (lf 86321394720901) (lf 16846282975) (lf 86321394720901) (lf 86321394720901)) (lf 10920940896786378440712) (lf 119310502125765) (lf 52232641437727)) (node (node (lf 97316511015049) (lf 3277077) (lf 97316511015049) (lf 97316511015049)) (lf 8781442908838841073806) (lf 113813078204559) (lf 6912794663))) (node (node (node (lf 13221568645) (lf 16040943791) (lf 13221568645) (lf 13221568645)) (node (lf 17044376608779) (lf 3375433) (lf 17044376608779) (lf 17044376608779)) (lf 12416622761) (lf 14564384919)) (node (node (lf 6198790635083801870468) (lf 13872496543863466033208) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528088969221) (lf 3482023) (lf 55528088969221) (lf 55528088969221)) (lf 46734412128261) (lf 14967070875)) (node (node (lf 25839664226315) (lf 2105585) (lf 25839664226315) (lf 25839664226315)) (lf 58827831894059) (lf 58829040082955) (lf 122609976598687)) (node (node (lf 46731190542357) (lf 3375389) (lf 46731190542357) (lf 46731190542357)) (lf 11879653521) (lf 114912858316945) (lf 62129454227497))) (node (node (node (lf 4765048839) (lf 132507191877809) (lf 4765048839) (lf 4765048839)) (node (lf 120409073901723) (lf 3408207) (lf 120409073901723) (lf 120409073901723)) (lf 12819325099) (lf 66526963769429)) (node (node (lf 11476770955) (lf 68727732002875) (lf 11476770955) (lf 11476770955)) (node (lf 1368103) (lf 3473785) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 53332555702301)) (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 3020251173) (lf 12249052438445024641036) (lf 1013431976714764496)) (node (node (lf 954862087519248516) (lf 3260711) (lf 954862087519248516) (lf 954862087519248516)) (lf 434197) (lf 132506252353681) (lf 1958123))) (node (node (node (lf 40133315338247) (lf 136905641205973) (lf 40133315338247) (lf 40133315338247)) (node (lf 120956816408716) (lf 3391835) (lf 120956816408716) (lf 120956816408716)) (lf 34638576082975) (lf 136903762043033)) (node (node (lf 24740152582149) (lf 8389615709) (lf 24740152582149) (lf 24740152582149)) (node (lf 1035927981531652230) (lf 1245208) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 127007083520135) (lf 123709890863261)) (node (node (lf 113811198828687) (lf 3293449) (lf 113811198828687) (lf 113811198828687)) (lf 11142328850567594852390) (lf 14027432077) (lf 7852564549)) (node (node (lf 100615985488007) (lf 3408175) (lf 100615985488007) (lf 100615985488007)) (lf 7986421815) (lf 7852466261) (lf 16175112397)))) (node (node (node (node (lf 2483101701) (lf 62129856700463) (lf 2483101701) (lf 2483101701)) (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (lf 31339772715033) (lf 1761367)) (node (node (lf 110511187370119) (lf 136905775308983) (lf 110511187370119) (lf 110511187370119)) (node (lf 122606218043535) (lf 3424615) (lf 122606218043535) (lf 122606218043535)) (lf 12752191664) (lf 6376087627)) (node (node (lf 112710479126669) (lf 16577847487) (lf 112710479126669) (lf 112710479126669)) (lf 97318121808009) (lf 972891882211819716) (lf 15101321435)) (node (node (lf 114908697043081) (lf 3277079) (lf 114908697043081) (lf 114908697043081)) (lf 97318524526761) (lf 122609439662223) (lf 16040911015))) (node (node (node (lf 11074183301) (lf 131407143362735) (lf 11074183301) (lf 11074183301)) (node (lf 50029859659787) (lf 3490121) (lf 50029859659787) (lf 50029859659787)) (lf 136901614280873) (lf 16577650887)) (node (node (lf 1006739467) (lf 136905775554777) (lf 1006739467) (lf 1006739467)) (node (lf 99517413531813) (lf 3195253) (lf 99517413531813) (lf 99517413531813)) (lf 117111747322053) (lf 9224371956933029609626)) (node (node (lf 43431850270727) (lf 141304224686305) (lf 43431850270727) (lf 43431850270727)) (lf 102816082665643) (lf 12175328519692063694858) (lf 1843297)) (node (node (lf 86321931657349) (lf 3490077) (lf 86321931657349) (lf 86321931657349)) (lf 8855234388183685070992) (lf 132506252353743) (lf 66528037642313))) (node (node (node (lf 11208302727) (lf 1153054011731607728) (lf 11208302727) (lf 11208302727)) (node (lf 1286173) (lf 3162451) (lf 1286173) (lf 1286173)) (lf 16845856939) (lf 66526426865689)) (node (node (lf 11476885643) (lf 1702428286225432634) (lf 11476885643) (lf 11476885643)) (node (lf 56628540153895) (lf 3219847) (lf 56628540153895) (lf 56628540153895)) (lf 56629748359175) (lf 68725718491165)) (node (node (lf 87420906365063) (lf 3350935) (lf 87420906365063) (lf 87420906365063)) (lf 11879686315) (lf 1495245658989821964) (lf 1153045214430691536)) (node (node (lf 47830836387863) (lf 3424553) (lf 47830836387863) (lf 47830836387863)) (lf 7852171285) (lf 8855446076609906933904) (lf 16846282987))) (node (node (node (lf 13745036271621) (lf 139104664330421) (lf 13745036271621) (lf 13745036271621)) (node (lf 52228882915351) (lf 3293535) (lf 52228882915351) (lf 52228882915351)) (lf 12819325103) (lf 136903762026697)) (node (node (lf 42334217707533) (lf 16980599029) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112241189) (lf 1409068) (lf 57727112241189) (lf 57727112241189)) (lf 1035945575462789254) (lf 139103053717661)) (node (node (lf 7600842271574581174410) (lf 3490059) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 91277957943849737030778894) (lf 8117504253868195217548) (lf 2007269)) (node (node (lf 963870386419851398) (lf 3522863) (lf 963870386419851398) (lf 963870386419851398)) (lf 3691307031) (lf 6241820693) (lf 16174915757)))) (node (node (node (node (lf 4630618117) (lf 16175194347) (lf 4630618117) (lf 4630618117)) (node (lf 101715094446217) (lf 3260741) (lf 101715094446217) (lf 101715094446217)) (lf 66524279119913) (lf 7986733143)) (node (node (lf 110510650499205) (lf 1117028512710705334) (lf 110510650499205) (lf 110510650499205)) (node (lf 999903581552459918) (lf 3211625) (lf 999903581552459918) (lf 999903581552459918)) (lf 17181376688) (lf 8255135771)) (node (node (lf 112711552835717) (lf 1153058960071049406) (lf 112711552835717) (lf 112711552835717)) (lf 828759099802173576) (lf 972891882211819656) (lf 123710025162911)) (node (node (lf 936828446616682632) (lf 3408153) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849705) (lf 8191291231262545068174) (lf 1108016365720617126))) (node (node (node (lf 1105927) (lf 202317723713640) (lf 1105927) (lf 1105927)) (node (lf 87421711769739) (lf 3293515) (lf 87421711769739) (lf 87421711769739)) (lf 136901614182553) (lf 1777753)) (node (node (lf 1812062219) (lf 1153058410315284696) (lf 1812062219) (lf 1812062219)) (node (lf 125906229469349) (lf 3211639) (lf 125906229469349) (lf 125906229469349)) (lf 117111478853765) (lf 53332555816989)) (node (node (lf 25840603750411) (lf 17249018081) (lf 25840603750411) (lf 25840603750411)) (lf 129205167038635) (lf 129207314800843) (lf 193520556818524)) (node (node (lf 117108257235077) (lf 3490079) (lf 117108257235077) (lf 117108257235077)) (lf 1532085) (lf 132505178579145) (lf 108807456308923179341512744))) (node (node (node (lf 13355835527) (lf 68727597867061) (lf 13355835527) (lf 13355835527)) (node (lf 1946329101) (lf 3293523) (lf 1946329101) (lf 1946329101)) (lf 8389091373) (lf 66526426767385)) (node (node (lf 1155085) (lf 139105067163867) (lf 1155085) (lf 1155085)) (node (lf 10847144912193109417990) (lf 3342715) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12027736550504854519879) (lf 123709890977949)) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (lf 11879686309) (lf 13758980293) (lf 194620672491620)) (node (node (lf 10256777044238889312262) (lf 3244331) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 12148056213) (lf 745559) (lf 16846250155))) (node (node (node (lf 40133852209157) (lf 1135041811574325428) (lf 40133852209157) (lf 40133852209157)) (node (lf 52231030431767) (lf 3440993) (lf 52231030431767) (lf 52231030431767)) (lf 12819292319) (lf 123709622395033)) (node (node (lf 42334217805837) (lf 1153060609606975708) (lf 42334217805837) (lf 42334217805837)) (node (lf 31338833158153) (lf 1687630) (lf 31338833158153) (lf 31338833158153)) (lf 40136939708425) (lf 9298154428528259072156)) (node (node (lf 9346855575561) (lf 3244303) (lf 9346855575561) (lf 9346855575561)) (lf 105015240155279) (lf 12322848423038629232654) (lf 1892455)) (node (node (lf 48929945346069) (lf 3277107) (lf 48929945346069) (lf 48929945346069)) (lf 12819308727) (lf 102762974726248130400518164) (lf 16980222125))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc37085e89917025c051800e9913254c4c84c8789c6001c5138ad7128d32161dd89531401320e04381889407280c2f0895714c132064ff83ba98ff12d40da8c7d943e253c4c74c7b8f76143263ccc4d13092cc659883ba98ef21b463ac2b707c93196632853d0a7619ac5a74c738e122f6c0da4c3b800e30ec0da4c718496116a60bc151182d31be4b189c092ab001c4ab89548a0f141c285876d096931b64a48a26891b12341e14c6b902e2112634c3bb0ebe27fc633caa5151d319629e853b0a722d3c631c6770bd1318625a850c92bb257451a449189221ccc1504b31800e2cc44ff439187222be262fc41103e92e2e4ae8b8a98bb205c4234c4f873a313a62dc1a904e131662d78c5098af254453c8a9098ab26f4629caaf14a131460af819e989f05740ce4c4d959a28ca625c0df04e309c457842e1872e0e4c1c882e1066e0f0a624c80d108930ae0038c2b1435311e3db8659177131163db8848988704dc0c445ad8b5a2bfa620c06f0a1601240c447ff8ffe2bda61fc189187b2f2c39f47f795fa1fdc57b4be197c206ca61dcc2b131930e61dd8957140530de4068846986b1ae43a14c3397b606ca618c583185f29ec616caeb149925ee003897b18572b544a147f78fee2c0a614c7bb1771309e1138b9b0822231a612c74318472e0c4224c21908e307e5c18742955b25745568848981b303404781a686770cec57c4363856e21c41b18c1d8faa1d9a60dc59f15fd30662fd81b496ff023c5bf4c15982a2e6a60bc157001d2ebe0488bae982b18042f44c139242248c3c98b1498232114607c9ed15d62a9a606c1a3034e05445bf4c0b8c02182c4644c098f7221023f7c7e30fdd301e0c4837317622602602cad1134b2a144d249ab94f226aa601c13b031117262e48afa980318fc32f87550b962bea5ffcaeb13712ff64b3898097cb08ec5f285e097f72bd41708af897f30e8c1d88af915ea0b4c1834bf78ed621925fac13902762be457f83a3105216cc42b4bf385a60db25f8c94b000d2fbe4ae8bed930e06225c6c47b17192fae28685070f0a138a5f4c00704762f8e5f1894a904320844128766979b2f343a049ad92ae26b2538c1d505120fa410746d994e21b625f3cac314b52e8e5d187428897112c11d4a2f949a2bac5174bd797ae06d23f7c7ef0ecd207e411881e97cb296c5f1cac31351209e41388568b9b173457d47f58fea2bda4a2c9f9077508e61eb85fd036a26344a289f914ae0eec11c85e097c3263c5efcb31000d26fe4af89be97bb1cb4413859c97b717844c68ad514ad2f66112840304552f5e1dd898d15aa27e2056c0ad15e92f5632286510bc12f4e0e8820e97a3230431688c8979f1d0c5e6c18917972a045e4caaf130d2f1e380873e978b01c4169820f17870c3c5e0c9a313b32abc4ec4bbf901a248a5dec8c716092eee3dc8bb9974e1d0a5dbc94514ae17825dac84517061cfa40fc81f0ecd22fe45f8b04976723245824bb195d627b25d7c09d001d2eb64d48ac313f92eae2f185e70df52ea639f8ba7970621225d2caaf15592e8e1078ba1972a29fa5cfcaff104e2c0a5cec29d053e055c0fa4b9b844e08ac02a81f69733257c5418742972f2a145414b95959a26825c9c71d124224943eb88ea97232acc1878b8f92c627725c6c48107852e2e556884497132b8c570409f813e2bea5c3c701170b212439d8b83955a2abc5404b818d46180431485e896ff026c00740a7814e2bd25bec7bb10912dee25d852096f3127424f847908fe10cc1e14b7796ee1d543a986dd0ce52dde38c871f0ce62dbc3ab4b758e4220e40b085b90b492dce1b18af683f707ec0ff850c96e32aa4422448f90d621b443485e907862d4c38e888f091e24925b1c8ff10da2d9c245c48b16c52d9646d8b6496df1ba436e85e896db1c74447892096cf21a45b38b53111e247a5b5c7211072248a3fdc7fb15ed2da624588dd12412d9e43588690bd22d4c5b2c7171245088e1118aee8ce7199c3394b63891e0f0a5b0c8ff119223742164b5f835606bc5994b5d848e09aa5adc4a709462cce0038b330bc12d663a987570c521c5c339c6730bd10ea60ac8153001d0cb6196813f06e500ee0348083010a2bd457d83a910ae1f943f887f7169a1d9c3ca87970a360c6c301803b09952d5e3f687e10ecd2d5645c832096a720bc41a876696a3216c45a49e7955e279a5a7c5210a3e12e425d876709de003a5a6c7cf0a42147c3bc87950ecd12162428af8969729f45a4cae314892d1e1558354968b16ec39e870b15fd1fce58387f315f92d0e581882910ad2d06385873c967f2a443af4b3d864a0dca59dc6db0bd12ce65968856966f001c4a98950966b1d043a1870b0d9e2bfc2d78afc963f2c7c0038b3394ba2cc6552894c965f1b3c36887e795fa1f9c5834b2d8f9e0c8418f877b0f2e1d9a595c425085e0f0a594c82310ad2c9e53e89b195c626c2592c9b915d629ea591c8c9118e21b444a83c2885b10dc21683c29643199433885e8963f1afc36585e0963b1fbc57e4b1b8da21d0a58cc5bf0b662bf42948afe962f178452c8949157e222a58ac41103ce227a589c61307c621f2588c7b70cb222aa172caf505ca2be2587c5a90976167429e800e863b0c7457a40d581aa1512586c59d0b4a03542a14b0b916a22ac1f7888a96131434282804509c5) (ReplayFast.packedGroup 6 0xd94139817d0af205da0cec19d15d90a7e14f8af285470a8c57942a185422bca0cfc19f15d906960d28aec8b47168c57f44cb8a8e132a0e7c257039d07360fc81cc8393095c0fc81c8899313ec264466b95f619ac58246679602199c58241f183e22bca0f9c1f315e5079e57981e715dd1ffe57e87ff160d0d761ae8af682372bdc08d8af0822b0454578411995fa2bb408c8af6874f2bdc57a83a715d90e5e57c8af7072e2bd21d6caf7075a2c0a1d5caed07562bda1cccaf707322be208fcaf7023e2bf2088caed02222bda0bdc3650af209cc0bd417986ca09cc2bc817d02f1068e0d18aec8343068457641a7834e2bb25bbcb0516f22bca2b6c56d15f9047657e811d15e116be57e8aed0b5e2bfa2d5cafd160216ac57f45698ad22bf22b7c56f15f9043657e810d15ed041e57e810715d9044e57e811315d92c7658e8b028b832bec57685c115f9171657e8b010b8a2bb23f9c7f3160516fe5818afb0b7e2bf22e1cafd1606170c58045c796062bb42e38afc8ce72c143398b008aeb15d457e46f98df22bc22b1c56315f915962b28afc8ae315c457e46e996021ba458346f7960e1bdc57846f195e22c1c3788b0096df2c1c5b78b008e931d2458046db95fa1b6c58046f595fa1bd457846e795fa1b9c58046ed95fa2c043768b068dfb095c2a387370df91b9658386e515e11b8e57e86e315e11bbe57e8af10dde2c0237dc8ed0e6e151c37d472d8e5a2bfa38dcaff0e362c0238ec71d16011cc63988af28e2f1c5c58047458e8a2c023a3c74716011cd639b82730af21cd2394caf30e522bfa397caf30e5e2bfa399caff0e662bca395c72b15e50a5e14b8af285b70b6c580472396021c8c579471f95e61c7c580471995e61c6458047578eae2c023a7c74f16011d363a68b008eab1d5458046ff91da095c2a386fe927f2bcc5828b0716ee2c021d1caf907462c0a1d0caed07422be2496c92d160924a6582893f16010ec658183b115e90ed658183b515d920c641888370ecd0456576811515ed2326494886d119134964598c6394fe2b2e5668aca8817248c205891c8df32c1c37c8afc91ff248449188ff111a21a43e7876696c3236446d8b6110d221ac3b385e90cd62c8a5b0cbd118c62d82691c18b030e020c09c839a853b0a7411482a101a2322a690c18b030e020c09e839b95ea0e6c57c4d1f8cea19a42f44d1d810e020c57d867f8cfe2bba68dc0850315346646c882d1245345e3aa87570e362dba68acd150e4e1cb42f44d158b4a168c49286370a7217a2689c13b030d2ff65fe85849a2310cc21483c29a1f04ec09e8af315f2120c1cc84969a1b10d40dc822a931324dc5b7875292e304b44b8495f93120c3c4af89da980b21740d786570422301445a497181c208bc0c080c913022bac4b84d0b85aa0b4c62b459f8a7a167a4b1c96313ed1fae3f58af69a1314ec2cf4d0789ca167a112c22515dd34164238d03830e34065588cff950a262267ec85d10be280a050c0cb01412cee3738b3a99f716f43a987550db62c8214cccf500c20a6267cc1a70226305c0d24a0394060eea67bc65d0e8133d614c829f0c6a07d2679cc0f06e533c619b8477071933be02980d3001d33b6034831e99d7020c674c65d1799324e2138c92981b30345794ce785322bca605cc0b160912260b1824b09120a7a658ccb115f1339624f8b2b08f61272606cb7f020a3032671c21119c3258c4d34cdf846208bc5984cdd83ae334a55ecad51579336e52e85e099b30f64165429b85362bca5f1c29d15e521be4378b04975b25043aa40ad815a2bba51bc1d70c96083a4dcccbf0315259e095818092b32f8c11e495381f603a4003494992be28da392c3bb175a08f216dc72515e5076e09d81831302260c4b3895912ca26e452285530aae14a429384a5094e1d7c6538a8b15221c3c267894912a632dc4e68951000e076c028828907e20da416d4cd789a21e9c285486f887621ba66ac4a50aad331e663885699a7178452e8aa503a625340034a2f8b0a28bc2854c9f89a2133c65a8ca7193e293a668c233045e2d6a667c4a513a6155c518cb49146132d62c18cb50b09333624f843119972e3424e4cc991fe2c1a0b9c05302e5231e582888d118d331e3f8881e90df21bc464439387262be2662c943000d330e005800d01653306005800d0161123657c8489091932fe4b1898a993b029404c800e871f0e3c57c4c9792b232723ecc59f0b4a1f642a14395872a2be25f4c289050e074c5f44be397c6001a4a7c94f192d32f60f08cbb8bc2265456b8a5898af1d7c62b800693a7197c3d8850c92af255c4e94cb9877607844fd8ad7132932de0c1898112ce29342c2858309a232d62678ca699670c8c22b8373101a247a658c337071532be228849c995b25745674cab8b062ff60c28bfd1499089e113822b00aa0286014800e812b0254050800e9953089c5774ca78a4a149c633c5e10ebe319c52e4ca58e4a248a3c3c78f0f0e142a42ac8551605328e369855685632a3c4a6837306ea0c9c19482d305aa001c3af82b10f6a0c42650c32706e5327e4ac8a450aa532765228556993714942948b5b0aad326624f849d08f22caa64bca8f0ebd2a36546875e8e471c8c57f4c95899e1612649c4310785324623c82410539323e167879e991b11e424d46f38346069c0a88bae8dc3)) (q (ReplayFast.packedGroup 6 0x14fe29f8afe8a772bfc29d8afc8b1b163457f45918b222bfa2c9c59315fd16562ca8afe89d32bec2748afe89e713cc57f416195fe2be40b08aec904b2bfc4128b0290572bfc581882b15f105be57f8af902de2bca0afcaff15da057c579482995f220a4581419383262bb20c7c18f15d90e7657c8af5073a2bb21d2caf7074a2bd21cfcaf916060e7c57a43b396062bd41d98aec875f2bb41d78af48dbf2c0436f8af08a732bf429c8afe8e4f1c9c57f471595fe1c545804247848e2bc259acb5d15e115de2bb8afc965b2c145ac8b008ea31d4458047538ea62c02110c22115dd19fe57d867f1601085e10b8aee8cdb2bbc3368afa8cdf2bbc3378b048cd32c043348aee8ccb2c043328afa96432bec5908b008a2b145457d45138a262bea340cb0516021a045774677960a19dc57d450f8a1e2bea338cb010ce22bea33ecafb160219f458246878e6e07e427d86868d1b1cdc27d88a103f21a32344c1f90e6e228434446858e6e13ec45086848ff32bf43fc8b068ffb2bdc3fe8afc8fd71fac57e4b13969a2bea47ec8fd160d23ee47d8b0691ef23dc58347e995ee1fa45834941965a2bd21adc35b15ed0d7e1af8af68fc72c0c3f18afc8fc32c0c3f08b068fdb2c0c3f68b06909b2134581484b90962c0a3f8cb030fe22bda3f2cb030fca2bda090caf115fa048457b411795e22bf408b8aec86b30d6457b436186c22bda084caf702122bc2082caf7020a2bb20ccc19915d909961328af0821f2bc40878aec831b0634576410395e2040c576410b95fa042c57846dd960e1b7458047f596061fd458345878b0e2bfa427c84f160516d657d8aed0b6a2bfa2d8cb0115fe16c457d45898b122bfa2d4cafd15f616a457f493d96062d1457645bd95fa2c042de8afa8b972c0457d85cb15d9172658085c9160520f659a8aec8b672c0c57d85b315fd16b658185ad15f916de5818b010b6e2bfa2e7cb031602173c57645b996022bfc2dc8aec8b9b2c0c2e68aec8b772c0c57685bb15fd175639b817d0a8e15e441e85d491eb23d4583485190a22c0a3a5c74b160124ce5828b0712662c0249dcb05127a2c0a49acb05126a2c1a495c92b160d24e65818939160d24be4978b02926f2c0c5808937160d24c6583893b160121ee5808941160521e64988b0090a7214c581483b91da228443d468b91422c4a1d4c8ed114221e21a6c8a109f607e434542cd869a0b3212bcaf907522bb2093c257069a151c0be812689ef13ec27b44f98af213e21b2c365107a15e441d4b5796062d5c5834b5396a62be2405c34d11da20f42a3880a900323b441e854710012026476834d0a8e2022401c8ed069a20f4401487f91da21fa163c2f1069a0b1a43ec8a110f916862d08afe96cb2c1c5b28b00871b0e3457c4b4f95f62d3c57e4b0d8a8e2c3457f4805869a151c41e880491d723b447540d58af20352403c8ed0a8e0d3441e880696db2c145b68b0096d72be457f8b6b1601094e12b825284a309cc12b825084db09b4578426984d22bc2135c26b15e109be1378af086830d0457c4349869a0d221a2c365069a0d1219fc33f15ed0cee19d8af686f70dec57c435786ae2bda1bcc37915f10ce657b833915f10d0e1a18af8867b0cf457b434786ca0d341a3434b86ca0d2a1c4c38915f10e161c28af8870f0e1c57c438387062be2189c31315e90c5618a8af485c72be41718af485db0bc4176437d86fa2be2173c2e715e90bbe1b282ee85d70d9417882ea85d30d9417882e8913f228444f41f784e607da0fac1f903e9072e0fc82570395122e2458af88883228417881f908810cde57c833715ed2da65838b6915f1238e4718b0684930924578424f849e2bca1bfc37f15f111de23b8af888fb11f457c4295852a2bca148c29115e5121e2438af289072bcc2418af888ff11fc579447988f22bca2cec59d15fd16962d28afe8b4f169c57f4b7596022bb457c8b7515fd131e2638afc89732bf425c8afa8ae715cc57e4b0f95fa2bfc5878afa8987130c57e44b795fa12dc57d44c5898a2bf22b5c56b15f912fe25f8afa89772bf425d8afa897b12f457d44c189822bea190c32115e9230e4618b04845708ac577422984522bba59ccaf516722c0a462c8c5160923064608b048a3b147457d4b23960a2c8c583451b8a362bea290c52115f5147e28f8afa8a2f145c57d485790ae2c0a5b1cb0515f22c1c5b18b008ff71fec58340b383f213ec17880b28ba715e441e84fb0a8e05f42e945d18e6e15e42a3883d09f617422ebc73702fa15e441e84fb0bad176639b883d09f6151c0be85d88a23144457d409995f6026457a40ab95f62bb40558af4832f065c576419183222bb2051cafb01462bba10fc21f15dd086e10d8aee81532bec57680a915dd027e04f8aec81372bb404d8aee814b2bec0528af4832b06545764317862e2bd2056c0ad15f5027657a809d15d90246576809115e9066e0cd8aec815f0bc40fc817d015d0ede1b2883d02fa0bc41a683b685970bc416542c985e20d34164455d8aba2bf22b0c56115f9150e2a385428a8b15e42a2455f8abe2bf22a0c54115fd159e2b38afc8a7b2bf429e8afe8ab3156457e455b8ab62bf2058c17d09f60bc40584129869a095c2a381288247095c1a6817d024504961a6854702fa04920b8c36504e605f40b8417586ca15e40be817482ef) (ReplayFast.packedGroup 6 0x356e5428ab09ab3332448e888f16dd355e21988c89aab29e44e342d78f4a0b5c1874b1d963a207c42b4d538ac2146a6a8c7330b49353e39985a29a9b02243dd8311108e275c5668aaa9a9714ec27ac4f50ecd352657189e29a8f1f9c3b34d45864e342a6a1c63f0cb214826a0c719160134fe31a8b6e9a7b1abc2f44d3b83ce2f8a69cc681176534de11f82689a6b079c14e4d338942155a698c22d050d34be08e800e9a5b148c2d04d2b9432262c0c34d298cb219740564d278e66249268fc2711a3b03341364d19847e09b268bc1a90421345643388b096532ca45ab4d11827a061a687c05705dd343637b8d098dca17a2683c5e70c522c3267dc63f0cb2147a67cc103021e003a67ac43519d933c644f891c99db06e41114ce58c0e09c266cc23f053d333618d83d9063d0966141825904152a665578a990f21331e2ab84a3160d330e3e68aa915c62a82523caaf148d33060888baf001e0b8c18d4b6190ce22ba4fdcad713f60eea583c5570aa612946534b05856e0b9418c466b8cd619dc2f44aff83162bee4c38aaf15021d0a57cc3e30c26073257ac0df01ee03cc37c826e95e7127424f8477165520c657f883115f1232658288c9160d23fe58288ff160d2bbe5828afb15ea2d84583429d95f62bbc14e8af296032bbc68f8b00996334745804ca595fe34645834c9d95fe2c1c68b8b0095fb2bf468a8afe960734445824af79a1e2bda578caf115de343457a498996062c044c48b068b3f2bf42cf8afe85e30bc466c486f90de2bd25d6cb03175a2c0264ccafb193a2bd2648caf119222bca410caff1a0e2bea3eccaff10422c0a2a3caff0a8e1f6240fc81f1605089e1138aee83f307e467a8af2853307e414c8af2891b12345794c7595ea31d457b4c7198e22bca649caf919e22bda646ccb115ed322e6768af4981b339457a4aed95da2bbc6068af698ef2c0c6638af698cb2bcc6528b0089132be42448af298bf2bcc64c8af498b32bec6458aee98a332345794c4f95e62bf467c8aec984f324c577409595de025457a4b3b999a2bba2bccafd1a122bfa27dcafd16762c02139c2f109f607e4661417d85e213ec0be8cc082e705f4139857902e5305e57e8b0119f62bea1b1cb0515ee0d8c57a4c1595de09cc60a42e195ee2be41708af498272bd45828b0718ee2bda248caff15f212445794baf95da2ebc57a4b7f95da2dfc57746f395da2bd43798af2914322845778c1315e530065828afd15f6319457f4bf983f2317a5facaed15e6314457f4bdd95ea2be45768c4f15e52f6657e8aff15da31645794bd1960a09cc6138aee8dc32bf43708b0697572bb460b8af297372bbc1398b9a97272c0c5ee8afe8fdf2c0c3f78afc96f72bf45bd8afa91db23b45c98b00973b2fe45814b7995da30045804b4396862be25b3cbd915dd209e581882715fd2d765e88b0496b32c0c5fa8afa96ab2bb40fc8b9d15e51cde39b854711da2eaa01dcb0300762bda419c83315fd20de57f883715f120d641a8af89047208c581482d905a2bfa417c82f15f1237e46f8b0691c3238458348d991b22c1a133c26715e1070e0e18af0838f071c57841c5838a2bc2449c8931609225644a8b04911b2234582424195e20904579424395e2090c57948b7916e2c125a6cb0516aa2bd245cc8b9160921c64388b0490eb21d45834869960a21a458348f991f22c1a145c28b15e50a3e1478af2851b0a34579438b87162be244bc897160922464488b0483df07bc579486d960a21b4583487790ee2c1a439c873160909561398254837f06fc57741b795de06dc57841bb95de06ec57841b995e206e457741c183822bba0dec1bd15dd07b60f68aee962b2bbc57988a11629078e57781e315e5084e1098aee83cb2bbc0f28af288572bd42158aee8b33166457f44eb89d62bea273cafb09ce2bfa278c4f115fd223e4478b04968b2c1c5828b0116ce2be246dc8db160d20e657f883915f1123e5828af91602123c58348dd91ba2c1a45ec8bd160922ee45d8b04884f109c577443995de10e457a4437960a10dc57a443188622bba21acaef086a2bd221fcb0515ea10fc577421984322bba219c433160910a62148b04842b0854577421d843a2bba21ecb05087a2bba58ccafb16322c0a341cafb160a1a0c57742c5858a2bda15dcaf705762bd2160c2c115e90afe15f8af485870b0c57b45198a322bea18cc31915e90c6e18d8af4856f2bd415b8af685732bdc15c8af4863f0c7c57a42bd857a2bd2217c42f15e910962128af496572cac57a442d960a10b457a40a795de029c576443b960a10ec57a4b2996522c0a0f4c1e915dd13b62768afa83d707ac57744ef89de2bea27ac4f515fd024e57d809315d9025e57d809715dd023e577808f15d909161228af08497092c579424d849a2bca11fcaf1047e2bca1c0c38115f1163e2c78afe85270a4c57945978b2e2bfa2cdc59b15fd054e57c815315d9056657c815915d9056e57f815b15d9055657f815515d9162e2c58afe82db2bfc0b68af882cf2be40b38afe82a32bb40a88af282c72be40b18af282d32be40b48af282af2bb40ab8af282d72bfc0b58af282cb2bcc0b28afe82bb2bcc57c815d15d91bae58086eb15e121ae582886b160d19e657d867915dd19ee582867b15dd19d6577867516011c86580872115fd139657f84e515f5))) (q (q (ReplayFast.packedGroup 6 0xbcc60c836d1b860824328865b0965370e100827f0e7932be2328781154a27fc4c78c19040e0754603c45f07751e06547894d180e0aa41558caf0f020c3c16982d5000e14bc3af478185ee0dc43e287810ebd32be19483270ebe001c68581d3061e1e140284c0786aa0c1c188832905aa1db43af489591f622543f786cd1b8624ec6578dd9180e1054219843b16062e3424e884d076a215404180f71b4e260c4c38ae3155e29144d18a810aae154c25085231bd637bc39e8211041e36d438081a903a2248c2d18c9108b2017c0b880cb04d137be36680f70106369c4c18ae3148a155c2508553130e2abc4de84430c7e196c28b84e90a4202bc0088029005609a411684590482248c09c8701050607540e98def000e14b45ea8c8594be11946424df194020eea6f7c94d154a27fc6f6c465077537ae6f587010e7a18fc32d8de49bd710cc5c68b03082a249445d8de50cb61cf4107870b1bcf07446484de58a2e148402c84f8980f379c6f28dd911f622543f786cd1b8624ec24f849b109a0ec41da885508da121c48c808301ee369c09c8983130e2b8c5578a4513462a042ab85530e7a148c3858db50b46017c0b880b501a2032c13481a90412074c6f483290f8a301a6f4c6970e16362c29b84af12aa29026f3cdd91b8622543f78caf11f61b3449d863f0cb62ecc3bb88090fa61f3c6ef887307c6127c24d85e91bba0ec41da8855090e020c07b8da71b42260c5718a450aae12842908059015e13e400581710b4537966e188950fde32bc49d849f11f624ec4268bbd11821ddc30288090bd236fc3e883e31bba24726ecc93b087a376424f4c3d81ee30f46dd4dd9887a370c44a87ef195e23ec49d884d0762376433d8bb310e6377a6ecc43d0bd237646ef4de3987a369a6f0c24317c5377e5c6849a9bb310f41de81b9093637646ee8ddf07ca1dec24382c9001200b40fb82229bbf1ddc40487d1116e24726eec6a30d5e09b26ecc43d1736121a6dfc77710fd32be6578dbe9baf139428b4dbf8bc623ec49d888f117e2ef43bb843310fd32be47d87370bc624ec33786290c5a32bc4268dcf0fa22472657ccaf1b21369e07b818a995f0efc6578dd0912b370c47d87650ec2202444a87610eca24ec44688231b7e373c2f48da70dc610f4460887f07c609b435a86af1239373e2f38629118d369e6df8823111a1d8449d85e90dc6375c6d3891d08661abc6e74dd78dc624ec47486b51606373e57c88c09b7f22343b0893b0c02181430388c108662c0c6d3845904d9231e48e892508a623aa44ac8fb0ec2370c49d8dbf112a231c43f48959276373c4398dd9177a22546eb83c29bb716fc6d84dd99276373c5818dd78c1621cc3b08af908b2369a6dfc93b1b7d3756137810b0ade0d1c42b849308b5374e2f486e304923746137826d00620732463c3dd118d373e21e88c69b9b184c5cd4dcb993e16126e4ca7d15022b8c5578a45146a142c26884cf198d371e20b830e9b8b056c27b494595aa2512662cad51989370e23488fa9b83121c4924dbf911a22fa6d8c4b70a2d36a62af85391b3719ac28b4d8b8e161c245f3c53711fb17845f38a3a91f724ec3fa87f31b52362c6cd88fb11fa2ecc6848683093e0ec46d883b49b7b26e45434dbb8272061a6d8c08701ee18fc34086cf15fd35161ba83291a89368e65481cf1b3b08a40158ca89b2b1a043ab4d8b927636a46d88d8b0de23654684849f15f221543a987570d5e19ca6c5c93b1b3a1ae46c54d9d9b7621546d88da916ae24ec6d18d9d0ce6199c38a89889b3b2ecc5de8d9d0e9a21ac4498db78e2a17a26d1cdbb076a21543f987f501fe36c46d48b57127634844c18ae3148a155c2508db70cfa368c5de4db78fe624ec5ab877f198e185c5b78d8a83b704ec042818303b6260c2ed8ae3148a331a6d8c93b1b5236c41d8849e9b6324ec5ab8da90fe61fb43fa8dbb109a0ed442a80f70106062c6d88987155e2a046ca8db71b72362a6ddc93b1b52127a6d9c4791b6536e635c873c9b5717340448daa9b6f1c04446891c9b6b154c39e85230e021672684ccc916ba302c6844db388fe0f0a6d8c63f0cb62ecc5de886b0f32368628b8da10a3d36be2a98557194e0aac6d6c76d062136ae32d893d0b7629f45438ae3143229144d38cc703ae083a6d4c43316ae1fb46cd88fb1b4d1bf630086870bce1bf26d3c93b103e22345c6891e9b4b002c00680af0a41368e3cc85169b4300bc2654d9f89e21cbc2ce4d9d96de23f444988be9b3724ec6c54d998422083c39e85f703ae075435d8d978bc2297c53c8a01079e0eea6cac8fb1b15364e041818295f309bc136803115f13646581849e9b172d5c3f6881f111a362c6648d8f923e36364368b8c9b1723dc6c4c8dd1b0f2c0c46043458fbe115c1a24d85959a275a4f9caaf13e510ae034808508560c7a6c1c7f50d9a1fda6c0c6cd0da204826bfc25504d535c61ad83371ae135f635585a09af70f843be82cc9af316942d086ab0a8535de64c831a9aeb12141c94d738d6a09526b8cb2b063135be0158c748237042408d800e9ab72a0c6ad883e9adb132c28e40a180a6028250aca17142935ae595847d093132ee65d81de99df0e3467783929ad301542094d678632359664982b706b60f0c23e838c9ac7120c1ca4d618f2e0bb26afc0830f7235760c58d01108d) (ReplayFast.packedGroup 6 0x1ba46d04e4b9bde37d45804e498cb21d0a723c6591799391621c8b3909320c642038d0e9c8717943424e3f925e209a6f6c91d09ca227a65bc6cd151f384c39f48ef8d9a378a3dfc46904dd1e1628d853d18b1136625d851a83b70c3444a892f1c7203dc71f8e35101a208c40f8829173e2d5c3b48139030e260c4c3898515c62abc5668a45134628cc26c80850cbe335c3c281db198e108c51b47858d721b4c3a98701196d13661868e3901ee38d44068829173e208c5ab8139030e260c5718a45154223bc22f8985159a275c4c08aeb149a27b44c38aaf159e207c3bc87691c7e24bc44a8ded0b0a133428d8069151e1d7c3c284d90f1e108c18744d982722ff465584cd0f7e13643c6878f0a4a145c1ba863f08da11c424c8cfd082a22c2547ca8f1bdb1c043a98755164231b623486de951f2a3c55289ff01ee061c4c38aaf137a268c5fe84cd0a2e18fc5388dec91df0ca4293855311de1f3254ec75f09c231b454547bf8f0a1d7c3df8a8915aa2a72720c2d505a231a271fc30d1c7238d44118829173e2d5c38586cd187938f6266851a9c771b343a142b1983212744c6898f08da121456a8aa502722a2451282b10ebe20642714e39925e2c7263ec0830dde1d4c38b87210e3a17a409d85eb0312261c4c28aaf159a268c4eb8a3304220c44286802107a606d41558c7d096938de5528a1e9c6b24bc42b4c2b985612ca6c1c0070a5a1782404c7650ec22022647c881191d31de3148688861b0eb401d830d18ee38944288aed95da38b263bc03b061a1f943fb83ad112a31dc42885cf0b9a16ec62f8d830cba1ef404484231c6a1d0c5438dc91432269c12f82109c6b127c62f8115093a120c23c847f08820f641ed87729bf31c646fc4e2d834a38b40d34e33822a069c0d1815d175600b40158b730ee611541344e318de638a4716c11117550c361d6892f061a2cea4eec95316fe069471681a6932304440074953820a05540d1484b94be1782186c03b0fca1fc43b3877f0fee1fd444a8c771096173c2e685bb1b0619743a18a8715022a0c50c8aaf150a27744d38a3515a238c421187bd01121a7c6d5850b0a1a22cc45a821100361334269888110be1e7c167830d056a270c4e38ad514f2250c4c88953183138c649783ad181931de49783ad18ed38be39085a49c5b04440ad800e9c57154c294852718ad38a60d281a3020a2eba713c1d5041d389624f8c2708f21272711c1b704d100ee01d8e15875a38464978b3a9aab1cfc3a1870b0cb216ca65dc04d0c4a32ea60ac49f1c22309a5f4c439063d2d66277851a963309a439b86a918292706243849c9317235c479403b8076121c497894b875a12723b9cb7304d208fc1a5469f8f662d4201dc7e50fe21d9c3bf87f70fea0eb444a892f0d3e1dcc36b80f5007631dc2e485b703b604ec21181831306261c5718aaf148a268c51b8cc6807700ec04285c88ee724bc1d6869f093e105424e889518ee30345c685c90b6e020c1e2865f0f7a300c4c38985155e2b344d189d714660844188850d004630643b982b51aaa264234fc69f0fee03d444a8d83125e0eb432e8743150e28644c58c0d115f020c0c5469f9c2a105444a87f51b0624bc1d6865d0e862a0c5428ad1150e28644c589a7138229f45718ae1148a1f943f887670efe1fdc63b88230d3e154c2ab88af010a020c03b806b0b662d6458c8b2b1c3a001c38585270a4a110c4a5894d17d22b0c552847115b227fc46b83bb10be23ca457c2110306008c0968e1e8d3f1f943f8876710460eb44978c771c2a105444a87f51b0619743a18a83150a2b445438a19134e270453e8ae315c21dfc3fb80f101ca387c042808300d605fc2d98b2b1c3a001c385844308f6253434f8aa508e227fc1dd885f11e622bc4658e219102247a70fc20f146e08440ea81d3000e250c4a38ad515ae263455f888b115e217c42e81b49c2b24bc70a4c8b8106322a34fc69f050d30ee2fd8c3a9c3b2cac1728c928d3f0a240e981d501e20394003894d154a27fc22283bb17d2217c34f88f29acf0b946b34e1b8aa6155c2938529094a129c62b4dad8ee636b270bc79d0631225670b889508660eb449d8cca9c331c2c61f4e179276225470ac3ad093d384e6958a869c2311dc24e4e0f9362260a706ca0f08e531ce32d84a709461cf4108869718e5382e21d8e09890a1262703c48309393816385813b179927ae50c89ea912b24ec44a83a31b23127423b8d909bef00e42644c9f887a127a4eacc9f1b9628bc5278a4d0c922b8c5758a4513aa37da701c2d5061d380616d87548253069c0d280cb025200240bd4dff83463516029817a91f735141b9489591f611a444a4dfd9bf619cc36f87190ea537ee3ab87550dd61b7c6fcc71f0bd137de18782d5198d37d636f8df38e2a1d4a6f7c7570eaa1bac36f871b0bd1225644a893b10aa37ae24e8caf893e10cc5c64895912a24ec6578dd98eae1d5435186eb0e3a17a2657c6730dbe2cb260cc5fb004606d25eac0f71b76260c57189e308be1b3452285530aae261456689d713022bac4f68965130e2abc54089bd134604e4041846517aa0eec20b82d1195e0aa41834bd593f227f44ff8a0115aa2b0c5528a79131a286c51d878114be3064194832717aa1a5c6e182010e792f565ea8b410a6d370e34e8697050530661aa82a90556)) (q (ReplayFast.packedGroup 6 0x190c18681db076a038c07787f3074604e435e81890bc2261452e8acd154a275c4a6800706a62e72235c1db076a0e8c09c885510a60ec4426830d112a020c211846b0da61fcc5ab80f71b26260c4c38ae3155e29144d18a37141a11742aa820f042239740ea81d3035a06bc0d583271b0625c22aac423010604e407b8d93130e2abc4d18a37130a2b344eb89bd13062b8c522877f0c7e197c32b8a351b5e139c28b851f094200bc057855500a634b251ac45d0d721b0c3a685e10e02297c53c8a01146a11c423183ba946b09741434a0d8de228d43ab8753042218a40d4826d04e2377406685e91cb218144fcc8dd19911b4e23581db076a22541d8842301060e8c09c885510a60c3450680f71b26260c4c38ae3155e29144d1845f08ca11a451b8a35041e08440ea83bb13f2280456a8a79131a297c60c86d30aad295e6f78df516411b4e36086d30bc128d631f865f1cca1d5435c86eb0dbe155c2f484a11c9d283623581db076a22541d8842301060e8c42a8853061a283423481391b26261c55789a30846020c3778e650eae1d4c10881a91bba2c843de8c7c941b04e407986ef1cca2fbc06f89a30b9b316c108446b83b60ed444a83b10846020c1d1813910aa2134186865d0b9a1fcc5ab80f71b26260c4c3898515c62abc56689e3148a268c54089d7146e083c10881d503a60f3c23586cf08ba06bc0d58d830aa511ae108877f079e11ac2ab85531b5a17ec6398ca7134f139c6da446b879e1aec36385e114b6295c5618ad5141a263423581b5064a0aa41aa45cd861a11a444a81db07620ed41d181390cba0c344d385cd15f6364a2e6cbd501de038c3f7877f0cba108c041813917de17324d3c65d0846020c09c86c90d7a269c6c98987155e268c22f8a37041e17840ea8c84934f1af4364865d0846020c09c80ef01c624f44d0c9a1159a26140c4493d946e334c10745cd93462b3c70f444580a605c400580ae85630a9c188423583ae1c2414441db83b6214459d81db10a20c3444a82350b8e173c2dd865d05622d5c606877f1cfa108c0a5844501fe1b3c6d54445981a173c2e3849f093a2e3423d83db07ba111406f81031b561ae47314445893a11b42e785bb0e163984138822d0d720a1c592893c856322540ed82350b9e19742dd85cd0b8e214418686cd1aaa11a45418a8515a22a045578a35150e28644d38c0d084602243de821119ae3724286802301d6387a11ac1db10a20c3444a823501e60ac43f98b570efe39f46dd8983130e2b8c5578a45134611142e485b70cbe02146068423146e08441308cc6888b0c3411a80f303b6225442882b116ae39f46dd898115d627b44c38aaf1502260c5718a4502721dfc3f9865d0d9e155c2a9873d0e161c1438485b3010a333c25185e114be29e4548875f06521f141b9846d09390ac61868469046b076c4288235093e12745c6847b07b60f7415886f11cf6347473142b1912a076c4288c0d0846020c18682350fe6369c4c38aaf134628dc4c28acd1466275c4c08aeb13da2a044de849d171a0f14242813908da2d5c3bf865d041e08440e984450e1616cc3de850b0622143415582b0888b0a1c2228d98846b22540ed8851181a108c1868e7301ee39dc4c18987130226145718aaf15d62b344f1897313462a044b289ed13ae28cc6aa85c90b6e197c042813b1cfe11943de820f04220c4428681d503a6008c60c834f046939fe0ed88511cfb121424e4d558d9a3552739ce730b7d0b36166831a9cf70ffc137827108a20f6c1e14e79845a09b273bc8af1b762bca73ac6170bd139ce2e185c70b5a02144144ded8b3a102c6f64e118c56146a0edc1db1c2139c62ce8e6f8e4e17a25a1c7570ea61c545804b298c7e19643aa49d599921a2c136481f8d721b3433f875683b7076c4ea830d1c72207c4978b430252209a40fc92f103e2ca272cce5904d9399e3ab875312371c5c590481f93aa24bc0ed81a5034e33e4606805f02b6056471c830d112a215c40f87690ef2146c044891a9ccb18fc32e875693ab24bc4ea8b289cc709b46b98cc893ab0c3423489d49bff134c28549d59c7224bc5a1830d00d2076c44a8e651cc609cc42b8b9f103e1da46ff891b829620343de84230cbe037c67c803f1cce37247348e6d09462754386849d101a11b448d87530dd61b7c2f4861716b60c9c29483730aa62d244f74e6d8aae39ae518850c9cd31c2c67b4e678d721b343a9891b0939398e5d781031cc5399649781db0126027c67c800f1cc7068c0688e61893e127413483db1719397e6708e5d841e08440ea81d3035a06ac5984c9b9936154a72dc4a30a1939663a986af04a9360e6c183ba9caf394c089810704ae39565bf81a49ca7069c0d1815316fd394627d8576928715cc28d47818126027c289800f020e15da11ac98d131e2b54552894313f21e0400383bb046a03226c1c9ff14022a9453c894d14be360a723c65915fd39164d18d169c7f1d4c3ab8cab8e2e2c02414c13b0e16391a0edce3f0276076c18688951c7203dc4978857101a208c40f882916ae1da43bc877b1c8a328c6f28087030a260c4c28ae3159a29145198bfd0e021c3c3a987550d7218fc66b8cc6994704ec3858cb697fb06145fe8cab1306134426784d30a5214945718b5b194e29146514de58cfe1d546f28e4f8c62145a726c67f0eae) (q (ReplayFast.packedGroup 6 0xd463f7882306a111fe213847f12e10d463f9830d08d20d4471a83a3027a214c1d887e30fde1fcc066889511360334243849b130e309c4eb8241146b1cc469d4987819a121c24d8c27130e0904474826d037608542f487311921261e06687e3061a309c1208dd4913719742118ceb03121c045198987090e226c55789231346126c107844103a20efc6f088ea94671c046e0446b89d611aa50fcc59169d28060b4800e88d719b428b43518fc61fbc3f980cd061a2094235885306a127fe0858d2e93db09c44f1c1bb0bd125c60f2841286a311a44b88351090e1ccc491859d0ace14e4475845904dd0d463cc835093af1bd437185e8934f120c0b783928da7139c36985a10aee05940b584bb001d25c62b186f50dc6367c2f4487d84e209bc0db823f001d207e0b2800e8fdb159c2d147458a7a1682235c7ef104a38d21a8c4871a4d076e1688cbc819b076c1d883b510a62154066835100d2021c658851f0a421d5c3aa86310c121a8c2f4435188d603340ed83b5061a0d4407b83a30272215442987450fda2d5c3bf818513062b8c522881f16021b7471f481f90121d5c3aa86b916de185c3188cc71c9920265a18c9d0dba2c023a2c46b019a076c1da830d06a203dc1d1813910aa214c1d8884d112a20243a28185130626145718acd148a28cc43e881f0f7a335c28584d31c361ae471f481f903e34cc6f2487d830a260c5718a450c7e1d5c3aa86b90e02155c25085ed1bca191c2528b0710362ff23a2cb430fc219fc58086690e8a1a942d1859d00be13da3f0c7210ea903360ed83b5061a0d4407b846b074604e442a88530762213444a8dbb1306261c4c0898515c62abc5758acd13c6291454a89bd150229344eb897100d2021c4d387ed0fc22d5c3bf80cd0e1627b439e86b90d9e27dc24d8c2708622374664891f10fa18143cc851e93db18fc321864f1a8633ec4f68ca7094213343d982ab0eea16141aa88a906ce0c224d3c6cd0e86155c2508d4292e30c340ed83b506a203dc1d18dbb130e2abc54089bd08d604e442a88530762213444a89710e16328c3f68b570efe269c39e86b90d9e27dc24d8c2711ba2754491891f0d5e18cc39a49f788da2e3414381b91cf1269e38580f71b7626045758a4d13062b8c52281390c7e1964321864f13da269c61e49ed8aa215fc25084cd0a2d269e4c28acd13ae260c5718a950a92329c3d982ab0eea22a41884971861a076c1da835101ee0e8c6dd8985159a28cc4c38aaf150226f44c18ae3148a11ac09c885510a60ec4426889512e21fb43f08b5713da03343de850b0a1a13342518db50d721b3c35d89f70e021c9c39685e9037609b41168283050e0fcc65d40cd93da139c4d386b90d9e27dc393872d0bd219e40dd851f04e209b40668c5893ef167458686b30d6227524f6c63f0cb2139c6d08cfb0a2e128430886090aae154436785230b420284138497181ee36ec4c28acd13ae261c5578a8113062b8c5708a4510121b3422f8de30e8639242a987010e0a1c242918ded119623cc45488a519fa2546168830e86a311ac0ed885510a60d444a88b010db638fa4a8c7570eaa253638e84fa918f2d0c27d86690e361d522aac71d1132231a1a8c7e30fde1fcc23581db076a0e8c09c88550762213444a83510aaa01a40438a1f0e1636ec4c38981155e2bac5408a4d0e821cfc31f8cfb146a1af45a784cd14b602d42c2857f15862064414ca3b0a6915561a888950fe6076c1da87ef0efe0e8c09c83b1061a06044c0898515d62b3452689d70aaa1c2c4148971187e190c32786bd0bc2296452d8a5f15ae2b0c53c8a2714762a44500894d06520c9c3af85350f660aac2bf830b009e13822aac35103b60ed41d188950fe61fbc3bf83b1061a155409c8181130e2abc5678a810e862f3436486bd0e12178452c8a5f15ae29e455f8a9114022534194875f10b61ecc585494d88be260457589ed08ca0eec23882d106d90d4644a87f303b60ed43f7877f08d60e8c09c88550762213418680ef01c60d44034808700da001c4a3894d12a22b5c5528a79144e27fc52e8a91143e1c2c51a8741150e2a045418a19155e2a144fb8a5115a22e7434f8b250ebe138440c8584973b107c20c8c06964b1a7c3af8329103216141b8862305fa22ca51ac6430c9e350c67d85e1096e13ac34785e8943f021c03484e70da6147c2ce83538cf219b47374351861a076c1da80e301de22543f983a302720ec41a8841f0832287c3858971031230fc321864f13021af41a94a1f83b60ed41d181390aaa2f3c18681db076a15541d8889506a2106420f87f307461b2435e80e301de04e40c48bcd13021c241a9caeb0bc227b452f8a5d14f22a94500894d0776001c192846f17e50d460ed83b5074604e41a9897106a22f3a506c6791bb525c63858bcc86a322541a987f303b60ec44b88aaf159e1a7c35e86c9061a0ed407787ef0efe0e8c09c8189179a26044c2870915d62b342f0896513da275c5198a5d06a22a943de8a1f18c125c60ed83b5074604e45f64785896e17a2369c55f0f090d461da80e301de0e8c09c83b10bc2296452f8a5d15ae29e45528a271402253426f8007173a0b4c1a882a700a22fcc1f9846f07750d4e0ed83b5074604e41a98e190aab225432c863f0fde076c42a884d09ce145c6ed855f172639c21a9c8950c9e) (ReplayFast.packedGroup 6 0x389275fc41f11692c7e2c28371099e0c9c58f4ebd8652253a59cc5c716723aee04383509d73079c39782a09d6f131c0074eb583c6003a759c7290e5e17a2758c9391c493abe20a8b2b042209040d482689d5b182c1d44b398b8e0d440348085087224bc59c4eab8d921af42f04ea99272317a753c92f18193a963b78cd29d4725742854ea19c6e336a74fc2e302d20e4a74ec24107853a6e150845105353a6613382229d2f1a7c45a8b3f1442334a74ac33708b53a4e09581869d231b24384884a9d1f038c0c34e8d8a7a168a745c6231115313e6278093013e35645d581a29cff13a473f47198e3213ec333871f0ea91c663ab87530e3219ca4e7c1e105be273c4cb4e898e861b443f94e87855e0c42742c4cd0b093a0e0d381a31d03027c12b4df59bea08a273fca9b0fb139e60a08e77845e0a1a739c7150ce539c63a98565183539960d5807f0421398643384b514422aea72cc1ad0421393e004800b02f52d665bf81a690af2f7c36486bd19b5208e42b88230fdd15ce3f7857316b10b3666682cc991f0c3c64788b29c9b0b6c3a94e3989c638d65158ac6959330e4564888a9c530b447144e338cba02a46a145558fde208c3f9887b0aaa13ea718c089041e0c3c1fb8e2985aa222a70ec1a70346054c5d74e1985520c426fac2250862073a6f6c4fb0e3a19a43aa4deb90f230326f2c71d1bb71c5c2f44dd590f238fa23bc4771919374e4aa8a410a69373e53084dd14b5370631f865b087a2eca6d5c48516a60e426d0c8911779367e2428b5307253666042865f1b25104e02e805b082535a602b8d689b271edc2864d91810a147a630c05318c131ee03480930122196c63d4d8b93ea0dc26c1c81510222cfa6b8c92b1c1135ae36586bf0bc12abe2d484e9155d35966ad8cf68247002400681230b5e056c04881a49ab3044c083800e9aab05b4171839291f3223c3968935124a33042ce8b8d11f218ac21988c29a7727ac559482d906620b43b34d2f86aa039c22e8b309a5b0a1c144822f046207545984d2780d2069a68ec15b02aa003a551cd5b0e7d207640e8a611545299e0418a6699a717e425a4cc799fe2ac44244a978b5216742d2853d19322a5a660c88f0e5a247265dc7ad0f46253a659c811108932c60c5818901c603bc0998bde992724b452f424584e209bc0dc824507853216494867318e531f638a8539183531ce3ab8ab70ea93186017800e988b1a8c60d4c218346069c0ad815517e3027c0074b9d8cb63082577c1a3034e05545d74aeb82722b8e4238ad79a02062256ac67d12521d323cbc00f0ece18bc3cb8066959b24a43398754958710ec1904ac1988a24a2157c84b19b62cfc1578bde956f1c6c27d4aaf8b42158629c8561154b2a8428c410d821a047c0074a978b1e164c54b8b0f0a352a8633c866d0bd12a5e02e84e9152e2a6e25c851a952f14e429d87670a3e146c3cf84b7152b18b42f44a93896e19e428c4a8d8a221682545cbaf001e1eec04f4a89887a2a16496849894f30e4419b8a779656125a537c9130b450afe15f887107c929b633b8db094cf19743dc842310922acc5588ce1197e2e5c107818904fa1d02532c93515dd15563b285548f0304143c04a1787362e724c9ca171325272650b89c893c3285c4f0499b942e266a425ca791095298e53c8a76947f29e451f4a2b94f228aa510ca79144125be53c896e933329e44cc4a3d954a28f2514caa51451273e55289ce94c32b0c5464979958625e21ddcac30775296e5618bf094b32b0c5604a0995ae28224bbcad712ed001e56b8006944b2b5c55b4a1d95ae28724e2cad71389281e56a8a0694332b5451249cb95aa272a1feca1907f9032650c80c8804f28640134969950a25a2028ca8500a129265428a4894a72a1452949b7950a26da4b2caaf12c9256e557895a82f32abc0bc4a0b959a282a313cacd0c4d1f3657187cc8eeb2b8c3ba46a195c61a822ffcae30bfd25865718960940b2bac502494795d6251a3e6caa10f991e4654d879094172a5c3c84775952a1dd23afca930ebd2826545875e940f2a243af46a194de1a82502ca6d0d41189e53386268bff298c2ff49fd94ca17fa2f0ca610bc125e652d85e092ef29642f043fd94160ff24baca0907f925ce50383fc92d728141fe43bb93fa0eea064c979019125a64bb80c892cb25d4064496192e60322028c96b00a1256e4b48050928f2594028402792c2009a0bcc95b004d001e4a3800682ef05e4006817693ef27dc2434aef885a2bba227c44f196530f649a8d588aab179c2aa4c13877e374a603c3571ae1123e49a848e91ff24d447f48ed8bce23b2600c3971ac92d1649a8b4496c724d45b14781873a330228ac5150f012ff61d58e3297f30e5c70e4b05872e2c125f7c62d1b9d2fb634b8d8a8857021c2154bd58b5230025cec3c11ad52de632e8b78865b11bc196480992622022463c5ab118d295e2d88a5696db24ac59d4b6592563032579c39b15e52d0e1d38e30965b0e9c7144b2587323052583c3991b212b861cc849e95230e846c84a83925a37aa52fc3a5181924fe499893e94bb0e9462f4a51822e2f62248c16f0921215e2df8856949b0e646494a4592522cb24e0c93116c9261e21b8c1292e324a45b6489b8c762fe23f1c48307210d461a883b50b8f171c71c4351819a0d4442888551381))))) (q (q (q (ReplayFast.packedGroup 6 0x2d2465f85531ee2061c291860102563ada7c3c41508721ef44594f858d4a150a74cc0951d313e0e3de80870a193e065f18f53042a3db27bfc6010d093df63278b329403058c5004f7b81963c5c7bcc00902493dde0368b3698c71cec631869e9e73254479c4f7588be32021fec2d107f93dce27480990a3d3dc607b8da70aae01a425085209edf18043444f6d823609a2739c7531ce61d5a7b5c4e5161d3cbe6fd87530ce237e240fc05b001d170e31d82a28aab155415a437f82d6207a14dcbe306fe0a6a2aac999138d076e0ed85c310f615547974f69819a2d422aac1db0aa9136e24184da9ecf121c26d4f65833e06dc68e4f63861e0c4416a82ab167d38d62718e3511153d8665f81889ebf06ac5ef4f5d911a1d9a7a4c7030d7e1cf275dc8dd184d171e46e8f4883b7171c1da8ebb03b53d6e6d989249eb309045814f57864e0db27aac0e312a93d4e0f18be29e6319bc7984f5190ba2c2a0edc5c703b60e8a27ac6ab09e93b1605486830a41384616a8374941b384429047f38152067a3f7c0e112aa35ac39f87430e06193c2f045bf8cd622fa27ac6b1123911ae041865d179d0d46475892683b71fcc2e383b509ea04f41d8892f075a16fc0ed87ef109a0d4406680690106121c2358a0d151e09bc762849a941b121c2e3892f075a076c3808a33124622643cc8a0d0bd21ad43df446b88d615c4547851b0f3228ca7a7c9230c66247a2d6c2d1061113d62e383b509ea16b244bc8970bd13d360a482d306e93d2e15583089e93309c24d4f47837209c2235c9d70ae211aa7a2c24104dd1b4e0378135031116b62e3884d0fde16b40ed83b106a2033404186d29e870aac1884bf181262fc227ac5ad0b8e1fbc42685630ae213d275dc5c71d760ec227ac4e70b3a2e0428b41b183c232f44ca81b1000d13c651f8b3e898713c42f484c5098613d40074eb79d66168a751cea315012f660db82248e8b059c3a244f380d22f62278c4f109e63adc3b34f419756078c14d4f3f8cba02a467d4f3d83e20a8279dc4e70ecd3c3642d8f0c9e730c4418782d31db934d63368d34943f2a8450f4f3790d617a279ac4cf0c92142a799c23108de0a1a4a6c88f1249246e48d894d182d287650e84b49e63223c5de4667948a13ec38e86670ea93c4e1178dd29c7f01ec59b45759c7e1d4c3ab871d0699076e0ed85c31e2615d4797c753019a0b6a48dcc1712361d5a647cd851596323a796c2a7083e0c42795c135025e2f7a738cc730ea639c431584fa9e5319ac5a74f2783e2019a0edc5c7076a076c1d185c69e4b19ec2f44ec38c7e3b0a791c88f112217a443983c29e4323a435683c31122249278fc72b0bd134b614481d31a59076e0ed87f289b71cc449243cb841e08241e581ab187237c42f084db166d254620c89509e3b116412944d5976e13546624f1b899a167278cc4151606379e6f3820e9e2b27dc24d41db8b8e0ec475d81da9d571cc42f441db83b622525b3c72b0486378402d829e955f0b5418341db819a076a40dc81b05aa160c1b880c70a6915ce1128b6703ed076e2e383b1075a037c78c89ff007e2abc09e8187130a2f245ca8d85150215cc32e8083084633dc3a18211041e1c1c38186c91d5632f40ed8993077206d22b9cf1913fe16fc04b85729cff1cac6f04aaf8b8e0ec478c89ff02d63c5404b8e7f155d3c662e3846907593c5e06581749e2b020c1a84f1390a6171a788c85d0ca622d2784cf091be13c3e0e882809e1b1ecc15587749dc7168c14d82a10a723b8a785c07b17bd36f66de87408bff21742ff4f09864e2cda783c67f015a147a782ca3f0a692d463918752963b35244f745c78b8e21ec2e18b1c83b325540ec8c388f631ec45a84f0386360c8420082ee9e0315dc2ce84c50e353bfe51084b49dfb02b418f4db780d20c6a38dc71b1b6d37d631a86311bea12ec28c495f9c0a120c1c8838d02560b3c4af81889df33aac7788ef89def208c77b806d00f22552411c0e30262061a2e3c5c7125e208a77dc0b512a93be676c87030bc13bde0c5818901c603bc77ac13712a9353e0b78d4e9de704ac09c8d4e9de3193c3a14eef8e2629d64bc8a749ddb1c9c2ce4eeb872201741c64ee9801600340574ee7886206e41f24ee585423b8e228825297d302b45f44237929e2cfc66d8237166d3b863278cda9dbf0d9c1854edd85520a9c5984edb86ea27cc4de4ed98e7e1d043218eaa951f03cc54741db855206c40ed83069cff16fc04b8e7e951f1b445474ed78e5e208276ac65d15fd3b4e21d84989da312341704ecf81da2cda766c9ff10f93b2e26884d3167e0aac188830b07d60b7a72cc41d1cb13b2604a800f036e08aa4bdc9d710f91fde21688c08b8f22542e387f686b30d6418d401f803e04064bd81009d1722cc745850a9d8f0ae41904eaf9d5e125a744c5eb0bd1141e2838c79031131fe11582230c5e07da2e3c0cd0b8d214616f84b5144227422e3c5c710a202141a84b3997f60e4a428cc7f0906171c59c8351010e10e4428849898ff171c59c85ad18fe1964079813d030e2f245408e889d8b09046134ebf90be3afa63fc0cd18fe120c753c92f093931fe2e38ea7010e2ce42d68659027a06244c28b951b0a313463f8ec09c271c2c09d8e130e813b0e380874098ff1ef4211850d04220c446d685fb00460a9c63f4ec1925e) (ReplayFast.packedGroup 6 0x15d258ec089060a0be417f8415163a1a0420c841f10f2022433a821716021a0404380691b2a3f741a08feb0b9e0ed424c829503493fae04080751e1202246a08b01010e3fac3a986df109234ee69d8d2e9fd73c242dc8749102e210c5548d491a5e090c1364fdd810e02246ca8075010201a47ee85750b72212455989631fd33f9c704c3a11c113f9e784814b102e0dc27efc3a1182915d62ba8c6d0db93f762e783b509320694204805b18fd36561d5849e963b0224034841504562c740de8fdc963b02240438069082a08ac03a8081163a079c0f18bab001e36540e08df90bd209347e4c487053d36560f1800f03ca10546d983c304960a7c6fc86131b2a24a469c4d958832107c7e44b1d9b2a0f1c58e4d958112021c0348415045610644948d951bbd303e4218c0f06e9365649481b907c6127c7f28d94963b02240438069082a08ac17c82ff00ea02047ef81b903823f9c2f4863510f21d5424f85cf0b720e841d5814b1e12205c1b88b1d1a5d3f9e0438fe10dba21e424f8fe588d20eaa7f1c6df1fc31c5c43c87509fbf10547eec8791bbd3f260f281e31f913f6e007825103c53f660f385e89b2b24cc69c4d3f8d0224cc6ca8d3f0ea907a6123824903d13f5e67c8268932304144c84fd5844608a4303866f0bd13c261928f089fa7133c2bf4f1b822e14e42d7857709421de4282882d1e353f460dd867b045507a600781e907853f3e38486410e793f36382884a8c9b1d0c39f86190c9a1c146194fcb974e1d025c9c91d0fba2e4a7e4c3c3001e110c05a8b309f8f1e2c188830b07d6013c271881705bd3f1635c8b849f871a442f985e09f231714498891b1e7b15d45224ecb8e623cf24c4c5b71311340e0968bde98cb236c4904af5923e3d3c44f44db8fd61ff43b3448981ea1006681884887bb12141cd84988683120c1d0849885372744765428f8f76210a0f8c48303e20a3c14d8a0105410a6e57a82da851f2bd416d800b03e23e3c1478af5090624c41508be3070231944e08f1c83e33e3c1478af5090624c424d839b0682100c0f8800900160b6c14d844103ea226c1df85e704a6136c14f429b83ce08745b7875083e32bd416d8af5090624c424d8403051e3e3c1cd83410f720e847c881f1001a058c244829f184e035c04181f50c5e1d443768da7080233fc1ca8ab1186d07c6201800f02d2078c0f8829f08822dbc1df83dd04a61ad4664428f95ea120c498849b06823e3c1d0839b1f221bc47e1829b047e3f1c1388fc508060a3c3a887530c5e07d47bc856e9f8b2bd437884831f1e0e6c1a0893109363f0c14d823f1f8a2bd437884831f1e0e6c1d083411262126c7e18fc704e20a6c121811d05b60a843a8875302de174c5904fc78536090c11f83db088210142018fc5038a37e42f482a109b70e0426d4fc5801e05a416d82a085371bc413683db0882100c16d829a9f87120c613824104da3f060db82151402339a7dec163001d2bd67c88f8f07360e841a08af5090624ac3dc8fbd0d72126c613841511ba33243bb885910922d4c555891f159622044564fbd9f223e3c1cd83a106822bd4241892b0936309c3dc8fbd11ba3f043808aa30e7e204c4078a87150232fc5d28ef71a421d7a7e0c92311420e041504fbd9f223e3c1cd83a106822bd4241892b0936309c0b78fbd0e020a8414f8fbf88b222827decf8f07360d043dc8ba89f4733fc5588d209f43331c0c5496792ce0a8257ac7b90106108c7d080f315e93e86211865d010622bc7b88ed51f3e3e8c4c286210d220fdc0258cbd172a17dc1084af58cba037c07b86f904e206a41088aad134510061678f7115ea126c2008fa09a431ebc424437d8d9619443a143419f1e0d041be839b0742120c49a8c4901063e447de8923123e3d3c632872b0e66103c3cd85e91f7e0bb435c86f70dc21804304803f00ca015c0798d210baa260c4c28519169231343dd8f3519353ef649a8b6991ba3eda1a0c93509063edc7c7839b16d21eec1d08483126a31247c888dd0682090412780f31a362f2467f8a8115623efc7de897116dd3ef632d8fbc9f7f23fc66487311e6d3ef646e86b90e7a0dee3808c3712450d0646e8483126a31241d0839b08b62bd41a0837b123e248c632888d0e02196c3b388af10d22f246648a811b713eee4578cff15622df27dac723053d32e61fb804b1971312621e849a96d324d42418fb711ba2da22e1c6330b852da61e08fb5126a3e3c1d0839b1f22120c5b4849b087a22e445d808319921ae47dc86e101ee369c4c18cff16922ac42ab84a118920e5422a81f919ce018c02a851c9f7318cc31d82a09f6719dc4358bb296d324d47d98b691d571cac7554fb5926a3e3c24183811f723ed4149845912453ee649a84831f6f2c0c24d4fb59f1e0de424188dd08b53ece33b886b117d3ec60d784b29f5f061c0c58041029e01dc52d897e9f5b108c7d14fab99fe2ac44224fa9950233da7d3c06b00ee2cda7d2c6b918493e8e041865d0316083c5ca89849f43037c07980f704821be41e183db04e1338e0d48ce29f3f020c32e8dbc9f3b20346114f9b9b0a0a941834f9981ea1ffa7cbcc8f1f2b2aac4244f718846020c7b8830e9f270b941cc831a9f230e647c7c483125612727c6c93109393e2e581893509313e2666388ae9ee3276c67f818a9d6f03dc35c8a7d150e)) (q (ReplayFast.packedGroup 6 0x400e5438cbf1b4e0c32800cda701ee260c5e48b49150236d27ffc6b90d9e09c2017c51f005e145a7fec20f04fa06227fdc187031203940368bde9ff306dc005800916fe33e463f827104d20f0435482549fef33e40cf4ff589ce2d5a7f9ca25157d3fc603a8dfe9ecb3cfc05484e909ca15cc67c8f649fdb34740cf47e58fca1fc43b34fe981ca2cda7f3c07901e2062a7efc85f11693f765fd831e9db7020c1a04e27882e389a5f2c92f07623032226cfe90935030e061844d17c9340e0998d029cc7176c2518bea879f098c1e78be09cab0b241f24e1b894e1432704c79d00ca13e269dc33f08b5349e034832095db000c0028aec9a4b138c25285089663266c0ef8c3904620a02576c99312aa08bc1318463036529be385873e9463098c13b8208835b3ccc0d681ff05060a2411984711405207e0d381a5006308ac11480cb0062207a505c1a50346024c67c48f9984233e4049815b034919360d181031ca915d632e8d2519ed140e1198cda883f052c47d43418272062217fc7371efd0be63408bbc829b0534497814d060a0be417f808700ea0204281857506820eac4248aa9156635244b1892b125a106420f8b311e1216bc40b8fe708be0dbc23a83bb14210d0620a80690112021c17c83050aea0d040ce8497025611b46078817171a12041f443418a060d040448087060a01d4034841501be193408c811502220414367800f11f218fc114822b03c606a47f6884891f33f7424b464d81be15d40a6830505fe01d40408849155235244968419083e3c241aa4575882a021c2b3c3a10acb121424b4503829a021c03485030742349c0d28257021e0444234892a8a070d040448087060a140c1d589dd15da349c40b870b023204543678aa28a0705341a08089010e0c1417c82ff00ea02040348415125624b420c841f10923c245548ab31a92258c5988d2f022e067c0958371102e34740db822b044609c43178f7e88a33c24697414d868211440a686d10d7213fc5188087082a140c24f808900d2126c5c68a0b0aca21b44888cc8829b13fc5188451010e1054281849f011201a4505814d101a126c2b2c3ab171a12041f4819f08d22e3443685651992159c537414d8aea0c140a688428acb1b842b288f887d3057c68e815b037a31fa0a6ca3108a2021c20a8503093e0eac1d0834101120be403a808100d234ec1938325029909e63fc882c829b001c4be8b3715622e5c5598963155226c41e38df107d20dd4095814d033e037c39f864d04f2098a69dcab312c625ec1b74a0b88a2021c20a849f07560e842ba830505fe01d40408419083e3c247048a0b1a76211a704cd3b1a41282e4088815129e117464044ff88a2021c20a849f07560e842ba8341060a0be417f807501021b3c07f84ff14162aa45be4c978d4a168a505cd4916920d542ab8327094a2cdc6c144ff81fe210c5548aab1a922d241aa8557064e0ca423184a509fe2cdc7848a0b167d28c62288087082a127c1d583a10aea0d0418282f905fe01d4040881714621b3c07f8c5d08c62aa45558d4916920d5470d8f0909a2282e1f78a0a9463114c2368087082a127c1d08575102e0c1417c8a310256303a518c4150a06127c229846d010e0e842ba8817010201d417f830506820eac228808905f201a40cf81131ab228c411182290c0e073c1e280df102e31745548ab31a92258c1aa8c971e1128c60e881e30e16052c76d828888a7105424d4451810e1054281849f074215d4044830505f201a42288117033e04ac2298817108e2acc4b1837512f711b424d4453822e34740db822b044618bc4eb827088a3021c20a8503093e0eac1d085750682022418282f905fe01d404080690936114c22886cd16fa2aa45558d4916920f1c59883e707de3f7c06f83550aae0c9c19484a509fe2cdc59f8d831415114e236881718ba2acc4b183750256052c0cf8db319f2078c6764451882a022404385750a06127c1d5849b068201a42288ced17191146204897b031a040c67c81e300c607ac6868453045609b422882550786398c2f2868510d9114e68681bb037217a41e1845319921ddc402853f0f9e16824bdc19f17ea016c68e81b718fd140e04384151c12140c20a8087011228c42ba8341060a0be4034897b0b5e126c24f840903323f7c5c68fef83723d1c115862f1a193f7e1a08089082a2c662438b8d03722c647a34b319e120d5422f80eb166125ee2e88817022e21245598963093611b41ba814b03ce078c4bd4d958df2126c1378f47081211441e14b1f89363d1c5c64503810e02242ba8341060a0be403a80810a0616bc7ef84151b2a21245598aa712c630b458f8feb890e126a58fc8170e16052c58f8aa2992f10541f483750936052c2434503882a021c6ca80ff06821b3c2ba8305093621247ee8aa90a06325a518c57506820224043830500d2105411182290c7e3fac24d45058aae28c42824fed95522ac44d88b49172e098c2ab8fcf19a13fae7ee8fe983722e327eec84915622e5c41e84868aeb021c20a8574963b1b3439d43418112021c18282f905fe01a420a8b1d04521a0420c841f10f20d042bac3b5093d0d06044808710f20d041d58b3a868302240348087044608a443c8b0100ea02042ba85b910922aa45598d4912c63fa41a084871e1234bc73f4575811221e458086810c0e) (q (ReplayFast.packedGroup 6 0x2e946908f77201633144e181db1a4240340418a89201f1ee4424500d890a0e640c4812b07260b3c1e487b9125a403480743c9861e0c2c1e482b49eef360c7bb834095c324b4570500f86822a22806cedb160d402e099806d187d402640680f503b6141c7cc90078da22ed2802c13b027220e2800c869117d3e660798f989ed733fc5588c5c8a0f03d4079870b0a0e3da641984da9de7331c0c4450781ea03cc53385070cb619640ed8c931de62a22283c0f501e6299c38480ed01c2141c03789551ad63da47b54ff59b06211216ec3f105b93dae0438c928a0f03d40798a6703b603b407085071fea3daa643c78f009e321a7fac0f501e63bf27b5c7090e161d0c5e78a8102662e940038a2709c61e2c3d1884689af076c3db8cdb109638dc5ef8ac7096a135c3b78b0a8a0f3dac07a80f301da299c38487050e161c0428386cb179e04ac7c2c5a70ab61692544c48507322a22283ccdb1c6e340c2834f6b81ea03cc53387090e0a03b407084cd1ed61b2c39c8d6b19b6255471b8d0300de141a7b5c4cd01ea03cc53381db1ed61eec0438ef3090a0e647c286590cb62a227ecca7f0e853e1675187429ed703d40798a6719263da662381da9dfb1b443ff4ef3810e1eec776ccc70681299e38587010b523adc29c853d0a76299c50f4b0f8b52169428c816d161d299e38587011d6e14f429c85a903b63bb454b85a514ce2f546308d9a9ddb1c2c7544eb78b521674754c4e709b52a962d487eb0ffa1d9c273859d0a72157c5524e17874a0adc5b987eb0ffa0d2c3b380d301b6385c2d34b318b52085c59885e909ca07ac7b585189663179c29c81f700c616724fbc487090a205c38587b9090a2e341e2848708da211c66c8aa3181e2acc32186b905a20b4c63789f7166235aa749c485073212726bcc81706ea211c16787b71df930ce2fd80231865356e40788429a570b6c3a84cd99ab61d025d0c65b0112108c1088ba10e81325e30f878918cd31b6034850b17e12f663858838897b12f428e4afb853e0a841218fd891df190c39d412780160b1c093803c909b13940fa482b8b4a20963018eb28fcb00342748d788fb31b342ab46038a3e180c28d478381063b522a3c783061d05960b28cd889eb084c13442958e461d52017c02f09ce1f9401784e70b661f8406682c1052a2d5a1d9c3b11d510b06004809f19f22fd214ac2c109ea076c366801101ee0a541d98083115e19443228de3130635245a485570aa61a5c66d8e37147a12cc3ad82ab0a6e031c1aa43b3852a18fc0ed80f709ea1b34066802f09ce139400585b318b2151a14ac295058213d406683b28a8f148425f8eb30a8d0ece0ed86cd01ee0e7c760429589ea0a5431f83b30e53197444a44c199b638dc25943b38fc2033401784e709ca002c2d98c59036e0eca14ac7e1019a0b040ed80f709ea1b3401784e709ca002c2d9839f18b206dc14a83b38a422f6401a84c1051609a214ac4f503b61b343948b4914fa1cec38087e1058203dc1cf81b70016316406685b3154221341218853076636cc2498ced04da0a5464b47298fc213d40ed86cd058203dc1cf800b18b203342d985570aa61284291852115421ca442685a310a60ecc6d98295092633b21d9cde1043a126a1cfcafb115d0b0601784e70016002464c839f10561f6416083b11e050e7e0058c990b660ecc290863f09ea076c36680cd005e139c004839f0e02209406f803307623c0c0b785a30a46154c5a48a7d0e8520960058c990b660ecc290863f09ea076c36683b1104a1d0a1d9c1db09ea1b34066802f09ce13942d984bf006a3acc1d980f70a8d0e7e0058c9909ea076c36680cd0fc200bc27380090b66148431f88ef01be33e4019873b14fa2a1c5a48cbf0aa6148c1cf8f031a9d23be0058c990b66148431f84f503b61b3406683b301ee1cec53e8a87169232fc2a98523104a0e7e1cf8ef3030d20962d981db09ea1b343f080cd076603dc53e8b490aa6148c01784e71a9e002c64c80091e063adc01b827087670ecc37947f183aa082a028c1d300e20b4c0a28050898316cc26084bf0fb21d9c2f48eb30a7e168a3f0c4691fea00ba2a3c5b303b6128426084bf0aae1f643b385e9149614fc65f8e930b4513d627a887b0b661f8227ac5b3005e139c3f28b2116ae31b47b443538d6213d4205889e805f16cc017835316421c545cf859d0d4a3da21a9c5b3104a00bc31f81db06a61f64260851b00d2028c04f87f10a8e04ac0c48bc9150238ec5ab454783b6002c2a385e70bca1a2444a47f18e02076c5ab88ef0fe10d4e69585b30016076c1a985a11afa1f4c2a14d2b904a16cc04f8d2b0a363bb42ce43538b662094017863f06a616747c2851b00d2076c5ab87d30d9a1d9c80087f09f0b16cc1a9859d104a3bb626087d30ecd34ae2d9802f0c52027c695851a86a716cc017835302561c042d9802f00163bb428d8c99019a3acc67586769ddb18a4695c4bf1cdd20962d9802f0016076c3b28825200a146c25084bf007200d48038d070bd240246be8eed0256076c3b285231f0a1acc13581db0d9e03d42a78d2b149535f66be85a4a01316cc802851b006a03345fa50078b6620943b2802f0016401c0ed5005904a1d942d9802f0c7e002c0ed8069013e00ac0149005200f2c8438a859d1f0a3da643d8f68a00b076c7ff81db0e86) (ReplayFast.packedGroup 6 0x19bc792467b8872411478a892d120a03346dd8981179233fc5ff8a81156219ec76190551b9b2ecc7988bbd0bd222446e6505598d61c9a790c49b1b1a332233dc1391e4218fc341866f0cf617a43479054a0af21b44605055819a32cc42487410e8632ec3848f0f19b53c8621c8f20a0a7018c02d85a6a09f24b46ab8dde9e4303344968845101a2ecc7988bbd11222e6c30983e30bd22e347908922920b411478a892d02722414340904f0ea2414c82a84692065415649684391e61414e49684391e622dba827c4391e2a24b438e87170bd21a0480d8dde9e2b03348228dbb19fe2ac478a904ea0a31d8c3b08364a09f211443c88170e4221243db867f209b16c43aa4f15a08a04e421c80cd1b7626045e48cff17fe2a045588d792096412438289070e7e24ac35c86bf1e29412e7788f0f88721ae436586c91256126c2368b8d0372347c1368095045a3c3c67650499096385e42288490f56360a6bcc6430e121d02483c6bd0e0a1cfa482c18713022f2467f8bb115022ac452f88791256324c70a83a50872125c236847b171a24144838d79056e412458d8e3b0242385a824cd290641411e1cd8564960b10e41cd8b05064141161cd84390ac936f60348d291b7911f61cd847d092d410e12a826885e30e647a38271091606dc24b8439184e10243bd82f0a083126c23d8b8d04aa06e41138268a07f331c0c2503d8d3623ca226c879089a08aa6ecc8791bb140ee0788079030940e62d884e50a3d40de1cc8496a06b037c13750338dbe1bac2f450318f4a2cfa2a8c5510aa617cc25944f189e214da817c1af04110ab620e82ad0621349659b8955167e28b43da8d24a05b16dc725502b8daa06bc1314e639456212c32a8e62a05318c428f50278d72154c377502588723b24114822b03d6278a811c93114ad40863f3901f8ff21d9a2b9c9e30ae540763d78b3e953f1e1c2858a09144e138a3e0ca09153e1f0280dc3bd03822e6a80ccd010309405e06f8552964704e40c380130681224e4498bbc91c324cc790848e81af115406b825491bf227c49348979102249a359c6b304a9224e449876711c2237c44b83c29127224c4718b22a02b236c46e8673085a404e6d083c29bb725c46ed8920a0231e4c26d496d974a210248dc5bd1252246a471c8e30bd10236662896d01194036245838c9f271eac4244f07908a076a750c7ab108136de42481da9b232acc4244be98f6e2fa26b3c7b7107d334e42e8ea119a533be38784cf145d305e0358bde982321e452f4c099f560622575c4bb0aed26862de891a8f8f021c6014791856a27243af4507971e1e42204c399080f0cdc5b943c9940e342c4e183c887cf141c07a80f301be096c12f83e70266101c03581d308121f1c1cc848510f2126420a89a1040d25ee3fe88308f8f21e40e9806b02663b6c4c0898517fe2e54103841512f60a02204c3e701be03d4079850704b6101c0e9806b0266097c1d28189130226145ff8b950502081c236841519dd101e3e383a5080e2c145b984db06723e4a203c3a50872127c4948497007e076c6e7840715d616f42044aeb80de2baa204c67f015a08a420481f70c6a18e43a785710a31101e0ed87b717d216f420382ef0f3a3c1a3e3c13303b601b43e388c7164a205c1698341130226145d88d8506ea11b424d8415087a1ee418747c7826624a40ed87b900da3bca1f3c50701ea03b407980e114b62cdc4ef87ff08c22a241f387c720192c161cc8439056e20de24584968f8f076c09c8dcf182211c43e382d1074a305a1f3c0e101da2cdc07a80f30a0e1ffc544846114b6277c12f825b03b607541f3813908e20a044de89bb174a27cc5ca87c707d6081c04285bd059e0b4426d83a518d620da3e3c36d06ea1f1c199483780d2021464584e7082a364431f820a87cf037c07a80f307ce0e645b987fd09b620dc1728b53180120de1f380df01e60e645b982a501ea136c07080ed166e1ffc54481d504be096c20b8083040e268c4ce8ba513b22ffc18383f1106d0f9e07a80f30a0e03840768b3707ce097c12d81db06461ffc544835709b60d6c60481d51b6e0cdc1e18b05082e020c10389a3133a2e944ec8bff106e0fc46b3830f0f722c0a41bc0f503b6141c1408285025604ec38085ab106e16945be84e6960b2cac5824db783aa04e42388281137a26ec4f98b9506da0b3c16883eb1b6e081a604c3570646403409c84711b9e0dcc4fa8bb119fe26fc55383f30e02302460bc43910f2127a604c1db1906305c6048928a01b21e45924f93812a3e4a6e7c1db102e21e44634d6788da33be43c849887cf0f9c3ff8a8988c2119c6f8450781e603d428387fe8ed7122c67745079512141c07a80f31b9e1dac0ed86d10e7e2a045d28845109230fc40687ab027210ec6b3476b81ea076c6e785070da21cfc5408ba5150e31bc53e8b8901da03840bf88490ed623cc223825b08ce0a0c1f98df100862cda6e7c0f503b6141c368873f15022e945438c6f197e03b40708dcf027206244228d83166e010c12d8282a01312e44164d67872e359c26d4dcfa01203d40ed8507200d20a66e78828a0171ff45a95009951203cc07a880d090a0e5c26d8bf9092d3dde17284da87e70a1c1f98282943f14e429e853b143d2a2628380f503b603b407980e120123e6436890070e7e2a1c5408cbf171e)))) (q (q (ReplayFast.packedGroup 6 0xe9c0d0441185aa0b4444441dd925a077217cc7bb1545088608b8d9483bb31e41d083b5075e0eac21e8c7f05f218cc31f866f0d0624143dd868f11b6104469f87630eca31245c68481078a21b40738cc91182342436780ff0f9e1f4c35188811caa06a411081dd055612942ab8e6d149613fc040807513d62e3c18482d108a1395611183e501360b2269fc49b171a21b40e488c0882319bc21e82170822126c5c6886d07ca039c3bd880488231d8c20888c110da377a208c8b7082207dc24d8b8d00123952319c43d18fe413a0e4c90d03910be663f8c79087a1a04319819b04520be431d8b6f0ea2246424d42f9887a0be2319c681087a34fc3ab87550de21ba45b786331b463b7e43688c29b9b1f2c193853499e716bc7f64c7f98fe10f46ef4c7f887a126c1de8c79075610f463f819b032a2dfc6798469163209143718dc1920a3732679c43d0d021d5c3aa871d0d46406c2f44c7f887a31fc3408cf298ff31e41de83b5075e10f469781b919da31fc11581eb00c6016c31f8683120a1eec6ee884915522aac5588b49189a2e5c6bf873b0e16370458c80df0332154c2918c1a9b83275c78d4d7f8d721b3408b8f469a5f3f9463c4cf38456330e1f18bb2993f16bc0cf4c79925a327a5e0c6d117712c763648cda959318fc58e4abb98461cea4b2c7bb19b1255e17687651001232616882d515912066433884b15751fde46490128c4f10ec1ee441f8f5e1e9465343e98d7614942a9431d8a4e20642c142ef848e040c137427785a60dc20e4c88d0ece223c448891712321a545b78d0d07d22d5c3fd87690ef6039c07f86b908da24d423d8487090a2e3458183c511920f947d9863f0cd61a0c0d481c90d1e1a94004801100560bbc18e82771792291c4f9855308ba107c6dd8504883f205c20f45058b6a168c09588fb102220546c1875f147e30e429b82d11ead09de4da89a31502098c39e82771462082c038841719bd0fa64478881112222343b3891712321a546868b6f0d721da4073893508f6121c2428b8d1606033446487fb0ef6370437e890501fe0f9434786a50352088424f81dd0cf60eba0eec45d01fe1eec1db81dd136a2a04131873d1f9e1c2c1f485a7099a13dc282803f19a107761e28a47174a155c2a98c5d1086128c3e283e9102a360c2d3875f1096133461c8fcf0e1207743138a7e8d2b24d46644667810a369c63c850a8993171433344ab8f761fda254c46f1be10d3e1538bc081cf039c83d417785a2105c5e18e2681cf41e449a8d8711ba11ec664907f1241030e1e281db0112039c7c2870b102e052c51784d302ee210c5598aab156233846378963189a2e5c713828706e6143439e86951e1212ac061417782960f141a780111a5a31bc5598c5c81cf0f143b3877f19e605dc073834f83923952073c1af0256076c04480090016004472781710b5e167429184a90556039c16981d30412268c4f9834f06d9039e36581af01ce255459b875f1b060ca4661884281cf0c9c073822f12ca26d413142f385a6074c179830a895306bc044908314722acc285850d108612a44088d830ebe28ac4ab84e31f8e0134179c9db134a08220bbc6f902ee002c0e1811d1afd05de09583c503b6022426482c9210a05dc1f289a31a3a06a471382090422320c0e9898505e63134255850c99e704ac1e281db011242040d48edf0386132484289a31c4e082410881d305e60aa40bb8d1d190603bc4c1898519fe35246c28ab11a5d05de37c817701aa045c24f81930aed0bce0958f0905e6317440b8cf285e704ac68e8c83130626044c28d49176231341b6850b190e0bcc0718354a10b2f245d2834118ba347276fc12b01120724004800b0022393c0b890850b5e25742ce850b0a463b7c16890869dbf276418582ab1dbd420609583c501120f9415282c90012002c00880331c9e05c412a85af0b3a148c84086f9210a27644ae83110616142c20b908785a6321c7848cdf01ce2592840c26b210a279c4ec83110616105c8405085934626f47138d2d046a1c144258eff88ba37c276fc1db174a2574421850d1dfe360a5e0c41d1cb22f041884d2f86aa3b7c421436785a20b4c1b5836706d234bc69689bf13d1420e67089eb171e389c185908185a6114283fc6290dc141f646e847b123d41ee83c8935117d41e6446902097331ae45cc4d7b98461d02032cb7b17662ef428f8d7b1122223418e806505dd3d6e16d8f5aa0ef2e9470b5075874a125a839c2ef06391e563ca84f69e17162c1504eb5a06609b20dec22b045206f475a4e9d891a0a8414f81e51d39010602080ef17bd01060c3818b00823c2a838cc6f197e04cc0c48043051141be03c8b36a0db2a5c2d184e913fe2baa34ec6930d3a098a789cdc31e260a0a835c7cf100141a65ef8533129d419e1cd8eeb071a003c1728bfb01a21d9c1e187d108b5418615b82bb09164182575c5a902ce163c575800ea0cb1edc0428fa0879b0e6c5b242b386aa0f34159505f9b762f2467f8a811562241c6bc905f0e85237e2f3872711bd418e36787fea0c320c4170505f8c9e412282ec6cb0d7e412282dc33513c21d7a82ccab1209141563ed845a983b236c491891f0d461abc446889119920f0c4348c1d08b53cc622d8323063a0a941aa4f258f9e0b82791c12b07153c56368873e9d872ecc7918bbc920b) (ReplayFast.packedGroup 6 0x16bc679806900b2277429e85a1099a18c44eb857709421424577cc4d1f292776679805909861c6c0918b7f0cb61c040aac1db0f763f2a02ccd1d011e16bc0aa800f00b216923cac655035e084238dc71b011e16bc3ca8d1d0e4221e4639875309f6158c31589dc8f2b16bc047872110f21e542d14a8b8e422a2a091c5af075e31ec57785f30246356263dc5af022e17ca636c7011f952e667e581da94eb1ccc53a85a495df16bc08c83a715dd2ca60b0839d03492ade0e9820e951724c4376875294eb018c7714a518faa0d1a4eecf01156e16723f4c08f0b5e05542d185a51a96003a3d6c7ad0fd1055604785af02aa3a32420c86b01cd1e4665986cb0d7e336c65d88488e2b10ec18f44ff823213fa047c833011d17ce1d78aee898f0eac4ee42f9990a24a438a86db0ea50276027804906e9023e17c815f011e16bc0cf85f30b5e023c17c815f033e356404e84c309b2131a2c8c43d1fa9136632c865b087a078c7ea44c78986076c04782f914a216443dd809d101a16bc4238ab1172e2aac626815f033e041c6ac811319b21d0c38086910d96131c0448f4103c63b92263c50b0c3a3bba17cc4d909860be432c81db0f6e20342638117108e2ac45cb882d16361fe22cdc2d5061116561ba837305aa3af2263c4d909860be432c81db0f6e023c40685af033e1654423855d17322ac217cc08f05f2164426181db09b21edc40685af0e3633cc0cf859b0b2a1574420882d10f22acc2638ded16521dec670803d0846022468b471b8b5e044c68e85f38e4221e473845918b5e0ebc0d38d590246046226cc09d0b5e32140478591075e13622c8c1dd0986196c0ed808f101a16bc3dd8089108e2aac5588c4d172e20b4286874318ee128435c86d1022e15dc2ca819e89b310ec4a042f9811e16bc08b86ef033e16542ae408f8b5e0be404785911ca213622c8c08f0e410086187831105aa0f4c0108790861729d4388408f8986076c17c80910f76023c01f800d00d2203432d85910e361c243828bd9105a0a3c3b48ab315562ac45c78c4d172e31ec63687430be6336c71b8a29096a138c01282d506151c6e17c808f03b6130c406865b12ca02422c8c1db0986203417c808f0cb602443dd805500a6327c3808cd903b50be62c882f90a7a003c01581db15162dfc29d87671ab22034261871b0ff209c47a8c6d11739164617c85910b5e394643c87958ac61d4a38dc56305f301a404e85af0f2a1c6c05382f9160221e463942f98986076c3dd85af1ab2157435c880d0346394431f86591ea2306c38082f89ea313dc31b87cf0ece1ddc462471b8e36130c32d85af1ab2076c2ae86b91f3a1d0a78dc869105939464238aab156231345cb850b0e761334701c70118351c6e3ca85af1ab2157437384fb0e36306c3158c4590f21d523cac5af1ab2157435c880d0986076c68e815501362a2c3e784db0ece1fe45ce84690ddd136602980591835027662284d90a72203426185af03b60274048805300b21eec63e8c1b0cb61c0466c409d988a136429c85e7101a130c2d781db1ab21e542ae86b909f61a8c32d8c1b0e863474540809d174a0a3a622c4d90a72179c26185af01362dfc0478d1d020e1e54622855c993f121c1504c7790d2039a634c77b18ed136663484d898ef0e7418d4c698232045c41684690ff125264a48ab089b314e42f3880d098616bc0ed855d0d7213ec64f815f18d2196c26c84fa98d321145588b971c9207722aec5770f9e1de43b344d99f4a076a261c4d90b5e130c2748d590aba16640cf455d89b213a46ac84e709ca15742d785110aee275c3708b9188d2136a3f9c20f19c22aca2afc7b908462e444204515925a121c45f889b054113662ae85af09b234742af86031b62180428a44d9813e13623cbc7af0f4a31a22afc55d0b5e306c2af8e6e8b1b1e94701455f8aba16bc3968c1a81f303e42318450855b1ebc156455d898616bc29c853b0b2a14f42c68bf10a362d3c30184bb09721e5c2f444c38fe616bc2af8f1b0aba14ec29e8e5109862fc42d28b4f0c0631da2aec55d1e3616bc2d084e909ca35642bb84bb097212dc4a185e8898713a46ac84e709ca16bc29c853b0a7a17a43b384c317e2003c3bd85210c0e00f2728c53d17e22f52462c8c5092a22fa2aec5af1e363d44351855d0fe6157c7ab851709ce136c2728e509eaf1a8c3148f6f0cd53d4678d85af0b4a168c27285390a7614f42f48bf10c022d3a78dc5af1a3a027c08984bb0a3628342cb858f1d6e15dc728c9d708d21b8215ec3bd057a10dc8394c97925a2e34491455f8b5e325c2af8f1b1a3a044c25d8a0d1ca13c6e2d78c970abe168427484e51ab213ec78d455f8a72157c59085209e37168c2bb84b70e35325e2d7809f01262fc468e8d590a7a168427285111ca12f163828c96858f074c5e241cb858e072c01e495b80e2256a223c6c911e6111c46b4e559096360a6cac84b158d276e02889da9a7f27cc1b749439afa168c27484e70d5e003c3b387d501b91fce2d789431a7e1fca4a1c0a90b5e356427489428abb12dc2ae85e909ca168269fc0a90b5e347425d851b09ca347408984bb0b5e163c2bb86e113ae165c054859908d22a92684cb3f129e212c5628f5086bf0d7c01e4c7f8e6e09c263cc7010e1620b448e4889836e09c23f4c7a3167d18ce3f4876689ff)) (q (ReplayFast.packedGroup 6 0xc1c3d285068fd335245b84205888603fc354845b0646014423187e51dba0d544f489b704091f9623882d11a7e1422102c6cf13ca27a44f38b951b0a29242848e5d0aae30e43288645040916fe49a85bf105a4004460866b1606236c23d89208f17343466445bf926a247446d85be82ab048c0aa866f90da21a45c684c3905a24d44928ca51eb9055649a8155170e196c2438c4882ab130c0aa81230cde00e237ec4a509463952337c0ff0d9e24d45d98d57082a2c0c21e843b0886237404487bb192e0d3c736880d0946210c5548ab3155626c45a48ce1171e31342a9820f061e142c31283f70096163a261c155024624d401c84c30cde22ec37e849a87cb0f0c30383e48dfb24d448684870dfa332238dc8dd124119be0918155098624d4337871b1b12248238dc0391222121c34a86fd8dfa0772337c93520fa361a261c93510da21a445b882d09850556091893502aa21b4434882d035a130e5c68924835b21ac434886d111e223444885e91a1a1d9c3e988f70786092435b4155824605540bc89351b1206b2255ce6b0a9906b649a8921123a332440686b91a1a22fc337847b09562e720bcc935111e17a468688db1991055649a86f713f205544468891078633240e388d90ece1de43bd861511760f920aac9350dee27e46c341238e4e1cb42f4886b0e661c0401c81dd02aa06b4091866b098616d40bc8d1d0b2e027c25f851889871c9c3358935105a245480041ad8e4e1cb42f4886b126a10ec1d788c1126a246424c417980721cb439385e910d60554367873303ba17ac3808935024619ac279888112322244261890b111a191466486090f1620146cd87e50ed213346ab8c0b0a420bb41e1841500d22fc422180b502f20e846ba41798fd206b4194881100a2118c07f87ed04c608cc2f08c3912aa142438d82a902f101460a2805105a6362a3f6c1ab16be2cdc2958df10aa6291c28447e981fe26bc4d989b513621a346c28a470aa6118c3f482d11c8230e429585e08fd30c1c76e847103aa25aa3c5c0ff0e4e1cb42f485eb0e661c043e187d30faa168426684e905da0e540d689af136a26c452385570aa61174231868d0f1611c420b81d505a225aa3c5cc391be232042f0852d166e12c44a78e410f4a205454c468d80e205140e982d3128d06b607f845d035a292c2ab85530e36118c346471b88e2105c0ea82d10a1225d44ec89a5137e01441028289050a04fc119895516be01f4103468d9872163c4ed8204835b03fc22e8c6f171e118c1fe8c3915be178410288d50466155c1318a43035a28140a2858e87fb11c420b81d507f9081651185e10466098c0d58205040616be6d684b28b1f30e464085e10d3a14b47af450988e2105c0ea82d112e5130e393872d0bd221ac01c87010e6607740aa81230cd603fc36789350e7a29f45438b4919c211742ab84a10986302c290841509ef01a45f880b51cb913ce49a907d1606230a261c86b126a332448588d920022012091cb870245055649a8d0d1992244c5b4412381121eec36780ff069e1cf47368a7d150e2a042528b4919c22e944ae845d0aa6389c421850b18721f143c5875e80b31cb4737403980721c04261871b00b22e1c0aa812285d302242118a37011f2a7c18740398072044c68e808f0b5e1fb2083c7010b49016601c8117022634740838d59011e16bc53a40398986076c38d81230f76023c2d780590072057c27982e90cb6076c27b870113b913de57784cd1aa10ba604d8bf4839721b407340c38e5a253201cc71b098600e45c381db1852048a01cc50909861c6c5c380590022002c0ed81230f7616bc35c803916b2077444483a10d961afc5cc87091096336c3c88ac71c6e28a45558c4d15961fe43f387670efe2c24585876f096900e628484c300b2002404785af125600e439385e70a72236c2ce891d0f3213da01cc50909861c6c5c386b90fd21afc3658123011201640ed87bb011e00e406186171096072c1d583a1069e05dc77f41cb8e5a24ac02c800b0012048c04785af0346069c0b08c610fce15dc3fc858f0ece2264492848105d21e7a061c6b903b61eec2f484c503b6210434688490c2a2aac565887680731ae43f4812309860224284871b170e01640ed87bb011e16bc01c802b0fce3bf42bb819f0ff2164c2c781610ece030c2f4884108463e5a061c92b0ece00ac01c81db0f76178c30b8899039641f4492891d07b60f8c23688cb01851fa628480590016023c2d7827104de00e401581c50fce15dc0cf87f90a72164c35987670bd211ec22c8899124d1426261871b170e016400881db02461eec3f486b90da21b2435e850915662aac5588ce1189a2e5c44480890a1a142c3a0861d19b609c471b8a29035212d4104875903a6138a5c3c6590cb607723f4c50915622e5c3a1871a8a13130c0ed8b7d0245016638d84c3193e196428487e90da2076c09187bb19e62e1c02c4c9f993e33cc3998058993f142438d87e90da2076c68e84c302461eec04785af03ba196c04487431502257428584cd18da16923f4c71b0986048c3fc8d1d0fd21c040ed87bb0e5a1c9c2f488410cb22e6243bc8411256076c42c887716222e3444088f7123d321639687271e6e039a63dc1db0aee1ae45d44c738cb60224577cea30e8127762d284cd15de142a284cd1d0986076c09187bb011e) (q (ReplayFast.packedGroup 6 0xf3e07a8fa110922ee4036807915522acc32783ce824f0efc120824b049e0d7c69f843909b2049c36886cf1ae2076a093c2410496093c1af84d9077e34fc21c8d73048203cc1df824b049e0d7c69f84d9092a10e45508c5908b208b423c83a3024e17a40f382250352098c4da8bc9030e34440958eb8824f2a8462c81271fb60894306861308d23322093c5e303b600240df84bf024e1d8425e84f90fc12d5e3dc8b57075934fe5508c591a9e34fc11485e9037e3f6a5abc4691ae221545ab85210a3e13ac27785e9097e003a26cc479092e127421c843d09b21ee449744d98482136441dc46916d913661208451061a2ee423c8497087a193c1df84790482093c22a835f0496316424b8439087a1364116883b1f422124036807915522acc1e7c9b1169232fc1e785530182061a41dc479093a24ac1df8241049e11541af824b18b2125c21c843d09b208b47d0884900da01e45548ab3156226c465f8b97079e061c78a8131025e1c0441c8aa489b32a8406f80f301ea0b2c5b981db0ffe1ff425d80370f721b4441d82251772079c2f486150ada350a1afc24108f20d7c24b8439087a021c3de865909b21d0c5438a81197e2e940c580f51b6d321e04386590f7a1d0c540895d0a1629fc56588b30c462a1c5c78e47179e0c3c07080ed027a321a26cc6d116d90d7e120824f049608b423c83bf1b3612541af809520ea0e6c26c8d8901e61d0c53e8a87136232fc1318d11030e1b4c0c58463025604bc03d8be11d723a221afc4790482366c12580871b0e35cc6a8835e9b37126c62484150872021c6cd8e471b4603cc5924da3810e19643de8743179e391c5438a8101e62e3c5d283ad061e0dac1474d9b8da21b3c0ed8d730ffd0d7e1d287bb07320904127824b08f20efc24a8d8b09b236241af44d98c7e136469f822b001e06fc2f4435f810e1d0c5e78a87025604f465f82a11d72062c7ed85e901be03d41af4d5180d2316404a8d871ae635426cbc0b100a60a826c5c8d51b131b444954d8783b624ec1d686cf01ee391a6b9c4691ae30edc0f84d518f7611445dc865912590d7e26281bf06bd353e62c8aa10455352e02981749a7f178c0f38da28ceb19d43748750937326e45594d1783c63b32689c00b02e9343e3dc8e1888d719743a18a81174a2a1c5c787b90106108c235884706d60c3a129cbe3054203441294d07971a1c5c47f4cf38b621d3248bc26d1a3e245a2cdc20b0422010c0f042a79096206456382a70b36222a669c1e703c6343467c887c996b21a45d947a985aa1ea41874c9f8a4e154a4a3c4d300ea251a64bccb50e1e1c344254c7d875a2dda627d033111e3d6a14ac5b70529312e12081bb044a09a40f1811a881f0c64190840f1a1d30863a8829f048619ca60ec33706b610b418c42e98f7a0ba2405c263035e365a403c80b0ec6201a26bc4fd09ad206e3ae881a97eb0e94757447d884a11f2598c2131661111e2ee844697d316a483648e190da23825cccf1908792dc681d8ffa95d710c47f7405f80be2baa584c93518390d4e2f3835295df1dbc66949339266405256fc5a91b512b06560887a94f30e9453c4a6591ba2992337c8170cdd2a6640b828e840b1b5410246279256189a3fbc9350fed2a2e2f1901a94eb18ac6834a4981ea312a519c9291bb527f63dc8be893df1bb47c849e987423e3a4f3c6591e7d27961cd8d7093bb196471949db8e1628ca4dbc3e71a2526ce2d58a8a899324a426449af925641f2018c0a1006123e62da88f8858316d416047198b8a1c624d2c8791c9925d643c8b3a92e720e46a742bf886e0afa23bc39908ed25ae2d58c7c85f316ac17c4961873a38724adc5b5184125362e08c4e8d670364359491788b235ca3dac4a50f6a143248ac80d102e244e19c839091ab1c0455188170e65233e3678bb890ef0a841c8838b03ca35823f6c8cf1be11fa64948da08cdf203433747d38e0224a43a8466f89160e42319c9291c0116fe5d58ce685972dcc3bd82ca84a31abc12845998f4a204c4234515911a0722283c9050a0b17a40e0822a88a31b44831436d8c7e418c3a143678d9a2ee215ec78d0c46319a102c4a30caa06bc4fe41c98ff618ca0aace73193a1b74339412399921f4440240c9824619bc0aa81230b7e224406488db11ba19ac6ab83c28193048c0aa85bf111e24d43c582051246325c2368487039212143e187d302aa048c2da85a31a3a027c008812b0b3a13a426680390d9e077407f845d078a22344408d57057a19ac34780c906ce154c29b8a3b14820eec52d81d905a2256c28443679496290c4f583fd0d1a3b7422840c98b6a168c095803901fe1b3c117832706ce0324525855286cf00e407f845d0b6a168c09583270a2a08bc0028d1d0022141c1b6850505a20aac5a3836713d21c244db902b0b1d141e117800513de27d44f989b1137e14242834515845e00143f2837313de27d44d88961137e141e81582350b1d081649a812302aa16fc48b849b126a048c0aa85bf111e1e2c41685b50ef23b1441c8769122e203401c80ff0d9e3324440841511762c0c21d85171626110c266859909d201a45f88515016a08142f485eb0fd2118c283847103aa0b4428487e512ea291c1918329137e154c22d8bed045a0a12283cc391446141c1548edd09661a3452185568a0f0d541948e410ebe) (ReplayFast.packedGroup 6 0x34c480845a883309a4050822286f311e42f7435f86f206fa1abc1bf005e049c23c835706be0de621c8469125631421afc479024e2a940df8479024e00bc1ab81db02de0edc41d435789b22f8c673872f1d66164c2c4816b06fe275c262804593fe15da017c1bf024e11e43f08045053e2f8c7a981e706ae05bc0b2837f036e09a413680a1006a00cc20c8379087a08740178e25125e04ac07b87b910922acc65f8185010e0d7a017c479037e1f840938045053e0d5c0b7837f036e09b47a98be303ce059413480a1006610641bc843d082a04ac07b8495076e00bc2ea884f0b66161c0438659030a26144928c8f162917560b783b7173e228449288e911ce2c543cc8b0c805f1ef40174379892e0de424d4419878210e476486010bd21a9c22d83470eca41ca1abc12708f201145f181e71ea60a7c3f081bf06ae10e424b839b1ef605d4137826901a606ec22d86a70bd10d5e0938479008a3d4c5f1829f0fc206fc1ab81b7042a003c24b849b02c60de61db885286af049c23c804517c6079c7a9829f0fc209a41368f1706ae087430084970bd20de4353845a86af1f840938269037e11e4022829f1ea63c5c0958031087a243c07b87b90801011602287e1037e049c23c84430e021a8c1ab8b3304da37745c085e90bd618242ea87331ef6339c0f1879d0872106421e479d8936089c48088e2883304f436680f7083201a40368079010e08ac20a851d099a13e43bf879d0a4e14a446a8b370c86318c59f479d8aa626d42bf4419827a1b3407b8185130626145e48b491b0a2a0423283e911de178461c84190f5236ba2eac7330fc2049c23c81bf008a1a8c1ab8b3304da37742f4860917021c043ce8125044e00a421c843d0baa243e1d18ec08bab17543dc8d431f891e7623c8127037e1f841e0804506ae1a8c599826d0e02003406580cf19ce116c480890f093638946248af31ac608641d187b905da1e742ea8cfb1f892cce0dd81b70bd2049435688e3819e116a1abc6a303ce18a4397873719ce09b47bd8fc1006101163f081bf024e11e461980451d620e8c1ab81bb036e3acc471826f146a34321abc3571865011623c8127037e1f8461985ef03e201141abc26904da34340f3872f1ef6339a022cb3318661c0407b81bb036e3acc40b884515522acc5538ab1169232fc6168b97030a16142c1804511c609bc35c8d0d0aae1cec30b801906ad238e7bd812519ce033c0f388e308b530ce14f8be303ce3434136826f036e032c0924b33825604f414f8eb91d6634344f1c1bb04d91f860df80f7024e11e436787e113c607c42f78b3313062f2467f8b4915022ac42a9873f0e86385c34b86430c9e212a534c39b092d1f8636781bf01ee29a44f181bf024e11e475885ef08f224e424d841507460ec40058009190e1f84688817517920a7c5408bc694d311e44f18eb1074617bc0df80f7024e110c5348b33830e34440958aa58e660a7a534c6cf13062f244d88b491502118c2ab85530e7e1d0c38086970c86193c14f897918660dfc4d482630a5208f2521c92f0931278e23481bf837e0c32351c26f04d21a8c39b89e2936b30b452148d58a4a14a459946fb8d9a2a9c5588c2d172e160c39d88ef06af14942948f7c837f11e40df849d092e10f421c81270f7228d41ab8f8112021ccc395845b0bd20cdc0dd813d18ba09a41368ab301be2e0465f818500d2312a1abc479037e125c21e849d06ae10e43dc81270da2235414f8479037e125c093849d087210f43dc83570da223545f182190256122453489b5108e340437d4a69810e19645e748d59202235474a49b5901a11e424b843907822f8c7a9821d154a205c0b18337071a003c176879d0976147237dc12b030e03d40c4807900da01a464186d10f72211c5518ab10e022e5c5f18b1b043a18643f7837f0b522dea1abcb6d037f0d5c0df88dc8bdf24d462444bf9906340414741bf824e0d5c23c81bf17c60a7c09583ad07320e942f7881711d212fc3dd8663998e320a25fc1e70bd20dfc55080a3097e0d7a2f7c12706ae11e40df8be31ea61bec14f812b075a232c1cc83a50886401c368884515522acc5588b89197e2e3c5cb88f30312320c0c3874308ce17bc036807901c218646628bdf138629a4640866305a210643dc885b056a0c2237dc4d9023609a47a281bb0d4e1bea26cc1e713ae345a0dfc3a5075a11e40df87b90c2506fe1d6839911aa06fc26c83c10d72114408d82448c2724b462441bf89b20d5c3568399074a0eb40938479001e06fc35c8b8116ae184c0f389b50bd21834115843d0f7223525abc11b1c4506fe26c81bf02363d120dfc4d9001e0d5c35683a5075a049c23c861303ce17a40df8b570f761ee421e8d4e96af136400783570d5a11e4093861303ce17a40df8399074a0eb45ab8aa1097e185446a86d111ed2d5e23c8d8b0936312420a8c870da223724dac21918b2126c3dd8d8a8c270e6467381750e6513661ab86ad0e020e641d283ad024e11e401f81e319ce04ac029816b0b22205c3dc884715662ac465f8b9709b2184c66c81870c8603b43f746138d5a09b40dd8a350bd1136638086b915450d5e093847906ae116a1afc5210b0e1472093c479077e08b412084590496093c1af8c591542136469f8439092a10f45ab8127075a0e6422888d5079e12f649190111241)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4240458029001e21f401682c2844f08fc13480cb053d05f62f482431bba09a457d80cb0051014e0178c27195206ec28280531e3e00bc6138d9d02fa003c11f8a3482fb1414006822680a732a41508be30062014c133887c8213022c0178c27090e125c1d2817d04ca14140848345195236740dd8df91b2e0a721a2c1e703c61ab2132cd41160219a46f08243042e3ad20bec4870c2600bc61384870b1205f4282810904ca21f41a2800f047e28d427a8be30d46275a1a2c02f184e121c084887d0a0a2d5c6ce802d0486079c0f285e907860b0e3058ee684cb141400681e3044f2d9c02983448213042408d8031044e078c1328ce682fb15040178c27090e125c1d287b90b1218fc0be83c303ca39fc161811b1b020bac42485e91562181c5cb82230e76028438085b28587121c0178c2702fa0f0c0f28e7f15420b0c1758f7f19ca17a2175c89d08263b2a161c487005e309c2c4817d0786079473f8aa1092e0e9481b808b10fa2e047bf85b317c6227411f847f08320bac3b2883306a105f624381b902fa2a845b382431ed905f6243802f184e16241ae85b30372125c1d2808b0b2633b4050805302fa09c4007860105fe0b0c77387fd0751164e0f381e31efe164a1aec72b06b916ce1508afb03c618042c9c11b10f90d760178c27090e125c3988b810bd23d1c302835d1dcd164651484e28a8300bc6138487125e126a283c89d1ecd14161158229037213c60f283c286cf179c721428d96922e242a98cd511e61f24278408b81160a346978588851b00bc61383671b6606e41468ced16fe040c69b428d83c60a347eb4367811600bc613836703ce07940f183c319f206e41348243047e2dfc2834367811600bc6138505044615042c8408b811617bc05486590b2611d42d983670b1117be2c48487005e309c24b83ab08d2022c243802f184e17bc0f381e503c60f0c67c81b91e8e08ac1348f7f04862a82045c87901151ab6819887c8b67121c0178c270b66136428285ef844606ec0db8541175617a43988afa8a0b026c2828b7e8b6716cc243802f0bab309c24b45b39fca16222c9c487076a00bc6138a428b1324ac0454587818232822a0c1b7048616fa282c23f0b7d131654087b912d912f60198ee689132a8428244758f721edc056441982ea352c676822304520f0c0dd8a95082504761bf816b023a21f21a2cca9045236740dd81b9001e17a41e18fb91ad10a56707818a85271ad43568be285171b3c61240298052049210ac54101ba0d1435b408b805e309c7f5402f811600bc23c82db10f20a8414f8fbf1891022e0178215049e0a4c580808b10f22cec0c98754811700bc43c808a806f047c01b8b72843b10e483a408b825611e424d828b043a022c23c82150526116425e408b88f2085424d843918920a2c3dc802f049e2c0414987550256022c07984190b7a2124043901885170854149802f049e2c043a88e250516092c04583bf052a0e8c6a58175044a002430681ce883311e424d812b04390f0627d85c50e9d087620c843c842b00bc16d82148433148c2bb4215805e11e45f1821510f2126c10e8750842b085423c8be303ce3d4c095808b005e110c27d821901ea0f0443c849b1892105421c821d0eaa106414a85c9075a0e8c3de808702ea061405a89851b0a3ce220cc43901160fc63dc8488878300bc23c835e843300bc23c815116fe08641afc879093908660c98219093608743aa4219892a1d2c115421588f22f8c0178215037f21e424d408b805e11e4120808b19220a7c0f390331d6a09bc10a82170061022e6fc871f03763ad2017c479005e022c12081bf175616fc14f81e319a633e435184d8837f043c711408b805e11e404583b51d4d022e23c8613005e06fc045837906be196410c83af0f7211e44238ab3171e2aa45a486430c9e18fc1d58443078224ac46e849b082a0fc4398872b0e6617a420c85c1096e277220cc7b90d9e03fc2a983e908c6155c294884b176e3ce46f88a1b00320b447a584b287e302a4450892312420a843c98193113e18dc28f437988f2205c49588dd0e662efa1afc02f04320ebc3dc808b08f2211c5558ab115962e5c49588dd0936105445988b5110221644908cc90e0236e210cc08b16d9049e6b5873a811706fc23c802f0886049c0958bab02be205c7f28497082a10e43dc884915662aac4b18acb01160dcc1b883f105aa11d45078a1113f6296442f8ebf115a190c445408b8f7221245558acb15662e3c008832308d204445b982a506220c2416982d108ce2a244b78b3701160cc432c87b11c81049e0178fe5037e11e4017849708721ee44248aa915662ac45a48b8f172e049c23483bf06ae037c10c4357833a026c16542198da204644c881110aae154c01f81e31d9616fc150824f0e021ccc2f488ef07d217ac42588d5151200644a8412788aa339c09381e3033a11a44c841bf88f200bc0ae83a113d2125c24e8439037e11a419b41bf88f20f043f1838b120635840f182a0824f026c10c85be805f06fc09380f306be0d5c01781db08d207c41bc813d102e1ee46824127805e049c23c84d917c628d439589d713c617a21afc35f024e10e401784d908f2339c20c81bb03b60d5c24b839b102e2f8c0df8845155235242628229170218a413785e901be27fc356805d1e61131621c849b012a) (ReplayFast.packedGroup 6 0x2ac45b683a30f7602c45808c37138102c60298b6d074621e406787170e3a02c2067c7550ea2174c37640b190f2014c59280010276021c1f3818319fe2ac45b683a30f76356c2428985159636144c08bff0bd22dbc2f586751baa1c042e988411e5a126c3fc8415184e210c5a98311088623744d7881305563324440894f10b222c464086470a060fca045c001171a124c5454053800204ec04383e7030633fc5588a99005f0334000402990f2021c0008721005e0d0467f8ab100a600a45c6846d010e0004017834119fe2ac44c28c4d1b0a26045ff8879118e1c8431f8681160219a47c187b50f7a1a3c253850b01162db44c488db16de0edc66483e306c2072413888430efe204437e83c90c4a18741178284811721e40438001005e0d0467f8ab116fa40b42348e148053021c000802f068233fc55888790e422df42db8b9f0052248a029c75516fa16da017c879118e021c0008b2501ee062c67f8ab116fa0332014c879118e1c844048dd51c961d5430086a70dfd0006243802f184e06fc10984870366121c029800b0052022c00080ed01c2084c2a08589019e02c406c812b06fe205c80386130c321c0c3dc864f19b631745ef8ab300da3d8206cc02f184e121c2c4808b0a8200a4067800101c203b405881bd1a6a014c07a80f305420a7c0f2824d01b20f0c244861300d21ee40e08847156632fc5c7818912a204d40f1cb371511070640688171d6d06f63808733102e401a058c48700a600340458029000203cc0678399164a0ce40b187e3120621da029c487042600bc6138053016231640d9c6590c250006014808b0b121b44029802f184e070400080b5016231647238226816308a40de84f08003084c2a0858900521b4404580cf0382062c67f8ab11a42260c4d88469005e309c23084670162079c00082630be206cc6448487108a125c6c18398816300a40458541019e07040c58cff1562260c4d882130b121b44029802f184e118423381e704c606a42f8822b19522f840f180110162003c10e88470f72089e2438612843b15042c480290da2022c06781c103162f24540873f0e0211a40178c27101a121c24b861307321ee41e788170a7a3ada0f3c2130a82162401486d10116033c0e0818b17922a0439f861919fe2ac46908469005e309c34c823d135226ac4bc864f108a360c57041c18052022c2c486d1019e014c0178c2700d2021c03c806d045208ac0f381e503520f0c0de8489016a1a3c52d89a90382061c4c189b1042f098c230823c838304ac04580cf00d2014c0178c27045207941e181bd010e079c244824d04560704014858908d22bdc7598fc8842700a404585890da2033c029802f184e1d0c53e8a87136232fc109818b030e01a4043807900da08a411581e703ca06a41e182630912118405f868f12b1084e2c485410116033c01486d10e862a045d28d2101c203b410982171b062cdc0368135179d085e045802901e6121c0178c27206d084e01485890a8204963688c24823b120c53440538a821624029863f0052033c3dc811d178219fa08fc00712aa2cdc4be875f1b06204c0a7411d8a82014c06787b90b12022c31f8029010e2f0408e80f31f410476067808b010e150402987b90c7e00a45808669042e04ac09284fb023a084c6e7837f0b5614e4147811f0aee2aac2508c4d1b250476580811d1649085e0178c27042e086e2419036842f2c04067808b010e150402987b90b1218fc0148213042e03d436b8e6d024a129c4248135025e2acc59b8b8f12a22a2210bc96b1b9e133414789490a15084e40b813d097d05f630e8cda824b03d481f411d80a60d9c43c410982c60ce41c540cf890e16240148469043901ee03d80250a19014e2a085890d0200a4368863f0e862a045d2868316fa014c649405781c23b3a029c58908d200a602b8487005204242a0808b0b1200bc61380cf03ca078c10b821b0786125c3098053154219e4121872b04da09a457d82270d4e04940198ee707521d8458a892707020edc8394053890e00bc613858901161504084802900ae033c0f28613042e014c1e181e303ce0bfc342887d1a32181425e8124819f03dc31f80cf1cfe1b344828aa10f6e21245548ab315622d2465f8b970aa6155c109873b09461c0434b826512cd015e243808b005218fc2a081090b1200bc61384d9019e39fc4828aa10f6e21245588b97092e126c02b86bd0e761c0438182a117c60594248811d076e3a6202bc0cf1cfe241455087b710922acc65f821315622e5c5558acb15522e2431f80570bd6176c364885d1e2217a439d88f311560f1c51a87310c5a117c46583ef047e0a844938df10702298c20c871280af39fc4828aa10f6e21245558acb189a2acc65f8aa91a92033c31f82650a1a015c0be850a80af39fc008802501de0d540c283230256339c150823f0c521ccc481800f0bd204f46b1860700ae088a132caa100d201ec037822312aa181c73a85e0842739fc55080b501c6084c0c28069010e33d411183c3036e181c00782eb0bd1084e0978131092105f626b84d50c46286c7528b10819f35046f08b0080a72c0433482431d6900a6243802f184e141408485410116014c0f381e503c6136410983c3092e126c0be8029001608fc68f822704d2182c14b80cf1dce0c5c1db82c90ec20bb448183948053)) (q (ReplayFast.packedGroup 6 0x31220e7c0b9000200a402181bf019a0f9c6dd8cff15622f24540867b16da0edc24d8c27087a23743dc845106f61cfa05cc0010052010c0df80cd07ce36ec5e48a810cf62cec05c83b70c7e2c6c1b641bf87ce0334495892d0da2417a05cc001171a11ec61384810052033402183e71b7633fc558867b0172403c6ab8b8c81730f9c368905f0172223c6618b9a81730f9c368905f177901b64968af280870004021806d087a24b46e04095926a126a036c0290002033404a806d090a09945928399082a309c21c892b066e1ee44248ab3171e02e406f811b0242328c41c8eea81731024152877b06122d4c1678a4c80db02540008029019a06fc03684390cf60e9424b80df09022e3458c81b918ea3d1c3fe8eac80db04e43dc884915662ac465f8c6f172e36ec1a08b23190635e4483806d017238ec5b88ee0817335e409c81010172087476c828307e6266c0ef41bf8002033404a8b6d074a1ee45d380010052033404a8b6d074a1ee46bc81cf0e861ffc42486c7156632fc0df41cf800200a40668d79012a2db41d287b90c9e331c0dfc1390ffe2dc466d870502ff1aec39f40958052000406680950f7205fc327864310922acc5588cbf172e06fc5b683b703d106fe48385e119b606fc68181cf196107a624280010052033404a87b910922ac45cb8aab159624ac24d8c2711ba07a435c8d0d0e7e2f647a741e9890a24ac24d8c27082a27e442c8777115a2d4c0f2c881135d05fe0008029019a02543dc8fcb012a000401480cd0e021c141138b6d12560edc2428bd909363aec4914095800200a406680430cf6038c077809503d218fc55087b717723f2c424870b0e0a1c245598aab197e31bc6268c4112aa28b42f08fc317d605fc7874095800219ec06f8029019a0254694847503da3d1c1228b8d03ca04ac09c900507362ce20f6c6b9177107a6000867b01ee037c21c8029019a010c051822b204a08a40dd85e903da18d431c82450d720a5c62381e8852f1c2c40b8bb483d316a459890090a31073e0e78186837f1ee411388490c9e2acc66d8079197e32c20d9c9790db1010e0d980010086309c213847b11d206fc095813902764014393892711be248c3b0879b092a367a0dfc043184e09240008029019a06cc21c87b9037e09bc06f8400837f1ee434786b90dc62ee4424864f0c862acc66d8cbf16e1010e0148001037e24ac0218265027207a433d83a501be125c2408b8d16321b8c7a34265890a40da0f4c1b3000200a406687b9109207945598ab1197e2e5c6418d7903d23f2c71d821d8e163da453341e9830e037c347863f0c9e08ac1148cdb037206dc5b881e90dc609ba021c1bf125600a400080cd03661a3c02187b9044e21243278643043a2aca021c043208d093609590050725010e0008029019a06fc49581b30d1e04e41268043031226045e48cff17fe2a04558904b011b35e482440438366000401480cd052e1edc3d5868f037e24ac126867b01ee1b8c07780e301be04e4046803f0086099431f823d0e8235ec5438d8318de41c44d5823a852f000401480cd0d1e06cc0df892b049a19ec07b86e301de038c06f813910922acc5588cbf18de2e5c1a0904b1af2336c5ef803f00de099431f823d1f950996764824704dd093609c87b9044e212432786431566178465f8341030e2c8c0e7c06d1ea906fe00080cd037e1b945b6849b090a2e347a380df06c20edc33d41bf8bce073c0df8481093508ee237823b0505079603484751de5073e0148001019a06cc347863f06ce073c37181e5044e19ec57980df047a35ec40688170a721c9c2d48a970a1e15da11ec7010e1614e42d485770a1e12e44168a96844f1ee44248fcb17722acc38486c9043b32fc2f08cdb196201e40368d031d1e25520e7c029000203340d986cd1776089c00041b38bce00040d9892d043a073c113c67b01ee297a109c92d0dca236c79041cf8d06021c21e800104262acc65f8341039d0876496843d0bce36840dfc1bf0001084e496843d000203345be8683177a22440dfc1bf1bbd079e0e58b8c83671b8c21e8001019a06cc4968a8303ca0edc0e041e582422c7a0e7c92d0383121424d41bf83722e6a0dec39301a60e320d9c0010cf6037c3718f47087a24b46ef4029800200a433d83e710f210e406f8a5f01ee1bbc58f40d9873602c621c849681470e6c21c8af1106d00a6014867f10f2028c390904c814700a443c89a1000204ec05880a307e20332067c8791baa1d5438e8b6e814710f400088791b8210f4014867f0162028c11587e9045221e400085e70bca07dc00480d8814710f443c867f0002028c06785e70bca2f4406cc1cf07c634e2067c43d10f2370400040b190f200a433f80011fc6033c058843d1b81033e014867f1fc621e44d0800116da1bc43a8871d0bd206ec68f827118b20d847bc8572816300a433f8dd90b921ee4000813b10f226844248aa915662a9c5558cbf12c630b45658189030e40ec5b8806900da03dc072800714b629ac2268b25144e277c20a8c27102e110c058875d0a4e0c742c0870f09c102c6199837105ea342c42d87750d3e12b4456861b0cc1014e25b8576805f03dc7d0402980a602c400080290276198c01740b190f200043de843d0d023f8c6e04053805221e40298b2508d2014c24280010276021c1f3818319fe) (ReplayFast.packedGroup 6 0x203411885d101522c141158265022a309c213819d081229340ac8257058a255a115c029075625d410f8485101a08c42e880a900021c2c01386cd04563c54095857b14fa06745a49016846300a41d5816107220cdc2ea422b800200a41d58975004e3c5453f8acb14fa2e24406821f0d9a12140ee85d11026203c0548b050f7208ac42d88f31196125c20a8c27086222b419b845b110219bc0688251124d08ae0008029075625d40138f1514fe2b2c5438c6f14fa2e245a486cd090a07744a78adb142608ac119823111ae23cc12d846710ba125c2a98c81194e10543218885116508ae0138001044b0a1c1f9846108e5087e01483ab12ea009c00081dd0072022c38587b7170e087c1128a87150229fc6378c53159608ac1228813101e099c20a8c2708721a7c2218ebf129e09241f98c8084cf00a41d5856484932cfc51f822f046614d47e98d08848b08945408ba5000200a40ee83ab1ace022a115c029023215b4178422580520eac4ba800101162e1c01c870b0232009c78a873b0d720bc210fc02907560464095819d16fe0ce43fe8daa818f031c19941eb80520e84729864d02b233e20f4c4a51e1906ee0148439075e207a067c64f0d8e1cea045c5c11cad009e01481e9004e022c37282ef048a2dfc136822b0492309a045c001005207745b683b5019e009c0f483af0f720e841d5892b0116343437b86f910922aac56581bb037206dc1338b8d09361054613821f11ba116c7a787db068e00340698ff703d62484396863106ca17443b08d6c83d7000401481dd110222644598365170e16d20ddc02916da0ed400081dd075e1ee41d5884915662e3c0f483a103760894654806916fe105461380b508863ce20ddc0270116343449580290c6a18ec0f58cf904d206ec2e389208377009c014808b1a1a07ac67c86390c6a2db41da800103ba033c1d787b910922ac45cb86b908f62e3412a86b315d60344054819b170e2d0460d408b800200a40ee8b6d076a009c0f483af0f7224ac4248aab1596091448b82711a3e06ec6648cf9208221640f58415092622b4045888112410916000802903ba009c49581b9171a126c61389f90eee1a2a0ddc02904e20654112408b80522db41da800103ba033c1d787b9004e21245558acb03d224ac2f487350376022c48b849b1992105442c8777115a20b471040cf804e07a4495802916da1bc47f18dd90ea2066438e89ec804f07a45b680cf004e1b747f0402780522db406781e9076a00040ee83af0f720e841d5892b004e19d43aa87510bd227bc2e585b90d72185c07f814b102e31745548ab3154e2aac5a48963185a313464d855719aa0b4c7a68ff10bda372c13f8946819f00a41da800103ba0ebc3dc83a1075608845c3864f0c86091407f86cf019e117414b88490e0a2aa4559884b12f217844d88b4912c628ec57684630aa614dc6f8832910220b44238836e848b00e4385814b102e211c5518ab3154e1afc4b18c2d12f225dc2c185851476289c111c81b1b9a09dc270402783d200a45b683b5000207741d787b907421c040138221170e02a406780390b821cd42f18df4819f1b3c5d440278e0207a40148b6d076a00040ee83af0f720e841d58721019e1c740a588170b8a172c2f480ff0bd6210c5548ab3154e2d246168583063a16142928529099e134c2688b5b19362354157808104c2009a0f4c02916da0ed400081dd075e1ee41d0863f03d2088c1108caa844707a43148b811256000401481dd044617a446d86af044f33243bb89d4844718140dd8917199107a631f802916da0ed400081dd075e1ee41d0892b03d2236446e88db184e2c04110849b171a24440dc89171a1a1be47e2862f0c561c2c111819b16190886467821d807207de385881719b107a631f802916da0e841da83ab075e24ac00081dd03d212040fb821d0cea2c0433489ef0dba33243bb88050eca1f3c67841f783d207dc0148b6d09262e3423d83b5000207741d787b9125606e411086f11baa066413842218c7e0884317862b04462dfc0c781950336347c1348fc50d661c2c60d42218f16181434241f780522db42498b8d090218fc1d083b5075e24ac00080a90cfe19b433c821d1ff21e2c6868ced037221d4138822103ee066426580630a350876000802903ba1ee410e88cf00710876000802903ba052c4fb41e9805200040ee892b1242248c3168793113e109c24d41bf8e16336203cc3e714fa2a1c5408b49197e2e940c3818b1a4201e40ef8845037e154c42487c5206106fe5408ba507ce2a1c65f818703162114406808700d204ac4db85a917aa16842738b9081731f742ce4043865220441b94029800200a4066804307ce19ec05c87b9037e061c0c58133025a01e44aa81e91ad61c243218fca83d3000402183e70052033433d81bf030e062c03c8d0301721ee45d381c19af21cfc3a187051dc106fe00080cd00860f9c33d80b90f72331a05cc1bf017210f449a81c083bf04cc0968b36837f02e402181bf087a11a457041bf8002033402183e70cf606fc54081cf974a403a0dfc029008602e400083e70cf6033478a8b1b090a1c043858bd90c7e06fc5928399125a19640e78c27084e0cdc52683911dd604ac0b382ed07e231642738b0e839f02e413281bf88d2010a05cc00100860f9c01480cd037e02e40e786d120be))) (q (q (ReplayFast.packedGroup 6 0xe8460a8879004e00040ee868f0e0a1af404080d90f7221245548ab116922e5c39d863f170e02a404583e901be06740ac82570ae606dc63f40d980624112040c02900620e8460a8879004e1af4000870503d616d40bd8b871709017602e8075805200c40b083a1107235d41678c1510f200040f585b5170e12141c8802700721b340bd809b03ba21245548ab315562ac45c48b8f15962e5c39d87010e12036442e85e1010210e403a8f86810300a4018856680eb22044518927061e1f7c22b807501023bec1a440d991e62c44465889680bb00c401483a1182a21e42428027013600040ee870b00ba02c436680d90f7221245548aa715622e246168b9711de033c4bc8ad9020a203c29385828163000401480310742305443c870b090a009c0ee808b0f6e2e1c06c884915562ac46268acb172e2c4445a873b07de05343648cd70a16133c58b405d800200a401883a1182a21e4385805d014700a401883a1182a21e4000808b170e07743db802710922ac45cb88f10e750176000802903ba009c42e885b00620e8460a88790e1607ac242809b0d9a174406c87b910922aa45588b49172e23bc5db805d1436154c2a680fd0965017601480310742305443c81eb0ba202a401386cd0002077442e885b0e16026c65387a1102620fc5598aa715622e3c6168b970b0a1cec26e878f0c7e22a446a80a305520c22018c0270136000401481dd0062017440b814b108a2aa45538ab1171230b45cb80b10b82172c366870b019e1cec2c2858311de0c74292897915b2041442d8ca7037222940c841b988e211bc67e410591e6117c46b40b1813600c401380010052077402e8817108a2ac45cb8aab159631345538c2d02961edc0dc81bb016211c423781e90e1621e42e28105043e194c2f084651871087e67e88b51d7e053461c850d094617820f4c001004e00a40ee803100ba205c0a58845154e30b45588b97037206ec058846f08e233f43db8aab1596161426881e9170e1cec58586c91b2907a602e80310002052c40b809b004e00a40ee8845154e30b42c284d10b0606ec5588b9703721edc5558acb155221e42e28105063a07a465386531a1106ee3878c94837300a4000870d0b06149434985c5170e1cea058c09b0062009c000802903ba017440b88451566258c554814b01622e1c32988790b8a336c08281e90b2902c604d800100ba052c01880270052077440b88451566258c1b98325064e1edc607804315622e5c5558acb154e30b455480b110f217140828ebf03d23902082c029075e3032058c70b0ba21cec2c185350d9223f202ec031004e000401480390b6a05ec2dc86cd020900c60138029016200c401c86cd00ba05ec5dc4191902a1e3c607417b800200a40ee87b90f6e0ebc47c405d816200a400081dd0c7e2e1c7b240318162026c01380010052077440b814b0e1621145538c2d0b0a160c2668031075e279c02e40a78f921a6c633405d8f72148c40b884515622e5c5558acb15521cec7e286cd0d7a1b2408b857709421de478688030f860af447888aa80630004058870b102e052c0138029108a2a9c61685830a462ac45cb8aab189a017408b8ac9006101760588001005207740d38069015211d405340318052193400080b10e16205c0a5809b004e07744228aa7185a160c5598b8f15522d2406f8cf90142045c018845f007e01740dd86cd0a521bec20a89fd0aae006479c40b19bb237543349032814f009c00080290e162e1c7e2850d0e7612843668576813700a400083ab013605ec26380a7022a19345ac8e4f0161029e04d802902f6131c40b8001075625d438580271e2a2a045d281910152029c5c389648323026c014817b098e205c114883e82f7026c01483ab12ea009c00081dd02f600e42e088170f6e06443688250832300a41d581910872029c0dc419180520eac4ba800102f617045c3809b0072205c3858119004e0a3c5588b970e761ae46bf888904de2e34165849708aa309a0bdc09b00520eac4ba80270002077436681910452087c1158415087221245558ab102f62b2c5cb8817102216d45c38f110e763e1c34f8bc4845700a408a83ab12ea009c24b84811631087e0c8822900520eac4ba80270d9a00040ee8ba7043d08a601483ab000207743dc843903730c8415b8b8d092d05ee000809b005208ac2da814b075625d43858191004e1b340ee8ab3154e2ac44b18c2d172e0c742c285830e7623bc067821f0a4a18fc2f08977022a2784513819d1c9e02c40bd803f00b61384114878f184e110c0638370816300a408a83ab01a2034c13481b9171a0b2c058422b8322009c01483ab12ea00040ee87b7170e174441f8ab1172e20f408a819d1a3a056c5ab88890d521cdc17f8572832300a41d58975004e1b3400081dd015211d4082cb871771026e01483ab12ea12141188191013602a45bf8257020a245472985d1048906461248029075625d4013800103ba06444c881151b0205640d2822b04a320fc5c1821e8463121441c8230832300a41d581a703220672124c001005207743dc84751609087e78a8e490e1616d20c8c21f049208ac0138029075625d400081dd032205843858f15098a2c12124c0290756009c1328115184e10e4213843108120cdc3bd835716a620040ac8a4d0eca0bb2115c21f090a00a41d58975004e) (ReplayFast.packedGroup 6 0x2a1c5408ba51a42253c562888707fa11947ba425b81fa03ac59b4251902a20443668251147e09543a18bb914fa1ebc5a4894f15b62ae4082846510ca17e42ab854d01d614da12ac6510c8a212a128c8110d9a2b746c181051a42218c3b78aa915622d245cb85570a9a1cfc0758bec83bb00044228aa915662ac45c48b97120e1d0c31f86510c8a336c4258add03ba2ef45d988811bbe21641fe83c511e61fb408241dd958e258c5c78001082a2c0c22184651be20b4423883fd06ea07740a2813f00fa2f7a124c219046223e41da80c9022108ee47c83b5043208c408880c90582057c47c83b5043208c401c85b50d9a092404984e9033e037c12a8aa904a22d2431f823a84ab2114406882a84a32aa45588b49172e154c39d85231c0509260078165890e1ccc0b24245843224b211dc5b50072024c274819f0a32037c69942319252295a10cc219045721e452b4219822200cc47c83a1076a00e410c87b900021974211884915562b2c4598fcb17721a4430f86c71ddd08663dc80010cba108c4248aab159622d442c88b315622e5c5598b8f1f9607b45dc8e3b1af224ac34886c702461da40db4033875e02ac2da8033043100d60d5869c806716d401a80330be500d600480ab075e16d44ad8b29006a3c0c273851a82230eac08842298faa2dca111c0ab05760c8210fc82d117e247c43f860f11ce3cec28b411192b616d44a9811117e2086668e81a483e70004496849b160610cc120826f04d207e43068009039907ae3d287af0ebd07a61ba844906e102ee71b865b0ca22a9c6168ab312c62aa45a4807100fa23545ef81430b06160439c84e10eb20b5425983710176153a0a4c8170d761494381873f15462a043d287af18a62e942c1857d1966052454e4081902e0204013817f9f563b6a040c65d125a121c0bf8453010105fe3228651102e01c403e88d50b0621140a18ab117be2e5c0bf8cda81031974541881701020eac09e8c088103197449686450ca2205c4228aa9169202dc35c86cd01022c0c1208af913f102de40b80b719b6212c71b81e90a4e107c7b141e98aa6153407e85ae816f14941f485830a9a02dc07e81491b5a30aa0eec4110a8e221a0dbc2a7077220620cdcab1172e2a9c6168001022e17040cd86b913ae1cec31f81b71756067c5f88093047e121c5d581f903e616fa0dbc5c1013e12ec0cf851902563a120cdc5c1022e2a9c616814d033e04ac5d58583097608620a6c11717e208fc13740278002052c01380cd0e16205c0148191029a066c54183ab036e35ec3288b8b15021cfc42281b995662a9c4b18c2d0b0a160c349897719b6289c51e8222836f19146bd419b8cb625920cbca53156105360008027019a1c2c40b8029029a06463dc8d64829b009c06688170e1624b454183ab1af60a5c5c386b90d9a020458189f910d205320bdc9a3174a31720a6c8b9100a1f3c4d740818936084c5c6866b10da32d44618123111e3432014c3af005202ac0698081004d034e08b85c1034d0206066881700021c2c0a58a8316ca33dc53e8a8715022e246378c53174a160c18e809b1d4220fc29487a10ebe29844a789ad15b2017466d81d7047608d202ec85d088d00a601380cd102e1c2c000865b1af60332013c0cd005237ac014802700ba027c5f881030b96282c06880d3010202d440b8069029600046358ab3171e258c067814d15050206165826907be2dca02ec027000209cc02e8197150621e424f849d1cf60ffc36f8441077e0f6c821405d804e00041398d450346045402e8116805300a45598c6a8053009c0ca819b07560ebc40b8069029600045c78963019e02045f880b50052053621187b91e71036643c89a0810321e402e86ef0eae339479e405d8002020401440278296000401385cf0b8a172c40b805d075e0eac04487bb18ba2acc5538aab171e258c6168c4d0376026c05885e10caa396a058c0cf014602c420b8c38819f11bc59e40b186220c3c15582a905a223ec054c46f1871028e20e82b081371494386858281031eec62e8aab189a2a9c6168ab312c62e3c04488170296108c32f8f2d12a21ea468787b50146364a02ec0270b9e205c2e585c50296000402e8deb01121eec43c8c5d15563134541865f0f6a026a02ec115033a01746f54075887624a424f405d950604540008879093e127473d83ff0dbe11041df83db04d2034412a4027804e0eac08a81a6804f009c0148075010221e402e8e66810333e401f811701be000432f87bd01020332051c4a311f6325c254409b8002108c5598b8f12c60c44154849d08da23ea040c0010112052c40b887919de31745548aa715562d246168c4d1936143435c85490ea61c042c14075804e000401484230296069c1da88170f7201d432f808919de31745598aab171e258c6268acb1e5a2544687830f1fe23c241b9846f119222ca03ac87900ba1d4c3ab8b210d5e09ba02ed0330cca40a43aa4029948a40cc36f871d1599009e1d78dea800300040668027013611a401440318e16401a014c08100ea020401480310742305443c81eb00021c2c02e85d1014602c202ec027000200a40ee80d90f72026c018884915622e5c5598b8f15522d24040805d0282051c1d08c1510f21c2c09584850152022c0ce86cd019e037c24b88ef0bc2155c20a89550032343a040c0310052)) (q (ReplayFast.packedGroup 6 0x2fc436780ff100a1da43b0877906ca147449184cd0e0202dc42187a5031d05ce32e8729008a10a45818031086636cc4968b7707420eac40b81050876196c32886450c7e239c22d8c71045a093c5f881730f9e1f9c5978923123e3d3c07f8701117217a434a86090a3a133405b88430f4a1ebc0c7cca70aa626d42be40b7806203fc32e804508761054394865b0ca219145548ab3154e26c45a48b8f185a098c10180b682e711a4018410588aa294405dc00d02a207e2040c5c1049e092c5f88f2880631974496865d008a10a45818433087610540188db3048202ec04180810d7205cc08282690352073400481f9025606244c28bc9172a2a0410381d1178e3242082c0810d721974022843b0176020c21980311b662c0c120872901be062c5e48a8101861cfc3808c91053e016c08d810513fd05ce04086b90cba011421d80bb010600c45818241082a1ca432d86510c8a1bd437b860d020a09a458380df03163e844c1898517921ebc5a48d851502154c13f82490e7d020632e8045087602ec0418433006236cc24e8b0304821054394865b1ba209b413781a9038a037c0c58981130a30b45ca8d85040e07446488ce70e020dfc065800f02d20edc0408120817719740228433006236cc24e8b030482196c31f80bb1ba209b413781c50c2233e40ca81990b7e018c28c40bb8e521974548865b03ba205c0228433006236cc24e83ab16060904214843b082a194432286b9018621145548ab3154e2d245c78c2d0292275c5aa80bb0e0202da0a4c5e7111e1cdc39889210b820a7c4738151031e3ca2061c8dd1a1a0d14398892081771ca440b865d008a10ec32d86510c8a21140a4897719b6289c05d40318cba0114581843308761ca432d863f171a2a0c156803107320e84082825510720b04061835d13fe13a40b9435d8b52275c60984b7100614ec2bb42c18b521d8c25c85210a2e139460985e5015d00c632e804508761ca401882c107550ab632e8a83008a10cc5c68b0308761054394865b0ca2191431f88dd06660d741a2880d16a620b463c80270296020c1db8edb130226145ff8bb1185a36142c18585055a116c1168283009a16342708a2712ee14943ff42ad88860c8c227837108e20b5416984e1144e25dc4fd8531055a28221a2c8b906890d764349001068b223c3c54333960623742198b8d04ee3d3c45c878a85870cdc52683911dd60b3c095811b03122dcc7cd898485833b6c5e48cff15022ac41a24277926a363c279426b829606e2133cbd50a7214ec56f80af8072139427384e90a22275c2f48767015e1ddc0158614808b011416042198e52196c10c81058d9a020c07b8da71bc63e844c18cff0f4a1ebc5a48ab10aa62114053c7c50d2e099a022c1050e520ccc32d86510c8a197431f82c304ee24b45de8bb3111a223c42c826b0476020c234804501ee369c3668fa113061e943d78b491712154c05388f284d7197449682c304ee04143948a9104ab1c2c041813b031230fc67f86bd15620954690884500bf204c4078b3e808b16a44eb817309d227fc02f877710621d9c022853b07c621cc2d18d3d04d505ce2d48a6d0a3e145c2f48ee902e612e44188d7c84ef0b0c32d865d0c7e24d46ab8fb3196a2ef432e848b16a6223c13b42c38c7e19740828333209e00c6394865b058608ec013881700610b0e1618edb17960d121abc84501ea26e21a3c7a520390d16690890704aa3fd2199c2c1020a1ca4199865d0c7e24b48278bbd1766127c44683ab1db604e424d8981179233fc2368b8d17622a045588871120e34843b382550f86360c7088b3e866719745704317890a2a120b9c17318c216a428b41058cba18fc08282ee85ff0e9411180ab06420c7c15b82b905ca122c12b8f250ecd0bc618f8e090a390bbe1d2892d150a2ef42428b8d111a0adc20742ed85760ae415b848b106241841c29066820b197408282c885d7042c29e89d70aed0b2649683dc858b1c0c35e873e820b0414160c65d057b24b47f542a7854e038c0778f2b17be01ac0c442a78316061c03b8f2a808b21fc3b3860f0089041639482a70cb6197432886450c7e24b45de8bb3111a2164160803302720b0c15e8cb308da2e3448c890d08f621c476187670d1e14fc12a8cdb15ba0ac44c1898117122ffc08286b90e7234c435b42bd8cb60a9c16080330272197431f892d177a22345d982bd0bca21bc605860f1d861d9c473882d12461c04547804501ee32da022c5a914da14ec2748044858719443228ab3156232fc5cb82b1120e336a160c7290ca2191440b8031052e211401486bd1566336c65f82b0857b1ca432886450cba24b4447888d0bd21a3c12a8cdb057a21145598cbf05620ebc24e42bd901a205c6c187270ed2248c4728766856336ec6588b2301c6305a153c65b0cba18fc49a8d571f6632d45de8b8d111e22342f487670f9e2c22152cfb3196a355c6d9893511262ef4447888d0fee17a43b3824f20aa2c2214ecd1119fe2ac4635427f8aae154c1328ca7004a2aba13bcb090bd109961f484c10aad094650d84b284931a5c77742459bf63cbc332903280df01bc71f423b8222086623481dd8066044401c800111f20e841da82190462091411d82490d9a077440a88110d9a09941288ae515ce2e945cb8d210e86099e12a8b3e84cb205440885df120e) (q (ReplayFast.packedGroup 6 0x39040ff869e840b0c2c73b82ae811f0004406881704ee0de405380c901060f9c09c8181130a31346c28b950e42023c37685ab0e9a081456a8b210cca236c29c891d08161674273889e840b18fc40b85ab01061c84408880d0f76143428584cd0b3a38bc29e853902e219cc01f84231b5a0ba2047c379101a205c13b80a701920f9c39080011022023c17987bb040a22344478b6f075217a44358c3d11ba24340e483b71f150ea646d8d0710da30f2179c27706f2029c406881701920f9c047872105e619f4447817c85e709dc1bc80a7101a205c06483e7011e22040008083027206044c28acb1b0a2e5421187b9146e0c44179863f1642396410888b10d1e06bc3b8881885e7205c2d88721101a05f42729039088a38ba047c001010604e40c08985189a36145ca88170e422044406891d124a236446d8b8d011e0bcc3dc82050b6205f42728b0c85e721b42794205810604e40c08985189a2e5432f8423146e3dc43da82c7153d023e40888170c7e19cc59084230f7228dc3da82c7011d032639080390b721d543a980c916de29d431688d9123903263008039000208ec37f85e70d4e1a941a6891d0b4616744468dc4814f000440b8045075200e436780a7185208ea053c3a9000201141bc8817014e11b410280c90f720882102c817075200e43678001008a0de440a881102221eec04483df0e7a3f3c38286fd1cda12ac28680fb01d228e44ae8bed0a6e2e3c10285fd14760f243b882f314b50f7e04487bb102a204440b8a87150231bc5c7895d06ae1ed428583c91b06001409f8a2b046a138a053c817075209dc40683f101920f7c1d589af093222ec05343f1902e0ea401c8001008a1ee446743df81922c0c1d58498879f205c39388db177d0ea6000804506f23b6c5e48a81010604e41f38811179a0df4382870910960d1c7d0437984ee00041b5c48700190a4e40b8733090e0de42618b0309320edc3fd4277800221e4495892d008a1b445dd400d902e1ccc4068bbf124a047c44d800d20a605ac3588f1d053d047e5f1829308b2094a018cd21108a360c40b800101060f3c01883df090e1ccc1f1812b06d6047c15081d107de083c4d18bc913b209dc1d443ef8002105421183e9925a126a1f1cd8307be00040188a63102e020c0c48bcd179e26143668691189a059438987bb0c3a142a1efc001010604e41a08bcb07a300040188907179a3a445e74165902e16a46c18a630002020c24380d902ca00c41e88189179a2f3c4c28691172a1c4c310820f082a108c15e43d1902e1ccc406812b023e0a842d2801100c6003a1e7c81710f22df452b411f9b0620440ef812f026a047a1d4c187031604bc09a906e82fb2dbc67940419f4221245dc8fcb01c62acc55586c9197e3134620850b008205f21c7c3af09310dee49a88c11e362472037c6d305ae061c0c5812f00dd0db6763800e86cf3a740b481631d910d8615c800e86bb0ed45bb41618256061c0b0435780fe386a1a2c13d15ae317219fc515117d0cf608b819e860f0f0c2168fdc85af03c47f442cb85c6026418f42c1901e2112156d06b12820aec203842c84ff093c0c5818700ee04c459b427780260074183426d8ebe204c422426b8022004c0c485c101562eac27f425585762d4a128c3971d3e200419d822907220ae47de424f80d6310a125c813101e253a124c98319fe2e2455888f310920f445fb4247905a24d4660422d89160b8210fccb31092211440a87c084070e5c0b682e3063e0c6c21682bb066e20c41c741f9885a1fda0cac7a5102a211a040c4e709ca13a42d489d70aba15dc25c84b709761d9c2f4800f0fa2091c4a185970d6d01662d484e7106601642ce40458cba01140fc80810cb6027c2d48433171a24b40ca8b030c7e1fac10f84b90405087e3b3888d043d080e2d48ea90a2d0206101865d008a10ec0408083027a06243948cff156231ac10142198ad61472101c65d125a065458341f9832a027c3ff4195813e1974022843b010200c458184330e5211a44968b8d18ee039c45c89af16a602de1db849c813f1974022843b0102020c39480311606110c20a865b0ca2191431f86cf01ea062c4c18985136235245a48d85013e02dc23185570aa636b401a8df1020a0b5c59f41058f9614ac1aa8bb70552094201aca21109600d425940b786ae2034053cb0311ba145413b409f8cba011421d87290102020c01880f5031633fc5588bc91502260c5a486cf1e2a34844248553108a1e94053408180621974022843b0e52196c32886450c7e020405b870b020a1b4478a8a7d15022d245d28195013e21146908813101e329c50385530a9a286c07d84b2832b00c42348104813f1704581843308760eac08c81950596002c04f87eb169d06562e0833f067a2fc45a74105820a0eac32e8045126a10cc665418f8ff62d4a07cc0f906a9041632e80450866020405b8935171a2c0c46e8173101a1ca438580310cb619443228105176905ce4918b091e9e1cd2082cb0311ba10ec38586b90d9e1a5463b88b90fce1d9c4d7880d106a09ac42240b78cba1ca432d811104760322040c65d008a10ec394865b0102044401c821901910206018865d125a2ddc1d584690cb619740b98729008a10a45818031086636cc4968b7707420eac40b810508761944322863f11ba116c638822d0102) (ReplayFast.packedGroup 6 0x52c40b80890f7601143858cef10862acc5588b8f12c62e5c0588126826b007449a84871082039c755849b01c724d458188b90e3503860ed804f003a24d400080d5076e2ddc76d81e719fe0ba45588a9881ab00743ff404f803a013c01c83a101aa076c0f88935090a31dc0e58b531f1623740b9404f803a013c06acc7716a6121407389c1168a2374247404f803a076c0f8800101120114702801f990a121413b401d800202240ed87bb003e013c32f8423003a00e4424881715522acc5558d4d171e313456583df0f52364c79a8ebf116a00945778ea51d2e23342988a1b0f9a0cbc4a2401d83b6013c00f8001003a3b6c1af806199fe2ac4018401d8002013c211865f03b6007c04487bb003a00c40308ab3155632fc5c78c4d15961ea468781ff1b32142c34f88b31e2212d43118a1b1432331407184e2803b000402784230cbe076c00f80890f76023c0e78d5f097e211c6a689a3159e038400e81351556084410788b512aa31340fd8a231d4901860308001009e108c32f81db003e02243dd86ef024200c41388ab3155606a46708b8f189a2b2c10683df03fe0c442858ebf0d3e18940f0807b0aa9013e03084c900c2076c00f800101121eec1a282f8803f0184000808903b61eec10e865f0846007c01c804f201e2acc5558b8f189a2b2c687830f1b261e1c7f8869f11663c4416f84b4809f0e8401c85c5000204640d381a306f209cc63081610aee1fac06a85e70bca1aac1a683c0803f000410e84230cbe076c027806101121eec1af801f201e41945598aab01de32fc6708b8f159632c410880a31e22263c0da435f83b60f9c832401f83b60004211865f01121eec377812104e206a410889a3179225740c58c831882007c6cc421d80c21324030804f03b61eec4248ab3197e1f1c17c404f80020874211865f03b602243dd835f201e2acc5558b8f189a2b2c1878d0f0a1a142c34f88b31e221e1c25a804f05bf0fe450d89cb05bd0d7e030829a823f047c490429b8732120c1af421d843a076c030827512520be4241800101121eec5be8aab189a14342858ff10535038e071813103090a6e0ed8b7d15662e3c65f87190f763e8477b8189104603cc0778a2302562cdc377829b18421d6c6fc85eb09690876000806104ea24a40ed80890f7618fc38c8fa101e61bbc69540618002076c3dd804500c20fcc1f4821d00023b6c7d183a887e7076c04487bb08460fcc01c8e690e162a0453f8c731742257456584cf09a2143445a80231d2e2bbc40786bd17390fce21181db01121eec5e0804107e633dc1fe83ff9566403a1feccbf19c23ff21f9ca87150232fc4ae818903163104286801f825a007a1f4c3e9125a2a421f8c46119010fa600081db008a02243dd8041125a2c1a1f0c499082a0b0c58143df85a2371a1a8c24105323232030c001008a02240ed87bb07be20341f48423090e018401c8817074205746ba83e1059e2f0a030c00107d2108c0ed804501121eec5e0804102420184018846b15661ae467085cc80c3076c3dd80010112011402083e917820f7c2438423101a0e6416180610bae257c19d833906a21ae44eb86e3179e1cc4475812b1f72249a1a8c12104de09c412185450aee1ff43088df680c30e6424380010e6605bc24889a7053e1f8c03082430676226c1a843e987be076c49683e90072205c54843e9925a121c000804501121eec0208bc1160e126c40b80310e662acc6708b988083010435e8bb887c3108c0ed80890f76084410781d105421c0467b857518e62a0453f862307f6134c4ae8acb03c2143434f8f11132a008c50e43df83b6000402280890f76211c66c8ab315562ac46708c4d15962e5c286850b16361d0c30e869107c20004022870107bd0f862118ebf040a08421efc487000202245cc83e8875304e425f808f07c50de61d081a3034e00b412b436987c21df443f416182c20e84242835e84eb24a458341618ada1b9c36d86ed0dde13ec1b481db09f61bbc38e83e7000215c42b68161136e33fc24288791562211440689250c6e18b444790650a2d058600085710ac615b427d81db02c233fc5588849108a203413a859d0f6e2b043dd862b0c6e10ec5de41619a36058441043699bf2120c234840904a618bc622430b97e212ec12b81a0852b16a4419855c84eb16a427d86651bad078e172879e817f1b4405f8bce81db24b476940bf81da02fc00040ed8da22e547ec40bf8da2082405f827d04ea2c9c39e40bf8412011c10883ed017e03b407081e2817f082410883ed0da20a540238263017e11842338a890e4a26642ef81e084eb0f9c13a826285e7079c174cc8504ef31dc2614205983217ec5ed41ff85a601c41874181850e0a040eb8710811f205c406800104ee0de405387210192020c1f381390302260c5a4808f03fe081436b85530aae148c25082e90b6219f42d1859d09d236940b842e986f2203440b8277014e03241f3808f0002020c09c8181130626145ca8c4d03fe081436b84611692155c2a98981102a20443dd8cd5094e1d7c6c1823309fa0abe72c8e27187108ce346850b12aa19242968e62840b205c17c41ff811e0004406881704ee0de405380c901060f9c09c8181130a2b2c6c28b9513022ffc4c189b1102a204421187b9180a28dc187831106d20b4c10286c504661184140826308ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1d44968af302a21d043a187010d72072e4968feb05be2c0a0a8ca87150232fc5d28ef7012102b603b80ef0315024669082c104d901ee34180ad087e2bc47e88eab06cd01d60ed801d000207c424180450732010403a8b1b150e2a0465f8ba501da015e04182c10b323484127818b00ae2cfa03ac3990906000410d841508762c0c04182c2808300544a6401d802a16a40ed800103e200744b9853917aa14f43358c9908d2099a00ec97b0732120c0b78391066e2c0c10d401583b6007403d8001002a010403a809102a20ebc5b241518f6e02147b583408123000403a81db0f6e024203ac01500ea1bb400e88410396079c49989711a0e17a203ac1db0082000403d804500ea1edc0fb81db00ea1edc000809180f6010401c80851dd901d600a81e71256007421d82f306f20e3a014c7b713ca10540148b2a808300741cd801516c900a60f288b2802b01d403d801d008200e400a84690051005600e8041075e00542e289611ab202440ac81a4802b00040a881db0f6e010401c807b003a0cbc5408ba5107e121400a821c846f2cdc02f421d803a087200ac813101e1edc000865f065e2a044ae827714fe2b2c5438c6f19c21c2c20a8b2b0aea3c4445a87b10886217c1258c8107ea075444282850416083c00a8236843b0ebc24b4151803a01b2020c07508d201d40ed807b00020214020834113022ec409c8255043a205c67f8ab118ba007421d815110f226145ca8c2d0dde0be424d80cf000211b45c6804306ea0f1465d8c8103aa0fac10742f98c7e14043e9858484ab1edc779421d85f205461d3804183b601d400e839b1bd612141cd8001010a011402087b701d901d63ff81510072076c12a881700f600740148119000201d410e8c1080eb205c014814b074a10ec03a80ed0e163c542368b8d150e0adc4b18b7306460c64167837684ab00747bb815102320e942428a77149a095420441518ffe054400e83a718210ea68328000874f076c03d8001010a0d0467f8ab117922a0409c804516360f4412f4151803a0e940a88deb06f301ec0008085008a38121b0c12b1de50936000841b084227ec706415183b605443db801d1eee0004042807b074a12141268ef282a300747bb843b0ffa05444168c0086bf40bc1e5434b808a35ea197c70b008a1d02196c1df030d0b260228e12852320e41cb8437085a08b419b816d02ce0d845b9427780e637fa12fc84919661eb205fcf77017d047621d811c82a30e5c18c40bf872e0c7a05dc13d102e341203dc01d00f60ebc5b280bb003a01ec000803903b611a405f8b43102e17140a8821d8f6e3d420a8c0bb003a045e2348c92817701ec00e83af0072076c08b81510de6171405d86f904de08fc1208baf1656067414884968177087440b8001008a0ebc22f884515562ac45658b9715061edc2438497082a2cac21288b51166090447880bb0e762ebc3818707033a33f409583f507f2303a10ec001090604745ee8b2b084a2ebc12080ba82a3045c5a183a702a206745d7823f0ada09ba0a8c21d074e2d0c08b8bab02a20ae45b982290ada3d141a5421d874e2d0c08b815d033a2ebc11f83390ab6037203dc1db000209dc03d821d0f6e097c0f886ed12623e641968f6b1a35097e03d8277003a11a443c8a5c817f04747bb8b2b08ee05a40b1810d001e0ae4204407b800209dc0ed807b017e1ffc0799064817f076c03d87b7000201145e0827680f7007421d8001008a09dc04281db0592121c07680bf074a01ec079813d1a362f3c5e68cff0e0e2ac43c840bf96362f2c04280bf04be346a13bc01d04ee1bbc243887905b60ba424d432d8b562d42174cb2b05bf11e41208c9104de0a7c02d89fe84ef076c10e80010cbe1edc042801d04ee010455689a315021d0438084871256126c20a8de7165509de000865f003a04842438273874a000424b8bf516562e541208a7f186a09ba01bc121066e09bc13480370dea073210ec01d03f710ec15e41cf963a1d0a0b9c24304dd058640888150ebd04d628588b51166133c1ea88c8824f24c469540e190da237424588e08163338c559407b839636cc174404f925234aa00ec1db0f76007403d803901c224c4093804f15563172027c04f00f60074070893100721bb42e28753016200043ab8629069a1ffc3f387f90ece049c32f808903b61eec01381770296205c677834f0efe17ac2118b951b0a31345658e650622364c15584b5143638dc55e8ab911163452093c3a11cf9038603d80390162000402784230cbe007404481db0f761c2c67b8ba1150229fc4ae8acb1b2622d401185fb0ede0f5c730407b8162000402784230cbe02240ed87bb01c20b1c76d8177130226145d88b951b0a313410883111b3201ec1e98dad0bf612d450d8a21198a25146c1832c81c302c40ed8001009e108c32f80890f76038409d8189130a2e546c28c4d1c4e0844188830f1b32335c7f8807b1b5a17ec42840e181c200744d940e18162076c000804f0846197c00e80890f7603567028839090a24ac06a88b3110231b449240d595a62b441fe8b9719ed02c600e81db03e202c401c88170002013c211865f01121eec6a68a9915662aac5c78c4d1596364c45a8dad004a0f542fc8e60816300740ed81f1090e24ac24e83b70ffd013e00e81db009e038401c80d5026a009c42089ef0002) (ReplayFast.packedGroup 6 0x2dc02c853d0a7214ec00281db00361ee401c80150b52034c28c806918b201147798fcb0256041a069c0150b5212dc25d84b90bd2003c3b3872d1132169402d863c816f00140ed801b0f7200542d48eb70e021c9c396878518f5016600a8ea8803700542d4801b01be043404c84e9017e014c54d882c80a700542748099007216a40028a970b421c0439987270e5a05b46dd85e917923ea4549401b9ed2005402c80530a7a02dc00d4053802a16a475b87270e5a2e0402940bf802a16a46a940678c5e003c3b382e700cd016600a84db09ce16a401b8db100b102de64c8ea900cb00542d48005152e180c396868880c31c9c39689d700a7014c2f44037802a16a429d853d19322d3a00dc0150b52287a002c0151236018401c801b002a02dc42080e703ce02fc0a5870b000201940ed88170b82011401b8415160622f445c8443135e034c7a4873d162605240348bf1000a02d472f8a5481a72a1c5408ce118a6161426684f70a3d00de07680d300c200e400d8015016e210407381e7017e052c385800100ca31dc0ed8817008a1f9c3b3904f0efe19ac347812d0e7a052401b8005149e29546a48ce118de258c07c8e591c4e3ccc3cb400580ca000402280610072005405b884101ce079c05f870b03b604b439e86cb01da006c0a588170b0a160c00289f113ea2e544df8f330249001603080390036005405b884101ce079c05f814b0e16076c40b85830b0a01940008045025a1cf436580ed01a6033c092899f133a35245ff80f9068e05344258003000a075c78940f98652010c1b8847105a60bdc07c414d83b63c141a341259cb2389c6f88c39109607ac0eb853306bd00de07681db0036034c0308039002a02dc42080e703ce02fc0a58817000201c403e82fd024a29544b1837106520c9c01b414980ca1b2c07681db0036034c0308039002a02dc42080e703ce02fc0a5870b0002205c4218ab3037231bc0eb813384ba0a0a092c0610072006c00a80b71082039c0f380bf02961c2c0ed88170b06161400080ed00fa01c403286cb008a1ebc092830520d227c44fa8cdb172a26fc0eb8258825b03b40ed801b01a6018401c8015016e210407381e7017e052c385800100ca205c0228a8715023384637896318a62e9479985850b0631740928a711cb237c461c8a3f03d63734299837105f63972092c0ed03b61ebc00d80d300c200e400a80b71082039c0f380bf0296205c000807d05fa0dc41948327105103b605b81e700c20ebc07640d3816e1ffa05fc92d017d019605b884100c200e400d80270df2019205bc0610072006c0ed8817016e00040228124816f076c00d80610072205c4968015004e2534243884503361c0405b89d70dc6223c7b389210fae23ac1208148816f018401c801b004e072a030c1db125a006c03081e701a602dc0f38121925a038e21d849a817f3aac07180bf0549034e03087fe80cb3aac0e5406183b6006c000804500c211a406981390102203440b806507c6020c3d78ef2810321146bd8ab315621c143848cbf172e0ac40e74065802a16a4030846900ca19ac29c87270b3a13a44ff808080cb00542d4843b00360184000804508d2034c09c892d00ca3dcc0348c9913fe2f3429e870101021672069c01b03b62a0c1db81fa80c3006c000804501a604e403086d11926020c5e7406181a6076c000801b0242018476d41218242006c09c8001008a005421d801d074a03b43358b8d0dc60adc11e8d271799034e0ed8001008a006c0698b1b15022e9409680a7108904b62438109925a10ec1d2849881a7121c0ed801b125a00047f58121192610a4041803103e62acc0958f60817f24d433588b718c902be62e81970b0101e600a84e710662a5a03ac0150b82015e0a6833c806f2cdc1a3401d88760bba00dc01b002a246a00dc01b0742007449a848518ee039c24c8f8b16a622e44d7401d8036007c2348015003600dc08c801f03b600740008039065e2a045d28a8719c21c2c2e080450b320b04690826d129e015c72c8e2707e1015e50a8a8718de0e84000806900e201f40d08955025608bc112403788760bfa00fc3a1002a17045058e8101a5006e00e800100360f9c0228e13003e00dc234801a806f0074000801b07ce01140ed801507322c1c49a86d1163601e4543843b1eee32fc38a831900d2326415b81830672122c791401b803a0004022806d0106381400f801d0002011400d806d010600dc48387410e861c24364884b19b632c44c28b951c4e119422f8df0806f005400e8001008a076c00d806d010638142d48a87150232fc5d280ad03122114424812b03be20341a387c3090a24b457e85e50cee12dc53680af0a41006e00e8001008a005401b80831c0a006c3a0883914cd006e000803701060e6400e8045150e32fc670818b031204b409981010036084420a8316806f0e6400e8001008a10ec7bb80370e2a01a47024037802a16a43fe882d09b602fc27387451931007600e80150b7a19f4319401d82a2000402281db03e201d4406801d006e21146bd8ab315621c1c65f8b971046093c05688570e8500de000804503b607c400e803702122c6c5438a81197e2e9402b41098732120c00a8f770e2a042464c40378732000410d84331606090401b407580ea05461d0804080eb01d40ed81f108d2076c00e8001008a)) (q (ReplayFast.packedGroup 6 0x2a5c27289d6808300542d480608037006c1d7804080370004009801b01e60164031801b0e6601e400984692041018e0338d110e0e1c0c5e480dd15020df202cc01b03b607c4021c4690025006e0ed80130002001400a801b01be27fc01f80590086019c40b813d1a2202ec3838703130233fc3d087ab17622ac46598b3f153a282451f8101139a14d46e680e70b0d010e00a80990b5213a40b5804280b3005400d89ff0132042c000800505c605a402c80670e02120c05f82a100c607bc07680ef0d1215bc30140ef802a08645a740ed89061d94417889f1ac61f7c49340bf813213b4086405982d2005404c85a909d2010e05f88251835006e000801b0086016206ec1db0026001466d90491a020a9a021c1db102e041c09e80670e061c1c00980150fce1fe4422876715661dfc65f8963015a208c1278955166e28b452089d109c204046e98dcd0085019e0ed8013008a019c002405983b6004c00d8001008a001402c870100cf33dc7e58d7b150e1e843d5880f00cd016600280010036120c06e805901f203b407787f916a61d9c069889919ca1a22077c0dd00b2076c00980010036120c07680f910061dec1cd82e9064103b6002876501da18b444f8bfb080a0e6c18f40dd83b6006c03480dd102e04f40c48cff15623c1a06ec01b002a32640b181db000a004c0008483047e02d40348045053e1c046de8fcb19d235ec07787a10f5604dc4078c5680cf32fc59f80ad1046093c59b40598002006c00a806701ba01642b4851e820f076c0098045000a21146bd8ab315621c1c65f8b97015a208c12789551df1016609e81db102e004c02284cd00b204043818845156632fc4b180ad1046093c59b8dd313a21d7419480438086039e16e837081bb005403384b9097612dc00d848316a63aac073851f0ab2041c2f4810d001e058c11f80dd0b86078c3b3410d85c605a479340dd82c608fc1a180dc820f004c00080f904861adc472876705ca0e6c16640e7802a019c25d80e680cf000400d80f9002a019c28e40f983b6004c02280050d7207b43a187ab150e2a0465f8ba5015a208c12782371089019e26681db0026006c0008045000a0054033881700b21c0438387030202148c07c84eb108a2acc5588cbf172e02b4411824f12aa374c77c87c3203d040609e81db102e004c00280af0b021e843d58a55185a32fc55380ad1046093c6598c5681f3076c40b8013000a21145598ab1197e2e5c05682a71046093c4aa8cdb1df217ac2f4824311b61ada033c0150906039c03387310c7213ac31b80ed0ece1fe43bd82a101f20e041c4831a81f31cc42f38483124e324447540ed905e1f4449340678012076c00d84830026019c27c8761106a1e6440180d31d56071413840e78906005407387310c7213b40078163047e0a8a073c01b00ce039c00a82e309de1d9c3bd839b0635039e00d81db00ce004c27c8761100607c2069c92711ea2492033c4830eca20bc3ea84f905c605a41ca401b802a16a400d8067014a3264289837f0a7a3b5c17540678002019c01ec0150b5228344eb803c80cf00542d48001000a12dc25d84b90a1e3acc344837f0af2167c033403d802a16a42bb853b0a7a00f200dc01b002a16a4009803701a6029464c837f1dae275c17582951519034e00a85a91ee62dec290851f001e0dfc25b84e5047e3acc4eb82150bd1006e0008015003614ec29e803701a6326401e40d3802a12dc25c850f1d6620c454b403d802a16a40028a0d0a361a2427384e90c0e1d9c007877b0079006e00a85a912e5004e0ed80050026037c08c801b016f1ee47c480008037004c08c80df0036000416481db0026046406f801b053a043400a809905c60e5c0b48ccd072e12341ac838a8027006c0ed800500262034000804501f2034c000801b016e1c2c07340b78026076c0698001101a03b405b40f98f7206fc00080050846076c3dc80450026203400d80b7010606444238ae30e0e1c0c5598aab026204dc6708acb041e084445983fb0361034e80580138036034c38581db000a000402280f90025028671380a08027004c1d580150b8202ac0d340f98f723f2a069c0b70027006c002801501a6299c09d801319d60002009c01501a6299c00081db000a006c1978a8118a62a1c65f83a502760b2467489b7049e004c08080bd0b06205c7bb8a4d1656322a069c01b03b6001406987b901f2205c09e8ae30106000207cc1db01a600143dc80010906364404180050846076c3dc8cbf171e0624187812b059e0e641c940d38036076c00080d3102e03b67d5801b01ce076c243813d102e011400a824f1a2209ac611801b0e0e1c041d280050e861fbc35c82df14ed039e0ed88170695016602c8c2f0e81034e1cb80150906136c172838d037a0d6c6bb40b787560102057c817027a02ba050ca371115025e1cb900c80b3205c09e85848037076c0028015007216a400d87b900b2037c08684e9016e025c06980a1101a147c423863f1566336465f8701030e04ac60d40a1802a13a405040d3802a16a42b040b780b2037c00281db00361ee47c48038814300e400a85a9000a16742d087010e4e1cb409580a10bd233ac54940599ed200140ed801b0f7200e400a80b70a7201640698aa10106039c39983611f09039e00d8005002a034c01c863f03b61ee45338fca81a7) (q (ReplayFast.packedGroup 6 0x2ffc5658ab1196609647c98e1708ba2124422816114c61e8440b894f157209742368b8d078a30e40ea841b05120a0434c87110bb6192c4428b6084bb205c39085b1101a32941e7825b964201d4272817c84b324c452f400585ae001212ac25b000909461568004847b1f64002423784a20012082c105000908ce1198004844b0994002409b81360012094c129000908761ab8004805f00bc00242198956001210ac28b000907ee467800483ef1ed400241ef8dfa00120f6c8d50009079e2c7800483cb327c0024123824600120f1c8070009077e835800483b740ac00241cf9a4a00120e5c31d000907262a88004838b199c00241c394ea00120dccfff000906ce7f38004836338ec00241a9949200120d3ccd5000906865b88004833f3dec002419b9bd200120cbcdc9000906466d38004831336d40024183993600120b9ce2b000905b6736800482cb328c00241638a8600120a9c5d9000905462e98004829f1744002414d8dfe00120a4c737000904de4008004825b2014002412599a2001208ccca7000903d607a800481ef03dc00241138a960012086c6d50009042e2518004820f1b1c00241018a4a001207fc6c3000903f6360800481f71aec00240eb81d60012074c0e9000903e6296800481e714a400240e581ca0012078c4a5000903be297800481db149c00240e781fa001206ec0fb00090366258800481a703c400240bf894e001205dc4af000902b607f8004814b1b34002409f8d9e001204cc54d0009022e36b800480eb2c3400240678aa60012026cb5b000900de0028001010a00dc03a809f0116018c4d18a810e861d0435c86bb0d9a1b1c3678fff035209bc0338209047e10541f68621197a00fc02686d3001e26140e18c4d1b66142c3db80948117000403a8085000a000404f83b3200638ea040c9290ea205cc3394075800a000401b807501ea01bc68d8cff156221243db892906d6211203ac07500f310ec4948fea80eb001401b806f00c6268c00080850f6e197c017848717e901be1d8887b18bd019e0428045042101962ab800480c700145e48ba500de097a030c6f10ea5016612985e70bca1b741a68750809308a43b94037800a00dc07b8001008e419408e4047912a0ecc0028001010a03dc32f80590d9a38ec6678a7d150e2a045a48b89197e33844ae87d90aa6060c25380c100c204dc02480470a16083c3d388a7207a0a32030c0050aa6030452d897f029e335c715405990f62bca02bcb3f140e266455a81e107720fec68a4053800a23fc06988dd11b223dc448817903f220141e18607057d00e6378826e806f00e41cb803716e500e615b8056806f014c0e482e50ff60c341cb835b183a0c643db803916a600da02bc2bb057228045a98ed080a70c34021c005072e010c83582bb08122cac18c838716e5010e24183971d3e01043f18a0105722dca020c005072e0ce419d8337180e0d6c007880116562fec3bb83211ade0f0a01cc005078a1edc4248aab189a2acc6708cbf082a10d404290650cbe366407280f101ea08446208c3a806f0c341cb8ed10256280415c8b73066e0e141e1842b1de5007e2048b2a802b001432f84a50f6232b44e94005800a005406c401b8f723e22009c07100fa2cda008ca4d16560e5c18f8319014a0adc3b5400b8016073459a4009853e0024689400583b6006c00287b90022004c3858001008a3f2a009c01103b6006c00287b9007200042118013010601141fe8fca802700140ed83ff003500460ed8013003600143dc8001008a108c0088bc1003e00e40f888170322211c383870315662aac5588b8f15962e5c45a88b306fa212c0db8ac70eb20aac2d6888a803f076c009801b0002011400287b900222f040798d5f014e07c2008c01b000a0004211804503b6004c3dc81ed006e007c40b8191108e1c1c3818ab315562ac4670896315962e5c45a88b30e8617d406e81b319b625dc5db80751d7e1a7c4ca898d02562eac2ca801107ea06d42cd401f83b6006c00287b9000201140f68015003e17040ae8056803f00040ed801b000a1ee40418361003d00de00d80050002108c02281db00261ee401c8083006e11ac0208ab3197e33845c780ad054e0844051898f0bee06d2020c039006e076c00d80050f7200546908165108d00de00d80010072020c0b7801f803600140008423008a076c3dc8483201e3f2c559870119c22f4c150401b8036076c01b80390e16007c40b834b0001007e01b801501560e7400f81131ab2095c1718c691b3d007e00a80370b820e7400d80410156007c0cf8153061604ac01c870b065e2a04629804300a6148c71e857e80a700542bb8a0d0dc1010601b839d002a022a01bc01b006e1c2c0338000807b31542c1403780b2006c0ed80050002011401b83e71b762f2467f8a81156235e482e8742806f00542d4804100a614f401b8c9900c200f428d4061802a14f464c80370972143c41680648083011400d8013002a076c040880d00c6006c0098061002a16a40ed8041152e168c27284e913ae05c42bb80d1096e12e42f488030fa21ada029c07901be27fc13c805280f301043fc80791a8d016600d800100b21c2c03340598002016402183cc80b320e400a805900c714f401b8c9900ca143c01ec03d09d227fa02cc839002a0164020806181be014c4ff405997d2) (ReplayFast.packedGroup 6 0x26145ca89831a921194242800108be0fbc64081d51c4e081c2f881b500060aa419a8354815f0004052804515fd01de0058077053a01b203bc001006a002c11580a5008a1d0c53e8a8116922e94032806d043e1db45dc40438016225201ac00b006a2252020c469021100d6000808b001600d40418fa103161e943d7898319fe32fc5a48ab108c2019c03288450f8a281c4a78ab515b6023c40e81010366235c2fc8248806b002c08b401b8c1e0da2008c1671225002e021800b000202bc00d825d006a037c07280f701ea0e941158265150e2a0465f8ba5108a203403b848500223554176804116e501de0cf8340806b010c005800104ba006c03b85b110f21c8401a8d23030e36ec0959005016212145b585a307221a9c3ee80db02c500d600d800b04ba000402180770456022c39085b1130633fc4d88b491562019c0328849108a148c3e287a10f5609b440685a30b3a207451f84e902e202d429b85df0bba00d203bc0a5008a09940b48ed517722a1c03b826d197e0cb2060c397070a2dca021c0c101ea03dc07280df000202bc12e801b0086121c608804504ca09cc5408fa720ed030600d825d000205bc045800b0e66121c0e08187025603042d888791f6a26943aa86a9164103060c38045025e07240608fae8383121c0458983179233fc5a48a811562019c13288450a4616c443c800d12e505be00d816f014a002c35c85b1134905be0058001015e097439984870456011409781c9073605bc41c84910a46355423e884d0b4d05a6022826503922a043e28b8a82cb39a43858c308197008c10b4043819605a408d804280170004057801b04ba002c0b280e501ee0e946f580451cd238145408fa7174a07020b2c29d02ca05d61cd8dea804b00941aa40cb89060e6c10d8b2b084a0d42005c001015e006c243824f0d720294045887905b62bcc3a88b210ce219945b382431cfe0a7c0fa817501960ef4005424f800202bc00d825d049e21245588b9704ca21e452f80f7053a2bca127c7ab0f42093c5548ab315622d2465f8b97000a099459f887901da297407b8066849f07044228005102e2f241cd8a8104ca37aa002c24f0009099602281b0800b001413f4259814a29ba0d9cae9131502be00d825d0f7221245598aab19c22e3c56580010846020c188830f015e3afc34f88b510ba3e84098c0e501a603dc07a82b51386271c6628c89009606d410640af84ba1ee44248ab30002020c0578cbf008a062c07a822a816f02945dc40af84ba006c3dc8849156632fc09880010106300c05b80f7015e0a6a0d0c1ed05b20462057c0b701ee034c072825d00361ee44248ab3171e0004211808306222aac56581ff0b1a00144aa89c7145a02bc75f869f056902be12e86570c9607b427080ae816f02dc12e41318f7221245588b97156632fc0528bb904b20b140d986431df2336c0d081311de9016e02d889a84bb097400d84690619097600d892f04ba1724066824484bb24bc00080cd014a121c5f2894b01ee1e0a12cc1071de1089e3a087430e0a041c42541c98e862d2c03341c1909221143d5805e833f3e9c70b40b1825604ec80287210b6238bc2d1874d09ce09aa046c7b31e85006e12c801b039202c40668001008a24e404680830846121c4a580f7115e0e7c7cf8fad130a1ae407d81070e0218840e88b951dde0a84108819f18b502c649c86f10b92399a00dc1c9011a000404184230f720704022846b0036037c42480b10371070604687b9039200040418259068a408a046c1c904b2097413c806b12563fac52f8b2b01ee090446e812f0d72089a035c001008a023407280d304ca01ac7d38bdf1c2e2ac45cb8cf7038235e4382810719b5099609c8341179e2f3467f80fb020e1c2482c408d8272061c0978bc919fe03ec0838a811562023212ec1c904b2408c498825d019a01ba12ec25d14bd097e19382b284bb03dc14e41c984ba072406a80cd12720a1206ac001008a020c21187b901aa07c20e4c00104ba020c211825920461bc4498828d0f7207c46018983130a33fc5a48b951b0a2ac451b8311090a3a4c07b8d0f05560a8c4218a21101a204c0e489c102322c842f58de50ea1097613c825b84b603dc495825c84b707c412f8001008a384c495848507ba20e412e8a1704c9096607a825904b6027c3c1800084b7096c12c82a70b920ac416d89a504ce2eb2158c25904b60a9c06642ad835e195c10842a78002020c07a87b9011e357214ac24b1901096e498825901ea000414684850846020c3dc81f10316261467f8b951b0a2ac451b831104b60a5407f810d10963a4c151c2ab00be210a14ac0f504b20004146808303e2062c4c189b1169226145ca8cff15621ee42118d850622121412d829512623a4a14ac423146e1ee422e82ab00ce0194421805f01e600d432b8e5c84b720e412d428d926e0a2e06682858746381a12cc25904f303341d9425984b20f3407a809f025f00040228ed50e8601dc0358a87150232fc5d28187196604bc59b884904db1e843d58b3e84d70d4c590425b92621c842d88ca51382096a12cc0f504b207c414e89310b621c8c5a8875504cf1b7459041bd837a35da132cb2b11ba2bd43b287610259096612c825f92622bca12eca17090a0f7459588dd0ff62d4c5fc8af484b3000449880f5027236ec4c0898519fe)))) (q (q (ReplayFast.packedGroup 6 0x8ca035c001009600e476d8cff1562005444a8003011e0a3a02cc26303fa0a0202bc04b0002000c07a8fba809700544948a5e808f2434461403984ea005602c80030cb2011c00a808301ee062c5e48a81036226145658c4d1b0a260c5a48039000201ac3de84230f5207dc7c18fad07be07140ff810b0c4a32f40f0805701f6265c0f28590808f000c0428000802b000c02c8659007200540008085010603dc02388af0f7a26140e28fad1ee23134312804b0f0e0fdc4e74059802a21ec01c82db0002121c04b805900c2215424e40598002025c03784230006197c01c8487002a21ec16d808301ee1ef40438191130a0d3c0e28f71172a083c0e886251972110c02c409780de108c001865f0182020c07b87bd010e00e400a80c3012204f40c289851b0a3134565845f012d030e23480828183005443d828a812f0c4409a830e812321ec16d85b7173e37ec3a990330c5a18ac5c98bee81070054186406f80720054037406b802a2f9201cc015019900de3fd882c802b020c06f80030002021432f8091006e108c00a846b00c639140dc4015810603d400a892b00d63fac24380370002037c00186f100720b6c0d489a5024e090c1ed81510c0e11042f484031e16141a035c001006e108c04880030cbe021404180f501a603943db8341058e26145ef8b951b0a31344c782110622364c1e98c18806f024404180f701be000c01b83a500d637aa048c08301ea005407b80df0732024406a89310de2127c73d849c8123005412d4077800602140c5898519fe2e546c28c4d156208440fb88431022008200ac07700061edc00080850cbe020c06f803708462df400a8ab3155633845c78acb061e0c4475f8f110261020e1d4800280ef000400187b7010a020c07b80771de621e409c8e9281074194001407b8412074c0eb84e280ef000c03ac7b70cb202da02dc29f00b62f8a036c6950eee04b4436886b0f9e2e345848f4f0bd1010e378869510d221ac0968de50f9e06b448e40318cfa00c400e8b6f111e25c423d8b8d16063b7a018c8dd16061fda00ec69510da21ac5c68de511fd002e242849b00162c0c3748b6f11ba223c519400b890a2da45b140098f5e205c07681eb1a1627841b881e9018d0016141844b0511000e00180f7000a1fd40008009000603d400280df001600740188043009f24d424382bd1606030c7a24043808a3b6c5e48cff15022ac469080da806300740048005000603d4005867d0de201d4027881702fd0076002800b0012000c07a80f7003a07c400dc0450106381400d401d926a19f43788b63031e038419f40098016000c07b80f5000a10ec0848d8d00d90016021800301ea001400e8009014a00040188045183d00260058929003a001400180f5000200c41158ab3197e3b6c243800904890076002801d014a000c07b800b000210ec4968045074a0af424c8139171a2f3c15b806915850076005800301ee19f400e4005800603dc005800500ee01ec000892d073201145bb80831c0901ee00180f7001609d203bc0050006002c00dc839001f03d407b8001125a0e64242808307c1001600180f501ee037c005801b014a01dc007807b090601143a18a87150232fc5d28005108a017c4068769046d003e005800301be03dc07a8077003602941cb813b0e16096461f8a8100d22e94060884505960c7c190880d05ca0aec15b82b90ece122c1168307001e239c0688d3a80ef0e5c41c82910596024424582b716e60e0c18c401b8016000c07a867d1252006c241804f0dd640cc44788ed117e0efc6df401b8006037c07b80f5001619f44948a57072e006c0348c9918060ce467f8ab1108a203403b8bb3177a22341b18b73062a025a00dc00301be03dc07a800b0cfa24a452b839701822ecc5de888f003503061cb825100ed02d61cb892d1c1502461cb80111932003c04882b9086e06f406082e0801324a407a800101be126c2198b03048240d413486eb0e8e00240e640038006010a036c9351f6600960bc88c0800700940018001008a01b4709829d03e101b6001800b00020094022806d010600d40c586b9179233fc5408ab10e82348438080b5090a121c06dc7410e12089c7fa40b591fe02c646e88db160619ac3fb406d800602c40008025008a002c036843b057a36ec5e48a810e821d0c38086b914ca1a540d6837a81630004012809f006a00940008045013e1d0c5438cbf0006002c49a843b0162121c0f882a50cd60f3c10a40b19b760f32012c00b000601d414e80b10002020c0c58cff1562002c33e8003126a07c413a8025108a2034199904e804b002c0018075027602c4041818b19fe2ac42cc8d21130a2e544c08bff13062d246a4802f108a009402f80ff021a212c0eb870f026500960f2845d00ce01941a381eb055e03cc2f68a2120b6009425940b18006002c33e81f911ba0efc03a829d091625c45b78b6280eb19f449a87210b621d340be86dd09ca223c800882d048e236403a409184060e5c1b640038016000c44a4077872e10dc216848b066e025c775831302362dca00dcb4d00360bc201ac045073d000e01a800b000201dc04180af0462000c018813d2031000e01a80770002020c057800b04ea08c4494867d1f42062c67f8ab1108a0b04048880d00060af40278433189d000e3d7899313c2092c00080830316) (ReplayFast.packedGroup 6 0x2aac16982d505a231345658e8b1c72142a01ac601000200cc02380c1069a00d45b2413d83da026209dc5850afa050c0768c568273133c320850a826b01e45bb4133815a1174501810181fe04040334131926a02bc0aa412b82560122097c32b01f21f3200ac02700d60052092c0a9193a2c8436e8df2807700ec6f8403d8296197c51784d3007a04944de89bb18a625745ca809b043a0ab449e4125850e3ccc0928e5d0a1a03de4ae89a281c712340318bfb0786090414c40d581c603dc06a8112818b03cc062403d81e639e40a0803c807700ec72e89a312ba09dc10e8b36825b0684187410380c60e441c58ce7081a3582062c1410b05005605480150206031403b4109828a2fca06dc6df0ce5012e0608496808f0304084804b017e020c06d804680ff030c03f40bd817a0262001c00317b9032600180c88253000c11d411180060442093c00306b900ce0018032823b000c111411b80060bfa08bc00303b9009e0018026822b000c094411380062642087c0030441042600185f28207000c50540fd80062fc207bc00312c103d60018a9081e3000c71640e580062ff2071c003165903860018b428127000c04940db8006056a06ac00302b1034e001815e81a3000c0ab40c780062eaa062c003021d030e00181148183000c1d740ab800602aa05fc00319f102d60018b54815f000c2dc40a98006172a04ec0030b69025e00185ce810f000c2dd408580062dd2041c003175d01fe00181a280f3000c1d540778006095a039c003076901be001878080d7000c1d040638006057202cc00316f1015e001819280a7000c0cc404f80060632025c00302050126001819c808f000c0d2404382161954286403b80fe01cc59b402580060eac24e8025090500e61e38fde806b179c0a6402f8c9233ba012c003022a0eac24f849d1b6611e41ed83d90091007600183ab12522dda00dc0e9166d005600185cb1d05003e5548ab313622d2467080671c4e079a001c015112a009400e8015003624d40078003000202140f8819119fe2ac43dd82931085009600e8487002a006c49a80e2803b005400d8935003a0334007800301ee00040228153010a06444c18b4917922a0467f8ab1004a1eec421880d038a133401786b900da237458188d911ee04b43bd87f716ba2304343889107c900be39e870b0311009601286b9005d009600a843b003600940668935001e01b447b88c1121a24244858052805f003c001801d000202140c88bc9150201143a14025801e000c00e8001010a06445e48a81008a027c3a1401d802a225400a801b126a003c00e8b771ae201e200ec00f0036005400e800b076e2a0a005c9350015007600a801b126a003c21d801d1bd6010c109809512662434339886d1189007600a801b0c4e003c0018001010a064467f8ab11966003c0018001010a06444c28b95003a00bc08680ff0f5a212c32481d704c2082200ec00f0006000404281911306352407b80150036189c22e813913022ffc5a481a700ca019c05f80250f461d7c2318035053a007201ac0f903b2370a012c00f00060004042802e803b1e8c3d6875f147e272412f85368037005444a81e3001f000400a801d001e006c49a802518fa29745838487009e0fbc06f8046804b007404f803b0036003c000801d008a000c0f8874300c62a0200dc00f002a006c49d8c7c8037000c000801d008a06c45408ba516fa003c0018001003a01140d88a81002a018c08e400f800200740228003010a00540668039003600943dd8035001e3b6c4c28bc919fe31345408ab10a1a044c421873d1f9e1c140f7400f806a005401c801b004a063c00740358006007406680150072006c01287bb00020114042818b130a2e546268e2703ee00d4023841d0272000c022808503162614626850b099a143467f8ab117922a044c08bff13062d24421804b02c202a411a404b8006054c62e8843101a07bc07d8188808f000c0228046806b24d45834025926a10ec0848b8d130e21b40e380248037000c0008085003a02940228743150e32fc1a08015016a006c01a4039803a033400080450006021400a80f5013e012c20a8039126a2c1c24d8d1b14be04e4053846d130626044c287bb13622ffc5d88c4d0a1a142c02c8235013a0492025c001003a03d406680450006005401c8935160e297c023c7bb00ed00e607a801d0002000c04280ae803b000c00a8929003a2ddc1d680571bfa054439189291bfa00042438feb007210cc581816b0b16324444d8f5a807324a424d8f591f69007602580151252000401c806b15060eb4037841507de11b45c680830de2084c436801d0ce6011a041c0030f763b6c67f8ab1130a31346c2898117fe260c5a48139010a210c62e881510221c84043808301ca034c1e480f103ee026432a86490402370c5f340878272000c04286b901fa1d4431f850d0a1607bc0eb861d0511020e00187bb1db633fc55888431022205462e89851b0a26045ff8983169204e404281a700ce019450480bf14e60f2406280f9030101be025803900d6005454183ad000224a400187bb1db626146c281ff010a163467f8ab1189a210c62e881100de039406983c9039e19240fb406f80063b6c67f8ab10f7631743908843130a31344c18b491302021403b863f0ea21ae481381a700ca360c0b080bf09fa)) (q (ReplayFast.packedGroup 6 0x1a844bb401d925601e4061849f093a2e3473d83d907b61b945b980d704d1002e0038011011200e43dc84230042011404f801d0e862a1c5408a7f19c225745658e590a1607dc45988b50f1a002c01d4009800e011404f870b0e7a2a0462980c50296160c5438c6f1e66072c0088ba512c633840ca81bf1a421d7c004807d055d00860038011008a0294066874314fa2a1c5408a7f169233845d28acb0072108c3dc869f116622d401a883f0f12217401780210252017c1258a21158a00ec03e8173166e12cc05e403b800e108c02280a08043001c02280a50e8629fc5658ebf084622d4540895d150e338453d8089004208742868a371c4e084470f820504721c1407c88d1140900be00380cd014a01143a18a81174a1ee441f8a7f1596108c4598789150e338401a869f14fa2d24017812900be203c00d875f08c201940b98019055d00be0038789150e338421180350f722a044ae8045011228dc713802f1c6a142a01cc079150500d6003804500e22ada017ca8112ba07dc3dd8ff1032e006c02f4021800e099453f8acb150225745438ce1008a02243de8e2704223c4410e8ebf17ad00560768098802300dc00380a51926004400a8027019a311c08b4015800e004464980a5019a00540108817188e0272010c007019a011458d8a81174a314c5438c6f14fa2e24750883f0f6e1e84094814b0e16072c04d8f33129e2cfc56d805d109608d42338471190100560038c93002203340228b1b15022e946298a7d1712029400a8817188e04a200ac007019a3a8441f87b70f4204a4055814b0e16072c04d8585129e2cfc2668adb0a3e180c02e86890c2e212a008c0cd01aa007c0038485002a0e94037840916560c8408d8083029e004200fc007002a0e9441c8b53029e0474037801e800f001c04b802f004100c603e8e18805f001c0664017861e0c2400b82b48043016c0104007800e203401788790122205c39080af1bde1d4c819862d0c56070c05c891c805f001c0178879011e024200dc0dd003500be003880d005e21e4064402f800e205c0ba401d8f2a03dc021401585720aec15b807716a608b2007c1370ec23c0a005cff310cd000e03184830106000c05f80c305c63a7c1c5882f0691001e0008879000e003c098800b006200dc044801500f201cc3dd884315522acc5558b49171e31341ef8043003a028c79a893f05b604cc02986f10101007600080890296009c01784630265005643c8caf1f19003e00388790002003c00e82db090e016c0428069012e02bc05480890f76210c5548ab315562d245c78c4d07be028c79a804302662a0c02b8053010207cc3a484291b41003e00a80af001e01e40358469004d00560038879148a003c03c806b08d2009c06d8dee801f2a0c003c879001e0b6c0348007006e008404b8001002a02243de803500b2121c211803900ae0a8462e81d10fe500e62438f8c8043121c16d8879134a01843aa8b6f0c5e18b408f401581520052007c001000e00dc211803510f2003c04b80a90f6e197c0448091004e052c0178177004201e41a78c5d15522acc5a48ce1055a04ca010c007006e000443c8035001e025c0548091004e1edc044865f02ee052c2118f8d08da2e341e28021015a317422e8ab100760c9c11780f312d1008604487b7029600bc211803d0e1a197c62e8ab3155633845c78963189a39941078211055a0dcc0fb8cdd06620082007c0cd000200d408a8027000e005401b87bd02960224017865f084621e400786b901fe04343a985e10e0200f4237817b055d003e08a8007006e00543de80010cbe00d40138423058e052c044802f007201e4056834f08ba05b40078c5c807304540038037002a1ef4000865f006a009c21182c7029602240178f8d08da00f43868c5d15522acc5a48ce10306399410782ad01d2337201bc0c116c9005643c80370dba1ba45908de50ea9001e01a88790002005416d848700b2016c04b80a90f6e20fc5548ab315562e3c6268acb043a09dc01c8069010a108c0448f1111661ec479a8cd707be3534440888b12422afc4e288cb12ee2824003812f0569021643c80c118bd01a6243808480b7121c16d8879000226943aa860100b605342f4862f0c5a3244476405b8d521a9c023c05b12410056066803510f200540548047004e0242023c0010f6e197c41f8aab189a09dc10e8aa7185a2aa45a4808b0122052c0234015806a000400a865f0f6e20fc5548aa715562d246168c4d043a09dc08a80270296022c023c09b0376060c074895516be01342ff85e0802b00d400a8037006a011c3dc883f15662a9c6708b8f185a045409280350296026c000842303fe00dc43c87550e02379406281cb0b0a17ac30484cd0a3201a451b87a91d0d049643c80350f7220fc5558acb0002108c31f8b81164222cc3538881123a41440ef411590f20246242808580d61272023c8790182297c055811515e500de43c8e66806b21e439080af0ea61d5402386f10dba2dbc3178037019200d45cf4037890e034c74d8252806b21e40238125015e1c843aa875316de18ac04280350c2e000404487bd0de2108c35c805901920b1c01b80ad069e210c0b6845d001f042c0074047815e21e439087530eaa00d4300800100b204a41a685e70c2e18ac0a68085008e0334048404781121ef4211828f0abe) (q (ReplayFast.packedGroup 6 0x28c1fc888b157e28944fd845f10cd0026003801100061ee40078423000a0114012892b014a00540a78009102e317400d8ab315561c0c3838b8f159622cc45a8ebf0d3e21742f0884b13922b1c7148016802b01e4061800500fe03c407280c7005a08a2007c005090e003c009c0731d4d003e003801100061ee40074011800e00142438045125a04d40088895002a00bc54180f5102e004c058801b0e02126c00c8429053e02d402781490f7d004e003892d112a005407a8817000a04d4017804500261c0400dcabb000d004e4968013003300141208b03057900560038895008a006c40b8214802300144968011024d004e0028487008d00460038003011200144968135008a1eec01780f5102e31745548ab315562d245c78c4d07be028c285850d043a09dc0fb81390086134478481ed02e603ac12a804d1be22cfc46987cc801f01140fd400b802a1d7a004c0050906030c002800300c60e6402480fd01260ce411f81028007001424380c1024200440038003006e01d40194003800e001401b80a50182121c022800b00062ac45cb873b0e02003c06880bf0011003e0608487053e090453b4009892e2cac21282410011000e5f28c6b0005002e0038003000a00dc0608487008a11a40208c5f01c22c6c497814f1502205c0558ba5107e3a84007804901a2002c063400f800e1e840228b1b14fa2d244d880a5000a037c08981e503920194080803f04da03cc0b989ab0195002e15c8229001d000e0608005090e018c0058003181a240c1c9804b085e038a005c005002600dc234800a80270304008c92f18bd002e031848714f2007c070400984de052405a40038736018c241829f047e09040014005819a001c022800b000a002401381170f6e311c4248fcb014a041c07d8ab315561c2401b8ce1171e2b2c425842311662b1c7184009800e027c0878c47052e1ee40194005800e002c02280050f722ee4052892b0121001601b8005000e011405b4005800e002c008803704ca2a1c6708a7d17122d2405280450f6e1eac3d080330156004c1368a6114422b6402e8005039208f408c84b303ae00640118208800b001c4d58a210e1609945438c6f14fa2d24052800901d6039c12a84b3028e074c04c8dc30009004e003800b04ca29f45a480a500d6203c07681e502ca037c0954011800e002c02280110f7207ea008c007001202b404f800b008a1d0c53e8b4900ca11742318a7f15962a045d28a8718de072400880330e1607940798013107e15ec00e80191a5a09342ba88b507ea1dbc14a401d800e004401980450012002c04f80ad03921d0c5408ba514fa2d240f280f3002620fc2bd88130e16019422e8463150e31bc6708e5d14e2093461c8d2d01b21d7a009c007001202b404f800b008a1d0c53e8b4900ca11742318a8719c21eac3d0826d129e2884640841b03aa397410580191f6100460038009013e002c022874314fe2b2c3db8b9d101a11a4014400b8022006c0058027022d002e003801b0012002c022809f014e1174010873d150e2a046708ba5108600741938329068e07ac00982ae8043001c004800b0036027c056845d014e004438287090072210c5548ab3136235245a48ce112c601940338021006a01c40cd822f0b0e11c44054035800e1c243828009015a027c02282af146206bc2f04021800e00242318709015a11743ae875b065203bc08283550042076c17a80348073001c38487050e160024005801b013e02b422e80a70f4a1ebc01c875f068e282451f8abf110e00f40338537064e1f9401d403d8012291c284803b88c630e201cc00700161ebc3d287090e0a002400d809f015a11740538011008a0ca4231801d1496019403380ef0072008403e8071060a2f7c5af87f1190100e6003800906521c24056899f134626c46a489f306aa041417b81db006b09ec1b74021800e1c24382870b008a389c1578df1145a178426f80bb00a22cda00ec007001202b422e804519c227ac4b1835505ee0c041818371027e3972008c0070012002c02287bb0112006c008801d005e00845438a8119c22e3c5d2895d0146210c0fb850b0a1a20546c18c891456306403d402f800e24b435c80a500da23745818095171a243482b4021800e00743dd8089008a00240bb873d1f9e1c14010816d021607bc2f08843156633845c789630146081461c820904fa033a010c007003a1eec0448011008a00240bb80eb01ce0084421881103de143410c8a390a6e2e3c4b18a3b01460eec52d846f064a0422010c0070012039c0758089008a2acc5558ce1171e313405180430a1a081466e8208803b001c3dd8089008a00240bb809f015a0d3c053816d08ba210c0858df115622e5c39e8fcf1f9900460088026803724b407a4011800e0024056809f008a1c2c0cb873c80170304541400980421fd400380210022007400581110036121405380088037001c01c804500221ee42118021003a027c3a18a7f159622d400581110e1615d44408a8719c200d45408ba514fa2d24495802f00fa20fc4068925123e236c39a861700361dbc430813c8037001c409809f00be006c0b9402f800e004401c84230f72008400e800b02221c2c2ba8881008a027c3a18a8719c200d45408ba514fa24ac72c8e27042228dc15681ab03da337c41f880d1026247c44588cb157e) (ReplayFast.packedGroup 4 0x40048003125e01cc04388268007001c001800b084600140048733090e034c15081d1008a1ee400681fb1092045c5598aab011233845c78c4d1596083401880a3061e010c28588b3036a0fe43c78623131a2af4445400d800e00140048733090e034c1508003022201e4044800d01860094024892b092e01540598403005607d40a48270801b001c0058003084600140048733090e034c15081d1008a027c5d1400b800a0024399848701a60a7c496800b04823eda005c007112a00144968069090e01140068214801300142438013000e000c0088423000a01143dc800910922acc5538aab171e30b45658031116622d442c800f125607c440b81ff00161ae408380fb02461da40db87071106188c09d400b800e000c004801108461ee44248ab3171e001400781f103fe24ac0228aab159622cc44088b500622ac45cb8aa916923524243873b0e021c0c38389db124223641b2877f0016255419380eb168e05ca005c5e10bf22184005400f800e003c00880450006108c3dc800910922aac56588b515662e3c0188ab1172e2aa45a480a50d3e217439d87030e0e178466d82251c6e03ac2598955013201c4096400f800e0044022800308461ee4004884915562b2c45a88b315662e3c62680890272335c021808d061e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h30 h32 h40 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u94 := (R u30 Z1500 30)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u118 Z2781 118),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z575,Z3560,Z575,Z575⟩,(R u89 Z1369 89),(R u105 Z2144 105)⟩,⟨⟨Z157,Z2999,Z157,Z157⟩,⟨(R Z745 u16 16),Z3761,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u127 (R u96 Z1586 96) 127),Z2268⟩,⟨⟨Z272,(R u127 Z3240 127),Z272,Z272⟩,⟨Z1004,Z3910,Z1004,Z1004⟩,Z1826,Z2382⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3392,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1184,(R Z2000 u40 40),(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z606,Z3639,Z606,Z606⟩,Z1410,(R u41 Z2183 41)⟩,⟨⟨Z181,Z3052,Z181,Z181⟩,⟨(R Z775 u80 80),Z3803,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1712,Z2300⟩,⟨⟨Z293,(R u127 Z3260 127),Z293,Z293⟩,(R Z1041 u116 116),(R Z1870 u116 116),(R u127 Z2416 127)⟩,⟨⟨Z402,Z3434,Z402,Z402⟩,(R u96 Z1235 96),Z2026,Z2633⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z2862 u24 24) u54 54) u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z647,Z3670,Z647,Z647⟩,Z1444,Z2228⟩,⟨⟨(R u1 Z207 1),(R Z3100 u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z925,Z3853,Z925,Z925⟩,Z1754,Z2337⟩,⟨⟨Z315,(R u96 Z3310 96),Z315,Z315⟩,Z1083,Z1912,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z501,Z3467,Z501,Z501⟩,(R u89 Z1277 89),Z2069,Z2652⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2960,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z690 30),Z3706,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u30 Z1510 30),Z2245⟩,⟨⟨Z249,Z3140,Z249,Z249⟩,⟨Z967,Z3874,Z967,Z967⟩,(R Z1789 u33 33),Z2363⟩,⟨⟨Z336,Z3338,Z336,Z336⟩,(R u118 Z1137 118),Z1957,(R u113 Z2506 113)⟩,⟨⟨(R Z538 u9 9),Z3525,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1323 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u118 Z2762 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u118 Z2785 118),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z587 u16 16),Z3578,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u89 Z1379 89),(R u105 Z2148 105)⟩,⟨⟨Z161,(R Z3023 u57 57),Z161,Z161⟩,⟨(R Z749 u16 16),Z3765,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1593,Z2272⟩,⟨⟨Z281,(R u127 Z3248 127),Z281,Z281⟩,(R Z1011 u24 24),(R Z1841 u40 40),Z2389⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3397,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1193,Z2012,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z2822 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z616 u80 80),Z3647,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u96 Z1427 96),(R u105 Z2197 105)⟩,⟨⟨Z185,Z3068,Z185,Z185⟩,⟨Z895,Z3827,Z895,Z895⟩,Z1726,(R u105 Z2309 105)⟩,⟨⟨Z298,(R u127 Z3291 127),Z298,Z298⟩,Z1046,Z1875,Z2423⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,Z1240,Z2057,Z2637⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z654,Z3677,Z654,Z654⟩,(R u25 Z1458 25),Z2232⟩,⟨⟨Z218,(R Z3104 u116 116),Z218,Z218⟩,⟨(R Z932 u81 81),Z3857,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1762 u97 97),Z2341⟩,⟨⟨Z319,Z3320,Z319,Z319⟩,(R Z1093 u81 81),Z1929,Z2472⟩,⟨⟨(R Z507 u73 73),Z3496,(R Z507 u73 73),(R Z507 u73 73)⟩,(R u25 Z1290 25),Z2073,(R u49 Z2698 49)⟩⟩,⟨⟨⟨Z141,Z2983,Z141,Z141⟩,⟨(R (R Z718 u80 80) u94 94),Z3725,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u30 Z1520 30),Z2256⟩,⟨⟨Z256,(R u127 Z3147 127),Z256,Z256⟩,⟨(R Z983 u81 81),Z3879,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1798,Z2367⟩,⟨⟨Z343,Z3345,Z343,Z343⟩,Z1166,(R u118 Z1962 118),Z2522⟩,⟨⟨Z546,Z3533,Z546,Z546⟩,(R u25 Z1342 25),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R u118 Z2769 118)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2791,Z35,Z35⟩,⟨(R Z591 u16 16),Z3609,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1383 89),(R u105 Z2152 105)⟩,⟨⟨Z173,(R u127 Z3032 127),Z173,Z173⟩,⟨Z764,Z3773,Z764,Z764⟩,(R u127 Z1599 127),(R u41 Z2277 41)⟩,⟨⟨Z285,(R u127 Z3252 127),Z285,Z285⟩,(R Z1015 u24 24),Z1848,(R Z2403 u63 63)⟩,⟨⟨Z386,Z3418,Z386,Z386⟩,Z1198,Z2017,Z2600⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z621,Z3653,Z621,Z621⟩,(R u96 Z1432 96),(R u105 Z2207 105)⟩,⟨⟨Z190,Z3076,Z190,Z190⟩,⟨Z902,Z3831,Z902,Z902⟩,Z1731,(R u105 Z2319 105)⟩,⟨⟨Z304,(R u127 (R u96 Z3300 96) 127),Z304,Z304⟩,Z1058,Z1885,(R u127 Z2427 127)⟩,⟨⟨Z474,Z3452,Z474,Z474⟩,(R u96 Z1245 96),Z2061,Z2642⟩⟩,⟨⟨⟨Z113,(R u118 Z2880 118),Z113,Z113⟩,⟨(R Z666 u73 73),Z3684,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u89 Z1485 89),Z2236⟩,⟨⟨(R u65 Z231 65),Z3115,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z941,Z3863,Z941,Z941⟩,Z1771,Z2345⟩,⟨⟨Z328,Z3325,Z328,Z328⟩,Z1101,(R (R Z1947 u40 40) u54 54),(R Z2484 u80 80)⟩,⟨⟨Z512,Z3505,Z512,Z512⟩,(R u30 (R u25 Z1295 25) 30),Z2077,(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨⟨Z149,Z2987,Z149,Z149⟩,⟨(R (R Z723 u80 80) u94 94),Z3745,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,Z1570,Z2260⟩,⟨⟨Z260,(R u30 Z3177 30),Z260,Z260⟩,⟨Z989,Z3897,Z989,Z989⟩,Z1808,Z2371⟩,⟨⟨Z347,Z3361,Z347,Z347⟩,(R Z1171 u24 24),(R u118 Z1967 118),(R u49 Z2531 49)⟩,⟨⟨Z556,Z3539,Z556,Z556⟩,(R u25 Z1352 25),(R u41 Z2121 41),(R u118 Z2773 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z599,Z3620,Z599,Z599⟩,Z1403,(R u41 Z2171 41)⟩,⟨⟨Z177,(R u127 Z3042 127),Z177,Z177⟩,⟨(R Z771 u80 80),Z3789,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u96 (R Z1654 u94 94) 96),(R u41 Z2289 41)⟩,⟨⟨Z289,(R u127 Z3256 127),Z289,Z289⟩,(R Z1037 u116 116),Z1866,Z2412⟩,⟨⟨Z395,Z3428,Z395,Z395⟩,(R u96 Z1229 96),Z2022,(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z2833 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z634,Z3660,Z634,Z634⟩,(R u96 Z1437 96),(R u105 Z2211 105)⟩,⟨⟨(R u1 Z199 1),Z3082,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z921,Z3847,Z921,Z921⟩,Z1750,Z2329⟩,⟨⟨Z308,(R u96 Z3305 96),Z308,Z308⟩,Z1071,Z1899,Z2436⟩,⟨⟨Z497,Z3460,Z497,Z497⟩,(R u25 Z1256 25),Z2065,Z2646⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2946,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z678,Z3699,Z678,Z678⟩,(R u89 Z1492 89),Z2240⟩,⟨⟨(R u65 Z238 65),(R u127 Z3133 127),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z946,Z3869,Z946,Z946⟩,Z1782,Z2354⟩,⟨⟨Z332,Z3331,Z332,Z332⟩,Z1127,Z1951,(R u49 Z2490 49)⟩,⟨⟨Z520,Z3512,Z520,Z520⟩,(R u89 Z1316 89),Z2082,(R u113 Z2719 113)⟩⟩,⟨⟨⟨Z153,(R Z2993 u121 121),Z153,Z153⟩,⟨Z739,Z3756,Z739,Z739⟩,(R u96 Z1582 96),Z2264⟩,⟨⟨Z264,Z3190,Z264,Z264⟩,⟨Z997,Z3903,Z997,Z997⟩,(R Z1817 u97 97),Z2375⟩,⟨⟨Z351,Z3370,Z351,Z351⟩,Z1177,Z1977,(R u118 (R u113 Z2554 113) 118)⟩,⟨⟨Z565,Z3553,Z565,Z565⟩,(R u25 Z1356 25),(R u41 Z2125 41),(R u118 Z2777 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u118 Z2782 118),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z580,Z3561,Z580,Z580⟩,(R u89 Z1370 89),(R u105 Z2145 105)⟩,⟨⟨Z158,Z3007,Z158,Z158⟩,⟨(R Z746 u16 16),Z3762,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u96 Z1587 96),Z2269⟩,⟨⟨Z275,(R u127 Z3245 127),Z275,Z275⟩,⟨Z1005,Z3911,Z1005,Z1005⟩,Z1833,Z2384⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3393,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1185,(R Z2001 u40 40),(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z2818 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z612 u80 80),Z3641,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1414,(R u41 Z2184 41)⟩,⟨⟨Z182,Z3056,Z182,Z182⟩,⟨Z776,Z3821,Z776,Z776⟩,Z1723,(R u105 Z2303 105)⟩,⟨⟨Z294,(R u127 Z3261 127),Z294,Z294⟩,Z1042,Z1871,Z2417⟩,⟨⟨(R Z403 u80 80),Z3436,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1236 96),Z2027,Z2634⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z2863 u24 24) u40 40) u54 54),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z648,Z3671,Z648,Z648⟩,Z1447,Z2229⟩,⟨⟨(R u1 Z211 1),Z3101,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z926,Z3854,Z926,Z926⟩,Z1755,Z2338⟩,⟨⟨Z316,Z3317,Z316,Z316⟩,Z1084,(R Z1922 u97 97),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z502,Z3488,Z502,Z502⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2070,Z2681⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2963,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z693 u16 16),Z3708,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u30 Z1517 30),Z2247⟩,⟨⟨Z250,Z3141,Z250,Z250⟩,⟨Z968,Z3875,Z968,Z968⟩,(R Z1791 u33 33),Z2364⟩,⟨⟨Z340,Z3339,Z340,Z340⟩,(R Z1142 u94 94),(R u118 Z1958 118),(R u113 Z2507 113)⟩,⟨⟨Z543,Z3528,Z543,Z543⟩,(R u89 Z1324 89),(R u105 Z2101 105),(R u118 Z2763 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u118 Z2786 118),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z588 u16 16),Z3579,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u89 Z1380 89),(R u105 Z2149 105)⟩,⟨⟨Z163,(R (R Z3025 u57 57) u63 63),Z163,Z163⟩,⟨Z761,Z3767,Z761,Z761⟩,(R u127 Z1594 127),Z2273⟩,⟨⟨Z282,(R u127 Z3249 127),Z282,Z282⟩,(R Z1012 u24 24),(R Z1843 u40 40),Z2391⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3399,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1195,Z2013,(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z617 u80 80),Z3649,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1428,(R u105 Z2198 105)⟩,⟨⟨Z186,(R Z3073 u64 64),Z186,Z186⟩,⟨Z896,Z3828,Z896,Z896⟩,Z1727,(R u105 Z2313 105)⟩,⟨⟨Z300,(R u127 (R u96 Z3294 96) 127),Z300,Z300⟩,Z1052,Z1879,(R u127 Z2424 127)⟩,⟨⟨Z470,Z3447,Z470,Z470⟩,(R u96 Z1241 96),Z2058,Z2639⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u118 Z2869 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z658,Z3679,Z658,Z658⟩,(R u25 Z1459 25),Z2233⟩,⟨⟨(R u65 Z221 65),Z3105,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z933 u81 81),Z3860,(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1763 u97 97),Z2342⟩,⟨⟨Z320,Z3321,Z320,Z320⟩,(R Z1094 u81 81),Z1942,Z2473⟩,⟨⟨(R Z508 u73 73),Z3498,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u25 Z1291 25),Z2074,(R u49 Z2700 49)⟩⟩,⟨⟨⟨Z146,Z2984,Z146,Z146⟩,⟨(R Z719 u80 80),Z3729,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R u30 Z1523 30) u32 32),Z2257⟩,⟨⟨Z257,(R Z3156 u121 121),Z257,Z257⟩,⟨(R Z985 u81 81),Z3881,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1799,Z2368⟩,⟨⟨Z344,Z3347,Z344,Z344⟩,Z1167,Z1963,(R u49 Z2524 49)⟩,⟨⟨Z547,Z3534,Z547,Z547⟩,(R u25 Z1343 25),Z2117,(R u118 Z2770 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z593,Z3610,Z593,Z593⟩,Z1392,(R u105 Z2153 105)⟩,⟨⟨Z174,Z3033,Z174,Z174⟩,⟨Z765,Z3774,Z765,Z765⟩,(R u96 Z1637 96),(R u41 Z2281 41)⟩,⟨⟨Z286,(R u127 Z3253 127),Z286,Z286⟩,Z1017,Z1859,(R Z2408 u63 63)⟩,⟨⟨Z389,Z3420,Z389,Z389⟩,Z1199,Z2018,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z2830 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z622,Z3654,Z622,Z622⟩,(R u96 Z1433 96),(R u105 Z2208 105)⟩,⟨⟨Z191,(R Z3077 u64 64),Z191,Z191⟩,⟨(R Z907 u17 17),Z3832,(R Z907 u17 17),(R Z907 u17 17)⟩,(R Z1736 u33 33),(R u105 Z2320 105)⟩,⟨⟨Z305,Z3302,Z305,Z305⟩,(R Z1067 u17 17),Z1887,(R u127 Z2428 127)⟩,⟨⟨(R Z483 u9 9),Z3454,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1246,Z2062,Z2643⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u118 Z2881 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z669 u73 73),Z3686,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1486 89),Z2237⟩,⟨⟨(R u65 Z232 65),Z3125,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z942,Z3864,Z942,Z942⟩,Z1772,Z2346⟩,⟨⟨Z329,Z3326,Z329,Z329⟩,(R u30 Z1112 30),(R (R Z1948 u40 40) u54 54),(R Z2485 u80 80)⟩,⟨⟨Z517,Z3506,Z517,Z517⟩,(R u25 Z1296 25),Z2079,(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨⟨Z150,Z2988,Z150,Z150⟩,⟨Z724,Z3752,Z724,Z724⟩,(R (R Z1575 u32 32) u63 63),Z2261⟩,⟨⟨Z261,(R (R Z3179 u54 54) u64 64),Z261,Z261⟩,⟨Z991,Z3898,Z991,Z991⟩,Z1809,Z2372⟩,⟨⟨Z348,Z3363,Z348,Z348⟩,(R Z1172 u24 24),(R u118 Z1969 118),(R u49 Z2532 49)⟩,⟨⟨Z557,Z3540,Z557,Z557⟩,(R u25 Z1353 25),(R u41 Z2122 41),(R u118 Z2774 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z600,Z3632,Z600,Z600⟩,Z1404,(R u41 Z2173 41)⟩,⟨⟨Z178,(R u127 Z3043 127),Z178,Z178⟩,⟨(R Z772 u80 80),Z3792,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u41 Z2293 41)⟩,⟨⟨Z290,(R u127 Z3257 127),Z290,Z290⟩,(R Z1038 u116 116),(R Z1867 u116 116),Z2413⟩,⟨⟨Z398,Z3430,Z398,Z398⟩,(R u96 Z1232 96),Z2023,(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2836,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z643 u9 9),Z3665,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u96 Z1438 96),(R u105 Z2212 105)⟩,⟨⟨(R u1 Z200 1),Z3088,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z922,Z3848,Z922,Z922⟩,Z1751,Z2331⟩,⟨⟨Z309,(R u96 Z3306 96),Z309,Z309⟩,Z1072,Z1900,(R (R Z2456 u40 40) u64 64)⟩,⟨⟨Z498,Z3463,Z498,Z498⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2066,Z2647⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2957,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z679 30),Z3701,(R u30 Z679 30),(R u30 Z679 30)⟩,(R Z1497 u94 94),Z2241⟩,⟨⟨(R u65 Z239 65),(R u127 Z3134 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z958 u17 17),Z3870,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1783,Z2357⟩,⟨⟨Z333,Z3334,Z333,Z333⟩,(R u118 Z1128 118),(R u118 Z1953 118),(R u49 Z2491 49)⟩,⟨⟨Z530,Z3514,Z530,Z530⟩,(R u89 Z1317 89),(R u41 Z2085 41),(R u113 Z2720 113)⟩⟩,⟨⟨⟨Z154,(R Z2994 u121 121),Z154,Z154⟩,⟨Z740,Z3758,Z740,Z740⟩,(R u127 (R u96 Z1583 96) 127),Z2265⟩,⟨⟨Z265,(R u118 Z3192 118),Z265,Z265⟩,⟨Z998,Z3907,Z998,Z998⟩,Z1818,Z2376⟩,⟨⟨Z352,Z3372,Z352,Z352⟩,Z1178,Z1993,(R u118 (R u113 Z2555 113) 118)⟩,⟨⟨Z567,Z3555,Z567,Z567⟩,(R u25 Z1357 25),(R u41 Z2126 41),(R u118 Z2778 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u118 Z2783 118),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z581,Z3574,Z581,Z581⟩,(R u89 Z1371 89),(R u105 Z2146 105)⟩,⟨⟨Z159,Z3009,Z159,Z159⟩,⟨(R Z747 u16 16),Z3763,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u127 (R u96 Z1588 96) 127),Z2270⟩,⟨⟨Z276,(R u127 Z3246 127),Z276,Z276⟩,⟨Z1009,Z3914,Z1009,Z1009⟩,(R Z1839 u40 40),Z2386⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3394,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1186,(R Z2002 u40 40),(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2819,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z613 u80 80),Z3642,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u96 Z1425 96),(R u41 Z2185 41)⟩,⟨⟨Z183,Z3066,Z183,Z183⟩,⟨Z883,Z3823,Z883,Z883⟩,Z1724,(R u105 Z2307 105)⟩,⟨⟨Z296,(R u127 Z3262 127),Z296,Z296⟩,Z1044,Z1873,(R u127 Z2418 127)⟩,⟨⟨(R Z404 u80 80),Z3437,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1238 96),Z2028,Z2635⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z652,Z3672,Z652,Z652⟩,(R u30 (R u25 Z1453 25) 30),Z2230⟩,⟨⟨(R u1 Z212 1),(R Z3102 u116 116),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z928,Z3855,Z928,Z928⟩,Z1756,Z2339⟩,⟨⟨Z317,Z3318,Z317,Z317⟩,(R Z1090 u81 81),(R Z1923 u97 97),Z2462⟩,⟨⟨Z503,Z3489,Z503,Z503⟩,Z1288,Z2071,(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2970 u57 57),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z702,Z3712,Z702,Z702⟩,(R u30 Z1518 30),Z2254⟩,⟨⟨Z251,(R u127 Z3145 127),Z251,Z251⟩,⟨Z969,Z3877,Z969,Z969⟩,Z1796,Z2365⟩,⟨⟨Z341,Z3340,Z341,Z341⟩,Z1148,Z1959,(R u113 Z2511 113)⟩,⟨⟨Z544,Z3530,Z544,Z544⟩,(R Z1340 u94 94),(R u105 Z2102 105),(R u118 Z2764 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z589,Z3601,Z589,Z589⟩,(R u89 Z1381 89),(R u105 Z2150 105)⟩,⟨⟨Z165,(R u127 Z3030 127),Z165,Z165⟩,⟨Z762,Z3769,Z762,Z762⟩,Z1596,Z2274⟩,⟨⟨Z283,(R u127 Z3250 127),Z283,Z283⟩,Z1013,(R Z1844 u40 40),Z2397⟩,⟨⟨Z382,Z3412,Z382,Z382⟩,Z1196,Z2015,(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z2827 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z618,Z3651,Z618,Z618⟩,Z1429,(R u105 Z2199 105)⟩,⟨⟨Z187,(R Z3074 u64 64),Z187,Z187⟩,⟨Z898,Z3829,Z898,Z898⟩,Z1729,(R u105 Z2314 105)⟩,⟨⟨Z302,(R u127 (R u96 Z3297 96) 127),Z302,Z302⟩,Z1056,Z1880,(R u127 Z2425 127)⟩,⟨⟨Z471,Z3449,Z471,Z471⟩,(R u96 Z1242 96),Z2059,Z2640⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u118 Z2870 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z659,Z3680,Z659,Z659⟩,(R u25 Z1464 25),Z2234⟩,⟨⟨(R u65 Z225 65),Z3113,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z934 u81 81),Z3861,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1765,Z2343⟩,⟨⟨Z322,Z3323,Z322,Z322⟩,Z1095,(R (R Z1945 u40 40) u54 54),Z2482⟩,⟨⟨(R Z509 u73 73),Z3500,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u30 (R u25 Z1293 25) 30),Z2075,(R Z2705 u54 54)⟩⟩,⟨⟨⟨Z147,Z2985,Z147,Z147⟩,⟨(R (R Z720 u80 80) u94 94),Z3733,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z1553,Z2258⟩,⟨⟨Z258,Z3158,Z258,Z258⟩,⟨(R Z986 u81 81),Z3893,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1800,Z2369⟩,⟨⟨Z345,Z3351,Z345,Z345⟩,(R Z1169 u24 24),(R u118 Z1964 118),(R u49 Z2525 49)⟩,⟨⟨Z548,Z3536,Z548,Z548⟩,(R u25 Z1344 25),(R u41 Z2119 41),(R u118 Z2771 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z594,Z3612,Z594,Z594⟩,Z1394,Z2169⟩,⟨⟨Z175,Z3034,Z175,Z175⟩,⟨Z767,Z3776,Z767,Z767⟩,(R u96 Z1650 96),(R u41 Z2283 41)⟩,⟨⟨Z287,(R u127 Z3254 127),Z287,Z287⟩,Z1018,Z1862,Z2410⟩,⟨⟨Z391,Z3424,Z391,Z391⟩,Z1200,Z2019,(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z2831 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z632,Z3656,Z632,Z632⟩,Z1434,(R u105 Z2209 105)⟩,⟨⟨Z194,(R Z3078 u64 64),Z194,Z194⟩,⟨(R Z908 u17 17),Z3842,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1737 u33 33),(R u105 Z2321 105)⟩,⟨⟨Z306,(R u96 Z3303 96),Z306,Z306⟩,(R Z1068 u17 17),(R Z1896 u33 33),Z2430⟩,⟨⟨(R Z484 u9 9),Z3455,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u96 Z1247 96),Z2063,Z2644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u118 Z2882 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z670 u73 73),Z3688,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1490 89),Z2238⟩,⟨⟨(R u65 Z233 65),(R (R Z3127 u57 57) u63 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z943,Z3866,Z943,Z943⟩,Z1774,Z2347⟩,⟨⟨Z330,Z3327,Z330,Z330⟩,(R (R Z1118 u24 24) u54 54),(R Z1949 u54 54),(R Z2486 u80 80)⟩,⟨⟨Z518,Z3508,Z518,Z518⟩,(R u25 Z1297 25),Z2080,(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨⟨Z151,Z2990,Z151,Z151⟩,⟨Z735,Z3753,Z735,Z735⟩,(R (R Z1576 u32 32) u63 63),Z2262⟩,⟨⟨Z262,(R u118 Z3186 118),Z262,Z262⟩,⟨Z992,Z3901,Z992,Z992⟩,Z1810,Z2373⟩,⟨⟨Z349,Z3366,Z349,Z349⟩,(R Z1173 u24 24),(R u118 Z1970 118),(R Z2548 u54 54)⟩,⟨⟨(R Z562 u73 73),Z3542,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1354 25),(R u41 Z2123 41),(R u118 Z2775 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z2813 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z601,Z3633,Z601,Z601⟩,Z1408,(R u41 Z2181 41)⟩,⟨⟨Z179,(R u127 Z3044 127),Z179,Z179⟩,⟨(R Z773 u80 80),Z3793,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u41 Z2294 41)⟩,⟨⟨Z291,(R u127 Z3258 127),Z291,Z291⟩,(R Z1039 u116 116),(R Z1868 u116 116),(R u127 Z2414 127)⟩,⟨⟨(R Z400 u80 80),Z3432,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1233,Z2024,(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z87,Z2840,Z87,Z87⟩,⟨(R Z644 u9 9),Z3666,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u96 Z1439 96),Z2221⟩,⟨⟨(R u1 Z201 1),Z3094,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z923,Z3850,Z923,Z923⟩,Z1752,Z2332⟩,⟨⟨Z310,(R u96 Z3308 96),Z310,Z310⟩,Z1076,Z1901,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z499,Z3464,Z499,Z499⟩,(R u89 Z1272 89),Z2067,Z2648⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2958,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z681 30),Z3703,(R u30 Z681 30),(R u30 Z681 30)⟩,(R u30 Z1508 30),Z2242⟩,⟨⟨Z244,(R u127 Z3135 127),Z244,Z244⟩,⟨(R Z960 u17 17),Z3871,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1784,Z2358⟩,⟨⟨Z334,Z3335,Z334,Z334⟩,Z1133,Z1955,(R u49 Z2495 49)⟩,⟨⟨Z531,Z3515,Z531,Z531⟩,(R u89 Z1318 89),(R u41 Z2086 41),(R u113 Z2724 113)⟩⟩,⟨⟨⟨Z155,(R Z2996 u121 121),Z155,Z155⟩,⟨Z742,Z3759,Z742,Z742⟩,(R u96 Z1584 96),Z2266⟩,⟨⟨Z266,(R u118 Z3201 118),Z266,Z266⟩,⟨Z999,Z3908,Z999,Z999⟩,Z1820,Z2377⟩,⟨⟨Z353,Z3384,Z353,Z353⟩,Z1181,(R Z1998 u40 40),(R u113 Z2557 113)⟩,⟨⟨Z568,Z3557,Z568,Z568⟩,Z1366,(R u41 Z2127 41),(R u118 Z2779 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u118 Z2784 118),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z586 u16 16),Z3577,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1378 89),(R u105 Z2147 105)⟩,⟨⟨Z160,(R (R Z3020 u57 57) u63 63),Z160,Z160⟩,⟨(R Z748 u16 16),Z3764,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u127 (R u96 Z1589 96) 127),Z2271⟩,⟨⟨Z277,(R u127 Z3247 127),Z277,Z277⟩,⟨(R Z1010 u24 24),Z3915,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R Z1840 u40 40),Z2387⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3395,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1187,Z2010,(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z61,(R u127 Z2821 127),Z61,Z61⟩,⟨(R Z614 u80 80),Z3644,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u96 Z1426 96),Z2195⟩,⟨⟨Z184,Z3067,Z184,Z184⟩,⟨Z894,Z3826,Z894,Z894⟩,Z1725,(R u105 Z2308 105)⟩,⟨⟨Z297,(R u127 Z3263 127),Z297,Z297⟩,Z1045,Z1874,(R u127 Z2422 127)⟩,⟨⟨(R Z405 u80 80),Z3439,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1239,Z2029,Z2636⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z653,Z3675,Z653,Z653⟩,(R u30 (R u25 Z1454 25) 30),Z2231⟩,⟨⟨(R u1 Z213 1),(R Z3103 u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z931 u81 81),Z3856,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1757,Z2340⟩,⟨⟨Z318,Z3319,Z318,Z318⟩,(R Z1091 u81 81),Z1924,Z2463⟩,⟨⟨Z504,Z3495,Z504,Z504⟩,(R u30 (R u25 Z1289 25) 30),Z2072,(R u49 Z2694 49)⟩⟩,⟨⟨⟨Z139,(R Z2971 u57 57),Z139,Z139⟩,⟨Z704,Z3719,Z704,Z704⟩,(R u30 Z1519 30),Z2255⟩,⟨⟨Z255,(R u127 Z3146 127),Z255,Z255⟩,⟨Z972,Z3878,Z972,Z972⟩,Z1797,Z2366⟩,⟨⟨Z342,Z3341,Z342,Z342⟩,Z1161,(R u118 Z1960 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z545,Z3531,Z545,Z545⟩,Z1341,(R u105 Z2106 105),(R u118 Z2768 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2790,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z590 u16 16),Z3608,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u89 Z1382 89),(R u105 Z2151 105)⟩,⟨⟨Z172,(R u127 Z3031 127),Z172,Z172⟩,⟨Z763,Z3771,Z763,Z763⟩,(R u127 Z1597 127),Z2276⟩,⟨⟨Z284,(R u127 Z3251 127),Z284,Z284⟩,(R Z1014 u24 24),Z1846,Z2400⟩,⟨⟨Z385,Z3417,Z385,Z385⟩,Z1197,Z2016,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z2828 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z620,Z3652,Z620,Z620⟩,(R u96 Z1431 96),(R u105 Z2200 105)⟩,⟨⟨Z188,(R Z3075 u64 64),Z188,Z188⟩,⟨Z899,Z3830,Z899,Z899⟩,Z1730,(R u105 Z2315 105)⟩,⟨⟨Z303,(R u127 (R u96 Z3299 96) 127),Z303,Z303⟩,Z1057,Z1881,Z2426⟩,⟨⟨Z472,Z3451,Z472,Z472⟩,(R u96 Z1244 96),Z2060,Z2641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z660,Z3682,Z660,Z660⟩,(R u89 Z1484 89),Z2235⟩,⟨⟨(R u65 Z226 65),Z3114,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z936,Z3862,Z936,Z936⟩,Z1770,Z2344⟩,⟨⟨Z326,Z3324,Z326,Z326⟩,(R u30 Z1100 30),(R Z1946 u40 40),(R Z2483 u80 80)⟩,⟨⟨(R Z510 u73 73),Z3503,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u30 (R u25 Z1294 25) 30),Z2076,(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨⟨Z148,Z2986,Z148,Z148⟩,⟨(R (R Z721 u80 80) u94 94),Z3735,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z1567,Z2259⟩,⟨⟨Z259,(R u30 Z3168 30),Z259,Z259⟩,⟨(R Z988 u81 81),Z3896,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1801,Z2370⟩,⟨⟨Z346,Z3357,Z346,Z346⟩,(R Z1170 u24 24),(R u118 Z1966 118),(R u49 Z2530 49)⟩,⟨⟨Z555,Z3538,Z555,Z555⟩,(R u25 Z1345 25),(R u41 Z2120 41),(R u118 Z2772 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2797,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z595,Z3613,Z595,Z595⟩,Z1402,Z2170⟩,⟨⟨Z176,Z3035,Z176,Z176⟩,⟨Z768,Z3787,Z768,Z768⟩,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u41 Z2287 41)⟩,⟨⟨Z288,(R u127 Z3255 127),Z288,Z288⟩,Z1027,(R Z1865 u116 116),(R u127 Z2411 127)⟩,⟨⟨Z392,Z3427,Z392,Z392⟩,Z1228,Z2021,(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z633,Z3658,Z633,Z633⟩,Z1435,(R u105 Z2210 105)⟩,⟨⟨(R u1 Z195 1),Z3081,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z920,Z3843,Z920,Z920⟩,Z1749,Z2326⟩,⟨⟨Z307,Z3304,Z307,Z307⟩,Z1070,(R Z1897 u33 33),Z2435⟩,⟨⟨Z496,Z3456,Z496,Z496⟩,Z1250,Z2064,Z2645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2891 u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z671,Z3697,Z671,Z671⟩,(R u89 Z1491 89),Z2239⟩,⟨⟨(R u65 Z237 65),(R (R Z3131 u57 57) u63 63),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z945,Z3868,Z945,Z945⟩,Z1775,Z2349⟩,⟨⟨Z331,Z3328,Z331,Z331⟩,(R u118 Z1125 118),(R (R Z1950 u40 40) u54 54),(R Z2487 u80 80)⟩,⟨⟨Z519,Z3510,Z519,Z519⟩,(R u25 Z1298 25),Z2081,(R u113 Z2718 113)⟩⟩,⟨⟨⟨Z152,Z2991,Z152,Z152⟩,⟨Z737,Z3755,Z737,Z737⟩,(R u96 Z1581 96),Z2263⟩,⟨⟨Z263,(R u118 Z3189 118),Z263,Z263⟩,⟨Z993,Z3902,Z993,Z993⟩,(R Z1815 u97 97),Z2374⟩,⟨⟨Z350,Z3368,Z350,Z350⟩,Z1174,Z1972,(R u118 (R u113 Z2553 113) 118)⟩,⟨⟨(R Z564 u73 73),Z3543,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1355 25),(R u41 Z2124 41),(R u118 Z2776 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u127 Z2815 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z605,Z3637,Z605,Z605⟩,Z1409,(R u41 Z2182 41)⟩,⟨⟨Z180,(R Z3049 u121 121),Z180,Z180⟩,⟨(R Z774 u80 80),Z3794,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u41 Z2295 41)⟩,⟨⟨Z292,(R u127 Z3259 127),Z292,Z292⟩,(R Z1040 u116 116),(R Z1869 u116 116),Z2415⟩,⟨⟨(R Z401 u80 80),Z3433,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1234,Z2025,(R Z2626 u116 116)⟩⟩,⟨⟨⟨Z88,(R (R (R Z2861 u40 40) u54 54) u64 64),Z88,Z88⟩,⟨Z646,Z3668,Z646,Z646⟩,Z1440,Z2223⟩,⟨⟨(R u1 Z205 1),(R Z3099 u116 116),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z924,Z3852,Z924,Z924⟩,Z1753,Z2333⟩,⟨⟨Z314,(R u96 Z3309 96),Z314,Z314⟩,Z1077,Z1911,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z500,Z3465,Z500,Z500⟩,(R u89 Z1273 89),Z2068,Z2651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2959,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z688 30),Z3704,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u30 Z1509 30),Z2243⟩,⟨⟨Z247,Z3139,Z247,Z247⟩,⟨(R Z962 u17 17),Z3872,(R Z962 u17 17),(R Z962 u17 17)⟩,(R Z1786 u33 33),Z2359⟩,⟨⟨Z335,Z3337,Z335,Z335⟩,(R u118 Z1134 118),(R u118 Z1956 118),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R Z536 u9 9),Z3521,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1322 89),(R u41 Z2090 41),(R u113 Z2725 113)⟩⟩,⟨⟨⟨Z156,(R Z2997 u121 121),Z156,Z156⟩,⟨Z743,Z3760,Z743,Z743⟩,(R u96 Z1585 96),Z2267⟩,⟨⟨Z267,(R Z3207 u94 94),Z267,Z267⟩,⟨Z1003,Z3909,Z1003,Z1003⟩,Z1822,Z2380⟩,⟨⟨Z354,Z3385,Z354,Z354⟩,Z1182,(R Z1999 u40 40),Z2575⟩,⟨⟨Z569,Z3559,Z569,Z569⟩,(R u89 Z1368 89),Z2143,(R u118 Z2780 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)
