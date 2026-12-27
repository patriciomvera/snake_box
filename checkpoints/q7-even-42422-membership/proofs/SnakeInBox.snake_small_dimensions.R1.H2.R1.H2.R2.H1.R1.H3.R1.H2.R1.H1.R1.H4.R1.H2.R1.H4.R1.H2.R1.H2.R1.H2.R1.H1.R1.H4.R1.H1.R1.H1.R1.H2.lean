import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s700083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109412288176133265261412394) (lf 57349) (lf 57349)) (node (lf 48929945346057) (lf 3522847) (lf 48929945346057) (lf 48929945346057)) (lf 132504104607889) (lf 12249124496039062568972)) (node (node (lf 40133852274697) (lf 7584211053) (lf 40133852274697) (lf 40133852274697)) (node (lf 52231030431771) (lf 3522881) (lf 52231030431771) (lf 52231030431771)) (lf 35737953443865) (lf 712789)) (node (node (lf 95117487743115) (lf 140204713140459) (lf 95117487743115) (lf 95117487743115)) (node (lf 810742502202318980) (lf 3195235) (lf 810742502202318980) (lf 810742502202318980)) (lf 69823350956087) (lf 68725987057693)) (node (node (lf 149534722342920) (lf 3285391) (lf 149534722342920) (lf 149534722342920)) (node (lf 129204227498123) (lf 3342721) (lf 129204227498123) (lf 129204227498123)) (lf 43435608825863) (lf 1892581))) (node (node (node (lf 4630683653) (lf 68727060930637) (lf 4630683653) (lf 4630683653)) (node (lf 119307280507017) (lf 3162411) (lf 119307280507017) (lf 119307280507017)) (lf 7852204085) (lf 61029271330891)) (node (node (lf 110511187435657) (lf 13724936101521842143284) (lf 110511187435657) (lf 110511187435657)) (node (lf 8191210140627843104918) (lf 3162443) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101716973658265) (lf 6376054807)) (node (node (lf 7527046280383705464964) (lf 2089087) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005338443943) (lf 3342697) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 139103053652125)) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 95119232770189) (lf 2080894) (lf 95119232770189) (lf 95119232770189)) (lf 57729259987013) (lf 16443547813))) (node (node (node (lf 4764803079) (lf 69826572574799) (lf 4764803079) (lf 4764803079)) (node (lf 1270046982634954762) (lf 3506479) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 3825655847) (lf 131405532717199)) (node (node (lf 5033287691) (lf 13798732086115580952630) (lf 5033287691) (lf 5033287691)) (node (lf 123705863938201) (lf 3539279) (lf 123705863938201) (lf 123705863938201)) (lf 1532059) (lf 66526426865689)) (node (node (lf 43433863536651) (lf 8523849841) (lf 43433863536651) (lf 43433863536651)) (node (lf 57728185999397) (lf 3178869) (lf 57728185999397) (lf 57728185999397)) (lf 1581121) (lf 15101321423)) (node (node (lf 10182981059645284720644) (lf 3277077) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 91277957943849737030778894) (lf 972891882211819716) (lf 16577781927))) (node (node (node (lf 13356032135) (lf 132507192058063) (lf 13356032135) (lf 13356032135)) (node (lf 1279072873654468620) (lf 3211577) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 16577388711) (lf 132506252353743)) (node (node (lf 24740152582155) (lf 136905775554777) (lf 24740152582155) (lf 24740152582155)) (node (lf 55528357437477) (lf 3277149) (lf 55528357437477) (lf 55528357437477)) (lf 12953428125) (lf 1810635)) (node (node (lf 96217938911367) (lf 8121098305) (lf 96217938911367) (lf 96217938911367)) (node (lf 1400875) (lf 3219847) (lf 1400875) (lf 1400875)) (lf 46734143692805) (lf 123710025179345)) (node (node (lf 47832447049751) (lf 3195163) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849709) (lf 129206375243915) (lf 66528037642281)))) (node (node (node (node (lf 1106053) (lf 16846250155) (lf 1106053) (lf 1106053)) (node (lf 48932092846101) (lf 3260709) (lf 48932092846101) (lf 48932092846101)) (lf 8855301943827363070096) (lf 112713566560397)) (node (node (lf 92918464454791) (lf 132507191877809) (lf 92918464454791) (lf 92918464454791)) (node (lf 10551960965571011592206) (lf 3293509) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 94300641436780481776877608) (lf 5973385237)) (node (node (lf 112711552835723) (lf 16980598971) (lf 112711552835723) (lf 112711552835723)) (node (lf 30239724216359) (lf 3342691) (lf 30239724216359) (lf 30239724216359)) (lf 34638576082975) (lf 68725718491165)) (node (node (lf 114908697059465) (lf 3350935) (lf 114908697059465) (lf 114908697059465)) (node (lf 1417261) (lf 1294366) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 1876069))) (node (node (node (lf 10000343173) (lf 68726792429613) (lf 10000343173) (lf 10000343173)) (node (lf 7969714099905612644488) (lf 3309867) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515701) (lf 61029271330831)) (node (node (lf 7379382255801213173892) (lf 138555110105268) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88521357631641) (lf 3342667) (lf 88521357631641) (lf 88521357631641)) (lf 136902151184553) (lf 1777753)) (node (node (lf 1171471) (lf 115457101795695841518534718) (lf 1171471) (lf 1171471)) (node (lf 100617059360903) (lf 3244397) (lf 100617059360903) (lf 100617059360903)) (lf 106115691307167) (lf 69825498701911)) (node (node (lf 15944596496389) (lf 3358987) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 57729259986953) (lf 7449944167))) (node (node (node (lf 4764917767) (lf 69826438324271) (lf 4764917767) (lf 4764917767)) (node (lf 10671595675) (lf 3227955) (lf 10671595675) (lf 10671595675)) (lf 4228309015) (lf 8781650092566125297862)) (node (node (lf 80396297311661228071944203) (lf 140204310323383) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 106113677861009) (lf 3277139) (lf 106113677861009) (lf 106113677861009)) (lf 16845889723) (lf 66526426767385)) (node (node (lf 43433863667727) (lf 8523817057) (lf 43433863667727) (lf 43433863667727)) (node (lf 10920940896786378440740) (lf 3309941) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 12953575585) (lf 123710025097375)) (node (node (lf 99516071190661) (lf 3211543) (lf 99516071190661) (lf 99516071190661)) (lf 96218744414351) (lf 972891882211803272) (lf 62129454243913))) (node (node (node (lf 22541129293831) (lf 132507191861423) (lf 22541129293831) (lf 22541129293831)) (node (lf 14832345243) (lf 3391803) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 132505178579145)) (node (node (lf 42334217674763) (lf 136905708437720) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528894341157) (lf 3244383) (lf 55528894341157) (lf 55528894341157)) (lf 16980025517) (lf 2056415)) (node (node (lf 6420178585566483398790) (lf 14167666970339759226944) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 32438613270539) (lf 3342715) (lf 32438613270539) (lf 32438613270539)) (lf 11953940565910847266820) (lf 123709890896033)) (node (node (lf 87421443301511) (lf 3326235) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783057) (lf 1679437) (lf 108807751456828358694338600)))) (node (node (node (node (lf 1089541) (lf 62129722712141) (lf 1089541) (lf 1089541)) (node (lf 10330573028832560988180) (lf 3260711) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 168229171806260) (lf 8117504253868195217548)) (node (node (lf 110512261111943) (lf 132507124760752) (lf 110512261111943) (lf 110512261111943)) (node (lf 105014166282391) (lf 3293511) (lf 105014166282391) (lf 105014166282391)) (lf 106115288719513) (lf 7852433477)) (node (node (lf 95118293082253) (lf 2072701) (lf 95118293082253) (lf 95118293082253)) (node (lf 56627600613383) (lf 3539301) (lf 56627600613383) (lf 56627600613383)) (lf 69823216672815) (lf 16980386013)) (node (node (lf 97317584773261) (lf 3449251) (lf 97317584773261) (lf 97317584773261)) (node (lf 1351104630041640972) (lf 1572928) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12027736550504451858438) (lf 7852630117))) (node (node (node (lf 11074117765) (lf 110016824868412175078228012) (lf 11074117765) (lf 11074117765)) (node (lf 7969822190145161560200) (lf 3440941) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482917) (lf 12322920488879339945998)) (node (node (lf 7379454317793767399556) (lf 69827109511255) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 88521357598865) (lf 3457357) (lf 88521357598865) (lf 88521357598865)) (lf 9150418326558640242840) (lf 66526426882121)) (node (node (lf 17043571204103) (lf 140204310388927) (lf 17043571204103) (lf 17043571204103)) (node (lf 1384489) (lf 3342703) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 69825498701855)) (node (node (lf 46730922074117) (lf 3408145) (lf 46730922074117) (lf 46730922074117)) (lf 61027123585067) (lf 12101532535098123534404) (lf 7449927751))) (node (node (node (lf 10134560903) (lf 61029808201775) (lf 10134560903) (lf 10134560903)) (node (lf 1286173) (lf 3391797) (lf 1286173) (lf 1286173)) (lf 12819308727) (lf 8781650092016033906830)) (node (node (lf 13624254603) (lf 2039929) (lf 13624254603) (lf 13624254603)) (node (lf 7084274890716363292816) (lf 3424597) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953542813) (lf 123709622395033)) (node (node (lf 87420906365063) (lf 8523620417) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318121824393) (lf 3277175) (lf 97318121824393) (lf 97318121824393)) (lf 12953460897) (lf 17114587295)) (node (node (lf 17044108140551) (lf 3326231) (lf 17044108140551) (lf 17044108140551)) (lf 7010555477762724118670) (lf 58829040082955) (lf 57731273269289))) (node (node (node (lf 40134925950983) (lf 140203773452495) (lf 40134925950983) (lf 40134925950983)) (node (lf 121506572181645) (lf 3309887) (lf 121506572181645) (lf 121506572181645)) (lf 66524279136297) (lf 132505178579089)) (node (node (lf 24740957921293) (lf 136905708208312) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773348927599370608644) (lf 3375457) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1135012671697354908) (lf 2056347)) (node (node (lf 7600842271574581174406) (lf 14167657960940944228416) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 58827831894059) (lf 3506557) (lf 58827831894059) (lf 58827831894059)) (lf 125907571875973) (lf 1013431976714764448)) (node (node (lf 86871620378758) (lf 3473693) (lf 86871620378758) (lf 86871620378758)) (lf 97318390276241) (lf 51132458688525) (lf 7315742795)))) (node (node (node (node (lf 4630585349) (lf 59930564993069) (lf 4630585349) (lf 4630585349)) (node (lf 119307280507029) (lf 3424553) (lf 119307280507029) (lf 119307280507029)) (lf 12483739828) (lf 990906280989720716)) (node (node (lf 92919001325701) (lf 13724936103172250566740) (lf 92919001325701) (lf 92919001325701)) (node (lf 122606218043535) (lf 3424585) (lf 122606218043535) (lf 122606218043535)) (lf 136901614297241) (lf 5973401671)) (node (node (lf 112711552835717) (lf 16980599029) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144912192706764806) (lf 3506535) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 96114251527134608856891422) (lf 16980353181)) (node (node (lf 114910844690577) (lf 3514795) (lf 114910844690577) (lf 114910844690577)) (node (lf 11068532857727317475340) (lf 1835104) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 126457260597382) (lf 7852564517))) (node (node (node (lf 13221798021) (lf 62129856929839) (lf 13221798021) (lf 13221798021)) (node (lf 32437539397643) (lf 3359023) (lf 32437539397643) (lf 32437539397643)) (lf 16443154597) (lf 114912858300559)) (node (node (lf 2885787659) (lf 13798732086666477748310) (lf 2885787659) (lf 2885787659)) (node (lf 123705863954577) (lf 3408207) (lf 123705863954577) (lf 123705863954577)) (lf 3959775259) (lf 66526963769429)) (node (node (lf 43432789811215) (lf 1148555360443547838) (lf 43432789811215) (lf 43432789811215)) (node (lf 31338833174537) (lf 3457393) (lf 31338833174537) (lf 31338833174537)) (lf 140200551833759) (lf 69825364353055)) (node (node (lf 46732801187861) (lf 3522833) (lf 46732801187861) (lf 46732801187861)) (lf 11142328850567594852390) (lf 12101532535098123517960) (lf 108203214782563847118569510))) (node (node (node (lf 11208351879) (lf 140203907735787) (lf 11208351879) (lf 11208351879)) (node (lf 51129237020685) (lf 3424567) (lf 51129237020685) (lf 51129237020685)) (lf 12819292327) (lf 114912858316945)) (node (node (lf 11476885643) (lf 8121032793) (lf 11476885643) (lf 11476885643)) (node (lf 8265006124671490523280) (lf 3424599) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 16980074653) (lf 123159866572952)) (node (node (lf 113810124972175) (lf 8389533793) (lf 113810124972175) (lf 113810124972175)) (node (lf 792726454291169416) (lf 3449251) (lf 792726454291169416) (lf 792726454291169416)) (lf 46734412161093) (lf 6510338137)) (node (node (lf 47830433718279) (lf 3473689) (lf 47830433718279) (lf 47830433718279)) (lf 8781505959233624260750) (lf 13893214411) (lf 66527500738633))) (node (node (node (lf 22541666164741) (lf 9372026984762366017742) (lf 22541666164741) (lf 22541666164741)) (node (lf 34636696870935) (lf 3408193) (lf 34636696870935) (lf 34636696870935)) (lf 66524816023605) (lf 132506252353681)) (node (node (lf 42333143932933) (lf 1702429936701104234) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517145063557) (lf 3490145) (lf 99517145063557) (lf 99517145063557)) (lf 35738356244511) (lf 68725987057749)) (node (node (lf 1224988445433233416) (lf 3219847) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816082665643) (lf 3211649) (lf 102816082665643) (lf 102816082665643)) (lf 125358017388676) (lf 843877)) (node (node (lf 13745439023113) (lf 3408159) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833297) (lf 59928551661581) (lf 7449960491))))) (node (node (node (node (node (lf 90117) (lf 16846282987) (lf 90117) (lf 90117)) (node (lf 48932092846103) (lf 3178789) (lf 48932092846103) (lf 48932092846103)) (lf 7084346957107568115856) (lf 12249124504285601153036)) (node (node (lf 40134926016521) (lf 7584211049) (lf 40134926016521) (lf 40134926016521)) (node (lf 52228882882575) (lf 3547567) (lf 52228882882575) (lf 52228882882575)) (lf 66524816023593) (lf 22683500628)) (node (node (lf 112709673787531) (lf 17114833147) (lf 112709673787531) (lf 112709673787531)) (node (lf 1026919682362613892) (lf 3228003) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738356146207) (lf 68725718556749)) (node (node (lf 149534722326536) (lf 3293443) (lf 149534722326536) (lf 149534722326536)) (node (lf 837765199746654346) (lf 1179664) (lf 837765199746654346) (lf 837765199746654346)) (lf 56630687899719) (lf 1925349))) (node (node (node (lf 4630814725) (lf 68727060930605) (lf 4630814725) (lf 4630814725)) (node (lf 119309428007063) (lf 3195179) (lf 119309428007063) (lf 119309428007063)) (lf 3557072917) (lf 52232104534031)) (node (node (lf 110512261177481) (lf 139104933028069) (lf 110512261177481) (lf 110512261177481)) (node (lf 8191210140627843104910) (lf 3244363) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 136901614280873) (lf 5839052823)) (node (node (lf 7527046286980976582794) (lf 8523735135) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100616656707719) (lf 3391851) (lf 100616656707719) (lf 100616656707719)) (lf 106115691372719) (lf 1135030266232406172)) (node (node (lf 7674638256168252850312) (lf 3424519) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686285) (lf 40136939708425) (lf 15369543845))) (node (node (node (lf 1543626759) (lf 69826572574767) (lf 1543626759) (lf 1543626759)) (node (lf 1270046982769172490) (lf 3522863) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 3825655831) (lf 131406606491847)) (node (node (lf 2885902347) (lf 140204444672231) (lf 2885902347) (lf 2885902347)) (node (lf 106113677893777) (lf 3162451) (lf 106113677893777) (lf 106113677893777)) (lf 2056379) (lf 66526963769417)) (node (node (lf 25840603750407) (lf 8523849825) (lf 25840603750407) (lf 25840603750407)) (node (lf 57727112224777) (lf 3195253) (lf 57727112224777) (lf 57727112224777)) (lf 4362592313) (lf 17114603743)) (node (node (lf 10182981059645553156100) (lf 3293461) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 97318524477583) (lf 936859236700815496) (lf 15503777959))) (node (node (node (lf 7305658333200028598407) (lf 132507192058031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10478164980977407000588) (lf 3277113) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16577388695) (lf 123709085573265)) (node (node (lf 42332338626571) (lf 136905775554745) (lf 42332338626571) (lf 42332338626571)) (node (lf 29139809902597) (lf 3293533) (lf 29139809902597) (lf 29139809902597)) (lf 16980123821) (lf 2056413)) (node (node (lf 113810124955783) (lf 8120967233) (lf 113810124955783) (lf 113810124955783)) (node (lf 32438747504683) (lf 3244411) (lf 32438747504683) (lf 32438747504683)) (lf 55530236715013) (lf 123710025179297)) (node (node (lf 47832446984199) (lf 3244315) (lf 47832446984199) (lf 47832446984199)) (lf 106114751783081) (lf 15772278987) (lf 62129453998121)))) (node (node (node (node (lf 1138821) (lf 15772246187) (lf 1138821) (lf 1138821)) (node (lf 48932092846089) (lf 3309861) (lf 48932092846089) (lf 48932092846089)) (lf 450613) (lf 114912724033677)) (node (node (lf 110510650499207) (lf 16175186128) (lf 110510650499207) (lf 110510650499207)) (node (lf 10551960982613777399830) (lf 3342661) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 94300641436780481776877592) (lf 6241820741)) (node (node (lf 86321394720901) (lf 17114816747) (lf 86321394720901) (lf 86321394720901)) (node (lf 25841275035655) (lf 3391845) (lf 25841275035655) (lf 25841275035655)) (lf 69823216705583) (lf 12839492374438441812044)) (node (node (lf 97317584773263) (lf 3391749) (lf 97317584773263) (lf 97317584773263)) (node (lf 24741897609229) (lf 1376296) (lf 24741897609229) (lf 24741897609229)) (lf 47834057990151) (lf 7315726437))) (node (node (node (lf 11074084997) (lf 59930162339885) (lf 11074084997) (lf 11074084997)) (node (lf 7969822190145161576596) (lf 3326251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622757) (lf 12322920488879339946054)) (node (node (lf 7379454313395251101828) (lf 136355885383860) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88521357631633) (lf 3375437) (lf 88521357631633) (lf 88521357631633)) (lf 136902151184537) (lf 53332287348809)) (node (node (lf 17043571204107) (lf 140204578889967) (lf 17043571204107) (lf 17043571204107)) (node (lf 1035923583082487942) (lf 3244399) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 140200686117039) (lf 53332690001951)) (node (node (lf 29139004497941) (lf 3391755) (lf 29139004497941) (lf 29139004497941)) (lf 34637770743847) (lf 57730333745221) (lf 7986815079))) (node (node (node (lf 4765048839) (lf 61030076637231) (lf 4765048839) (lf 4765048839)) (node (lf 10671579275) (lf 3277107) (lf 10671579275) (lf 10671579275)) (lf 7986470967) (lf 8191291231262545068174)) (node (node (lf 9597722763) (lf 139654621749478) (lf 9597722763) (lf 9597722763)) (node (lf 123705863905425) (lf 3293523) (lf 123705863905425) (lf 123705863905425)) (lf 12550758555) (lf 103972048137830297584173080)) (node (node (lf 87420906365067) (lf 8523817025) (lf 87420906365067) (lf 87420906365067)) (node (lf 10920940888539839889416) (lf 3342709) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115691323553) (lf 140202833862815)) (node (node (lf 98966248267908) (lf 3227927) (lf 98966248267908) (lf 98966248267908)) (lf 131403384971431) (lf 1663051) (lf 62129454243881))) (node (node (node (lf 40133315338247) (lf 140203773485263) (lf 40133315338247) (lf 40133315338247)) (node (lf 10805813389) (lf 3506491) (lf 10805813389) (lf 10805813389)) (lf 35737953558553) (lf 114912724066449)) (node (node (lf 15944059559941) (lf 136905708437688) (lf 15944059559941) (lf 15944059559941)) (node (lf 55528357404677) (lf 3277151) (lf 55528357404677) (lf 55528357404677)) (lf 16980025501) (lf 1826971)) (node (node (lf 7600770206283894702214) (lf 14167666970339759095872) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 58827831877675) (lf 3391869) (lf 58827831877675) (lf 58827831877675)) (lf 11953940565911115702276) (lf 123709622460577)) (node (node (lf 100615985504407) (lf 3375389) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607919) (lf 51132458688581) (lf 1925227)))) (node (node (node (node (lf 872488965) (lf 62129722712109) (lf 872488965) (lf 872488965)) (node (lf 10330573028832560988168) (lf 3309863) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1499317) (lf 936861435992506508)) (node (node (lf 84122371432581) (lf 16174940336) (lf 84122371432581) (lf 84122371432581)) (node (lf 122606352326807) (lf 3342663) (lf 122606352326807) (lf 122606352326807)) (lf 136902151184567) (lf 5704818709)) (node (node (lf 112711552868493) (lf 8389501021) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239724199943) (lf 3359079) (lf 30239724199943) (lf 30239724199943)) (lf 69823216672799) (lf 15101304989)) (node (node (lf 97317584773257) (lf 3457285) (lf 97317584773257) (lf 97317584773257)) (node (lf 1351139264859291684) (lf 1638472) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 12027736550504854511622) (lf 7315693637))) (node (node (node (lf 13221601413) (lf 1957999) (lf 13221601413) (lf 13221601413)) (node (lf 1269787) (lf 3457325) (lf 1269787) (lf 1269787)) (lf 1482901) (lf 12322920488879339913230)) (node (node (lf 1138699) (lf 66528440279127) (lf 1138699) (lf 1138699)) (node (lf 106113677910169) (lf 3490125) (lf 106113677910169) (lf 106113677910169)) (lf 1531963) (lf 48934106505241)) (node (node (lf 25839664226311) (lf 140203773386943) (lf 25839664226311) (lf 25839664226311)) (node (lf 31338833174565) (lf 3375473) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866527) (lf 69825364418639)) (node (node (lf 46732801155093) (lf 3440913) (lf 46732801155093) (lf 46732801155093)) (lf 34637770711055) (lf 12101460469257547055112) (lf 7449927719))) (node (node (node (lf 11208302727) (lf 69826438094895) (lf 11208302727) (lf 11208302727)) (node (lf 15944730714125) (lf 3473717) (lf 15944730714125) (lf 15944730714125)) (lf 12416639143) (lf 114912858317001)) (node (node (lf 10403045515) (lf 66528440164409) (lf 10403045515) (lf 10403045515)) (node (lf 8264866511433774596240) (lf 3473749) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16980123835) (lf 136904298930329)) (node (node (lf 96216999387271) (lf 8389599345) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716168319113) (lf 3309943) (lf 101716168319113) (lf 101716168319113)) (lf 106115288670369) (lf 140202699514015)) (node (node (lf 30238650343447) (lf 3375385) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 58829174300683) (lf 66528037642341))) (node (node (node (lf 13745036271621) (lf 140203773452463) (lf 13745036271621) (lf 13745036271621)) (node (lf 8117288054694580748428) (lf 3326271) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524279136281) (lf 132506252353737)) (node (node (lf 42333143965709) (lf 136905573990584) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517413531813) (lf 3408225) (lf 99517413531813) (lf 99517413531813)) (lf 1135009372759752860) (lf 1126021967398912154)) (node (node (lf 7600842271574514024582) (lf 3162371) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 58827026554891) (lf 3359103) (lf 58827026554891) (lf 58827026554891)) (lf 125907840311429) (lf 1013431976714698912)) (node (node (lf 100065759912070) (lf 3490077) (lf 100065759912070) (lf 100065759912070)) (lf 132503030833321) (lf 59928551710733) (lf 7315742763)))) (node (node (node (node (lf 1409392645) (lf 68727060930661) (lf 1409392645) (lf 1409392645)) (node (lf 101715631349911) (lf 3457321) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 1695823)) (node (node (lf 110511187370117) (lf 13724936103172250566708) (lf 110511187370117) (lf 110511187370117)) (node (lf 122608365592727) (lf 3457353) (lf 122608365592727) (lf 122608365592727)) (lf 106115288703145) (lf 5973401623)) (node (node (lf 112711552966797) (lf 16980599005) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144912193109417990) (lf 3211625) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 96114251522628260181950494) (lf 139103322218701)) (node (node (lf 6493974569610265067656) (lf 3522821) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1351139264859242508) (lf 1966192) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 126457663250566) (lf 6778560549))) (node (node (node (lf 7231862348606289805445) (lf 69826572574823) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 32437673615371) (lf 3408175) (lf 32437673615371) (lf 32437673615371)) (lf 16443154581) (lf 131405666967751)) (node (node (lf 5033271307) (lf 13798732086666477748278) (lf 5033271307) (lf 5033271307)) (node (lf 123708011454623) (lf 3440975) (lf 123708011454623) (lf 123708011454623)) (lf 11585104751532957843482) (lf 53332287332377)) (node (node (lf 43433863553039) (lf 1148555359906676926) (lf 43433863553039) (lf 43433863553039)) (node (lf 57728185999399) (lf 3482023) (lf 57728185999399) (lf 57728185999399)) (lf 140200551768223) (lf 12913288357932668993614)) (node (node (lf 46732801122309) (lf 3178773) (lf 46732801122309) (lf 46732801122309)) (lf 11142328842320922066958) (lf 119310502125705) (lf 16577847527))) (node (node (node (lf 13355835527) (lf 132507192090831) (lf 13355835527) (lf 13355835527)) (node (lf 1279038238836817932) (lf 3473719) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12819292311) (lf 123709085573321)) (node (node (lf 7453250302387237781643) (lf 8121032761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1351717) (lf 3211609) (lf 1351717) (lf 1351717)) (lf 12953493677) (lf 136354476007576)) (node (node (lf 113811198713999) (lf 8389533761) (lf 113811198713999) (lf 113811198713999)) (node (lf 828755251310133384) (lf 3162491) (lf 828755251310133384) (lf 828755251310133384)) (lf 55530505183301) (lf 6510321753)) (node (node (lf 47832447000599) (lf 3490073) (lf 47832447000599) (lf 47832447000599)) (lf 97318524526761) (lf 113813212455051) (lf 66527500738601))) (node (node (node (lf 40133852209157) (lf 8855513644349823500462) (lf 40133852209157) (lf 40133852209157)) (node (lf 52228882915351) (lf 3440961) (lf 52228882915351) (lf 52228882915351)) (lf 31339638497305) (lf 8265082710607389065360)) (node (node (lf 42334217674757) (lf 1702429936701104186) (lf 42334217674757) (lf 42334217674757)) (node (lf 125905424130181) (lf 3514795) (lf 125905424130181) (lf 125905424130181)) (lf 69823350956091) (lf 53332555767837)) (node (node (lf 1224988445433233416) (lf 3227907) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 96218878664843) (lf 3244417) (lf 96218878664843) (lf 96218878664843)) (lf 1630279) (lf 876645)) (node (node (lf 31337759301653) (lf 3440927) (lf 31337759301653) (lf 31337759301653)) (lf 106114751733905) (lf 59929625468941) (lf 8255266891))))) (node (node (node (node (node (lf 90119) (lf 16040943819) (lf 90119) (lf 90119)) (node (lf 31337759285257) (lf 3195173) (lf 31337759285257) (lf 31337759285257)) (lf 8855234388183685070992) (lf 12249124504285601103884)) (node (node (lf 40134926082057) (lf 7584194665) (lf 40134926082057) (lf 40134926082057)) (node (lf 52231030431767) (lf 3178821) (lf 52231030431767) (lf 52231030431767)) (lf 66524816023577) (lf 5973385285)) (node (node (lf 95118293049483) (lf 140204713140411) (lf 95118293049483) (lf 95118293049483)) (node (lf 1026919682631049348) (lf 3260771) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823350956079) (lf 51132995575837)) (node (node (lf 114908697059469) (lf 3318163) (lf 114908697059469) (lf 114908697059469)) (node (lf 1053944578930204810) (lf 1245208) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 47833655336967) (lf 1925351))) (node (node (node (lf 78582687194285503361908741) (lf 62129722466349) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 119307817394313) (lf 3244331) (lf 119307817394313) (lf 119307817394313)) (lf 7852171285) (lf 61028197556239)) (node (node (lf 110512261243017) (lf 139104933028021) (lf 110512261243017) (lf 110512261243017)) (node (lf 8191210140627843072142) (lf 3260747) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 136901614280857) (lf 7986667543)) (node (node (lf 7527046286980775231620) (lf 8523735103) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127005875314855) (lf 3506539) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372703) (lf 1826911)) (node (node (lf 7674638256168252833928) (lf 3457287) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11611185293) (lf 57730333745223) (lf 134155788124324))) (node (node (node (lf 4764852231) (lf 62129856700463) (lf 4764852231) (lf 4764852231)) (node (lf 87421711769739) (lf 3162419) (lf 87421711769739) (lf 87421711769739)) (lf 7986421815) (lf 122609439662223)) (node (node (lf 5033385995) (lf 140204444672183) (lf 5033385995) (lf 5033385995)) (node (lf 123705863938193) (lf 3195219) (lf 123705863938193) (lf 123705863938193)) (lf 12819325099) (lf 53332287234073)) (node (node (lf 43432789794823) (lf 8523849793) (lf 43432789794823) (lf 43432789794823)) (node (lf 57728185999369) (lf 3228021) (lf 57728185999369) (lf 57728185999369)) (lf 175926223028280) (lf 15101321375)) (node (node (lf 86321931657349) (lf 3326229) (lf 86321931657349) (lf 86321931657349)) (lf 131404458762415) (lf 972888033719779464) (lf 1108016365720617126))) (node (node (node (lf 1122313) (lf 140203907735759) (lf 1122313) (lf 1122313)) (node (lf 1279072873654419468) (lf 3309881) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 9076653869361651826838) (lf 132505178595473)) (node (node (lf 24740957888523) (lf 136905775325369) (lf 24740957888523) (lf 24740957888523)) (node (lf 55528894308389) (lf 3342685) (lf 55528894308389) (lf 55528894308389)) (lf 16980123805) (lf 1810587)) (node (node (lf 113811198697607) (lf 7584096321) (lf 113811198697607) (lf 113811198697607)) (node (lf 25841543503883) (lf 3277179) (lf 25841543503883) (lf 25841543503883)) (lf 46734412128261) (lf 123709890961617)) (node (node (lf 10256777044238889312262) (lf 3277083) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 97318524493969) (lf 13893197963) (lf 66527500509225)))) (node (node (node (node (lf 1138823) (lf 1126030764498567338) (lf 1138823) (lf 1138823)) (node (lf 10330428896601853558792) (lf 3326245) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 483381) (lf 121510062301325)) (node (node (lf 92919001325703) (lf 16175186096) (lf 92919001325703) (lf 92919001325703)) (node (lf 10551960982613777399822) (lf 3211591) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 94300641405253634983526424) (lf 7852499029)) (node (node (lf 95117487743109) (lf 140204578791611) (lf 95117487743109) (lf 95117487743109)) (node (lf 56628003282983) (lf 3424613) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 12839492374438441811996)) (node (node (lf 114909770817679) (lf 3416479) (lf 114909770817679) (lf 114909770817679)) (node (lf 59926403964965) (lf 1409068) (lf 59926403964965) (lf 59926403964965)) (lf 56630151012359) (lf 7047258181))) (node (node (node (lf 13221568645) (lf 68726792233005) (lf 13221568645) (lf 13221568645)) (node (lf 7969822186296669536392) (lf 3375405) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622741) (lf 12322848423038629232654)) (node (node (lf 7379454317793297612932) (lf 138554908639412) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106113677910173) (lf 3391821) (lf 106113677910173) (lf 106113677910173)) (lf 136901614182553) (lf 66526963769431)) (node (node (lf 25839664226315) (lf 140204578889919) (lf 25839664226315) (lf 25839664226315)) (node (lf 1035927981128999046) (lf 3260783) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 140200686117023) (lf 69825498701903)) (node (node (lf 46731190542357) (lf 3522827) (lf 46731190542357) (lf 46731190542357)) (lf 61026049810471) (lf 57729259970569) (lf 7047274567))) (node (node (node (lf 79187223900077411688054791) (lf 69826438291535) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12550660251) (lf 3309875) (lf 12550660251) (lf 12550660251)) (lf 3691307031) (lf 8781650092566125297806)) (node (node (lf 10403029131) (lf 136356019617974) (lf 10403029131) (lf 10403029131)) (node (lf 123708011454617) (lf 3342675) (lf 123708011454617) (lf 123708011454617)) (lf 16845856939) (lf 103972048106303450790821912)) (node (node (lf 96216999387275) (lf 8523751521) (lf 96216999387275) (lf 96216999387275)) (node (lf 10920940896786378440712) (lf 3211639) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 12953526449) (lf 17114587343)) (node (node (lf 98966516703364) (lf 3277079) (lf 98966516703364) (lf 98966516703364)) (lf 131403384971407) (lf 58829174317131) (lf 66527500755017))) (node (node (node (lf 22541666164743) (lf 140203773485231) (lf 22541666164743) (lf 22541666164743)) (node (lf 14832378013) (lf 3211583) (lf 14832378013) (lf 14832378013)) (lf 66524816023607) (lf 132506252353741)) (node (node (lf 24740152582149) (lf 1121531563521802424) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528894275589) (lf 3318163) (lf 55528894275589) (lf 55528894275589)) (lf 16979959965) (lf 2056395)) (node (node (lf 7600842263877932630150) (lf 14167666970339222224960) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 58826892337163) (lf 3416479) (lf 58826892337163) (lf 58826892337163)) (lf 125907840344261) (lf 1013431976714764496)) (node (node (lf 100615582834823) (lf 3391773) (lf 100615582834823) (lf 100615582834823)) (lf 132503030849681) (lf 59928551710789) (lf 7449976939)))) (node (node (node (node (lf 1409359877) (lf 68726792478797) (lf 1409359877) (lf 1409359877)) (node (lf 10330573028832560971784) (lf 3326247) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1532085) (lf 990906280989769868)) (node (node (lf 92918464454789) (lf 2007157) (lf 92918464454789) (lf 92918464454789)) (node (lf 105014166282383) (lf 3375433) (lf 105014166282383) (lf 105014166282383)) (lf 101717107875993) (lf 102762974726248130400518164)) (node (node (lf 95118293049477) (lf 68727329366109) (lf 95118293049477) (lf 95118293049477)) (node (lf 56628003266567) (lf 3408231) (lf 56628003266567) (lf 56628003266567)) (lf 69823216607263) (lf 16980353229)) (node (node (lf 114909770817673) (lf 3482023) (lf 114909770817673) (lf 114909770817673)) (node (lf 11068532857727317475340) (lf 1671244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 127007486189767) (lf 7315693605))) (node (node (node (lf 11074183301) (lf 69826572574827) (lf 11074183301) (lf 11074183301)) (node (lf 17044376608779) (lf 3506477) (lf 17044376608779) (lf 17044376608779)) (lf 2007221) (lf 100949364644899552838074382)) (node (node (lf 1006739467) (lf 69826975031351) (lf 1006739467) (lf 1006739467)) (node (lf 123705863954585) (lf 3539277) (lf 123705863954585) (lf 123705863954585)) (lf 4228341803) (lf 66526426882073)) (node (node (lf 43431850270727) (lf 1148555360443678942) (lf 43431850270727) (lf 43431850270727)) (node (lf 22542605918217) (lf 3408241) (lf 22542605918217) (lf 22542605918217)) (lf 105015642808479) (lf 52232641437727)) (node (node (lf 29139004465157) (lf 3457297) (lf 29139004465157) (lf 29139004465157)) (lf 61027123585063) (lf 12101532526851584983048) (lf 7986798631))) (node (node (node (lf 13355786375) (lf 110621361578709332567834702) (lf 13355786375) (lf 13355786375)) (node (lf 51129237069845) (lf 3506485) (lf 51129237069845) (lf 51129237069845)) (lf 12416639127) (lf 123709085573325)) (node (node (lf 11476787339) (lf 66528306077753) (lf 11476787339) (lf 11476787339)) (node (lf 8265006124671624773776) (lf 3359063) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12550774941) (lf 136903761928345)) (node (node (lf 113809185431687) (lf 8389599329) (lf 113809185431687) (lf 113809185431687)) (node (lf 6789194545579406164104) (lf 3342711) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194036617376) (lf 1843297)) (node (node (lf 47830836387863) (lf 3408153) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651726) (lf 1486246156249423882) (lf 62129454227529))) (node (node (node (lf 22541129293829) (lf 131407143362735) (lf 22541129293829) (lf 22541129293829)) (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 123709085524113)) (node (node (lf 42334217707533) (lf 2056315) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119098552453) (lf 3440993) (lf 95119098552453) (lf 95119098552453)) (lf 1564735) (lf 1810525)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 10994736881380184383498) (lf 3383707) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 112163609419908) (lf 1013431976446263456)) (node (node (lf 100066162565254) (lf 3522845) (lf 100066162565254) (lf 100066162565254)) (lf 106114751766673) (lf 59929625468997) (lf 8255299691)))) (node (node (node (node (lf 4630618117) (lf 62129722662989) (lf 4630618117) (lf 4630618117)) (node (lf 119307817394327) (lf 3506473) (lf 119307817394327) (lf 119307817394327)) (lf 3825639461) (lf 52232104534087)) (node (node (lf 110512261111941) (lf 13724936103172250435636) (lf 110512261111941) (lf 110512261111941)) (node (lf 7010483411371519295630) (lf 3490121) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115288703129) (lf 6376054855)) (node (node (lf 6346382602072256233604) (lf 16980549853) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100617059377319) (lf 3228009) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 123709890863261)) (node (node (lf 7674566190327676371080) (lf 3547567) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879686315) (lf 2031736) (lf 11879686315) (lf 11879686315)) (lf 1646665) (lf 107598678076773038304034852))) (node (node (node (lf 1105927) (lf 62129856897103) (lf 1105927) (lf 1105927)) (node (lf 10404224882845128286218) (lf 3440943) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1499191) (lf 131405666967695)) (node (node (lf 1812062219) (lf 13798732086666477617206) (lf 1812062219) (lf 1812062219)) (node (lf 88521223381137) (lf 3457359) (lf 88521223381137) (lf 88521223381137)) (lf 1564859) (lf 66526426865737)) (node (node (lf 25840603750411) (lf 1148553160883421374) (lf 25840603750411) (lf 25840603750411)) (node (lf 57727112241161) (lf 3506545) (lf 57727112241161) (lf 57727112241161)) (lf 9371810785588751548590) (lf 12913288357932668993566)) (node (node (lf 10182836931263069331460) (lf 3195157) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 11142328850567594852366) (lf 119311039013061) (lf 16040911047))) (node (node (node (lf 11208417415) (lf 132507192090799) (lf 11208417415) (lf 11208417415)) (node (lf 10478164980977407000588) (lf 3506487) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16577454263) (lf 132505178595529)) (node (node (lf 1155085) (lf 8120901689) (lf 1155085) (lf 1155085)) (node (lf 29140078370853) (lf 3342681) (lf 29140078370853) (lf 29140078370853)) (lf 12953493661) (lf 136354006106264)) (node (node (lf 96217938911371) (lf 8389402689) (lf 96217938911371) (lf 96217938911371)) (node (lf 828759099802173576) (lf 3187075) (lf 828759099802173576) (lf 828759099802173576)) (lf 42336097181701) (lf 1585320401457348696)) (node (node (lf 30238650327047) (lf 3522841) (lf 30238650327047) (lf 30238650327047)) (lf 106114751783085) (lf 15772262603) (lf 57731139051561))) (node (node (node (lf 40134925950981) (lf 9372022478413690945710) (lf 40134925950981) (lf 40134925950981)) (node (lf 34636696870927) (lf 3473729) (lf 34636696870927) (lf 34636696870927)) (lf 66524279119913) (lf 8855378520966094717072)) (node (node (lf 42334217805837) (lf 1702428837122228282) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565637) (lf 3539297) (lf 125905692565637) (lf 125905692565637)) (lf 35738356211759) (lf 68725987057741)) (node (node (lf 1224988445433233416) (lf 3252619) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 129204361732267) (lf 3277185) (lf 129204361732267) (lf 129204361732267)) (lf 47834058006599) (lf 876647)) (node (node (lf 48929945346069) (lf 3473695) (lf 48929945346069) (lf 48929945346069)) (lf 132504104607913) (lf 12249124504285601153092) (lf 8255266859))))) (node (node (node (node (node (lf 141837671120900) (lf 16846250187) (lf 141837671120900) (lf 141837671120900)) (node (lf 48929945329673) (lf 3227941) (lf 48929945329673) (lf 48929945329673)) (lf 8855301943827497320592) (lf 114912724082829)) (node (node (lf 84122371432583) (lf 1657386792662171752) (lf 84122371432583) (lf 84122371432583)) (node (lf 10551816850382935736334) (lf 3260741) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 66524279021593) (lf 7852466261)) (node (node (lf 112710479093899) (lf 16980599019) (lf 112710479093899) (lf 112710479093899)) (node (lf 1368103) (lf 3309923) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 68725718556701)) (node (node (lf 97316511015049) (lf 3326211) (lf 97316511015049) (lf 97316511015049)) (node (lf 1053944579064422538) (lf 1277980) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 56629748359175) (lf 15705358564))) (node (node (node (lf 9463472261) (lf 68726792429645) (lf 9463472261) (lf 9463472261)) (node (lf 6789122479188201341064) (lf 3260715) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363716797751741415444) (lf 61029271330887)) (node (node (lf 6198790635083801870468) (lf 136905641205941) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8191210140077751713934) (lf 3293515) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115288604825) (lf 103367511432038939215052822)) (node (node (lf 7527046286980976582788) (lf 8523604031) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 127004935774343) (lf 3178861) (lf 127004935774343) (lf 127004935774343)) (lf 140200686117047) (lf 53332690001999)) (node (node (lf 1220629) (lf 3490055) (lf 1220629) (lf 1220629)) (lf 792728653582860428) (lf 48933166964745) (lf 1892455))) (node (node (node (lf 2617434119) (lf 69826438324303) (lf 2617434119) (lf 2617434119)) (node (lf 102815008792731) (lf 3195187) (lf 102815008792731) (lf 102815008792731)) (lf 4228309031) (lf 131405532684431)) (node (node (lf 5033517067) (lf 136905775440055) (lf 5033517067) (lf 5033517067)) (node (lf 123708011454621) (lf 3227987) (lf 123708011454621) (lf 123708011454621)) (lf 12819325083) (lf 66526963769369)) (node (node (lf 43433863536647) (lf 8523817073) (lf 43433863536647) (lf 43433863536647)) (node (lf 10920724715757726105608) (lf 3277173) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12953575601) (lf 140202833862863)) (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (lf 131403519221903) (lf 972891882211819656) (lf 66528037642343))) (node (node (node (lf 13745036271623) (lf 140203907735727) (lf 13745036271623) (lf 13745036271623)) (node (lf 10537361549) (lf 3359035) (lf 10537361549) (lf 10537361549)) (lf 1515577) (lf 123709085556937)) (node (node (lf 42333143932939) (lf 136905641107641) (lf 42333143932939) (lf 42333143932939)) (node (lf 55528088969221) (lf 3211615) (lf 55528088969221) (lf 55528088969221)) (lf 12148121757) (lf 1827019)) (node (node (lf 113811198828687) (lf 14167666970339759226976) (lf 113811198828687) (lf 113811198828687)) (node (lf 58827026571307) (lf 3309947) (lf 58827026571307) (lf 58827026571307)) (lf 55530505150469) (lf 123709890961569)) (node (node (lf 10256777044239291965446) (lf 3293467) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 132503030849705) (lf 1053955576194228362) (lf 108807751488355205487820840)))) (node (node (node (node (lf 9262121092) (lf 68727060930667) (lf 9262121092) (lf 9262121092)) (node (lf 10330573011789929414664) (lf 3211559) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 483383) (lf 990906280989769924)) (node (node (lf 110511187370119) (lf 132507124760752) (lf 110511187370119) (lf 110511187370119)) (node (lf 10551960982613777367054) (lf 3260743) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115288719529) (lf 6241820693)) (node (node (lf 112709673787525) (lf 17114816699) (lf 112709673787525) (lf 112709673787525)) (node (lf 30239321546759) (lf 3457381) (lf 30239321546759) (lf 30239321546759)) (lf 34638307647519) (lf 15101305037)) (node (node (lf 114910844559503) (lf 3424517) (lf 114910844559503) (lf 114910844559503)) (node (lf 59926403964941) (lf 1425454) (lf 59926403964941) (lf 59926403964941)) (lf 12027736550504854519879) (lf 7047258149))) (node (node (node (lf 10000375941) (lf 110016824881924623630630988) (lf 10000375941) (lf 10000375941)) (node (lf 7969822190145161576584) (lf 3391789) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443187381) (lf 12322920480632667160590)) (node (node (lf 7379454317793767399558) (lf 2023543) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 123705863954589) (lf 3440973) (lf 123705863954589) (lf 123705863954589)) (lf 7084382990303170461848) (lf 53332287348761)) (node (node (lf 43431850270731) (lf 140204310388959) (lf 43431850270731) (lf 43431850270731)) (node (lf 1035927981531652230) (lf 3285391) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 105015911243935) (lf 53332689936415)) (node (node (lf 29138736029701) (lf 3375377) (lf 29138736029701) (lf 29138736029701)) (lf 34637770743823) (lf 57730333745161) (lf 7047274535))) (node (node (node (lf 9597689991) (lf 69826438291503) (lf 9597689991) (lf 9597689991)) (node (lf 837756402579759242) (lf 3326259) (lf 837756402579759242) (lf 837756402579759242)) (lf 93696104730989123407757334) (lf 8781650092566125265038)) (node (node (lf 11476770955) (lf 139654554501302) (lf 11476770955) (lf 11476770955)) (node (lf 123708011454609) (lf 3391829) (lf 123708011454609) (lf 123708011454609)) (lf 12953542829) (lf 136904298930377)) (node (node (lf 113809185431691) (lf 8523751489) (lf 113809185431691) (lf 113809185431691)) (node (lf 10920940896786378424328) (lf 3252619) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 12953526433) (lf 14966972575)) (node (node (lf 1237015) (lf 3293463) (lf 1237015) (lf 1237015)) (lf 131404458746023) (lf 43435877294091) (lf 66527500754985))) (node (node (node (lf 40133852209159) (lf 131407411798191) (lf 40133852209159) (lf 40133852209159)) (node (lf 10537312397) (lf 3244351) (lf 10537312397) (lf 10537312397)) (lf 31339772715033) (lf 123709085556881)) (node (node (lf 42332338626565) (lf 1121531563521802424) (lf 42332338626565) (lf 42332338626565)) (node (lf 10773348927599102173188) (lf 3342687) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 864793395117523100) (lf 1663131)) (node (node (lf 7600842271574581174410) (lf 14167666968140198969408) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 32438747488267) (lf 3473789) (lf 32438747488267) (lf 32438747488267)) (lf 112713432342661) (lf 8302034753247350751392)) (node (node (lf 100615985488007) (lf 3440925) (lf 100615985488007) (lf 100615985488007)) (lf 106114751766697) (lf 59929625469003) (lf 8255283307)))) (node (node (node (node (lf 2483101701) (lf 68726792478765) (lf 2483101701) (lf 2483101701)) (node (lf 101715094462613) (lf 3408169) (lf 101715094462613) (lf 101715094462613)) (lf 1532087) (lf 990904631520952460)) (node (node (lf 110510650499205) (lf 64328208916533) (lf 110510650499205) (lf 110510650499205)) (node (lf 105014031999119) (lf 3408201) (lf 105014031999119) (lf 105014031999119)) (lf 136901614297257) (lf 6376071255)) (node (node (lf 112710479093893) (lf 14020088513050675347548) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628540137479) (lf 3424615) (lf 56628540137479) (lf 56628540137479)) (lf 96114251527134608856891438) (lf 14832738461)) (node (node (lf 114910844559497) (lf 3490053) (lf 114910844559497) (lf 114910844559497)) (node (lf 1351139264859291660) (lf 1687630) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 113812943986823) (lf 7852564549))) (node (node (node (lf 13221666949) (lf 62129856929871) (lf 13221666949) (lf 13221666949)) (node (lf 32437673631771) (lf 3522861) (lf 32437673631771) (lf 32437673631771)) (lf 12148056213) (lf 131405666967755)) (node (node (lf 1812045835) (lf 65427854778423) (lf 1812045835) (lf 1812045835)) (node (lf 106113677910161) (lf 3359055) (lf 106113677910161) (lf 106113677910161)) (lf 4228341787) (lf 53332287332425)) (node (node (lf 25840603766799) (lf 1148555360443678910) (lf 25840603766799) (lf 25840603766799)) (node (lf 57727112241189) (lf 3441009) (lf 57727112241189) (lf 57727112241189)) (lf 140200551833775) (lf 69825364418591)) (node (node (lf 46731190509573) (lf 3490065) (lf 46731190509573) (lf 46731190509573)) (lf 11142112669538808283150) (lf 12101532535098123534344) (lf 6912794663))) (node (node (node (lf 10134610055) (lf 110621361574202983892762670) (lf 10134610055) (lf 10134610055)) (node (lf 51129237069837) (lf 3359031) (lf 51129237069837) (lf 51129237069837)) (lf 16577405111) (lf 132505178595533)) (node (node (lf 13624270987) (lf 66528305946681) (lf 13624270987) (lf 13624270987)) (node (lf 8265006124671624741008) (lf 3408215) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16980074669) (lf 136354476007624)) (node (node (lf 96217938927759) (lf 8389599297) (lf 96217938927759) (lf 96217938927759)) (node (lf 828759099802173604) (lf 3424633) (lf 828759099802173604) (lf 828759099802173604)) (lf 1613893) (lf 6510338141)) (node (node (lf 30238247673863) (lf 3424537) (lf 30238247673863) (lf 30238247673863)) (lf 8781505959783715618958) (lf 1486246156383641610) (lf 62129454227497))) (node (node (node (lf 40133315338245) (lf 140203773255855) (lf 40133315338245) (lf 40133315338245)) (node (lf 17044242358287) (lf 3375425) (lf 17044242358287) (lf 17044242358287)) (lf 35737953542169) (lf 132505178546321)) (node (node (lf 24740957888517) (lf 69827243630651) (lf 24740957888517) (lf 24740957888517)) (node (lf 125905692598437) (lf 3473761) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 53332555767885)) (node (node (lf 9346855575561) (lf 3195139) (lf 9346855575561) (lf 9346855575561)) (node (lf 10994736881380318601226) (lf 3178881) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 125357748953220) (lf 1013430876934635680)) (node (node (lf 1253401) (lf 3359007) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 51132458639373) (lf 7449960523)))) (node (node (node (node (lf 2483200005) (lf 62129722662957) (lf 2483200005) (lf 2483200005)) (node (lf 101715094462601) (lf 3522857) (lf 101715094462601) (lf 101715094462601)) (lf 3825639445) (lf 61028197556295)) (node (node (lf 92919001391241) (lf 13724918087123332661300) (lf 92919001391241) (lf 92919001391241)) (node (lf 8191075032088930599054) (lf 3539273) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136902151184565) (lf 7986733143)) (node (node (lf 7526974222789667537028) (lf 139105000128732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218610196615) (lf 3260777) (lf 96218610196615) (lf 96218610196615)) (lf 106115691405471) (lf 139103322218653)) (node (node (lf 7674638247921714299016) (lf 3358983) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11611234469) (lf 2064508) (lf 11611234469) (lf 11611234469)) (lf 48933166964805) (lf 16443547845))) (node (node (node (lf 1543577607) (lf 62129856897071) (lf 1543577607) (lf 1543577607)) (node (lf 1270031589472165898) (lf 3457327) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 4228325431) (lf 131405532717255)) (node (node (lf 2885804043) (lf 13798705064517816729654) (lf 2885804043) (lf 2885804043)) (node (lf 106113677893785) (lf 3490127) (lf 106113677893785) (lf 106113677893785)) (lf 1532075) (lf 48933972287513)) (node (node (lf 43432789794827) (lf 8523849849) (lf 43432789794827) (lf 43432789794827)) (node (lf 31338833158153) (lf 3539313) (lf 31338833158153) (lf 31338833158153)) (lf 9371806279240076607646) (lf 12913288357382309134366)) (node (node (lf 10182981046451145187332) (lf 3227925) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 11142328850567594819598) (lf 119311039013001) (lf 16040911015))) (node (node (node (lf 13355901063) (lf 140203907735783) (lf 13355901063) (lf 13355901063)) (node (lf 1279072873654468628) (lf 3178809) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 12282290327) (lf 114912858284177)) (node (node (lf 15944059559947) (lf 113643491687329514818043960) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741763391493) (lf 3244381) (lf 24741763391493) (lf 24741763391493)) (lf 16980123829) (lf 1827037)) (node (node (lf 113810124955787) (lf 8121098337) (lf 113810124955787) (lf 113810124955787)) (node (lf 828759099802157192) (lf 3195259) (lf 828759099802157192) (lf 828759099802157192)) (lf 55531042054213) (lf 123710025212121)) (node (node (lf 47830836371463) (lf 3162395) (lf 47830836371463) (lf 47830836371463)) (lf 97318524526737) (lf 13758980235) (lf 66528037642313))) (node (node (node (lf 22541666230281) (lf 1974385) (lf 22541666230281) (lf 22541666230281)) (node (lf 52228882915343) (lf 3506497) (lf 52228882915343) (lf 52228882915343)) (lf 66524279119897) (lf 8855446076609906933904)) (node (node (lf 86321394720907) (lf 1702429936633856058) (lf 86321394720907) (lf 86321394720907)) (node (lf 125906229436549) (lf 3162467) (lf 125906229436549) (lf 125906229436549)) (lf 35738356211743) (lf 53332555702301)) (node (node (lf 149534722342924) (lf 3260675) (lf 149534722342924) (lf 149534722342924)) (node (lf 102815948431499) (lf 3309953) (lf 102815948431499) (lf 102815948431499)) (lf 56630151028807) (lf 194620672491620)) (node (node (lf 31337759301641) (lf 3490079) (lf 31337759301641) (lf 31337759301641)) (lf 132503030800529) (lf 12249052438445024641036) (lf 7181262891))))))
set_option maxRecDepth 524288 in
private def p700083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x335a11fc40d096e3354033800712f625f44f1823e9977094c5c38c6b17120aa45cc8951174225945cd8199016e08cc00d8129197608f44f1897d12f6001c01e8133026a2e3c5cb853b10ce1d4c153893d19bf118c0f94cd599be2e1c5c48cd50302335c4da8467132a2bdc3ae87251822231429c88eb123224e266fc68f038630d411f4cbb803602dc1298b99033225945cd8b87171231ac1548b85081a12dc66a81771976151453d8991047e275c4f1821312fa010c66ec97b000d32ee5cc895d173e33745ca80f5197533765cc89651736258c5ce8b8509022e2c2338951174225745cf8c11118a14e466e83e711d62e3c48c813b126e21945cb4cdd9732258c5ce8951174223144b28b9b08ce224c47886690db1335635d86c50412081c0e18b93137625d44b9800719aa335a66dcb8f19b3219c4464cd78302314e629854499ab04cc09a8b8f172e21a4669c65d1115334629085270831333e2dc85b30f5a164a655c6bb081a32aa666c1d11967001c1208cb312f5332e42d88610f0d33264498b9a998f10f4662c4d109ba10624f4c98913d132f60e9828f087e084a65dc4ed171931b65a78ac69893070c20f8212986f219c5ff83d297cf0e7c1ab4677986e06fa0ccc253170e2e646358b8305862e444ae8b9f057a2e146088965173625445d08cbd09d60aac5c480b7003606643478c6d0eae1a0c0ea8af9000e2f9c33886650cee2e545cb8b930bee17c42be814500de2fb631685b317d72adc5ba8a9497cf2fac5c5848100da084c4eb899114f62f9a57cc68f12e631244bd419992ba2e7c4b28b9b12a22e8465e8963173a2fb45ec819503320634332867715e22bd457c8b97172626844c889990e5e27dc4eb8a7f198a150c13c850304262e3c0428cbb063a2e2a662c54508ce07ec240828f171605245c7831d06b92fb665e88c517d62e2c2408bed0eba1c943978b9710ca24d449e891908a223aa5f6caf9133229fc5f64cc3972a2e5c660c5d90c2932fe4628c00997b1aa43638b9d118a23c447484511146246463b893698db1a3c6364cbb97fe219c1eb4cb990ce2e3a63bc85f18ed32de6478241196b2b1c659cb4f13c532c62408caf97d62e2a656cb5d16b532ae0e189bb12ea2b0c6474ca98cee2e4a653ca45082132965c98c858cee224a636cac3158e31264ba897d1376278c62481c298d7094c5c38233034e03741398c8518da13845c680f518d5328e64d81c29943270464fcbc3000d27fe4cc89fe993b13fc0ee828e99371a0c4dd8b5d1585326611484550461325e5ae8a44992b218c42e878699272d744ef40a5814a2e2a648cb6115cd323e35786bb0d0532360e7821299172bdc644cb3b1369314e62989b4990f26745404c8584a62e1c5cc8b8318da139426884dd173e10644ac895512862e6c5ce8ba10802124c2938554990701b4185821319030d3463fc9d914372cec50d4c7d906624ea63dc8f1173931e64ba8ac30d0531b60d380dd04a62e1c119827318872e646368c4298ef21643c34c638e4a318c5cd4c7595e231ce5ba8a3898e302540074c6f973e31b64ae8b9098d71c5c5ca4c6984821044633c9e3169e2922632c1bd186f30dc4dd4b3996762ce2631c7310e5e2e845cb8865127531865cb88651735317e27384d50831317615082a302a207ca62dc22b046201440fa4c3f987e2e7a62cca7f18af2bec57c4c559672314e59d8a7c98a329ec627cb5913ad287e4ce8a1e96e72dd45b94c4d83661a0a5b5cb6d16d5312e0de8c49881a090204bc0971725311e49c8ba0988b14940f586df0541310e38c8b9e9883024c0074c3f92ba2e6261ec71304e530ee22884189873027c5c54c3792ea277c1204c3593be2d744dd4c3388ae114449c4c31882a105c2574c2f92b630b63888b9e98571d14614c7110ee5309e3728772984b1d1c43b815b0cc6193a611c2cb045d30860fc81fd0b712ffe2988bfe9827240c6094c1f8cea1c7c1628bb0983b19d436785c698371d1c60cc8771275305e298890512713056451887318271d0c49d4c1189d6136420c4c0f839e069c0fc8c0d844e2e12605cc0b114630244748bb70ec6130c49c4c0b90e624f449b8763123223a2604c8a311d5301e4368901126d30163b089031271300e5db8499171602145c24c01926a24f44828bff8a6e10625fec4f90a892fee0d481ad17892fe62ae8559178b001c5e2868297ef1d0c3b94bf582a605340074bf386de04f41de4bf180fe2e2c5f7c3f311252fb65f38ba10a0e15125f3c5450a062e3c1f68be697d70ffc4494be991c60d7a439c86d10e61e1a5f3c86711212f964f88a33967628ca5f1c59b0e821c443b64be18a562e3a5efc75d0c0a2bcc5eecb6d15592f6e0ad819e97b319943ae872f172d2f5e4478b9a97ab0d841cb4bd38e5e1d725e8cb070efd2f3e1b183bc979b1d1c3b64bcb8f221e641cd4bc9800e26144c14bc786c60e425dacbb5000e2f165648bc3965e25fa5e0c9351741126e247849b08312efe5798bbd96da27b25ddc86717412ee647988f1114a231c20c4bb78946125c20c4bb58df61a0a15cc2b917052ece36786d317262e14042821497631b3c3bb4baf82020dec1d34bad88c623325d5c485174e02945c2432197160c845c74ba98bb6003a5d3c46709060d6e1ad8b8a974b186431c8616974716e42d880410b25) (q (ReplayFast.packedGroup 6 0x33e65788cf196ea2ada677c671112533b65ba8a7699d313e4674868299d71a840f24ce98e56077c1454ce18b0215f45fc4cd58456316c23188f093b72e1461e8b8317322e444ae8951173e2e8415886e50e2a276c5ca80fd171a13a4655c4d7083131c617a835e8333066404381a486fb0df45c74c6b96ba2bfa325c64b172d310e25d89f916da29a2620c087188130f66218b86981705440074c01811231c24edc1eb0a721d441504253927224ec3dd8bac833306840d2814b188105de0d380dd0466094c5c3819902ee0b1c61e45d98bb22e5a448cc5f171905de4488253170e066406e81a704662e4461e82af171232ac635826d13b62e744ab894b12c22e7c5d08b9b09da13ac0bb8b8d01ea2e543368c010a062e3c433888a980319b430c8b911742151453e8995136a33ac0c049db84a62e1c06e81a7046606645c88c3d04da22441578b89195631ac6058b9f09da30442758b8d01ea2e546008b9b129e2e844628cd513b613d413c850304fa2e3c0c089b31322275c10986a911d2246460a49db8a8a335c53f89db19dd335603f808117162e4c24b8cf098032e243368c011742141c2a28a77134227dc66a8ce119ad335609b8139171e2e5c434888a980330042818b8f10ce33a2605c199172231ac6558253170e03740d38233187a0abc5c4889104da25145d0895b173605dc60584f50a062e3c4338cd5171a03d45ca8ce98cda222a66acc5f118a3352605cb91181619cc6744c0b9722151453b89a113ee302c670c08103f22e4c14786cf19c1302e66b8b90979b130c25e893682ef04e40bb827d172e15143308a7f13b62f32448c0b704a632ac5c8846b08ee31a425c8481171612145ce82050a862e1c0cc80dd034e08cc61e8c6b1122302c5cf84ed171a03d45ca8ced19f22e6a676cb87090a2e741028543055e2e244a78ba1030226bc4d089f7147233b2605cb91090a2e742408b8b1122150c4a2895b17422e6c6058b8d01ea2e5467cc66d112633e41f38b8e99f3222c4198cf783020ef465bcc73135d302e2428cb7173922461578b89026e04e45c78b9711222e7c2768c1109d62e3407a8b950caa302c5d0894f17360f9c4494c0b918a302a448c94512b62e845cd887707ce19844484cf591162e6a679cac90d0532ce0338cb299e31b3c4784cef827205dc5cb8655179933b65c38c11118a10f4275847703f612046348b8b0972302c5c78137077a0a3c4198725120624d2605cbff181533ae0408b930ada240c455891e980319b44628ce518021d0c3b686cf19d32e4c673c08119ad300609b8139171e2e5c4338747180133962338c0918ee222a671c85f0f0d276e57d89da996f317c4628cb6979b09dc09c8bcd04253386392876c979b2e5c3548bcc93cf2bb44f34cd590ce1d0c49e4cd381020602663c139030132de233848117160fcc478876b112532d63398b92995706641298b870466069c06e8b85058230f2635c19904a62e1c11981a701ba2e0c1628c3c98cb12f420c4c3b885212f461d41bf96ea27da0ccc253170e06fc2728198989726844d74af9848232d4341423f88ca08f65c5831d171d06666258253170e06640df8c6b057e2e145cc8b9f12b22e6c11f823d055a2e2405b801b195631a420f8c65030226cc4da8991132a275c57b821303a209ec0038af90eb931960988277000e084c57c89d716b23192655ccc7170d31964d98af5030209fc3ae4c4b84a62e1c0cc81bf18d60afc5c28b99173e25645cd823f047a02dc65b452b826e04e45c78b9707d6219c32e8890847f01fc0408b8b17260ff44498669172a03d4295423d973e08f400d825317322e1c63581bf057e2e141568b89195612dc25c840d033202dc11f4677906621943188b968a5713845c6423f92862e844ac8b9b030226bc4d989b5134226444ca89f714722a6457b823f000e25cc4bb8af912ea25e43ae89bb151a1cbc39581c3172e1a4c4328ccf19a62e4a11fc943174225545ce895917362e1c0e8828f0e4a1cbc5cb8865047e2e3c6478b8b07fa223211fc52b127a2314662423d8036094c5cc8b8718d606fc15f8b85055a2e24655840d12b22e6c0cc80b7026204dc09c817704fe001c5c78b9712e625dc57c83eb12ea25e43ae89bb151a2bd40e189910d021a4c54c8ccf1726197444941bf833205d46358b9904a602dc00d81a7172225944ae896312a22e6c5cf8b9d174208f413a82d703ee08fc0038131037e32fc0c089b5132a2bdc6258c65083e335c140875d0d1e19da625c1a7173a09d465f81f7170e10340de89bb137a25d44bc8ac314c2312a65fc03d00ca01a40358b8b172612b436a88f1045a118c0fa4c4b896e12e4207840d026207dc5ce818119ae26bc4da848d1342265451c8af718961c943978b9710ca323c5c78cbb982213ac65f4c8f86160eda625cc4b0d1e1d720dfc1f7047e001c4b187590d1206fc4dd89bd12ea25e44ef8ac314c2312c1204c4d91da246449b4c4b8262103420784b70d06077c14789f7134226bc53b81810a8a01a4246423f92e625ec4ba897d1376278c625423d83322e644b28b9b12ba2e7c4b18b9d12a22e841298b8718d602dc00d8b8905522e1465d823f047a278c4be897b158e001c0338181136626444eb8c8f19aa150c109844903b231346344cd5847e08f44f1897d12f6001c0338cd5083e) (ReplayFast.packedGroup 6 0x349a445ca4b082117862f080df01c234b22f0c481171612145ce846701ba17840788b8d07e622343fa895119722e84029885f10b2342c1ab47f587e6325a2f0cb870bc234ac5c645e189022e2c104846b172a107c0bb801b01ba25744a88543174221945cb80651742195c5c7813b030226bc4d08a67147221744ba89bb03861a4c2f0800712f625fc4be898116c6292c3fa45e180ca00f469a8b930cd2027430c86151116003c2b685e119c521765228b5b0feb10441b184bb077a1fd447c465787ce336221fcb951722224c5c48d2700ca2e5406e8657171a10fc42e8b8a887f107c0bb801b08d232ac00280df016a06f40c089bb135e25d44d089c7148a27dc21f828d050e1cac0f24cab88d22e5420f8177003625442a18ba110ca2e5c09c872f19dd26fe5a789be975330f40c0465780ca107c0bb801b01ba03c407081bd137625d44b98a45000e10fc01e8131030226bc4d089f7051a1cbc32b8b9691272e145c881a701ba224c0468099001e32ac5c380f1171a349c42ecb85011a0264007846710ba258c5ce46578cae2ea242ec3f3111a217465cc3f312ba25445cf8ba110be21643c38c0909ae33a242ec3f306f621744318d1691272e145c8801b034e03746988b8d1a262e1c12c80df1126349a5d4c6190c2a00b45d448939716019420f889307c22e3c66d89510a862e844328b97027606044d789b3136a26844c8899514722a6457b875d0e4e33ec3498cb90cd22e4c68085b30676189c1df4cb9883e222c30c883310b2217c1df8787067615b46808b9290cb219465c4cdb9716120c5ce8469083e119c3548689038226ec4ba8a45082212cc4ae8951173e34645d04cb98cae222a449cb8b00ca107c4a885431742224c334865717262e5c67e8cb90eba2bdc4ca89b519b6060265cc41f0e4e33ec3498cdb030226bc4d989a1132228e454c85b90b660cec313888d077e32e266dc13b19b534d609a8581030216cc699cd0d136533f667e8b92911f195c4474d31970a069c06e80f11a262e1a62fc93d174113b61f9835d06be0bcc17b8c5f08c223ac27688ac9a5b34b45c64d2f808603d45c680f3173234b45c84bc397861042696cb871a572574694c4ed173d32ae1548caa9a3323c447988c5114a1062689c2a91a252f6e1f28bda98df2e342768b869817052c6054a01933a28024c3c0071312261a021cb831722010c63789db17323464693c9651735349600385811a4716cc2db878d0ad534860f9829c90e321c45d0497992f22a3229ac5350831347e208877f149634765978b049a3312045c58485173a0ffc2338b991a322232676cced1471346e4ca8a9a965b26045964bc3800e2f0c52543d587aa2e3a68bc78705ee0e9a674c8c3118a0cbc20c82f306ad338667085b69957091413940439722010c4b28b9898e3297c246409f813e0f946884937926e2e825e6c8e1123d2c1e4c18aed160d010e5cd8c6f1706276c5cc8b9100862e543388caf01ba19c430a84671722120c5ce888b100a254468b8ba095872f345d042998c6233c453b404397362e0c2338b9902ee006c14c8b891586096407380fd171a0fe46388043171632161ae888d06be1efc17b878710b233a2021cb83173603f45c683f901ce096420f8177003611a46428b93111a010c4494c7187f22e1420f80a1013e2e4c5c5888d112611a4021c665172e1cbc5dd8c710086001c4fb8973134225d457889bb17b21a240e04bbb8a0e140c5dd4ac385322e245c2841f08ce2e6400d81a701ba2e1c0de82bd04e626ec60884ed12ea10f45c68973148a2b0c0748007087e32ac113846308b61bac378893919d325445d04cab81d22e140bb801b01ba0194050809f18822e4c5c580d319562e3c1f681a10cca31c45cb868f0be21cbc0a2858119d218b468ac9fd157b2cec55e4cab8822050c1b18c8f147228fc4d08995152a27f4143804319d201243ac86930b6531c63328b970e5e051414689f713422bc467e8bd885332e145cc81a701ba34545c380fd171a0fe45c282b108ce069c68d8227033607a40a582970532003c6558c71171532ae2418b9d12a22e8448184e91955346e1fc888d170a119c04f8b8b09062e7468cc9511742216468bc85f0f0e228c48f892b11d534561588d13849209ca637cc6f17313446158815703350666158819899d333a42084d0f95ea34365ac8a98887f10fc27c8410863b0f6c1eb83d5063a0de420c4d0b85ee1e1a5ddcbbb171d342632b8b968e331c645c34d058dc624ea680c5b90b6e1a4c2c08d06992f218c42e878705ee34041ab4c3f891a104464b8a5e93b7276c5c88d0501e62e5438a8c3e9a0f32840e04d05970e1c6461f4cef8302010c61ec1bf135d276e2338b91170630f44ed81f7090a12045ce8b8b173225944ae8b9b173e33bc5ca8d0501fa2e3267fc157063a0c7c67f4cab927223146554d0587e2321436c891d11e5340e2088989149d33fe0f982a693b730f45c889db19fd34061e583a680870a2c1468043000e25cc4bb897512f226ec4e481c10d02079260cc72f17422e3c60c8b9699df0ffc6774cff97122e0c37a841f173205dc00d896512ba25442a18b9b173e2e8436f86e30e2a2e5407e8b8d07f213a46428b9319fa224c5ec866515e22e5c4d0872f13ee0a340a48b8f10ce2ffc49d4cfd8d121aac67dcc9b0381))) (q (ReplayFast.packedGroup 6 0x2e4415d867292fb0aec29483eb12da19ce3a286dd0ce61dca4b6c2bb0aaa10a44ca874518fa10623afc749170a2e245c882bb172a1d545cd86f50ebe1d944b689db11a230ac61386cf132a2e7c3898b93170e02045d68b8d105a25ec5c78529185925ee0798183135e26c44d0898d14ae27b45178aad04c209940d481ab035a0e6c1cb86050f360d941b1824313be278c4ba897d14062ddc4bd8a49158e25bc00384110d0622d428882ef03ae0c2c237844e975b133c26d841893b71d7c5c482bb18dd25b63af8b8917220aec5ca8b9b12da2e743888b9f127e2e8429686e30dca24ec49c82a110be2eb24b6cb9b17220fdc5c680f507fa2e2c03f83eb171e1d9437a8b8905761d544688c2b173e1c4c4168b87030626bc4d889a1131a295c4f68a2f04c209941cb80c30972090c0d481ab035a277c4f1897512fa2ddc4bd8a49158e25bc00384110d060c2c23781d7116a14442274749970a2e245c882bb172a1d545cd8bcd0eea1dc433986610dea2e4c5cb80810e92276c1f583fd07ee22245c78b8b171a04ec07a817d135e26c44d989a1131a264451c8aad14322a644b68c851742249c4918733077a0efc1b2836706160c345fc8605105a20ac4b88c6b8efe31ac5bb4c858a5a34124b6c6c9090e1f942db834f0b7215fc30e86270f36180c4168819071a1dfc1de8aff124e25d45bb896c93b72e2415d8bcd0ee2276c637cc6f1739276e4ca89db0832147c63ec4c1185b0a84151805703e51d265cd8b8917220aec5e687750ee22e5463e8b9d0e92149428f841913b7127c4ed474997362e245c882bb179a1dc46168bcd172a2e2415d87750ee231f45ce8c8517422e143398b93010219845cb86f50e261b945c382a1054603cc02b8749132a07ca642c2bb1a0a22244ca8555093e106426184c112720a84151805719bd31f65c28673172602043308b970dea1b2463e83eb07fa0fdc5c78b8b171a04ec24387e501ea05f44d889b3131a26445568a1915320d342db85b9061615f43888b9f105a17843014c7d857631be63788d118fa149428f852d08322e8426f893f173d31f62aa84290962115437282a098df23445d48b9f127e2e8429685550936123c261893b1272217c4664bcd8e8a2e225d4c4df09a6106424d829096b72c143bf49958a4a124c2aa48f187d60fdc5c78b8d0276214c07a882d02fa26bc4d889a1131a2adc51786330c6216042be85cf0d062b244c0839b12fe0b7c003485d96061dfa3a4c3eb07ee060c5c78b8d135e26c409d8853105a217224ec749172d089e11382bb094e0ff42aa85250a3e14b420c8ba109be10d45cf893f173a1b4c479422785762e545c18b8b044e2e7c3a2849d0ee21dcc36986d10cc22e745c9893f0fca020c5d0852d11e21bc449d893910be222446684910aa923c63698b9d127e2e842968b970da22e4c354874505762e0c4ca82a303d207ac5ad82230252243c2aa8419198a136c1f58b87171a05b40798709105a02cc0be89b1136626344c88aad15323384302449d8e8a089c5cf82bb0dc61b944ca81eb16b61b4c2558775093a1064478851f0aaa2224479893b115a1e044674b5b973a24fc5d0852d04a512761138b9f132a10cc24e81e905761dd411886730cc202ac0058b5b054615541f5816c96b714b45d0893f13ef2e744edc43511e5271e2be8632932b0aec15085250a3e14b420c8ba1093a24fc5ce86d3045610ec4794865893a1062123c51f048e0a8242ec9a1131a2adc55686330c6218142c0857d0bc3173c5fc42918a4a1552113c2bb0e22089c3a28772844f089c24e849109a61062113c6610576134c1488761044e07ac26f8418844f134c2f0822708661064292855505420a941f5824904960734004816c8bc3134c26f84190a4a155415082a507d6092c027816c85230aec38887450ee1023e0d081a502963002021c08f0136003a00dcb991722010c6978b950522081400d85e089db26144e1401b97222e6400d8d26887f164c0038a8d16c225da00dcb91052212045c5843f0086119c5cc801b01e22e341f98c8480372e441488485173a12045c58205041211ac21f8d2f172a2e64021841f08ce05dc00d8b8709da2e34070895d12a2150c5cf8ba10cae21945c78b97027606044d989b51322265454c8af713b619a45c9885d0eba1a3c0e189bb138225d44c08973150e349242ec13b030226bc4d08a6714722e845cf8b870e4a271c42e841112ea292c4dd8981038625fc3498d35000d276e2428b9d19ca231460849c786c612ec60883bd11ea14e463e429197322e441488d268527194c6604291970a10fc6978b9517322e44021817513b6107c2338177034e0a445c4895d12c625442a18b9f173a2e844328b9702721cbc14689f7134226bc5788181197e0a4c637825104b20b543ae86a904610a4e00d80f101c232840de4291970a119c0d380dd1a262e1c0788259171a25744b18951173e2e745d08865172e224c4e3829105261b5457b888d172626541f989b51716293e0418180938f217c42c87871146240c48f429385221aa43ae872512062f3449a4291846208b41488293120624ea449c13b171e0f8466c45e197121784693488f949e1a0c4c48acc8bc312045c581fb02ee17842a18ba9050d178609b8139171e2e5c1f38869111d10fe5c88b9913b6010c697843f0bc2) (q (ReplayFast.packedGroup 6 0x15e20e6c2510399072e0fb81ca8aef16742bb43a387462e32270cb91171a13845c344e7970e139c5c64c2b970e34a45c644e3973e2e442718b8c873b0e745c64115971a04545c3411182222e1a089cb951706044c5c643f1971a2e2c1f88b8287b72e3c5c683db17150fde5c68b9107ee2e6a1facb9117060fd45c643dd971a2e441ee8b8e82332e3408c8b94821b2e0c0868b8c87bf2e345c183df171d05ce1d4861b04ea05ca0b8c3a904ea186c0ba8170880f0ea443f854102ea0e2420344038752150419881750712100a0d0c1a11705067e0cf8b82834b06945c14117972a045c5c34659972a2e0c32c8b968cab2e545cc8655172d04265ca81091719040e5ca81031705043e5ca810f170519ae5c98b830cd62e52337cb95173219bc5c1466997362e4c3348b948cdb2e545cd866d173119c65cd8b830ce22e52390c721170d1c7e5c38b9f0e3e2e62388cb9f0e222e623b2c76517311c565ca8715173d1c3e5ca870f173118363068b948e372e545cc871b173d1c6638c8b9e8e2f2e5438b8b8684db09b45c3471d972a2e1c38e8b988e872e843a18b988ec31d845cc47638ec62e623a7cb890e9e2e5a3a9cb9717421d4c5c4475197421d445c4474b97322e843a58b88893b2e6424e8b888e8b2e243a28b988eef1ddc5cc476f8ede2e623b6c76d17311dd63ba8b98975f2e3c5c18baf171922364468b9a96af2e245cf8c2b17310fae5c78b9107d62e6a1f1c3e317210fa65c88b8307d22e3a15dcb9117120aec5cc43fd97222e6c1fe8b8a88032e6c5c1840117210b3e5c18b99059e2e42437c86f10ea1e1a14ec2a50dd60a72088cb8302222e32479c8a511e524ee5ac8b56926b24ec22e89348e432e7c3908b949aeb060c0bf807f026e0f8a476c4d918222edc46288ec99771d1c43b8cba9ae7060c0bf807f02760f8e5c583e3171d35c6041807f17261b463688b849adf02040c14d6d920221ac49d4d6b8cb61b3c3ba4d69884607026b3c6cf0da62e4c0408b84989b134c26f8419118a31326b2c71b0da20b343bb4d63827205fa6b0c13b13b5292e52586329abf127c2498418838f12840e382309ab704ac6ad4d5d93da2db44ea4d5b81be08d40bc80c9135e2dd44d44a43861a0c2c583499d933a290a6acc1ad04c9355e2838d5582721ce4147422984522e126a9cb3d1aa32bec4db4ce399c610424c6c0cb1319353e333870f0ee53536690805d0539352e0d2810f1816068a447c88f0821352609b851519ed351e1bc851d07a535161ae835700560c126a1c39707360d8c1b382dd05c2347a432c49110c9350627a85030e470a745c444d589aa135c3914d3f804e047a616cc2d171d34f667784cf09353496692855493bb26744ee4d3b89262eb269cc237046a2f0a69bc1d512fd0a7e14f8b8885430a845c44d3185761dd2052c0a5170934be0ea86b5042506660cc8b8895032a042dc899d153d2b2666c8182953b002c564499993322a7246bc8d511ae16e2633c41118ce090a695c2911759349e3308bee844f255c1134291891e0a42692c52517593246341873d19222b123e6c57f0f9a16da68ec8271a33156c3024ac9801a02a24bfc68315922cbc0e8897f000d345e3198beb0b6d344e2bf857d19fa25d455c8bdd0c05342e11a8bf89a0b2f7454b4cfd8c62312c3194ce599ca33be2aa84db19a133a62be8bc499cb12445d64ce3949a2bb45654ce18afa1a6c2db46198c322e521ebc3d7171d25ce4b98006815b002c00680ac8a6b002c00680aa8a5f2e3c297853499b71264252841899b326744dc4091813a02440074ccd8afa16ca660c467090a32fe4798b9c87b30f645c74c3d851e33341464b5b83a607445e149398e9624e24c0c98116b502c661e828c815f02c400480ae9973079c655c68313922d845624b078efe2c1c0034ca18276141466b4c9782721ce44d04a158d921f642dc498588720c0a4c1c9850b66260c2ae80069313262450a4c858822079c5238b61139126860bd89af13422adc63ec6330c6215fc625c57d12e930b61bc83d0960b140c1464a998c62292e0be8a4598962ada1f0c3e11735264618d8411141e2d84523422b845608c4028898d804e003a4bec08d0132003a4bdc22b170925d62e689718d061dfc68e8ac892db0aec2aa493d8e9624ea478c845110d1d7e39287390e9324ec5d046738f6e1ebc2db422797122e543aa8b9b17062e4415d8227170a1d243af897d171e19cc46886cf0e8a2e4c3b980810cc22e5c478896d132a147c6628bad08322e1c5c684df173e20b4384897a91e32e145c88b9b111223c45d0852d127624f437888c5185923c6040813b17362e441fb8b8d01ea05f44d98991153226c44c68a2f135e268451c83fd17162344354885313b62f34525847b082229144ba8b7712e231bc1a083330b720efc2ac892711e1292e09d8b9117360ff45c583f7171a03d40be89af134228e44298bcd13b626cc4c88a191362263451788d11496104416e834718de25c45be8981160a0eac1c84c6f905a0e6a5e6c3090a220efa525c85302762e6c5c883f7171a03d40be89b3132228644d8898d155a26bc4d08a3907fa2e2c5228a4b12ea26045bb8971105a2c1449388f10ab21c0c3024b05960a25fc1de83bf06ca0d9c185830d000e1dfc17589df8fba0d3a4edc3630a160ef2339cb9b1712) (ReplayFast.packedGroup 6 0xf145c7418b83162e0a0c3c18717050f965c78b8b07ca2e0a1fccb8d17060fe45cd43ef971a2e441f78b8a87c32e341f08b8e87cf2e3c5cd83e717150ffe5cd8b8b07fe2e0a1f6cb8f17360fb45c143fb97222e0c1fd8b8a87e72e345cd83f31715154e2a98b908aa315445c8471397321c4c5c345d98bb22e525f1cb9917c62e7a3a6cba10e9a2e5a3a0cb970e822e6230ac6151729183e3078b948c2318445ca4bb197322e745d88b9297eb2e845fb8b988ee31dc45cc4bd9984e2e623b9c77317311b465c986d11731086610c8b848b7b16f45c945bf8b7e2e4a2ddc5bb17251b4e5ce8b990da62e12367cb9317321b3c5ce46d98eaa07dc2ce86d88db707dc3aa88d10db51b5e3aa859d11a21b5a08dcb87172a046c5c64185830a2e0a1d0c3a1171909be1378b86874b0e945c6426784ce2e1a082cb8d020a2e1a080cb8d02022e0a138c271170d042e5c3810b170506460c88b8281ff2e1c07f8b82820f2e540838b86911322245cd465f97262e0c32f8b968cb72e645cb865b1725194e5ca8b930ca62e5a490cb9b17b22e0a333cb951732199c5c9467597322e4c33a8b8292232e6465a8b9a8cbb2e6c5c9865d172d233e5cd8d09172919865cd8b990cc22e5a33ccb9b173219e45c1466397322e5c3318b8291972e6c6548b828ccb2e6c5c18665172d0ab65c88b89055a2e1a15bcb8917060adc5c842b397222e241598b84856b2e245c282b517310ac65c48b8305622e12157cb89170e0abc5cc42ab970e2e241558b8285532e1c5c482a917091d9e3b38b98858f2e1c5c882c717310afe5c38b85057e2e42161cb8717060b0c5c842c997062e141648b90859b2e145c882cd17310ae65cc82b917111dae3b58b9884d709ac5c342c1970e2e141608b98857b2e1c5c282bd17050b2e5cc8b8505962e0a162cb99170e0b145c1418d831a2e0a3b4c769173106560ca8b8290ff234449088ca8dbb23442ce81f70db90c06198838906010c161c48304824f0e2412881750bd2049a08fc2510bd205d408f4879971e2fd45c1440987120cc40ba887f0a821022091c251071217a40ba812285ab09443aa827502ea150416a42d783ee1d542a0817504ea0b5a169c2510eaa07dc13a817505a50b66128875502ea07dc2a082d88c37186c43f892110f121ee49088ce8b3316742cc459b8c36166a1d4c3a910fe186c43d4873974221cc5c748ad922222b2455c8d11155304e5cf8ba118262e621e9c3d3171d21f61d4861b124221f260dcba1171e2e5c60d8b9889e32444128854109e1301e5c78b9f180e2e82602cb9f174230145cc427384e62e1a1c2c38907090df61be8b8c879b0f345c7438187022e321bdcb8d06f62e3a1bfc37f17190e0e1d4838907050e1e1d48386923f247c5cf43cf879e2e3a1e4c3c9171d0f2e1e58b8e863f2e3c18f8b8a865b0cc419643c387862e3a193c32717150cbe1d4832e864b0c945c5432386462e2a194c329171d0cae1d4833106550d461a88b8a8a7f0ea413a89210a7d233646888cc83eb09d40fa41f383ee07ca279c25112220e242794bff97422ffc5c744af83ee150419884ae9153244446888a88963234419881f70961135e5cf84d71719133e5c684cf17210de65c783791719134e5cf84d31721305e5d08b9f182e2e3a487c90f174124264848b9e849b09345c445279722149c5d045478a8e2e42298cba10a622e3a290cb910a422e8228ecb8f0a3a2e42291cb910a462e3a14dc29b17110a5614a8b88852f0a5c5c4454b8a962e422a4c549172114f61d48541124214f229dcba1171214ec5c74533974214cc5c4452d97222e242968ba097c32e445f08ba08a532e445c48529171d14965c885251711147e5c8851f17110b46128854103ee05d413a82d08c9319245cb464f8c9e2e5a328c651172d30965cc8ba117062e3c6128b968ae715cc5ca456d972a15b45c9460b8c162e522b7cb950ade2e4a2b8c571172515d62f4859d0ae90d7e1af8b8a846308c45c2422d845a2e12117c22f1709308e5c28b9918462e0a2aac555172123be4778b9c91d723ac5ce48e991d22e722e2c5c517252ee65ce8bb9173d170e2e18b928b9317245c945c78b8e2e4a60ecb9d17262e0c60e8b988b8317045c94bab97262eac5c5467d8c3621fc2ce85e902ea19f233fc75502ea186c43f859d0cfd19ee3aa81750bd2167430d867a874f0e9c5c640a397262e0c0518b8a831306245c1435386a62e2a04dcb9301362e12110c221170908961128b8481432e4c5c180a11709025e04b8b8281272e0c0498b84813b2e4c04e8b8a81332e2c04c8b84814b02945c94095971602545c14089970602245c5419383262e0a0cbc1971705029e19881f702ea029a057c33103ee05d42ce80ae815305d40fb859d015110161d4887f02ea0cc41c4840486070cc41814bb397322ecc5ce46098c122e52303c607172918e631c8b968bcf186c2f485e68bbf177c5ca45dd8bba2e522f2c5e5172d176e5ca85db172d02ae0ba859d066202aa0f8c1f704ea07c2092c38904a217a4092411d84a20e240ba811c82430e242f48175024105ae30d817504ea05aa0b4c3a904ea05d40b4416d8752186c0ba816c82df0ea413a81750c3605ba0cdc19b17050a8e1518b88854f0a9c5c442a5854a2e220cec19d1705068e0d18b828c9b19345cb45798bd2)))) (q (q (ReplayFast.packedGroup 6 0x1b6465f4cbb925a247a215c35908560d72216c42d086e0d5a5dfc28904aa0842581c77f16522d3c5814ba198ce0982314c2870c520a2a5c7c6050ab22e3a5cfc9f115632cec5584b9d821a2344007831f06b1291e5b08a4708212e5e18f800e97232efc1324b8f8c0a180c2ad8974971731dc49a4b8984a233d2437cb9710de2e3a14ec29d171123ce5ce88f3173d24d649a8ba0970f35d45c848ed973a2e7c5c38ba111da2e2a5cccba1173a2e7c5c38b99171e32ec5cb4ccb9ae62e4264acd71173131365cb8b9f1ada2e825c9cb99173a2e5c6b58b9298532e746b38b98972b2e7c5d08b9d189a2e425c2cb95173e2e445cc8b851aca2e4a5d4cb9d1abe2e420e3cb87170a071c5c54985973230a45cf4331866226125c6cb91171a34ec5ce4b9b973632545c74a9d970a336c5ce4995973a2e244ca8b908bd32e445c48d31173102465c98091171516765c88b8b173e2ea45c44247970e2e441238b8884a32e5c6658b9a82eb09440ba85e91a7d089e0ba85e9044e2e620fbc1f702ea167454e4c77974231dc5cd422b84562e1249ccba1173224e45c44d0983ee34845c44cff83ee35345c4452f8a5e2e22677cb8f1722351c5c64c2d985a2e325d6cb91175a2e32672cb9117422e2c69e8b8c99bf2e345c88b891a562e2a5f7cb9b17162fbc5c64cd597362e345c58b971a4e2e62668cb8d172233bc5d0493d97122e6449e8ba098832e345c88d2517110a465c88b8905222e2a021cb9300862e121c4c3891a8a2e2a4b6cb91173225b45c44b8397122e546a58b8290cb2e144328b9092fb2e144be8b8a8eab2e345c88ba119ca2e1226ac7550bd213545c640ad866216740fb80ac8a6b0cc42ce81750a6930065ca8b991a9e2e4a3facb8d171e2e6c3fa8b8a863b2e345c7831d1715224e5cd8ba111262e325ddcbbb173523465c18c01171515065c18c4117090a4e5ca8b9305262e5a047cb831716023c5c4401b8eaa150400d4253974223441294199970a06645c14cc583ee337a5edcb9717162e0c5ed8b8e813f2e145c78b8b1706027c5c4465797362e3c5d08657171532965cd8ca5170532d65c28b83171e34445c44cb197062e3c5c48b8b03ee33fa13acb9d04ea33545c24c0b9706302c5c44c5b970a09d462d4caf973632c45c14c4597122e146228b9097cf2e345f38b8a99532e446688ba099332e1c6628b908cef2e8433b8b9a98c332645c2489191222e1a295cb9117422e6c2958b9298bb2e0c0fb8c5d171130ce6198ba098630cc40fb8541186130de5cd8b8f186e2e82617cc2f17312fc65cd8bf1171921c64388b9690eb2e5c43a8b8e90bf2e6c42f8ba090c72e6c4318b8e90d72e5c4358ba090db2e3c4368ba090b72e5c42d8b9a90b32e8442c8b9a921b24345d0490b92162e82483c907173d24065cf8901174124ae4958ba0925f24bc5d0493192622e82496c92d174123264648ba0918f231c5ce48c39742230c5ce4249970e09245c448e191c22e725f4cb9d17d22e2a471c8e31739229e4538b9c91472e744518b9e923324645cf43d187a22e3a462cb9d118a2e820f7c1ef171113ae5c384eb173d22965ce88a5173d13765c884dd170d093e1288275049d300e6018b9c838b2e140e28b86839307245c2421b84362e120f4cb8503d22e220f5cb8503d62e2224acb8b092a2e1210ec21d1709191e3238b968c87190c5cb463b8c762e5a2cacb930b2a2e5a60acba1173e2e745cc8c15171d240e5d08903173d21de5cb8b8f10ee2e82499c933174124165d08905173d14e65d08539171114de5d08537171d239e4738b9c91cb23945ce4491972212445c244a7970a2e442538b8a892f2e7424b8b8a89332e7424c8b8489472e742518b8a89432e142508b8a894b2e742528b84895b2e745c584ad1709087e10f8b84893f2e7424f8b9089272e742498b90842f085c5c2422384462e12255cb9d170a12ac5c844e9973e13a45c644db971a136c5c844df973e137c5c84c11970e30445cf44e5973e2e1c2728b909237246c5cf491d923a2e7a134c269170d15362a68b9089b32e7c26c8b8689a32e1c2688b908a9f153c5c84c1f973a2e4c5cf8b871706307c5cc46d597262e7436a8b8485fb0bf45c642f7971a0bdc5c542fb85f62e2a1cfc39f171930265cf8c0917390d5e1ab8b8a86b30d645c5435586aa2e2a179cb8b05e62e3217acb8d05ea2e2a1aec35d17150be617c8b8a891f2e442478b8a89372e2c24d8b90976f2e745db8b8a98732e1461c8b8289532e745c584a91721309e5cd8caf1705184e3098b948c2f185c5ca41ed83da2e12045cb9301162e0a046cb85011a2e2a043cb85010e2e0a125c24b171109165c3824517110f1e1e38b8e8c8b19145cb414d971e05345c14ba5972e2e945ca4153971e054c5c14155972e05545c1414f972e053c5c1463d8c7a2e5a0b2cb9702ca2e3a0a5cb8302962e220aecb8f02ba2e220b0cb8f02c22e220a8cb8302a22e220b1cb9702c62e220afcb8902be2e5a0abcb89171e055c5c144ef84a215041c484ee8e8f2e645d08747172d178e2f18b968c7f18fc5cb46418c822e5a31bc637172d165e5c98597172d056e5cb8b8f02b62e0a430cb9710c22e6a5fbcc61174121a65cb8b9b10d22e3a0b3cb97171e059c5c44159972e2e0c0ac8b8890cf2e845c788671735063e0c78b82878b) (q (ReplayFast.packedGroup 6 0x3b2e1f08cc89a8f0f9c6a34ec987ce3322763c3f719912ebe1ef8bae9807105c6014d69803e35a2762c965185d3afe29483d4892312442928ebe9beb1c943968df49d8705840074ec182c6003a6b6c1071ad93afe0f584649d7b07ac1524ebb8a52059c1eb4eb982be003a75bc0050b253ad63888eae9d670c241a64eb18e1e3abe1668e1e9d5b2a8c2ea497f9a5e25fc1094eab86c62932754c3d701aa0e12753c2dd069d3a960ea872b051d3a8e74d8ea189be32a274fc1df051d3a7626f84d31952126c2aa4e9b8aaa134c4324d9f88b232626cecd9f1b393a664818bc0995b15a447f8cad1509288e5b08a229bf701e416f8dfa9d2f098414681bf13d53a560d482649d2716042db4e918c0a341668285b89d1f326424785270aa9390625e8e410a7d3a36109821503a607440d581a91785178630185e10c093a2e2ac85b89d133034743c43303993a162a081a29d0706940d0814d0a813a0636e8776899b2f84543893707ae0354266838493af275c5ac89fa9bb3367426888648a3b148c28e8dd89cff17540f28aa313972d3c4e54e7d87a603540b54aa196ba2a8273dc08d063e0d7273ccc8b02fd25e63bf859112f22c0273bca9115da284a73ac30d0612347a6cecd9d0aa939ce27a85549ce315ec2e14a8797c20f4a51ccb2f150d28be71d89b1135e2db45ba8a2f147239be5e68d4293732a0c4dc8dec9cdb17643244e09827204c470485d69cd701fc0c14e69834639a40d24e5d811e3974734c10d1815399e086800e9ccb04040a781a095972b2c3414e638e8e193a730c6030b9e17345834e5f86ea0eda72ec1a3034204044684e5b88e639660e982129cab0acc72a8c409caf392472ac4cf10c9394e253835c9ca323245d64d8797e2020448849c39b0e270a727c6030c0a17342e7855b0aba2c1a726cb8d188137463cd8dd0918f2eb426d88c7115a23aa725cb8d1c9315542918bac9a630c846984e4790f623aa510cb5d144139162948e4385661552720c41309e538fe5de89b09c7b0d041cd4e31858638c26c2c6611b0938ee03f81789c732ad451bca83146d38de1cb8e359af626c2719c2c71c63367470d4e2f893e32a2716c2e10fba37ea715c30d069938a60d281a30196049400481729c4f013c0b94dfb9bf60e6a6f5cdeb077938963898e238e8a1dca710c7131c3f1d043b94e1d9c36149c64c4e1b8aaa124c64c4e198b9e2be270bc6cf0b91385620e8c6e9c271a4c01081c29c230d8c1cb4e0f85ba31ba526ca4d082138362e085c900aa166a705c72f1be6175c2b28e09930e2aa2703c995193136560328d949c0b09241504e03918a3262700c0f5030537fe0d581ad113d344e6898632955b009c0924a9b95e62bdc5b68b3b155a2a6c2db857f0afa2e3a6fec52d0e9137ee1a78a2f16da285a6fcc46f069937de0aa8598994f2d746534c0f80ca303a4b9cb5d12e537d62968c5e9be71cbc3958df18bae31b63418c6d154537be47f8cad137537b609b817e9bd70efc1b38d789bd325ec0e68de7845e00a44bd4de5859a1dda6f1c6d30eed375628f8dd49bc308cc3794ddf856e37764ca8ddb89a6376626f84189baf1b6463d4dd58a4a10626e6c5c11b9a171a6e9c6030c0a25d41708dd18f1a0d3a6e7c1d50425373601685789b971cc428a81370519372610a82130eba1a3c0ea81d30d062b2c5768a4d0822371e16e839a9b8b24dc4528ca89b8719a46644dc1860e119c1ae4a1996b228626dfc903123d36e62e385c90f7a1e8c3c34db78f4615da6d8c4bf070d28fe59d8a3e936b36c44da8db909ae13a46db84189b7b18c46ddc5cb0c2936de4a889631b6a2edc6db4db992ba36c24dacdb112ba26d255bc8c511d526d66d88c2b09ae13a437f86fb083225444b1875b0eae332446786690276020c0c089b5135e2cec5ba8a7d13b22adc462843d111a348441988a30c6623ac2be858108ce12642a282130a0632e26dbc8c5181136d64a88d209b670194040849506b936c6271870109c136be2f585b29b5b10e43d083049b57147429184189b532f841eb4da7855a1672082c105022a003a4c6c04f131936961c487a106ad29ce53a8a729b47073460643318f420cc2655ccab03c9368602d87c49b3f123c64c4d9d8a4632626cdc7bb06ba366602884649b2f04e43184d95810601fc36a822e96b70194041807f0cba364a4f6c179136226d45b68b3b13da27f41328261051e06ac0d4823516b5338e146828f04aa08dc0ea82150d0611ec6714d938daa171a6c8c53b07b1363e00a86891a0d36363df832c9b17127c4794d898d060bc45658d8795da282a6c2c86917ad360e4b28cc888570c7c2154d8197ee193a6bfc7530c9935f65798d7b96da28ba6bcc365148535de35486c905961dda6bac6d3197d35ce2ab86049ae3155c3d24d6d822e003a6b5c5570c1d359e067800e9acb2a0c4dc817e9a630bcc1ab4d258826105469888a5176e23ac692887b0f7622324dbc9b707362bec51a4d5f8d861b1c0524d4f89ea140c6a2c75318bd34c64a58d259a4a10c421484131a8a195a692cd251a61312e2d98c4b0c01353609d817e9a9700b42ba4d47864234c26a2cd311a7f0d7c69ec053065d34ee32e8cc89a6310a421883569a5710bc21c83569a530ae41524d2781fe042c0074d258f7e2232690cc7711193446495891e99b7) (ReplayFast.packedGroup 6 0xd9c1dd4f798ad628e46794f77863e05841eb4f758e52223a263c2a5098e0a7a7b9c5570b713dc64458f6f94120bba71bc12d01c20d9471b817e9e433c8430c4f6d800e283a7b5c7930ad53da62be89709ecf2f5c1af82f704a13d961708390961f165c5874f6385723d863878e229ebf1c3c3b94f5d83ce0c6c7adca1113993d6607b8e948997132c1c24f57861206b47924f55835a1bec13246cd95b61b327a9c91f086a22aa587cb0f04a13d461208591151e2792741c2cb1d053d3e09f8f4d846a0a327a5c5d916293cf638d8f3c9e93035c06a861316220e9a7a3c1ad0e0e09927a2c1a900f608527a1c36501ca0e5a7a0c7011e7f0984132823517f53cf648f8f3b9dee183a79cc91f0dda183a79bc47f1e6b06ac10a4f3385ea0d7a0b9c009001605ca798cc9f0df233ca797c365016e0e5a796c2df07353cae42883bc9e530d9c42583bc9e4f1d2c3b94f258ad6079c4e88a8a9e47140c146828f046a08dc6798a2706ea323c1db8309195536c66d883a69aff05646bf4f218dc2184a78fc56d18ed05360d281a1029a234278ec2df069d3c6e1b183671a3d3c663388cc89e2f0b1c7474f158aae16e43548f138e861db2788c2cd17e93c3e5538a289e1b261c55485d49e1721742c68afe9c9339242478bac9e131aa436284ab197d3c1e2698ddb17523bf2782cbe110e60f5a77dc0810d923bea781c6e70ee53c0602c805708c93bfe6ed8efd918a31ea6ccc0531b313bee3ef85b89df31b9c3a44ef7914615da77aca4107753bce41f883917a13bc611e8dda9ddf1bec3414eed8ca615b43074eeb8012003408e4103821e040c0074ee982ca0c7c1eb4ee795962d2452688991dcb0b740d5847b134e286c1a74ee3910e350c51b8b3e9dc339a476e88a31b7d39a626f8ca91cd13b7e6048edd126e24644754edd90e221ac3c34edb95962d4c45f402583520b7c0124ed98aaa134c22e84189daf0a341478235046e074c5e14ed589be134c48d893508313b4e1648ea29d0b019404282c903492cae1df834d143228f20a7c155029e003a42bc85710ba2caa734c4d309be1064462874d18bd36de3478aca9aa733cc3418c9f13a204ac11a817f135e06fc14682890a26079266ec7d50f9226025cec4a918f6362c65f8b61114611843e0832f1a7a0024182835e96eb29a42c3897296db07b464c4b619b4a32fa5afc7410bb2192a5aec70f0eed2d6663c858314d12d3e0d081a502aa053c5a2c097001d2d0e0d081a5029e2342401cd53030118fe31f860f006615b44014b3b8d9e1db2562cac5166d200e3de85970f0e003c40180cd0de52cbe07581a902f22c9671f826496471f7c3f18b1f89520d7a58ec741163a176438786150c1e032c019800e963b016c7364b198bb21d043264b17959633cc5e882e7193d2c563878614962715bc30c4109821204640074b11807236da587c56d0b852c361648e8496172e342aa4b0998be2bb64628bac918f1e044634a7582022e72113c953044d271653a89c4941b29d45064a2b94ea28aa4e8ca7513a12b2e5768aca95c72bb45714aa795da2a9a548caed15212a265768a88939f2bb44e74b01965e2c7a552cb2f15492a3e5978a8e94132cbc5044a27965e289a508cb2f142121765a7885c94af2d3c52b4411969e104257fcb4f19b92bee5a78b4495b32d3c58e4a07969e281a535cb6114d529565b08a54800f2d840034ad796c22d7a541cb61168528165b08a0493c32d844f049bd96c226f2534cb5d14d1032654180c8804b2a0c01249f5950627d2026cafb0099264e57d899295672bec5594abf95f62afa4f9cafb13e52b3659d8acc933f2cec4cf498f9676263a569cb5915a52b165ac8ac48d4f2d643534a5996b229624d6cb591359266e5ac899a92ef2d644bb480196da20023cecb6d0f391a565b6869489772db425d442796da109a4d2cb6d1349262e5b6898a95a32dd45684a6796ea299a528cb7514a126ae5ba89aa93472dd44d1499796ea265a400cb2310012b5659288008f732c643dc4ad3962e1ee2568cb130f712b3e58a87b88f3b2c2c3ce4acd961e1e72563cb110f392b16586879c8eff2c243bf4a6b96021dfa534caff0efd1a9e56c86a694cf2b543534a5d95ae1a9a34acacf0d29296e569869494b32b4434a4683959a1a0a52bcac70d0529565628682897729a425d4a5394d612ea528ca670975113e52e844e9493296c22749ad94b2113a4d5ca57089d109e52884269353295421349a794a6109a208ca49082103264d680c8934b26ac06449a393520322026c9a70099267e4d2804c9337268c0264997933e0132012c99b0049262e4c580249327265c012498f932600924bbc98f0049001e4bb800682e3066408082b10a8239a20b7c171001a05ba463c8c709c534d60358d349b370c946cd4d6190a63582768c39d17cd24864908678973b0f945ce4bb38d522eca767c51d1d3538260608e089a630f6c6984e07855a381a6d9c0831b65353e2828d4e970b199c5c24bab89062eaa657c8cb195d35de3618d769b4b34ac6d24b05826e2c12622c2b318892fce2848bf29d6319547584ecd8cb638826cec3e31b39376615f8dd89cbb0fc472e4e5787ba395a725c3dd1c9539261ee8e489c630fa47184e25855e38926c7c2071b1d33961f78ce499bf0fbc66f4cef87ba33ba123c2ad048d))) (q (q (ReplayFast.packedGroup 6 0x9b6136851712a2257438a8d21111a228c48f890512563f9e5db88ea9fcb228c6888c089fc734fc5b04fe1918a304269fc78118f634fc65f4fdf8baa3f762bf862e9b3f233c664426d8a2e3c642548cc9111a233c419826d00ca02041af835d060e1efc6cf8fdd0cae2e6c11e87a11c8d3f76078807700d6020409d817f135e32246398cf115ee3e2c5dac72f0c662ed42d3875c9b3f0afc6cf855484db145c44684a904da195c5cd8fd91286376c4518ecf047a32fc7edc22506b93f664a188a319b53f464a184e484db145c44688331992233c78c813b1fa21cbc0c089af191231cc6788af71b2e18cc2e5857f0afa16041368fd9173a376c354843d0eba1bec7778a5713122dec18c89690a2a0efa7ecc72f111a12a4380875d12861aa47848c7710be31ec5b08d3f8f42231469f426d8a2e223425484e519323f5470d826b04da185c4a18c77118a3f5e3cf88ea9fab116422e8da511d53f4678c8517111a3324467813b0952381c078817b136226cc6448bbd1af6343457b8f8b1fa2145c7e9c6d9173931b663685d49fa33d543628701128609941308f590eba31dc0d587271ef61e245658683081e282c4f482ef04863f3e1b283909f9b23146ed4f8b85663e444a18f8a8a2f258c28b4fcb973622327e4c5330a7210627e3c23504c10e961d2835e9f8b16047d24f5b9eb6079228bc5171f8725542714fc19eda0c6a7dfc34f1f7b28644d94fbb818609827dcc00f12fa3cca7dbc43d1759145e4b185169f6b13f44474fb184920a8a7b5cd3303013d5e1548c110a7207ac15045179992233c3618f191c8a03c47ab872f0272145c040895505a605ec4d889af136632246bd81bf189e28646868af7197a3cdc3e689490eba3a7437d87e5090e16dc6978f45069a16047778f6b13120c6a28bc5171f613ece0fa8c0c9f6325247d6c8671119145e7ab8f191992233c09c872f1c8a03c43618ded135e32244aa81bf19e22bdc3ae851700d601dc6ed843d1f4215f47d2cfa30c653e8637d8eef1956261c11a82888a2f3d5c78c89490d8633244678e4501e22554751872f1bda322457b875d136634344d781bf136235ec09c85170fca3e8228bce451e3233244678f570e5e1b0c0788ded19122bdc3ae86fb0dea255409c85171f493e6e21e8dda9eaf3c6472280f11992233c3618f571f3602047d687e50306121c4d98c4f1432343410a82131e8a0d3c1a687cd0b7216dc0d682e1009611347d7c31b0ad62a245094fad9eae3ea64a486569f4f3d647aa8bc49eaf3c6472280f11992233c361813b02fe26cc6278a191a1a25547c880811f4e1f9424385b90b6e08541a682131e8a37442be85811ead3e9e78c8cc9119e391436180f1027605fc6448af712aa3e444d98d0d0102313c79b89b1177a145c7d3875d0dea1bec7d2cddb087a3e8c7d24fa79bb610f47bd4f318afa16047984fa5935e26cc6398cf11a1a18cc31887cd0afa16042e58acb0c2e284c2ab83190b720eec3ec836717a13c96094817a8a2f258c78c85171f4a39144aa8f2505a625244338be10aaa376c2298457180e1332792ce451e32145c04080dd1992233c3618fa70fca121c73589b3189e28646868f45042a084c1a7834d0b6e16e40d6804919c20b842268f249f4f3e9429489550b3a2524433854f1f4d3e9678c85170102037466488cf0d8604ec0c189b1135e26cc6448d7b037e313c6868af71c8a3cdc4aa8fa50e5e25241698cbd0eba3a7437d87e5090e3d147b54fa59e32145c0408e4512aa03740c189b3189e1b0c79b8cc9119e34344d88bbd0276376c7aa843d1ef63e942c08fa314953e9678c808101ba060c6448af70d861d744d98c4f1e6e34344d88d7b1992233c09d8fa51ed6236c4468213106632e42be8a4a9ed716dc2dc857d1dde31e46818a851ed638427d2c1a91e8a083c46d8ce119713dee7aa87570e4e3d641308acb18f21a0c5268a850472348c2c089869c8b2554272451781ba332446786c31e323dec72287e5010637644aa81831f2226bc4d98c890e5e04e40df8a191a1a2bdc4a485b70b721d742be85810d163bbc63c8a73150a145c238834f1ba20b7c2b5451799560a2414782370a2d39167bd8cc901ba233c3618f19094e39143978fa51f523eae57e8cd91ac53ea63ae89490e02219c5f08fa79de20d744c683d69f4b129c73d8d6c9c8b129c7228f7b9992037446786c31e3204ec7bd87e5010605f44d889af136632246bd81bf1a1a2bdc7cd872f12aa25243ae8fa11d453dee66488cf1e3204ec06e86c3094e3dec032806b00ee3e6c3978ded129226bc6448c7319e22bdc3ae89551d3a0d7415f83071f462ed631983bb0afa0d945da4fa3906622327bdccc9119e3c6409d80dd0d8605f44d889af136632246bd81bf18e6343457b87cd1f361cbc4aa89490eba3a7415f86fb1f421f644468833149615f42c08ddb1dde33cc21e898913020c647bd4fa1857e1bec39786c30f9a16dc2dc857d0b023bbc6798ddb087a32ac1448235130e008c2b18f9f87223e761b389809f3725547c84f99988a32627cbc1eb19313e560f4800e9f27073c1534f9185663a6c7c7c5251bb52b265648a9e9f1b25547514f8b8a5a15527c4c2f706ad3e1e0e6800902d93e1625b82429f0735ec1cd4ebb90d23aea7c0c7830f0221f27bfc6f90d053df60f3820e9ef7) (ReplayFast.packedGroup 6 0x8cc0d3906905461c943ae86a920dd420e159826f04ce30344c68722a0fb032c0b45075919e41d283bc26f045541be11585350461410633480dd19ea20cc83e813720ee1cbc6f689af191233c457b86330c6215ec2e59041128631dc2b6906ea08319a438089430eba31dc3549040a1031764776507d92aa41dc09d907d055a35b44a1852d20ff1d441248e0500ae0a8a83ec26d01ba05fc4d88bbd0cd233d41fe83f71dd61c0413281a720f2029c4a1907b98ee217c2b69012a0f319a467a82b309561b5463d897b0f7607ac706887b1e3d41de334907599ea250c5fb507390a20c3431890718776031c2ea506f8e2e183a836c7511c0941ae3a882a4a0d3032c0b650679af6205a832ca110635029e01380a6a0c71184196506185b61e9282fc74d0c99417603b898aa09f413c526505b909e2f4282cc84f12e1415e230835a902f0d9c40b8396a0ab0b841cd5053839e414639282a0a09f0d945e4504d872240e41db426d84da19b46644e57859a395a825c74b056a3d7a824c2cd0ea9411e653830f12e5411669c825aa0872a9c2ea4d23989e343410985b30afa348a1b7c00706de291a820c56d0b8140fe2ec864ca07b0a4464c503b893a1dca81ccd7b147540de2c0862ea06b183c0198576a067261c0eb8d02a063003c4be82fb06bd40be35485b8a05b18543258eeb0b3140ae1ac835f08a60cba814c1a712f5409e09d87390a2a18c431983bf1aaa0a34062857f0b0211342ea831913122aa2812ca890ad5224e09b851502f2224c4d78c4f18e63d146f54c9d95fe32742084f6d9eda0c6258ecb1d1631408e3688776992b325403f90218e1e379280fc2bb0e8a300280ec0b3130d406e39f901994ae2ba202cc3d500b20f4a80bc00b001a029a80ac6af19e5404e2cd85c29ca70294729501183520974807cd5d042940361c88365193d402e4bc8f0d061a0d941dd5009869e0d341708a42a00f329c4dd81c09b870b7c16e8bc284db09b46e1500581e205fa801ca57036e2bfa800c3bf1fff28fc4fe4f198dce1852601c43508621e92449ca3d136637ac0768178905f0d9c1dc45178352083a136c82f1f5a3c6413689b51ffe20bc28b8cc9119e224c69088a309c630ac27484d7083210f446288eb11d2119c54e8c030d52335c0c08503136632246278d0d15ee0854109875d035a1c9c6914fff905e3eb44468f1904da26d441785171992233c4498fff010625745c68bad030223146448c7b15ee1aa43ae872f0db239527ffc95d04da20bc63b82f70a2e12a4672835f06ae34fc36c82249ffb14bc18e4ff783d60a727c5c94309c520be4a8894309c609b64178fad12a220bc1368fac9b3f3d342ea4b298afe16045e882e1069e0d2c220831a84db3c6428b8d9f04da20bc5948f8b1f2204e4396808309ca03c40c18c8915ee26bc67889b11af622344198b9b1b2e18cc3c488a30afe15f42c08f090eba1bec6a98acb05be2f443ff83909f173c641368517105e020c6cf8b2909ca03c40c18c8915ee1cb4362875d0dea22345cd88a3123e130c5d48fd89653250c7d6482f9e3209b40418f8b1b3e04ec0c089b1135e26cc5de8cf1189e34347fb80f1165220bc36284811eaa3ffc109482f96523e2c7fb8f1901e209b40418d9f027606046448af7136235ec5de851712a225747fe86ab0d6e1d6c1328d210f1220ba7fec75d0dea3f966908fe511462a74482891e96533e2c7fb8f1901e209b40418d9f027606044d98d0d135e31cc4d88d7b177a25444ae87590eae1cbc393826504c22ca424081ab19ae13f47bd4b299e3203c40418d21111a1e24419882f0d2606e40db85b91bd613f427b8c6706ca0eec19b8390905f295c63c8b29137635a41c8839b06ce20ba7fbcf191f1609b40418d9f027606046448af71366343462789af19e2145c4a8895d0e423fdc3628481042a084c7fe875d0d1e3ffe66b85031e32020c09d8fa50afa13f46914ffd9e32145c1368f8b0106367c4ae89510e423fdc09d81811366313c362848104260854686872f0e4e304421e8cd709ee348c34981b31a6a3212691ccb918f200042c08a851a453fee4e481e49d5732ac5658eab191d3fde7f28ff3893230427c5cf1904da020c28b8d9f02763fcc7fb80f1030626c44d78c89177a33c457b8f8b12d22de45bd8ffd0d8a3fec3938f5514ad3ff67c8872f1ff61aac35b8a549ff71d747d286fb0afa29527c5c26d1e32145c6cf8ff31fee020c078818319122bdc4d98d0d189e26c45de813b0e0209941308f8b0d8a3d647aa81ab0eba1cbc3938f7b19e6295c207846f1472278c1098d2304861124313836519ed3e2e1368f190a2e367c7f98ff7010603c40c189b1177a1c04130826519122bdc4d78cf11af604ec2558f8b0e5e08d43ae86ab0d6e33cc63c8aa5137635a41c8839b06ce20a42ea89811ff315fc3164ff78276020c70e82bf055a0604362872f135e26cc64481bf19e2313c57b8cbd0eba3e942728ff58276020c0c089b11af6244c71b857f1e6203b46a14ff39e32367c09d826d0106250c396885309ca03c40c18a4b153226bc4d98c890afa16040df8c73189e2bdc6b08bcd1fe61b143ae8eef1a063cd623d8f349fe73c647c88d490a2a0d941b38e7f051d3fc64f48aa89fcb34847f2888c9fdf08d41b385d49fdb1aa41174feb92a2195a7f4c581132d)) (q (ReplayFast.packedGroup 6 0x9b449f889303223252449c94b1125325638d87730dd21b9c48f8f530f3e183a5c2c6a90ed9224e08b866d127e33d4419871b01ba09b41fb83fd07d6224c09d863501061f940be89af136606fc6398c4f1ac242c416382bb059a1ce428a828d090e1b2474680c319ed18d609d8b85203e325424387390a2a05e44d789b3037e31cc6788c4f1432355414683bd1ac22f341df8d2f03a2030c1b3830d1b860d3c3ed885d12f22a8c2ea8634912709b41f583fd07ee045c336893f19ea20cc38d80dd04a23abc3c4848700fe42cc36490b5058e224c15d50b58e36387a859c1170cda33d41288b0f064d42c60be87730eee26cc39286a91a1a2a642dc85cb1ad542be1fb8eeb058d2c3e08b866d161e165c4c68b5ea15b0b7423e834ea157029c80950a98372340a845c133025a327a306c7411ebd0c9e6b681090ada0c9c013811d0bb61c3c77643278b86190c387863e822f183419381170ce233d484590a798ee427e45190998e2a36fa845c11704da36864a88400991b104c277460d822e09b4305c95d08010ca611b8d02864f09b408b89630801045e193860d191a427c84c8867020e35b408b826d07c20f9c67a860b09b230442758537118a0ca41808c0721160e143d283d91b421e1a79cc6691e622e6c451856d1e7118361938c8d2132427c433826d07c20fac67a860d0c0e240c850509f864e09b44ae83eaa13309b4193909792a20faa646c26d064e258c1f547c590ce33d2193c26d191a425c08d81171ada041c20190990f8a258c84d8cf50c0e136460884eb176e0e0c4628c0911d60c1448c8327213d1f164ae8c8c864f0c9c461835b00aa1f12852c90f0dd210644628c5ea1472fdc84ec8cf19e9425e646909712a225744b1826d07e6426c67a860b0c1a181c84e8bb7120a4286850891ea13b09b41f990a3123e23ac48088c3213a1e1a851c9032143228c45284ef158612fc461909f901a1e1a84ec8a31806247c48284eea13731dc4518715123e130c4958bb7181142664a88c8ca12f32341368403074541ae45187a49fef0a3c0e88ed69e6319a467a4c8d991a13947fb906b0d8a037413683fd07ee3cc409d8e3b19122bdc4d98d0d1432313c4d78cf118e606fc03f8c8d1e6a41ec7bc8ce3211d42563a88748a11f423c1364ce380fe3cd409d872f197a1d744b486fb16f2338c2848a46a11f14b46ed854d211d424e63b88a3123e24ac2a688ea9ef31b143f284870b7216dc10a8f451ba215f40d68f78a0f704ec429872d1ac22f34319875d1a0615f4777506b991a41ac2724f1f9e3e33d2835cff704da0ff41fb8f311dd6029c835866920f633d2835c26d07fa3fdc1fb8eeb014e19a406e8f31027638ec6448af71366313c4d78cf118e606fc03f88530e5a35845e686330af6170c2e3856f0d5204743ae80b30df6410435180491972145467150418426083c20f81a91a062934341858b17913fde646826d07fa0fdc79890411fee42442728ff702760374041817d19122bdc4d781bf136235ec4d98eeb20d23e84835509184da12ac2a38ddb211f2314846c8eb21172464844c8a318ee24da7d0c72f1a1a1b0c3f285b90b6e1f343ae857d0b023e82759c4711d653e8637d8cf31bb610f46a18fa10f260b7c7cf5081a0f20a927fbc4e502760374041817d135e33c463981bf1dd639fc83484d309be0acc6ea8ff7083140d667a8f812069410664684e51e6204ec646826d07fa0fdc06e817f135e06fc6398cf120821cbc73f866919ea31dc33b856d0b961c543074e7f8e5e04ec42985151b96365c5e686331aaa0ef411a86a300920d9c73f50419e6209b41fb8eeb20d23234820906b8a5a0acc835907983d6376a820cf31027603740bf89af19e219a464688530e5a18cc2bd89490daa41e46c98d8b00520732798cc8d119e3cc48209077191a139413683f701ba37b44d781bf1b9608d411b85150e6225246448af718e626cc09b83fd0106233c6468cf5211220cc128875d1a920efc5e6878911461bd412a83670616290c6e18f390aae25da820c8cf20ee32342728c8d1e62233c840908904da0fdc06e83fd0106060c6448af70eba1bd44a4874f208142263618f09210f33d44518250a1031c9413683f7191a3cc44a48715208141be2bd8648a083233c67a886104a2228c79c8609006640b681680cb02393cc64678cf504a21c548404c8d84da0ff41fb80dd2082020c83786c51cd626c44d98c89177a313c57b9075191a1cbc843875d1ada00f47984c8d8d8a250c06e8e6b19122bdc2968c8d1ada00f484487251e621d72844c2ad04ce32640f782a0848f119c5d48213039e091a646c0dd1cd6322457b89b31a1a313c4d88bbd0d8a020c775870104c241a4132875d046606ac3928f7b054e11bc64650878e0242167aa826104ca1d7411b823503561cac7468acb210711bc526507797ee33d2837c26d07fa410404183f701ba41d409d817d136226bc6448bbd1af631cc6788af720de255439784ab20e635b408382bf007a3cc483b875c9e63020c09d817d135e33c44d88d7b12260e6c71b881705be3cc4786862ca0ef1aa483b50738e5e1c0440b82650eba1aac35b868319e627145528d6920e60e6c4148980a0df2554255906f1dd607a484189430a5941be159808301ba04ec0be8c8915ee26c45de8d6d0e02250c13082650a5a) (ReplayFast.packedGroup 6 0x336a225c7010895431637a87170897020c09d818119122bdc362875d0e4e26cc6868c4f135e31cc4d88d7b177a35440788f591eaa3cd440b8deb15963dec5e88309089615fc3e887b88c273c8413683fd01060fdc6d0886717ee04ec63b8889106602744aa84ab0c26185430c85cb0f3e15cc47585df0dce1bbc498800f21861cbc6cb8a450301430e15981e90541184e38b86f5010604ec3c480f10dbe060437286e1136226bc4d98c890c262ef46bd8c7319e2343457b85570f3e15cc1329073102e3c2429682b3054216e43ae8d3503d21f44393800f0efe2f440598987036e2b2a84bc6e7212d430605090bf8daa172285bc8511301425e3768bc0a1271c5430c4f219b4219a6334809d19ea31dc2b68f20a0f7185467a8b9b11461bb448f4f9f90d233d26d0c26d1b42425a798c0a11b2539fe0a3830b077d36861368da112a209b41fe8f3101060fdc4a48943216e04ec429872d013a06044d78cf10c62172c84986170aae39fc3628f9f09c939fe429813b0e5a020c0c089af19e218c42e5861709ca12ac2ab8083027606044d78cf118e606fc73f82b309a63e7c3548f091b163bdc20c81eb1bcd3e7e078872d0276214c0418181135e33c4319857f0afa322457b89b31a1a31cc4d88d7b0eba16e483d86fb0fba0b747cf8cf29e6309b41fe8949216e04ec429872d013a19a479890930c2a172c402863110fa2b043de8cd90302019403f8d92a17b06ac44750b999e242e26deccf11b7942ee4568cbea17315ec31950b7a126233e04e88cf198542ce21484eea15f0b841a7509b848a0a7a5a2c08b1689424e4a18714a0e3115c43d503589ba3752812caa717a1404e4c087d1069d3cf660581e905620a7a587c34f069a24561858dc2905315f435985b6874708dc284828c864f205c4b841918afe292a08bc3f707fa0fac16382bb059a020c429813b19961ce428a86c9090e2a6467b89b3018e0d8c6278e8c813b045c336809d19e9046e2818544813b0c9c04e81170cda09b408d871b0aa60e8c0c8882910ce426c2019092905320a408b866d013a0c9c08d85530e3624544318b9b1146247c13584c309de104c2148e46922b20a448a8327022e19b404e826d0236154c38d883301ba04ec282840302fe26bc4d981bf18e633c46868d61077a0efc1b39027056a0204650847708d6222c5088b0f1e731d143b64b0f822e046c38d891510660c9c33686a90ce640d418c85cb206d20a619381170cda0274136811b0aa2154e38d8f030ee6183c01986e91e79046e48a8833064e027408b866d01ba09b458781911052219c63b813b0f1205fc4d98c8914fa154c1f983f702363ce4691c083189e1aa43698f3509020b442a28bb31e8a13f427b81ad149a40946914553961e09b448a832703220374419882910ce04ec0bf8c8914fa26cc6868c4f135e33c463989b11af631dc3c4809d022e19b42a9881720263ce679c84670a8a140c3a5902d8e1e1db279cc70f1e71404e09d86a90da630a44d384fd09ee404c23b82150a0606ac7125013949a222c55389810afe19cc838862e934f335c67b83bf08ee11ac1b186731a3d154e587826d122a0c9c0c880dd106620a4433813b02fe26cc6868c4f135e31cc4d88d7b18ee1e2404e81170cda0ff416382bb059a154c40b870f134e1aa479cc76d125e31ea4d3c08302763cd444985090a1e340c3bf857f0fa216da449ccf7077e0d8c73a482984da064408b80dd134e25141fe83eb059a224c09d8779105228ba587c1170cda2c3c5aec70f17e92c3e4a28915064e09b408b866d07d62d747819034922b09b419381170cda21843068191122a1c6c2ec860f0e8200cc135902d074524561368bf7122a269e4a283f6922b09b408b866d0c1a0644128878910d22fdc419832701ba2514449c3fd058e0aec16680830a2a04dc0bc89b1135e32245de8d7b18e6205c4ed8bcd077e37ac18682df03523d64517877f122a340c23d89a6864f027408b866d04da0c9c4498cf5161e42bc809871b1e720e8c0c8840321663bac13550b38d9e1c6c3b68d6d21660b443a250b38d9e02946c987bd17c542be08b866d013a1b3c3a18b5d0ed9427611a8f0ca027045c336809d04da0c9c4498945161d2d7608b870e961f064436783fd059a154c8578c7b014e1eec2cd85c69127045c367866d16b90c9e08b866d213a094458783270205027608b866d04da224c859871b19ea027480983a310ce2fdc13681170cda2fd40c8813b01ba05fc6448a7d136634344d78c7318ee1e2441990b717760ef41df854506ca0d8c1b388dd08f211b46818a4d0efe0c543e68077179142de08b866d20961d2c855c6dd0ed9404e13681170cda1c6c2a88bf4813b224c08b866d216633d442f8c7717ee219c38d826d192a15b40c890ab0c1e034413583a31dd60474201809d202542ce859826d12ae1002859d0b31126045c33690b7214633d408b80dd04da219c63b878912ae04ec0bf89b31a1a313c4d88d7b07ee0ff415d82cd0fca020c2438d2f0d9216e410a88170f9a1a4c4b850b7a166224c08b866d214633d44ab8867027609b441981170cda03741fe87e501061c3c85850b3822e19b48598cf4a16b1d0c60050b39126045c13687431802064408b866d1126428c42f8c770ada1d0c600826d12ae42ae1fe82cd215e42aa449c1170cda))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce479c8f19010206046de89ae9e33091c08b866d19c61b3c3b6809d1e313ce6123866d022e338c04e86d31e321db2669d0a30a0a3e84429813b048e19b408b8ce3013a388c15a8cd3135e32246398cf114fa0efc4a283070c2a18642e58f390c621c943b68b110dda247c4738ef7005a1514240835a99a7091c336811719c6388c15a8cd31e731b3c79c50a39f42338c123866d013a09b41fb83fd07d604ec42986150b963c0c16382bb059a03c439c807f153115de2ec85770c2135de3a0876c950303ac74a45778aee1934004800b02d1045e123866d013a09b408b840107da0ffc24190a30fca338c6bb90c72192021430c855717ea0ae42818a810a8943261658bf4a18f045c136894b0801412e1658f02a0471c9439c82b90ee53dae1658e1e9e3f0b2c8114c8581ca3f1a08bc2470cda09b408b8ce31f423c7c6428f6b07ce04ec8258bf5055e0b042818ce7890a339a858c79f18ed3dae6428f1f048e19b47d08ce3013a1f94041904b0c32155c5fa82af058204e47b5504b9296045a400c847100132167d08f1f048e19b408b8ce3013a09b482583e707e604ec078817f136226cc6448bbd189e343453e894b0c32155c5fa8c850a060b442a288db11ba11e42368d350b7216c403b857d1a72098412d868f19f5321609d82b5090a02043648cd70b6634d479b821309fa13dc2be8c84a0973e8478f82470cda045c671809d04da1f94041894b21620f8430c813b0c2a155c0c085cb135e26cc0df8c7319e234342dc86a90d921ac435e876d20961c946cb884b1e4542c61368117048e19b44a584030f89429e18c824113ce284a851c669048e19b4671809d127e185430c86ed0ada3d4a84ac2c12045424e1578e229e3f045c671894b013a091c3368f1f0c31424602b800ea11f1f0c1ad503b906633d275cc1631d713c9e0f389cf1415045e123866d013a09b41fe83eb19c6045c788807f119e04ec30c85571e4e1f947b5c6c91ed616e2793c2470cda027430c861504da42d42b6854b0e861bb463b87488c6b0aec793411799c6091c336809d0c2a045c1638f02822f091c3368ce304da0fac7d0813b10a60ff41fb80f10c6a1f940418117216118d60788853127e18d27d0cce3119d368615d903a99c7091c3874c438a0611a423a8acb16ce293447c8363046e310c1d14ccd869a0d3c18682e117a119c600d82608c1734e452685611595091e6d0826d048e182c200867119ea31dc4b1909e8c173684123826d0c16338c66683e110ce423c2758c1117fe2314790c903126d33363058f211b42091c66690912126429c7f08fa0a127091c3908da11e4202742568903123e304445188c518ee425c49b861708b22c4477b809906b542461368ccd07e636841238ce30c16429c847c7151206426485088a3212e17747fac8c30f0d3e866eb8ac3176d33361238ce304da100c6158ce31e423684851813b010606044d98c4f135e06fc7fa85030e5e0e8c1468235199a1b142408e8c999b338c1368f211b42091c851813b010606044d781bf1fea1cbc1d185031f42322457b8a7d13663434201860b013a1c5427484d70a8a2a7420c846908ea23146818c7b212e1aa430b875d0aae33347774ff59f42338c1368da1048e100c7fa50759ba215aa7fac4e912063f2484a4fa19b42091c30590a69ef313f418483be99c7182c7908da1048e428c13683fd07d64244041813b0d8a06044d789b3191206fc6278af7211e338c272460b92c6182a7abc75104923d5a305c24709ca368412390a304da0fac09d8f2107fa020c1fb860b01e206044d889af136632246bd81bf189e28646868af71ef23e8429687511f0b240c3a4460b92c63684433826d1112091c8518f21013a0ff43f2808302761b0c0c089b31a1a16e42ab9092848f091c305867119e93dee31385b08c17257430546139f92317a305d0751e42091c6d0809d04da0fdc1fe83eb010604ec30586130d8a06044d789b3191206fc6788c4f1a1a2bdc4aa8f7b1f0a1cbc65e875d1fea16cc862c62d20e7155c2e586169f0b380c296875118bd3dee09d80830302322457b89b31a1a313c4d78c7313622ef4362870101e23d6479a875d1eaa3dec393840f08de0c243418213206611241b283b68c27255430984dd1952336e64c88c5121b317c37489368c2704ec04181811366322457b8955095628644d78cf118e626c46bd8bbd0e0203c483982650566069c3098cdb0eba1aa435586b71e1208c44bd84350a6a07a4279800f121a12fc008880d0b9618b42d28cfb1bfb0b7420f834e99b714b4392890b0e91184e25582b30276020c0c089b1177a1c040788265034e0984119852d19122bdc309875d0d5208c44bd853503d205b438bc7510545184e041813b0e0214b4159818113622ef40788261046635ec40b8265136634344d78c730e4a1c9c3ac8df50e92430c15188c3098605b43c384f301661e2420d8c030aae34d42d990030c4e278c7c288928c1704ec04186f50c261b140c08c8915ee1d74392872f0c15184e38b813b010606046448af7135e33c463989b11af62ef407886df20e6182e3718dfc848f09b4305895d048d112e35b8aca848f36844338bf702763c8463b878904da2224419809d07ee0ff404186130d8a06044d789b319e2313c4aa90c50c2a18642e5879f0cee1c94397844b048e) (q (ReplayFast.packedGroup 6 0x17e65168a35037e315c145875d039e3fb20dec791185617e451a8c571a8206f22fccbc3013a06f43558d411a1e17e25e1c4b901862f0a2fcc391072602dc2fc882b10322f242d8858317a106f60de86b715961a0c526823b130d06f660789c903ca02743ae8af315fa35ec500828f017a2f2464f8bf9169229344e08cf3097206f434a889b185620ac1c94c0f948e08ec0034791813a1d64395872f09b209fc3328bd707da0fe43c880b7018641323c8cbc9193e2fe45a48a4d138233cc25c81bd076e28ec6bd869507261e4444d4a518a061fbe0a4828c8ce319c437186df188d19c613986f10dd6311a060c965013a1bfc69c806508ce19c44fc8a9715e603040d38c0f046230344a8895d0a861aa4145828712421c9439784d90252240c49a8d8100be3eca060c965013a1bfc69c80c10d6e15643ae89210b621c9439784d904be15ec5eb89f10c920fe455885cb01fa17fa338c09d0dfe34e45de825f177a027437f8d390ce1006e23a8469068a020c038807d010a0b2c4b287ef0596027415e86ff056234e400d826113e22ef45588af31a8233ec04e86b70d261d7449085ff0e4a1cbc26c8bd70b96062c32647ef85960af41588965013a1bfc69c80c10d6e156412f89ef177a343457985b10eba24842bd87250e5e13645eb818b0c9d030637f8d3912a225742a1825f13d627c45de81bf15622bcc6a08acb16ce29343418cab130e318414380c1017e180c52887ef11f1350639586ab0eb9318614582870e5602d45e24c0793e629fa26cc7310e5e2fda135c7b1069e0d2c220804b0b26211418d422b8d161a0a090c66f17e9041e3ff85d71e1e0dda067c0dd0e32304426c826704de1394615826b21aa301c0908c6112f608ac032898d039e116c0f5845f08c6033c08381831a8226bc0df90df12ca43841ec8c5f026e140c392828ea1c32fdc5dd81390e5e0a3a86fcbf50ee21c943a38139051e140c1ec83d110ce102433e80a49a83060c4d78951129e06fc3bb8d570cc1048660884d904ce09bc2728c2b04d61c6486a8c0709d6048422d84631a82254486ec94b0da543663308984a11b04ac64f4d418c6e258c4b2908c8c6f1d0c303c903188d048660681210da6252c3a1890317ea1bcc49a86370c0e034440285e692671d1414f4121804e263406e90d9024225440328183135e31cc4b188c50daa11946cc83070156240c11e8edf181224dc6a08137077e211463b4121804e258c4a889650daa0274090890301a21bcc499874d21b719ec67a50d98e4625447e44c0781ba119c54e845308ae115424a8451180e04a486c82a112c61d1286cc17f191229f42a2896112c6252c5dd8c12980f03743918c071a82151453e8c891bd9301e86c80cf070a252c60350d987b20f4420490d79296219a86acc1104d6139413784d901fe349c2a081ed181a2a744b08963129619e486450d39af60e5a868c8cd126d43362188109074e0dec1be800f0f0e15cc601504b87fa223214ec45f05390a468258291219a153486850cd9bb60a44866854f209643464af90cf929a3bfa866c95f1329412e6ed8291129a14a43a88903188e231436d82b320963a8a865c5bd0c29431e29483e9056e15521e1c06518190a463a284e31bb60aec14884e50a520f0c0e7845503d6118c4b6871107d21dc43b980f100fe1aa473589b31aa2313c50c8d0d167a083c10981ad090e1b3c60287e30b6e3c542bd8ed902ce195415188250dde221c41986509db320a45658b2994262ca21e1cddb0576137c29482a505421c44378877107863b62148c3e305210f0e15d8ddb09a614a44a38ba9132a0f0c23290a391c2247a76cc2bb0a5224f46238c33078e3b6284dc22320f71c443b8504b8e92094c1e382a4a0471a3c10a4fbf8d5e1aec5654fbd88c21f0443d4fa1857612741514f398cfa12743b84f198e8a1dc278ac8351026221a4c8c2130ce6113402389909d871bec4b84dbd9aa22cf444344cb890e01fc36381830426313c4d940d981b2132a691c48700fe0d347de818299c71c9c3ae4cd38fca020c2dc4ad99a7a0d5a1e5c3cb06b1269e0ae8ec29327057c84d48cf819641a400481208cdb01d416f8fbf02f90a662eb860284db3acc5874247951215a208bc6cf1e250276123866d19ea091c336811719c60a64864826d07fe3c640428f6307da233c0a4809d0c32155c1fc840117ea0b1428184810a8a29dc6398a7f106631dc73f83bd1ef21e241b283631bd6370c07b81a913250a66123866d022e3d8c13683ed1f4205244298ce32046100428183ff013a18542e5904b09020a642a2473d99e218c208bc117048e19b466987c48cd312041a74117848e19b467a8fa10cd209b4123866d19c6334c39e8139022e02040c089b31a1a26bc678809d0c2a172c30c8ad90a0620cc63b862f0f123c542d289a707e6120466b49a7810233dc0c089b31a1a26bc6398367134d045e123866d19c6045c6698ae98da63c4a56cc2470cda338c6698bf50aa209b2334ccd30cd11cf666982470cda1f1408b82470cda338c669874b0eda30a45fa8fa10d9e04ec0c08c8914fa26cc68689af19e21aa471282bb013a185430c85cb0aae16cc2dc8cf50afa15fc63b86770f121cf46918ae915b21f9a669ccd3048e19b408b90a319c602744a2907a99a7091c3368fa119c6027409d885319a6) (ReplayFast.packedGroup 6 0xfa404282c900ca376c876838f033a09bc0f68102871f04a403e8071067e0d1413884450106006c23385a71d0a0fd453289591bb610f41f4884506722ed4443894d12be204c40f88c51e0229c41b2838f17920efc5a98bd1147a29042bf8abf0d3d29c61dd8a3b147a29046bd8abf072203945e48b5317a215fc34fcad30c661a7c45e438f80fa01c41a28271088a020c00d84670b4e3a141fa8a6512b2376c4af894d118a10f41f4833906ca0d8c5e48a7117a214643d3838f0656073c2324bb58036020c23385a71d0a0fa4222884514ca0fd4138833900e201f459f8b33167a26746788c57077e0eec1b2836306ce2ed45e48a71087a14643968f0d0c61169e2d38a65888a09c400d871792b213922d3c4670106006c04282c914ca43bc0e7844504e20d1419c807100fa3ecc32c895921ea41e41c7c8450e5e05241c78ac115fa2cfc3198631110e15f42d3857f0fe2207c761875c871f0524397884513ea28044ce82891f360eec11a8d3906ce3c345e48987083e18c45458abb19e234345998887103e0e3c5e882650afe1bec3ad8716a1eb0b2487b4fb3888a09c44ac8083003602145328271088a0cfc87a907908ce020c00d8085059243bc13886ff088a209419f807100fa03f46ed839b087a28d44f98fb304c243e620f8d38a1eb119c16490ef01fa1bfc4128ddb073607ac51a8c571a813ece4f98ab304ba342c3024a65803609c42228a651d1325646ed4a6580ca119c042808300360b24606843304e21114532854707d225344af8959118a13944818465039a24dc00487bf065529961648c0d0aaa10cc4a68ca8888b09c4042808300360b2419f807100fa0194233809d0802155425e8e850cca1114606826f0866066c6548dd50832148c0b98e891fa1111623382c900ca073c8778c65083610cc26f84dd04621c0441680fd0d520e6c5188a351566180c30285e11c9e173c2d1872717921a9c53284451166122a742c08501060b242aa80651d0a068c1378c6508b60a5c02b84331f6509be6068433005e07341374271810a020c00d82c9068a0ce419f806508ce09c4606822f0da611c423e90f50cf21004742802f1d1209ba87ac065010a020c164822f0da643d41fa8947209143d6042806501060b2411786d300e201f487a86630cde209487c8b35167e35ec4ce894721fe431c6308392a1eb021487a86d2a1e71d141524271810a006c1a28339067e119c13886d308e211f404282190da6020c164806521de43cc86391010cf210044b682970345440603e8071010a1b4c041910121eb251c87a510198c2198c3378845104a221c59a8d7b072543ce0418085059243bc038807d00ca43cc4a390f50cc619bc41290f9167e267487fd0fb07d243f65f08554a1f731840a48845077543e616488f112a643de1f48ecea1eb021404182c917ea254c38850f3859219e420085550346116c02b8fb2a1e31c0c5e250ef87ea136c6324271810a020c00d82c9068a0cfc0328467046209c40e281c918ca0fa420083f521c6198c33790ed908a3fb641280fd1fda221a632cc650aa943ae3a282a2a1c743946f24c6588b63192733c46318f509c6042808300360b240328467046210cc042808300360b240328e670e263cf4272808500ca020c00d8e670592119c11889410106021433c84011d0a09c46f24e678592119c0e6823091631ac42be88b114cd006e241801b1cce021404190e321d31b4c873c6791fca439636f8774a1c702144ad86d30e223dea86fcab3167943564ad904ca09f34e412f504d8e22378a7fcc71b1bc53fb67c18b349fcb19e43bb4f7b929e3cf63a187709ccf259405e4d8f8ea23f241514aeb83d641b238bc56b0b6106f61ef8cb48183040473340bd8182006c23a848308d20ce419f808300e201f40428065037a17ec05e823312a2257438b83f90dca3f9239fc4e903991c5e04e80fd04c227c4519839106c231841f6815710ce14ec1ea40bd8a8602f20c2cbbd17ba09942ff8559038102f6032808500fa01c4041833f067211a423a801b018217ec0de809d068a061407e871718c20e445168a31146a31cc68689f318ae0edc1dc826504c2254405e8c9f1a0e363c57586810d261d747bd873e8e2f055c4a8853b0e2d061603283f9030a055c65a8101021a003c79e81e90e461d44297894509d106164ae83f902e213a44a889030ea20fe47e482a30e92052c605818518ee216417e8db0981f07ac44845fb92ba25447ab41bd813a1bd437f86fd04923d5c0de874f019e1bd4615809d04e607146088c0b03d6066c39183ed09ea214c63085fb077106f60de8273038a304460581eb053d06f6693810b1e790306042807d00e211a424184750036020c1a280c106720cfc0de86f512a225744b285431856240c04e8c11118a17e463b8b8b126e1d3429b8149181e31861b1904e981f0edc2fdca3b1af60e442fd83928bf3228c48f44bb8afa18b20dec08500fa01c4234848308ea006c041834506720cfc4b2846700ca03044ae8543037a12ec39784d90cca33d225dc95112ba30ac2fc8c0f17922d9c5268719013a31841b183931032304448188f9123e12ec45189f9171629443a64c6187da3f92607c09d01d20e441cd8369018e0db405f83651056222c4c0828d07da219c4fe8bd7157a3fe43324791948e001c1b480e90721))) (q (q (ReplayFast.packedGroup 6 0x82c0bd89b119122ef457b826504121d72105c20b040a2e443ae498f8402119c01282d30aaa2f8429189431bb51e5e57b875c87332fdc103c65d19e908064c78025013a03cc37f820113aa27645de8c8904c22a047698067073108064c78025013a03cc37f8201000207440988067042608340bd86bb0d5e06ac4d88bbd17ba2dac1308237159631e45b38a4d150a10f46ed8bad105a18142b4877b0f2e250c47f89168403263c01282d3013a03cc37f8ed700fe01cc1fe82071dc23d0413089eb177a06fc579875d0d8e08042548e7305153d0637f8235193e0e64579875d0d764052770c3fd0e5e34ea1ccc23512e62a145e48a29046e03cc37f8bbd1af62f741328f55035634e421e8ddb175a20b46f686050ad21dec3cd83770731081e4d88c89177a2bdc1308265046a081c5fd872b0eb93b5e4c78025013a03cc37f8ed313622ef41308265046a08dc74686af17f53b4e0bd8b8718fb04dc09c8a5990d219745eb498f804a027407986ff01021b1446b821504263d140d581d303a234e413089f1177a3224579817b05061d7246bc6c5010203cc37f89d513b2313c5de8c8915ea3b840bd875d1a8204c413f8bfb04b91fbe6818b808d2b01bc746458d835a1a5213bc4011949032e118822f019600bc8484025804a252413b408b834606840458d2682ab2d3c693808b02aa068a1e0c4f50fde2f8213bc401111a00942c68c770f1222cc3328867029220cc0128401194a1b0c1e08277013a31f457e8af715ea277455e8d1b131e18c467e85cf0b9a1bdc2ac877f130e06c403d8a5911ae085263ec75d0dfe3912459c4011991163620082c91f190f0620083c084ef09dc164802508023e344a4802487831cbc26c866517ad09de012895509c60094200809d09ca376c21e8e8501fa1bfc363872f0eba2bcc5788bbd1eaa3d641308265046e06ac6818d390d0607442c688b314cd0096200809d2202329439785a318fa0f04012857f1da61b1413b875d15ee2af47d281490a393b4e39782c9220a43d47698149109e138c31980fd157233c45de8af104ca1d740d386a908b500961e084e3013a10042d18ca5220231f439783c11dae3d043ae8af71f6609dc4c7802520f312a47ea8dda9f67027476b882b18fa03f420085a3194a440439783c11e821d7457b8abd15fa28045798bdd177a441487a8ed309ea0524429828d051e18cc67e8265009206dc87b4f418d561adc2718819105625c276bc3c118fa027420085a3194a440476b86a90d561b14164910508b6138c0d380fd171e2e7c1324ed7878231f404e85a322021cbc3ae8af315ee2f7455e8401194a440404e8fb31c9e03f427143c198fa027420085a322021cbc6528ed70d8a09dc1e0875d15ee263c7a08b8d20f1209e41388150efd41e604e872f0d8a1d7457b898f1e8215244a18cd09e831cbc362875d15e62f745de8af101fa20b47a08a9b1c9e15f40ea87ab14cd3b5e39782c9220a3b5c3ae86a91286116c2198ca89daf12f427a872f15e62bf45de8bdd140241e45d6841901fa20b420d826104ca18142ae85591dae33ec0a28e9ea0f3250c2934c7d88020b0c44bcfd11c390f0613b84f508023294880809d00ca0214254904b06ba20cc18383cf0782168e37e86ff09c90f060a4806f00f61b14397875d15fa2bdc57a8a01133a2af41468ea5051e0f04319863103f2074c06185a30afe17345e18c9f130e1dfc679889714b109de20088b52202329439786c5013a1bfc3ae8af7131e09dc5d684e31616153c36c8c7b12862312632c57d03aa299a4c7cabd1f6522d61618e1a84ef100465286c522021cbc04e80fd0dfe1d745798af715e22ef455e8025209620cc7ac826104ca08d40d58fa71a7215f40ea863314ce052445a8656804b100465286c522021cbc04e86ff0eba2bdc57e80fd04ee021487c855d004909de87f91010e5e100465286ff01fa09dc3ae86a90d8a0b24255910508b6069c219826518ca27c4117907900ca0b7c2ae898e88b712ac4bd823100a2116c0fa4277a2021cbc2008ca50dfe03f45798af7177a2f7455e8277220a098413290f70aba06dc302882d105643d47698853029231f287bc235097a1cbc37f8c9f1dae106c0dc841919e6148c2be81491f493b5e11a8c9f138203f469c81c1087a43da13bcafd140227745798bbd0e5e1bfc07e80850d8a3cd47a282131dae09dc13050ffa2021cbc2008ca50dfe13d488286c521fe1d72882c2c9220712ac2aa50ff95fa27745798bbd0dfe03f404286c5042609e413050f995621cbc37f846721fe13d42aa82c921f21b145de8af30eb944062008e84a1ff1bfc558907915e62ef487cc0fd04c209947f68235083e10f42378d0721ef376c340882d0bc141e651f8ab10dfe03f46a0875d0bc21b14416882b21ea3b4c4299001829237aa7f6c26121f209927d9c581028a3e92770c12b01c605ea761c13703013a163328cc895a71b4c63d475587ee1d52532c1410b9e18c21c7c519082229ba138c95f1769006e5698a65071e1114138801b129a25645dac7151dc12b4e222895f04e12996222827112be111413880830036119c2d38e8507ea0cfc1f48a65068a3fb44ac8843106639a41c7c01b08ce169c7428547071d29c6800828e8d3f104c22d8da2871f0cfc1a28271088a020c00d84670b4e3a141fa8a6512b2) (ReplayFast.packedGroup 6 0x20641cb498f87fa3a3a1e0ce45013a00941e0829901b60afc3aa8ded136628644d781bf13622f746bd8af90d5212ac2728def0dfa20b47078e110c0a263c1cc80830b56223c2878309050e110c1a6498f804a0f0414c80db057e1d5404e8ded136235ec35484e5105a38442558def1c1e26bc0df8af90e5e0a34341850f1a050f0657c86a90532036c01286c7131e1cbc6f689b1135e35ec0df828d0782143c28486831a06138404e8ed709522ea47078fe1120a42244744f7f914631da76bc09d1bde31ec7f08e0f111d2be6354829901b6009404e90591c8a2be44c7872f1bda26bc4d981bf19e23f8c50c828f2096223428784b700fe0fdc70c862d1b2e1ec41da884b20ba119c23d8c7b1a063f847bf8ed6a0bb0d341a3878f05ba347a7f1c09d037e33c41478677096e386276bc09d07ee2e1c41689b11af62f747f14af981b6009404e82bf1c3a1d5476b89b11af62f7427286fd105a384430180c515f1391606d8e44a0b3036c722802501b60a647e5827b013a41642548ba9095601fc76184b303a2263c36289b1135e38645ee8cf10c0617fc3168d970fda1e4c3d88978a0b31aa480acefd19313f8e7088e190c053f2e2d1809c9ecf27340f24f09818612e457c4ee185c220ac1ca49b587ee26d26fec83310a6081a6e5c0db09c135263ae89b993722bf214cc0db1fa1080632e8f6681b7009404e86ff01e60a64398820101b605fc4d88c89177a2bdc63ec75d0d12099252cc3f71a75036e06d8025026e04e41f58a588d9b04c4846420181b60a641008025013a03cc37f86cd1292036c14c820109561b5465f84451286228a366c731026e14540bf89af191206fc57b828f0eba1a6c4a48a550d9911161f58fca81b7036c22282990e620804012809d01e61bfc0418c7d030626c44d98c89177a35ec50c8af71ce61d746a086b704ca33ec16e841f1bfa09841cd83470fba08d440c8a43112531f67c5829882df1a042ac8cce81b73b84271809d01b61574222802500ea000c14c80f30dfe060c16f89b1135e32244c58bbd1af62f746398af7036e06d473986051a822064415816f112733cc1c885c5944e0dda0b7c1370a2a416444940db9dc21114012807500220a643988201013a03cc37f8c7d135e32240df8cf115ee1d743548949095632fc451857909c6049c2e2888d19ea0fac32e81370a2a372c429816f19ee18cc1198d9706c215ec2e580da8b8b1cc441982511736365c09c8dcb1a9205bc2e5863304660d842bd80db81b6010c2e24c7d9dae31f40bd4ee192860a62729c55d0b7122c60f088b0888b0a644a184449abf08d40798d0b19e6417464f47a3886e07323cbc23d1759111610084a707fa0a643d1904b088a394c36a87bf18f6118443d444587fa1e8c664904b05321cc4012809d01e61bfc33d8251088a228c6448f090f2d1e8e4a48298888b37b443442998402009404e80f305321aa422283fd094e33247f18def0d86357c32e8ee10a560d7c32b888d1a421e8c6f688330b8a42e44d74fe387fa1aa435c8d5f11ad37be1fe904b1a423f8c433447d91463482222c2990d520804012809d01e61bfc22284ab202a42441cc872f0272358c65f8c7b136226bc4628bbd1af62f745b58cf11ce643d46f78d970c0618b43f6882d10561ec423e4def8d5212ac65f8895013a1bfc2e68def114631dc2558b949bdf20b430282650736245c3428def1ad143d66548931087622342a58c5aa123009480a809d01e6020c0c189b11af62ef414c86b70d56111410086ff0d062b2c4e28b7f12d220b41328d690735041e0638106a02b080422284ab05323f0e35486b89f57164c2ad85b493a327440f28d031f4b08dc14346b995da31ea222cfc3004a0a6436184451992197409c86b90d5a027407986ff02fe26c44d98bbd143239cc46c88dd0cda1a0c7698069215a0d341878d02888b0a6435c86ad004a027407986ff07ee0fac76b89b113662ef450c88d9088a01a403a86831da73f1c4c344459ce61ae43568eb3215a223a14cc201004a027407986ff088a3b4c7d283fd07ee0fac76b89b1136632245de8d7b17ba28646868af70eba350439782990fca334c2ac8c9b1f550a66041809d01e60a627d9cbf711193eae2ac808301e60d3c1a68d690616342c12e4ed3804a027407986ff1da6332432e872f1f561d72769c025013a03cc37f8ed719122bdc635c75d08e31cbc1cc44458402009404e80f30dfe3b4c3ae872b0e5e3e941fe83f707d63b5c4d889b3177a35ec5ee8d0d07320274079844508e20a6614c85590c0a16e4416882b10321f4423ecc6b12d10a6604e80f31596295c5bf8aa312d220b440b8e37053111c6079847d08e2334c2ac855d0d063d04681823704b93e9604e86ff1da61d747c6c4d911193d0620f8cfa9da7009404e80f315fa33647698ed79bda0faa769cafd19b2009404e80f31bda3eb246bc88d06be0bdc63b420b81e601dc035897315fe26ec55185d70309080610584d9004a0274079904b040227c46448e6a8403082c398872f131e13643958201004a027407986ff209611bc03f847b0732235c5c881ad0d06340c739c23704c12e4612e827b041d263e362839884170804012809d01e61bfc10583fd07d62e1c237847b026e26bc64481bf15ee0e8c3ae8fbf1499082e1008025013a03cc37f898f026e)) (q (ReplayFast.packedGroup 6 0x467d433f81e204e40bf89af037e26c46bd807500d20cfc69c8791051a0a1c4e4873503c91a3e078813902fe256c4b089b1135e32246a886d3177a35ec0df8a7d167a1a3c6db85450f96221c412871b15b6006c03a80690cce34e43b6872505192b6e09c895b01e205fc6a88b3d13622ef46bd868f135e06fc6db87cb110e209438d89610da6253c56d86671e2544464098837110d415640f905495b704e40c089b31a1a26bc0df89b11af62ef43f180f10d1e36dc2bf8a4b0b6e16d439a868514aa2b6c3654db797a2260444582371ce60a3412d87351b6d1a3e41e888117a226041cb839b09da222c25c82df1ce6096c34781c0a21f0ad4886c74b0ee1323620b8c8c9ed315fc7b44b13821e19ac589460b846e182a885c7310e5e21da884c5c703263322883d02b00ba0d6287fc6e50de217e2264c4c90de543e637e882d0c0943de07984e08b7738fc13045718cba0fdc87b90f90daa0e64103825110c215c487f85970b7543fe36a865d0b821e7c6ba88e9093221ea87cc39912960fda217c741085d424624e9090a1ef0fdc2b8820717ee09444a2894b11461b3c4748cbf08ae2f8e21484ae8b7725145f145718cba33d41fb895117ed009e2dd8d3b07ee15c401345bb804e00ac2dd90f69b4f0ff46d350f78732254427250bf99e628e42b4500f85560ffc047457192a20e6204bc1d100da0c2c0a1804c8057009c2b8865d20ee00ac04b865d02b2009c4a888a89fc701b41a348a988020adc0d1485b9e86384412145719be60e62015c02b0016010c013865d19ea0e6412889490ae242fa015c027013a03f437f80110cba16ec67a8399199220cc434825110b625244a887890ae2228c1fe87a51cd600ac6dc89b1135e32243548bbd18e62bdc3ae89270e5237ac096c133025a3e9a2ddc02705ff250c1cc420192ba11c2013cfe3001619741038bf710d2094442d86430f1215c417f82010a2a22a480780271c2e24fc4c282d10aa23322013c09d01e604dc419801100160194048802b004e16ec0bc89af18e637ac6d883f705a21dd2807c2070cba3f8c321900f0b764056389876ca01f081c32e82510ae22fdc70b8ecd12960b1a454c20704a215c432e80971c2e3f8c3218bf71152252c1674a59923e130c27742018cba081c12885711fc6190c5fb8201012e0ae470b88a9927e2612100c65d0016081c128857105fe08041578ecc885f1c4c3b742ff80861b442e44201840e3f8c3218bf70b2a197487b8201128a2962100c65d1fc616541038bf710d2190c87b820105fe1b3c2f4840319910bfe32e8fe30b2a081c5fb82510c8643dc005809d0246080403f870901e615c43238487129617a415d8da10b761b9421782a305fe3752217c5c900761aa40d3900f04c9080610382510ae2002c32e809d01220bec70b820102464052100c3f304021e9421788a8a1ef00244c282bb17c6252c36750f58e221db285cc9e90485424615a87749fe33fc42eb508d87c22f5a747c71304923a3a844c7410cba2e4c3b682d10e2541663769097126a233280ac03b0f4a10ec4544fe38cba33d47f1865d1cb21b3c5fb893f0e822614664894b0aa13f8e32e820717ee09442b885c30056250c3d2894911453f4601b80290b853f2e07a8c2a9daf258c2384e8f855e09ca72cc5c7005a1702722c0091a4e071415e82729be725442384dcb8ab2156c4b84d4980e23a4a022c62b0c6201142c84c6b846e2b2c5b388fe913f383c5e5889e965b29346e18bc901f60e6a4dcc07501de060a238c471004a04dc09c89b590d225fe1f5888c8d5b250c4c7466d87d63eb2238c29907d6036c4468fd110cd0f0603f8ec28533009404e829901ea372a14cc0db004a027414c866d07821bdc23886b70ab21ab40418081057e263a356c17b136226cc6448bdd1a1a2bdc2ff86050b6616e43ae87f10f161eb43978bd1154e2a4475b85d688e3027433683c10dee0a6401286ad0d76352414c84708d5b027437b80db004a0afc3aa8ded136232245ee8af718d61bdc3428605105a1392336c29901b61cac7e5866d0eba1aa435786ad09564052336c9b900490f0614c8025013a19b459683c100fe0204033807307fa332432e888d19e6327c2e786771aca2b021e0cb2d0cda0f0414c8025013a05ec4d889af136632246bd81bf18e6313c57b8cbd0eba1bf44da8cf30d0629545088b7912d225fc681850906c60a3414783bd076e08ec0e887b306320e4416f8c9e92ff11fc10a81af08460e441b2897e965b19b41e0829901b60094392872f09b233cc341904b138a2a3c04e807f1d8626c44d789b31af631cc6278a191a1a2be45968d030a1237cc1cc8e450b6e16e4709855d041e074464f85930f622fca722c33b111a0edc1b183f69be708541098e1303a2333c1cc4b2d813a106c23d8ca9042a317c211834f073222343f283f71c1e3f8257cc46f1cb119b614c80db004a0afc3aa898f1bda26c44d78d7b037e31cc57c8683165a340c287866c965b036c15f898f0eaa027470784e48cdb0a647e5809d004a036c1e082bf0eaa37b44d781bf19122bdc7228cf3165a28e43978c7313622f744c78309077e0edc1b283671e1237cc42a82870bfe1de43d481dd08862fe433685689c8b168c3ae4af9881e10342848af91d560a3a57cc50906c60edc1de87b3013a1cbc6798b2d10aa) (ReplayFast.packedGroup 6 0x313c1df8f6d03a20a1c0bb820ea2933bf420c4d99908a04e448f88a309ae1e1c5db87a717721aa46148cc719ee26cc6a88d0d167a16e42db88f10f2616043f98b06849f1c6c480891f09ae1d0c2ee86f30c2e093c0058ef68d7b1d0c62344f189d22ffc1ed84d7176e106411e88c506ae0d7417a86bd1b3202a21bcc3a706f213c2661c6551985451e3a3902c90ff210443f4cc38e36330a866c3db074e0de45db8357047a0c7c8668418a27b40942ea4f0181e602744b083869ca313e427f888a90ff1ce46cb46bd85ee0bcc17a86bd001e1c3c58885df0c2d1af65ff8873063a0f6c02c837d06f21e1c20c88c9092a3c022bbc6bd0d622b2a1cfc70715950e1e078911909c644f42bb83870f2e0fbc7248e571ca20e7c3c2837d175a153c2a483d110fe11948a2cf0103e10e7e07884e30aee0e1c724854f01e20e7c5d6514383a20a3a7c4cd1b13f90e7e078911909c615dc1c387971cae148c7c4839f0f0d3e2607884e30aee0e1c3cb83ef1f110e7e5d683ef22860e7c1e987bb1b3607c4232514387de0d5a728c79707de2f848a1887307a61d0c1be8c5f1ca21e1a8a1ce490f2e0fbc17b854f06ad45065f5862ea27f1cd42be8d16a27b0e1c078911909c615dc695ce5709521e5c1f78d2b06ae0d7417982f5015236ac027839f07a134ae25486cf197e12a41f784e306ae34ac89ac2f7115941261de83bf06ea289442e831515fd0e1e079911901ba03c42718577070e412489a91398e8644f289ac0f301e202744a984e2a11b250404e504981e6027407890219282138a58acd37050d2c26513888a8d3f283c18c4387813a138c1c3880712822c541f7874716123b7443582f7074e1a7c6d84b099612339258ac09d1066210c672874716131524584480792a602721c3d08d013a0fbc2718bad09b60e1c1d382f7162a123c04e8845026e0fbc27187eb12a641248108181135e06fc6398cf1077e409c1838ca9118a119438781cf0c2a0a3c40288070ebd40860408c292041412604e8845026e13d428a90490102060438789af0c2a33c42e58805100e1d7c3184b158f0e254c5d6848f118d0e1e267809d108a1a7c1c3880b16294236271809d12a625045d6848f19ca1dac77e469f86c204dc1f7800b06fe126c84682cd2092155428a8bad0d3e019467b508d86fe126c1b083ef010207dc0c089af18e60eec1cf830706a915de079809d12a615da83ac6f50ed9397e1788c01941a1dfa573cd2f15951a5e2da85b70d0a15aa2bbc0f3013a250488c80eb01e2037c07980dd0d2e1d0c89e8b8d1802027483a8a4f1aa22cf44d98a19135e33c40df80830fc60e8c5738e5f110e23c4419883f107219547e187890e1e15da7e1ca691486280c8974e5f9036203c521834d225e11bc23d911c95cf027475891350c6623c42c0857f1036203c5834697a23203cc07580f101be03743928697227e1c94233913d20ea01fc237847b1cbe291c5268ae71792074489c89b31f860c2c6004fc393361a742c0873a9cbf119c3929075046e30042848e5f149e44f272fc9b1135e2ef40df828703a207540fd89871cbd30067258be1175a2314623870f18f61bb43b586148d2f03cc07891190e4a41d407580df0d2e12cc5d48c0100fe42340e891391366313c7e18212a11b1c9483a8c0100fe08dc206840f013a25cc0038a03141e44f452787e3136628641a6834f05e21de418d850900fe293c3f189af136635440df8a191a1a2cf4143834d069e0754178881b1ba223c421f85b49cbf1a0c383825e98031034392809d059a3ac472b8c010e6a44d42848a4f0fc6020c8468b2b135e0dc418581bf18e6397a34bc0f322321c9434b913f859a1b4c823c70f0ee11a5e07991190e4a41d407580df208e261c34b5075825204e48938655207d1a5e392913d00fe293c4d98c4f1d1a1a5c35f8682a08f01fc079809d223203ac06f81d1227226cc6278a191a1a08340d681ab227e1f8c1a6804b208e16d45429074a27f1c9489ec66722771c3c59d513982622b3603f81808d0f1a1c3428acca26f0edc1df87f906e944d604e88451d6144ce4b2809ca263256404e4f0b8f5a01045834ead9e163ab2897c34d06961074178512d918a24da895c8c52253135c20c5127827204dc43b5125809218ca891c0f109c5448645188e884af1d7412b8288a23f0a3422481e4a23b2824445443f8f6e012c21f511b918a241420c511981e603c404e8965222f2564271511597f6083a846c137030233dc4d78839037e31cc6478e5f95fe001c51289c91cbe34e47fdc1e5050d397e20783091cbd2f0e1df83bd06120c2c5e1836f1ff60a1a71ec26504c208d411b8cf3037206dc4458a430a1e0efa67dc8410e7218ca56dc86721191fb6349802119f51a3e24184810da50cfe09c80f1067e12046298e3a867f03c409c833f02fe25944d88c891aa235ec53e8b3d20aa151434788131c7a444219fc0f1027202740bf89b1135e32245de8d7b17ba06fc53e854509060cfc56d828d051e08d411b8d031116293451389cf222a077c3518dc3165a292c1c8882b0fda0ddc4288db6a22b02740bf8c8915ee26cc68689b1177a1a0c0f287050092099452586930d1220cc3ae85b32227244467a4adb813a1cbc39c87350f2208dc6818b810d06259c382882d0c0a1a4c132479184c20a1c12d87051956)))) (q (q (ReplayFast.packedGroup 6 0xef41df89e11cee3c3c143828f0e6e3b6a787cd371e1e1c143f987ff0c053b6e28a8137108625344a087b50d4a05fc4d78c73077a12e41df83871772278473b81bf0f5e26cc62789b117ba00046aa828f0e4a3b6c7b987f30ffe2d4c3008603010216ac7e0c255041d3dce42e8bd120922a8c56588250bae1c143014edb903a1f543c686cf0cb641d43024e77908604dc28a817f135e31cc1df87af077a06fc4d88bdd0002253476d8e770e6e2b7c7878287097209044f189e510ba2a9440e878d0bae1802787c7af03a2074c5e48f6d1e031f5c5e84adf8fe61ffc30086030d16295c56f870c9db7000428a81370e7239de14684b9187927864a089e1145f253c27149e1870e210c09b8515129a25043da86a502fe26bc63983bf0f5e0ef44d98c4f037e2ee400083671cee27847fb828f081607444428a2f1ed9278638d87af0e4a1cdc39c89e10caa02043ea8cdd0eda2f4467986a9179206b4023820e9cef145409b8843129a25043da86a502fe26bc63989db0e3606fc5dc8001187a37c44a782c68d4b250412786a49be31c9439c86550ee52ee64a088430a2a04dc5dc83bd148235440bf80e10abd2ee64a7836520412dce535869e96a7196c571c71116750e1e4a689410f6a00044218515026e0e1c443894f1022209440e8bb902fe26c44d78bbd037e31cc1de83bf16e602c40618bf30e4a1cdc39c828716a6113432d8b9316760b1c5718d99835a42f25b9c515077a412425c84e1050e09843828d3696a7020442181370a2a05fc4d78c73077e0ef44d98d0d037e26c45de881d1022253400280b101861c9439b828714461aa435f81fd19e6260457187710f6e0b1c2da85f504b92b8e37a825d0e3d288e33985b714d62a342c94387929a25043da80011086145409b871b070e02044438ec319ee253c4d789b30fe606fc6398cf11a1a0efc51186550bb2183c2ab85b50b721acc2718365087d288e00088430a2a04dc39c902710fe02c473f8f0c870f25344a0871b0f6a00044218515026e1b3c3338bb10eda1c944f08887129e0b1c1c38d63135e06fc6398cf11aaa0a341de887f03a208d43f98f0c93c31c6c33386cf1aed1fa65358b1b0fd11ed64a687b5129e0b323dac94f095625343da824f0da604dc0bf89af037e27844bd84331bd127864a68515026e073c147872511fb1dc44a087108f6b2504352c94f09c91a364a084e481d70b1c7664013888211341064001929a210c28a8137002626c44d789b31aa22ef45ee81bf18e6343459e83bd077e1a3439287370e721ed4143844d0d4a221c4a789471282288c0758003000223f44f08eb091fb000c47e89290ffe37c2511c7af00021c7c1638b931c3e1dc43f180770caa1aa418c855d1cee333a352c44d1a1a253c4a38941110a1a940778a230e3e0b1c5c9877100ee15748174a23800600044948cab13c32fec12d4929836e1c1412e47b58d1a09ec28a81371086004c4d78c73077a12e439c87370e4a26cc6868c4f13622f74001894d129e251c4a087b509c603b41b3892911fa175c5518aa914ae27a42b282410e0a1812494c00300021c6c758865500e61db470f86a9222a0b1a47ec6010c06157437a865b167522fe3ff83751e1e175a3dac4b9000622143f986a501de20941ba8a251452295c55389e70aca175c12087050bfd1a9638d8eb10caa17640398b3b0eda183c3548f728d1b210c09b8515002626bc63983bf077a354459e8b7319e206fc4d88bbd1366000c4a6828f051a113425c894f128e25044f088870fe6139407586a5125223f45b18b6516ce10445138aa515c606d41ba8825071a1754132887f0e161a2c3468eb112ee07fc4d446a58fe6113435287b5117e2d345118a6b103e0dd24f0c515002626bc09b81bf051a25044a3894f051e25344428843135e31cc1df87af077a12e422689b3189e2dcc00180011b321ff449486a51db622fc5a68b5316a2278452389cf142209040da81e5063203ac03f8f35066e1a144bb4d99908626bc63983bf0f5e0ef425c8b73136235ec0008d990faa1f5c36783190952283c63d8ad7115e23f44944d998972000c0008843130229ac42e89e5141e2894120831906ea03ac7374013826e05fc0098ec2816302e406180b102fd2ee612784e492132afc3194907933a2b023afc9991481157e1278c2a89e313c4483878689e324245dc424f81e6027488c83871e02253c4ad871b049e045e3338116849f037407980f122323c0404e838712b6330c09c894f0e3613a407580df049e1f8c0418a4f135e26cc6448d51037e31cc6788a191a1a29f459e84f10abe13fc2a1834d0ebe3664593c5810afe3f023afcbff013a20cc41e875f164e16047e04b27a18a16d22afc4e917fe02743f18b27106620dc41e875f051a0a3c11b8ce10a8a11d42348d031a721a0c3bf85810abe16d23afc7250ebe446c62f4b27813a1f8c06e8887164e16046ccc62f20e616d2593c973000e280c5938a0f1b32452c18d87790efa20c28a5c4690a8936661a58795225d13c63f18503108a0ef41df88f11cfe0c343f98aff1f8628943c983750a8a16d420684810afa2f0a127c0dd01e603c488c8f01013a0e1c4ad8cc30272253c38d84e901d6037c2788503108a093c481891f1b32228c26b87c90f0e2edc20c8bb9087a1aa43698c29198e26bc4d981bf18e6) (q (ReplayFast.packedGroup 6 0x145409b824f148a05fc4d889af177a2f740df8c7319e20774146828f046a2f24509820b10a618cc1df857f089a0c62105c3870f6a291405c808104161d04843420b870e291433087b5017201ac03b8137013a093c0bf89af037e145404089b1177a2f746448a7d03ba0a3411a8c9f13820a3c6bd826504161a040f08d691fda151466a8c6f1d69082e1278387013a1ed409b817f13622ef413289af037e1454146823517ba01ac04080771aa6342c0dc86050bfe1fc410541dd813a1c9439b8739210e098411a8d0b130e18142ff8aa91ff502e61c3809d0f6a145409b80b9049e06044d889af13662ef40df8c731a1a0774207840d046e0e8c14387370e721e4411b809d03a23d4413d8cf3151e2e1466781fd04b52e162ad8bf917e60bb6424905a84f71c140d6825c83bb04dc28a80b9070e02743da8181135e06fc4d98d0d18e626c45ee8bbd148a093c81382ed03ba3abc39b827b050e07440e98f51149909ee39b87250cc2313c04e8515046a09ec8398a4d170a3d6c2ad8d0b0626266c1df858710922f427adc09d20ea18125c2c6f504aa2e141074eaf851a0a3c11a81d303aa41cc52641dd870e02e452282ed0cc2409c09b8515013a1ed40c089af037e322453e89b31a1a31cc4d88bdd177a093c7ad9089051a0a3c11a844303c20774226907317f20efc1db8a291092213c1ba8bd11056181437a85451d5d42263928737210e422413d8260a11302746868f5b0a2a0a1c11a90890c0618142ac8d0b19e60c4c55283bf1092175a844c23520ea1fb41325075813a17fc3f89074a10f198404e86f50e123ad486e876ca0eb198404e85cb0bae17bc551907506260efc4cd883320dd41d68018264a0e72a9c56587050ab218142ff8ffb8fe2175a7adc515149a340c4458aa7139e28445138f5b0e6e2b2c38285590c0a17fc3f885d7000a08d47fd4f5b8a2a0a3414782351eb60efc89b8849109e175c3bf902f8ab620ac3004f5b808e0c640f2869b0ce50bb609b851501720e1c3da8181135e06fc639873910a6355414683bf05da11347ad5027826e145405c83870f6a06044d781bf0816409c39c88531aaa3d6c176828ca04f14541c38a45026e06046448a7d204e3dcc1fe9020a04f0e1c522840b1eb6198481083fd1296251425690871ae93d6e3da8137030226bc6788c73037e145439c88531aaa18cc1df80490afe0c642be8f5aa0431984664478b85b60d5a05cc387013a1ed428a8137030226bc4d98c89037e31cc6278d0d14fa1e2c522866119662fbc7878f7320421c9439b90270172293423581d304262514354871f0ed902e64f38a911596156435f85b3199e001402480b8a04f248c4ed50218a2a0a3c0e881d303aa3d445098a4d06c6276c1db884f06313dce23b85449ea32a4456586bf02dd3c3e1608e209db70a1c25c80b89cef1ebc3db85b49abf12e43ff8ff104811e2e1c3809d0f6a04dc0c089af19e231cc0df85150e72214c6aa8d970c660a3467b83bf0b9e16042bf84b9089a429a176c09d049e05ec4d78cf10c6615f42c0823517f215fc6cb85cd1366343462789b103a62fec73b878b0b721afc4d08d5f1a6e2b2c1768a4c8f172f74127809d16361e3c3c58d5f0e0a393a58dca6b16361f9a73bc6c9142a3cdc68f4bb9979228a2571c9111965278638482648f6b04dc28a89e1049e05fc4d781bf19e231cc4d88bdd148a0e1c04e8ae3051a0a3c1d182351cee1ed44298d970c660ef41df85cd00921a8c5dc4e7793c204dc127817f135e06fc28a8387148a26c45ee8c7315c60a3411a828f19e235ec04e8e7710a6365c31983bf0b9a012435187b712f216444158a8d000e0bac1cd4e7793c204dc127817f135e06fc28a8387148a26c45ee8c7315c60a3411a83a3051e35ec5de89b31222027473b8cb319ea37f45e68251077a0efc3c48367008e0c346f5877f1b8601d468181b504ca25dc2fa8e6e9cef2784127813702fe322453e8387148a244428a894b128a1b3c2a28467210e32fa571c9110e4a1ce43da8e77129625145714e778e721cdc488809d0a2a32cc67a8dfd04a20ef41df878906ca0d9c1868a4317a22a9c56585d70e0a15942ff43ad86120eb45f8cdc307212ee63db83750b222a445144a45870e37ca4f0c3871be60e1c04e8515026e24444f0873910a62ee46598e770d9e251438f9095148a06044d781bf18e633c414783bf1b2e18cc02486a30f6e17342bd89790f123732522c09d00ca2fc42e380f50af605fc52286329cef0e1c4888bb9129632ce1fe8cc8977327844298739070e14546598911177132ce09b8ec319ee26bc05881bf18e633c4146828f1cfe0efc31984b9061a1a8c7a84bb980fe1c4c84a49e181d6252c76682c1070e03ac36790888f6b33542b88d3a8d4b29046a8817e870f251c00040b984820a1a000c0011086145409b87b5070e2cfc66c899d190e0efc18386a503a2074c05c817f07823b0c07180f51eda01940ff87790efa41242598bb70a8a0fbc1ae40b98f6a1a940e981d1108604dc28a8387167e26741df83bd166633c466c8001129a05fc06e824f01721c741e08ec31eda02043db8cfb05251a9642181370a2a0e1c59f899d077a280466c87b500020a1c25c80c3026e05fc761824f19650e1e3da80011086145409b8941070e2ee4352817f136226bc5ee81bf18e6) (ReplayFast.packedGroup 6 0x35ec4e583eb1f46217451280f50272020c0be89af19e226c46bd8d970b9e0ddc1c846a58e72211c2e68d9683cb37cc0f2813901ea05fc4d88d7b0d4a272e170882b07351a9609c80f502fe26bc0df8d5719e21ce445f86a51066365c31985cd0d4625e2426cdf30e7204e407a80b1109a06444bb85070d4a05fc4a589451736322436788a314fa32fc4c1c4670a890646041819092ef0fac4bb48bf9be604e407a80b100d205f44d788bf01ea04e4034817d135e33c40df87390d4a355c4199124917f0fac45f89779222332245fc3eb19e21ce47e247b5861e265a352cdf32226079609c87390a0e03d40bf89af037e35546448a7d03ca1512176c2df0aba25da0f2c1cf027203d40bf89af037e0a34678846708ea11a4240868f067e104452682c113c6273c6f3822f015600f40f2857d0482173c316416f816221a40b7820683bb24a42a28469149905be07a80831be62b2405888690cc203bc28380f5010602c4434866101de060c6448a7d02de04ac09889290a8a11a42088dc3165a28941c8881906ed06ee240854482df03d404180b110d219840778183135e06fc66b8bdd177a11d42348481149a10fc10540ef87d62f5a058c137070e1ed405c8083030229144d78c7301de02c433081bb02de40ec5e641bb8cc240ec4ed416f870e1ed405c8083148a02c433081370a2a03bc0b78365207633da0b7c3870f6a02e40418a4501621984352809d026e145407780f5030226cc6868c4f135e31cc0df89b117ba2ef40b787250e6e06ec81782ed0c0217fc41686f51d6a1db43b986a9058e3cd421f8a4c837705bc39b8725070e1ed405c8083148a02c433086a5013a04dc28a80ef01ea06044d98d0d143226bc63989b10b9606ec17681dd0fa233d44198cf706ce212681285d683bb077458742ed8aba15646f58acb05d907762da85b90af61aa4324877510660b341df8deb04120ccc4c541bb813a1e243ee855b04a241bc2da416f870e291405886612076145409b87b50172020c1c3809d030226bc0df828f051a02c407780f51366343463989b117ba2ef467b83bf06ce0c2c1868dc3037640bc6f58bd1170a10fc0b741bb97ba2ef46af85d7087e2a8c5268bd115fe156c0da898a81630e1c352809d026e14543da80b9010603bc07a8181135e33c463981bf136235ec4d9873910a639fc6cb86331ac2077414680b1179a370c2e6857d0afe342c0dd46a5870e027409b85150f6a02e40418a4501de03d40c089b3135e33c463989b11af6100c810873910a639fc6cb86331ac202c45e68dc30b9a15f42bf8bf9037706ec4158e6e82df04dc28a83870f6a02e40418a4501de02740c089af19e231cc0df820b0e72214c6aa8e7f0c66358414680b1179a15f412081e51396278a077c6a50f6a02e40418387013a04dc0c08c8914fa26cc68689af18e606fc4d88bdd177a291428a80ef0416093c21f8a29117e05bc0028c8f0616212489b840d09721e4245fc20b0cc2145439b828f074607844c1416f8a2a0274105843f145219840b78849117e08dc4c1ca4d1d8e24a623a8544917f0a1c0f28cab139224a40034849881e0c2489b416f8a2a10fc11a828d050e1c9445f816f14aa32ac5468bcd199e2124427855b17a105be2ac870502de16e42ff8a8d0fa21f742e88a6a917f1aa43b686f504c110fe548843f117e41cc56582350e0a05bc344825c917f1cdc146828f046a1a6c3518982887f001483987371d3d03be35287b50172020c1c3809d026e06044d98d0d189e26bc63981bf0a2a22fc39b8c6f01de279c7a88acb191e074435f8edb05cf06b410740ef98de22fc39b8725070e1ed405c8083148a1a94330809d026e06044d98d0d143226bc63981bf13622f7428a89df19ee0efc185830d17f20b9c3f987ff0bfa180437a80ef0eda10fc484c6a90b650b9e5148bd106ea24243ee82e7097216e41a78203050d31be45f87370d4a1ed405c8083070e027409b81811366343450c89af18e614540028f5113be33dc1df8bf306e60c345e887dd18422f345264c2188f60b941a749df924622fe35287b50172020c1c3809d026e06044d98d0d143226bc0df8515051a0a3c0e981d103aa22fc424884f170a242411d8f51149a2f4423d82e513bd2e160ea81d11a1a020c077855d1ea22f443ee82e7184225da484cbc9130e2f4454987dd1f5522fe28a81370f6a02e40418387013a06044d781bf0d4a26cc68689b117ba33dc058828d0fe212e414781d503a23d445fc8a2906ea1fcc300824f01de30f23f8c4b9117d1a963da80b901060e1c04e8137030226bc6788c73037e26cc28a873910a6355473f8d970c660a3467b80b1179a17342be84b917f20dd451289cb14ae104457f81e503620b8c077897683bb214c04180f502fa292c4d889af0afe35ec6398bcd01c506ee6f58cfd0efe25dc0dd8d0281c713944168d4281730e1c6f980b8816304dc05880e30d4a0ef205cc1dd0f6a02e404083870a2a04dc105873910a624240bf89af037e31cc14687f101860ef2484c8530e7207743da80b900d601dc1c3809d0a2a04dc07180f50fe227f40df8abd147e29dc2708633077e15142bf84411ed91fc63da806b00ee327c4f289cd10a61ce40408515026e35541468241081e12e40f283bd0afa2424520420b8cc23c3a0eec7b5017201ac0408077070e))) (q (q (ReplayFast.packedGroup 6 0xd042d38e908c83190432b4ec194d20dac6534a5d8e6a297275ac237111d3aa670883671a6733744454c818102380469985b680c3166402a806106b531fe8888f6898ab31542a24bd99d520f4a4c9c2c50cde2d723b7c7e31fcd18e6422857d0e4e18ca264c2dd0991184e184846f19022be2264c47b1e6a31fc1a74437895232fa111c09d129e25941688f3c842f1d2c309415f886213ba017c081056a020c032821702be088c2538dd50bca092412686e50dde10640f5822f181a1b4c0e68037005e132411389471825088e0af849d01020ad411184370e2225841e744378102057c4ad8223893a0ad43308bd882bf0204041822302be129c4b084ac82bf10dc04082b500ca057c11844378446127404082b50da610dc0f5841912c2254c269443785423f244a58dd48447020411184370da5179615a84a71baa131e1fe8554886f027424e866101020ad41138984878b1b8c49e42238cc20204848421981e605fa0afc49d01020ad403282190e2610dc0e281eb03d2003c0af84188433020424e82b504464364388877101020ad424e83cf04320a844b08dd48447020424e82b504461b4c10c83c50541088e0328081042e127415a8083045e07ac0f48419039a00d4111876f0dc2192484785988447127433085e5054618e411186e305f325043a4422389861bca10bc0650102085c2638223056a0be412686e50dde10640f58c0d045e07343698037005e089c264c6550c210be60328081042e088c24e82b505f208bc15086d3078b24fc7e442f980ca020410b84c7056a0f1411881cd0106020415a8065046200d40f481eb05f21324320c32f06b517964ad851e89931efc1ad43c58102088c36983c5044e1c3a1e2c08103d6106404082b5093a0f120afc15f0bca132415144c7893a0ad43898249086e07ac1e28418886f30344c9829f038a3b021e2c4c3097a1bcc32082a28447020424e82b50e22088c0f58419079e0f1426943cf98521dc21e2c081056a0f12111c0810446019415a8217045e1b4c1e2c49d12c24362111c49d056a375475a863d0549085e24e80830102125420c82170c7a088c15a824d097a0a82111c2232121085e24e8081056a131c11182170102020c25384ad056a0194114849d12ae0ad484d42f9893a020415a816705f214bc1aac2a5054607ac126841885f3020415a808300ca128417c843318190be604080830942059c24e82b500ca07a41e283cf0da60d5400782f91e1e1944434894710ed0d56040806501060ad424e81e9078a12840b3824b054610c478783550ca10f3e250816704623d6c21b8f0f0ca2092c1aa82a2878b020404184a1056a01941e285e51eb50f160408167093a0ad436986ef054614a44a5853a86ab0f3c1e283549eb708c411781c91f293c3e2cc832106b525de23889769dbf42741444eaf993e174c4c04e9f8262019c0bd4c1982fe060c03986cc870b24dc5f08a8707ae03544048384948b1c9460c4225847a123c1ae40b981720b34238895f0449270e13086f997ca0e6a2b3ce090bae159c812432386ee28ac3bf422581720b3423884a7148a089405883e312b2376c11e8fdb16c10896191822501722914253855109be376c462867f98120e22191c6f901710896112841301720b347448470844b32a415f8c8915ee089215fcded1ac621dc3a689c2844b02e42a88ca9059a11c452282bf094e3a2420b823d118a0c9419184f318121e1c4818edf126e311c39788050dbe31ec35482250daa1d748158b110cfe1bfc3074caba22e11c208fc009001a047a522c0b909c61be616686f908e122ae1f18ef116c11be64ac82cc8d4b08d42ea40b9894e291405c8ce511561a942388ded135e32240df8c7319e22bdc74f86f912b23bfa37cc72508e202e409b86a90daa1d744ac874d108a18cc6cb85810afe15f46ed86f914ae2a8c52a8a0f087a32ac18c8289077613942d18fee9d3f02e46aa8ea31206151c6ed8e6f918a311a6f9c1f51abf017c02b86509aab256423849c3a14a1d22352ca451156129c3698ded13622ef44e187710dea09d435287129387291405c87429157291405c8b8519ca129c6f689b1177a35ec5ee88ab013a0ff44c78ae31d3a1554384882d19520e6c13286051a3a106c00f869305de270c0e048ab948a02e45c289531d4622ac4198d538a8e304a455ca45017233945c28ded1aa22cf44a988ab110e1f7c3688ccf8e223cf2455c8250e363ac47888f3d0ec2240c84c84351bb622ac49a87830f020ea2637c65b0ee92e164af84708df31bec37c84e4959320cc1e94a4587c6129c522847115921554767893f17c12b26369855508b610cc6d54a4587c6129c87e83e312823b3a4efc0a506bd22fe32a876e9163254c272484d8e263cf2352c1a704c9081e30086030d1615a20b7c0b110d205bc23880ef8cc203ba0b7cdf30d4a05bc0588869040e1a945de86610a0e03d40418183191229f42a284810d1e082c423ce730dea35da352c9b10d4a020c700416f9af605ba352c0b110d2081a0f2c84d1be61ce409c80f5016207941f58977010605f44d889af1af62f7467889cb117e1a945e88981108e383c416888b1c9e1c0c3848acb116238ca423c0f503ca02c46f989770272020c0be89b11af6272c4d78cf10d4a260439c884705ba3e6c445484781ea04e4041817d1362) (ReplayFast.packedGroup 6 0x33b46b88acf158233c44ce8af10eb20efa676c129029224bc1538c67035607a2567c6f5213203f41328867106635c45608cf119da321c5788367075631c43ae854514621adc6218ace9ae318c431985cd0afe3da4854877e99f3318c3938a3099db20cc5608cf1133a2bc41de875998e22eec51845af81fa332433d874910ce20cc3c480b3000a0d942e78141060216bc1dd87590afa31c467c862e8b5f05042e780fd147629046bd8bdd157e16bc7a1475991a20c1c67683590afe0b6c3178391146e2b02180c74910ce20cc07e83011ae21d62676c30711a20c641ae8a0f095a3d5452a405f81fa25943a488671066106425986f50f12017c1ff813b1a9a26c44d78c89177a2f746398cf114fa2bdc1328575159e15145dd8c711462173c71b85af8bfe16bc3174ce38ab23da2638c6ab19c52b3e233841f197e329c36c8c708aeb13f42a28441077d017e07e89650e92219c419841909661bd43c4840306021e942ab8575001200443ac892f09b2062c02f875d18c61c9c05e831314623de46768d9289b320cc07e878905ba13647bc8deb1b86340c2c08acf1d6f0c2c1dd4acf8f120eac1b38bf10efe2f743e88ace89b30b744198a3b148231cc5de8abf14ee09846c98dc318ce160426c86329b2711a44cfc4fd0a8924be0948149054e0a8c0f982b08eb30d942e781410bfe2ad45558aaf146e26746788d0d07220eec3188335066e1d642dc43018e92219c41980fd0f120b6c18083650b9e05041c88a2d146a33c4559862f0bfe180c2d7c55910323da2180c7890e920b6c18080110316219c41980fd00be1d746318727017a0c4c132826114623fbc27e854519da39fa189c0fd13de27c45de8a191a1a2ac45198a7907360e442a2881907560d1c1a487d10b5a3ada05ec0bd090211d423482b1111628c46c782a1193e27c409481cf0b020c2c4cf405f81fa1e245798afd177a35ec50f826507362064521805f017a107c234834b1a06086e3e8877e80bf2bf4643811b00bd062e43380fd0d521aac65f84670626062c53e85451776086a189c86701fa0d942e78141072228b467887590ced086e07e818b14fa151427e89f11461062e5198a1b0736206452183470b5e0d2202fc0fd15e62bf457b8bbd1af62f7450f899d190e2af41328261072215141d8836509fa3eaa00ad099123e1c444628f0f1bb63f8407e89650732106426084b30dea230c433892f1f8a00540948149028e050409d82a300be232c6528f311b26064c35485c30eba155c39386231f4e2e7c2ff40159e1e376c48f86f50e221064259909912ca3f141cc8867106613043c48fe7002a062c10d850309b21d743548cbf08ce151453b81bf18e633c414783bd0c661a6c02483671fb5086e84c8399083212cc07e805f043635344658ca507fe3cc4184830d095e12046a18cbf10321aa4521877f00f242e4808421b81fa26c44d78bbd19e209941308ffb04361d743938fef062628c210dc0fd0d521d6465f8633095a1a640258fa683174264787891f0dea1c446ed80fd12ca0e644338fe709663f1441984c11e1613f40c58bbb0eba017c3548cbf04363e6c0bf89b1135e2ef467886330d3228c27cdc8cb1cb2302a10dc2a70546086c16c8d93919644220c5c4fd0a860e6407e875918c61c9c51889ef13e2313c6448d4d119632941ff8d9300be3cc462e8bfb03163e4c108405f8b36016c02f82a69b2700f42cd8d929e1703f41df8a3b148231cc5de8d5114ee099465785449b2703f42a184fd146227ac4f789f118e628646448ab1077635345f888cb1fc63cc2518c2651f36098200ad0990732219c7f38fc5106603f43c48a2d146228d46bd8c7319e228646a889f3156629e46a6826504c2232c6578c270a8a2eec7fd83bb06ce2fc41a3834900ca005478586331fde00f4036859b1b253fee185830d1fde18c4319875d0b9a1a644bc4fef8e4e090c80189e29fcf219c41980fd0f1200141b285cf1fce28b451a8c7319e22acc1dd86770c5e180c39387b7103225e27f3c5cf10ce0d94002883301fa1e247a1839110320b6c3d285570bfe2ad4555899d19e20eec33b862f0e4e3f6e3db89789f8b219c4199099073203f43c48af315fa2bdc5de8d7b17ba336450f899d190e2af41328261195e15145dd84fd1a9a232c6138fab000a0d942e781411e860eec33b862f10320c3439389789f5703f43c483af122a0d9c1d58bf1068e0d2400a8f0b0c661c9c7cdc24318ce278c0dc8a5697e30b6c1c68d730f4924561c8891507750ebe0a383af17e132be2338cbf0daa08147008cae9e1f13a489445a791861e1c4628931123e1c442d38f0f19ea12f461d8419197e3d6e2de8c029e1f25946ed45a7918a376c84c88c511861e1c498891f0e221c6437a84f50f1212f461d8419083610c427480fd12ca22343d28cbf19ea155c2ba86a90012004401686411e1e20642d3854514f229ec53f8bbd17ba343462b82610bfe1d740628eb70fa216e42d880830afe199275bc77f17a2261c75b80710b65169e07e85a708d23d6c2dc85b30fa20d043bf8bd11a063e6c57e875d156a3ade34e8a910bfe187475b90729f3727d451b826109720e427adc0fd152e2a7c6868bbd17ba33644ce8af504c217fc700875d018a24841f6866518ce290c310862306c60eea787c605156a28dc643839b0a8a)) (q (ReplayFast.packedGroup 6 0x311c397832b18f61e1c35486d50f4e1f8c37387eb0efe07b408186170aae3bdc4cf80110b0203947b4432b804a10041fa8257104a12ac4119099114a32a45da8ddb118a246435e872f126e0fa44228149123a13942698813103e0fec3c28805065607b408186170c2a155c33587e31dee0cfc00886a9133e15fc2c08f690efe039637d898701ca116a4cfc5b117d618ca22dc72f0eba2bcc57b8bbd157a09843198631046a3ab212bc02507d210041fd83f50956116c4cf89ab14ca095c3f587850a8e0cae25582c909be376c27288c508ca0cac00480871b451fae48185471bb623142328937188e1efc1d4874c84af240c36a87e30d5212ac3f58547039e240c6ed84e5087a118c49b8c4710661c943a6888702920ea459f8b3d0f4e280462b82571dc51fae3f186a90fd61e0c4508acf10663b74443872f02922cd45998b371bb613946bd8cf11a1a3d0c024843d0c6218cc6a48f0d0afe03dc7714acf9b8a23aa532c025080225344cf49ab88b612ac16489ab1bce25ec26f81cd09c923be47785a7925a169a4d5c45b1bb612ac733499f88b6009425582c90da6241c0cb822f114212ac56949078da61c446f248a188c6376a44cc9590801116e012840112b2116a29fc7ff06ca175222dc45b0da6009425582c90e261ddc0cb8c2318f62db423181f488b71b4c22d84ab059231ec6f48463059237a429f81cd001207d229fc2c918b5116e012840109560b24209843312b21b4c62d4025804a0b2429f84df220a10cc22d875992b21b4a012c0250d3719e4664453fa20a36ac65484bd0a7e117434d8759129a1b4a3acd1051b5612ac25e8ca90a7e117463d469b8956009456945af89da0704227c6b315950ebe1cd8e390c090eb64508acb16910cfe479914886270d0420e8f70860313fc68f41dd8bae2a9c77941b78042108c3cd8f7083170f9c44640db91860cba024c72f01fa1bfc02485030a12036c41285af031609944f88bbd15622bcc30286850eb9062e344869317bd01260a4872f01fa1bfc74b82370092113c14789f9037e2ef45788c7c80931bfc07e872f02923a5c11b804903ba3ca437f80fd036e099402487590e5e052474b8235046e062c1858dc3061a1a6c238830110560e6c51a8d7b1aa2315c53c83af0eb906de024818b061a1d6434d84710dfe03f439781491d2e08dc4f589f119e228cc05e8d4310560c02024c18b06160c343ac869b0dfe03f439781491d2e08d411b8681009209944f589f1177a33c45198af3017a350c1d6875d105618cc35b897883171d6434d84710dfe03f439781491d2e08dc0c58313009209944f589f1177a31cc5198a79077e24a4428888b1a8620ac4c0404988e21cbc37f81b90d121a4c0db833f0eba34e457e8af7009200fc4ce8d1b0b6639fc465903a8eb31a6c23886ff01fa1cbc0a48e97046e0c246c9818b14f229dc53f8bbd037e315c132828f0eba1a24189469b8dfe03f439781491d2e08d411b8825108a1a6c18483bf147629045de8bdd13fe0994302828f0d26077234dc845104a052407e84d9037e31cc678828f1cfe0efc05e86331b860c3435190ed0fc61f5c4bc45af82921cbc07e86ff0a1e140c06d8825108a136467886310c6616bc34c85890eba35f46a145af8d06340c16e90ed0fae1f2c4ba44d9945a2ccc6a187cb11e1113e0a4872f01fa1bfc14789f913fa06fc5de8d7b19122af459c8a3f14ee2bc413280bd0eba0ebc412884511e20e6c19b83be875f03f46a681490e5e11c44a8854512c624a46c9895d0902310c80386ab002232bc46588a30af24302189c1490e5e03f437f827903ba0efc4298851108a11c418082e110560e6c51a8d7b18ae29e44ae875d0a8a1a6c621430193021dfc67981e10d36340c3ae8c591251077607e86ff147629046398bbd1af6315c53b82650eba1a6c0fe8683159627140ee8d6901b620941cd418b86ce02f448383b6817b1734425863080bf240c3a88bc0809b231420c84bd118622bc02f87250099017e84c891f118a106426a84c1097a376c45786ff12ca1b7c3a4805f1066219c05e818b14f229dc53f8bbd18e6315c2d7875d09fa1aa465f8467095a0c247bc89ab025205247c9418b817a42644628419097a247c26a8ddb12ca22bc26086df00be332433d874910ce20cc3c484b30dfe062c2d789eb13e22ef44f98cf114662bcc53283ae831713f46c985451872110c3ac81490aea3ffc14740bda132247c462841909aa376c25e89650dbe1d2443388af0982017c37f86c50db233043ae8af315fa2ef4643899f0b5d013684c891f0e223c3c6ed80fd12ca1064260805f199219ec3a4886709661bd46318727009a1b1436c8c5d198232fc0c68195095e0a9c88381f305b600f405e89d514f222642a281ad031306ac7da40bd977a35ec7e78fa6809b247c388872721323c3c6ed80fd12ca318c20c84c100be332433d874910ce12cc37a878905620a8415181cf0252302c0c480110eb20c0405e84d903160c4c13282610b5e3fbc18484fd0b0201c4026844e91333174108818d1f251d6615884ad05460d7c17d8c0a875f31c407e875d0d521b1435b8cbf095a31e45658467168229340ee889905ba0ebc6b889a88b5f426448f87111e1e376c4b28cc90cf6106426084b30dea1e242d78711213203f437a826104ca1d24433883319f2) (ReplayFast.packedGroup 6 0x1f41764e55859a21326f7c4a91bdd37f616690e29beb43842384df188a23f5264ac6671929303e1548c0e90fb259443e4de587fe1a6a52dc70514b51dbe3ef876e9b1b04e467d4d63908637f2620c0f31f951cc63988df082431c6c0904933856a24ca58ec6551639231e5c688c696bf1cbc6fa4b4f849e358a571c9611fc5229e1fb8e548fe319546f247a3858e2132189c78f062518364b28fea8197263406541558cbe055229ec66f1ec50e9633a8f1e8703198c7b5426984d23e621bfc3eb1d750cc632a8b5e853b1954306414d87ca0532113c65f169d06564aa822682e3030c3f8411188e22b8a080c95905fd024e01a87a2810f156c3ee85b8804b00941fc869b1ef600941fc808701ca25444ae847d1f29021e088802507f23dec2a0810101260e9415881711816395433c8087032a0a740f5822106620dfc1c0841918f632fc453878712a2230a14ec24b0e45065672a81951f92254472a4195882a104c29e8d21111a229c49888ea810f00941fc81110126302c15885410202021c1d2837b032a1cfc297419587aa0f4414e8d8c804b06544ac8024981f07ac12287228e7f10c41d34025832a0444012819712ca3e9a0cac111004a06540cb8f7b0a82040404983a50da61cfc6078c4106620dfc27484191feb07ac6f44331866232fa620c02502223dec39f8195032e256c620473f804a04440ca8f7b012603940e2894f12b61b4c39f8c7a86630cc41d3473f8da6231439f8c5a9fdf1c943b84f338e2609ca607c2bd0a82024c6058245181e24ca012c0251e663f8c0124fe78e961dd27edc6d30ee900961fa802502e13dee7bd83f9153a3f6c26b4fe392ca43527edc95b09553dee2558a9d09ae256c66484ab153a135c4ad895d0cf13b16605872282233b1408884ab1ef62a727e2c3d300b2230c1964f7b92ba135a762cec50da60b2c8734ec5822212ac4ad81bd0221338e07385cf0c5e338c2ff487d9d8a3dea0dec4d7153904460de80e510fa25940884fb589ae0cfa7d5c74d17813e5684c88eb118a240c26a891e822321f40de80e502220fe4715895112ba33244658d211146240c47584e900993a1636f891e9c570fe47424db190ce218c43d4c238a060524147487d859621f487448fd8e861dd243ec1bd01ca253c0de80e512b60b2c3698cce837b0ac40de86d3184607a4060887d07f219e40d2487d837a21f436982b10e8a23f243ec1bd0da6308c158874b21de1dc43ba871112b619e20dec111056206f46058db110fa368a6dac433046136c60de8c0b056210cc606887d83d2003c080819b1b620fe20dec1bd10fa36c64b283f49a5b3f2420c8ab789820a8a43ece5512ca06f2273c7511cdd06f608681bd07f239544a8800b09ce36c43c18d2089cf0bf46904303839230320f6c26504be02dc121411182220fe41fa81c592b630aa088c2bd0222066c0e28c0b01ca07b402b822f1a5a1b4a0f6c1c509ce07b20e2c2bd038a08c43698c2b12ba13820f6c2bd0222066c00780d5057a04440cd8c0b10f2053c1d28303074a04441d3833103da35d2181c11106061e0c3c083a7111a0cc4448887d156d0c0e18183a6874b0fc461c84ad06ba0d7c17b82f3074a224423088eb115a30aa1d2c3f1187212b41d2869b06be0bcc17a8db50562302c0cd8da302023e526dacc39095a0fc41d2835f01ca0bdc6da43a598720fc471584ad07493cce4b282ca9c573ccc2568c3907e238ac0cd8c0b03da1b4c117805706ba117c0fa4f33895a30e41f88f329c5738ac1654fa7804a377a7cec26504c203145fd4d19903a346252dc5590d7e06b452d44d589d2135420c4f9b8e22387a7c9c74d12ca3e4c45288a319523dc27c9c9650e9a3f347c949078a1e0c2448386589f2723ac5d489030a42311a7b8cedd18be31347fa49ab8ab615644d54be59c222f947394ef5920a311a682cfe11d3131664708e9897d734142fe40978286025c1858ef4963301b40a181d10616265a524c1ab04c91fae6e885688cb3143c23781d306122922087cb190fd62fac32c8c59021e053c81f4f5f914a42627a5c6bf035a0852798c747207d373e3598dce9633196458c8f4a9bcb1d1c6f24f2988b2118462f4f0b82b60f940d14e9598c23db41db4b198cb23164087814f16311e9e3d3878684af1f5412b47c38f860d62733c4971121397e254835c9c5707b41584b4387f62d0a6f2c71b0ee5007600e8e949b8b0fd416781a09afb0efc1de830d1f3932be04e894f195d35c618d8d1f93121dfa67cc34d069e0c34211801f1cbd33b680c873a9907427c76e4c7d91463b7202ac04f00aa192a62ccc5918fa320c76e8caf813a256c4b0909e990731643a08c8298fb1d0432c8c7c9907196404e894f18fb0b3c7af4c6387ca0d6262ccc630bb219643c28c591db9318e04e89590e29316604e860f0f3e256484c4c4393322cf25f5c5d90cb2027430a871512b21c3a5efc32f08b22db622f82a695e31f2c7154acf83a2320a532c2df01ee1be47ac49ab95963bca483ca3f07711fae3a68785929a0272195c919126d095e3e48bd0838f12b40e3822f18f6118c43d8781217507b64b280e5804a10041fa825710462094072866f120d03960128401129a009420083f504ae208c409881f104a0fa41fd84ab213222944518ca91bb613945da8919123a23140a488450d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x376c4aa84a7082a30647cc44a7894e027460cc95909a52d6e4ac8290894f105c64c84d312b2129a4dfc9e3137e0702321c16710d23afa253c4d30a3e0acc32184a7098d190e26788230dfe03d4126851f09660acc4aa84ab0aaa0fac71b864313622ef46bd8bdd04ca0984707839b0c0a0b7c34981c1186a090a321c18302fe353404181290cba2d6c151864319e92f162e78bc4905b20cc4218748904720b4411809c96db1014148404f809e05b210fc043043e08846fe421f859a2db2021c2cd16da010c48882cd043e07a426385550a6a0fac0b690ea80870b340218b6d8e8a0a82021c2cd03d6087c1108b6d0aaa2eb42028c19008605748754c198cfa1c3c78c4bb997720dda5b6c0a5044207ac33e870f1bb6250488745af894e0b341178c0d0e8a1b4c2d78b6d05420a94219824b1f0d2db64a3852c923720cc421852d1279213e3018ff110b5036e1668f19059a129c11781e903d608c438987110e8a024c37185e9122216bc4a989410a5a311c06d835a8dbf002c0b645e98e8a17a22d7c52907c6129c4b6450b8fc23c721e7c43d132a139438884e30e8a1dc428586a90d9e1b4c0e787e307f603c41e78d6f136226cc6bd8c4f07360e5c10784231d51142e27184e50e22265421e8b570ee20a9415086cf0da6063c11987e301e2142c4d88bbd1af6096c1cb81ab1d51142e27184e5132a0a941fd812920090896388891b129a246c36f84e51bb601d4388852509c603c448e86f50a160fac7c885af044a26c46448bbd15ee09843ae82330e5a0dfc0b38b6c844b0fac07881831cd60194112450b8dbe13946ed80750a4a138c078850b13e232240bf8d4d02521c541598ebc8e2b03c4427450b92361b7c38a84e51bb601d438884e301e2247437a826104ca08cc6228a811eaa142c6a6884f9cd635bc2b3450b9bb616bc27281ab087a26c46448d7b15ee142c7ba875c8b5f1aa43638493197d142e11984e51bb6149427180f106c6142c11c8e11072220ac40c82db1292124c2d783fd0aa239ac52182a3135e04a463983b68b5f08e42858363035603c460c8e6b148626bc6398d61077233244278e690cba16bc5e84e699cd6322457b89230eb930661ab846111d5246e36f84e51bb601d43888525087a138c078891b0dea311c76a88c51066257c5fb886703c604ec7c8817f136226bc6448bbd18e62bdc13082651eaa400c0d58acb149a0d8c4dcc4b70779159e1fe8d3a80eb1c442b384e309ca03c460c80b91bb610f448e84df12361bd423889b91ce609841328c8500ea26c46448d7b15ee25346548a8b0d122b2c73481b5149939a607890071b8e209484c4a8b8eba1c944af8e6e80eb05fc0c1813100ea261c69c81b90d0526e623884e309ca03c44f88c891bda2d3c4a6887712be39a22b3c4e309ca03c460c80b91bb610f437a86810e221c54238882500d227c46448ab1146605fc4dc8603072e1ffc704406981e239cc1328069136235ec1cd8dc705be401a034cc8501e209947398e0102fe26e40418069200e3b4c6e18dc715160ebc51a856915661de43bd85670c0530666ed843d09ca138c07886f520221c447fd86af0e5639cc132875d03562bf44458cd9183140466ed843d09ca138c07886f51fe61c447fdc9f11912139427180f108e20b4c4a68b871cd63a727f9ce731b320992767c2cd1d9d2c9609c8081192e05ec0d68b249fd719543b64ac9860e2b22539c74110eb196c3b647cf90e202c443a403f8422085401f81e687170e2c1c686048a9b0d8c27b83bc871f228c65f41e3813a2fdc63b878910be219c444883308020fdc238852d07fa03d47f58bbd1af62f745b58ffb135e26cc6448c73189e286457b81e3071e0acc2d184e51bb615340f5826104ca08cc0d382a112f61c94354875c8d230c343e7834c871f2fdc433809d08e231dc41985a300fe2f746bd813b01ea1e248018bf1071e0d8c67b83bb096e0c2c18683910efe0b7c4c385cf13490e3e03f878914e60efc1dd838f08f61a42539c30b061a0c2473a8bd10efe11ec4e78a7303ce146410681af1bd52fc640c85cd0c050e3e1df83bb0d2211bc1c7469180fe03d41a3834d17e20e3445184cb0f9e11246a141e398e604ec07a882d0dfa384470786050c0617342e78e75077e078c03f8ff3200627145b4868311fe1a4448b49c5938a340c709846f08920832801c7270d5e1d727f9c2611eaa319c121846f0892278c10986af14ad078e37e80f5105a180c2e786051fe60994130869300421fb46838c6700d2162c0f189969fe70acc2ab86fd0a5a3fcc2ac8c710d06326421e8d029fe73fcc706822120d93fee04e80f51a993fce2e1907f0b353fae04e80f5136235327f1c58100e2265a7eacfe111463f2e7f988ea9f6333f47d3c73515953e6620080e51baa44127bdc3f9194915c669d857107e53dae27a85050ea63f845fb8c5e802b24ac00a4f638e26443a10ccc8904313cce33090909a7f1c4c78c4d3d86ae0d7c2308d3c912712b41f98025013a33244468d2117ee0bdc1ab88931a7e19ec3694f1f847a10624efc4971e1d0bf617e83cd855e3ec217ec3cd02c20574082800f05fa0e9a449c4ad13bd049e0bb88928247048c005812699c704fc671404d809a3f824f6c24f13d9159e09c856681c7038c2704ebb85823cca31fc3e1111918ee31d863e85db) (q (ReplayFast.packedGroup 6 0x1b4c79e4221805e04e4041824f02f626c45ee8d7b177a26bc04e87550e12272c4118e7317e2383c3028e3704ca39d42ae85591a0e105c0ef8fe280d300bc09c8083049e05ec4d98d0d13622f7416686f500d21aa436987cd0fca1c3c3888d4912a6393c411875480d31c4437a802f0272020c127817b13622f745de82cd04420d442878269013a1d5441186050ab201a21a8c02f0272020c127817b135e06fc4d88bdd1af62ef41668351051a097420a87350956254c20b4351805e04e4041824f02f626cc50c82cd046e08d41a8846709561f944a9826d0ea90d4601781390106093c0bd89af037e26c45ee8d7b177a0b341a88265039e0a3c39a841704d3254c1344417813a1d544118e0f082d088637a802f0272020c127817b13622ef416685210a4e219413281a718b5072604182cd005e1d1c75880ef026e3b0c4d889af1aa22ef45ee81bf167a088427a85211952219415987710eea1bd433087e3094e254c41088870f4609d412781c91a321054302800f1de608d42ae803d1791129e1668747056641ea20ac28704ba073c81442b38442149c6ed8eb1010600bc0778ec31366343436986a919a6156450c87e51d6626c45de82cd12a6082c3aa8709104601a2110c0ef0e8e0acc369841512a619845fb82210e9110563a382cd1d464364209c40509c50ace0778747059a1dc43ba866104d2254c1124269859a12ac8818efd080a2eb2077c747059a2f8443b8c1b01de094c371877084a71b4c4a98c1284431b8c78840438afe2b42017c2b3005e104c134804310ca2eb426d8ff4819b1bd438488be805f00bc06689410442104c021886513ee094a110c2210199104e066802f12a6105217cc41303d60a84152824b009e05b417c8c0c892301dc01185b8882b03343ac802e84d340d41598f9704d241b2069c02301a509a60668941005d034e076839a819b0274066802f032a034a129c2b3008614b4017841909e62baa069c02f01a614b420a80d31baa010c43289f681a70acc02188a7005e034c20c84f303d609a40cc894320d906663698f1881a7010c432802f086a034c4a18d7481a7010c43284351aea0334017809d0566010c43284dd0e12106c2aa83eb07fa229c07a882303c6034c032818313622ef46bd8bdd04ca09841cd860510b6008c34989be81a710cc11886d50ea2020c62f87490306230c48589b10f0e2f746b98c02819b010c43282b3019a034c200855481a7034c066825303320094017804310ca0acc4ac89410aaa3f9c27981971b69105e3f6860481a7066401786d3019a010c43282b311321552066c02f0a5a250c159804310ca3754069852d005e2504066441592861b4a129d03504a50a6e34e901a83330664110c953005d034e0a5854101a5066602188650566100420b852d1baa105433c8199019a263406940cd880219e40cc82b311522c340668933053608843ba44178802010c4328e42882b250c017426f98720d7c0498c0c84a70acc64c8269049207ac7228ec4843f324c42d41518e5a04ec6a6873d135d00be017804310ca0acc7c8815104a613946ed84df09c607ac0788de90d5209bc37f821f0e4a1bac3ae872315fa04a46b2421f805e094c272826f0dfe3e440a882b309c603c46ed81eb043e0a84181c129046616ec0bf426f805e010c43282b304a6137c2728ddb03d637a418186d71f22054411284e3013a0a445b680a504de30340e68009001615bc20a821f054205b437786530c211056375874f02da1c8a1a8c97b045e069c03282651c7e060a181c2b3008621941298ddb03d6138c26f84e51f2205440178de90d52098c2738351013a2db4181435181e21bfc4a683fd1b2a060c4d88c89177a2bdc130875d04664142181c2b304a6010c4328ddb03d6098c26f84e51bd23e440a88225123e228c470849106a20c941378c0d1b461e1c01b85dd0c2d098e37886e90541094e2a38f90830f04ec0be415184a60acc02188650a8e376c0f584df09ca00bc48187511bd2311c10f88c9118a302c0a88159031e061c2cd86d71fa23032129c401129a00ba069c2970606302a017cf91005e0acc3a28985031e151c10f402f8e8a0acc129859d07c6337c1fe804310ca376c27284df0a8e07ac8918de9043e0a8436986d10252034c37887df12fa246c2d78eb1005e20946de817c84a70acc021886504a6376c27284df09c614940f58e9b0542092c5b690d907d63e1c13142f980120732131c97b181a436460c86d084a73e3c10fc2b32101036e26090ea8087129c3a280430a3e0acc55b4043849a010c26184171bb60acc28f84a70e8a0a8406d86d28087129c3a28043094e147c15982a1043e1dd40c78554843f105c6ed84c30a3e12ac06dc93f04a5010e20b8ddb175a208c09484d1094e147c2598415056603c43a290c30ee21dd437a870f00863ccc10f85e51222020c0be89b1177a35ec5ee83970c06098c62282308087129c15987450eea147c3b8870f0dea430c20b8bad09a203c46ed882309661054622855501b626c45de8d7b17ba0e5c30182630462010c0b38eb9080a0262131c7ff018e069c0e682630016090c4f28a27154a0ddc0b685d681b7147c1598129082e376c5d68c450aaa129c3ba84d101e2130c20a817d00ca30d406d8405078e0be2622c195095530d633e802e983314d402744a7882e) (ReplayFast.packedGroup 6 0x142413642698cf23c5c4a388b51be23262034c2c300d222cc3898773128e1d0a0cec2e11ce9038e0178487166a2cfc6bd8a1f0d223acc07140e5821605cc0ce4069858601a4200868d01731c4c5fa409b8a2a1f8c042884502922cfc59b8a01143e267468689db179a39fc1df83bd04ea0d94587847b1cea3184526856313ce16e41018eda80d30b0c70e868d199100be01780690172026c017806912a603920e4c1c906ed088639a89c683eb012c18c40d5818e0dd204dc09b005e01a4072894701a907265158b6881ab00bc03480b988e2100434d409b813601a41648ea3199e01a4200802f12be039204dc06905923a8c200802f01ca026c4af87428137240c03482c91d46151c03482c91d46100401780e507f60fa41fa882d188e1d2445787bb119a10f4272809b12be1b4204dc7e10dae048438880fd104a0e0477184d9061a010a034c02f00d211c406a824f0172072411081f5013625345f082690d521b5404189030306322457b8a450eb909a6034802f08e225340fa809b09563bfa110c02f00d211c44af8221005e32ac0344221805e01a423880d5049e37b44d88bdd03922564110882504d2181213ac36710720ef2134cd7b005e035412780b91b8e07245de8e731bb60994069843d0d26401a110c02f00d211c406a824f017207246f689b1177a39cc4ac8c8915ee26bc6788c731af602c409b80cd213224646ed8bb5190a415421e8a8b0e5e211448a86310c660d9c29f8699154a38f20e4c22100d2035438081f50dfe072401784711bb615244a68253a13e4264462887306550886110806901aa1c040fa86ff005e11c412780b9026e02c46f689b1135e35ec0df8cf11bb62ed482a843d0e5e21146cb86330746094c35185890512350c11a88132279094e37d86ff1dde33cc6818aa505ba14fc1c8422180d2035438084e283eb00bc5c28068839300bc034847112be07220e6c23704b5072604d81cd005e01a423880d5049e02e425581c917c2137c6ed88c51dfe1aa436a87e30106240c15f8c47126e26cc64487250e9a20cc89388731a1a2bdc54c909f0b7217ac3ae41dd826204ac5e441cd805e01a406a8471049e02c405c895904d10726034802f01df253423840d581361392066cf5f1951026e0178d5500d101d61eb80d507a501a601780690172093c03a80b1059a13944c78e5512a61b4a03ac2cd005e01a405c824f1b3901a616680690da2033403a874718dd01d606682cd00d21b4404d807512a624448728f1080eb00bc16680cd01de2d3c6a88b3d135e06fc4d88d7b177a026c127813900d242d403a8ddb09c63c4421e89110fc2209482a9111110e371c1cb883d130236dc25a888a8137033425580690da20b34077809b04623bf4117802f03ea0024743409b89561b44166802f013609d40e6843b1ae903be06680690da21e8a066c02f00d202c44bb86d1059a03344a389410956362c63d88a11bd10336017806901621a344bb4069805e01a405880cd09b603343468068819b00bc03480b101060b3412780cd1d9e395c1f581830fc626bc4d98d51037e33c450c8b3d1e2a03bc0e4871b1d621cc443f8d8d0afa16045948aa7139e17540018235223e3b7a0e4c7e3049e020c0c18d51167a3c544d98d0d135e06fc4d88bdd1af62ef40588825110e248c492883b10820a3421f8237046a28a45e883771dc103be0178069016203347678e5707d61f8c12780830306354459e8f1513622f745de82cd027204c47588825110e20ec4a386d301de1bd40b7c7410ee103be41286051a321574769877e819b01a44a0802f049e01a4058809d0e12395c0b781e502721ce411b850d1d2d01a604182cd005e07240598253049e0884034809d0eaa1c240c18823136226bc5de8d7b17ba39cc1328e0f0c0a105c01086931a0e077c80381310b0a1ed2034c221005e094c12781c90166020c16687e3030626c46a88bdd167a01a43a38eb101de0acc06688211a32180c44387f703b901a6041802f04a6093c0c18d51167a26cc68689b11af62ef411080691cae208c1a8c39b072e415416f84128443094c11084a684a700bc28f83511cae2f840778dd907d604e45278d51167a094c272435186a20acc72a4351810600bc7618d51167a147c20a856106a1105628f82cd091613920e4c41509ca105428f802f039204e4166848b149e354459e85611cae2f84129c823110e20cc12987a28ac30b344a988f10da6208438e8f3c8917020c04e875501ea060c4d88d7b1396136c07a8083030626c46bd88231c22383c4d98d0d143235441cd839705be205c71b8e750915147e3f286d30f45122e8048c99087a291c63080e314c216046a488510916234c3dc44db87d6376220ac02f039204e4041824f02f626c44d98d51177a35ec6868b3d00d2395c5f0822110460e6c1cb82df05c20d84209886707d60f5402c816a8827208c3f19111110e20f4534885d150a28942098e73190a0dda209c7090e0e3da42b585b4844301a472b8be1005e04e4041824f02f6354459e89b31a1a28644d88bbd059a3a8c1f587e32222088435486d30c6e334c6a485b7215a304c3dd857d165223343f68acb087a1a2c2b0904e844301a41668ea307d61d0c3ba87710cfa1c6a034c2cd00d23c441108ea306a222246a94351859a09a62098ea2844301a4166822112a6))) (q (ReplayFast.packedGroup 6 0x24dc22884ae8f5f30ec62347a18a361c0448147598c8a21cc2748bff225a10623aac93700b20f4c46188c506591d3e00482f50f8640aa39ecfc91206139c894473192ca0a6a380c95105351bbe27484d71e3d1ba61f08fac8db711dc2358d0281db03b417589b703051b5e42283bc8a37257414d43a1948e29b428d431d97fe0c72060c0c114ea0c7c1d083d08d3720f441b89808c8f0a6c36285148c8b3c3c8908457071d18de17b906a8c232edc19f45e5918a22422ddc4e9225516be45288a31f923dc22c2cbbd1af62f747ac839b0c0a1e6c85f4563814617222b0c5950732122c1c790712241147e07d8f2c8a2b25444b283988a17043c04e8edd000221ba154c7ff072a31e416f82a889b72f44526836706120eea14dc6c70536124c7448150895700340a58d08893f207c1708ac511e1118641e883717a110ee3e58f008873014c831429b82a2256414d42ff88721e8445640e185fe0384076908b193e019c0c042ff830605fc039908a85371b1c0a886a9219d054636386a90536118417f81511bde250c5ce88aa85ff3e2c35c41518d8a1b1c13b807f05361184664865d111a20cc04e84711c0e03cc37f86af0d52060c4d889af177a35ec5ee8c7308760e3c690815108890a6e36284ab05fe12ac4a1809d09561b1436382770952127c079829b111a219c6a689b11af62f7421d8b8c8537027436286c704ee03cc14d878909561bf425486bb0d5e0fdc6658823136229945ee8324893f0a6c3c4809d09561bf43638ba9096611c43628277095201fc23386bb0d5e0ab42708e1d01ea39ac41183eb136226cc6bd8bdd1432383c5f88605064a39d401183468537027425586fd0d8e2ea42598471093e37543628277095201fc23386bb0d5e111409d8181136226bc4d98d7b17ba31cc6278a19128631dc6908cf507ee03d44118e0f087618146e9829b0d061ebc42889c5077d12ae36384a78926376a230c6c50d8e09dc04e83f701ea0ff473589af18e626c45de83eb08e21abc35484611ac6250c1c784e50dfe122c0a8c13b1ac205445e685cf1461122e32e8b8888c31b1c36286a918f609dc04e83f701ea0ff473589b117ba35ec238852d03c623145ca8c9908771bfc36286bb0d5e208c532839b05c20c9685f860485532a142b4419d81c60d3c0ce834c853700bc70089b31432038c4d88bdd1af603d415688230dfa1814014865d17e2034c3638fbf1c360fac70890831999034e37e8c8915ee0ab44aa875d1286386c0f18e0316bd00a637e8c8915ee26cc68686c50cf615642db875d12860a6a005c0291046027407a813b02fe26c44d78c89177a35ec5ee8c7314fa205c1cd8e1100161c2413281c71a3a108c00f857505de2144600400b8052027407a8823027605fc4d88d7b1c220aa437a87030dfa0abc06984f50a0a089c3a583cd119e41fc747816d0866002c0e540d3855e03d4411817f136235ec1cd8c8914fa26cc6868545128a3854113874b010211ac3b88a4d0d522b2c414857d0626034c2d942a98052027407a8823027605fc4d88bdd191229f46bd839b1c223474302855d055215144ae89451c2a089c177846b22390aa604e8029104603d409d817f13622f7430285590aba34744d98c4f1af60e6c70883971a1a26bc678850509fa0ec40db8d1312ba089c648808110521acc1898214838f1c2413281b70c0900a609d809d07e600a4079870902fe26c46448bbd17ba29f41328261128a08cc664867b112606ac0e3846709462edc2a284b309fa0aa44718d2105ee1e942ab8c670b9e17fa154cfc9121e24e20e3c09d07e6332433d874b085a0d5c1af805303ee00e40278c7b17be1dac19281f3053d00a601482a9095a071c08281e9011a08bc4ae86d2805325744a283f31cce10b4014835706be014c082402987e610b41ab835f00a602a40148e8e885b0fcc17b8d20838f257425682a907e61b4c6ba8c7b044e071c4be808d048a00e475d8357085a44d2113c6d31ec505560aa8226882f2a24514415592b20b3c0aa42278cbe22ca0aac94112a61d1c5c9414f81f603a45e4410d89ca0b0c0aa840112b23b32015c3fb00560b0c0aa402b87f6028c32f802b029e04340d18cc9059e089c20b84a91cbe2c7c190823d1b5a25647238f92882f257c6644227821e04341fd865f014600ac0a781a31992067c092800d059e257c2548e5f163e36b4475803988c21f04197402b81460fec086865f005e00240158227007200c45a18bdb033e0b3c2e485c30b2a191c32286db1cbe0cbc4a68f28844f002405183fb0cbe105c16782271e1600cc81585950b85105e01783fb01462c7c32f84171e16153c1af4417801240ac2ca86db1cb104361fa865f021a332488b82ce882b0bdc1af432b83aa0a2a086c2270cbe39940868b45029e068a166c46f08f63182164c7cb0fae1dfa15fc3bf096a0eea034c0690e2e11c2159c06907f611c4161895f112d026e4a98c9480d3052401780690cf219bc33a884501360fec1fa80850fc620944788b3f16662cdc50f899d19e2343411082690d061afc745426984da038c134846f1a0509b62848bce84d30d3c1a682e105be0c246f585091a05038e23d8ea6813701a433c88450cea19bc0a482c3005e13844128269010a1f8c4788b3f166e026c50f899d1a1a387424386c90a16021c0718deb01d2) (q (ReplayFast.packedGroup 6 0x20e44db83ad0fc625f47e643ad92662114421874716a624544998833108a210c49f824f136e22bc017807f026e05e44d9893b1432313c24387e11a5e0d3c4e286a91e6a085446f81ad0f320eb24e2c845108626fe3a38874936f210c422874710663a624bec07f026e05e44d98d0d189e1b242438d2f1a46021c5678a22927f1d1c16786630eea1dcc388802f02aa1b8c37086dd1782193432488c31bed24ce4ac8843108a257c7c94915908621142968753105a2454481491b908621143a9852d120620b248ac02f108614b446b89590575235e42188450ea620cc4168c5f04c633143768d5e91931b3c38e8667058e1dda262c90309063eac46188c51192228c452878708321d342f18749098a2032464c48308ce32fa43ac71110e91e063c083db05ee0d7c1ab90cd00a6042245ac0fd104a1b3c3ea87c90fc61b4c35488b5177a35ec45f827b04b60e5c50181a914d23b0463c836d0b9a11ac0ed857d12e600f403781f3042627644e98c89157a299c6b7862f0e6a04a469448b581fa20943ea87c90fc626c44ea89f91ade0f941af835700ca234405988d7116a173446481a90aba239e12d8b9f0c012326473825b041e27c40ea88c91a6d239e0d68d370426150c469c28711a60a2a46bc24b1961234e0a2873517f522d607e8bd114d2280c5a0889b117e26c44ea8a971ade0f941af806511a60bbc5e4839b03a222d410948d38352157412d820f0b6627c40ea8f6911932ac43828b8e917f2ef46bd825b073606a417748b5946a35ec51989f314b6096c7b48acb03f62972459cddb118a149c6234899859e0fec2aa48939d520e5a432c7e30902315444348558e221d1c4818855214623ac63e8bc090ab239c48f484d8e8e198c87a47fb94ee15123d4c1ab08ee084462885448e2b1cd431846f9856a1b4c328c74520f518961dc8625076d14661dc83b7043321440a38b06830b293463384ed0b9e0612100c4b90186319a0afc00305be2f1c6334151a1b60272069c95112c61d4c5fb85af11d63f8446189030e92247c25e86e102be01843284029805e11c410080f510461bf40148d4d136232245de8d7b17ba2bdc70886032006173c06983fd0d7632cc33d8f550b09034e238802f02a2250c29686fd13622ef400c846f1742034a014c02f08e2054410080f510461bf400c802907fa39ac23789b1135e32244a181011af62f746398af71c22272c30186050eba340c44584110aba1564598908b14de406c28c869d1bd632043d487f710a900a6017847112aa381c07a88230dfa332438a865d136202046bd8bdd073618144a1802917ee0d048254201840225744a189550a5a2eb4462821917ee351210cc94312aa08644ae83f708ce08042968bad118a10f42708cc921ee1bf400c813b0cf6223435c8d2111d620cc2df8789112a131c273807f11ea05ec4d889af19122ef45b58c7315ee3d5448b90030d062b2c40a8d0317a20c3415f442d95b20d7a046c3f3085a131c63d8357011a00e2263c3f311ad08664ae802e803300644ae821888430f6c73d8fb8843300644ad821885330b04113c6d31099086610c801908ea11e423b841d1bca089c1058139112e131a113c01908ea379410c841d083e03cc4f089f1191228cc45084751bca2d3c66a4219803211d423c8477083a107c10c8299044e1084263c94511261ba2210c82308421be44f04227928a089a210c0dd01ea03f433c900e8533256c00c421992ba0062070c16710d23ff200cc41d0842107c206841b08ce00bc23f847b0032375407086fd12b20ff482586bb0aaa0adc079826513e232244a188671a9a2fda070cdd5057625b466f84c707c60fec41180f5073628d45198d5115662dbc4a080f51baa0aec3a580e10dea1c243b883cd18523c92070c0f5104600bc30189170ff623fc0708b64803300bc23d847f083a108420f840d0836119c4328d55043236ac1f185551c660b3c079826513e227cc6448ab116e20a6441089171d3e1814301894111ea1fec60d88ff0272173c5b2817b0032327a14cc3e31c6603cc017904b0222361432b88331a3a2c9210ccd55005e11ec10c82990cf232ca14cc467005e355423d821907f60b3c2aa841b128232a210cc467083a00bc23f847b10ca107c09b821912b20a6210cc0b1026e22640798265043227c2454c76b0d71229e67288a190460e6a44cc2c719ca225e41180f511230e6c71a817e90cb1bd437e8709058e367443280b1131e380c44886cf18f52246017808110420e1c7618ce5136203d47c14865858e367415986631c3d1f0e79c8e228f3b156c3ce47bb857637723dac5810b691e8635f90228e631b4c7f247019a1a28643e88e7706950bb607d82ec8d8f2ef412182608d8b10046ef46bb855a40f2357c07b1ca5062614d8965053625440c4451b9736062a0c4c51b1206146c36386a90312448463b8c7b0c8f30ec49b41898a361b1c14d86a9118a3f840c488a3114a238c63b841909e213567da891d097a3be485041898a36240c35486c70a3632fc14d8cc10d8a02747f080f30dfe231432386bb0d5e247c26a842909de12bc25986571a9a26c46448bbd14fa09940c485448d8b146c36286c70d521c043d08731119633d463b893111460e3c00ac42900291e8635486c70a361c0436291210f420a6c63d88e9114a25944658c77184e) (ReplayFast.packedGroup 6 0x8541a7834d1df61f346a484911ba21a4c7d7412181be048402d871b005e000432a87472155094e000805b013a094c4af89470e3619bc31a425380b6027414880df05760484296874b09c610142aa8ddb08aa098c6194121813a251c00040df813a257c000c05b005e021404e87e301be00040878253094e01a42a99099112a3b9413482cf024109a60178149108a02143f1829b0e5e184c89f8d170afe09a48888887103e2604445891387463ffc1364269967e2cf450f899d18ae09a4777875c8aa702744a6871b0cde0b3c78185530c29129e02d84a7103742643a889191165203e5d488e31de9129e00087850a79000604e80df00b600bc04287e304a6101425387bb00020f0409b80cd135e26cc5148c73143221141348b8112d5129e129809d01be016c01780850fc60a6c2538001078204dc30980cd135e26cc6a88a2918e628646868b3d108a09b407185b90b6e4444443888b0f26200e2bf8980894f00bc14d80df013a094c02d80850fc6246c138894d027614b484c8f5f030226c44d789b3191235446bd8c7319e2313c50c8d0d15ee2cf431c8ab701c616e42db8d492222221c3c9857f17a226044e784ed1116079c2598363057e084c10784190666384c48c8a8b04b20e42129c05b09c5037e02d80df07d2094c167851d0827129c2aa4253813a06464a6816197c2094c6ed40df80b60274148802f010a1f8c06f824f030626bc4d98d51037e313c50c8d0d167a058427180e306a204e4888860b10821ce42098887032232f42dc87931302222c345c2370a1a0a32305d09f10e609aa209c6bf013a1f8c042824f0306354459e91111366343409c8a19135e33c476c8cfa86a31c6c32a83510d5216e42ec8d6a86a3195438d8d7684d72f846094161813a016c148802f010a037c12781831aa22cf46448af71366343450c87e305360b4c2db8e4b04e21cbc414911116521d7437d8aca81bf139402dc09d12a6027489881612262027402d802f010a1f8c06f882304d60f044d98d511a1a2cf44db888684d7027415d829d0276200c47840dfa262027402d802f010a1f8c06f83c1136226cc6a88bbd1432343459e8ab7136e221c489880f103609ac163824f15020984132823519f23f0c1048fed0b0e16da135c09d00b644c401780df078226cc68689b71aa22cf43f18887122626bc4d88bbd010a0a7441484e1049e3cfc2c08b1881bf44c404e805b005e02143f182bb053a04ec2708181136226cc6a88941177a28646868b3d0e9623c4489880f10362a0438787710d5216e42db857f1ed23f0c34980df04c9016e04e895300b5070e4e081c280b744c404e805b02c319bc167894116b9016e8988161005e021404e87e304d6208c4a08be106a20b1c1278d6f136226cc6a88bbd1af6343459e83970736415444382df1066104c32a874715b23cc462f805b0b310d46135882302c20274898802f010a0a7409c8181136226cc6a88bbd1af6343459e860b049e0d42305c09d04d6208c3f18161005e0214898829d027206046a88b3d110e20cc4a08be119b509ae0b0809d226200bc04287e31c960b1c1278d6f136226cc6a88bbd189e28646868b3d158a2be479a85b90b6e15ec4a08ad91a9220a4575888704d61a2c349860b04b909ae41b87e3159633cc7b48a13151e1e6c1354aeb92263cfa56cc6550e8e21dc7364ac5805e05848988e4b058e093c04e8d6f1aa22cf44d98a1913622ef41ee80850fc61aa435986bf12822f845628ad9110e20cc7db8aeb069a0c1c03a83d719de05ac5d48057175a23142324aeb805e11ec1048eb504b52b664898f3f04ca39cc565830f03562932562c655228d05864038160878f098c6234161a2620aec0178085013a1f8c725829d0a7a208c562894102c203c40c189b1136635445de8d7b1432343459e839b072e16dc6a4882922221244594839f1f762f220b0c74b0a520aec0178e33079a0f1c0b0906d198a317a562c09d22620aec35489410e96411a55bc3091bf10c0e150830305491ff61278261046a09947398f3f035a04c40338acb1692208c0bc89b11af62dac1cb83770ffa254c3bd8ab39bfe245a187c46f061e0d3241ac835107626022ccc8c30b312a960798d6e94eb062407e86ff0eba2bcc57e8bbd13ba32147398e8c94df2fdc3a48a6d920a299e54e833e816f099412f80b7096e319a52ec1ab149f107410a4a4592ca2d6a138c965129a25641384a298e9a427c7b84a238846007c65149f79c261a4c64d49c7861601b41a6497d80fe093c0bc473b851a0a1c0ea873a875b210c4228833005e24544998747127e01fc127813702f226c44d98bdd1a1a0eb44be89b710421c2430186050b96155c4e3865b0d9e1934324859702d2405c2e449c7922a20cc4228843126624fc12783ad005e01fc09b817913622ef44d98c4f1a1a25f44db87091ce62f744108605135e20fc41c87e31a3a1dfc77989c70b3e276e79a8af91a05271e58c85b70d663d424e2c64d0c9215ec02d8b19203a05a24dbc843108a1d1c0178655136e1e6481649b78caa44ea4bec953075b00bc419884510862454499893f00fe093c09b8179136634343a383ad0e3619543b687991676240c2ec8bc1126a19242ca88cc8f331aa4422865500fe210c3a388330fc616dc2bd8e6c875b24544198845108624cc49f824f005e)))) (q (q (ReplayFast.packedGroup 6 0xb4c46288c70d721d8c62f8c4712160ea2138c09d011e08fc1c38095000209c432a874719ca201c2548bad0a921c3c4628c5f0a1617647eb860e84e309c404e423f812a138c04a809d175a25044a98001012a123c291879707de00bc0478781118a3c148a2823e833f08dc14381fb04b5046636e842e812b02744b08119012a129c54590991ebe44cc337871b1326240c2af819e84470d9c13a90390725067e35e88e11e2505ce1739040812b0464089800107e2043c047809d0446256c4a78965213219bc38d86191dee05cc04a819e844702744ad894f195e25942748a28823302744b0809d011e18e41c381370a06256c4b281190a7a02040c08cd7135e3544235847718e633c459e82750446211436b854d06ca1b6c4458aa919ba23c440f8fdf0efd088e42a82228a7b027431c8119080e023c1c3800112b6259484c8503026e12b43698223108a14f44d78c73077e0c1c6d2455f897a13ba111c71b0e9a3faa08cc09d011e18e41c3800112b63d7c4b2871b2132140c09b855f023237b442289b1135e26cc6448d511856135c5de8c7319e2343453e8b3d176e106436b83bf044215d42a288c515a6020411184770d5219cc34b8887039a284466e83190ffe40da0e6ccf3111606b40e64697813a22143f987930b7118e6000809d094e253c657860d0d9515ae4818749126e1b9c8508fe08a7b023c3698b4f0e3a11ce1608f3c845b1aa4116408f8a7a000423983fb056e167429e800108e60fec898808e8a7b11cc899853c8aa7230c3df8c5e8a23238430344d380de3a4a047c66f05722e0c0478089020511ce000809d0e4218e42a9802f057602045758cdf01e235bc4d98d51189e343459e84d30fbe254c4a386c91df61fc43e688f12222207c5e88a890a2211cc7a28f4b0ad5144604e80010c72154c15d8cdf005e1c8457580f11ade354459e84d30fbe251c4a987f111e2207c04089b31a1a1b243e691110efe26244c085b70b02211409d8c4f135e31cc4d88bbd0e160c6415f44d38c72154c15d8f61114e1c6c26985110a5a3d7c8868ac5083114464538aeb013a154c31c82bb053a211409d802f0e42000466f80f11ade26cc62789af18e626c46bd8bbd0102358434b88850faa1f241cb839b06ce33743bf870b141a102c28882ef077e06a400946978aa618e415d829d15d600bc390809d0002337c0788d6f135e31cc6b088a7108a04ec6a88b3d136634346278cf113622ef404088f11052444440f8ddb087a1c2c51c89810afe1a5c2db862f00061afc63648a78aa618e415d829d000200bc390809d15d6337c0788d6f1aa22cf44d98c4f136235ec04089411046205c4538e3711e2384466e87d50f9227943bf8a0d0e1e44343548a5d048622fa385cae113ca27343908553005e020431c888b0356096c132870b04861a0435f80051ef92bae2a986390002027456ec29112a61e624b6cbe707a11e661f18529095225b22a9c09d12c2154a3c9c7930f31154e31c8001013a09a44ad894f0e361d2c84c8f5f0aa63f2448186bd11c21d24461861109820ea42ee86f284d302744ad82688c7302744189133005e020414d872112b209c4271813b108a03c40c089b1135e26cc6a88bbd1af633c46868b3d1eaa18e46798add110a33741b3839695bb221c2db9111103e3da2418ca4501391c8639084e515ba1c74390802f055a0004846852d1b3a20c426e874b0dbe41fc6b646df879a3a3c70281cb00ae1b7a56ec721159f44c42724ac5918a3012545c94f013921f63a582af03d614e470247958e8a1e52390c09d12c21c82418c6551b41046638d86551986176408c8f3a8f2b0ad436987708d1314bc6164495892a128420c4121907220fc3bf4001813a00044b0812084a731841dd4121813a00043f182530242043c4ad894f195e25947af86891452120404281490a062114595830d10ca151453b8a7b18e6286436b86690fe60e343ca8799960620c2365cf5f14511a2633782cb1ff10486129809d00021f8c0418121129e32bc4b28f5f14523b0c09b89b1135e26cc6448d51037e31cc6788d0d14fa2cf43cc88870a06364c2a2892919ee0efc240868f0fe60c34199830b151608845e1887d0582093c4e88add0efe1e4c2dc898b0d121b2a545cc8309891e6604e808304a60484000894f195e25947af8a291d8626cc686871b108a1d3432a876d0f321b4a514cbff136f21cc60942538002027412989b6894f256c04e42538002129c5148085090202743f1895b129e3d7c2a98253108a04ec0c089af136632246a88c73189e28646868a7d167a3de47a58669105223c43ca854509ee3b9c39e4a2980021c8604e895b129e259471287211ebe1d2c1578fe11f9230143b849b792ca14f2253c09d000204844b284a68aa73d7c7e48a28894f1b4c15a871b1e3109a64a78253a13e426429d875110e624643a44121813a256c00040f79792370c07b839a817f02ec31880b5817e02d41cb40bb8176031c1cb40df8da6443a02dca191a1a44bc1a580230b690006017805b0002048406f871b0cde0b3c740412184a600bc00084870d92021404e87e302422b3c1e08613135e26cc6398c4f1432343410a834f1df612442118dd10d2615ac5428a8912e6329c7798bf28243094c04e802f0002121c36480850fc6048409c81811366313c50c8d0d15f2) (q (ReplayFast.packedGroup 6 0x28f45208cf3189e27fc0ea8bbe88ff07c404e808f085603c40878059039644c484c80cd085e0524397802f073e211414d8afd15ee2774500899d157a2ce41d186330c6223c42328cbd1e6a29346818aa7059214fc2e983bb06763a32232c1f1013a1f5c047842b01e2043c02c81cb22624264066842f029221140178079067a0eec1b383651d5907c621581cb00b244c484c80f10002028c1fd8b1f123a2c4c6d640f1839600bc14d809d00b2023c8988bb5019a211409d839f085603c40bf89af136632246398cf1189e2bdc23f872f05a618cc318875d0dea1bec0f88405082507c62e5808f00b2072c5da813b013a211423f826d019a426401784a91dfe23846ed843d09223bac0f88465060e0eec1b38365094e31b40ea8172894f01cc0338f0c89230004865861688ff072c02c881a885f1d4440785111dfd10ae0e5913109c50e7e56781cba26601640e543519186181a14ecc3f0882110c538405980b21e1438742938146307202cc00100b219ac3c28a8b059e2ec202cc08f013a02c4545894d00b109a6326863b0c95045e000829282272f2421d408f82261c3c0898001011e045a0c8c4a90d71023e0898001032223240478351049e00bc3678667013a423438d8b3b0e4a0e7c14e807f0e8204e44208a4b0af609a477580a70b8d09a60c8802f06a242341cf829d00fe023c089800111920274333871b16761d04127872504d1109616f81a913150e7e0c884e286a3064400081130cce0b3c3878bb0853b044c0c880010d9e12a41f18c7b1f7a2d82134c139108236ec54c41cb800244e20c8c11300022a2c89c411d944a0dda089c09d226625640c8409587c614742aa408f906209a402cc001203d014e3a5876c80673bb44374001813a00040478095005e044c029803300b20a740e5811d06a20fec1678e9c86a321140a486c90fbe0204761913f135e26cc6a88c73189e343449d8b3d04da1f344789111103e1dfc5358b4d1cb6340c460847f042a109446f411d83960254017829d0d9202743ef805300b21c6c0898033011e043c32a87f1010204dc1638ec3135e26cc6a88c73189e343459e8f371df616dc2ab835104da221c40f88130c1e18642ed811d0022396c129cd030efe161c3db825286a3027404a802f021e020414e86c90fbe023c0198ec3136634342db857b1df6155c02c805303961fc416387470caa1c6c08988330c9e19242ed81691dd62e920e5c29d00660254017808f01621b740e5429d812a014c02c80330226023c00084a9053a02c41fd907911310a760298059012a03344818fcd0d79072e04a805300b21c6c33782cf0eed016604e895f012a014c3c2802f000212a46ed88c51bad00ce04a800107c600cc02c81ca8067000404a8053022600bc047809d010201640b0824f1ade26c44d98d51177a35ec6278d0d167a0a7401987df0d923cdc3e68829128e44441a88887103e26046ed843d03990d461f1883311023bc45ea8a868067023c14e81390002025402c805302c200bc04e8113049e35bc6a88b3d135e33c40df89b1177a1c6c1f184a90c16210443f8d8d0442172c2bf8351115614742aa876b00650d460478739013a21040898095005e4444443881f17a22a9c6cf850d0a263664352825a856724147788bd8853b016432a8001012a014c0b0802f011e093c6b789b31a1a1c6c04083e306a21764019c113012a00bc04e86150c1e3bac0198b1101522c8a0b0c2c71b39016604e809500a625344af816080a702744a9809500a602740478113021e016400082b312b20b3c33784a916ba390444c41cb8cde0b3c0a681030112054c0d14059900e0254000805307f612a4898866f059e053444c81031b56022421540538226208c04a802f011e02740408053026e3b0c4d889af1aa22ef46bd8cf1167a016447888450faa1f2411081cb049e3d1c19341cb822602740478095005e02040298ec3135e31cc09b882300b221141368d51167a23c489889b3189e33c44d88d7b058e1c7413881cb1932205c1cd843d19ba222c2118a4e839744c438e80950002423478b82c7013a00bc4a984a901ba151c26e8e0311d61d0c62386ed0ce2072c45685730c2d09c635485a51fde18ca02cd08d22621d1c32a8095013a023c017808100a63b0c6a88b3d1366313c4d88d7b0226208c000829d058e093c7a18e11072e205c1cd8059110e1f543e4870f0efe1db450686a914ba3a3475482ef0886145a02cc0811d8626cc6868c4f026e220c1d880590b7212443cd8121141a297417740598e8e020435486b30d7e1db467686f513d9014e846809d022602540178081011e208c00083e317c2256478b824f030626c44d789b31aa22ef46bd8cf1189e2cf41cb839b05b6254c25482710272016444382210faa2c8c1ab8053015200441738a5d05de280c5058a21073e1ff2173c6bf0b4a2b2c31787ff04ad016609c8823049e02040c189b11af60e5c1b0839b177a26cc68689af037e20cc441805907aa20a40b580b305ce1afc38384d31e7d0b9e41b8a5715962894230837705d608dc25a8b1484e302545f0800107c621dc3a38ad91dd2166462f423f847a2f62089c09509c644c41388113012a19bc6e2810f011e08fc00083ef059e06947a48e2684e30254271809d011e0254017823f070e00041388953095233942708bad0a92) (ReplayFast.packedGroup 6 0x4a42a28927134102761e884c30982247c3b48cfe80c7256c031409b81760dda031c0631119024600080811c01018e4a28866805b00b4048829107b613a426b8419047a026c11e852f07b60bdc17a89a71ffa0f44439886f06f60df4031861a81370d5c4b08bb681230244294809b07b62eb411e848f12d9026e1ed89a705ea133c1d3849b07920d5a048c95b0059018e00787bd03de366c1a98062805b00b4271802d07b6135c44686570fea252c5db4033800225d45fc8bfb11cd00b67658001006600b4070867b01220aec7244091800200cc01680e10cf61d1429783db111a2e6c17b837905f901666a58000805b0f6c179873f06f60df46a3843508521e1c3d28ed1005a2e5a019c3db111a0f6c5cd82f707960e9a000c00100b2040c1668269019a0b3401780590122121c04e87e1014e0e7c01981030002407c0a4884501362d3c03f89af136635446398a19167a09b4888819c81230b3408182690002016404880cd859e3252048c09d014e0b340818001203e0e1c0b28033013a029c04d810300020b3480f8b4f135e33c40668149108a199c2e5860901a218bc2bd80910b85059608182690e36000433380590c1e15b44818f52819b0b3400081030cce033416780a307f60692066c059013a05943e987c70066029c1cf809b020600041668269203e2d3c4d8824f0e360334409836721a50596019809d014e0e7c04d810300020b34134901f169e354459e871b0672199c4789111103e185406685dd0f4d0336019809d014e026c5a789af19e2040c0a488450002199c30c86150ade172c2ef862f0e2a003c01e8978814f040c00080cd014e0b3416790b4814f03340008103059a42d42a880330136059404e839f169e016421787e108b60334166802f049e348c18389af19e2040c134871b0272000433384251dd6029c21588730ada183c2e58e710c5d10ae5f0842a884b040c134871b019a0ce4439842488b70334166810304d22f844198c12885f040c134871b019a000416690b50cce0f8c21288730ada0ce42a7860f1de20d740688090885739f46d4442582060334166826904d50e7e13482cd09c509a6403805882cb040c00082cd203d045e64688cc821f01b403c8bc8819b02744a3805880670594087809b0066040c3a0870f022e03347758268868b06ac12d41658002040c333870f0e82045c2ec81651d7215bc3074033820617643878032867b1ad45654331872e0e6c1758322839708d40848d371335042611b8235177103362ec81030e1e043c00086670212165c1988649019a072a019c0010066040c58e4269a0fa040c000870f022e176433382688137016404e82cd02060004163809a8673000408186670ada1862166c2cd01390c864b0802e859b258402c41f19a2a18c20e5ceed1db905ce1f18e9c82cb0004329826882c70c7c190859a820702744af805881e30e8c6814041951e26042c887f30082012c0c08cb7077503360b280b102c5023e09b897d1366313c4d78c73037e01fc1278a4b15320e8c06a83bb061639d44bc86991e69016602c8001227201640e5802f011e000404e829b01e2043c3358845226242640668895073e10bc3978149085607c46ed8919123a10f44598913094e1b9c248860f01ba040c2ab803d02e62ae45608cf1157e35ec4ee899d09b24154409847f084a3cd473a82cc82e7027419c833d110a05ca19ec3392262016484c800101e219ac48e81cb123222cc25386e70c1e155c24880dd011e02740878845073e00bc066842f0e5e052421589131bb610f40f888950536127c2648a4d1a062a9c1a2872f0c6218cc3bf85d50b12000c777845a867303c4087808f00b2072c8989099019a10bc0a4872f013a2114318863303e200bc14d83390f960cf42328c750eb90ce6898805921320004078866b123a072c48c88b3094e1b9c3078557092203746ed843d03e210ac44a808f013a043c422849f06720d163be88131dc50ce60e5802f03e201e4078810f011e01648989099019a10bc0a4872f013a2114318891d094e246445986e70922040c01e80dd073e3c3411a8339147629045de89ff04b607e476f43398856023c25380f12262016484c891d0396246445986e70922040c01e802f03e201e408780cd085e0524397809d108a18c478683650c660e7c4898895068a0eec0ea8e7506720cd476f81ab13fe26a2253c1cb00b244c4783447f8292211403c8deb059a0eac19a8390859b052442283bb21f60e3416681ab13510d160f8809d011e10ac078810f000201640e59131213203342178149108a00bc0368079201505ce1cf81cb005e0a6c078810f00b244c484c80cd085e1cbc04e847f0eba1bec0f8808f029221143198631068a28f45208c4f13fe0e8c0b9434581e2043c0478059039644c484c80cd085e0524397809d108a18c4319839f005e0a6c23f875d0df607c4215826d02e627544e98d7b037e129c21d83451596000c00281d51dbd129e1b383bb066e0e4a1a2c09d208610ea0b9cf3515f229346818acb059207542e98172867b07c404e808f085603c40878059039644c484c80cd085e0524422802f00da01e419e8345158226741dd836706ca044a1a2c0f1021e023c02c81cb22624264066842f02921cbc04e88450c6218cc01781f100f201b41cf86fb05361f5c23283451d5e))) (q (q (ReplayFast.packedGroup 6 0x84c829875c8a2300044ae895112c6142c0798aa51a9a05fc256812901a5142e00083f309b33324446867b17ed133e00086050b7216cc40c882b0f5a2c6a253c2150426384c35185b288570654016842b12c6257424ac0010a0a3dac7f0867b19ea31dc6048433892e3042215c1950bf600040ca808112c625744a88c2b1c02322453e854508ce0c4e7f08dd6848b00044458a0907360e5c1b382450b721abc2ad82ee848b00043c78313163615743d685b2832b00b40ca8245085610cc227c505089e11fe61780de889f000428284f709fa13d44ad8543092a113a22dc08110521a0a227c00101e635bc6a88b3d136634344d88bdd1af602043a5847f1a06293422787d50f92220c449849f0b5e277c22d449f827610ba23fc001010203cc6b789b3189e3d2c6a88b3d135e33c44d88bbd0e96106c0d5890308fe096c1328215041a24f444382330dea1aa435981cf197216941538c9100a604cc319863c886710ac1228195005a0dfe4ad894f0e960dfc000894f12b610cc24ac82509231d2c27484d712063f24737841881ab11ac23b86db11161dfc513857f01aa18ba219c00101e635bc6448a7d0a8a11ac23b84671aa22cf44d98d0d13622f746bd8081129e1d2c4ad84330b5e116c44384651c2213a423fc74b12063f24416446588d611dc36d8a4d089f000444381211a32156c382844f0b71116e44985bb11d510ce00080f31ade354459e89b31a1a26bc6788c7313622f745de8081108a04ec36b88f1077e1f543e4842f1312340c18c84b309721604308826104f618bc35485eb189510be00089af19e226c45ee877f0b9a02f430086030c5e1a74115442b832a0914212c2af12b6253c71283798e3e44342758c111f922b12122c961032b00b40ca824506f219840f78e25084a141483b442599aa02446448a7d0a8a119c1d3825110c230245fb8c8d10f50e9e3308cf486f309140ca802d06f213d4282839f8e22240c60985f918ed0df60408f4b12ce2de45bf8a470356113c10a4379805a0de4122819506fa1be400080f31a9a322453e854508ce26cc68689af18e602047b9846b073e0e9a1e5cd4d191229f47b98081136634344d78c731ac20d4c1e4c44f14990e9e65f86a90e220d4c6df439f800203cc6a68c8914fa15142358f73010226cc68689af18e622544528a5b09de12cc36d8a4d1702259c227835286fb0004016837901e635346448a7d136634344d78c7313622ef409d8245032a0fcc274888d10660ef41df8361060e0e9c26b82f50a8a15d45db841906ba36cc3a2837d06ff0ad4369907a86fb00041de80f3015211dc01e837d0402096a1bec3bf03520824339815c86f309140ca802d055e389427583390da61d841bc84f50dbd0de6122819506721b4c614802d0276335c0168195185602446448a7d1ee626cc68689af18e6020471282af08d60ce435487611d1e10cc1a98fc90dbd0d4e000813b10a635841de83bf148e222c1b38a0f0ce6260418c855b1a690ce638f8338848b065401682450cc233541b7835309ea14145fb8c1286df0ad45ab435381221214629424f855e1c7c3b94245832a00b4127824512960d4c27a8903182624e442f811685fb121417e4353800203d46a68c8914fa26cc68689af18e626c46bd813b0a8a11e446e88db08da0b34035807718c20ef41db83971096214418c882b1a3d0b3600087cd0b7216dc2ae857d0b0205744258102848b000412780f5005a04ec0ca82af0e3e252c3a587710d520d4c0408091090a339c4d889af136613d427e84f71af633c46278d0d042608540e782a1054a09140b6803d06de27240f3857d0d420b342d9862d0aba173c4c3436f948e06bc2118fcf000d0d4e43e8c1086730abc78c424f8002065401684e9185603cc6a68c8914fa252c3a58fc909ae1064127843d0a8a13dc17e82b5092a0be217ec9b3189e04ec04086c91e6e3d2c1098d030d060b3600086c9136634343e689af19e220a435087d9017a1dfa134c7110dba1dc2127c467090a0ad417c4195800200b404e800b0cc2335471280f510461c2471b81951c0226c45de8d7b17ba098440b884e83df1b4c7994195810230a479941658002208c6bd8bdd072e17841b290f082bb0ef41df836f0d3d040e6e58000805b00b40668a4515ba033600083e3020602742ce82bb1bb608f4066837e820700043cc904b10d2033633d8ec8813b065400040638a7626da016c001005a0f9c4ad8961129e259429d80a7182621dc439867d11460e3c6048b570ece3442016c063013a00b44b08965019903861cd80db847a1e2a068c6d311e5033600082b50da61c443e1402d813a018c016860d019a12b486b888c819b39ec692852f056a22345cd903102ba033406d84ee819b303c608409d8002018c016809d12c2253c4b2853b0e96029c609883310ee21b4439867d071e30245ab8e250ece22bc49580010122354459e89610d52209444389b3189e26c46bd808101ea0e6c16d835706be08f40fb85e714ba378445a40a780021d2c29d8bb71206305c60d88e50e2219f4029409d80c63494297809d0c1a22344338b9b10c6252c1c78c091d921dac3b0887b21fe118c150409d8002018c692852f005a02446448a7d1366313c04080f508ce22344198867173621a43c4860d12963b244518497176e12fc6088f4b013a) (ReplayFast.packedGroup 6 0x6ac73a45679292251c4a58117922225dc15d82251c45019e2b389630e16159c03380f31222252c5f780a509ea140c889885f1206045c49c40a5873235346448a7d135e31cc09d89110a8a121436880a519ea20cc42c8db9077e0c1c5d545678e16019c0888567209620cc09d802f07fa167415d858901e605fc4d889af19122ef46398af72006376c13282611eaa10f40d58acb040226e4526470b80ce1c2c4b1870f92223b22385c06707ce04442ce8fa90575019e4b080670a93151c27140678e1e177437a870b12c200bc4a3895f01e615244228d4d136226bc4d98d51177a35ec6788c4f167a23c43e387d311b2236c24f8a0d13d2019c15d8cdf10b6096c0d588be80cf2f745de813b01e61c5c0398067130e08d42e789a50c5e1c541b989788e2f3cdc10a82131a5e06a40e881d3039a1a9451c82068a93196c1bd87470ee604dc27185510a92153c4488c1312060b6c3e78d3d188d1c3e3858961128e257c07984e3044a376c2a38527091e1a2415d837b0e9618d43b8813b0b7e224448182db20ae311a344c4e30a8e03cc6f68be513622ef46bd8bdd0d111c2e4b0894712be03cc271829107c605cc2a382b30272376c2a780db11211a2614a85168b2b14ec609445d89d22ffa1e7ce630c9a165482c437b8cb61c446d042b387c62f843a388771836313415941f78246138a0ccc2b5095a1b4c63d80cb033211742978d3110f506661e78db106f505d60fb8174822b0abc3898198820b0f9c08a8105134e0c7c31f8b9b05ee0d5c2518689176d000644b800080330064000470994ea0002383c9e1000100a601480008e0b43dc000414f829e00020e3c1c7000106160c280008b0b16140004703a1f20002176c2ed00011bfe62580008dfb1e7400046fb8f860002192c32500011bde71480008d5f1abc00046ed954a000228fc51f00011b9e5f5800087170e2c0004087810e000236fcd1900011b2e4d580008d5b296c00046a5978a000234fcfb100011a665f88000823f047c00041238246000234bcce3000109ee13d80008d1b3d44000467da05e000205ec0bd000110fe21f80008cf741cc0004207840e0002338c9cb00010ebe1d7800080930124000466f990200020f2c1e5000119ae44f80008ccf2cb4000465598820002329cd1d0001193e3c880008c972b7c000463d904e000231dd0ed000118e646780008b47168c000461b9c16000230cca9b0001185e55680008c2b383c000460f9c0200022f0c5e10001182e70c80008c13398400046059b9a0002301ce4f000118067488000824b0494000417582ea00022ffc67d000117f633d80008bf72e3c00045f79a1600022fac975000117ce67e80008be3268400045ef992e0002079c0f3000103d607a80008bdb17d400045eb8bd600022f3c5f10001177e2fb80008bbb1c1400045db8e0600022acc5590001176637b80008bab17bc00045d38bda00022e8c5f3000103a6074800081cf039c00045cf8b9e00022adc55b000117362e880008b87173400040fb81f6000207cc0f9000115762ae80008acb159400040fd81fa00022cbc6fd0001162637f80008b0f20ac0004579903a00022b9c815000115be40c80008adb20440004547904a000229fc5fd000114f62ff80008a47180400045178c0a0002288c70900011366301800089432fe4000442b8af20002210c82100010d5615a8354879f0ad411e81eb079e263487943cf87e60d721bdc3f31ffa0f54250837b084108fe1f388670a76349449e8f77120a2404082823f08310f36000817d136634344d78cf1149618bc39285eb12121dc2128c00102fa26bc4d98cf11a1a36bc316421f800229e453b8bdd134a33c4817836d1ed218ba0cac57d0e66292a016c001005a02640178195043e03cc37f825112b235bc4d88bbd1af62f7427188251c22181414acddb0736099421e81b684a3000404c802f032a0ff414a904b0952332433d8bf71fb2094214ac00101320ff40ca894909b1087e38b83cc832b000404c802f005a0aec66f80f5043e20946b78d51167a0a540ca87bb085614b446b83ce885700043dd882510860f3e44382bb1bb6151c1e741958002026415d8cdf01ea00bc016842b1ade26c45ee8d7b177a087c4128709032912361778a0713c50a5601787df128e0a54443442b843e02644588001043e0264712867d0d1a085a10fc099043e04ca1e6c2ad0d5a369a10bce250576326426e88c5042e092431e8d8e852f151c1e642958a5a235a10fc00101e6026415d802f010200b41fe859d19be1c244118e0113622ef46bd8bdd032b2a041328261073634740d582ef043e280a099c3fd0d7502660ca89650131034e0408189042902660ca802d08560136000851119122bdc53e89b3189e26bc63989b117ba35ec5de895d12a2258c28586ff01e6099413081a7009a119c2a18133091a110404c813b077e20cc0a8409992a22574481875117ee034c3a482971d720a5404c8c0c891b000420f8c3f091a08047088a61072220ac502801f05dd04ce00080f30dfe099420f82611a1a02040c48a8103f611ac267855b04020e5c1c88819036e0bbc11c8a0312e62dd45348133062a266a026c00101e61bfc5de82610466151427a84fd09ee144c3a88903188e1d245fb8c7718e2228c518804d0006106c0c2451380021bfc040818905b2)) (q (ReplayFast.packedGroup 6 0x170c2e7849f087627a4544801d0ad2290c13d82bf0485003e02089590d9e0a244ad819100e600bc1d6842101e601fc0c18d51167a221c3eb87cb0a2226c45ee84d9001e170c24f843b1456023a007c95b00e600bc1d6842101e601fc0c18d51167a221c28889b117ba145c2ab84d90b9626bc02089590d9e0a243a3865b1c2e170480b80550af6003c58c801101d61ffc063811281d71444079807f030626c45de813719ee143c075407392b62564039804105121e4a039c65101ea256c01784210a221e5c0398e6b14ca26c45de8d7b17ba0994130839720aa145c34c81ad0972030c1bb84170ad101ce3cb865112b600bc28880f5008225643678421051212a43cc83e3086e31ec5b08b4f027201cc44a8307136226cc3c88bbd1af62dac0328a8104ca09841cb8917035a072c084858b18d51e5e4ad828917c201044ac86cf0e8e196c60d86e30ed91946144895b008225643678b8d0d710a260208941129a253c14480b10ca10a264a7894d00820a2407a80f30f7d0a264a7802f008225044a686cf0f2e01fc1488183136226bc4d98d51177a35ec5ee81bf19e2313c59e87c70a8e1f3c4208739027221fc44385c309ca0b2451587d70f9626042a380230bba33cc0ea82888f9f253c4a08041129a1b3c1128a728f8f250451747c381e630aa3dfc3dd1c6500de01b842a8f7b1b3c8898c77224224ac38885f88f6f1b5453647a78c8a21ca399c4d714cd166e399859a8f4b230c3c38edd0e9a178c2d78fe11be60b546f446d79fc223aa275c4eb17fd1a16169817288e71c7c239459d8d9e1672047c07f030626bc422813b18e626c45de808f0e6a2b2c13d8237050208d41ba86d685130a2414784b7046a0ddc1cb40238a8e1a6473984d90a2e10ec16489db0b9e1a145448323004615a232ecc150e22247a2e3c6cf137d158632e85610b8d146e1c7851a8f3b332425487971de216fc1ae465185761b3c3284797895222ac27147938d9e1e8a35dc9111c4904461fe81110d751e4617f8be88f1b1d1c80a478b8e2644323c2cafb14491c5615a8fe6885f244476543cf87ce3612033c06713610c9e3d6878d0fd103ae130842f04c90106020895712aa02744a9802f12ee2444088848700fe04dc76380f5104638ec4d889b31af6313c50c86151c221a440d98327079e03aa193cd2f0e420c9a2c8c0030f0a15a2039c77d106e04e42e184d9156a2aac66c89f519e23a7c0bd87810e2a01cc2c88a8d000e29543c2c23504f5008e01183948f0320dc2e1862e8e0b03d438247778d4a0c442fa47698576337a3b3c0b112ed04764118d7b17ba18541cb8523082202ec2e1811c8ec7058c1ae474f82721ce428381bf19e2355c146862d03a6173c63446c1922218d601782bb0c6a14b43a586e50dc60a8c150893900af015c662454b9a7603cc6a644db92222fba217c1ab1a710f3e81d8487136628643488c4f1a5e06cc4d78c73085e136c6818acb0d822be2192c2f1068d05e63a7842a814b0fcc63b885f05ee40aa020c041064a152c0bc8963129624441e78503185603d4664840301490f3e38f8911212505e62a583250082258c4a5870f0e3e2444241909521262b6c03f83cf01ea05e46448a7d0a8a152c19289631296219c38b412f825e04d464f474194260c6a39fc18900fe0852385c18904251ad61c8856f06ed152e4b08324879f04a409c91270e8e196c1e7437b8af215b45e84325808213920d9c7db215d06be1b28396822f09b44c48215042607440e983191a060eec0d981af06ca34da020c11712c60102033cbdd0a2d010608b858906f6019c079802f0536121c03f895f0a9611c429684cb030626c44d789b319122f746788c4f14322bdc39082150d221d740d486a10d6a20cc5fb8c7702761e2467983250bea010431746b58e4a3e122a5c37b022e257c336411786f6019c07981170a96120c385896112220dbc03f8399027635344d789b3191231cc6788c4f143229f4390873f106631dc7bc87890a8a13dc35a85c3017a18bc34e8c908d6b1a4453589811392222c79a81ab11b21ad410689c703cd1cfe2a5896122251c2e033854b0906045c1bd80f30a0625843858c531a991c2e3a390d905a21c2a399c0090855152e08b837b00ce0cf4488854b0e2218d22a5c067022e0cf44888ec7005e01fc243837b01e604dc6648e3b135e26cc6a88c73189e286469786910a9633d44198c7704da1e243908acb0bea2d9c5e888fb0ade0d9c56a4721835a1b0410a454b97ee1d1c609854b21b10cf6017807f090e03cc3f083ad0306348c4d98d51061a313c50c8b3d110e15e42a3856d19f22f4410a86c106791c761308c850d32370c0848390840f170c103411786f6045c43391128e37335c38bc4f518251c2e36888748b3b1c44887411792c20dec03380f3005e045c5f0848700fe1f841488183136635446278a19167a34bc1a785670b3a177456584e308c3151c1708461110d16761bd80f300ce00bc08b807f0522060c4d88bbd17ba26cc6278d51167a1f842438a19069e2f842b384e3090e34bc3f085471ce60b8426c888708c2173c56586c11d19159e43b8c1286f725244a585670162019c017837b0576251c4888ec70b3a1bd4711459d81e635344d78c731ac201fc24389b314321a4409d8853179a26c45ee8bbd0d3241740ce82650fb6) (ReplayFast.packedGroup 6 0xe0c006864080af0a8c02b82a0866323ac7bf805e8537217c461805e83c713a439e40d180821aa4047800f004e1ef42c480d080ff009c0478041001e078c112807f0f6e0a6a03fc041001e023c01381e3044a119c3de858901e604040c482d906622414308807f1cd626c44d98c89177a313c53e8af704c2084c2a2875d0466073c27a905086630104047800f004e078c112829b802a1d44144cc3b0e91005663b8859114644842d3801484c72294474424789d230cc20c422591ca1d4448187ae83c7119c020808f001e009c3de8589020214543978b4f191229f457b875d03121edc2a284f5177624dc3a488e31d09034639780d1169d04465fb8faa82030104047800f004e1ef4238875100a7240c4594027811e0104007802700a6257436789110e263c4a033c50319ad014e013808f001e01040178111073201fc3c9859708e2138415680f5030638744d889b319120fac6bd8bdd189e2bdc01486150e061cfc80189f6804f023c020800f01e6144408081e312ba24441128c7b197e230c1238823004e0e647068b4f0aae019a013cc7b118632fc488874b00a61b840138e0d0f3e166c3024027804e2fdc75c864c848f15c470690b119e908960f1895d08ce01040478101001e24441128715048e208c54e84b3095a14440798263136232245de8d7b17ba29f4132851f0c2a145c2a2869309fe401a131c1e312ba023c080800f1222089438a8b4f0731091e0078571085e2d3c2818c52844b14440f1895d08ce089441180f3048e26c46448bbd1af62f7453e8f5904ca09841cd839709b2145c2a281ab035a1e6c06184b90ffe15a45428a391442324c728885b06ed091e0f1895d001e2444079808f1cd605fc66483e702760e62112c00f01e615c42178d8709b6061c09d8cd7136226cc59784f70a0613f45de8a1904ca06ac0d68411194e278c54287eb040f2f7436385cf0a79078e080851101e6023c020800f005e0e640f182250d72208c1038dee844b078c020808f001e0e64017851101e612a45c68823040f39ac4d88c89177a2bdc7aa90030b09078e020808f001e00bc28880f312de24443608b7b1d8e33d465989770a5637b4411883318ee26bc4488a6517ca1e2463982dd1bd6143c20841018a2203cc0478041001e1aa436a86cf02022574238852d0ea2081c2618ba9044a23ac62f84351066219c0f184f3083200a409d8cc90a9610f42df89b1135e26cc64484c7177a31cc6278af700fe09847aa8f350426400c65c82011d6d089648584c3118a230c49584190f0e3d6c67a4207811e010400786cf12ba11c43a8852d0202139c6238749175a23844338c7703c6208c09d8cc9112216f4830408f811e250c4a884e5011e25444a182250082023c2c480f312a200bc14d800f08e2250c6ed84930a4a081c45185f911d6118c13185511a7622347c0872d0f3a1d746458e6a840f023c2c480f312a200bc14d800f09161114396813b1cf21d72068cc8b0eb9023e007891101a21aec0588f9f011e2514068871f001e244484a86bb01621c3c0e5c48100fe141c075c13919ad0346047894500821b3c06881cb01d6246426190b3197d072e04789450e2103ae0478945001e244402086cf0eda17e400789110e8a33d40588b9a81a3003c0478945122215c421780b119920dbc1f98d8709023282047c00f1222010436787670bd1003e144800f1206023c00784e500820a244b286cf182223143a18c3318f5023e0078289008203cc04780d112ca1b3c2e3813b108a35344d78c891aa231cc53e8b3d0396151c203889111e203ac48185030e9613d4623893d11861c441d48805123e229427784c10de5072e3678f0f118a044c3a585390c0d044e281854508ce31ea075c3bf0a8a0c1c19b846716c10346144800f1206010405f8589011e138c6ed88b30a4e139c3a680490d11023e079800f0512010404780d1148a0a442ce853b0e961b3c240807f030626c46448d7b14fa03ac2a38409072e371c2a28361096a0e8421e811310e62f8c1c741139f8a317a075c6cf0f4e304a068c08f01e6003c144804101d6259436785c7169e26c46448d511af62f7453e8b3d0322044c16887b70396151c204839720aa371c28f8361040e1d0c367838f10e61edc3a480d117fd081e2338c3b153a15143aa84b309fe39444198d031472221c10382c88397135c3ac419192ca1c42089c041051203ac4b286cf1e7903ae04780f3001e0a24020802f00fe060c4d889b319122ef46278af7017e162414d9084817f1b3c783408f801e0a240478965148a1a14017408f8082003c14486cf0c222414298865c80e70e5c1bb8323066228941748c9c80ab04e46cb8633017e221c2e187ad0f1e0c8a00ec265036e145a007c2890082256c4ac86cf0f4601cc4ad802f084203cc288800f003a0eb47358a65136235445de8d7b17ba2cf4132881720aa145c44381ad048e10ea00ec07300822564367895b051212a421b8c7b112a2314461801d0e9614b415d8b93086a22b420c890f0f060ea449e401d801e256c017851101e601cc2108289026e37b45f2889113622ef46bd8bdd16d6099454088170a2e245c0d6879b1959003e4ad802f0a2203cc039804112b21b3c2108289032201fc1d68183136226bc6a88bbd17ba31cc59e84d90a2e221c3e587d7001e1d2c15d8b930276))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac04e407580d6001c007802d00ea255c4a5874b00ee048c157823f019e093c04086c9090a024433089b30c72313c10981cf04ce0a7a03bc06b00ea003c003894b0e96255c01680dd07e633546928fc90cae04ec615811f1a9a41a44d98355189e020436484850426335c22484f705f901d6035800f005a001c15d81330246337a035c00f00d6020c03a813700ee05a406b802e82d3003c03587e5010601d476189b3143242b407a8eb31a1a313c4d88d7b177a1b2424386af138e34bc10a85b90d2227dc69c82610bda350a03bc075001e01ac041813700ee035e281848319ad02a62818137160a33ac143407780ea01ac00780830fca3b0c4d98a191a1a313c01786c9090e1abc2dc80871a5e08541a7855908463622035c0071dae01d409b8007001e0a6c07a8ded135e26cc6448c731a1a29f405485030706151446e846d08f2236c06b820b059a01d4054800f053603d46f68c8914fa140c2a2847908da26bc63989b11af604dc032806b00ee31841c883b705b60c1c5d340d780ea003c14d80f51bda322453e80a90a06151446d847908da23741c189b31a1a26bc0df89b11af62ef40588007067a19843a38bf705f616dc2dc857b0aba398c32480d702d200f47f68c610bda0e5a17dc503026e003c03580771a722c1414380f18d42193a054c075001e0a6c07a8ded1366343462789b117ba26bc0588007026e00bc1fe810101021b2481080f11e6e1f3474e854f1bb6137c21e80a9063615745978a150b66177437f856f1ed102a60078081007a16040e88997060e0e241ae835705f602a218dc00f010203d46f689b31a1a26c46bd8bbd1a72318413d8261072e15bc2c385ed1ed216ca14dc31b05360cfa1c1c0750a0604dc673800e867f0c6c0038cd512ae30ac19ec075001e140c6a68c8914fa151446d847908da237424289b31a1a26bc63981bf026e0cf43e685b70b7215f42c0855b0aba27440ae884b0efd0cf62818d4d135e06fc4d88bbd026e003c03580771a722c1439a864e8637001c03a80b119aa0fcc0178f1701e603c427143058e6a1a0a159ce7706310406163898e80eb0404017807501ea0a6e0798957185501d6080802f12c6040401782b3001e020c4a580070536219c2418075041604e438d42e38aba145a0b5c1030b7101d603a810112c600ba03ac101005e001c00782b301061f942418183136226cc6448bbd1af62f7450c8d0d14fa0d3c4ab894b060a01d485682df0a8a13e427f8a4d02d615dc6a4416b8e3a34e42ee900704b501d60038101005e0acc00780830306322453e894b10ce120c4ab83050fca26cc50c834d060e0d3c68683e10a8a13d427f807507ae05ac01e831b0aba0b8c73b90651ca10c6e0038101005e0acc00780830306322453e894b10ce0f843f28483136628641a68307135e34341a78957060a151427a807507ae05ac01e83d306c213fc09c89b1177a0c6c211825b04ca08d42ee8987164e1a0c35885b6863713fc7288d39193e173c4d14305805e21a416bc7170a890ace00383e71f5a04044a5802e853704044ab802e8317003c2ac855d149a401c0ee87071c7e05ea080c10101ea03cc615810112ae1c12080c0071dae062c243800f0fca1b2404081010306348c4d98c4f1432343457c821504260d3c669867303a2108c18d8e13137a283a139c3eb17c2219c2aa8c9909ba138422b8453186e24dc40484cc8203062c243800f0fca1b2404081010306348c4d98c89189e343453e8f3717fa2642080c18b090e003c040800707d6361409c817b135e26cc0df8c4f1f5a003c3648f4501023cdc09c8739020214347fb418b800e3b5c003818b02c2252c32b418b800e195c0078081000e0f9c810813902f626bc0df87390d16062a0fbc2370519062e00383e72042003c040813902f626bc0df89b3189e04043648739197a3cdc5268d0d031620a42dc85591595062e003800f01020f9c810813902f632243ec88d503161ab441985ee8203003c364813901021ce465e8f37149a3d2c57340f18a22003c3648081027205ec4d889b3177a2f746278d0d1ce6194c79b87cd1cb603464458d03130218f4047c5c309b1001e4a9865512c2001a03fc5ed1fd9001e4a984e512a6001c148800f067a07dc016400792a61394007802f0102060c4d98d0d1df6156c3ef86c90b6e1abc6a88b3d189e01fc19e8d2315f219cc0258d71063615b45078887000e1fe43fb8d5a80ff00bc4a9807f0a9204dc058800f01021b240c189b3189e3cdc6868efb0ab2156c3ef85b71aa22cf44d781bf110e257c4788121011e32f4078408f8d3a33b203fc00f005e02040c189b31a1a3bec2ac855b0fbe1b242db8d51167a254c00787df12be251c2718c7f056501063d88856806b083c0e881d50b25009e2eb8522801f0104047802700fe00d47f08c7b004e023c4818041004e003c01a808f224231dc323403580fe0404020808f001e009c3de86d512061c642fc8c7701a21b5c45288e100be24dc5e082d717fe1bac6158c1108b2348467a84030b7e0d6c1828031006a09ca068c8e50c8d01fe0808027011e0104007807f01a20e3c65f833f09e231dc26a40d18082003c013807f0202023c3de86d505b2240c1cc80d10ea2078c14d8331118a238448f86e50dc2015c29d855f097a24c42d3843119ea223440685bf0806) (q (ReplayFast.packedGroup 6 0x16ca03bc3eb1c6501ae0b080b1026500ee023882301ea003c017808102461444035811902ca060c53289b113662ef46bd8bdd189e099413083970c2a13640d680c5097200ec2388c67048611bc4f1870b14ae076457f403b808e048c411800f0a2203d4017808100d604640b2818313622f7428b8557015e2ef413281a71af60e6c16d803b072e13643ff82610972031411981ad0ce226cc68680770576090c296874b13c627a4151885d013a3ae203bc04701ea208c091802f00d604640b2800f0102060c4d88d7b072e14445ee84d90ffe2ef413084b9018a09940d686150ce226cc68689af14ca34dc704810702e201dc23780cc82e3172c330874717ee175c4e28aa8820f1ffc25c80c5020e0c8c0848f690622266a0b2c007008e03d400784a91bde00b48258cb307fa11c432b885f224e1dac448855505b6149c216411980d61444023802f104603d40078081000e183c4d889b31aa22ef46bd8bdd16d6343459e8f5904ca09841cd83970ca613640d681ab018a12e43ff811914062d04177866b0fc6245c44388ff075a072208cc00f01022a845348c790bae1f24414406b92821444023802f104603d4007808100d6060c53289b113662ef46bd8bdd143219c41308615072e136406284b90ffe0464633824313c6217457f87d1061d04660f280b1020d01ae4a080470246003c016904b016201ac4344047808e138a067c00f01020ef41df87f3061a0c2c3468bd08097003c28b84d90aba1564679908b077a0efc06387ff1485011e02580cf008e003c1fb8cc90bfa3eca067c959008d012e4a18047800e011c15d8e4d07ee1384079804b000e011c15d8e4b005e003c6b78d51167a24543f188870842138a03ac56d0af21f8c55b8af1138e33e41bd8215041a273c35981e6808f011c270405b826e003c04086f50ee21aa42dc85b70d96075434e828e808f00bc007804b008e0f046a88b3d136628644d78c7313622f745de813701620204079807507ee332433084e30a22194c03b8e7308de11ec44580d114121f44186857f00b501de00783c11366313c0408f4b01e634344d789b117ba2ef409b85111ce601dc52480cd801e194c68180d1013b1f4422d40778a22074c1848af91fc61acc79f4075801e00bc0408007075a1f8c4438ab70af210842b6896b16f229ac578830d08f60afc5234047800e0f743df80471b0a19b4271806b801e00bc04080f3027205ec4d88bbd0a2235640354047805e012c023847b08de001c3df80f3001e02046b789b1136635445de8bdd14322cf4271800f0fc603cc2888653084239cc26c8517110e222c681855d0fee28243bf87b3225d011e00387bf01e60f74007802f0102011c6c2813902f626cc6278f4b0cda138c035c00f01e600bc040813902f626c45ee85110ca617bc419897e808f001c3df804b005e138c00780810fc603cc6b789b314320d346278f4b1aa22cf44d88bdd0a22194c210804709b2145c44389410d6615743d987f70eee215a025c00709520fbc03587690162339403b84e100d61da403a84e3001e00bc04080f3026e05ec4d78c73037e26c45ee8bbd000e144400c84211ce6136402581d30a1e110414383b7077e21140b8407580d60fbc00384a909c200bc0588ce509c601d403bc8a9199101d6007808101e604dc0bd8d51167a26c45ee85110842011c28b86b30b561b2c443406b800e34aa025cca714be1222023c51101e6003c04089b113662ef46278e73042a3d2c10981ab03a6075444740078096258c025800f0d8601dc023807501ea060c4d98d0d143201ac01780070fca121c66984cb156e19bc4e3855904cd001e025800f00ea25540358007005a048c6d3407580ea027203bc00f010200bc03ac9630095011e0258963001e012c361806b000e00bc040809d01ea033473587e5136619bc2658d231a1a1a8c0238673089a3d72025c0750096120c08c80cf01ea003c3f280830c1e26c44d98c891af6286453e81b31d661a44856834d0a8a350c27b856f1ce9012e0178077001e012c03582bb0e9609a208cc007009601ac433853b00ee304a025c94b049e01d406780f5001e1f94041806b000e00bc15d84870096046438f87450ee6198409d885302fa26c44d789b31af631cc50c8bcd1ac21a440ce856f1a85046603a802f090e093c06780f5001e1f9404188231bf6046409d885302fa06544d889b302ca28644e34119805e012c017806b0576001c00786610231012e03a8487001e1b2412780cf01ea1f94041806b0c1e26cc3378d23189e012c18487210426099e3518cb8849f252c003807700ea033c07a800f0fca020c035802f049e1b2424384e51bb6183c21e89b1136613243378d23189e2864686857f0b0215f43908f45036626446b885f5164e23dc1b4856f1001093e4348661093a059c32683eb0a52190c7d0880b01b1033e06780f3053630aa11fc7130ee5033e14d8c2b053608fc04e800f00ea020c1278187191229f4133806b0e96120c0678545056a13d4787890305f2115c49c429b92ae0272127c007013a19844ab826700d61d2c11f807506de033c12742679296027211fc09d000e252c374416987c2361206bc8670b29033e243800f0d921f94041806b01e635bc69189b306120c2c6278a191a1a3cdc1098f45069e021c2db82f10d463c9a04ec4e300ef) (ReplayFast.packedGroup 6 0x26c46bd8671191226cc627802d03123cd44b48b7916ee2df4541889b0d5a01ac2b789810fa22d64337406b808e03d4007802f010200ec02d81831912001c0258029136235ec33881891366313c79a802d15ee16244b48b791506226c3568b770eba2954350869d0e1619bc23783410fa23b041ca404b80b6012c0148047001e00bc04085470522183c6a88b3d0fc6246c443405b809600a4023805b001d012e01484e5008e003c01d802f010211c43078c8915ee26cc62789b117ba2ef42a3802d031200a407a858905a639cc28b8d410ab21a0c4ed868902e500b601484e500d600bc01d8189008e03d40078081024616240168183136226bc4d98c89177a35ec5ee8c731a1a2bdc338875d124e248c396872900ee012c09680ce80ef00ec01785890312003c02380f50102060c6448af70eba1cb44da894d007501ae077803b800e00a401d806b09ca01dc296839e80ef001c014806b0f76011c07a800f005e020401d83eb05762d5c330813b02fa0ff44d88d7b0ce226cc50c807708f6371c16e81ab0ade0e441a382ed1af101de01d8007005201ac3dd83eb05762d5c330813b001e00bc040804701ea214c0ca83fd02fa26bc6398bcd1ac226c46bd86711912340c5a5868311361ab2035c02909ca001c014803b00d6025409b804701ea003c017808100ee060c4d88d7b0ce226cc6868a19135e31cc5de80c50ade02bc3e8830d156e0d341a582df071a0eec3d88b1900fe16d2057c04701ea003c0178081030626cc6278d5100522f443bf898116ca02bc2ee8acb11f21acc4ed850906c608dc52940af808e03d4007802f0102060c4d98c4f13622ef46448e73149202ba062c007005200ec0358095026e011c07a800f005e020403b8183136235ec33889af18e638440628367072a0b7c0698deb0776143c1858dc30b9a356a069c83310960e9a062c04701ea003c0178081030626c46bd8e111b8e04dc4d98a19189e26bc6398c890052001c73a80af0fa22adc1a58ca705be2d0444d86ad018a1ec412940c5805e011c07a800f0102060c4d98a19156e26c46bd8e111b8e0f2433740af801e0204003877f1302340c4ed8b510cb21acc45c409590ce09aa03bcdef19660ff43b58e9c80d7001c01d8029008e03d4007802f010202c41f580771b0a04e439c817b135e06fc035868b03c901ae2548ec9012a1dac455403b800e00a4023800f00761eec5b6805b805a048c272403b800e00a401d874300a500ee023800f005e02043078d51167a151c1c3803b02c21f8c78a88871076248c492805b001e011c2a38d51167a05843f188871e2a26cc68689b11af603d482a883b108200a4017800f106a2f445708a910e1a1a042ac86bf1745016e023800f005e020430789af037e26c45ee854701ea1b7c28b84d917a215742ac81dd051a0a3c0628d368077003c023802f0102183c6a88b3d1366313c4d781bf136235ec2a380f500761f8c6e38f15110e248c492805b0bba415441d8835023233cc11b832a80b7011c007802f0102183c6a88b3d0a8e00ec3f18887124a20ec4208f15136634344d781bf13622f745de80f50dbe145c5e8855d03ba10fa01dc00f070e011c01780810c1e26c46bd802901ea001c1f184a90a8e03846ed4029808e03d4007802f010200ec035805b015e06242cb8471055a09cc4c78029030626c44d98c891af62f746278af70c2a1c0c38580d30eba1a844fb40af80b6001c035803b005e0b1c70e80af0a5a1d2c71288890203317c1248056815f001c01d806b00b602bc0808077058e3874023882301ea003c0178081170e04dc4d889b31af6313c3388e110c2a041c37a85db20ce3da408c8851079904665e8877f1596340c3598af8820f011c07a806b0076016c080800700ee00bc00782c71c3a2e1c4d88d7b0c2a208c70886711366343462789af17ba04dc05780810a2e136434c855d0ab2173c73a80cd1a6e3fa457c86b30bc102be16386610171016e4ac800700d600ec007805b1c4a17fc10b405b80d600ec00382c71c3a011c41180f5005e003c5c389b11aa235ec59e805b0fc610143388887020e1bd45fa83970bfe1fe40574107801e011c411802f01ea01ac01d8007058e38745c38d51167a016c3f18887136235ec3388405136634345ee80810a2e13642ac87f7015e20a441e85f4815f01ac01d82c7008e00bc007874710ae1c4c3d887710d5219ba02dc02f001e011c07a806b0076001c1638e1d170e354459e89af19e226c45ee882302c204dc02d85ff108a23c41108bf50f92027637a85fa80b7001c035803b02c200bc02380f5058e38745c38d51167a26cc68689af037e26c46bd88230e8e027437a87710d520e5c40b80af110e0ec402d40af826e001c017800f008e03d4035803b1c3a2e1c4d98c4f135e31cc04087d50f92220c66e877f14c6045c64c8019087a122204ec03b02c20b1c0078047104600bc07a806b0076001c70e8b8713622f7428b85590aba194c6a88b3d1366313c040809d110e1b2c77986b303aa13b4624820e813b00bc007804701ea01ac01d80071c3a2e1c41189b117ba13643298d7b0f9238dc40b884880d7250c00389410076011c41180f5001e00bc040806b00ee02c471286610276214c0be8195136226bc4d98d7b18e6343433886151c222f345268d031596127c2ac86bf0afe))) (q (q (ReplayFast.packedGroup 6 0x3d42a3839b003e26cc62780070002151427a805b0846240c10a8c150d5223b202dc029001e011c0488c8914fa151427f84f9003e001c00089b11af602044a78b9901ea151c4d98c4f17ba39446818a2715ca041c3d0870c803f003c02380290122322453e89b31a1a26bc0df89b1177a020407a800705a2007c32b83cf0a0e355c39c81390a8a3dcc0e981d103aa080c0fd828d1fee3fcc0e685f704a21abc4c582eb160215fc3f3401f8052001c000894f00d6016a000c029008e03d4007882300ce007c09b8ded0a0600044d889af1912256c5de8d7b17ba31cc53e83970a8a006403080831b260b7c1708d43011a37ac428820a80c300a400f8503008e003c07a8ded191229f42a2801908ce208c4d88d7b1c2226bc63981bf17ba04dc00082db12b6001c05880670da630fc14c8c7b088615d428888c3051e20cc26c80610e4a172c31086610c91007e00f804701ea003c0418183000e04b46448a7d005203bc2a2806713622ef45ee88231af60e6c1cb861508d20a64046c04701ea1444739808c81df007c02380f5001e020c0c1803b0052208c4d88d7b0a3e18544d78cf117ba001c03386d309f213fc7288d03144e1b34077820b058204742ac81070dea17ac7f784bb0d05041e1cb84d90d32026a077c02909fe13e402380f5001e020c0c189b11af61854411839707362f74288808d83160e2a00fc00700ce12b43698047104603d400780ef00760f9c6c28b6102720c1c000817f05b626c44d7835f177a35ec5ee8065072e04b414c8511011a1c1c13086990886007c7f4810881df001c0338029008e208c07a803b07ce361409c800102fe26c46448bbd17ba29f42a2812d09f213fc0e3829880cf00a4023882301ea001c007808112b602444d889b3191235ec6868a7d00ce04dc2818e1119ae3dcc36d846b0902091435f86b30d05019e0338029008e208c07a800f012226c46bd839b191229f44d98c4f135e33c404084810c2a147c170854509f213fc7288ca708221b344dd8b4116c603bc08e8559020e384c106821503a20754142859f0d4a18b2083c00f025a011c04889b116d62f745de882301ea1444068869911fd03be02380f5001e00a404889b11af618546448a7d0902151427f84f9194e2d044dd8a4d09ea208c1cd82e112b6020409689b31a1a313c5b58bbd0cc2306c47a80d10f1a1aa410984a703a21a32068c0070a222acc383408d8a2239cc00e40678052256c0968656808f03443e1804680b319ec526404781de0344033808d000e011c014810717ee01642338f95114622943a6890318b22f0449a87a480b3003c02c80830052060c6448a7d008e023408d86e8820f03bc02380d100ce0234003800f0bfa33d40838fd518ed041e0078059010600a40c189af19e2011c04686e9026e019c39780bd01de322457b8c73037e16246a0875d0d6e3c8a077c00f00b2020c0148183191229f4023808d0dd203ae28181ba81a3019c03fc95d0051019e03f80f300ce001c046829880ff0234003806700fe00a402c80eb08ea11a42338107000e019c369800f010603bc66389b117ba2ef46a8808d053231ec2888e73115e194c06887d1061a21442bf87b881d700a4083850300b2003c04180eb01dd019e01480590902003c04180ef0272019c083c08d008e1ba2077c047011a198483b408d80522544003808d0da604b402380b1000e06f431f838f17350236077802903960166023800f07e6041c099800700b212b402386d302c202343744161808e001c02c84ad0da602c4096851a826717f46644059801e02040838139008e0fcc01480590dd2140c0c089af18e6223401483f3106631dc1df82f7060e0d5c2338cd680b302c40078047000e0fcc096863f17361bbc17b863700b20d62096c945005104662888f3e820f011c1f98fb301df011c05888690c7d03864a88028808f011c079809d807630aa04ac5e518bd011e0148965008e00a400780830306354459e803b013a322453e89af18e606fc01680950a0602a442280e0815300a42818137001e1f8c7bc8887077a0efc2bc856d061a0c2c4c08929139a222c25c80a881c3001c3698029015f20cc2628544812b001c04e802d0076025400785ff0076001c3888ae8812b02542b386d317fe129445288ee813b00a44b2802d007602740578c2a81a7003c067c523018b187c2da40af807600a4168806a813b00ec615802d000e00ec01482d100b5011e0148965005a001c023803b00fd0256480886b0e8e24d4787407f8da61cca025c6d311e60e3c5144047807630ac016803b0052003c0408183191229f44d98d0d135e31cc0df89b1177a0b4402385790ada2204035804b026e140c1df807f14d61dfc507857519ae0c6436d81d11f4901fe0148503026e003c04086731cee0c5435985ed0bee09740fe828680ef21744c08a2511160dd40e98235050d01ae00785ff0e222fd2023c02905a200b401d800f0102060c6a88b3d136634344d781bf13622f745de8047110e01ac02581370a06335c0cf846480d7003c04085ff107a20a404e8bf4808f00a4168802d0076003c0408183000e1f24441804700b71d1c42a907a809711742b34047935e33c44d88bdd001e17fc09c8bf50442027201dc95b005100b64a780298052139402380f5001e00bc040803b00b6060c003804b0052) (ReplayFast.packedGroup 6 0xad4369803b0e221bea00fc0010052001c007801f19aa0164023800b1855016600f8cd507e600a400780810002026406e8175023e016409d8187135e22346398833014a14146508dc1077d01661f980290c7e1ba45cd82f706b22514377401f80520714014800f00020264016800702ea00ec00f844f06fd011e014800f000202640038104803f001c1ed8001001e018c0538414800300a4003800f008e000402d80b100c2100c035801f1b0617f45fb874d1a0a0004007805b008e00a4030840301ea360c2fe85031bda322453e89291b262bdc4d88bdd177a16247398c851a820162030c00f00b600a40588001000e0184256895d12ca240c03f8fe11812044463b815080ff001c03084ad000200a402380f5001e016c4b280b11bda322453e85030a8a2bdc4d98d0d135e06fc4d88bdd177a04dc2c482d51ce609946a081a7083e30fc3f6843d088614f462d8df5051e172c35487250e5e37cc1e184ce80c3011c00780f500b637b46448a7d135e06fc4d88bbd0052140c09b80b10002001c752854512ba119c23583130b123fca02dc007003e0184035805b1fc213ac039405b808e016c00080f5001e020c0c18c8915ee29f44d88bdd177a00a42c48e73190a350403f8545125211a45268acb0cf61adc5e9407f808e03d402d800f0106060c4d88bbd000201fc2c4826119122bdc6a08265190a39cc6bd802909fe0a043ae86b718f21a0c4dd8d031ad2371c2b7812680ff011c02d80f5001e020c0c18c8915ee29f44d98d0d189e26c46bd8001005206242408087042608540ea854509f20a143ae8dc90e1217642b785ed144633cc380898080e7219c790406b80fe0002030c0e10001016e000860d0051007e0008965005100060038001003e02c403086d308e601cc02d804701ea007c6f68c8914fa26c46bd8d510052140c0588001000e364c494896716f22b5c0358a4680e7001c03086d300b6011c00780f5003e37b46a88b3d191229f44d78c73037e00a428180b10002151c3f180a911e202ba030c01f008e00a402d80f51bda322453e80ea80b7007c0588001000e0184069807300b5034e7f08c11092e240c6048743171501ce0148047001e03d400f8ded191229f42818f731aa22cf44d78c7313622f746bd81370a8e09d42a283971c6e11ac1b1841111161b6c5518cdd11e2221c09085d70cf9018602380f5003e37b46448a7d136235ec6a880290a0602c400380010a8a119c030896716f22e0456b806b0db61b4c533838f0e2231dc25e856a80d70d8c708823714a615bc47c4061808e03d400f8ded191229f401485030a8a119c6a88b3d136634344d88bdd1af604dc05880070a8e101c4488e1105b6107403086d3187e10f463d8067918610b2030c0f50052151c7088397001e02042358ea908c9007e0038001003e1b4c030806700d61c7c160820b0ee23fbc3a18139008e03d400780830306322453e89b31a1a26bc0df89b11af600a428381e51aae1514146840f0476073c23384b9045e379c1c880ab05be0d0401e8c9f19c23d9a035c04700c203d40078083030626bc0df89b1177a007c014806b027201cc207840d09f208dc14380f1051901ce003800100c2019c0358073008e03d400780830306322453e802901a624a42a284690fde259a069c00700020184033806b00e6011c07a800f0106060c4d98a19136235ec00f802909fe026c233804a8137003c04180f5000e259c5bc8b7d148e371c16e856f0b0e404a046c7d1130101ce09c804701ea003c0418183135e06fc014850703ca1ce40fb406b80ce001c00f86d300021984035874721e901ae0338661008e018407a800f0106060c4d88bbd000e007c36988470052011c07a800f0106060c6448a7d0a0e15142348929136634344d781bf13622f746bd8bbd08222934512843f026204ac07b8dc30d69019e023806101ea003c04181831aa22cf46448a7d1366343450c89b117ba35ec5de8007003e1b4c00080290a8e00b43f1888700ce371c1cd839720aa1fe40358461107a034c34d84ed0efe15647288d690a8a096c234832880d720cc26288570f660d32033c0070da61c7c160877100d61d1a030c007003e1b4c00084ad0a3600b4025405b800e003c38f82c100b617fc6f1405b8e3e1b4c160816e803f001c0008029008e003c0408091136226cc6448d511af6286453e8b3d003e12042a284f50a0e0e7c02ac02901ea003c2a387e308120e5c1a6888706c22b2200fc00f008e00a40488c8914fa26bc0df89b11af6000407a801f00aa195c1f38d25079e141c39c81390a8a0a34233805b096612e420c80db0721016e0148507001e011c04889af037e04e439c828d1aae080c0ea81d3191229f47b989b31a1a26c45ee808101ea001c36d874f08222c842bf89e304821a0c2e785590cfa1f9c2dc4055803e003c0238029012226cc68689af037e26c45ee8d7b0102000407a80070a8e0e5c4a78b990272016c2a1805509720da4143828d03a2075425085230c3a080c2d94055801e011c0148091136235ec02d854308ee11ac00f80070002253c5cc80f50a8e0e5c5ee86db0822289408380550e6a08ac325809b0a45015609c804701ea00a44d88d7b0a8e0e5c1cd8d51167a26bc67881bf00aa0a3441e8837018601ca02dc029001e011c0488c8914fa26c46bd8081129e)) (q (ReplayFast.packedGroup 6 0x2bdc02389b31a1a26bc63989b117ba03d401680810002001c3ae89650e4a133c02c8c710d3204ec08188510ce612541df4059800e015400c800f005200ec0488c89008e3f8453e802d00022fdc2d78d4f130623aa02ac00f005200ec0488c8915ee29f44d98c4f13622ef407a800b0002048c2c4809904c2120402a403b808e30ac014803b0902002c000800f01e6162437689b1136632245de8c4f14fa2bdc13080558a8a08cc27a8512807700a400c800b001e2594285402d8032002c0008007008e00b452288671fc2017a016c00f0102002c014802d012226cc627803b09021c2c0e78c8915ee03d400c80010a76062416c85890eba1c94181404780522574005403b80521834005402d8032002c0008a450dd10066070800b800e000400587950e26001c00586d300020ad4023874b20f600a400c800f005a020c3078c8914fa00ec6c980f513622ef400380010016011c06f86f504c235ec41186151c223cbc053403b803203d4007802d0106183c4d88bbd000e0004005804701be1bd41308b6b17ba35ec01d81ef0a76219c06b893d104623d41cb8517122e12e42ac866b0f0a041a023c12d0e22002c00080070f2900ee005803a805b00a400780010132002c003801902460452005c0190002001c02382af00aa002c0168e2500b2016c38f8fe1221a301461d833080b700a4240800f0122322453e89b3143226c46bd808101ea208c7088d93009d0166014800b090201540078019012226cc50c89b11af6020407a85470fc62bc455b8d42805b00a402d800b80aa011c0008029000e003c0168e2500b2198400580d280b3011c0008007005a38941578029001e256c2ff871f10aa4432016c0550002011c157800f003200a40488c8914fa26cc68689af18e6020407a85051ee604b45ab802d0cc201641e586bf06a50156023800f003200a40488d51167a26cc50c89b11af6020400080610902018c29d805500e9018e014806100b712040008047055e003c00c8091191229f44a2871f16ae151427a805b1e31018602380010052001c007806100ea38944ad85ff173101860008047055e00640148007005a38941f3812d1a4a092429780610ec2016c702805708ce304422f867e80c3000409680470671016e023800f003202444d98c4f01021d8404e405988d614042a24047801e00640148091191229f44d98a19136235ec04080f50002048c04c84810a8a011c6c984f70a0a013c04d854715e2350a027c823102e350c3e8819c808f00a400c800f0122322453e800102460264240854509ea354459e89b3143226c46bd808100aa011c433893d11ea304c014800f0122322453e800102460264240854513622dac5ee8d7b177a03d441185110ca60e5c068826109b2030c25a8b410ffe28841bb40478052003c00c80911366313c0408001024602642408f4b191229f42a28a19135e33c428084fb124e2494023805900c21acc02d80e2808f0064014800f0122322453e800102460264240854509ea02044d88d7b136628646a88b3d00aa007e3308f9e8033000400380950da60ad469f80950002001c37c801f00c600a4007808301e6060c6448a7d1b2626bc63989b117ba2ef40008047000e02540f7813b0da60ad428889450e0e0984329874b034e08cc0548467003225ec11881e90a6a02ac0278011054613d40c28201047233dc1db884b148502a60798029001e020c0c189b1177a1444130823317ba194c3838c8914fa364c4d98a190002151427a84f705420a8c0f4816d0166029c21181b5069e0d1c52187d1061615cc30140a78002319a052c5cf1791025603180470052007c00780830002120404a82af1c4a198409d8acd136632246278a7d0a8a328427a874b0f16027600082af0d52084c0e78e04812b00a400f848100c6011c003800f01e635bc4d98c89189e29f404a85451b2613dc282837c812b00a400f8481001e020c0798d6f1366313c7a58c8914fa343450c89b116d62f745de8063000e011c0008511128a1c1c2a28d931502194c0d584f509ee03344458d0317ee28245a5893d05e237fc47a8347122e15cc73a4063800e018c00086f9000e018c0008047025a219c06f853b078901fe4f3820700d715742ac900680c7018c0358c2a80eb0004157874b10ce14ec080406b8002018c0148007008e25143a588670a760252031c029003e1204023800102d2003c04180f31ade26bc4d98c8919e2313c50c8a7d1e96151437489250a0213ec49380590d66016c334806105ca06ac2f8820d026a32e2030c0f30052003c6b789b3010612046278f4b0792016202dc00f0fa21f742d285f50c5501660148481001e020c0798d6f1366313c7a58d0d010e3d1479a85f1025e222a023c0470077003c000803a808f00a400f800f0002001c02380590dda109202cc0290902003c3f18083000226cc6448d51189e286453e8b3d00ea0d342a283b5110d011e04e8029003e120400787e3010600040798d6f136226cc6448bbd189e28646868a7d1e960d343348307005a15143a58447008e17fc02c876d0dea098413284b708460e8202cc00f10520004354821309a632e2023c0010a7621dc0b38d91073a0f5a00fc0010052001c007801f008e07bc02c800b0df10166000801f000e011c014800f013206643744047801e000400f803b800e) (ReplayFast.packedGroup 6 0x6c461e41dd890203f42a28a7914ee29ec6bd81bf1432068c10b8266808b093c4a78945053e01140b9c12f02e50116129824f128a0a7c4a780ab011a03d40568149055a02a439c891301fa141c240854514f229dc5de8d7b037e31cc67881dd03920a3c5e683bf1b860754186839b1fe6161c2ee804484a7093c4a780f5031d093e156829f011a034415882af049e025407a818102d20584271424f855e0a7c158802f055a023415a8547049e02143f18887166a2cfc1298b36849f0a7c157824e856b0abc27142b1848a0abe4a0810a855b0ab44a7816e855b0a7c08d84a902ea0aac4a0907909c50aae08d81d8853f252c149c94702150236149829f05560a6c4a78945032a052c00f802903ca03f424085050a8a29e453b8a7b1af606fc6278a19042e04540428f4b0346099c39b8acb19e633343ee808c84cf02140ee81c904ce40220d1c1a905d9045681086cf034604542b042ab852604044a3894b01150a7e149829b129e036c810429b852605344a081fc852725444a6814c8523343c12e428d86c60d9c1b28e750b0e199a142c393072215bc13bc587029e2f42139c7dd0fa20cec78d83b884df1684291426b8c6618ac0a085c3160d099e3ee87d1160d09762be86ab0b6d05ce388817284ab03340698e4c84a735ec50f8d0d10522adc071803b09ca094607e8e11111d093e06880ff0e222ec2122c0910a3a090e068841284770e441b18365048508ae0788f9e843b1f444b8421786ce15bc1cb420b820204bc82641fd81a204047cd41f78282327a0f8c0f30159052e388814a83df161c1708bcb0ab62b1a06bc7790b0e350a056c09d1991023e2b6808e80ab035c02a80ad0c2d04ee79a8d5d0365032607e888b027608d409f81990b9e345c56080c90afe0db44c041a381fe3e6a09dc13b149902ae07a81a2809b02ac079804c83cf06b401f41e5824e04045ab41e381b603c466441dd827a3d320bcc64502f1076607a8cc88397346c4ec41c98286450a0dec0050d2901162fa8cf3151e01120ddc01d073506ce07e8a48835f03f47f981cd0bba2604565836b1499069607d82ee8333173c0cc41a3824e2d5a0bbc1d50afa066c4458a4d130200b42e1862b15722b045de89dd1402083c147828b035209540bb81451fd906862be86b303aa1a9a0cdc5cf1e9e04fc0f8413b805a3a344ec8d1b09a61abc5e441378b86095a083c1070a2e28942ac8a5682632cdc68684d28223208c6bd8bdd0c2a2c24083405f8246037409d805f0222037c09880548197028c06e8467019612143b180008197037407f812f0da204dc065819a833f156c17083ae82c300bc0348171015a389c30b80d6821703d4045c0951991018e07481ae809b022c031812b02c2042c026419b81fe028c02a4199827e18c20cbc143191d0656091819382023882063c39709b2031c191418f813233220c6c4d30941062e58c8235179100060008292830f000449f4155800205520c1c0011099060600086c482ff00042b1402b800200aa0bec0011ef5039600080e481830004060417b800212aa086c001021905d6000889882e700043984069800201a20b8c0010ded05be0008de4804b0004012416d800209ba0b4c00104ed059e0008c6282cb0004497408b8002022a0b0c0011689056e00090c882b300041d241578002431a0a9c001218105460008fe4829b0004880414b80020e0209dc001029904e60008d7e826f00047414135800238c2099c0011cb904c60008152825f0004165412d80020562095c0011815049e00082b882470004162410b8002042a090c0010a81047e00083f0823b00041ef411b80020fea044c0010111028600080a08147000405141158002064a088c0011a4d04160008c5c8203000433140ff800219d207bc0010cbd03d6000867881e7000446540f180021992077c001032d03b60008c2481d70004158409f8002027a070c0011871037e00088d081bb00041f240db80020ffa06bc0010341034e00083f481a3000416740cd80020ada061c00110f102c60008ca4815f000415e40ab80020aaa054c001183d029e00082c2813b00041f6409b8002248204cc00107f102560008400812300041f440838002056a040c00102ad01d60008cb480c700040a540618002063a02fc00101fd016e000818c80b300040cd40558002068a026c0010349011e0008bae8077156435f85b8805b01ec0378bc880530004715401983a2083a007c6b3227d002e00082cf07ea3932003c001059e392a000c00f000e00a4000800b003200b401d85fd12ba25944a88d83008e100c256804d1fc20cc2023c029001625444b2800f007617f43e2403b8032002c0008029000e00ec4ae89510e9a16bc7f08fca807700a4016800b0002003c091809912ca25445fb803b0806223201dc00b0052254400c895d0e9a259401680f50b12003c00081230132020c30789b1177a0984119800702ce14ec15182a7043a29ba016c00b005225444ae8001000e078a00cc00b0052001c0078019005a00ec0488c8914fa011c02a80590902100c4b285451b063f842fe8bf71a9d0166007803b012226bc67889b117ba03d4016800b0312020402d85d90eae016409d8251017a15f42c08f690b0e19f407686a480b3002c0148965003200043a9805880b701540058189001e00a401d80911912)))) (q (q (ReplayFast.packedGroup 6 0xe5c04c8003000a08d409f836d020e2b0405f409981320c8c4ec85c3157a148c0aa81b704b5042e3ea87c901fa151c4ea8ab902aa041c55a810b0006001409f85cf017e09bc3c0410b82aa13fc07e8099072e28d44f9825b035606a47288a4d193e051434f410781fa27d451b825b073606ac0d48f6f1ca102d607e8a7914f635ec5ee8c4f072e026411a80bb016a087a04cc3230b860264291406781fa151c09b810b110e2cd459f8b33177a35ec5ee8c8719e2098408380670a8904de07e84f91ce6301c2a2410b8faa1f2407e85470196275453c854509fe042c68181ab036605844f88ab1026d032e6bd8bdd0d32031a00cc0450016062c23380cb0032012a065c0450016001c06585c680330114005818b00321d1c2b38101010621dc3268bff114a425c2f185a68033001c2a1800b0316011c07e8547031a177400c8887166a2cfc59b8bbd1af628046868397006608dc1b480d304b500ce23584770db6293434187351052066c0164019808a001c005818b008e06342ee847708d6150c23380fd0a8e03743e487d5018212cc11b86110d5213bc21888a506be23ac03280df115e02cc0d089eb13de06fc627817101a6006401941a181fa096c06989f913f622fc0b88a090399030623584770db61a0c35980c0831b11ac07e8547031a221c59a8bbd1af62f7473981ba831b11ac23b80fd0a8e1f243ea810b141a1b6c11b8e73138627c41778ab105c5042e02280fd16aa1dfc45d8699156a2abc4fa81711fe5011e4ef810b01ba011c06f835e8317256c003417784be09e41064173800a039c30141378faa1f240b985ad005a04dc29f41739d1a1acc2fd80e71e963a342fa85ab0a7d05c639a81a082c300140738265173e180a0aac28104fa17ca045c0450115042e02282f505ee0bcc06188730639034e0fd88d281831cd40bb40998b5a16ac746406784fa0882005c04500160264093874b00ce058204cc04501a603043f280070906002c085806701ea026404e81110d92055408ac0850a060452069c00b020a049c085800b020a048c00380d3090a030403381f10132140c2a28a7914ee2ef46bd8c7302e2052473f8f7904da0ef41df8365051a370c20d81ab0366109c37a889514b105c60228398802f3a3400b8bc905de07443d4416181ea26120adc045078d05662748fc8820b1c44082415582461c7c5fa411581fa07742a28a7914ee29ec6438d7b18e6313c0d181ef04260a0c6f54111808a1c440ad410b80ce0762082c04501fe2fd2069c71102b10306033816e817f08847b486a50c5d0236060805880cf25840034055808a2432005c957000f011401780d1011a001c0fe8245017e093c042800b01a602543f18547110e2cd459f8b371af6287c6868ab70076019c071882916ae1d2c128805480cf00bc042814900d203f40078dc704a1002e0228ea10485001e022808d01a200bc003800b0e960554082882302e603d408080ff010a1f8c4438b35167e2cdc6bd8a1f1a1a2adc07188290076094470e805580c20a5a003c02f000e03d408080ff00ce034c048811b00d2144402a4067808a001c07a842101fe040404680d1005e38740b8851101fa019c04287e3110e015459a8b37177a35ec5ee8d0d1ce620a40834067808a034404681711c3a03f40178511000e03d421080ff020212a40ba84f517c2149c2908ca9029210d42188be500ce221c31d8b35167e2ccc5de8d7b17ba267467881c704ca321440b8517077e08845fd83170205001e02280d1005e2fd437a810b000e034c04a809102361c4c02ac0850fc6208c4438b3f143e038c55b8b35177a2cdc59980fd03462f9477182611fe629342c1818a800f0114085808d01a22fd437a802f1c3a04540038171104603f402a816114ca04a43a3814d0eea1f8c371819f110e044459f84f5133a37aa0b8c045161638bc6684111808a03442aa808b91ca1af2003c045021600bc08a8085011a034470e8bf50dea2f84003808b0aaa208c07e80550fc62ea40948083110e003c2598b35167e04445de8a1f061e3cfa08ac045011a034470e810b005e339425482ab104603f40ba8be10a4e14846548435086204540a4817100ca037c059806711e2003c59b8d0d0e8601140688bf50dea00bc3ba86a9031a1802033c04500ce1dba08ac045095205d465484310a4e2f840c388710859042e022808d01a21b3c47e408d811a042c02281150e960344134802e822b03fc08a408d81a2042c127808d036203d407f802f010a1b243ef848709ca138c6ed80fd0a8e132421e88871c5a2cd459f8b37177a35ec4ee8d0d072e34bc0d7424f808a046c74e41b1821604520d7c7cd035d04563888114820b0114296874b01a200bc0ba849b091e13040824173808a14b40ab8081054a10a422a8d2c82ab011431a4151808a1b94371814b80ae311a085c9530215045602280d117e9023602280d10e8e04043b98711008a034408087470eea00bc36e8154808b02340228833124624940a8894b129e251407a80ab17ae02b404c80db10a6065408a81dd02950546046804502a20a6c42982b082a30a4c046c9511292250c4a6847103010116046829f055a093c4a789450156141c39c8253008a05cc07a80ad0156052424081dd02461c7c0a8854514ee29ec0df8c7319e2313c528854d077a06641108bb31e12) (q (ReplayFast.packedGroup 6 0xc003895b024e2d5c0198fc9114a23cc4758765197500ce022800b0006049c003803312b62d5c01c80ef00c21d2c02f82a50546331402e808906b500e6022800b000600cc003895b0072015c7e488a511d6230c2188d3c80af011400580030066001c4ad8039024e2d5c3a5805f1186015c69e808988620934277405f808a301463d4039808a1d2c093853b0102037460982a5054621b406c83d1047a0c7c0f940338006002c0c589df008a023402f8033023e049c099835f06ae022401c88eb18f622947e48c04811b01143a5890109d23f2403bc5bb188d017e022874b05ee0bcc3c38fc906a100ce022811f0e96049c29d80810546023412580de8007000c0b74017824602e2001c00b002e048c00780030325003e02282988007005c00380030a0600cc4ad871f0246041400781490a8e151453c8a7714f629f46bd8c7319e2313c59c806304ea221c12b87c90faa09c401681170efd003e02280170246002c1138033002e048c003800312b60414281847708d6017c6bd81490a8e018c007836304da0e5c1c98a4118e603ec55f8b33110e1f243ea82ef140629a44b985810f01003e2a3850308ee11ac02f8d7b00c6052436d888b149a2824016807719ba23c40078b371a1a00ec34140778a8e1dec11181a5042d017e0a4854714762cd413682751a66221a019c017004f071400340178016005c003895b003b011407f86cf0e8643d200bc04500ee03f400385470006140c005895b003a151453c8a7714f629f46bd8bdd19e2313c59c8063042e0e6c708888704ae1f243ea8a691406009c10581830d52005a013c149044217ec2ee869e803b001c03b80030a8e256c07e8503001600cc105846b003a08dc1b18e1100be28b451a8d7b027a050c63989f3166a0ee412d888703521f247b6401d800e002c03b80030a8e256c019820b08d611dc07e85030db629344458aa9003a04f40a18bc90aba02ec6bd8bdd042e009a05dca110a8e28ec59a88870f92337418c882e803b0114005800700ee000c2a3895b0066082c36d8aef08d611dc4458a4d01fa140c05d8cdd110e2cd459f8b37177a35ec5ee89dd14023434031839b005a007401d86830e761acc0ea8fc08067119c00380770006151c4ad80fd0a06002c0a4805f006604bc36980e1046208bc0d381cf01da2ef46bd826507361bd420e8fef053903b600586d3025e001c4fc8c230e4a41ea05dc2752072085a019c5470292017c0c685dd0065017e07e8e11207209b2019c50300be23c4621803280ef000c005811f031601dc36780ff0002028c0bc817e80ef002c0018007031602fc05d8076817f01140604077804a140c0a480bf0af215b403b840f081a151453c8a77177a042c678813f1fb901de05f80250292140c2a28a7914ee29ec5de81bf18e633c462783bd077e088403b857f062a18bc2ea85d11f3901de2b6857906f601dc5358acb0816283c35f81bd063102fe0a480250a0602fc207840d046e151453b8a7b14fa06fc6398cf1189e2ce414383bd0442221c0e882e70f923d140ae40bf8a0602fc62a88f081ab321c2a240bf804a03b45ee85030a8a1f540a48a7714f631cc6788c4f077a088417381bd1e8a035482480bf0bba1a5a06ac14901a903b62818a790a8903563c083730b523a3205dc0450316002c05d80c190aa060a05dc0070016009423584770006062c06085790ada02ec4458cdd01a902ee0a4846b08ee140c11b80bb177a042c2bf813f0c5e2b0455d8a01133a34341d18287077e2fcc39a80ec827f17542e88e72821701140a48bd113022d1c5a8889b1176041c55d8abd02e21ab4565410797a2088434f81030d7e17742c640bb829227e451d8a97157202ec14383bf17e60884076c1d103fe128473b40d58292009423b85030db62d2c3bf889b0afe035407685dd0baa450401940ed88ee11ac52681490a0603b455d8abd1a1a1ab401940ed844218bc56585d30d7e163206aca3b157203541de40c180060524003800b004a11ac23b8503018223c459a8b3f16662cdc5de8a01133a33c468683bf044203b40198683046e2fcc4c4828703a207fc25082b281db1afc2ee81ad09a61abc82740c1808a000c0a4800700160094235850303161f243ea805f096608dc30886a901762ef4060825b04be03e407385dd0bce34dc14389fd13f62af4627862f0b52083a060c2370faa1f240a481ad03f60a1c4fe8abd147e1a7c1de837104ad02ee4fc8a3b050e0ef415f81d106e22dca02fc7d50f92052423584770a061b6c445877f1422170c02f8bdd0176177406040bb8faa1f2436d877f0b86140c29f85590181017e51d8ab9077e07d43174003808a002c0c5800302461c7c02f80999e7a00660228c110a6e2b12001c0450016062c00c8003095a012a00cc0450016062c00386cf0c2214c44828191182a247a001c0450032002c0c5804701fa001c2a380dd0006159c07684f517fe14c42a288a5094629e453e8d7b16720e6c44382db0ede0d7c04485988007151c03385dd0006221c59a8b3f166635ec5ee8c8719e2151405a810701320a0413e857f0c6502d607e8397096a0e6c3bd82e90cfa394405d85c481330554083400381fa151c3e487d50006103c20684f9046e151453c8d7b117e0e5c7608a0280071f543e480fd0a8e02d42a284ff02162ef46bd8bdd0736) (ReplayFast.packedGroup 6 0x1140018833020204e409386e117e9001600080450e96049c29d80810546000c41986f1127900060228003106600040918005000e21143a38101047d001e0228be1012215542708c9909a2114c22b83848003011400080031066001c00280d1075a2f840488555085212c422b8054800f01140018833000e00140c34007808a00040018833108a03744b08be102ea126c24784c3158612fc86887c1150d00164b08001808a00040018195108a04d400b812312b61c7c04c4001801602fc02280010016000c4228245000e03f400286cf01fe004c37a8f128033285c53c83490a8a0b8416e84f90601004e0058003108a091400380fd0a8e0004240883d026e004c6bd90550195004e02280030002002c4228245090220cc53c82d6800f002c00e80010016000c4228245090220f441b87e3000e004c002c4810fc60214019883d106e21140028bdd1102120404280330032007c53d8a9f0a8a277450f84f909fe009c6e78aca804f2f446108a4c8027021401980f901ce096469b820d13b2286c68d834f1052004a00cc085143234341a788290032007a002c0850902285c53c8a97069a0d3c2a28829002613fc56580050e81001e422811d010a1f8c240883d106e21144198881000e2ef45ee802709f213fc0b9803300722a7c4ee81771d1a06ac1e440399052040c062853e80673d2c0e5803a804f20dc41e8881010a1f8c240854514f6313c50c8d0d1e960d3c41485fb0033039c009c1030f6a2c5a003c0850902275450b8a79152e3d2c1a6854510520c1c27a84f909fe0f5c0618011000e17ec55a89f51492223a003c0e7164e040c2da4001801602fc0058003108a20dc41e8245008e151c07e80130bba00044418019177a35ec5ee8397000e13e405a869b0646394411a8344800f03f40038a7714f606fc686801f00f601bc084825b03f218a200fc8290206033a003c0fd0a8a3dcc235800700f601bc1029044800f03f400386db060a007a003c0fd046e0da412d820901a63e24003401f808a11ac36d801f16aa1a0c54a88bb0d66319200cc0450006211441b883d0016091400980011106177441987170031007e4148acb02062f4452685b505d2187c1cd8e390cf9006653c89f90a8a3dcc235801900f601bc0ff8d390c51006654b89f91052001c5658103040629342da82370c4e0a2a000c0450006211406e88330d9e000430881630a6212fc1e940138016000c422804701fa151c00986cf01fe0004051817f0aae0ebc0b182db02cd004e02280031106002c4228245008e151c41e88371066004c4fc8a79152e1c5c2a28f7308d6006435981d50e6a1abc2698d390515006607e8ff3173e17ea009c0fd0a8e2ef46bd8bdd1ce61b7c063400b808a000c419800b12b6061a005c045000620cc422800b12b603445f080910aaa2ea426184bf0ea9002e0228003108a256c5f084a902e9001e414816a80070114003800b0006004c093874b003203d40558e251fce063c5fa88230a221aa436986cf0d1e02b407e8a6502a2021409d84f50a8a29e453d8bbd1af6313c1308f431c22084c7a58c6703b640cc34140198026001c0198045000e002c00c801308fd00660228013024e002c01c8003000e120400981270016256c08287e3010a00642a380fd110e38b44328b35167e2cdc6bd89dd143e34341cb8f4b069a20a425a84471dcd0066003895b008a002c2488013808a002c00980f500321d1c00f812f1fb5007e02280070016004c00c801f0a061d1c07a818f002e000c240854514f6313c01385c7010a07747a590f5008a1aa410981d519d9009e07e84810a06151453c8d7b042e29dc6398bbd14f6208c28888a10c2a384428f8f4304ca0b8452181ad1bd634dc0a181191792199c5e888b713590066022800b002603d400c812f0da623f200cc0450016004c07a818f000e005c07e8003090200643de80ad010a140c0a4854514f229dc53d8d7b18e628640d1821700ce09b43ee819c802f011400b4019831e208c240851101fa299405685030292151453c8a77177a31cc0d982611cfe3de469c4013800e256c38880450016004c369812f1e79004e0228013000e002c4ad80c08027011400180070902002c02b8123004e151c4ad871f01522fd43f18085110e2cfc5998b3713ba287c4ce8cf11a1a038c1a7834d007620a417082df0eee019c00c8fef033218ac2c08b27193e070c00940678a064002013c02700af015c022874280af0224003800300ae256c005808d0116140c27f84f901fa151c4ad84810fc602147168067110e177459b8ee71a1a20a2046c089000e000c02b854712b62194045c0ff03221db2044c00700ae03f42a380030902002c35486cf0fc602144328e2d022a132427c84ff00ce032452685dd1f4d01de6398cf1077e18bc2e78a4280af01143a1804500ae001c001895b001601dc0448c3108a2091c257892d04c502260228fb480ef0114001800b0d9e02143f1800712b6240c388805709ea120448f84e9112a2ffc4328545029215e42b68a7914ee2cac678830d020d015e003895b00ad017e44390df0bc1015e00580450e86240c03b4003800605ba019c95b03c9000e02280030016001c23f80450006049c0058033007338940c583788067001c001800b12b600cc022874b024e2edc4828533011641ea019c0450016))) (q (q (ReplayFast.packedGroup 6 0x3da441986330c56051c7ce401d805602da00bc00100322574022811f199203cc7878497118a009a002c60d0001000e000800508e2258c0228005000603c483b400f8a2a0002001c001008a003c0028471003a140c001872f0292008c07980170bb200f4679803b0b0e175467a8833003e19da01ec001000a003c238801d0a0605242408ea5037e1fea01dc001002e1764397800508e2003c2408003003a140c6798545007229dc0df81c88073151453c8d7b00c6147c64f4023800200740a4872f000a11c400784810006140c04280170bb2008c01c8acb006a151453c8a7b1af6286410b8ccc806b1f743e88034807300040028471001e120400e85030312075475289d7042500d600085d9159633cc5e880bd1096007e560899d1af9005e000800f003a1cbc00284710902140c0c48016801f011400280db1f660004022800501b6000c0c48039003e208c664800f006a026a007c001000600e400f800501b622342b7801d02923e34238850315fa2bdc5008abd1a360724752800e8073001406d80b0803f0114000801d000a036c7c6801f0b2e00d62c4802d9fc210cc013cdd70001008e00085d902920014238800301d203ec2f38d37184627f455e862d0b0233a200fc0010292001423880030a0606243ae8af315fa2f74500899d190e0a3c0e48ea51ee6074c2f080e901f63a546308f2a803b0114002801390ce027444640058002257c00c8013003e0014034810c800b000400f8003000a151c0c4858901fa24cc5f2801d0eba2bf457b89dd1672221c011836506ce10ec164810f13b500760008003000a007c2a3858901fa2f944998013003a221c59a8b3f177a35ec5ee89dd133a145c26c8027005a01b47e3861a805b0004395800301fa16240c489db172200ae0d68682804f0004001858903661cac07e8be50efa1dec1b385cd05520e54013827b066a00aa00ec001008a1cac3978003000a007c2a3858901fa2f9449980130f961f5c00e877f087629ac5538a89169a22e4016851709b2175c1b28591120e27c46818a331b8d00b6000858900062ad455889f50cb206cc681401d8006007400f402b85020ee2013c0010e561cbc0c48af913b6293454986830b1e159404b8bc880470004001858901fa2f940c489dd146e26741ca833706820d0c1dd813d1d19007e0008045002600640018547026a162407e801f15e62f7426c85cb004603dc041887720bd008e0008019026a1624001854701fa007c5798bdd177a39cc57b8b391af600140478023110e20f482a8001000603f42c48547018d008e0008019026a1624001854701fa007c5798bdd09b2173c0478afd13ba35ec5de8013000a1f2c3eb8023021e10ea00fc001008a006409a8589012206243ae89590e4a1cbc8858083003e36a2009c0010006001400c854703121f8c0428027002600ac019802d15fa2bdc4ee8a1f1672346c0718887010e16dc2dc883f1de613b45488e13006900ce2d18000805b000401587e3010a062400186130a8e1d746a0802d0c0215643658683110e2cfc4ee8a1f133a038c4fb8d03041e0a0c136402d800200ac3f180850026062400186130a8e03a407d802d110e20e436585b90dce2a7c2eb8a1f133a2a8c071841115fe14241b18196805b000400180fb01d202140c48b3f166e277450f8d0d01c600ec2dc89f71a6e083a015c0010fc602140c480030c26151c2c480fd099224cc3008be5110e15645268b3d18ae350456540138032004c03440278002011400280850fc6000c00c85470312024409a858901fa2564300855b0026020c43b8da9003e1c943ae8af315ee2f7459c8d1b09b2221c2db87f70081007e0228f291bb5004e000800301fa16242a381890e5e18643ae40058002006400185470312046c003858901fa2564002802b0146397c3978ef10eba05244228af315ee2f7455e8b390a2e023c3198327110d001600080190236256400280131fa6000a00ec00101fa162410b8a2d146a31cc4f98261050209fc13a4013808a046c04188771de236a2002c0190236001c00085890006151c07e81890e5e1d745798bdd0a2e2ef47398d7b12b2006414a4003800201140018005002611c401486e909021cbc61580010a0606242c480178eba035457e40138032138c001c00100063552002c013000a138a009c00112c6004c00c81e28027001461580010e5e005c0a4811f0a0606242c4875d15fa2bdc5008abd1a36072475280bd00322fbc00980f2803325940004017800200144b18046800b00044aa800480272234007c001008a06244198c770c6606643c484a10afe2f4458d802d0b71001e02280a71c3900160018045000212a408f86b9000a23ac17f835f0db2028a002c04515d9000e4ae8001800203d481d8002800300140018007008a001400188330a76304c000895b005d0016000812f005e000c002884502022b8a002c001005e25840008005001d002e2f5862c800b00040178961008a000409786d3000a03fc47e4005808a002c00086d3000a00bc07e8547025e000c41987e312b604441058837107a004c23384a5153a12645ff8905126e230c25f875500c203bc1ec8307065a006401e805d177a35ec114851f072e069c084825a80270114000804a80170114000802f095a256c025400580020c8401240018002000c0028007908a) (ReplayFast.packedGroup 6 0x11a400b80fd0b1229344f3801f177a081c0358264803f00040028003014216245798c71000e0074004801908ce003423a8469149a112c001800500021624003801d00120064233800d08ea11a452680a115e6150c6388a97147604840598065002e03f43ae8a31159627c42ac8ab10b7214f43108272801b0014022800301d6038406d8d2506ba05b47e487510aa607a40f5832e80130114001801d000e005c04e88670a7602041eb801f003201cc46288c308720cb403a8009001a049200fc003095a0114001853b10ce027404083d501c2027c7bb835f0062359a00ec0010006001400b800700260524281804901c212b406d835d060e00742a28a7718e63e8c1df401d8002000c002801701fa16240098049095a001c06d80e106be024c00e82650a061cbc0a48e97046e107c7d1829c803b00140008003002e0124070872f0b1227ac5de81bf15e6308c3ae81cf0459004e022800700250066000895d0009005e00280010006258c012400f817a42dc00b4007803200160178003808a003c0028003012a3eca001c00112be0004022800f000a05340018753004500160228003001e14b400e8095019a15540028007085212c422b84550ea2056a00ec00112be001e0078007003e011400e80030ea200a4013401f800205a44ac801e8053000c124401d8002003c0018255000a001c0b485470312162407e801d00521c943ae8af315ee2ef46bd8b3904c2085c478885b13ce10ea014c001008a001c007816900472564029401f808a240a00ec00f0006095406680810122055c4ca8ba90982008a003c0450002003c00182550a5a03340028189010a007404a8181000e15542cb882301fa119c5d484b3097e1304261801f004e1c943ae8af315fa18646bd8bdd13ba287c3e8804f0e16075c3014027808a000c007852d019a052a011c0450006003c066852d02f61c8c684800900a2049402c401f808a003c04a80030102219c75f401d80020014042800f000609540c485470fc60074019813511e22cd459b8bdd1a1a16dc2dc86af09a6021c12e857f0c1203a4250401d800200143f18547010a000c0c4858901fa18643008a4520061b2c478813100bd003e000896300020114007800312ba3f843a8801d1f92229436b822511d10076022860680230eac142400f808a000400880030b1200645fb80f10272172c09687531b0215ec002802901fa12040c4895d001e08ac042801d09ea151453c8a7b14fe35ec5ee8c4f1a1a315c10b853d042616dc3ae86a10fa2040a00ec0451f0900460008005003e16242408003002203f400e802315e62bf45de8d7b190e3d640d98f550a8a364c27b8a4d1512279c10380d70ad1008e00080fd000a162424080030312400c01189d514f200b46c981ab03660b7409d803f13e201e403689cd14664032011c0010b12400c0c4875d003a03f4002848100062ef46bd8bdd1eb23d5410b85850d062b2c679858713d22f4451c88510ad2081c29e84f70c3a188c2a2807714ed007600080fd000a16242408189010a04ec00e8af315fa2bdc6bd8a1f190e346c10b85451b26021c27b8d030436067200ec001000a16240c48085027603f42408003200600b45de8d7b1eaa098410b8683159633cc4f4885b0b0e26047b487d1199a16dc4cc8a1c80230004022895d0006056400085890312007c4ae801902fa00743ae872520060014042818f0902000c01d81290256016c00880270046103427b854514f6313c50c8d0d0079008e0008005010a16240018189004606ac79a89d513a62ef4524825f03da039c11989e5193e0a84185802a803b00040028085090206245798afd15ee2ef44ee8a1f190e2af468d8f451e6a15146c9808709ee222c50482f1068e0ed41d9801c807700044ae801902fa007c01380010b12400c0c48005010a1204001803b081a13dc2a28a7b189e28646868f45007b3d2c109808719721a0c1858a0d064900ee000858903121d743929003000a0214001802303563cd44ea89d3177a292412f81ed01f2039c11989e5193e0a9c18581470057073c7f44023800a12040168a4d177a008a013c43d1e1d008e00085890006279c56581ad03d9007e00c804500250016000804500060014066824f023614b42aa89550951007600085890006340c526801f0e4e007200fc6330c62160405240178c6602f440140058002258c000800512ca078a002c001003e1c9400c800512ba011406d8003009a34947f08fc9004e311c4828bb6800b000400280170032036c00f8727000606242c480fd12ba360c079802b0046102c0d581b313de27c46278ab11e8a0854108803f00de273464f8cb90b9e156429e4023800203f42c48003005a2ef46bd8bdd1eb23d541308acb0d06008c50589e90b0e0bbc11d402d8002000c0c489d514f2151427b84fd148e340c4e481e70d0500ae022800101b611f4015401f8002011400c80db0006007c026895d005900ae36c8cc0803f000400280170032036c6c180f30002162407e81890eba2bcc5de826104ca3d640d98af71a362af45ee8d7b15ea036c001801f0afa008c2c3888d106618ac31985d3028e133c2d8826b03f21eac3534023800203f42c4839b0a2e216c3cd848c803f000407e81890b121d745798d7b042e2ef41308f5515ee2af406d80030d0627a442d8587111a)) (q (ReplayFast.packedGroup 6 0x15f411081e10c5a21442ea85e71a85003e00080050a0605243978017001233cc784800f191e161c01c401b800a000c000800d0026140c0a48017003611a423a80211d560d8c12e833b076d005600280010026005c3978019001a00440058d7b0a0605242a2875b0036007c1b180150afa00741c8833306820edc3af825c803b179c2ef8bec802b001400085d90a060524397801719e600d400a8217072e3d942f689811ed2007200ac01701d203ec00a401f8002001400980170e5e006400685030a8a006c008875b1252364c0058d7b0bb205240048a4d111600844f38acb13fa15f46118a5103be09040a7836500c6085c1c88f650bda0d044c0801d90a2267a005c005000600042ec850302921cbc00b89f9147629e454b8ab91846364c2a289291d561d6c00d857d001616ca008c0050026005c00c800d0a0605240088d7b003e2bf457b899d190e364c2a28929003600841b1801d0a9900860008d1b157a003400981490e5e005c4458d03001e2d2c2c387dd05c2021c343889d0df9007e00080050006004c00b872f003200340088bdd0a0605240048c710eba1adc00f8a77037e31cc6788c2314a202f4010860b081e10347554021802e18b42cf85810afe14f413b853e803f000400280450e5e1d743548013003200247f08112803b323c1db885106660a1200ac001000a140c0a4872f002e1a0c67989870616323c51e8a4114322afc1a582e1001d004600280010006140c0a4872f002e27e451d8a7915e6308c6c9892918e21d7435b8eaa801b0114001800700123f8425680db18123482004c0050002258c0018045000e00740758019002a00140008003002e03f42c48011177a09941308bdd1af600240118007003a0064006801f004a0084207840d09ee0d8c11c854502be290c53b8a7f18e6315c3128c710fda14f2010c001004a005c07e858900222ef41328d7b0012008c003801d0032003400f802108160b740da839106ca290c0138a1d18ae31c4518402786920d1c3e88071160d008600080050006005c07e858900222ef41328009003a008427e807f1499008600080050012008c012802113022144003801d003200343e88e75003e005c2c4854514ee29ec53f8c731432315c638802706923de473f82df03ed00860008003002e03f42c48011177a099400e89c113ca081c2ac80210381004600180450032007407580070022005605086d501e600a400a8cf4802300140008009003e005c53c854509ee001c00e8019001a364c5798a17004603f42c48c71004a00444f589f11466009c16e839106ca0eac1a483470fa201c403e8b06804f01144458a471cea26045a687d110a215fc45e8ad0802300040128af30b1231c40048023000e007400c800d002e03f413280110372009c1868970804f000400b80fd0b12099400881b9000e00740048019001a0b740128af318e2285c011801f043a0d22008c005004a002400f8a790a8a13dc0118007003a00640068e75002100960008007003a002400c800d002e03f42c48587033d00460028001000600440128009003e005c53c854509ee001c00e8019001a364c52684ed01fa16241328af318e2285c01386b7200e35a403e8346804f00140018001008a006454e89050b12005c07e82610012007c53c854509ee001c00e800d1b262bcc51d875d146208043928141051220cc1dd4025800a000c0008045003a03ac00f8017001229e42a284f50b1203f4130823304ca069c27b8007003200346c98a3b004630340f481eb0ea2240c100874902ca20cc63b83bb0f1239d2011c001002e03f42c486991c72085a008c001000a000c579858918e2002400f801714f2151427b8007003a00640068d93142e03f4032812101662c3c3e8802313e22ac4519869920ba0c2c19b8010804700040028003024202cc27b85891461003600184ad0019007e00280030002006400b8009003a03ac07e8589000e119c006846908ea007c014801b00462ef46bd8bdd04c209940d382310d52057c1008185072213dc11c8341066634040138d0d1e822bd463840238002000c0028007003a03ac00c8467003e00a4004800d002e03f42c48a3b004613dc1b1802504ca27bc4f882ed156228cc34c83911eca0ccc1db83b902820862014c0030daa03cc1c78231006e1722011c001008a0014003801d00120064233800d08ea11a45238b4d11162bcc00b80fd0b1231c445e8543004a09944f589f1156228cc34c802304a2161c73a89810fa2214402140238002006c35b855900450096002800100062bcc2c48c71000e0074004801908ce003400d801f08ea03ac0d382310d521fb4011401f800a000c0008007003a002400c8467001a11d400b80fd0b12019405081210166007c27b8363004a2ef46bd8bdd04ca0e4416f83410666009c7a0829118e1009e0008003002e03f42c486b70ab2340429e8a9f133a1892012c001000600140048017003e0d8c27b81210166001c00e801908ce003407e8589147600944f88ab114661a641c88f6505be0ccc28c4025800a00040228003014216245798c710012007c27b84b300ca001c00e801908ce003423a801701fa09943f680230d52299a011c00500022bcc54b8a3b08ea11a400b85890eba16e42d9862704e5007e000800500060284003801d00120064233800d08ea) (ReplayFast.packedGroup 2 0x1c000800319e90006000804517ed000e0788001800200144b1800500020024005895d000601147ab400b808a000c0098007001202bc00c8fe10016028436a80f32242054c072842a801700040028013002e1cbc00c800d029200442ec800b1af6005453b8a7b14fa06fc6398cf11a1a308c528801b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700083 : (runProg 6 (evenMask 217) (s700083,get4 s700083 0) p700083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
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
  intro h16 h24 h40 h64 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2705,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z574,Z3467,Z574,Z574⟩,Z1247,(R Z1947 u40 40)⟩,⟨⟨Z159,(R u64 Z2842 64),Z159,Z159⟩,⟨Z740,Z3619,Z740,Z740⟩,Z1411,(R u41 Z2085 41)⟩,⟨⟨Z276,Z3133,Z276,Z276⟩,⟨(R Z930 u81 81),Z3767,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1560,Z2345⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3324,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1078,Z3892,Z1078,Z1078⟩,Z1772,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2748,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z600,Z3517,Z600,Z600⟩,(R u25 Z1292 25),Z1991⟩,⟨⟨Z185,(R Z2971 u57 57),Z185,Z185⟩,⟨Z773,Z3661,Z773,Z773⟩,Z1434,(R u41 Z2183 41)⟩,⟨⟨Z296,Z3211,Z296,Z296⟩,⟨Z969,Z3800,Z969,Z969⟩,Z1583,Z2375⟩,⟨⟨Z403,Z3341,Z403,Z403⟩,⟨Z1127,Z3916,Z1127,Z1127⟩,Z1821,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2795,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z643 u9 9) u45 45),Z3542,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,(R u25 Z1343 25),Z2019⟩,⟨⟨(R u1 Z207 1),(R Z3025 u57 57),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z816,Z3688,Z816,Z816⟩,(R u94 (R u89 Z1479 89) 94),Z2239⟩,⟨⟨Z316,(R u64 Z3266 64),Z316,Z316⟩,⟨Z1004,Z3842,Z1004,Z1004⟩,Z1606,(R u109 Z2410 109)⟩,⟨⟨(R Z483 u9 9),Z3417,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1174,(R Z1865 u116 116),(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2819,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z3582,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u89 Z1382 89),Z2064⟩,⟨⟨Z250,Z3081,Z250,Z250⟩,⟨Z896,Z3746,Z896,Z896⟩,(R u94 Z1540 94),(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z343,(R u64 Z3282 64),Z343,Z343⟩,⟨Z1042,Z3868,Z1042,Z1042⟩,Z1727,Z2466⟩,⟨⟨Z531,Z3443,Z531,Z531⟩,Z1231,Z1907,Z2646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2725 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z581,Z3493,Z581,Z581⟩,Z1253,Z1957⟩,⟨⟨Z173,Z2876,Z173,Z173⟩,⟨(R Z746 u16 16),Z3639,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1416,(R u41 Z2121 41)⟩,⟨⟨Z283,(R u109 Z3141 109),Z283,Z283⟩,⟨Z941,Z3774,Z941,Z941⟩,Z1567,Z2349⟩,⟨⟨Z386,Z3328,Z386,Z386⟩,⟨Z1095,Z3898,Z1095,Z1095⟩,Z1782,Z2522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2752,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z613,Z3524,Z613,Z613⟩,(R u94 (R u89 Z1315 89) 94),Z1997⟩,⟨⟨Z189,(R (R Z2995 u106 106) u121 121),Z189,Z189⟩,⟨Z804,Z3670,Z804,Z804⟩,Z1438,Z2223⟩,⟨⟨Z300,Z3237,Z300,Z300⟩,⟨Z979,Z3813,Z979,Z979⟩,Z1587,Z2388⟩,⟨⟨Z470,Z3361,Z470,Z470⟩,Z1148,Z1828,(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2802,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u109 Z648 109),Z3557,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u25 Z1353 25),Z2024⟩,⟨⟨Z218,Z3043,Z218,Z218⟩,⟨Z820,Z3703,Z820,Z820⟩,(R u89 Z1486 89),Z2243⟩,⟨⟨Z320,(R u64 Z3270 64),Z320,Z320⟩,⟨(R Z1011 u24 24),Z3848,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u94 Z1635 94),Z2417⟩,⟨⟨Z499,Z3424,Z499,Z499⟩,Z1186,(R Z1870 u116 116),Z2634⟩⟩,⟨⟨⟨Z147,Z2823,Z147,Z147⟩,⟨(R u94 Z707 94),Z3591,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1399,Z2068⟩,⟨⟨Z257,(R (R Z3099 u116 116) u128 128),Z257,Z257⟩,⟨Z901,Z3753,Z901,Z901⟩,(R u94 Z1544 94),(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨Z347,(R u64 Z3286 64),Z347,Z347⟩,⟨Z1050,Z3872,Z1050,Z1050⟩,(R Z1736 u33 33),Z2476⟩,⟨⟨Z543,Z3449,Z543,Z543⟩,Z1235,Z1924,Z2652⟩⟩⟩,⟨⟨⟨⟨Z35,Z2737,Z35,Z35⟩,⟨(R Z588 u16 16),Z3503,(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1972⟩,⟨⟨Z177,(R (R Z2891 u116 116) u128 128),Z177,Z177⟩,⟨Z756,Z3649,Z756,Z756⟩,Z1426,(R u41 Z2125 41)⟩,⟨⟨Z287,Z3158,Z287,Z287⟩,⟨Z946,Z3783,Z946,Z946⟩,Z1571,(R u109 Z2358 109)⟩,⟨⟨Z393,Z3333,Z393,Z393⟩,⟨(R (R Z1116 u24 24) u30 30),Z3904,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R Z1789 u33 33),(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z617,Z3530,Z617,Z617⟩,(R u94 (R u89 Z1319 89) 94),(R Z2001 u40 40)⟩,⟨⟨Z193,Z3005,Z193,Z193⟩,⟨Z808,Z3675,Z808,Z808⟩,Z1444,Z2231⟩,⟨⟨Z305,Z3255,Z305,Z305⟩,⟨Z989,Z3825,Z989,Z989⟩,Z1594,Z2392⟩,⟨⟨Z474,Z3393,Z474,Z474⟩,Z1163,(R Z1839 u40 40),(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2806,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z671,Z3564,Z671,Z671⟩,(R u89 Z1368 89),Z2029⟩,⟨⟨(R u65 Z227 65),Z3052,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z824,Z3710,Z824,Z824⟩,(R u94 Z1529 94),Z2267⟩,⟨⟨Z331,(R u64 Z3274 64),Z331,Z331⟩,⟨Z1021,Z3855,Z1021,Z1021⟩,(R u94 Z1646 94),(R u109 Z2424 109)⟩,⟨⟨Z517,Z3430,Z517,Z517⟩,Z1195,Z1881,Z2638⟩⟩,⟨⟨⟨Z151,Z2830,Z151,Z151⟩,⟨Z715,Z3611,Z715,Z715⟩,Z1403,Z2072⟩,⟨⟨Z261,(R (R Z3103 u116 116) u128 128),Z261,Z261⟩,⟨(R Z908 u17 17),Z3758,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u94 Z1549 94),(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z351,(R u64 Z3290 64),Z351,Z351⟩,⟨Z1057,Z3878,Z1057,Z1057⟩,Z1754,(R Z2484 u128 128)⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z3455,(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,Z1239,Z1933,(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2744,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z595,Z3510,Z595,Z595⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1976 u118 118)⟩,⟨⟨Z181,(R Z2967 u57 57),Z181,Z181⟩,⟨Z768,Z3654,Z768,Z768⟩,Z1430,(R u41 Z2172 41)⟩,⟨⟨Z292,(R u94 Z3191 94),Z292,Z292⟩,⟨(R Z960 u17 17),Z3791,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1576,(R u109 Z2365 109)⟩,⟨⟨Z399,Z3337,Z399,Z399⟩,⟨(R Z1120 u30 30),Z3910,(R Z1120 u30 30),(R Z1120 u30 30)⟩,(R (R Z1815 u97 97) u107 107),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2791,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z626,Z3536,Z626,Z626⟩,(R u89 Z1323 89),Z2007⟩,⟨⟨(R u1 Z200 1),(R Z3020 u57 57),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z812,Z3682,Z812,Z812⟩,(R u25 Z1464 25),Z2235⟩,⟨⟨Z309,(R Z3260 u128 128),Z309,Z309⟩,⟨Z997,Z3829,Z997,Z997⟩,Z1598,Z2402⟩,⟨⟨Z478,Z3399,Z478,Z478⟩,(R Z1170 u24 24),(R Z1844 u40 40),Z2600⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2815,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z689,Z3575,Z689,Z689⟩,(R u89 Z1378 89),Z2060⟩,⟨⟨(R u65 Z237 65),(R u64 Z3069 64),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z829,Z3719,Z829,Z829⟩,(R u94 Z1536 94),(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z335,(R u64 Z3278 64),Z335,Z335⟩,⟨(R Z1038 u116 116),Z3861,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1723,(R u64 Z2441 64)⟩,⟨⟨Z521,Z3436,Z521,Z521⟩,Z1200,(R u109 Z1899 109),Z2642⟩⟩,⟨⟨⟨Z155,Z2834,Z155,Z155⟩,⟨Z736,Z3615,Z736,Z736⟩,Z1407,Z2076⟩,⟨⟨Z265,(R (R Z3126 u45 45) u57 57),Z265,Z265⟩,⟨Z923,Z3762,Z923,Z923⟩,Z1556,Z2341⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3320,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1070,Z3888,Z1070,Z1070⟩,(R (R Z1763 u97 97) u106 106),(R u49 Z2490 49)⟩,⟨⟨Z567,Z3462,Z567,Z567⟩,Z1243,Z1943,(R u49 Z2694 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2718 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z575,Z3488,Z575,Z575⟩,Z1248,(R Z1948 u40 40)⟩,⟨⟨Z160,(R u64 Z2845 64),Z160,Z160⟩,⟨Z742,Z3620,Z742,Z742⟩,Z1412,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z277,(R u109 Z3134 109),Z277,Z277⟩,⟨(R Z933 u81 81),Z3769,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1561,Z2346⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3325,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1089 u81 81),Z3893,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1773,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2749,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z601,Z3519,Z601,Z601⟩,(R u25 Z1296 25),Z1992⟩,⟨⟨Z186,Z2983,Z186,Z186⟩,⟨Z774,Z3665,Z774,Z774⟩,Z1435,(R u41 Z2185 41)⟩,⟨⟨Z297,(R u64 Z3219 64),Z297,Z297⟩,⟨Z970,Z3803,Z970,Z970⟩,Z1584,(R Z2381 u106 106)⟩,⟨⟨Z404,Z3343,Z404,Z404⟩,(R u94 Z1135 94),Z1822,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2796,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z644 u9 9) u45 45),Z3543,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R u25 Z1344 25),Z2020⟩,⟨⟨(R u1 Z211 1),Z3030,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z817,Z3697,Z817,Z817⟩,(R u94 (R u89 Z1480 89) 94),Z2240⟩,⟨⟨Z317,(R u64 Z3267 64),Z317,Z317⟩,⟨Z1005,Z3843,Z1005,Z1005⟩,(R u64 Z1613 64),(R u109 Z2411 109)⟩,⟨⟨(R Z484 u9 9),Z3418,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1180,(R Z1867 u116 116),(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z139,Z2820,Z139,Z139⟩,⟨(R Z696 u30 30),Z3585,(R Z696 u30 30),(R Z696 u30 30)⟩,(R u89 Z1383 89),Z2065⟩,⟨⟨Z251,Z3082,Z251,Z251⟩,⟨Z897,Z3747,Z897,Z897⟩,(R u94 Z1541 94),(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z344,(R u64 Z3283 64),Z344,Z344⟩,⟨Z1044,Z3869,Z1044,Z1044⟩,Z1728,Z2468⟩,⟨⟨Z532,Z3445,Z532,Z532⟩,Z1232,(R u109 Z1911 109),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2726 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z585,Z3495,Z585,Z585⟩,(R u25 Z1256 25),Z1963⟩,⟨⟨Z174,(R (R (R Z2887 u116 116) u118 118) u128 128),Z174,Z174⟩,⟨(R Z747 u16 16),Z3641,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1417,(R u41 Z2122 41)⟩,⟨⟨Z284,(R u109 Z3145 109),Z284,Z284⟩,⟨Z942,Z3776,Z942,Z942⟩,Z1568,(R Z2350 u45 45)⟩,⟨⟨Z387,Z3330,Z387,Z387⟩,⟨Z1101,Z3901,Z1101,Z1101⟩,Z1783,(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2753,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z614,Z3525,Z614,Z614⟩,(R u89 Z1316 89),(R Z1998 u40 40)⟩,⟨⟨Z190,(R (R Z2996 u106 106) u121 121),Z190,Z190⟩,⟨Z805,Z3671,Z805,Z805⟩,Z1439,Z2228⟩,⟨⟨Z302,Z3248,Z302,Z302⟩,⟨(R Z985 u81 81),Z3821,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1588,Z2389⟩,⟨⟨Z471,Z3363,Z471,Z471⟩,Z1159,Z1832,(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2803,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u109 Z659 109),Z3559,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u25 Z1354 25),Z2025⟩,⟨⟨(R u65 Z221 65),(R (R Z3046 u107 107) u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z821,Z3704,Z821,Z821⟩,(R u89 Z1490 89),Z2246⟩,⟨⟨Z328,(R u64 Z3271 64),Z328,Z328⟩,⟨(R Z1012 u24 24),Z3849,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1640,Z2418⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3425,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,Z1187,Z1871,Z2635⟩⟩,⟨⟨⟨Z148,Z2827,Z148,Z148⟩,⟨(R u94 Z711 94),Z3595,(R u94 Z711 94),(R u94 Z711 94)⟩,Z1400,Z2069⟩,⟨⟨Z258,(R (R Z3100 u116 116) u128 128),Z258,Z258⟩,⟨Z902,Z3754,Z902,Z902⟩,(R u94 Z1545 94),(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨Z348,(R u64 Z3287 64),Z348,Z348⟩,⟨Z1051,Z3874,Z1051,Z1051⟩,(R Z1737 u33 33),Z2479⟩,⟨⟨Z544,Z3451,Z544,Z544⟩,Z1236,Z1929,Z2681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2738,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z590 u16 16),Z3505,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u89 Z1272 89),(R Z1973 u118 118)⟩,⟨⟨Z178,(R (R (R Z2892 u116 116) u118 118) u128 128),Z178,Z178⟩,⟨Z757,Z3651,Z757,Z757⟩,Z1427,(R u41 Z2126 41)⟩,⟨⟨Z289,(R u64 Z3172 64),Z289,Z289⟩,⟨Z953,Z3784,Z953,Z953⟩,Z1572,(R u109 Z2359 109)⟩,⟨⟨Z396,Z3334,Z396,Z396⟩,⟨(R (R Z1117 u24 24) u30 30),Z3907,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R Z1791 u33 33),(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2787,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z618,Z3531,Z618,Z618⟩,(R u94 (R u89 Z1320 89) 94),(R Z2002 u40 40)⟩,⟨⟨Z194,Z3007,Z194,Z194⟩,⟨Z809,Z3677,Z809,Z809⟩,Z1447,Z2232⟩,⟨⟨Z306,Z3257,Z306,Z306⟩,⟨Z991,Z3826,Z991,Z991⟩,Z1595,Z2399⟩,⟨⟨Z475,Z3394,Z475,Z475⟩,Z1165,(R Z1840 u40 40),(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2807,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z676,Z3568,Z676,Z676⟩,(R u89 Z1369 89),Z2057⟩,⟨⟨(R u65 Z231 65),Z3062,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z825,Z3712,Z825,Z825⟩,(R u94 Z1530 94),Z2268⟩,⟨⟨Z332,(R u64 Z3275 64),Z332,Z332⟩,⟨Z1029,Z3856,Z1029,Z1029⟩,Z1649,Z2428⟩,⟨⟨Z518,Z3432,Z518,Z518⟩,Z1196,Z1887,Z2639⟩⟩,⟨⟨⟨Z152,Z2831,Z152,Z152⟩,⟨Z719,Z3612,Z719,Z719⟩,Z1404,Z2073⟩,⟨⟨Z262,(R (R Z3104 u116 116) u128 128),Z262,Z262⟩,⟨Z920,Z3759,Z920,Z920⟩,(R u94 Z1551 94),(R u109 Z2326 109)⟩,⟨⟨Z352,Z3317,Z352,Z352⟩,⟨Z1058,Z3880,Z1058,Z1058⟩,Z1757,(R Z2485 u128 128)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3456,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,Z1240,Z1934,(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z597,Z3512,Z597,Z597⟩,Z1288,Z1977⟩,⟨⟨Z182,(R Z2968 u57 57),Z182,Z182⟩,⟨Z769,Z3656,Z769,Z769⟩,Z1431,(R u41 Z2174 41)⟩,⟨⟨Z293,(R u94 Z3194 94),Z293,Z293⟩,⟨(R Z962 u17 17),Z3794,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1579,Z2369⟩,⟨⟨Z400,Z3338,Z400,Z400⟩,⟨(R (R Z1121 u24 24) u30 30),Z3911,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R (R Z1817 u97 97) u107 107),(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z87,Z2792,Z87,Z87⟩,⟨Z632,Z3538,Z632,Z632⟩,(R u89 Z1324 89),Z2009⟩,⟨⟨(R u1 Z201 1),(R Z3021 u57 57),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z813,Z3683,Z813,Z813⟩,(R Z1471 u30 30),Z2236⟩,⟨⟨Z310,(R Z3261 u128 128),Z310,Z310⟩,⟨Z998,Z3830,Z998,Z998⟩,Z1599,(R Z2403 u45 45)⟩,⟨⟨Z479,Z3412,Z479,Z479⟩,(R Z1171 u24 24),Z1853,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z3577,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u89 Z1379 89),Z2061⟩,⟨⟨Z244,(R u64 Z3070 64),Z244,Z244⟩,⟨Z883,Z3726,Z883,Z883⟩,(R u94 Z1537 94),(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z336,(R u64 Z3279 64),Z336,Z336⟩,⟨(R Z1039 u116 116),Z3865,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1724,(R u64 Z2447 64)⟩,⟨⟨Z522,Z3437,Z522,Z522⟩,Z1228,Z1901,Z2643⟩⟩,⟨⟨⟨Z156,Z2836,Z156,Z156⟩,⟨Z737,Z3616,Z737,Z737⟩,Z1408,Z2078⟩,⟨⟨Z266,(R (R Z3128 u45 45) u57 57),Z266,Z266⟩,⟨Z925,Z3763,Z925,Z925⟩,Z1557,Z2342⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3321,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1071,Z3889,Z1071,Z1071⟩,Z1765,(R u49 Z2491 49)⟩,⟨⟨Z568,Z3463,Z568,Z568⟩,Z1244,Z1944,(R u49 Z2698 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2719 113),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z579,Z3489,Z579,Z579⟩,Z1250,(R Z1950 u40 40)⟩,⟨⟨Z161,(R u64 Z2851 64),Z161,Z161⟩,⟨Z743,Z3632,Z743,Z743⟩,Z1413,(R u41 Z2119 41)⟩,⟨⟨Z281,Z3135,Z281,Z281⟩,⟨(R Z934 u81 81),Z3771,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1562,Z2347⟩,⟨⟨Z383,Z3326,Z383,Z383⟩,⟨(R Z1093 u81 81),Z3896,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1774,(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z61,Z2750,Z61,Z61⟩,⟨Z609,Z3521,Z609,Z609⟩,(R u25 Z1298 25),Z1993⟩,⟨⟨Z187,Z2985,Z187,Z187⟩,⟨Z775,Z3666,Z775,Z775⟩,Z1436,(R u41 Z2186 41)⟩,⟨⟨Z298,(R u64 Z3220 64),Z298,Z298⟩,⟨Z971,Z3808,Z971,Z971⟩,Z1585,Z2382⟩,⟨⟨Z405,Z3345,Z405,Z405⟩,(R u94 Z1138 94),Z1826,(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2797,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z646,Z3553,Z646,Z646⟩,(R u25 Z1345 25),Z2021⟩,⟨⟨(R u1 Z212 1),Z3032,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z818,Z3699,Z818,Z818⟩,(R u89 Z1484 89),Z2241⟩,⟨⟨Z318,(R u64 Z3268 64),Z318,Z318⟩,⟨Z1009,Z3845,Z1009,Z1009⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),(R u109 Z2412 109)⟩,⟨⟨Z496,Z3420,Z496,Z496⟩,Z1183,(R Z1868 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨⟨Z141,Z2821,Z141,Z141⟩,⟨(R (R Z697 u16 16) u30 30),Z3586,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1392,Z2066⟩,⟨⟨Z255,Z3088,Z255,Z255⟩,⟨Z898,Z3749,Z898,Z898⟩,(R u94 Z1542 94),(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z345,(R u64 Z3284 64),Z345,Z345⟩,⟨Z1045,Z3870,Z1045,Z1045⟩,Z1730,Z2472⟩,⟨⟨(R Z536 u9 9),Z3446,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1233,(R u109 Z1912 109),Z2648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2731 u118 118),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z586 u16 16),Z3496,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1257 25),Z1965⟩,⟨⟨Z175,(R (R (R Z2888 u116 116) u118 118) u128 128),Z175,Z175⟩,⟨(R Z748 u16 16),Z3644,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1418,(R u41 Z2123 41)⟩,⟨⟨Z285,Z3146,Z285,Z285⟩,⟨Z943,Z3778,Z943,Z943⟩,Z1569,(R Z2352 u45 45)⟩,⟨⟨Z388,Z3331,Z388,Z388⟩,⟨Z1102,Z3902,Z1102,Z1102⟩,Z1784,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2754,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z615,Z3527,Z615,Z615⟩,(R u89 Z1317 89),(R Z1999 u40 40)⟩,⟨⟨Z191,(R (R Z2997 u106 106) u121 121),Z191,Z191⟩,⟨Z806,Z3672,Z806,Z806⟩,Z1440,Z2229⟩,⟨⟨Z303,Z3250,Z303,Z303⟩,⟨(R Z986 u81 81),Z3822,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1589,Z2390⟩,⟨⟨Z472,Z3370,Z472,Z472⟩,Z1161,Z1834,(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z113,Z2804,Z113,Z113⟩,⟨(R u109 Z660 109),Z3560,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u25 Z1355 25),Z2027⟩,⟨⟨(R u65 Z225 65),(R (R Z3049 u107 107) u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z822,Z3706,Z822,Z822⟩,(R u89 Z1491 89),Z2247⟩,⟨⟨Z329,(R u64 Z3272 64),Z329,Z329⟩,⟨(R Z1014 u24 24),Z3852,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u94 Z1643 94),(R u109 Z2422 109)⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3427,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,Z1190,Z1874,Z2636⟩⟩,⟨⟨⟨Z149,Z2828,Z149,Z149⟩,⟨(R u94 Z713 94),Z3608,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1401,Z2070⟩,⟨⟨Z259,(R Z3101 u128 128),Z259,Z259⟩,⟨Z903,Z3756,Z903,Z903⟩,(R u94 Z1546 94),(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z349,(R u64 Z3288 64),Z349,Z349⟩,⟨Z1052,Z3875,Z1052,Z1052⟩,Z1750,(R Z2482 u128 128)⟩,⟨⟨Z546,Z3452,Z546,Z546⟩,Z1237,Z1930,(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2742,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z591 u16 16),Z3506,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1273 89),(R Z1974 u118 118)⟩,⟨⟨Z179,Z2946,Z179,Z179⟩,⟨Z758,Z3652,Z758,Z758⟩,Z1428,Z2143⟩,⟨⟨Z290,Z3175,Z290,Z290⟩,⟨Z955,Z3786,Z955,Z955⟩,Z1573,(R u109 Z2363 109)⟩,⟨⟨Z397,Z3335,Z397,Z397⟩,⟨(R Z1118 u24 24),Z3908,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1797,(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z620,Z3533,Z620,Z620⟩,(R u94 (R u89 Z1321 89) 94),Z2003⟩,⟨⟨(R u1 Z195 1),Z3018,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z810,Z3679,Z810,Z810⟩,(R u25 Z1458 25),Z2233⟩,⟨⟨Z307,(R Z3258 u128 128),Z307,Z307⟩,⟨Z992,Z3827,Z992,Z992⟩,Z1596,Z2400⟩,⟨⟨Z476,Z3395,Z476,Z476⟩,Z1166,(R Z1841 u40 40),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2808,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z678,Z3569,Z678,Z678⟩,(R u89 Z1370 89),Z2058⟩,⟨⟨(R u65 Z232 65),Z3067,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z827,Z3716,Z827,Z827⟩,(R u94 Z1534 94),Z2269⟩,⟨⟨Z333,(R u64 Z3276 64),Z333,Z333⟩,⟨Z1036,Z3857,Z1036,Z1036⟩,(R Z1657 u128 128),Z2435⟩,⟨⟨Z519,Z3433,Z519,Z519⟩,Z1198,(R (R Z1896 u33 33) u45 45),Z2640⟩⟩,⟨⟨⟨Z153,Z2832,Z153,Z153⟩,⟨Z724,Z3613,Z724,Z724⟩,Z1405,Z2074⟩,⟨⟨Z263,Z3105,Z263,Z263⟩,⟨Z921,Z3760,Z921,Z921⟩,Z1553,Z2329⟩,⟨⟨Z353,Z3318,Z353,Z353⟩,⟨(R Z1067 u17 17),Z3881,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R Z1760 u97 97) u106 106),(R Z2486 u128 128)⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3458,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,Z1241,Z1941,(R u49 Z2692 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z598,Z3514,Z598,Z598⟩,(R u25 Z1290 25),Z1988⟩,⟨⟨Z183,(R Z2969 u57 57),Z183,Z183⟩,⟨Z771,Z3658,Z771,Z771⟩,Z1432,(R u41 Z2181 41)⟩,⟨⟨Z294,(R u94 Z3203 94),Z294,Z294⟩,⟨Z967,Z3795,Z967,Z967⟩,Z1581,Z2370⟩,⟨⟨Z401,Z3339,Z401,Z401⟩,⟨(R u94 Z1123 94),Z3914,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z1818,Z2548⟩⟩,⟨⟨⟨Z88,Z2793,Z88,Z88⟩,⟨(R Z639 u9 9),Z3539,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1341,Z2013⟩,⟨⟨(R u1 Z205 1),(R Z3022 u57 57),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z814,Z3684,Z814,Z814⟩,(R u94 (R u89 Z1474 89) 94),Z2237⟩,⟨⟨Z314,(R Z3262 u128 128),Z314,Z314⟩,⟨Z999,Z3831,Z999,Z999⟩,Z1601,(R Z2405 u45 45)⟩,⟨⟨(R Z480 u9 9),Z3413,(R Z480 u9 9),(R Z480 u9 9)⟩,(R Z1172 u24 24),Z1855,(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z693 u16 16),Z3578,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u89 Z1380 89),Z2062⟩,⟨⟨Z247,(R u64 Z3071 64),Z247,Z247⟩,⟨Z894,Z3732,Z894,Z894⟩,(R u94 Z1538 94),(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z340,(R u64 Z3280 64),Z340,Z340⟩,⟨(R Z1040 u116 116),Z3866,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1725,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z529,Z3439,Z529,Z529⟩,Z1229,(R u109 Z1905 109),Z2644⟩⟩,⟨⟨⟨Z157,Z2839,Z157,Z157⟩,⟨Z738,Z3617,Z738,Z738⟩,Z1409,Z2079⟩,⟨⟨Z267,(R (R Z3130 u45 45) u57 57),Z267,Z267⟩,⟨Z928,Z3764,Z928,Z928⟩,Z1558,Z2343⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3322,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1072,Z3890,Z1072,Z1072⟩,Z1770,(R u49 Z2495 49)⟩,⟨⟨Z569,Z3464,Z569,Z569⟩,Z1245,(R Z1945 u40 40),(R u49 Z2699 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u113 Z2724 113),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z580,Z3491,Z580,Z580⟩,Z1251,Z1954⟩,⟨⟨Z172,(R (R Z2863 u24 24) u40 40),Z172,Z172⟩,⟨(R Z745 u16 16),Z3637,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1414,(R u41 Z2120 41)⟩,⟨⟨Z282,(R u109 Z3139 109),Z282,Z282⟩,⟨Z936,Z3773,Z936,Z936⟩,Z1563,Z2348⟩,⟨⟨Z385,Z3327,Z385,Z385⟩,⟨(R Z1094 u81 81),Z3897,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1775,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2751,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z612,Z3522,Z612,Z612⟩,(R Z1314 u30 30),Z1994⟩,⟨⟨Z188,Z2987,Z188,Z188⟩,⟨Z776,Z3668,Z776,Z776⟩,Z1437,Z2195⟩,⟨⟨Z299,(R u64 Z3221 64),Z299,Z299⟩,⟨Z972,Z3810,Z972,Z972⟩,Z1586,Z2387⟩,⟨⟨Z459,Z3347,Z459,Z459⟩,(R Z1144 u118 118),Z1827,Z2575⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2801,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z647,Z3555,Z647,Z647⟩,(R u25 Z1352 25),Z2022⟩,⟨⟨(R u1 Z213 1),Z3034,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z819,Z3701,Z819,Z819⟩,(R u89 Z1485 89),Z2242⟩,⟨⟨Z319,(R u64 Z3269 64),Z319,Z319⟩,⟨(R Z1010 u24 24),Z3847,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u94 Z1634 94),Z2416⟩,⟨⟨Z497,Z3422,Z497,Z497⟩,Z1184,(R Z1869 u116 116),Z2633⟩⟩,⟨⟨⟨Z146,Z2822,Z146,Z146⟩,⟨(R u94 Z705 94),Z3589,(R u94 Z705 94),(R u94 Z705 94)⟩,Z1394,Z2067⟩,⟨⟨Z256,Z3094,Z256,Z256⟩,⟨Z899,Z3752,Z899,Z899⟩,(R u94 Z1543 94),(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨Z346,(R u64 Z3285 64),Z346,Z346⟩,⟨Z1046,Z3871,Z1046,Z1046⟩,Z1731,Z2474⟩,⟨⟨(R Z538 u9 9),Z3447,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1234,(R Z1920 u97 97),Z2650⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2736,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z587 u16 16),Z3500,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1261 25),(R Z1971 u118 118)⟩,⟨⟨Z176,(R (R Z2890 u118 118) u128 128),Z176,Z176⟩,⟨(R Z749 u16 16),Z3647,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1425,(R u41 Z2124 41)⟩,⟨⟨Z286,(R u109 Z3147 109),Z286,Z286⟩,⟨Z944,Z3780,Z944,Z944⟩,Z1570,(R u109 Z2357 109)⟩,⟨⟨Z389,Z3332,Z389,Z389⟩,⟨Z1105,Z3903,Z1105,Z1105⟩,(R Z1786 u33 33),(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2755,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z616,Z3528,Z616,Z616⟩,(R u89 Z1318 89),(R Z2000 u40 40)⟩,⟨⟨Z192,Z2999,Z192,Z192⟩,⟨Z807,Z3674,Z807,Z807⟩,Z1441,Z2230⟩,⟨⟨Z304,Z3254,Z304,Z304⟩,⟨(R Z988 u81 81),Z3823,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1593,Z2391⟩,⟨⟨Z473,Z3392,Z473,Z473⟩,Z1162,Z1838,(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2805,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z665 u73 73),Z3561,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1366,Z2028⟩,⟨⟨(R u65 Z226 65),(R (R Z3051 u107 107) u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z823,Z3708,Z823,Z823⟩,(R u94 Z1528 94),Z2266⟩,⟨⟨Z330,(R u64 Z3273 64),Z330,Z330⟩,⟨(R Z1015 u24 24),Z3854,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u94 Z1644 94),(R u109 Z2423 109)⟩,⟨⟨Z512,Z3428,Z512,Z512⟩,Z1192,Z1875,Z2637⟩⟩,⟨⟨⟨Z150,Z2829,Z150,Z150⟩,⟨(R u94 Z714 94),Z3609,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1402,Z2071⟩,⟨⟨Z260,(R Z3102 u116 116),Z260,Z260⟩,⟨(R Z907 u17 17),Z3757,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u94 Z1547 94),(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z350,(R u64 Z3289 64),Z350,Z350⟩,⟨Z1056,Z3877,Z1056,Z1056⟩,Z1751,Z2483⟩,⟨⟨Z555,Z3454,Z555,Z555⟩,Z1238,Z1932,(R u49 Z2686 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2743,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z594,Z3509,Z594,Z594⟩,(R u89 Z1277 89),(R Z1975 u118 118)⟩,⟨⟨Z180,Z2966,Z180,Z180⟩,⟨Z767,Z3653,Z767,Z767⟩,Z1429,(R u41 Z2171 41)⟩,⟨⟨Z291,(R Z3183 u30 30),Z291,Z291⟩,⟨Z956,Z3787,Z956,Z956⟩,Z1575,(R u109 Z2364 109)⟩,⟨⟨Z398,Z3336,Z398,Z398⟩,⟨(R (R Z1119 u24 24) u30 30),Z3909,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,Z1798,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2790,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z621,Z3534,Z621,Z621⟩,(R u89 Z1322 89),Z2006⟩,⟨⟨(R u1 Z199 1),Z3019,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z811,Z3680,Z811,Z811⟩,(R u25 Z1459 25),Z2234⟩,⟨⟨Z308,(R Z3259 u128 128),Z308,Z308⟩,⟨Z993,Z3828,Z993,Z993⟩,Z1597,Z2401⟩,⟨⟨Z477,Z3397,Z477,Z477⟩,(R Z1169 u24 24),(R Z1843 u40 40),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z680,Z3572,Z680,Z680⟩,(R u89 Z1371 89),Z2059⟩,⟨⟨(R u65 Z233 65),Z3068,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z828,Z3718,Z828,Z828⟩,(R u94 Z1535 94),(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z334,(R u64 Z3277 64),Z334,Z334⟩,⟨(R Z1037 u116 116),Z3860,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1712,(R u64 Z2438 64)⟩,⟨⟨Z520,Z3434,Z520,Z520⟩,Z1199,(R (R Z1897 u33 33) u45 45),Z2641⟩⟩,⟨⟨⟨Z154,Z2833,Z154,Z154⟩,⟨Z735,Z3614,Z735,Z735⟩,Z1406,Z2075⟩,⟨⟨Z264,Z3120,Z264,Z264⟩,⟨Z922,Z3761,Z922,Z922⟩,Z1555,Z2340⟩,⟨⟨Z354,Z3319,Z354,Z354⟩,⟨(R Z1068 u17 17),Z3887,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R Z1762 u97 97) u106 106),(R Z2487 u128 128)⟩,⟨⟨Z565,Z3460,Z565,Z565⟩,Z1242,Z1942,(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2747,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z599,Z3515,Z599,Z599⟩,(R u25 Z1291 25),Z1989⟩,⟨⟨Z184,(R Z2970 u57 57),Z184,Z184⟩,⟨Z772,Z3660,Z772,Z772⟩,Z1433,(R u41 Z2182 41)⟩,⟨⟨Z295,(R (R Z3205 u118 118) u128 128),Z295,Z295⟩,⟨Z968,Z3797,Z968,Z968⟩,Z1582,Z2371⟩,⟨⟨Z402,Z3340,Z402,Z402⟩,⟨(R u94 Z1126 94),Z3915,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1820,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z640 u9 9) u45 45),Z3540,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,(R u25 Z1342 25),Z2015⟩,⟨⟨(R u1 Z206 1),(R Z3023 u57 57),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z815,Z3686,Z815,Z815⟩,(R u94 (R u89 Z1478 89) 94),Z2238⟩,⟨⟨Z315,(R u64 Z3265 64),Z315,Z315⟩,⟨Z1003,Z3832,Z1003,Z1003⟩,Z1605,(R Z2408 u45 45)⟩,⟨⟨(R Z481 u9 9),Z3415,(R Z481 u9 9),(R Z481 u9 9)⟩,(R Z1173 u24 24),Z1862,(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2818,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z3581,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u89 Z1381 89),Z2063⟩,⟨⟨Z249,Z3076,Z249,Z249⟩,⟨Z895,Z3745,Z895,Z895⟩,(R u94 Z1539 94),(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z341,(R u64 Z3281 64),Z341,Z341⟩,⟨(R Z1041 u116 116),Z3867,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1726,Z2462⟩,⟨⟨Z530,Z3441,Z530,Z530⟩,Z1230,(R u109 Z1906 109),Z2645⟩⟩,⟨⟨⟨Z158,Z2840,Z158,Z158⟩,⟨Z739,Z3618,Z739,Z739⟩,Z1410,Z2081⟩,⟨⟨Z275,(R (R Z3131 u45 45) u57 57),Z275,Z275⟩,⟨Z929,Z3765,Z929,Z929⟩,Z1559,Z2344⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3323,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1076,Z3891,Z1076,Z1076⟩,Z1771,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z573,Z3465,Z573,Z573⟩,Z1246,(R Z1946 u40 40),(R u49 Z2700 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700083 ok700083)
