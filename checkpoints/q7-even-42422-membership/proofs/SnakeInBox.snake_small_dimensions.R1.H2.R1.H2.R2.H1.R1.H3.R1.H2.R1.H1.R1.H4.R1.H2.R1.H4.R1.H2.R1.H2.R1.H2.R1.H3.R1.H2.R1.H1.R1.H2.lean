import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s674941 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304359002337) (lf 90117) (lf 90117)) (lf 999903581552459926) (lf 139100905971885) (lf 53332690001999)) (node (node (lf 5033287691) (lf 3440925) (lf 5033287691) (lf 5033287691)) (lf 32438747488267) (lf 125908377247941) (lf 16040911047)) (node (node (lf 96217938927759) (lf 3293521) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526737) (lf 794703) (lf 140203773485263)) (node (node (lf 84628054252200188107194376) (lf 3187075) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339638497305) (lf 6510288921) (lf 68727732002907))) (node (node (node (lf 11074183301) (lf 9482770506747171700928) (lf 11074183301) (lf 11074183301)) (lf 53330676293661) (lf 69823350956063) (lf 140202833862871)) (node (node (lf 15944059559941) (lf 3408169) (lf 15944059559941) (lf 15944059559941)) (lf 90673421238059478307651596) (lf 5973270537) (lf 7315742763)) (node (node (lf 97316511015053) (lf 3375457) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607889) (lf 1794263) (lf 68727597867093)) (node (node (lf 50029859676187) (lf 3408255) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280857) (lf 8255135771) (lf 114852675792889672121417788))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (lf 125905692598437) (lf 105015911243935) (lf 1153045214564942040)) (node (node (lf 95117487743109) (lf 3195187) (lf 95117487743109) (lf 95117487743109)) (lf 91277957943850287122169894) (lf 1679437) (lf 59930564993069)) (node (node (lf 10182981059645284720644) (lf 3424615) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 12685090997) (lf 16443416725) (lf 69827109511255)) (node (node (lf 51129237069837) (lf 2031736) (lf 51129237069837) (lf 51129237069837)) (lf 16845873339) (lf 51133398229021) (lf 115457138711704186097745982))) (node (node (node (lf 92918464454791) (lf 3293461) (lf 92918464454791) (lf 92918464454791)) (lf 10920724719606218145828) (lf 96718788228420168508112928) (lf 1876165)) (node (node (lf 25840603766799) (lf 3506497) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622125) (lf 100949364644899552838074382) (lf 69826438324271)) (node (node (lf 30238650327047) (lf 3195253) (lf 30238650327047) (lf 30238650327047)) (lf 12416639143) (lf 16577650887) (lf 13872528070710259515480)) (node (lf 52228882915351) (lf 68723570810925) (lf 123709890928845) (lf 70927023808609)))) (node (node (node (node (lf 1138823) (lf 141304358904001) (lf 1138823) (lf 1138823)) (lf 18144022470673) (lf 9298023808194401697964) (lf 53332689936415)) (node (node (lf 13624254603) (lf 3440927) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 125358554259588) (lf 16711999657)) (node (node (lf 113810124955787) (lf 3277139) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849705) (lf 794701) (lf 140203773255855)) (node (node (lf 119307280507017) (lf 3277179) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023593) (lf 123709622509721) (lf 13946297033705294348346))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 34638307647519) (lf 140202833862815)) (node (node (lf 42334217674757) (lf 3309867) (lf 42334217674757) (lf 42334217674757)) (lf 846773498580123812) (lf 1663051) (lf 109412288176133265261412394)) (node (node (lf 792713258540826760) (lf 3514795) (lf 792713258540826760) (lf 792713258540826760)) (lf 483383) (lf 7852499029) (lf 68727329300533)) (node (node (lf 50031738740763) (lf 1179664) (lf 50031738740763) (lf 50031738740763)) (lf 7084382990303170461848) (lf 16846135515) (lf 1153060609606975676))) (node (node (node (lf 1140924423) (lf 3383707) (lf 1140924423) (lf 1140924423)) (lf 1368103) (lf 7084410014100092207262) (lf 140752589652184)) (node (node (lf 112711552868493) (lf 3326259) (lf 112711552868493) (lf 112711552868493)) (lf 105015240155279) (lf 51132458688525) (lf 68727060930605)) (node (node (lf 117108525703317) (lf 3457387) (lf 117108525703317) (lf 117108525703317)) (lf 12685058213) (lf 6376054855) (lf 69826975162423)) (node (lf 85837127663780156267462668) (lf 12550758555) (lf 68725987057693) (lf 9445881521099734106334))) (node (node (node (lf 92919001325701) (lf 3293463) (lf 92919001325701) (lf 92919001325701)) (lf 11342766245) (lf 141300197695665) (lf 15369543845)) (node (node (lf 43432789794827) (lf 3260741) (lf 43432789794827) (lf 43432789794827)) (lf 62125695688745) (lf 122609439694991) (lf 61029808201775)) (node (node (lf 87421443301511) (lf 3211639) (lf 87421443301511) (lf 87421443301511)) (lf 12819292311) (lf 1777753) (lf 13872528070710259286072)) (node (lf 86441664369572614550798358) (lf 106115557187741) (lf 123709890863261) (lf 70927023611969)))) (node (node (node (node (lf 2483200005) (lf 141304224751809) (lf 2483200005) (lf 2483200005)) (lf 35736342749209) (lf 9298023808193998979228) (lf 69825364418639)) (node (node (lf 11476885643) (lf 3195173) (lf 11476885643) (lf 11476885643)) (lf 129204361715851) (lf 6912925767) (lf 16712081577)) (node (node (lf 113811198697607) (lf 3424599) (lf 113811198697607) (lf 113811198697607)) (lf 97318390276241) (lf 925793) (lf 13577380161132323242032)) (node (node (lf 972861642219094152) (lf 3391869) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115288719513) (lf 1117015867454570708) (lf 140204713140411))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (lf 29139809902597) (lf 106115691405487) (lf 140202699514015)) (node (node (lf 81000834017453136196747268) (lf 3457325) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 846773498580074636) (lf 12175328519691929477130) (lf 16846250187)) (node (node (lf 1220629) (lf 3228003) (lf 1220629) (lf 1220629)) (lf 1532087) (lf 14564368581) (lf 139104933028053)) (node (node (lf 120407194837147) (lf 1376296) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405299277976) (lf 14967070875) (lf 2089087))) (node (node (node (lf 1140924421) (lf 3293453) (lf 1140924421) (lf 1140924421)) (lf 30239321546759) (lf 9371810785588483047582) (lf 1925351)) (node (node (lf 6346382602072256233604) (lf 3359035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 131403384971407) (lf 112713566560397) (lf 68726792233005)) (node (node (lf 117108525670533) (lf 3309935) (lf 117108525670533) (lf 117108525670533)) (lf 9002857885867424645268) (lf 7986667543) (lf 140204444672231)) (node (lf 846763051944411276) (lf 33539064438813) (lf 68725718491165) (lf 9445881518900173848766))) (node (node (node (lf 756688309476966532) (lf 3424537) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879653513) (lf 1153027620096901296) (lf 7986798631)) (node (node (lf 43433863536647) (lf 3293511) (lf 43433863536647) (lf 43433863536647)) (lf 26941055115281) (lf 1071978770998051014) (lf 132507192090831)) (node (node (lf 118208171532423) (lf 3375481) (lf 118208171532423) (lf 118208171532423)) (lf 1515577) (lf 5973401625) (lf 136905775325369)) (node (lf 105014032031887) (lf 139100906021021) (lf 139103053717661) (lf 70926889525313)))) (node (node (node (node (lf 11074084997) (lf 141303956250849) (lf 11074084997) (lf 11074084997)) (lf 18143888220177) (lf 35738356211743) (lf 123710025195727)) (node (node (lf 15944059559947) (lf 3211559) (lf 15944059559947) (lf 15944059559947)) (lf 59926403964965) (lf 118211393151111) (lf 136355549855912)) (node (node (lf 7600842271574514024582) (lf 3178845) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 132503030833297) (lf 745559) (lf 17248952497)) (node (node (lf 972878684850651272) (lf 3506557) (lf 972878684850651272) (lf 972878684850651272)) (lf 106115288703145) (lf 8255152219) (lf 1144052309766652090))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (lf 10773348927599102173188) (lf 106115691372703) (lf 106390194929471084095537184)) (node (node (lf 95118293049483) (lf 3440943) (lf 95118293049483) (lf 95118293049483)) (lf 61026049810447) (lf 129206375243915) (lf 68727060930667)) (node (node (lf 46730922074117) (lf 3391845) (lf 46730922074117) (lf 46730922074117)) (lf 3557072917) (lf 16443482325) (lf 1117027413064843444)) (node (node (lf 981871590655615114) (lf 1671244) (lf 981871590655615114) (lf 981871590655615114)) (lf 94905178124558541550600218) (lf 1810525) (lf 69827243728991))) (node (node (node (lf 1677860873) (lf 3457297) (lf 1677860873) (lf 1677860873)) (lf 1035927981128999046) (lf 96718788228421268288241712) (lf 7315693605)) (node (node (lf 17043571204107) (lf 3375425) (lf 17043571204107) (lf 17043571204107)) (lf 8781505959783715651726) (lf 112713499443340) (lf 69826572574823)) (node (node (lf 30238650343447) (lf 3457393) (lf 30238650343447) (lf 30238650343447)) (lf 7986405415) (lf 16577667287) (lf 140204310323415)) (node (lf 8117414155484147122316) (lf 35738221912093) (lf 123709890977949) (lf 70927023841393))) (node (node (node (lf 1006739467) (lf 3244315) (lf 1006739467) (lf 1006739467)) (lf 32438747504683) (lf 5167947781) (lf 2023655)) (node (node (lf 113809185431691) (lf 3244363) (lf 113809185431691) (lf 113809185431691)) (lf 35737416572945) (lf 1071978770998018190) (lf 132507192058031)) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 8120901717) (lf 2056315)) (node (lf 122608365592727) (lf 106115557073053) (lf 1826911) (lf 70926620958785))))) (node (node (node (node (node (lf 141837671120900) (lf 141304358969585) (lf 141837671120900) (lf 141837671120900)) (lf 999903581552459918) (lf 139100905971869) (lf 69825498701911)) (node (node (lf 9597722763) (lf 3473693) (lf 9597722763) (lf 9597722763)) (lf 58827831894059) (lf 117111747289221) (lf 15503777959)) (node (node (lf 113810124972175) (lf 3162451) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849709) (lf 925775) (lf 131407411798191)) (node (node (lf 101715094462613) (lf 3195259) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119913) (lf 66526963769369) (lf 68727731871803))) (node (node (node (lf 13221666949) (lf 9482770506747171569856) (lf 13221666949) (lf 13221666949)) (lf 35736342700049) (lf 34638576082975) (lf 123710025162911)) (node (node (lf 24740957921293) (lf 3424553) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238059478307602444) (lf 565257) (lf 8255299691)) (node (node (lf 97316511015049) (lf 3408225) (lf 97316511015049) (lf 97316511015049)) (lf 7084346957107568115856) (lf 14631485652) (lf 68727597867061)) (node (node (lf 50029725442059) (lf 3441023) (lf 50029725442059) (lf 50029725442059)) (lf 106115288604825) (lf 104576584825608357357895706) (lf 114852675792886373586534460))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (lf 99517413499013) (lf 140200551866527) (lf 123709958095064)) (node (node (lf 112709673787525) (lf 3227955) (lf 112709673787525) (lf 112709673787525)) (lf 91277957943850287122169870) (lf 5167996997) (lf 68727060930661)) (node (node (lf 10182981059645553156100) (lf 3506535) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 12416622757) (lf 9003002018649834291348) (lf 69827109511223)) (node (node (lf 85835946946058649289785356) (lf 2064508) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12819325099) (lf 68725718605853) (lf 115457138711701987074490430))) (node (node (node (lf 92919001325703) (lf 3162391) (lf 92919001325703) (lf 92919001325703)) (lf 10920688686960707141640) (lf 106115691421881) (lf 1876133)) (node (node (lf 43432789811215) (lf 3522881) (lf 43432789811215) (lf 43432789811215)) (lf 26941189365777) (lf 122609439695047) (lf 61030076637231)) (node (node (lf 47830836371463) (lf 3277173) (lf 47830836371463) (lf 47830836371463)) (lf 12416639127) (lf 14430036119) (lf 13872528070710259515448)) (node (lf 52228882915343) (lf 68723570810909) (lf 139103322218709) (lf 70927023808577)))) (node (node (node (node (lf 9262121092) (lf 141304358772929) (lf 9262121092) (lf 9262121092)) (lf 35736342749213) (lf 9298023808194401697948) (lf 69825498701855)) (node (node (lf 10403045515) (lf 3490079) (lf 10403045515) (lf 10403045515)) (lf 96218878664843) (lf 1630279) (lf 16712081637)) (node (node (lf 113811198697611) (lf 3293523) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783057) (lf 925773) (lf 9372026984762366017710)) (node (node (lf 119309428007063) (lf 3309947) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023577) (lf 136904298930389) (lf 13946306040904549089338))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (lf 29140078370853) (lf 69823216672815) (lf 122610245034143)) (node (node (lf 42334217805837) (lf 3326251) (lf 42334217805837) (lf 42334217805837)) (lf 792728653582860428) (lf 58829174317131) (lf 16846282987)) (node (node (lf 96766755192972) (lf 3539297) (lf 96766755192972) (lf 96766755192972)) (lf 168229171806260) (lf 7852433477) (lf 13724918087123332661300)) (node (node (lf 10404369013426366930954) (lf 1245208) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 9150449853405433594024) (lf 14832853147) (lf 9445872513900345000124))) (node (node (node (lf 22541666164743) (lf 3457287) (lf 22541666164743) (lf 22541666164743)) (lf 30239724216359) (lf 9371810785588751548590) (lf 194620672491620)) (node (node (lf 112710479093893) (lf 3522869) (lf 112710479093893) (lf 112710479093893)) (lf 131404458762415) (lf 59928551710733) (lf 68726792429645)) (node (node (lf 99516071190661) (lf 3211631) (lf 99516071190661) (lf 99516071190661)) (lf 12685058197) (lf 7986733143) (lf 65427854778423)) (node (lf 85837127663781805736230924) (lf 16845856939) (lf 68725718556749) (lf 9445881521099734106302))) (node (node (node (lf 92919001391241) (lf 3326231) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 1153027620231151800) (lf 1892455)) (node (node (lf 43433863536651) (lf 3293509) (lf 43433863536651) (lf 43433863536651)) (lf 35737416622097) (lf 131405532717199) (lf 69826438094895)) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (lf 16577454263) (lf 6510288983) (lf 13872528070710125068344)) (node (lf 86441664369572614550798350) (lf 139101174472891) (lf 139103322218653) (lf 70926889590897)))) (node (node (node (node (lf 78582687194285503361908741) (lf 141304224686305) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 53328528793625) (lf 1564735) (lf 69825364418591)) (node (node (lf 13624369291) (lf 3260709) (lf 13624369291) (lf 13624369291)) (lf 1053944578930204810) (lf 5839052807) (lf 136355549855972)) (node (node (lf 113811198828687) (lf 3490135) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833321) (lf 794641) (lf 17248952559)) (node (node (lf 972878684850667668) (lf 3416479) (lf 972878684850667668) (lf 972878684850667668)) (lf 136902151184567) (lf 1117012018962530456) (lf 139105067163835))) (node (node (node (lf 79187223900077411688054791) (lf 3293443) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 55528894308389) (lf 106115691405471) (lf 9371954918371161194654)) (node (node (lf 86321394720907) (lf 3522861) (lf 86321394720907) (lf 86321394720907)) (lf 1433647) (lf 120410416455883) (lf 16846250155)) (node (node (lf 15944596496389) (lf 3260771) (lf 15944596496389) (lf 15944596496389)) (lf 12483739828) (lf 16443449557) (lf 139104933028021)) (node (node (lf 120409073885339) (lf 1409068) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 16846119115) (lf 70927023726687))) (node (node (node (lf 1677795333) (lf 3375377) (lf 1677795333) (lf 1677795333)) (lf 10847144912192706764806) (lf 9371806279240076607646) (lf 15705358564)) (node (node (lf 7526974222789667537028) (lf 3391803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 7010555477762724118670) (lf 121509793849485) (lf 1957999)) (node (node (lf 954862087519248516) (lf 3375473) (lf 954862087519248516) (lf 954862087519248516)) (lf 1499191) (lf 103367511432038939215052822) (lf 140204444672215)) (node (lf 990878240020267148) (lf 68723570860077) (lf 105181121531399715726983244) (lf 9408965512754617893054))) (node (node (node (lf 756688309946753158) (lf 3473689) (lf 756688309946753158) (lf 756688309946753158)) (lf 12416524425) (lf 1613893) (lf 6912794663)) (node (node (lf 43433863667727) (lf 3375433) (lf 43433863667727) (lf 43433863667727)) (lf 62125695672361) (lf 999912930287337614) (lf 132507192090799)) (node (node (lf 118209782210711) (lf 3408249) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558553) (lf 66526426882073) (lf 16712114361)) (node (lf 122606218076303) (lf 106115557138605) (lf 139103053652125) (lf 70926889394241)))) (node (node (node (node (lf 13221568645) (lf 141303956250817) (lf 13221568645) (lf 13221568645)) (lf 35736342732825) (lf 69823350956087) (lf 140202833862875)) (node (node (lf 24740152582155) (lf 3260711) (lf 24740152582155) (lf 24740152582155)) (lf 59926403915789) (lf 127007486173319) (lf 136355549839528)) (node (node (lf 1187857) (lf 3244383) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 185823505596500) (lf 140753663541424)) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 6376087627) (lf 2072701))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 10773348927599370608644) (lf 140200686117047) (lf 141302345490653)) (node (node (lf 112710479093899) (lf 3506479) (lf 112710479093899) (lf 112710479093899)) (lf 34637770711055) (lf 129206509461643) (lf 62129722712109)) (node (node (lf 29139004465157) (lf 3424613) (lf 29139004465157) (lf 29139004465157)) (lf 7852171301) (lf 14832803989) (lf 1135041811574325428)) (node (node (lf 981886983818403978) (lf 1687630) (lf 981886983818403978) (lf 981886983818403978)) (lf 12819341499) (lf 68725987057755) (lf 69827243663455))) (node (node (node (lf 2751602697) (lf 3178773) (lf 2751602697) (lf 2751602697)) (lf 1384489) (lf 96718788228421268288241696) (lf 7852564517)) (node (node (lf 25839664226315) (lf 3408193) (lf 25839664226315) (lf 25839664226315)) (lf 8781505959783715618958) (lf 120960038027404) (lf 62129856897071)) (node (node (lf 47830836387863) (lf 3482023) (lf 47830836387863) (lf 47830836387863)) (lf 7986405399) (lf 14564384919) (lf 1117028512710705334)) (node (lf 990895282651824268) (lf 68723839311917) (lf 139103053766861) (lf 70927023841377))) (node (node (node (lf 1812045835) (lf 3326235) (lf 1812045835) (lf 1812045835)) (lf 25841543503883) (lf 5704818693) (lf 1892551)) (node (node (lf 87420906365063) (lf 3260747) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446953) (lf 647245) (lf 140203907735759)) (node (node (lf 13745439023113) (lf 3506553) (lf 13745439023113) (lf 13745439023113)) (lf 66524279136281) (lf 5973385241) (lf 69827377979499)) (node (lf 122608365592719) (lf 139101174472877) (lf 53332690034767) (lf 70926084087873))))) (node (node (node (node (node (lf 1106053) (lf 141304358969569) (lf 1106053) (lf 1106053)) (lf 999903581552427150) (lf 139100905906333) (lf 53332690001951)) (node (node (lf 10403029131) (lf 3490077) (lf 10403029131) (lf 10403029131)) (lf 10994736881380184383498) (lf 125907840311429) (lf 16712081639)) (node (node (lf 113811198713999) (lf 3195219) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783081) (lf 647185) (lf 140203773452495)) (node (node (lf 119307280507029) (lf 3219847) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119897) (lf 8120901657) (lf 69827243630683))) (node (node (node (lf 13221798021) (lf 3162371) (lf 13221798021) (lf 13221798021)) (lf 53330676293657) (lf 69823216705583) (lf 140202833862863)) (node (node (lf 42333143965709) (lf 3457321) (lf 42333143965709) (lf 42333143965709)) (lf 103915460059277) (lf 729097) (lf 7449960491)) (node (node (lf 97316510998665) (lf 3440993) (lf 97316510998665) (lf 97316510998665)) (lf 8855301943827497320616) (lf 1744981) (lf 66528305913909)) (node (node (lf 32437673615371) (lf 3506559) (lf 32437673615371) (lf 32437673615371)) (lf 136902151184553) (lf 14967087323) (lf 139105067245789))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682362613892) (lf 105015642808479) (lf 140752589668572)) (node (node (lf 95118293082253) (lf 3277107) (lf 95118293082253) (lf 95118293082253)) (lf 91277957943850287122137102) (lf 6241755211) (lf 62129722662957)) (node (node (lf 86321931657349) (lf 3539303) (lf 86321931657349) (lf 86321931657349)) (lf 12416622741) (lf 1761367) (lf 66528440279095)) (node (node (lf 85837127663781805736280084) (lf 2080894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819325083) (lf 68725987057749) (lf 141304358887615))) (node (node (node (lf 84122371432581) (lf 3211543) (lf 84122371432581) (lf 84122371432581)) (lf 10920724719606218145800) (lf 141300197744817) (lf 16443547845)) (node (node (lf 43433863553039) (lf 3547567) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622121) (lf 113813078204559) (lf 69826438291535)) (node (node (lf 10256777044238889312262) (lf 3309941) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 16577405111) (lf 16577650839) (lf 113643749955258445950812216)) (node (lf 52228882882575) (lf 68723570745373) (lf 123709890928797) (lf 70927023743073)))) (node (node (node (node (lf 1089541) (lf 141304224751857) (lf 1089541) (lf 1089541)) (lf 53328528793629) (lf 9298023808194401632412) (lf 69825364451407)) (node (node (lf 11476787339) (lf 3522847) (lf 11476787339) (lf 11476787339)) (lf 129204361732267) (lf 5839118407) (lf 16175112361)) (node (node (lf 96217938911367) (lf 3342675) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607919) (lf 630801) (lf 9372022478413690945710)) (node (node (lf 119309428007061) (lf 3342715) (lf 119309428007061) (lf 119309428007061)) (lf 66524279021593) (lf 123709622493337) (lf 140204713140459))) (node (node (node (lf 2617368583) (lf 3227907) (lf 2617368583) (lf 2617368583)) (lf 24741763391493) (lf 69823216672799) (lf 140202699579599)) (node (node (lf 81000833945388945089052676) (lf 3391789) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 846773498580123788) (lf 12175256455500821782538) (lf 16040943819)) (node (node (lf 96766755192968) (lf 3162467) (lf 96766755192968) (lf 96766755192968)) (lf 1499317) (lf 7852433429) (lf 13724936101521842143284)) (node (node (lf 10404369013426501148682) (lf 1277980) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 9150418326558640242840) (lf 14967070923) (lf 1153060609606779068))) (node (node (node (lf 1677795335) (lf 3178765) (lf 1677795335) (lf 1677795335)) (lf 25841275035655) (lf 9371810785588751548574) (lf 1892581)) (node (node (lf 112711552835717) (lf 3359031) (lf 112711552835717) (lf 112711552835717)) (lf 105015105904783) (lf 6241755149) (lf 68726792429613)) (node (node (lf 117108257235077) (lf 3260783) (lf 117108257235077) (lf 117108257235077)) (lf 16443220149) (lf 6376054807) (lf 13798705064517816729654)) (node (lf 103914386186381) (lf 16845856923) (lf 51132995575837) (lf 9445881521099733975230))) (node (node (node (lf 684626317392527492) (lf 3375385) (lf 684626317392527492) (lf 684626317392527492)) (lf 12416524453) (lf 1153027620231151792) (lf 7986864231)) (node (node (lf 25840603750407) (lf 3211591) (lf 25840603750407) (lf 25840603750407)) (lf 62126769446959) (lf 122609439662223) (lf 110621361578709332567834702)) (node (node (lf 118208171548823) (lf 3309943) (lf 118208171548823) (lf 118208171548823)) (lf 16577388695) (lf 66526963769431) (lf 136905775554777)) (node (lf 86441664369572614550765582) (lf 103916399599773) (lf 139103053717709) (lf 70926889590849)))) (node (node (node (node (lf 9463472261) (lf 141304224686273) (lf 9463472261) (lf 9463472261)) (lf 35736342749201) (lf 35738356244527) (lf 69825364353055)) (node (node (lf 13624500363) (lf 3309861) (lf 13624500363) (lf 13624500363)) (lf 1053944579064422538) (lf 12027736550504854511622) (lf 131956832239784)) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751766673) (lf 925713) (lf 16175194289)) (node (node (lf 7969822186296669536392) (lf 3441021) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 1117015867454554264) (lf 140204578791611))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (lf 55528088969221) (lf 140200686117051) (lf 9371950412022486253726)) (node (node (lf 95117487743115) (lf 3359023) (lf 95117487743115) (lf 95117487743115)) (lf 25841409253391) (lf 129206509478091) (lf 15772246187)) (node (node (lf 29139004497941) (lf 3309923) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 14564368533) (lf 134705544077493)) (node (node (lf 102815008776331) (lf 1425454) (lf 102815008776331) (lf 102815008776331)) (lf 3959775259) (lf 14698504347) (lf 70927023726655))) (node (node (node (lf 2751537157) (lf 3408145) (lf 2751537157) (lf 2751537157)) (lf 10847144912193109417990) (lf 1581121) (lf 1876069)) (node (node (lf 7527046286980775231620) (lf 3506491) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8781505959783715651750) (lf 120960038027460) (lf 69826572574827)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (lf 3825655847) (lf 14967054551) (lf 140204444672183)) (node (lf 990895282651873428) (lf 68723570860061) (lf 123709890977997) (lf 2105473))) (node (node (node (lf 756688309946753156) (lf 3490073) (lf 756688309946753156) (lf 756688309946753156)) (lf 6789194545579406164104) (lf 5704884293) (lf 13208400242012120989734)) (node (node (lf 87420906365067) (lf 3424585) (lf 87420906365067) (lf 87420906365067)) (lf 35737416605713) (lf 1071970524325265550) (lf 140203907735783)) (node (node (lf 963870386017198214) (lf 3424633) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524816023607) (lf 6510288981) (lf 16711884985)) (node (lf 105014031999119) (lf 106115557138589) (lf 9298167940976811344028) (lf 70926621089889)))) (node (node (node (node (lf 10000375941) (lf 141303956119745) (lf 10000375941) (lf 10000375941)) (lf 53328528777241) (lf 35738356146207) (lf 123710025195679)) (node (node (lf 24740957888523) (lf 3309863) (lf 24740957888523) (lf 24740957888523)) (lf 90671650296583557193433100) (lf 126458200121478) (lf 1925227)) (node (node (lf 82208726765350394861289480) (lf 3293535) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132504104607913) (lf 1761493) (lf 2007157)) (node (node (lf 17044376608779) (lf 3359103) (lf 17044376608779) (lf 17044376608779)) (lf 136902151184565) (lf 8255168603) (lf 114852675792889672658419772))) (node (node (node (lf 10134610055) (lf 3424517) (lf 10134610055) (lf 10134610055)) (lf 99517413531813) (lf 106115691307167) (lf 141302345490649)) (node (node (lf 112711552835723) (lf 3522863) (lf 112711552835723) (lf 112711552835723)) (lf 61026049777679) (lf 1053962173263995018) (lf 68726792478797)) (node (node (lf 46731190509573) (lf 3457381) (lf 46731190509573) (lf 46731190509573)) (lf 7852171285) (lf 16443416773) (lf 2023543)) (node (node (lf 981886983952621706) (lf 1835104) (lf 981886983952621706) (lf 981886983952621706)) (lf 12685107371) (lf 53332555816989) (lf 69826975227999))) (node (node (node (lf 2751668233) (lf 3195157) (lf 2751668233) (lf 2751668233)) (lf 22542605918217) (lf 96718788228421268288176160) (lf 13134604257418382180388)) (node (node (lf 17043571204103) (lf 3440961) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 120960037978252) (lf 69826572574799)) (node (node (lf 30238247673863) (lf 3539313) (lf 30238247673863) (lf 30238247673863)) (lf 93696104730989123407757334) (lf 14967038151) (lf 1144050110474928310)) (node (lf 1302559) (lf 68723839311901) (lf 121510733389981) (lf 70927023841345))) (node (node (node (lf 2885787659) (lf 3375389) (lf 2885787659) (lf 2885787659)) (lf 58827026571307) (lf 6778560517) (lf 1892519)) (node (node (lf 96216999387271) (lf 3342667) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446929) (lf 7583948877) (lf 140203907735727)) (node (node (lf 84628054252200188107210772) (lf 3539321) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953542185) (lf 66526426865689) (lf 69827377979483)) (node (lf 855771350710796430) (lf 139101174472861) (lf 69825498701915) (lf 141304359002361))))) (node (node (node (node (node (lf 1138821) (lf 141304358904033) (lf 1138821) (lf 1138821)) (lf 18144022470681) (lf 7084401006900703232156) (lf 69825498701903)) (node (node (lf 11476770955) (lf 3359007) (lf 11476770955) (lf 11476770955)) (lf 10994736881380318601226) (lf 125358017388676) (lf 16175128745)) (node (node (lf 96217938911371) (lf 3227987) (lf 96217938911371) (lf 96217938911371)) (lf 97318524493969) (lf 7583948817) (lf 131407143362735)) (node (node (lf 101715094462601) (lf 3244411) (lf 101715094462601) (lf 101715094462601)) (lf 35737953443865) (lf 136904298930391) (lf 69827243499579))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 53330676293649) (lf 69823216705567) (lf 123710025097375)) (node (node (lf 24740957888517) (lf 3522857) (lf 24740957888517) (lf 24740957888517)) (lf 6936768500368374268044) (lf 1477229060987322376) (lf 8255266859)) (node (node (lf 79724123619464) (lf 3490145) (lf 79724123619464) (lf 79724123619464)) (lf 450613) (lf 5973385237) (lf 68727329300565)) (node (node (lf 50029859659787) (lf 3539327) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184537) (lf 14832853195) (lf 1153060609606975708))) (node (node (node (lf 1122313) (lf 3358983) (lf 1122313) (lf 1122313)) (lf 1026919682631049348) (lf 140200551833759) (lf 140752589668568)) (node (node (lf 112710479126669) (lf 3309875) (lf 112710479126669) (lf 112710479126669)) (lf 97318524510351) (lf 7315497035) (lf 68727060930637)) (node (node (lf 99516339658901) (lf 3391851) (lf 99516339658901) (lf 99516339658901)) (lf 16443187381) (lf 6376071255) (lf 66528440148023)) (node (lf 85837127663781805736280076) (lf 16845889723) (lf 53332555767837) (lf 141304358756543))) (node (node (node (lf 92918464454789) (lf 3277079) (lf 92918464454789) (lf 92918464454789)) (lf 10920724719606218129416) (lf 141300197728433) (lf 16443547813)) (node (node (lf 25840603750411) (lf 3178821) (lf 25840603750411) (lf 25840603750411)) (lf 26941189333009) (lf 131406606491851) (lf 69826438291503)) (node (node (lf 10256777044239291965446) (lf 3342709) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12819292327) (lf 9076798002144061472918) (lf 13872496543863466033208)) (node (lf 86440483642843358226989070) (lf 106115557187757) (lf 139103322218701) (lf 70927023743041)))) (node (node (node (node (lf 2483134469) (lf 141304224751841) (lf 2483134469) (lf 2483134469)) (lf 18144022437905) (lf 9298010295745849426076) (lf 69825364451359)) (node (node (lf 13624270987) (lf 3178789) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 6912860231) (lf 16711983273)) (node (node (lf 113810124955783) (lf 3359063) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849681) (lf 7583932433) (lf 1974385)) (node (node (lf 828746454143238280) (lf 3375485) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288719529) (lf 136904298930329) (lf 140204713140443))) (node (node (node (lf 2617434119) (lf 3260675) (lf 2617434119) (lf 2617434119)) (lf 55528357437477) (lf 69823216607263) (lf 122609976598687)) (node (node (lf 81000834017446539126980612) (lf 3440941) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 846771849111306380) (lf 12175328513094859710474) (lf 16040943787)) (node (node (lf 96766755176584) (lf 3195235) (lf 96766755176584) (lf 96766755176584)) (lf 1532085) (lf 14832836821) (lf 139104933028069)) (node (node (lf 102815008792731) (lf 1294366) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405433495704) (lf 16846151899) (lf 1153060609204125884))) (node (node (node (lf 2751537159) (lf 3244301) (lf 2751537159) (lf 2751537159)) (lf 56628003282983) (lf 9371810785588751483038) (lf 1925349)) (node (node (lf 112711552966797) (lf 3424567) (lf 112711552966797) (lf 112711552966797)) (lf 131404458746027) (lf 121509793849541) (lf 59930162339885)) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (lf 16443154597) (lf 5839052823) (lf 13798732086115580952630)) (node (lf 103914386137229) (lf 1548349) (lf 68725718556701) (lf 9445881521099197104318))) (node (node (node (lf 756683911430455428) (lf 3408153) (lf 756683911430455428) (lf 756683911430455428)) (lf 11342749833) (lf 1153027620231119024) (lf 7449927719)) (node (node (lf 43432789794823) (lf 3260743) (lf 43432789794823) (lf 43432789794823)) (lf 35737416605737) (lf 131406606491791) (lf 140203907735787)) (node (node (lf 100615582834823) (lf 3342711) (lf 100615582834823) (lf 100615582834823)) (lf 9076653869361651826838) (lf 8120901719) (lf 17249018103)) (node (lf 87421577519247) (lf 139100906021037) (lf 121510330736797) (lf 70926889525345)))) (node (node (node (node (lf 10000343173) (lf 141304224555201) (lf 10000343173) (lf 10000343173)) (lf 53330676293663) (lf 35738356211759) (lf 105785658228184424664186958)) (node (node (lf 1155085) (lf 3326245) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 127008023109831) (lf 136354878750888)) (node (node (lf 7600842263877932630150) (lf 3391835) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132504104607917) (lf 12396716473472877428752) (lf 141303419363505)) (node (node (lf 972878684850667656) (lf 3473789) (lf 972878684850667656) (lf 972878684850667656)) (lf 136901614297241) (lf 1794139) (lf 1135045110511911098))) (node (node (node (lf 10134560903) (lf 3326211) (lf 10134560903) (lf 10134560903)) (lf 55528357404677) (lf 106115691372719) (lf 1843297)) (node (node (lf 112709673787531) (lf 3408175) (lf 112709673787531) (lf 112709673787531)) (lf 61026049810471) (lf 113813212455051) (lf 1126030764498567338)) (node (node (lf 46731190542357) (lf 3342691) (lf 46731190542357) (lf 46731190542357)) (lf 3825639461) (lf 14832804037) (lf 1135043461982748852)) (node (node (lf 120409073901723) (lf 1572928) (lf 120409073901723) (lf 120409073901723)) (lf 8254873627) (lf 16846119067) (lf 69827243729007))) (node (node (node (lf 22541666230281) (lf 3440913) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196615) (lf 96716463925156082222497824) (lf 7852630117)) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (lf 8781442908838841073806) (lf 990904631520952460) (lf 62129856929839)) (node (node (lf 17044108140551) (lf 3441009) (lf 17044108140551) (lf 17044108140551)) (lf 3691307031) (lf 14564384967) (lf 136905775308983)) (node (lf 990895282651873420) (lf 68723839311925) (lf 139103322218715) (lf 70927023841401))) (node (node (node (lf 1138699) (lf 3522841) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 6778626117) (lf 1958119)) (node (node (lf 96216999387275) (lf 3457353) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446957) (lf 1071978770998050958) (lf 132507192058063)) (node (node (lf 963870386419851398) (lf 3449251) (lf 963870386419851398) (lf 963870386419851398)) (lf 31339772715033) (lf 66526963769429) (lf 9445854497302812229816)) (node (lf 122606218043535) (lf 139101174472885) (lf 9298154428528259072156) (lf 70926621089857)))) (node (node (node (node (lf 13221601413) (lf 141303419248833) (lf 13221601413) (lf 13221601413)) (lf 35736342732817) (lf 69823350956079) (lf 123710025162959)) (node (node (lf 42334217674763) (lf 3326247) (lf 42334217674763) (lf 42334217674763)) (lf 90673421238059478307651620) (lf 581641) (lf 8255283307)) (node (node (lf 79724190736521) (lf 3318163) (lf 79724190736521) (lf 79724190736521)) (lf 132503030800529) (lf 1794261) (lf 68727597867109)) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (lf 101716973658265) (lf 6376087579) (lf 114852675792889672658288700))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (lf 95119098552453) (lf 140200686117023) (lf 141302345474265)) (node (node (lf 86321394720901) (lf 3162419) (lf 86321394720901) (lf 86321394720901)) (lf 91276186993368266130636814) (lf 1053962173398212746) (lf 68726792478765)) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025198314593222676) (lf 14295802005) (lf 69827109511271)) (node (node (lf 1286173) (lf 1966192) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 68725718605901) (lf 115457138711704186634616894))) (node (node (node (lf 84122371432583) (lf 3277077) (lf 84122371432583) (lf 84122371432583)) (lf 89462576903014139050622984) (lf 96718788228421268019740704) (lf 2007269)) (node (node (lf 25839664226311) (lf 3473729) (lf 25839664226311) (lf 25839664226311)) (lf 26941189365801) (lf 1695823) (lf 69826572574767)) (node (node (lf 47832447000599) (lf 3178869) (lf 47832447000599) (lf 47832447000599)) (lf 12819308727) (lf 14967038103) (lf 2039929)) (node (lf 17044242358287) (lf 33538661785629) (lf 139103053766813) (lf 70927023808625))) (node (node (node (lf 2885804043) (lf 3391773) (lf 2885804043) (lf 2885804043)) (lf 58827831877675) (lf 11953940565911115702276) (lf 16577847527)) (node (node (lf 113809185431687) (lf 3359055) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783085) (lf 5302231057) (lf 132507191861423)) (node (node (lf 84628054252200188107210760) (lf 3162491) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023605) (lf 8120967257) (lf 69827377979451)) (node (lf 999886538786652302) (lf 103915996946589) (lf 53332690034719) (lf 141304359002353))))))
set_option maxRecDepth 524288 in
private def p674941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c01a800b002e147c00a80b983a6076c1f681bc8127147c28e80070172024c5708ad503a6294c07c8535156d2b8605c809315c62b8243cc1ed03d6055c43c482d92d620b2572c71f0f452b8e0a481d295c30024003806c812702e404984db0172022c56a8009000e01d4036858d0292121c2a14ad5863204aa55bc649100e18d43214a9590622ada44fca9508b101d6299889f10321922039c075000a01ca44fcad50a82076c32f889e95bf059c56ec51b10ca261448248338c9620cc0014adb8fc6116c54aca9515b1227e1a684050e6d20e641c889e95b31f043e1877b0efa2b5e3a0873f15352b5606289a915a7033c568c50d13712b3e3be85bf0b452b3618189be95970054005406980c601a40054ac9832626aa563c6270c852a6e28d864b153624223b9c7730cbe1a5a562c2b113652b0e41488c100060a041954ac18da20f841514abf849610ac1624abd84f210941614abb87ce0fcc19949ef8d5e0a52431c72d13de218a55cc47108da10cc1cc4ab79266192a498c9310c952ad631389ba95670e6c1994ab1886606bc1004aaf887211ba0a7c193002e05240a7806f001200d4556c1bb066610e40fe4a998d0e1a3454c4aab825604bc07a89cc955317b42ed852290c3182c21081ea906b20d44304a81892a000c47689851051038e07080e3137626d437f8a809193232428d883912192a9e462832a954b26ec4e5c4dd09b6006c4e54aa3945627123e8c7d1138927864f0832a93ff0c1c4ff4a5381ea294a550c70313692a7e422888c906f000c41c88368e0b1c144e24445888a0cca54ec32b0c96231454dc94f126523de42088f6929b20c44a649e180062784462493585b226d21b6c36d02e91f2e3e589c4906720cc48f8934890f19842434a87950e26e2544ca89138909a613489b48ea7108420e87529533273c32949d98206049a47ac97711e91d4e4ec89b485ab1d4c4e242698d0e1a3432983130de60a3416a826905552a5e00c8244952b28e446c4a6f94de0502549c4b509b12a3e195883911910a3e18889cd04de0a3c15545278a4e15b45044a2b94561c6a504ca09028123fe4cf88fe93db0c644f6484d800621344c0882488232a3c02f812e881b1044197840c95230a344da4a4b89e626ea516c05f14591f363e68a4a94a703ec00549cd80c2294a3e6c52f0a4519fe3e687cf0cfe2732547c12b025e03d45164a8d85ba0c2c19089b5137e1b7c3884a8b949e26ca514c68514512a261e083bb0f952a1e4e789ba950b0b7417e82eb05f21be64df871b136a1be44d84a838a5a1daa43ac97b125221d22a3c15b08b6236446e8849107e221c43881ed0a8e05fa540c3030e3529fe28289ba944f0d041dd8a2694fb236453dc99f110d29e64168002887710d421d833294ef1bfc38d4879800606ac43c882c8def1bc437b865287eb0fa41fa833290f720e443d4a75851a29ce34686870ca529c644381ec941b0f3c50589b1070e012c0bf8871107e23745064a578ffe25fa4fac9bf07160e1c348497f85ba282c4d882e513ea26d2481c05d02fd1bd637a8a5690f325ac43c48bf930225fa0d4c1a90ed5209e45f832a83530cf4296814310b6209c45f8903065606a428d4a6f90be29b64f0800294d7210c4454a698c5a1bec2784419883205840f64a098a36216c4c089028df31be43798a0894cf06441b1819894cb1be4379865294c7290422e4a6182aa05fa52fc95b10b12906520885891c721144714a5d809609340bf8a5b84ca21cc452c95b1149296641389030a3528ae37a8a2a94af1bbc3294a55933e22d2529c0670015230e43c896b118525664ad895894a326ec37d89be949f0ffc1f68332949b0cf43d14a4b8326066401b81769007200c4e04a498c722384523c929124d291622e8a4392b229064ad88de947f05fc51ec8dd147725dc4384a2f8c421f343e886ab0f2d229e42288a68eaf1d5c5174a39933e267251bc6d30dbe27e251ac58b145d28ce4c9899094631f344e24a2f8eee14e432f873a945b01940054a2b8dde28a63458652944f0d7c1994a2580d626c232bc79f0f42195c3954a23882610844d78101040928863f883dd08b90ea619783310751287e2368471086610e41ce8332943b287432386450bae162a50ec61d0c46162c50c864894370a9c4d94a198bc6175c291440388060fc4199418f831e26aa2c5c5870b15285e099813713c511d623c847513c7000c4f1851a942b19ec24e4a138c8a19242aa861b0b17162c2914a1181fa03dc00549fb8d1a27ea507c67709b6137435686610ca51a4634889b0941b115c20e89b5061e27d2505c31f0d0e1c6c3778a098d1a194a348c6911381281e4e0869113f5281638f876a9407220c458c95b116128063d1876b1322264c4b94027804e002a4ffc105025127f64428929133127ee02e89b093f31c6c4df49f7937e27d637e871a93e724d432549f184f20b0a4eac5c913aa274c48189ef9302257a4f6c6fb0e3527ae312864093d3175429149e78cae196c15149e5800620d441949e3921227864a7882e93bf1f244e24399871e0e6419949dd8de626d24edc99310fd276637e89c493af1fdc3b549d58b7a171c28d49d38a521cb24e8c0b505160aaa4e7c4b509b527361b6816d0eb5272e25b800a9393023c25f42c7855e0ac41638294938f13c427c808f0979) (q (ReplayFast.packedGroup 6 0x6c00c8015002e13744dc80a503de1bdc26e88131032207c28f851d05560ac41de840b069a150c31e8697142a19444e341ef808e019c4d6806d0faa207c4db8807138a204c4e183dd1032270423a89b107120a3406b82a7006a002c00d801509ba26e405280170032193c16382ab05620ef419982950e6a04140f78542814b0b7418c8303135226d410f80a5023a107c520845a858f0cb4198840b058d0a36153806d103e26dc40c89c108ea26c41c48067135a204c4e183dd100e27143ea8525008e0b6424389b50dfe12f44e58005005200e401d82d705b613d427c8289051a104c2fc863d0c4e11344d7832d06a6082c205845b11b2236c46e88df109220ec41f8841110e267443f88a310b21a0c04b80c909a226a417c8b1104ce09944e786550cbe2b642a1866f105d08c64158230939f194c39b866b0a8620be12a81311132070c415819f046320a4460800304620caa341c4dd0562120412244bd890e26d437f82d9054e147c4dc84bd001600540958b04897b00e401d84bc890f0b64341848702562b444d444878d0601b440f89b71032270423a89b107121f541728067135a204c4e183dd100e271420f845911ba20fc4ba82a70a3e011c00a800b01a600ec02f81f3135618f410d81f10b0a04c43b584870e3a150a341c06d103e26dc40c89c108ea26c41c487d505ca019c4d6881313860f7440389c5083e116446e883f11460acc16c82a7008e272c01d8683012e032440f89b7103227044d883890faa0b9440989c307ba201c4e2841f08b2237c4208859008e26a410f811d01c22c32341c9cf04ce08a415582b1077a0a5216cc71900d90a9e036881f136e20644e0847513620e2403389ad1026270c1ee8807138a1f5428f804715a626e415389b505ca107c22c88df1082216416c8683063226a40f7821f014a2b1c08e80e1135d0b6606b80f9021226a44d7820905b11a0e23a806f016a04aa16cc0a502390a9e004800706061bfc085828b05b20b5c1b382590c9a194434189c709ea189c044844d065e0eec12282a688eb2adc4dd8aff135211d44d5806915a62b4223ac067135a01b440f89b7159e2adc4dd8aff13520c4c40389c5103227040238b0b13722b4c2c289cb005200e401a803b08ea20bc209841f136a1bfc16d482f87da204c4e1881f136e0f743ea845b11ba20fc438818102fe04cc1f6881f136e204c4e183dd0faa116c46f884110b223644248887012e20bc0018b0d1623067406c811d03d60bac2fc89b50dfe13e2417c09707da207c4db881313860f743ea845b11b620ec43f8525105e20c44848b0d02b6146c587c5c30342071a586c9af0c4e1c4c27c49cb9596272a585cab713762bfc582c50d13512bfe18989cd15e702d407c812a959f086c10f89ab00d626a255bcab7158713ec4dc48c38ef61df454d41ad8656230c0d64ab788ea03244454971851a0b5a23aca7309b61ad455b406d8a3e11d4324853107fe01b426e84d515c602f435684be9087086c10389b7135e09be479897080db19242c6806708ea01b44e6884304dd01b6324858d08ea001c004806d016a09ba557c41f0f8125c655d8ab891e70e3c55748ed88722aea421c0151086034a445c5051351210e004806c88eb2bfc03986490a622c0c4dc851f0b16270429985690c8a0c6403389ad1616189c31289af08ea1c6a261c51b1212253c0ab882f000511d64d58207138a137c4d8838d0bf201cc18c85250a3e011c36986f70dfe13bc32a89b515e604ac21789c3002a1f5c0388ad9005226744d089a5109220ec421886d11e625c44698917111606040bf8769026a04cc0ad81590e7e2b0c41588ed092a129c2618b05159e07ac0738474958710bc41488c11586000c195819d0efe0f541dc4b0b95fe01cc324853116062c264dc8b0789f626ea582c1a1033a11d2580c073063204ac01a8071000e00641688b010d2d0b46327871b05560ac416883e705292c0e06484dc960319dc38d4aff8b1a19220fbc1f703f20b6a57ecafb07220e6c55d843b08d92bee238846f07e610ea3d5c7ab1385053e037858d0a3e0c5c57d81fb03f210cc556839b029d2bee236846f07222aea57cc3dd15ef1fb41c4846095eb13744dc4af38f5e1e9c1f786ab0f312bc616d89b495df20940014aed800e00240384aeb94820472569c0bd096e136a049c3dd0fba1172037c007001201ba033c06700ea26a45698092888b26d4220844495d311b44db4397872e0e8419944bd85ae13d414684bc95cf10143d7426f95c609bc189868d0d0e194c35782aa95c70c4c38d409380ce01d44d4809314fd2b5616b89b4956f0c4c13782aa949f088c175841f03e1024e04980670a3a0ffc189868d04de1a1c389865305561ad427a803b14290ffe189868d0dee1c6a1f6c81f103226dc1c589c083e713cc27c86ad097907c62c287e30173060451e845e8127019c03a8093029201ca049c09300ce01d40f789a90a3e02e45638a7e83df16340394075818a2b52033c09300ea147c06b80350016006c00a80170a8615a42c5858d138226ac1f681d303b607c40f781f3079e293c1ff840507f2270c4db87ed07162adc0338101020619144d883b1136a26ec40382e5138a107c375845911b22374424883f116a25d4162876915c3092439e836e956f00d40058015003626a426e8ad087db) (ReplayFast.packedGroup 6 0x17bc4d645ed937217b44e145e1937217844de463b8c7626f22f3c9b9137a179c4e145f58c6e1e6c0df85f48bbf270c2ef89ac8bbb26e42ee89ac8bd326e44d685e9137918b64e2862d1375187e4dd861f137918864e286211379186e4e2861b137918ce31b87b103ba18ca315c9af0c5626ea317c9af0c5e26ea318c9bb138a18c44d747c78f8e2712314c9bd138a18a44d74831937a2ad44d74623935e188c4de461d935e18744de46498c9226f2321c6431379190632089bc8c8f191c4de482f936a26a44e889b28bef1e6c0df84c10bed102622a879b052e1022410c79b0ebe11543d8870f1041208e3cd87b108aa18dc3af8822903b26bc4e089c3143a26f2186c9b5136e0c344df4305860a26da185c9b713520c2c4da4707936e270440e89bc863b26dc4df831d13610c864df89a9064226da381c7030e0e194a062c9a9018a26ca415c7a30f421c8c3bf832a8f9f25dc4ba47c98f9e0dac3e445f3938617cc4dc430593620c144da475d8b1a162429147358c8e192430f8a188e370ce40a046f38b5e1e622afc39d07260cca2a3c39f028e0662279c7210e3e2b5a26ec81314321912243c721026e15f424344bd90fe264c4374487830221d43b5446d849e09344194463896e13ca1d4c7110752257455f8411908a22f21f9c13703950ec625a84f2832306444d543af826a27821d4c71112aa20ec4c883918f421e8c3bf877d05b71c8439181fc85b3020c56542d78bc227a2168c12f0186294c09641fd91920caa0bac1fd0406157c0ba42a585420a8c13c827d045608bc54e426f8712117a0a7c391156501b6209841d00d707f44d7406780ce17944d682d700d601b456789b7103e09bc42182a5135501b603582d700ce17944d6852f00da0a9416889a9043e26dc40f814f08e90b4651680b508210a9603582d700ce17944d6852f0a3e14744d78209041626a44db8a2d103e02d43238afd025603e431a406d80d60b5c03385e5135a26ac10d8207136e26bc40f807100da1bec50f407188e223b4237406d85ae01ac039806d02560054038803700ce17944d689ab040e26bc10d89b7103e2bb428f82a5065e0fcc1a1846d087a1c6c4f782a8854b0eb41988aac80db26ac03385e10bca26b4035821b136e207c0368b0083270ec419683ae80d713740c982d70e3601ac03385e10a8e26e208fc84510ed01ae4e2806b09ba2bb40c982d70e3619dc36984dd03260b6c03589ab05b226a416b851d00ce28644e1852f0bca16e402382d1002a047c0388647005200dc01c85f90752270434b8585097a193c32a8663136e0a9423682a907860b3c14a42a58fae025c1b889ad0a4a147c1e78341054a2aec1f3846306a62ab416989af136a10bc56c899d10921bca1d4ca290d161abc24382a906821bec1d4840a8df70e4c55d42d18cee137416d82d705a22704514868b0d5e0ab41558341152d0b4626e819305b226a416b875f097a1a5c4db866305a204aa26ec27305b7019c16d82d705b226a42f089b9139a2bcc58342db80d626ac16c89a905ae019c2f289ad0a3a28644e1852f0b72149428f80471362064c26e8afb08e211bc32389c5079e2aec1f984130bf20d4c1b58439146a26bc31a89c10fae0e342c282db0da61bdc277865502562b6404b8015133a01c442480290de721b443e8181038e04d40998683833e06744f042db83260b6a313c15b098513760c982d700ce17844dc84dd0e36151e37d8b0689bb26dc0c982d700ce14bc2f285390a3a28644e284bd13821ddc514868b0d0a1d7419683310e36102c35782ad0552005412244bd8a3a019c50c89c3136201ac4d583870bca26b41ee819305ae17844dc852f0b7214940238585097a26bc3238627160d12f63ee842108b6236c46e883b107e26444388975054e0ac43b4873f11861e8435e871b0c961b4c4998adb1062183c1d5c9090a35064e03589ab05b226a416b80670bca17844dc851d1432270c2dc85250a3e1f5440f8819100e18ec1f689b7138227140c9812b002a02d4038803b03e62c1a0c9c9ab0b0a26b41ee89b9008e035c01a806d00e200641d589af0842151c22d88d911b62374424883b107e23444c8887112ea0a9c0bf81810ed2056409a873f0326230c35e82ab0c9609dc4998831118a0cac0cf83b88757040c58341938842151c22d88db1076264415388c30f4101ae16c89a905ae019c2f289ad0a3a28644e1853b0a5e01ac5168065136202d4069812b135e035c508808d01f226d44dd84dd103e206440389b713820eac4e283dd05ca108457b81930c2a12f226ec9af136226b44e1851f0a3a191c2fc863515fa26dc1ee82e5083a28ac4e083ab15ee064c25ec8d902aa212453843ab855a0d0420583310755121e1a1824483ff07fc4d74201840226ba23ac81f0c8d0c0e3eb8ad885b70b5c38d42d980ce178456842d780ce17844dc831916090b1e3138625135e27140f7c421012503d641d819b10fe071a069c0f50255019e06981ef0632019c09542b182b615cc0bf42a78d962b92033c1ef00ce26ec0648ac2851b1bcc4b841ef80ce29fc4d440d380ce26ec069888b006a047c58184db0036023c00540d380ce2c22052c411135d01b600a8083023e034a033c06d103e26dc40c89c108ea26c41c48067135a204c4e183dd100e27143ea8047054e0a3406b80350016))) (q (ReplayFast.packedGroup 6 0x1a3e4d8868f138109d613a89b0847b26c411e89b2847f26cc11f89b0871f26dc1c789b0873326c41cc89b68d2326ac51289a8874b27044d883a5136d1a364df868d13611a1e34889be8bcb26c434389be8b1b26fc4e289a9141626c226cc4d9137105be0b789aa8937126c4dd40639356018c4d8405f9356017c4d441b5836a26ba272c4e5137513b627689ba89df13bc4dd40f7936a03dc4d440fd936a03f44d440ff937603fc4d440f9937603e44d44111937604444da410b936a042c4dd4107936a041c4d7410d936a04344d740fb935203ec4d7410f9376043c4d74109935e04244dd4101935e26d408089a888ab26f42f289ac880f270439889c2852f26ac2c689bc837f06fc22a8297080d18964de89c50c4a26ea25ac9bb096a26e2271c4e31375139e27389ba89d313a44dd44eb89d626ea24cc499137504164dd89b5020a26a2424ca5113891bfe4dd89bf0dfe26d2089c9bb136a044c4d74103937626a408189ae8dfb27144da86fd137d0b2e16589b484e309c44d84123824626a2183c9b513620c1c4d44319936626a418c89be908b26cc56689b48e2b1c544df4309936a26fc18489b0863f26fc4d8831f13511c5e38b89be861f26d44df830f13510c6e4db89a9063626c2189c9b3137e0c4c4d8446988d226da233c467136d17664de85d9135912ce4dc84b3137518664dd86191379136e26d89b889ab13544dc44d789ae26e240fc9bd138a27ac4dd4645938a270450989bc8c6f19144de418d831a26aa0c2c185135516264de85891355163e4e089bd0b1e26aa2c8c6370ebe1642067c9ad1372033c4d940c7935a26e406389a8839f073c4d641cd839a26b205ac9b3016a26a205fc9ad017e26a2090c121135102ce4d680b3135102ee4dc80bb1359175e4e185d7137918f631e89bc8edf1dbc4e0463f8c7e26f2389c713137d200e4df8803138920164e089bd100a2712407c9c11386203c4de4801938a26f440089c2903727044df881b136d20664df89c1103226f2406c9bf138220344e147fd938a27043fe89c2902327044e18811136d1ffe4df89c50ffe270a40ac9bf138620544db4809937e271440489b6900f26fc4e288071379204e4df89bd1026270a40bc9b71386205c4de480b936e26f440f89be8e6f26dc4de880b13891c6638c89be8e1f1e6c3af87368b271d7c0bc85928d271d7c3878692848f0a5c123470b936a28444d446958e1e096c34a42b385661c3c3d8870a8e771e6c39d47398ebe1ce227ac4f51375076e0ed89ac908713044e389ba8f2f1e6c3cb44df89be2722386c2b309be1ec438647998f621e623e9c7d3138906ee0df81ba88171e6c0df8455081506e60ee81bf037107660ec89ac83ab07544d641d183a226b20e9c1d31359075e0eb89ac85270a5c1494841952226ca167c2cf13690a2e4d9828b13690a4614889b4852b0acc14a47a98f52270a3d3c7a7138509ae13589b084af26d412b89b084b3096c12c4453856607743d884528eb71d7c3ad417783ba05da207c1bf0f360a5c207440d8f3611540df829708190eb63af825b02f20eb21f7c9c307de26ca1f3c9b307ce26da144c9b5051226ca1f5c9c307d626da0d9c1b3135906de0db89ae889b11543d881dd08990b3616689b4886b26dc21a89c485930b244da4431936a10c44db4437936e10dc4da444f856607743d88455089d07e60fc89ae8f8b1f144e241f583ea26ba0fdc1fb135d119623289b688a30acc0ee87b108aa1142225c2b308aa1ec42254449856611540ee84488887271422189ae888326bc22089b4887f26dc4d7843f138910f64db89af087a26d221cc9b7087226ba219c9b7086626ba278c4f1137513e627c89ba890b12144dc4481890226e2241c48313711dde3bb89c0833306644d54195832a26aa0cbc197135511be23789b685530aa44d942af855e26ca3d7c7af13851eb63d689c2855b0ab44d9447188e226da235c46b136d1a663af870f04b61a6234dc25b0ebe1c3c34d42ab855626ca0c4c189135501964d480651355049609289a880c326a403089b080e7096c0bc811b00e50c9612d845505660a5c3878324848b096c12246978ebe096c34b419384b611543af81790325133e26789b889a313444dc44bb897626ea25cc4b9137112fe26f84be896f26e425b89ba81ab0a5c0df84c101a903460df82970236034208ac2b303ba046c08a41178566137c08d81168407080c4d74205840a26ba093c127135104b609689a889ef13dc4dd4153837e054a2cac6370ebe05e42ca4587937a161c4e0417182e226ba0b9c173135d05b64d7816d13550fe64db89b307f226b2202c9ad136610144e143fb938626dc1fd89b2818b03144d640c9937226a406489b2862326cc4d8831113510c5e4d989b7062e26fa18ac9b713520c544d942ff936626dc17f89b4819b26cc06689b8818326a406089b2860326cc4d48301136918d626f87b103ba18d208cc2b309be077408c43238566115412d811b052e0c8a095c12b135104a609489a8825f04bc4d4483f938226bc50f89b6819726e406589ac817b26e405e89b2816f26e405b89a8818726e406189a88b1727042c589bc8be717cc4d644d389a626e22f1c9bd0bc6270a2f8c9c30be226b22f5c9ad138617ac4de483b938628644de45db9372176c4e145d5937217544de45ef9372) (q (ReplayFast.packedGroup 6 0xcca451c977114529fe328869683b30ef414a402189b62bd435a8095052a12fc1e483bd0a3e076456280210cd319a42444a7781ae0af427b85f90f81091633182448ccf0d3c333824694eb10c421b83328d672b5457883c305250f2e35983cb052929ce2db81bc85b300d416c4a7195ba05924e4c9c9055929a629f8af493bb00dc1b7480390062772533c58300ba05fc0c082670ed21dac1ad8551026e08bc4ea8adf14cb17f431c4a57852a0aa2529c84909f129463be87a0948318c427b4a3585c2107c22e46078c0e26d44d784b5145f126c3294a2d932622b2515c27b08d926de40689f8844f089c1108217136e04ba514c61d0eb9288e1138221044a085c02f8a22944b15a43244a23873e02924e5c2490589032e065800a938b10444d349c38826107431887d09383076c04281d48ecf1cb43b349bf8dde13024dec9f90d1a1bd24ddc5e7137321c44fc45f18d1a27e428286f48bbf17c42ef8522936f04b405f89e8936b17e4303860b020613da4d7c6070c16040c41748438a42155442149ab896a13d2417c5f90c0e13e21cfc0b3017e002a17ec6eb155d09ae20e845c828f0e7c0a3818e84870a2c05a8a1a847b0b7413584011356090c17e82fb05da08f4562882f01822734005825704e9090e135840105ba090c11e82a913920cbc1358243047a0b742008ac5055226d417589ae936b021c16e89c9052a1abc4d9424384d6100416e832f05ca0be412188131366272c4d4888b0cbe23024d7c5090191090e17c82e504d60b74200850901922b14121870b025526ae13582dd08020d0c56289ab05f2032415482e510820bec1a3832f135e26b446049b3902627e24d8c7e30e7e1f0a4d7c9ab05f20bec4e549ab84d60b742008343158a26ac17e850b019125d64ba8977134526ae13582dd08020d0c1548ac5010e0d1c19789ab05d60a5406486b30f5226b62848812935710041a189c9055123063d487af0b521e62135c2ef05ee0b8416e86f90e2609aa3e4c98511820caa135c2dd05c20bd417b82ef0df2204c1358501020909ae16e82e105ea0bdc177826b02591ec627a84f70aba2852135c9cd01ee1304135829115a916363ff858c8d3705e43b946998d36193434c439995d211c421883988e0726ec38189b48ee71f244e2475d93561d744de47359376270c39a89bc8de71ec4379455f9382157c4db4547935a26ac2a389b089bb26fc4de84dd1385118e4dc846313751bee4db89b30df6270212dc25b0ee5019e4df89b300ce26f21f6c9bf07da26f24d4c9bf14ca26d21cbc9ab072e270223ac9bf136e11d44de46f7935a26dc55889ae80eb26b44d989a900ea26fa37ac9bb0dee26fa260c9bf14e626c20f9c9bb098207ca0bcc9c50dea26fa0bac17902ea26ba222c445135d287e4db8abb136528764e189b315ce26b21ffc9bf136626c41ff89ba943326e44d48b031365284e4df89b315c626c2146c9bf13660a344da41f7935e07dc4da40d3935e034c4d44071936626dc03889ae91e726dc4d788f3136128464db89af157226c2168c9af13720b444d4414f9356053c4db4069935601a44d84a0f936626dc4e28afd13551f364de89af158e26ea1d8c9b9076226ea163c9bb058e26f216bc9b905ae26f208dc25b02f22bb2037c25b023601ba0eec9ab03ba1f32071c9b301c626fa506c9bf14522702134c9bf136209a44d947538ea626fa505caa5137127364d489cd1361281e4d48a2d135527fe4df89b113762a644dc475f935226c455589ae8cff27143af89ab0cfe26ba4fdc9bb152626e2147c9b313620a3c4d449f7937e26d453b89ba814b26ac05289a886db05e41b649ef937626c44d489ff136927664dd89a913b226ba4f6c9b7151a26a24f5c9b91552270a4f4c9a914a626ba4eec9bf154627024e8c9c5137626fc4d489ed1365273e4df89c514d226ea4e5c9bf138a26a452b89c2939326fc4d989b514ea26c221dc9b7087627121fac9ad07ea26da3cdc9c50f3628bc4de49c7938a27dc4da497f94ce26aa3abc9c10f361d5a4b8ca8b135924264d489bf141a2712476c9b5144626a2464c9c5135225fc4df47058e0a26ea45ecaa113751c064dd87011389222e4ee89be8de326ec37889be8ddf271437789be8f2b1e544e247938f26270a3c6c9c30f1a27120a8c15113591d663ac89c48ea327143a889c0835f26b40d789ae836326b40d889ae8edb1db44e0472f93821cbc4e147a58f4a270a169c2d313691d564e0875513891cce4e08733138506f60ee81bc829b05344d54145935605144d64149935605244d64147935a051c4d5414b829626aa0b4c9ab02d226ba0b5c9ab02d626ba1cac9b1072a26aa24bc49713750b5616a89c08f1f27143c789c28e1326ec4da870913891e464e287911385111e4e28447135d1dc63b889c0874726ac4db83a313610e6e4d5839b136d0e7e4d5839f13610e864e083a11355061e0c389aa873b27041ce89b6872727041c989b68307060c4d5418b831626aa1d3c9c113560e9c4db4871941e26e2139c27313611a264e0868913611dd63ba89c08d1726fc34589c090b327ec4df4731940e26fa342c9bf0d0a2702200c9c3080226ca1fbc9c307ee26da201c9ad0806270a1fec9c3135a0ff44db43f193860fc44d643e9935a0fa44db4241936609044d8426d84da26c2121c2431365) (ReplayFast.packedGroup 6 0x1a2634786890ca515ce2b989438e821da211ac90b075627cc11a8a6c9283136c27b893f8c3e0b5a49ec2d70a46120c57a493b817a03340054669804a19a249cc53115e9051e002803d007e051c13a8663048d24de33c85668b4b16942fa48c581fe00e401d89ab118924c60888af1008613e2497c4b7123f136c27b84f50aba1772484c7ff1211235e1c58a4e8eb319443ac48c98ffe232244bc8d7112d22ae46b88aa90d7235c435490b923e242a48ec91f1239240648f890091e3247c47848eb923e23aa428c91f10a121a648f886891f7253c47d48ef929e23ba449c94f1125226e4a7889a925b25ac49848cd92d62332494c96b14f124164c28904919726144654003930a000a48bc985130523964c2896091232614448485d930a217246ac98111a90cfe472833e8aa724a42a948859252221248ac95b1229243e4ad890e8067256c019491192ee2442483c977120d23464bb88d086bb25dc1ae401392ee004a354c9930d5119764c9865c8b47264c2d143b993260ee2469c99f11a5233e4cf88ce908f267c423483d933e20f2414c99f10511aa64a386a8922b25243544675928619d2489c9450ce924464a086748cbb24e432e490f927a1972486c93f0cb9241e49d865c8c9724dc3254905925e192a46ac92d0c95168e48b85a291a724542d145539226154a468c9110aa5233e48785528a37243428d48cd920e146a465c9050a350ee646983b8909723541dc484791a20ee21aec8cf06b920f6466835c867f232c19f4033909600ca414c8470065004e41e8012800720a40014a77814a02d45038af29213055c484489f8fba227a15dc2bb14ed07c61c581f0949f016452742a585be0a923acc5210eb11e6e290879a8eaf0cb43ab4a8584262c7a456c5591159270e20f89c291932a144644a258afe2892476c41f11d907be10581ee8a4f160c2934861842e218257dc38913ad0e3e40b8b26860b0c141c7482b86222bea1f1c31110550bfe17f83e287271c1c1c9481d901e2072511c0c713b119164028644851b211414646f986121be2121c3010485089e51182268e37004438d436d8aca0db2597c43d1269032e05280b7140d02ee05d80ca8f2f052429145ef89661e5a2eec5ef0bba148a596c14503a52cae16d876a9653092c56f4b2790fe1cd42eb875c964b092c1324b2390fe0b5c2c4861f0c8d1d6631087590e55130e15884c302fd2aa61e88aa8964308ac1334b1f82b618140f64b1d82aa07b2569c35f03ae076c1e2834506650e661d18470871f2b4c1cc838f07e920b6001882d130d2b661fb83eb0665223656b876890ff192431b86190eb921de2b4857f0c8d05ee10388870c72067c0ce89231256264c472887f111a21dc0e581ed02f62c4a4cec7d715ae2b644ba8768910f071c0f58a7b10f90cae21787d7040e18e419589210e7e1b9c4cf899c90df2ba42378341081e0cc41d6486d840e21bc4368993133e21fc4438b1b8266072a58cc64708aa17643108522962f11c423783bb08a60cb42074b158aae1272589c20702fe06040ac8157026a04cc4f04b1182b20b6a586c7d70f421e8c3be877b09e61da44be88e510ee0ac40bf815907231f5c1c84b0b8e861da2584c471031e0d2c0a9497b8bd225ea4cec99d0f852bfe56380c3016e1c2c57eca0702592b1e097812b01ee281a4c8c1310a8525ee01a897b0232002c00b801b03a6135c2da8afe92f7023c04584d7158e14fc0e949338c6e19242aa8593124f147c31a48c5820a2bf2195c7d7040e160c30585c90c72248c4938993125226444bd87a30f421c7c390877d0ef62b5c3258933129e2314195837b0ed10fa6569814f08620fa45744b078c6e192430d875c960b0ef41494ab3955e2acc3ae49c584fa1dec37087c1138a0b0a581c73f0ed12c06127824b15392b4e2388ad308dd23a64a788e895ff074c0ed84d707d212dc0de4afd89ea2bc456a84b708620a4a55bc61d156d2bce0968af3025d2bee3af882b15e703044f4483f95da281c096883f025d2bbe060800a95db02d407c812a9217242c28d4ae78c4a13e2572c35f075a0cbc2294ae3816a20fe06080ff001520ae096812b016a273221bc15902fd0f9e2aa85ad0a450f8e21b814f07ce2b8a195c82b07aa0f8c19548259062043c27c476582fe0ac40c0815902ae000c41288291302261442d89690e9e1d94391872102851bee03886fb107d2b8e2188ae8886f11c42378437143d2b764ed885495a710dc1fa4ad18aca1dda567c2f100ae0472459c8e511650e4e1c98431086e157c1fa8470959b08bc4504acb800e1222563c4d703a6008c2444ac3849e0992450c8a1054522d64cf88b5145728ac16141e1840e21f443681c703c205fa443c2df110e22d40f582c3058a067413e846c95832ae42c585d91577187431b4ab98c92191c22a85d9156f188c2914ab5955e162c559c5d91563186431b4aaf8c92191c22a85d9155b187c291439d873a11c21c9c46f15d20e4c1fa4aab87a62aa613c82a0954b08ac56048c7918e0caa456c5210aaa1cae4ef87d1078e1e5a06ac135026e1caa00ac01501a9228613388ad13262282551c37704c9209e4c08826954326045774a99917e216a515c2c504fa28aa54bcac902a6065c00b8ac89527042427b4a918b1e1922546c6190a4510e6219843895170ff423844398872)))) (q (q (ReplayFast.packedGroup 6 0x267e4db8937911628320bdc17b025517161c281808b2b12d450644e58912147c319417b8a0205ec5a143af950e283219fc6610911046640d89b913f21a2c50689a90d5a136429b8489000a001c08c417d962605f402683ae8427008c57a417b8a0213940bd881513f213ac37a866109b105ee272829b01f22d1c1098983001a041407f80d7012a17140bd429b903606a62ca89f882f710bc30587db0afe18e44958a9f03da07ac49287cf023e2a140ac817b025e2524023838d035206020bdc42f0c161f6c31c892b153e07b40ac8157150a07ac1f2832b033e06844cf82db070a04d419f829b02f517162dc8a0b025d13962e284e510c326dc2cac68b0de9139608282e1012a1fa4217898301f2182c5a3857f044e035c1c5845f11b2238453d8a4703da18e40aa85b915ea136c5438483090a12cc27484e50b2a24da2e2c10505c2089c04a87e91306003407c80d707b609ac46d88d911c228b453d8a55148e21845a3842f0c1627142c08a85167618e40d3827b167217141d582c30d9a1b9c54a4b47940e04ba59dc1ed0b022a140ab863914da17142dd83aa967309ec03d82a0873708b415141e196721da204ac09503c203244dc88070a0202540f080c909b6286454384b70736260c08287c7804a07621cdca4103c302540f0839b100e181631486368737140459d80c303c227a452788490c6213e401d82d083c3078459d80c710060e6c59d80c703c2082c527802907b2030c04b8803109227e43ea88070ffe15fc2e487c7096a130417783890b22236c46e88e113b6228c3e78a47038e1da43b58639034206740cf87210c0a0b6c1d5835914da01541324b4189f200ec5054b3b812a136c57a812b011e253c09748f1892a1d4e478896c847f08fc15546ed8036006426c8b47055502565a086ed01921d4c0bc86ef0cc2198c26c82ab012a2cea3a9cb410ea627e25a3c6b516752d1620e82e504dd2d0637680c916822d0e07c8983020a04bc4a7801913f6076615581d915892d063768a41819204aa4a5c10314811bb60f08a150dda16e4401894b0a02201c2f386290bd20b5c4fc82d111d2191c2ad81790dde1a34330821b0b22046c46d8b3b13b6136404b82d9038e066c0ff4b0987160e2434882d0942b0f6c1ec85f2929721240818a4109a604aa438c3db0b22236452a8a7b11b628cc177841d03d606840cf83ab119a261c3c587a10f3e1b3416d8a9504961ba416246ed90e216e4584884913f21f5440387ff142a17742a2862d129207841ed8217100615fc42482ef0712164446d88d911ba23845198a551476228c3e78a47140a1da43b586390e4217fc465894b12d21a8c3768105025213dc02384b7096a099412486b2942b0784584884913f2201c10b88030afe1ffc3ea88710b7204ac06b898301fe0414006841d0b4e236c46c88dd11c228cc52a87cf148e18e42fc85ff0c0a253426084b513f613c429b8a150a4217d24a6c2e107b60e2450287690ed628ac39086a3129a0eaa376c2ef083a2ce459f812901ae260c0068a2a8d4719b437686bf0d461e8259fca0700be03e459ec4b70f612ce602e817f04ca0d5c127874e96131d4c58440f7825e04ac07b89cc961321c44fc81790dde198426f48718b72078440180c70186293c26987c784160e6c424898313f213dc27a87d5100e17e43e380430afe18e4578892b11c6169a1cdc20b07b20e6c3a9c501100d169e10583d904d70b84135459185de2bda1cdc9f90da61bf43a981790dde130407982e50caa0e2422b88d911ba29544518a2b00aa08b413341e1900620244fc884902f21bbc33081e110e2135406380c3016e293c25f85210a3e16b42d38a0715fa2c1c01e8591161206441cd81528b4f164c280864083c320244fc81790cc21bbc42484df03c2032226fc4d90b4e137c09541e1901227e442481e10a0223a616b862106c7162432341e1818e025c404836313f21bbc26086fd05be16e40bc8655109203cc369880310b20e342c285010bce0f9443784130876261419a824b049e21b40f08a55058609e413e8a9c90db081c443886d033a067c589440f91d22a9a1b1c809087e2ba4237834105a2032c40189f9109205e437784c10cc20eb408d833106c62ce459d84d9081e032259dc5a7097d103e06382d9081e01ac2ed81ba967321c426a82d9097e16d40354b378c42186c29148fd8e6e2c1a258c51d0a3e14c431a864284eb20dc47e84b0848f091c13a4b35960e18dc32486210a62164a599c6490c6e16b42c549dd807227724a7c035129d101e203872f09112cc62f384b3096a260258fc6db0dae27ca56ec5c70b7a146a068c0050012034253cc0050012034407f80610259293e06180b700152296088825715e11c1645282668e031c1438086528ccf09d43318667048e0fdc3d749ab921625b43a6499f842618e44958a9f132707ac0f6819d033e05644f04985858a099445188b8930703fc07c800a8f0b279441b89f30f0a146a4c0c58b0c82187c3128523080e1bce3d387af07821bca295c52b08fd25de16a862d13bd25ae383858b12c3192449f864692b704ac09784eb01fe03e426c894f8036002a4a4c12b025e03e44e649478c3e139c30c85230a621352425c19f084e0f544258885038525160508133023a2b740e549378ca624dc291484b833e1a3e1ea877f1095) (q (ReplayFast.packedGroup 6 0x92c0f587c3034226aa24fc81913f226e450685e10d5e1ab4270427582f600fc147820b012a20640d486eb01e6185421782e104ea11ee548812f0bce0b5c34887dd03de151446c8a7b14aa28e40f682c5157e1f0c017824f02ca1d341f9c86b12dd09d60bd803f051e082c04a8819035224dc34387dd070e09d2147c81904e717a44dc417d8bd22abc31b80538c32162a01fc17b012a014c40589f90da619dc17e870d0d3a193c34b8273012e031c06180b70192293c4e6812d007e0a3c1d18585040e05f2147cb170bce199a0bec0f30c2a10bc49985b90bce0b5c3eb83e5162e15144438371034206740cf817d02b20b6c500876b0d9a25cc4ce89db07e505f60f6888914761f3c40d8b0b02f909ce029817b101627e433b809505fa1c343278697025e04ac49b828f12f609cc58b42fd92c2256c0618a4f130604b401d808d046f187c16b8946811b18dc2698a4a80a705ec029820b0422031c2f4812f0256281c04784da80a702542b586eb01e618543f1842f00a615a42c2856f0af20234097812d012e031c0648a4f007a0f642d382e10052064446d88d90262276c53d8a551472070c0f682c505fa16841ab8a70811b1bac07986150fc610bc023869107120b945a2898511b209341258a7b147207ac0f682fd0b4229c2029c0950ad61bac07986150fc610bc0298097018e032452783d90b4e0b8401488db11b2237c5168a7b14aa28e40f581ed05862af416282fd13621f0c2d0819d0aa209f41ab808d14e205944328917000624143c4847b046e279c366890e811b1f8c2d388dd14760e2c50b881b105a1e22029c56b02f60254029889d126e127c097812b140e019c047808d09c321e426c449f8fc60e2c13ac6eb01e6185421783dd08b6236446e8a7b11fe28e451d81eb03da0bf440d819f0b4206740ab877b04ea2c4c24f84e0913b17a40978a190042019c43cc6690555014e37580f30fc610bc1708053025e011c3488389168a236446e8a551146099c116822f1455014e17086eb01e618543f1842f0716117c46c88dd14f6295451c8a3b03d607b41618abd058a0bf44d885a102ae056413d805310362c4c4f2805d113a094a029c7e30716117c46c8a7b03d6066c2f4887903a6014c42dc13103e115ae42d82110b0a15aa42dc85b0186293c4c18adc8ad70254217817b12422314064885b0ad624dc480c38b0fc60f7422d88dd0f9e1dac3b487210e3e1cfc56d86e11201231604a87e302f6231404b80c70186293c2d3898311ba2b743e7838b0ae62cec50bc7e30b4e236c4ed83d9161e285a462c17b126e02543f1842f05c205ec42d838b08be23742b587cf118a1afc36687690e7e24064f985179202145a462c7e3085e0b841c5845f11ba0f643e788db146629442b988c494a3170c528492182f602542b589210192216c1c589370507183c30987e3085e0f7422d88d911ba1f3c3b587690e861ee427982db033e0a0c4234b43896e0762490c56b012a183c309817b1242025c0618a4f13062b7450b8b3b9026179c4d986f10dea2ce6330865f06752b7602f812c942f1f8c2d388dd0f9e236c4ed83d9071623144ddc6bf0d9a223409b85cf039524860bd8921126f204c4dd49218ad602543f185a711ba216c1c587cf0c1e184c46286bf11a31dac2798768918b169c46e8a3b11b628cc51682e107b215d43c288590a35216e097812b00ca260a42cc38b103620dc02684c2903704cc02981808f0b09ec04e82a08aeb1c842e787a28ad705ec06385e9025e04ac01a8a0a89cb206c1e0c93713f1091e0ce8a16847b056c246874111a105ee280817a841b1e9c20384d482f708f40bd8a4f0052031c06480b70186025c4c1829b15fa15fc10686ff118a04b2106c09505361f84106860b085e091c40a89f90da61bc437a84c10caa198432f885905be0e3419d85b913d618e42a2892b1242229c208811f1472099413381810f82093c11681370f0a039c515433b8f4e13543d785b306570f043cc4247885e1f84106860b0b920f9419586390d7e1b34491892113b628e40e581c7026604dc0ce883706061b9c325423d8a0205ec527857501fa15ac06380c907b202543f48421041a02dc06180970c1621842bf833b0c7224ac471845d08b608f41778371139a095c3468246867715fc37f83d90fd21084014820d0b7213941c482ef08b6236c46e8a2d11461f3c3b5876913ce1d0c3a0873f15ba275441c833b04aa09822bac56b0aea208e28088608aeb05ec06380c9012a1fa42d388e1148e236451c88db145a0b841ec8421041a025c305857f0c72171c2de85010aea1b4c37a87c30f82195456b827d0e931a7c150457582f6030c06380c9012a1fa42d388e1148e0834305857f0a02260c31c85bd0b8e16e446e87cf11b228e446d8a2d05c20f642108a4f012e13941c4876b0ed2279c3a1873f15ae0a94370869f0f811396260868d096a13d427b84d5093213922b5c17b018e032404a8a4f0052025c09d8501149e030c04a89830dfe27dc4118a0d096a13d401d812c827717241ec87e90842083430582e10b4e236c46c88e113b628b45198a39148e072c0e386390342067c0ce857f0b0215ac2ba8a590756146c42d895f14da1c6c09d82a3151e195c36688c30dce1d243e14a9f870a2a1609a81808b8b1f0c3e083030e861dfc09b85c5154d) (ReplayFast.packedGroup 6 0x1aa212bc257021a2bc223dc6bf15290bf60018898852728143b589f311d614aa147c6cd0ae908d625b84f682f722c446f40ef8f8203bc3e140959492118201fc03f02f6025440c80d381a60b5c2c386230c8d034e32486370c3a162a04ac17b051e00fc16880cb046a202c04a8101087a04ac2378ae9016e293c1a089cd00720eb457882d30662222c1494095807e05ec16880d3016e273411a880b012a27e417e840f8cee1a5c327870c81a705ec11a880b007e032c14782d101a604ac49b875f0206253c1ab886f03f618dc4fc84d90d5a137a1abc5e915e908d601f80cb0b0a0a3c1688047012a1f8c5848235020204ac0638a4f08f6086c1ec802905de118446e8a3b11461f3c0bf82650ed215cc1ab873f02ce095444d8866851f00fc16880c901a604ac4f48103129e1bb457a4235812a107c01f8b090fc6032c2c2817b05c20a3c10d80c7126e08d41ed8458851f0b8404a841f007e2c243f180cb0b0a05ec168804708be07c446d88dd145a28ec45187cf02fe08d404b80c7016e293c1ec8a9f026e2734014876904ce1dac2b987430e7e08bc0b382a510ca239448286bf0e5908d646e87cf11b229541708095083e00fc58487e3025624dc3af80d713d2040c502800d044f1bac515417b82f6103c272803f081e04045208227012a1fa401f840f020205ec0658581046a031c1ec828f070e0bbc23088e1148e13842e4882289c318e428085f90dfe165427b449f814e2c6a207c40f019208d223fc32d0815103e0bd840f0a020a6a207c17b007e032c04a87e9044e107c170828f070e140422f81030352236c46c88dd11c220345198a551476291c1ed840f018e04aa207c05d0b0206040bf85c904fe206c09a81370c72180c48583ab12ca195c3dd877f118e057455f824b14da01fc160428f8d0e05ee01f849f05a205ec080843d025602dc0648a4f007200dc57882d300d6222c10ec3c9052505ee01f817b0192140404a803f0196127c16880470fc205ec04b80c705b202dc4e68a4f005200ec16f84e1071a08742c086f50de2195414789231256249452389db145a229c08f87cf04ca206c0bf8a9f03021dac2b985a1049604dc0b3886511ca000c3e4872d034609ec212868e851f025401f80cb093e0b4402387e102f6025c06382d9016e2734527802900760b7c27086f50caa1bc4369838d043a160413f828f110222bc4d185a112fa25e4453811f11ee099440d817f153e0604125813715be180c3a0854f0f86129c212840f08fd16861c687e10ed21dac2b9871d0ad60f3c1f2881515d210cc460456b8e7e1d0c16f821d047a0a9456b890b04fa1afc4b2829d04561cb2147c38d043a1f842c08a3b11461f3c14744e1871a08743f0858113f220bc40a85c907ca121c31c8923125624944ed88a7023e1f3c0e38265103605fc3b4857306b2059c56f88650346000a24fc0950fc200fc06585811612089c11a80c70192293c1ec802908f60bbc02e846111ba238451d88a30f9e291c147447b807e02dc4e682d08197032c168428f953e299a13fc5bd14c908f609b85c7039508d601f817b8256140408140f7962e2b9443740ef95ae1a9c3a440e985be28aa01fc17b007e03a440c83c081d300fc0bd809501d2202c4fb86f913f22bfc30a838d00ba1b4c44589a90b0a24cc32a86610b72179c2f484df0fae081c04b80c9090e0f944378413060626844d389db023e071c587881b033a130a074c03f02f602540748097018e030c0648a4f0e162b7407780f71026179c4d9888b167226a207bc3d90fc6082c210838b08b623742c287cf11b6276c1478b0f137503be07480c701920f6404a87e3041610840bd8a4f007e030c3858add0716116c46e87cf11b6276c46c8585012e1bfc4d98b0f0ed21dac2b9874305b613cc0cf877f04fe211a074c0950fc6108401f817b01ee082c11a8615158e0e2c2c2847b126e0f7422d88db11b223744ed8a7b14761f3c11e881b093e035c07780e9025229b44948047109e06040578137161e0eaa23dc17b007e2b1c2c2838b012a08d430a80f704161f8c21083d908b6236446e8a7b147228ec3e7823d103624dc14786bf0d9a11ec24fc1eb03da06840cf8159165511ee30a820b0fc6108406b80ef01d204a453689e5008e171437289f2851f185410587e308420e2c2c2845b11b6236446e8a3314f628ec11e857514a2146c42c80e904eb06740f54235807e0466082812a81ef17a407b8aff025e04ac08d894f15e900fe0bd8095007e20640d4861501e61bac13a89f9141a1aac3568119012e031c06180c9149e00a41d08b17074e206458b87750c9216e41b883e50d0e0b7c506869d085e081c398828f0ae215ec4c2824f110e06840ce890b046a27cc36688a08743179c106428f85be10bc1f28b1706e21dd432485b910da1b34566411982f609d401f881903520464095427582f600fc40c8275012e031c06180b70192293c147858f1522281c56e85e1007a065c0c883a102a50a3e1ec82e1041602540d486eb01e610bc3438731070e115c4c288db11b22374127824b145a295445182a505860a641334275812a00fc0bd881903521bac0798615085e0a3c105849f05c211ec0bd803f093e09d4170828f0416025440c81a90dd603cc30a842f0ae215ec49b86870e621f740f7838711b2261453d8a39049e))) (q (ReplayFast.packedGroup 6 0xe2402d8267045201a41558ac504ee0ef4161829501ae02440ff40698c5618ec03180971276043c13940638c5600fc04d806301a2201c20480690412083c2f488fc80d300fc315809b00c6034440384090c520b8c31b82190bd1018e04d862b007e018c20480690412083c1f44069807e18ac04d80630812089c43682e3043217a41c983050c6e15542c989f90c3a1aa44d44063807e026c315880b043e088c10a85e9017621940a4851f10262064037810709821a3403184b901ee01a42a185470e1d041e2f4855d11161ab44d4406f807e026c315880b043e088c10a85e9017621940a4851f0c86157440c861d0d5a26a4329867d03ee064403786b3097e253c26a40bb8bd21d742f881b1020e043400580bb16591ab62f486a910ca17c4083810d001602ec2428af48d53147c24084d515ea022425f45f18bd218f43ae81b103fe06140b480bb03a5157608986ff10621f34222c4f704af12cc3ae40d1813618ac01f80d104ae102610a821f04462ae42f482f595761d7212bc62b01a227e433b809b007e089c270870d0d5a095c20782f50432083c47983f514210bd604d862b007e0b8c10485e90c9226e426a8297003e1222171c87910d9095e068809b0c5600fc12b8219041e2b0212bc0d10c562a442c783a70bce17a458b886c844f2c8c10c820f0bd20576418863681a318ac01f809b1016087c2f48223042a0344260868d00c6141425a406389b6135400f80bb091205a4031853102920642068c62b007e026c405821f0bd2204c1ed841f0446085440c87d505c6016c1c4845911b2237452a88a30f9e099c132822d045e092c38980d101ca089a068c2e30f9a15a43ae87690ed6165c259874109e60b6c20486e11579026e315809b100e00fc4fc85051091026e068809b0be200fa085c83702ba2a3a068c03f0a0a034207bc5e90eba01a443285470906111412b800a81a303dc315881307b620643ea809b007e0bd438984c10d1a12d442c86a9008e016444480d10226044408584210016117446d89db105e226c26d40d192821ec427a84f701a21574020863d0c321e5c0c848898faa107c51a88db11b2276c53d8409105e136c26a801f09120a5c29f87cd0c8606442fc8b1c905f16e42f482d70c7e18ec0e584f10262158c0c846a98faa0bd434786a901ae044c08e842114c51aa63ea87b109ea13dc452803b09161574020863b0c7a186420984d50a461174239853f11ba064447a8585094d1a3e17a8a3511be137e52f811d0813035c070883109ed0fb613e86bf0ef61aa21abc32d081109ce46d89db10320d5c1b883ed04e5118e0ff8205078a118a1abc8dd1476236c4ed85b90bd20b5c0e3819b03fe05540b6858502fd09ce2dc85e905ae18fc0e5816d02622b2204dc62b0136204c2f3893713f219dc444889c8137026c139803f0a0a06a2139c09b04e50aee26b84f10906213a139c03f01ee0bd402d838907b62bdc46e88a304ce08b413288df14be236c5168273023a14144fb824f0496036c15286bf0e91026e01f85050c56206401f80f705ea016c1c483db15ee237445182650492237c52f88d91472295446d871306ae026c30e82bb09be035c08e809709b613a432144df8d66002459e42bb8bd218ec05182bb01ae047204dc2f504ce08bc1158265049e092c2a7809a86af03dc315881907120f6c01f82f515ee236c46c8a5511ba228c389805b04ca0924133822f11be297c3e78a390fba15a431e863f0ed21dac39f87410e42230c04d861d0576035c089811102160474005809701460d5c26d802310990af60ed882f03a50aee34784f681370bd4133822f045a1f7420f82bb023a28ac04d86e10e910aee133822d04ca036c15a82bd05761d2425484de913b179c50686ab0d5a0e8444dc01f09a9222634b861d167103de01f850501ed21e63ae85d5157521be35f877b0f4103de315880b137a27e44fb88490dea1bc432f866110de03dc2f3833a90df18ac405896081ef00fc315880b1646016414d89f904e61b4c37a865501ee0bc64a3863681ef0bc459185b90bd20b5c2ea83e510de03dc30f855b0aae104c219846301ae04744a288b510a5118e0ff8463037521b640584750c92188c16b486b8b7217a41f2839090cb2adc32142fd85fa094a1abc09701460d5a42cc097014617a4543484f8c3e2a32139c62b007e025c0518272909b074c0ed84b3105f0efc0de4367919a246a148c0090522020c56a893504b30d9c12c482383fe08143ddc3c503751096212877f07711dd621787c28e632954398474984ce0994117846c8c9b29ac4d241a7952a27cc1d581a713c9149e2bb856d0a4e146c115864d106d1cc651c82c30f8209dc3bc86b68ddb08b411589e084bf1c7c36687a282730f6c22e88dd114628ec46c8a5511b628cc1c3817f030204e441b8a6d0a36219c29681670f46092c160829904bd04e611681391652097a11ec23d093e278a372c3bb04d1106e20d845e8ccf17cc333468f896e1aca333c4030f5d195e1c08a848c9b09ec14e44438886111c19940b1909a02c2317c2fd04a913960cc818f0ab605da147c9e507ca27cc14784e48c57144c01f461d8c9e29fa301c16d0c5e08122dec48500151686315862f0a451656391854f8efe1dec54e44e593ca29bc4f9872306721b3448344e18c9e193438644df8d7e) (q (ReplayFast.packedGroup 6 0x161401f805910160e2c0108215100e10843ea804500161bfc0128485127a13041558ac50ca6187c17c826f032625c433d86790cfa13e446e82cd147629841b7406981260114002806881270024010862b101620641c5803f042a01642c287d5100e108440983dd08b6237451d817f02b2055c54f881b0f9e228c02180630ed61da438f873f01261304066884113f60094155409385f2099413382550476224444c4009808600843158093001202ec2f484db09661d74321861f0a46052415e40bb8126001402180210c56201c40c880b00c601a437f8111017a02ec037861d15ea1984244865300ce14fc33e897f15aa2bc4144844c80d3010c01f8069019b18ac260868d150e27ec2f084888127010c31580930bd2136c25984b70eba002c321861f1279024e022803f017a016c04940bd808600843158813100e202c03189c904d21b9423f844c812718ac405881307ba018c02286ff008600fc0108215100e108440c87d505f20e2413788db11b2237446f8a3314f6228c52f826504ce092411482ab158a0a2c144800b08160034196833502960d042268af101ae047404c80bd09b6282c259875d032a05540f381c1012502f63ea85b90c7e2b240aa81e70127067c049888f04761c7c32c87a28127209c1288aa0808b010c031862b008a17a457a84db150e12dc3e3800a808b00fc01080e10c56202c1758043042a201c21088131032018c0498045017a01a602d8068817b18ac0218021007e130434684b5150e27ec4a085e115960452034c03f0c56202c010821505d6038440384211026024c46f8a5f023a028404c80631032010c46e88a311b2295446d8a3307ba0e24132824b01ca099c2dc82d704521514155839104ee196416186e108d9011646e88a311b2295417586d30dea0b0c13b82ab045203441204043807e1414034862b1016204c03180cf07ba24ec04b803f00420854403842110321f5437f81110176010c25a84c100b60be41c4804508ba07c4243858511b6237446f813313b628ec52f8b0f023a0364261404382221bfc03184f509aa126c0218661051a194a022c62b00d21bfc031893b022201bc4058813019e0f7404b803f00420854403842110321f5425a84b309820be41c4845d11b6236446e88df13b628e44518a5f04ca099c08e824901b22b545788277051211341a9816f06be02f427c80450c3e019c29140bd8052126c24c803b0ca6148c0ca86550a4a04c442581c303c60c0c33782550462226205dc2d70c76126427c406f8c7a1112034c62b1016204c03180cf07ba24ec0668097007e008410a880708421f5417580e108ba236c46f89db14be0474023805900b6141438984c10d1a12d441784d5091214c429f8069007a0642034c4f500820642010c62b1032018c01f806901760084067806e804302ec034862b103200fc010806f8a0a18ac57a81130dfe20c454384c10cc213e433d8696804300fc0378505007e008402c80bb00c624ec08680690c56202c111880710321bfc418893109ee209420984d1096a12cc33d84990982194c29182f90cbe26440f8406f807e1414315863d00c624ec05e880b10260f7405d881900420e2c01f82230faa1bfc03789311476104c46e845a817701a4315880b103200841c5803f0446201c3ea806305d6107c22f88dd114602ec0678106822f06c40e940bb8c56202c01f82eb103200841c582230faa201c20f845f11ba228c03480bb020f016428280e580c6136c54384b703b208a413389fe817718ac04b8063127600a4405803f05d62064010838b04461f54403841f08be237c52f88dd0f9e28ec02c8585103604740bf80db14da219c2b987690e86059a04dc54d0756170c2cf81c6811f000c14087c880df043c037820503fe0f140dd85210a3e164a037c56902aa01640bf40698c56204c40580630bd20b5c2ea863b00d201bc08380210c5620642c2803f00b2018c2f482d70baa18ec034806f1016204c1ee838b04461f540aa817f14762374230845b05f2104c134406f927605c405d40698c56202c40985e907ba18ec2f082d7004200fc11188070faa018c175841f08ba236446f8a5514be01bc03480e50dd60b0c13b82ab055a026c1a4817102e6102c1df83bb02ea045c047866909b107de3bd86a10f4101a601f862b00c6008440582230bd20b5c31f863b10260f7417587d5100e107c22e88df14be01bc46e87cf11ea28ec40c838b00b2161440d817f02aa1da43b5873d0e7e1c7c2b3848b094e11cc29589fb11ce130446a86e100d101be04b806f01ca016408e40218c560084031880b102607dc2ae820f8a0a00fa104c33f09a907de2f482d70baa18ec0b680bb020f026c1458289037607fc1668200817702f449d810d040a07fc22081ba804318ac03180bb0bd2033c57a84db01ee008415582ad0cd225c40338531029225fa07bc2570f9902ee315803f00c602ec28287cd0eba0a5c25984d509b6033419f40bb8c56202c403841f007e0bac10f881301262374451850500c618ac16b816d0c7618fc2f088131032202c01f806f013602ec56282290cd227ec26080d18712016c13340bb877a102c1a0834b1591026e15582ad0692102c1df83bb040101be49d84d3021e126452540698c5618ec4058807083e00fc175821f1026024c46e88a311b229541ee881900c6) (ReplayFast.packedGroup 6 0xa2e14b85e70516192459a851f0a6613543d380890d6212fa173c19f084607aa171c2d50fa10af60048321003e1c54000820f0249069e1f28063161e2a6a092c505005504863ac86210d2e191c32788ac805718944b082bd0c6d007e0048001041e0b74015832106320c3c18f80c707b2107c09086eb034e179c00f8637144a1f8c1c485f908b2236446e8a390f9e04943e041a7801200ac18781210dd60c8420f80c7063e0c6438a8001041e025c16e87dd01be2834069861503de03cc46c873109a62cca06fc7dd0dd6107c1ec838901be116443b86370c8e236c46c88dd0b720b5c4ed8a2d146628e43e7825f0b12018c10c888d0436183406841218056031c0048121061e0c8438a8001041e02344b080d9034e17e430c81730eb900ae2828001041e00ac0d342cd8cf62c520d3c5e712c218dc30f86190a4614cc29887a709aa1ac419d402b80121c54000820f005603664b0858b057a2ac2015c7d700121c54000820f012e0b744b08569057a18dc418861f0c32069c210875d0a46102402c838b0a6207c422f84d511ba237c25a8a3b11461f3c52f84c102fe099c1328769023a00ac0ac80110e7e038406c862e834f000410780090e2a258415e86370c3e20c42fc85690fae025c16e8317063a0c341138b23071a016c21780e10b2604744e2852510a6215c53d8a3b11461f3c0f581ed03020ac41338265140a055c008824f034d0af616b84d30c3e155c278401f8bce2ccc324863709aa162c00f85af07410a5e32282d70c420a362c3864685172c1c31b86490c42164a13fc05d162508de10d820b007d03ae07980eb01ca00fc116805d0e9108363f683db04d611841c5803e827727944c589f30f161c7c3ce41258ed61de438e87a6821b179c178873481bf0f643eb841f0712116446d8a2d00c6236451c89db0bf21f0c4d88743054a1b3444f80d10a4a082c55b40db84560e0c13340d18fae0c0c3e087c31362173c3bf87430c96072c09f8a8e8137107c02c858503e20e2c40d817f023a04dc04d80df01b629b205dc961046e02364b08637011a155c16b4001841e0024289832106320c3c09080c7018602dc527800101761c54506868b01a2041e280878d096a25dc4f5828c81a30f64110828b0c0e236451c8501083e1fa425a84f509ee126402089eb041a13543bc87930b5e101c24485310f7e06ec319873d00d61ddc1af844a819f176c3c787a6817b055405e816881770004004851306320c840638a4f024a048418780970fe6172438a8a0d0d1602ec28083d9044212d44a584f509ee169c02085f911b623844ed8a47039618e40988092817717243f9802907b2088414586070276236c47089db148e071c0e58639033604c42c0816901750006004851306320c8406383d90442293c05b831f02420c3c107809705ba1fe41c4846111b6236446e88e1145a29ec3e78a4700021c54067857f0ed21dac4f385010e3a1cf43fc8221138603442fc86310c5a18e44f585c70f4e1ebc3c881bf066a275439685510e8e259c0f4819f151d03464ef84f709f21f443c884d300821ebc06681bf065a1122067c0090e2a0b742898321018e088418c83d90ff20c7c1c4846111c2291c46e87cf11b228e446d8a2d13b6293c05b812502420c3c04b841f0afe088c280827f0ed21dac4f3856b01a226d44d7860b09a60104067400180120b742898321018e088418c83d90ff20c7c1c4846111c2291c46e87cf149e0494090830f041e025c2e482970e2a00042bf87690c721cf42fc87d113be13dc1e384b50bdd00061ec82210ff20e2423088db13b617240e58131145a018c4708a4711ba28ec46c8a55021a000431c85690ada160c2bb8871020d0a5e004851306320b7419080c704420f643fc831f0712118446d8a330b92097c04b830f145a018c4708a4711ba1f3c2bf827f0432223214ac79f0ec61cfc461428d8f4e1cbc39987ad037e2a241de87510d6e194a145c7e914690a060f68157132509ce1bc8b2484d31c54004425d8e3e1b340714257832225fc0bb42518b4a13c2120c7cf0ed108f61ed8aeb0b2108c658780d913c5088e2b7894284331c842bc876a841f1c6400441758bf21834321856911a1008601088c682e7107c10d858512010446502888c821f2c740c840e5853a0ad41304001838e066c0e580290bf218242fd80e503fe080c000827b02aa05a42098527057e0a7412e817e821b072c09880f301d6039431c85690b06041e0b4819081cb071c0cd80290bf218042fd81ff047a05a2071c22f0cb9034613f86390b8e2b5c37080ee819f033427185a109aa14fc2988190819b13dc0ff820509661eea05ec387120502ee0ff85f90c72024e2b48581032101a6020820480c709f435f82a0808b1b841f64043845e0a8a010c27b13c9002600489f90042083c37f403f8c5223a431b4021841e018c00489f90de21bd43308663007e0084067403f96861362010c063127600a404b862b001227e437a8655007e0ffc02d82e7109206a41138b230b0a0e3401080e3023a214c42b8a7b1476228c0c08a9f0562206c13381370476225c28d842f0c1e264a010c831021e023431b849905ad002601f85050086008431580690bd22bd426d84b3096e002400286610912009629f82bc8013018c021862b00d217a426d84b709662a1c57a88190012))))) (q (q (q (ReplayFast.packedGroup 6 0x16140bf81e107e6059a013c00905ba015c03b85e90bce0f7410f8af711ba228c107805b0712099c11480010e2a258416b86230baa17a42ad85570b12118c278882511ae01cc08484cf0262009a02bc0570222141403b880b02bb189431b411180ae01dc40580010222057426d8af50c9218dc25883e682bb015c03b880b000221b431b8939156d044602b8009061a0c7403b880b062e00041138b23012616140ae84db15ea12a42598111155e18dc2988aac822303843eb838d01462b3c42a828b021f170c30782ea80af141403b805700120b5c2f3831d10160256424812080af141403b85e70fae0b5c2a28009062e17a405183e50baa16e4186831d10160b741138b230c3e015c1c6809510da21dc2ad8557090e118c06b8945159e215442b89db145a228c3e781c700c61d240d18110812b015c3eb80a307ca10bc0708945159e215442989db145a28cc52a81cb04be04dc51586e7034d01de08780770a0209a203bc501021e01dc04a85dd05aa17cc0048513061e065450687150e3212d44bb862d1296273c3ca87d10aae11241af8756821f1404289819500121c5403b8001042e0024000809503c617cc57a86610a260c7c34b8679032a0c3c38c871513860bc403b84db056a19ac1c484730ff215fc16e826f11ba28ec45188f50f9e1dac38e87af0cce0fc408781bd03d201740bf890902b6129c47881e083d32cfc0e98127028a260a087c10f1446111c0c989dd1415065600485130641041e15e8af4812b002438a871900ee144c1908319012a28340838501032906fe1328267049e08bc4f94195812a1a143458a0d00121c54000826913f612d429b85f5091214840028250812b0024289832106320c7c18787150e3201dc00082dd03c614041c487f90afe0f64110846111ba1f3c3b5871d019e1da447a88a31476025426d8af50f4e1ebc25b84730cc21e4434b81bf0cd60cb419a83410696065402e817f04e609942538551049a12543a9874e832b0e242bf87f907b2088423088dd0f9e1da439e89c30ed6238452388a311b229ec46d8a2d167e043c22487d10bf218b431c85230a62120c0ca800b02aa00a40f681e901ce067c0e089e701ca27543a386ec812b0e242bf87f907b2088423088dd0f9e1da439e876b114628ec2dc89eb012a151431687d113be1e4417c805d153e06040f08267026e25a411788e50e590be61c4857f0ff20f64110846111ba1f3c3b4876b1146236c4ed810f0bfe11241a982f900aa013c18281cb038a02743418a6d0e4a0eaa182c52d067a282217cc26504ce0934127822d04561d3c3418969038a14b446541e38012144c38a850103c5089620b824b0589078e004832100ee00040f18217842e089408741e380120c8418f83890afe0c641ed87f3061e01dc16e8af711b623745168a3b11461f3c3b58219140a1da439181e300ba06040bf826504ce0d6c2a8824d049e08b43a7896910ba24140018143013a018a0f1c00906421fcc18f838905ba0c641ed8af711ba1f3c10c857f061e01dc000810f03c60bc4503812701ae260c006814505f2213426d42f980120b7403b857f0fe60e241ed8af711ba1f3c10c81e3083a236452a88db146616e42ee80950a8a17fc4a6410f821e252a0f1c3890fe60f6c57b88dd0f9e1da44708a470b9218e42a58a0511b2295446d8a33145a276c20e85ff12160eac4a886a303c6253416280a7049e069a0f1c0e701da078c53680a7038d0ad62d685b313bd09a600083ae80ef002403b8513061d03c6078824d058901de280807683370e241ed845911ba1f3c5028219113d043e4ec84b7140d01de03b8001150e283403b800109b612a410780930a260024190831907b6107c18f87db05ba0e242bf845911b6237447080450f9e291c4688219140a17f42dd889f05f218e2049c00115ea136c54384b30126199429e810f0e722832087c093065e0d343cc87ac81271e9c19587ae80ef000400485b90a260c8418c87e9083e285403b80930be617b41108a3511b2238453d8a470e2a283434589fb096a12244da80050046006c31c87b10ad2160406b810f0205024e03b851300120c8418c8a150fd216e40008269141a1a2c34289fb096a14dc2448093000a17d4290825080ef144c00483210632285420f87e9063e000416e838908b2236c46c88dd11c2295451d88a30f9e291c2bf87690e860c142f989eb044202542fc860b0f721ef408182c904ce0994117822d045609345158a67056a27640b68a0703fe01dc0cd83b901d50c16004831f06420e2418c8a150fd20b7422c88dd0f9e15fc3b487430446236c51985b90002097c10c83910d7e04442fe889f012a0be63698217044a2cfc4ec42bd857a148c2418481145e002a049c41f136a136448f80d70246040c4c1821704d6008c46c88e114f6291c0f6863902aa024a178c0f9125d0bae3be81a10b4509462ee849d04a102562dc8a1501290b2602389d8857b125c24c85bd0ca50a2e42a8857008a1f3c46841258efe1df40fe40eb84ce099412686ec803f0b243e84001857a007c00487150002083c04b82dd052e00ac14587ed024a0c64187831f018e0f6c1c48121046e2bdc16b88db11b223745838637144a276c5168a7b1476228c3e7805d0bf218a40bf876b00c603ac17382b1161e2c42092c20f0002002400f87150249) (q (ReplayFast.packedGroup 6 0x271453d8a55147207ac0788abf058a1f0c0d0819d049e1d344d58969120a000c366847d0e4e038a02cc38704cd0146282805080a718dc029864880a3014400f826880a31414012c01f00ee0b5c2c3881912c1007e03b800100a2009400f8b3515e9007e00f805100ee009400084db15ea016431b8649126614c455b401f804a014403b815d0012007c18f807700a2009443f805d144a0c841c4830f06320b743f18093083e0f6c22c88dd11461f3c3b4873f04ce08b402d86370bf220c40cd821100f61b84149405b804a01440498077003e21fc0048321061e05cc2fc8636804b0144004801f063e0c841c4830f063201dc16e85b90bce17a416b85d5142a1fb42a2802500b608dc3108af700ae236c46c88dd00ba16144ed8a3b11461f3c243865704ca09cc0f0849f049a25a44b788370f92232c04781a3082a1e0c423405b8fda0e2420f86eb08b2236c46c88dd146629543e7825f01e2086444f85f90c2a183402b805d0b0a086c06f809d0271009603b82d70bce0144004801f063e025403b85e90012007c19080510baa0b5c30f80570436161418f805d0a8a179c3f68319142a16e41c4830f05ba107c22c88db11b223745198a391476228c3e7825f02e60994139876905061ef4126824f10d611ec01240578eba191a028c009003e0c7c1908389061e0c6403b800105ba1f544038813083e0f6c22c88db11ba1f3c10c805109b62bd42548473008a097402b86eb02ea227a02bc009003e0c3c03b8813100e0c8418c83db0faa0b7418f8389083e116446d800100a2136c254804511ba228c02b805d0a2e06fa02bc0770002136c25984b7140e1d7432184e9024d0146004801f063e1f5403b881306420e2418c83db05ba0c3c403841f08b223743e782190446236c51988e30b72097c14a80510dd6227c30683ab10de1bac2798a95091e093c489405180ee204c004801f06420c641ed87d505ba0c7c1c4830f100e107c22c88db146616e412f863b0c7e175416b85e911ba1f3c11188a311b2295451689db0e2e000402884d909ee13c406b81230206260c07c85630416003401182bd1456064434e86e700ba016a028c0770bd2002400f831f06420e2440387d50632204c1ed82dd061e107c22c88dd0f9e088c4518a3b11b612a4022805100ba161410d890104ca09cc0bf81bf0506093402b40518012007c18780771026201c190831907b61f5416e831f0712107c22c88db0952011425b8a330b72097c2f488dd0f9e236452a8001140e2764093805101ae260c54a800d0dce28aa039c09d033a071a02dc4870e9202740d340598c6e19242d6875c803f141400f405790d2059a024c06315560a8413d813a804f00f4005402590ce28140bf85c50a9a059a00fc027003e00044ff401f80e6009c02486ff041e016c02b8059042a0024422807700020b7426d8af5150e12dc25984730cc20af401286970cd619e400f807b8b0a0e243f683db0b22237451d88a311ea1f3c158817f0302099c253821902ae004419c8143092a23bc42f4073804e012437f820f00b20024422805700ee000416e84db15ea2a1c25b84b30cc20af434b867900e6007e0498625003e294a039c0a307b2016c10a83890fda164411e88db11ba035c06e89db11461f3c57382670432088c1168230804b1d74321861f004a148a02cc0490dfe009c03b80011062044c27c84f7096a12dc25981068093015c1c480270002002416e832315ea136c25b8049042a107402c820f00e609bc22b87ed079e28743d6865f0a7a1ce41a783cb055d01ce000807700b6038426d84b315ea2a1c25b82bd00120b7446c88dd11be29ec52a88a314be0994133811d049a003c058807d00f60b0c0f586d30bf213e43208661022a14c4002848880b301dc000802715ea083c02c809316690166013800900ae000403b820f00b60124070821509b612cc2548a8715ea0e2416e83dd0fda118446d88dd11be228c3e78a5f04ca04741268099014229b402888490c4a1cac33086790d2d014610c8223021e0eaa024c077004e20c41078636804f009c03b82d70a8a015c2f4821f0bce1fb41ee85b900120b7403983090626038413580a311b6237446f89db145a28cc3e78a5f161e071c0e58063023a067c0ce805900a2012425184a5060a0a3c4f287610f3e262c39f878a80e7009c03b82d70a8a015c2f4821f0bce1fb41ee800905ba0e2457b88db11ba276c45187cf00e62114051805b04ce086411e822d01ba08c2039c05700120b7403b85e90bce0f7410f8af711be297c46e87cf114628ec46c8a7b07120b5c01385450fda038420e805b04ca09cc10c811d049a026405089e514da25b443383ab034207ac0f3860f02ca16140f0403f8c460d8a013c505041e015c03b85e9043e179c00482dd004e0c2418980a300e600fc424820d00b2130446f84b509bd01ce107802700ee17a4004831301460c2416b862300ae087c2f387ed07ba16e416e8a3511b6276c51981cb04be04c403986d3098209c425a868f09e201642b18557032101ce1ee80a30fda087c51a88db145a018c46f8a5f11ba28ec46c8a3913b6107c068809b06c5009e03b82d70c46083c01386ff022613e42ab8960804f015c00482dd00ee17a42f383dd043e2bdc46e87cf114628ec1c482d7041e15143f6805b04ca09cc1268027007e) (ReplayFast.packedGroup 6 0x290219fc387071a25aa199c3670c2d006e0008511003612dc00089cd04120ccc19bc69912d50cce5278a0b003612dc50389cd070e000417d800b001a12d42758a4f008e1b4c2f385e90fe2086c1ee846111ba237c51d88a312b2099c13287110d921ae43298655000204ac18082b3049e2354447823b0cae15a42c2880512c10cb63888a4303dd006e00085110035014600087f50fde1f943fd80510e5e1c0200dca4f09b61784527801b067e136200dc01b09b10ca601a803b1495033e00087f10fee1cbc067428f851e237a104c329013a147c25980c30a420b5c10443298966148400084db0a220b5a18ec38703c628f40c043058d4e1e2a14cc24d08da20dc3c0851a8507055c52e40a7845a029c18e849e82ef06840bb41c592ea1f0a0a0c305012a067c3c58987119a1c9c49640e387ca276c51987a30aea1e8412f872313e62a5441a898902821e2c1db81c481c3038419080e30a221c1a09cc097023b035c09340e381420384071832081c30a641d380e1023a11c41a5828302710386070829981421c1a070c0e1050702842c740e1823a29d41d38471077610ec229836b01c204e43bb865f0a821cec54b8a8a84431cb44858964829b106453740cf813a1ff406780010bce0534281816b8bce2602075c22b01d5014602887fd019e05aa0d8c24b06ee296c0b7416b8142162a075c3810442195a028c0eb00021ff40b587770abe0a0c3c883eb086a01443e586770ca503ae3fe875505aa2b64075416b8ffa0e943bb82d50d1227ac0a6c78d0f4d03760d883290eba148c0cc8197029a05ac06e81b5066506c619481b105310cae340849c85331d7414c8522865305b42c4819686470bac0ea431d94060a8a18bc64b0e862a3a189c2871156192a184c0a110150be639b8b190c910bae2ec84550a45004e1168479002509be3f1826e844f0ca4125822684670e04119826685a7143400041e78fc607820d5c1e7076a06aa15ec9e511510ad62e886d10f41009e2e88026855f0f7c15142ab8e82184c3e1429d8e860d543b4429b8d8a1c4214cc149033106ae0f381ab03d907f609b813503f90a5625a84d48527147449341ab8c1e06aa147c9590e2109860d0860f03d506f63a0826081230f2404881bc851716d40de428585562b14144840a8507193c328869484d7179c4078b3109b509a62e185cf1215098e1bd8385118d0986309815b0f8619340f6423d925220dc47c823d0a35094635c86d50e2108f6257810e8223242c08842378476225c32542318562242a10fc8d508da223c10f4227857e0b14352828484431c14439421f84ca098c19b823a827f0fbc19940318ce600c4540413d8396071c0d0819d033e0eac09f813d154e11b421482c4843b0e241c3858e842f141c27f800080871b1402142158a9619b454d409b8efe0f4c04d8aaa841f0e7c095420d8c32176432141e99062191a0f1c38708c107861c5845e839f0c7c3af41cd864204b20dcc103025903d607a88da822f176408b41a78f9e2372002c005073e2cb20d2c145000e0014503839f09ca076c0e88331034716ac0de419b818a0ab20cac983024d05de0cf890b13161e2a0bac8c70dda279405482a282e70c6441f412395d211c41af812282df0ddc21b4111885a0442091c3c308a5021e0cf812281070aa456287a9010e0f2a013c6d107ca050a00ec199032e020c00e802682cb0f3c1fa83f906a61b440a14153825602cc57e4143854e1e842ca87a282771b2c35e864a82730e9c2388ac9033200dc070836902ee0d34568412387a2071a08ec3a708dd0456190829a8223109c46340e5862e202450740b5943e030405a80e502de002a084c70109d6121426c40eb93d61eba072c18f032e14d41a5801d02a6073a071c50b0a062c8a070c47108de0eec1b4833281bf15bc2468741119d037600581b902d1034e40288e90c89034610581e714fa288205fc8190c9102c605a8aee814701b43d640a18a1202762888000804309e4010409b8f4202664588996812b071422e888511c1024e4ef86b1139d01b62ef807b00d9023e51481fe80f7143428a800080db100c1a9840507fa073c0e683f1079e02cc05f839f018e281c0b78191031e0dc41cb836106ca0e541af808f00da01ec27e809280f71c2c03d830f11162c1416940938a161bfc03d406d81320bbc2b48029012e0254036806b08b2236c46c88dd145a295445187cf0126039c3b580e513ce08b4376827905820a84360846c81270bbc22c88dd0f9e228c46c8a5511b628b42b482c30ed609e413d89e70125025604b80d713d2025404cc7d50ff21f8c5834095883a0bbc22c88db11b223745168a5511460b0c162827904f6093c15286cf012728ac02a80ea811f15a41e780970da6142c04787ff0f961e3c284875c811f1b4c285807b05de00a43f186e70dc2107c37584591306236c46e806b145a228c3e782a50d9e1da454a864b0f6e023c15b829904c1023e516829d045a08ac41b8aa7034a0ee203dc70b061e2bc203bc3ad068e1eba02dc8310405014639787a8804b024410e401f902e2ba2004c7e3084209ba001c37904961d0c1ae400180ee007c40c800300022ccc26d400380ee007c40c829700ee17a400480510642007c40c80d304160b5c2a285e7061e107418f831905ba1f7401281ef0dd603cc30a88db11b2))) (q (ReplayFast.packedGroup 6 0x5f613889488063252400d8127032a0034018817d046900c606b8307083e000436f831105ba1f9c25984e90412190c2b4875d0b1608441c581bd03c2236446e88df14f629543e78959058a0b0c3b4829b053a09ec13e86710c960bf401880bb10f600bc0d54209860e107c00086df06220b743f38208846b0aec49f84f082fb049c07f8949060e107c00086df06220b743f384ed02fa08262f385e9041602f20bec2cd0c8505c62c288d0817700043f382dd06220c1c36f80ba825312cc30c84f6823f006c07c8234803719dc00d411d86362522086c5e9018e205c1fe8051155e076c29a884e8213203c0be40bd8d920f6c52287108177000410d841f07b2117446f89590e221aec362864b1072235447388dd0f9e23d451d88d914aa16141c5881b0ed21dac3a1852b094e01740268253106e09ec160406980020f94364871112aa254c4ab8a2d14721f3c3c28068813b25ac38386190baa18da034c06907ca00043648a3314a210bc2c282ab0aea0eac48588fb04c612b402288d080d30f940cf8279084901462f388170c6d006e0008511003602ec5118103041220c409380b7104601a400d80bb1446040c09380c907b2293c16882dd1062023410480510da600040b4804102e2086c1d882d70c8615a42c5838b08c2237446f8a3b12b202f438883070d920acc40040698176040c00d800105a2049c1858a4f013a20c409e808d0566119403483b081770004288810d0036000412a8129023a006c08682550252000408f820900a21b4c05d812f032a049c18a830b01ae13ac26d85b905ae179c2a283e50d920ea408440bb8036043412a81290002047c10480510da6025c0618a4f0192260c014812d069e0c2c388895512a628b45198a39027a0acc21782ab0d3a02ec40b83e5054615d43c281df845a08f209ec6250e6e0232094c31b025e293c53c80c8823f0434104809d12d5047617982e9019204a2086c09d003604742f381df023a179c12a810d041201443698001012e032409e823f0b16203c08f86410d560a54427853d0f4d08fe17b820b07b2108422e88df12b21c4435d88db145a010c46e87cf1146236451c89db05560e2411f860f052e2b5c4468763094a036c11042978af22bec294828f8a5a072a11fc2f704160f64210845d11be256438886bb11b628b402188dd0f9e236451c89db0f8226c40b58a9501de26242bc878915f614a4043413d84aa08240868001018604742f3813d0566193c3558295091214f43d38693101d070e3e080ef02d706842cc81c6827b082c02880c907b2108400082f708ba237c4ac88dd0f9e28ec46d89db149e00a40618983012e1b4c38188bd060e195456e811f0b0a0e2c388881b0ed61da435d873f152a27cc4b189e5033a01cc0e1813513a5047e407816a823b0954086820900a21b4c000811d023e032208ec10d08420824028801b0da6000410583dd051e08fc17d81ef11b2237c52a89590e2209443618129023a236a094c105060204a208ec9db0002006c36982b30c9e12d454384d90b72178416b84890a8a003408e82c50586093c2368a9500fa04f211fc01b000227bc18882b302521abc11f8982851f043410480510da6000408fc2f70d920cb2086c255021a000438482ed0412014400d86d3023e0a3c0ae42558036031c2f481df824e13ac26d415d883a0bb41058a20823f000436480c9032a042409340cf900a0a5a028c00100a204443f380cf0e0104463ea800112d61fac3ef85e702b9006e1048001003600d401d809d023e04440ef86250fce1f7c4b541df8faa00041d88653019e25ac31b87eb0bcd033e00087e7019d047e04e88310595044619c801b00c200d404e83410412017c19f8001007600a402386d3058e044419483b10ca60d2432a8337023e0acc20e845f11ba237c51d88a312b21c441a68047030200041a081df046e1ae4086c8010219077e192812a823f1b4c384842108be236446e88df147228ec45189590f861f040b782650e2219c434f82551072192a088c2c70672006c0308035013a0d04104805f067e000402386d309ce213c31285250bc2136c04b80c9018e081c07581df12d60d3c388895512ba254c4ed811f114e28e41588267045e0c7418183e5161e04421a7c0010d920c7640b80ba83bf081c075800108420f6422f831d11b6236446e88df0266276c5168a7b147228ec45189590502010c3e187c102fe099438881df0ce21a7c36481c711aa166448c85d2858f006c0308035013a0d04000805f04121b4c2b48585069e139c42785e109b60324063820712c225ac40782c70d920a3a1a7c01b00be16142b4809d007600dc1a743398036027402f803b006e17e416583390ad216141a7c64312c20b5c3b785668597006c01d80350762027401b82090002118c10280c70bd204ac165863705661f1219cc01b007600d42fc83b10ca60ca4030809d0412017c0238349066e19542fc8341067e0004369834d02560d3c180841d08be236446e88df14aa28ec4ac817f03021c440f282c30d42228c11bc26504ce093c19c8011046d0d3e00086d3064a1c24307842108be237446f8a3b0f9e25640c087110d921aec1358a8311190d3600084d30c861a642c543378036018404e8209066e00021a4c0010422081c06385e9025618dc18582b30e6d0d0600082dd05e6) (q (ReplayFast.packedGroup 6 0x1f427c407f8036010c094802b0c4a2b9c08f84f700fb12d408340698002010401787f104360f74037800503c6237451d805d070e006c02181291062047c32188230ad22982018c01b008604a4020802f07ba00043f8802b00de00142a282d700d200c441882c9024e047c3218a07104615a410e81e302aa28fa018c02f0a8a0b5c034804300820f7400087f1005601bc002803100a30e1c02e81e30ae2056c51f4043808200bc1ee80010fe200ac037800501ae040c4c1810501de082c0ae800d11b6236446f89db145a28cc53d8a5512b2023403f86df0db601f428c803300a2067c0ce8043106e2634325878b0d861e82028c20b00a20342021c19f033a070441b89e50c961b0c02180948067013c1268163092600ca04ac98b11521e2c113879d0e52231a03ec001020a0014037802b008200bc3f883dd01ae040c4c180ef0416057446d89db11b2295446f895900fe1b6c36f808d14f628cc006807d0b86173c1348333131627cc0f682e703d61e2c361819d0f3a189c38f80d280fb0004082800500de00ac020802f0fe20f7406b8103130603bc105815d11b6276c46c8a5511be256403f86db0dbe023446e88a3147628cc006807d033a025436486c3163e087c02789e4812b06740d0819f04160f743d187a102ee05042bd838704fd01f60828001000a01bc0158041005e1fc41ee80d70206260c077820b02ba236c4ed88d914aa237c4ac807f0dbe29ec51981eb012a01f43d187a10a5a1674199407d805e040c1058001008204140ae88db13b60f740e387f100de03bc04a88d914f6035c0f580050056260c52a88df12b201fc36f808d1466003436486c3163e214448e80af0c2e01f42ce82bf108e1e7c19e8b0080ff0004046800d0e220b0c16286c3049e11b403f893d13e6067403e854504d2071a046c6d70d721c4203fc4b30baa136a017c001005e0272037c00500020ba4082834080d3006c10d820b10fe040c03787cc80830014000802b0d3209aa018c12700be282a015c0c900560f64002800105e6293c01480c3130602dc04b801b0082082c01880cf01b21f9c210880f144202f436488db11b21b6436a89db145a29ec02182a1054627cc11689e5033a01cc03f80d104d201462a681ea809b18940464031800200be34c80048057006c0618983025202dc5278111013a04f4020802b0062179c0288817005e0a54427853112c100c6185842f00021b7c00280c905e6293c014809707ca1b244f6895512a628b45198a390f0a018c15185750556077a017c0c3130604f42f38051102e213c4b085310a660cea015c01b149e030c4c180b7008204f404e81290222001400080c905e62b74096803b007213d427c84b509a2134c42786b30dbe01a440b833b0a662582002c005063600ac05d811d14f2293a015c005018e0472002c0010a2202ec00080310c4a033c08f87f7139a023401782ed07b61b2401580c70bd2288c09381950c86107407f800d0ad203340028459009a236c46e88df0e3e28b43e789590ed21c4433686d7015a192c13d889704720a7a056c0010dae1b6c58f864b10a2225c0568239054500161b8838b034a00140a2875d03660d5c272404d8fee0132066c7f706fe1c8c026c459034e275a015c0310c4a047c4e6802f017600ac02640bb81920c444a4404d8036040c0208a4f024d00be0828307025900ae0188625023e273405d808d00020bdc07b8a2111ba1f3c51d88d914aa29ec46d8a33145a276c06686c907b2033c3fb87850dae1b6c01580d713060034026817d02c20dd41bf81ab005e09e45538a8f152a263438f825f0f3a16643c5402f85ee288446c8a5514f6236c51686c907b21fdc15082bf005e07b4068859f0382038a0d5c02105fa0afa0b0c6db0dae1b2417b8a2111b628b41ec878511ba1f3c3fb8a0502c220ca0beca330aea15a42b786430b721e8407181770b3a07aa0b0c6db0dae1fdc1ec86c905ee288446d8a330aea23743e788d914f628b44eb8769140a1c8c3258a95112e08e414f8279154e10640b0821503420342026c7f70b0a0e2c5028b1f13ca01340ab817e8057000406686db0c4a023436483d905ee02ec06787f70036049c27b8097149e00ac2698b0f0052190c024856900de0e2c40d40f78062189408f89cd003603bc093812d149e0c1c20e804081df040c20e8104819b0004312808d0d920f6417b80bb019e1fdc00d8711017a25544ae84131466238c230837107160334583864300de040c2d38104819b02342dc82d711d218fc3d081970ef215943e940bb8036082c10d894b01ee134c4ec408d9002179c31b4031803600043f38031012e030c52780b70192031c4c182f714f20f6418386df083e010410585a711b6236446f89db145a28e44ac808d09f217e442787c10a4a05ac07780d9017a203a046c031018e032400087e7149e29e4183801b016e030c4c180410b4e237c4ac88d91472236c51689db0416107c36f812907b20bdc04b848b0932148c292808d0bf21f040b580bb12c2033440780ef853603ba066c7e70416107c36f82f7017902ee183841f00021b7c3ae858b136202ea046c031149e126416b848b018e032400087e714f20c1c00d80b70186260c02085a711ba1f3c094808d0c8615a4037858b07162c0c05d4041904a20c402080cc806305f409380310205) (ReplayFast.packedGroup 6 0x260c095808901b602642fc86471496162424e409985be10bc3ba87c106061cfc3a1877b0e422a5404c8aa681b70b7c4d089a7134628cc4538273001502d603f830900f60c844fc82ff09c2036c1d18691073202d409740db80f6001403f8309064227e433b869701c1032e17c88fd0b120baa052c47704b9023e0508069071d023651689db03960a8c098822906a1008e0468022804f0c341f4400580f6001200ec2f50c91002e1f2810d0ba200740134005800a002a00ec3910e7e093c24889108017002c0a78321019610e405080a5011e0b6400e408f8872002c0a7880b064211c41a580a5039a2bf404280db011e2b2206dc1f90312191a065c3210016053c184846e81731484411406b8b6e16bc100402f8c9e230200ec1f5005e27a2005c0b900d611a4050880b00160504219832f019620c402d8603040a06dc00e80dc8197002c050806b0a0e202a035c00b0282028421980cb00160284035843308d605040508125040902e60058141014210cc05c8ae901970efc10b805a817302e40b680a11016002c0a084330196016c0db875d01ed032e050880b0a0e002a05cc0a100160504219820500d7085c418401d831203da005c0a1028620c40a2880b001613f4065400b8142050c4188629028a202c36e87070faa042455b85251452050400e843307660b7418d831508d20c2c1f2810d0e2225544ae895312ae276c5168a33114e29440058047140e09cc06d81b5151e01ac28d81550171002e1f2810d0f0a065c0cc812702aa05a40988097149e000c00585d1035a07220a2c0a1028628a455b81410866051403581b5140e064429d8648828b0504219814508de061c096414582860284514862310620c8432484fd05ad04260508109028710cc0a08203014206dc3ae86470866050410180a1036e0cbc0da8a0701ba11a457e414180f604f60348102825301fc40541258316191a00ec0a108660cc41fa81af024a1bdc101816d05d60c8c0eb8183030a0072092cab70c460524191411f8cf21d6a04cc10d07c22a9404c87a2822f2c04132411182261bfc597410d8da21b240004109902e2adc51485e30c91041e15e828681ef143c10b82d70f99022e1008205011606ea043c087038e072c0d081fc811b07544e0808c81df09e420a82c281c70f7c1be82ef08c205ec00540df85a601f2034c07f00d10366227833108a1034e0b283fc81a31f5c0a140cf85be1d22028c21100a1033616f81be81931f5c4684035806a051a063c2070501004e02a8012818726b4000403381da00ca05ec3e5056902ee2ab88428173184406f40038856000a05bc2e5044902be3288290803b0b6400e40ad8e6e181204eca2715a502361e68a7280ff01ec002407d80d2014a03cc3d7149901be2c78646800b02842858503000901a627d800080a70c640d4404d863204ba021c8050c52191a020c7cb03f6277a017c14b031d00b602987350bae162a011c5df004500ae5548a03010d008e20187aa8037012c0768157049a20a2007c3df026a072a005c22b055d001e31682e2800b006c00780c7000e189408f800b000a003c2f480070c4a190c31b8737043a15a40268001019e1fac063806f004604c40a2801700ba288c093821101de02e2011c007001e17a4312811f018e008c015802f09b500ae00785e9000e189432180c70036040c08b84f90aae148a011c00f018e147428f893c800f003c2f480c70056008c4278831005a001c0a8848300d100b600780c700360bc400780c7032a011c4c1802b021a008c4188421109e04242f4806f0036281c016821110b600ba011c00f018e006c08f80230017260c0058195007613e2011c041023e003c08685e9018e00140008043020a01e40978325080a2bd401181da80f317a44a7801700d300bc26b4043823e003c2f480c70036049c27b8017005d010600785e9018e006c0818b41144500ae00785e9018e006c000802b020620c451181290256047c27c86370c8600ec2c5800b1042005c23381da8057003c2f480c709b6003c2f4802b130603e40638213005d00ae00785e9018e006c093802b023e13dc27c802f0076005c005402b801e031c093801b0bd2213c015802d14d200ba018c21108bd00be0ed81d3077e0a2a016c4f509ae00ec241800a8057003c063801b05e1003e00d802b0086003c0938a07096e2502007c0310036010c0948041005e0f7400087f1005601bc002821b070e01740f188dd1476025400785e105ae213c08f84f709f212a425a84990ac2125c2b1800b0ca6003432a8823005a1cac34c8804805b0e1c3f8821b07ba078c46e88a304ce08a413288df12b2236c51982510842043c28d890b112e02344f980bd049e08ec18083350509003e017821b000a0e1c02e800100821fc41ee806f03c6237451d80951146099413388df12b2236453d88db13b600c4034807f0842094403e8b0f04c2003c03c802d047901f60378041000200bc3f8821b07ba00140f188df12b201fc1288069070e017446e8a3b012a1f3c45188d91472236c51980310036010c094802b02e201f204ac57b026e060203ec0010fe20014128842100ba0e1c132801b121601f42fc808d0f860d6433889aa811b0e1c132824904ce1fc436f86d913e61b0c119822f0cb60c043ce8af115aa04941448353089901f600d811f09ee)))) (q (q (ReplayFast.packedGroup 6 0x5c418807f00c102160508131002e02ac065810d010a10bc045820b05c2169c06e88db11b2276c5168a331472072c03181130f4601e429680110cb608e444788951126235452c883512c61b9c15580d50e35022e097807f01bd02160658123012e021403f8687011604a4038408580fe0602030c107025601c400a8061010a022454981ff022e292a07cc107009a0184093812d01f20412026c04d00e203fc096411d80c204b2045c20b0115037e40589bc8197005c1ed83e5025e047403a812d024e03fc0384017814201fc00b881901bd006e00d819d13c901ee03d80ca816301ec058405380f6014a08ec07b0239066603d81ce832f01ec107419580f606e20b9c07b02e5045603d8114832301ec4c1418980f62b720b0c07b158d055603d8af2828701ec53b40ff80f603fa07ec07b01f9040e03d810281f701ec07d413d80f627a209dc07b062104be03d831a80c301ec030412d80f60e7a095c07b0ebd04a603d8690824f01ec4e6412380f60c1a083c07b063d041603d812a820301ec18a40f980f603e207ac07b061d034603d89d0818b01ec18c40c180f60c82059c07b0b19027603d830a812f01ec082409180f6040203ac07b016501c603d812c809b01ec0974019824e1c4200bc0a100f6005c00c807f027a01d200cc07b002e01c400c821b00fe0c6453b401980f601c400c841f07ba04c400b807f06322bcc4158a77008e0e24172858508b607c404088db11ba28cc4518161158608dc0a180d0803301ec03880170602006410d8a76803301ec00c801702020c04098807107ba01fc579882b0256019c1c4809701622adc22d803701ea07fa00cc071002e01fc03d810106022bcc095806701622adc01b88ec802f028403d807f0632030403d809d00fe03140268075063201c408380d900d201ec2c282110716011c5768983139a005c00c819305ca2d1404888dd12e228ec45187cf021f05fc132876902aa2b82083c09d00fb01a403e409180f6031450d81d103b61764048409d80f601fc18c809d018301a441f409d80e2082c1ee808b88420e2c22d88db11ba1f3c2c28a3313b604c42b9818f0ed61da41c887230e7e050c09d8a8f02e2026c083810e80fb01ec0628301023101c6050807d07f2022c0948070811701ec03e83f9062a01fc405819b0246027203ec07b062a001403f880b00fa06445798067156e11d431b85930a42059203ec07b00fe202c03e807b000a081c03f8315101627e43698677026203042c28189071a017434b80e5090e19543278663031610bc2078aed03b2022c43e8881110a28e43e7899906061da43b58b0d0c1e050c279418b80d227da0c4c0690315022e03d82070262025c0588029011501c603d80c5062a01c4574843906862b12060c0a100f606241e78315000a03040c8807f10162bcc4158ae913f219dc34b811b0866193c3318a56832301ec18a87070df5063e1bd8b0a818301ec0c483cf062a01fc184847102460ab415480c104da0d0c122418b80f60f8c571811c813b01ec062831508e22ba453a8431013a0d141a181d10486068a08cc07b023106261e7807b062a01fc184817b13f211c453a82cf06860aa20bdc30915d1045e2b1832a822704340bd411182620f74045405b821a0f6c4508acd08b208ac46d88dd145a228c0318aab022d009637f8831022613dc186843d0222016c35a80248127201c3148849157218dc17585590aae024c45640818fc602043a1824111b9061e4038ab28307053c485418186121be208fc9df0ee6047a01ec203007a08020bec819158105ee1ed82a282ef023446d403d807a0db20bac30515321c6a09fc1370afa0602009c401027d00060098000814b0294000406580ca000205ec0bd000102ee05d800082db05d400040d381a60002068c0d1000104ee09d8000802b00540004169954a00020b2c5f70001058e0f9800082c30a9c000415d899a00020abc5cd0001054e2e5800082a31314000414f8b8200020a5c5bf0001027e04f8000829311dc000414789560002054c0a9000102ae0558000828b1b3c00041438d7a00020a0c6c1000104e626380008263174400041278d8e0002092c5eb0c6d042640c858f03d1032622c81a70191041e00084c909960e4207bc9f311aa21a44af8167064e0d6c3b3401d803a00fc17540ef8e7e0c5a072c2b110ea15ca070c19f033a041a06ecb0f13fa294206dc5210a3e164c10640cb821a03bc09c8aaa80630e1c018400180fe000205fc46f07d6157a035c06b146102d61258aa28117071c0e58b0f048d012e126804b04c901ae100806b079a022a04dc3d5033e071a04cc813007e20ec00e408f8b1e02fa009c0a9002502061b9841a80cb02a41cd40278102166c4f1400b804e099c005826480bf1de44ef4035884627c2013c3811641002e1178b00800b001403d80e100fe0c24050832113f2017c00580271566032c0a98065025e0e7c20783a3006901962078690801701ec002807f0642017c18489f901c2023c086800b0fae01a4424405f80fe01ec07280b502e5002e03f8001011e1744002830900f60c8405089f90cee1b4c0708069137a05cc42486ff0dea0f94055842f05be026c32a805f025a035c4c184ef001a21dc02b80e90b2e22dc45c8a2d14661f3c031800b06f2032202fc0ab0ba2011c0328a0700be) (q (ReplayFast.packedGroup 6 0x1a4001802d0062009c01987e70fba01d4041802f002e207410d83d901560e1c172841f08ae236c46c88dd145a29ec51d88a3006e017404a80010076184c307890b019900ee02e803b019d000609980008073017417280b4804f00c401680030faa1f7c3f187d70182020c01c804500a2009c06a89f9079e0ff456c86f50de202ac103808b06a6195432f80d709de064404d84dd001a16e42a280e9010e221445d405180061f5401687df0fc61f5c01c80c100620fec574847101aa27e421c84330de20d1c460404580061f5401687df0fc61f5c01c80c10062104c2178ae9004e0fea01cc0c113ed00c6001803100661f9c3ee810710c100ce0168003022a1f64009403180061f543ef8044805b000c3f480030fc21f9408a402381ea267a001c0690005007e408809d003e29d41fb839c803f204405f801e800702840014017901a014a001c0230006018400b881d084200b41778033070e0844018805d11b623744ed8a2d1476228c03f8075005e02541ec80ab00a200dc05a80cd0306021a01bc27d02820a82019c80f0b1e1cd2017c0f510c100b600b8003101e01fc0294023800601fc08a4013902200b2001c0a1002e000c009807f1026049403488308027005c00185eb00c200bc1c4842100260b9406c807f1026192431b8a250bf2155401186eb01e60a4c31a80330b2616c42d7873d0f5a0f3c201806d08b2074c46c818d030a29544e5836e8047005c00185eb00fe204c32486370aaa00bc00980d900c20b942108ab3109e08440f385350a66237451d88a30f9e032420180228027005c00185eb002601fc409803901ea192431b85550526148c2c985af01460582009c07d000701840178389002e01fc0018099043601742c2800905ca107c13781f10102237409b81351476228c3e7817f00960164111876b02ce196c43140098132024407a8071020a022c033811b01622adc01b80b909b9000e030807f005e0e2400b820b00ee0b945a288db11ba238c4ed8a2d0f9e004c05583d90112025c00180830dd61854004408390262c9a001c061005e0b94055820b168a236c51688e307b2025c1c488dd0f9e276c0448223002e01742c28003010e03ac3b5814f0441004e0178061041601dc5a288dd0f9e228c51d80d905ca005c03f8813018a27e420786f50cc6197c041801302e603261c4819300ba16140874009805e082c03082ef0012236451c88db145a276c1ec80ab0842070a04bc145045e279c0a4890c811315e40ab828f0ed501de03f80f5002e204c0c5400382b2000a017c0a1000a018400b881700fe030401783fd0bd62a2c00f835f00ed00be03f802f00c202240348026811300bc055807f0182005c40b8061000a0e3410389f90da619dc02e85850d2e039404b86550c9e197c04d85b9018601a437f82df01aa10bc14183cf010e21f4440888314aa28ec45187cf1162206c09f817f15861dac3b4868301d20a9411081e5027202243c388d28187195c25e800e81371bcc31b402f8142005c03f881507f604040028061003e11c44fc835f0cee0eb434b825b065e00ba04bc061031e21d40b74089828205140774085820e066403880fb02590186034807f020e005c06189bc808b041c4de403b81ce09d2007c0ab001d00ce0e28768805303f40c4402581820f02010c09f04f60a8200bc0690142018400b802105de0f6c03f8025106200a42dc81510262052c321803900ea15a410e841f0192116402288da805301fc00b802107b601841778029007201d420f803280530094418810300fe005c01083db00c20bbc044841f005200cc0844029883e005c0558028804b01fc00b802107b601841778421004a05740a88131029600e403a838908b2016c46d84a5008a0322012c021084201fc00b83db00c20bbc012803900ea00ce1c4845911b6237451980a501bd0096010842100fe005c1ed806105de043405581ef0416236c46f80dd01c6276c5168a3300e6072c0e3809b00ca0a8415187a30a5a07dc1178025005228240198a6e80530bbc1c3805d00b5009613b80f5012e1bfc0708313126a2b54014866b04b100860308017000a01fc060880b022a0e340128027085e008451b89f90cee1a5c2dc815102a6052c32a86370bf20c0c4d089a3008a1f3c0b84027819600ea010c07f022a0014030838d0b0a005c08680f914021c84391871f004a0b7c40580c100ba021406a842f146e0fd406983531336265c4c789951166229c2088a390f9e01940258ac306060aac3b480e90042153c30784f3004e2452012c07f002e0094042803881f304541e783e50076035401c40db87b60434177845911b628b403288dd1146016c04f80ce807701d44188103000a030406d804d032e046c01d816281bf1f3c11182191146005c08687a10f460e443bd877d118613cc1258273111a1b9c250891080eb206455a403981ea025c37f804d023201d4096803900762b5435986b509e9034e1fa8353079e00142c28017021a1e843d1839101a61dec3be84f30c26056c248824f0aa619d206ac80b018200140bd8ae508e1022607a86ff023201c427b80890029032e08180050182022e082807102360052042c131002e0f940558061021a0014060880b022a081c02e89f70b0a0e3406e82df140206c4072802b05b50186030807f01f1018605080850206) (ReplayFast.packedGroup 6 0x236c46c88dd13b628b453d8b0f001e072c039803705420a8c09b8627056e0ae411781ed042a0ccc2a4835d0016231a00ec131021a0f9410382df014e02ac07986e90dc610741c3845711b623644ed8a2d14f62c3c00781cb00e60a8415182a5018e04dc31382b7045e085441e401b800601fc40380010da6041c4fc4019800601fc40380010da603d44fc4015800601fc40380010da603144fc401380061894402806e800b0014013400d840e04fc118400b840e072c0e381330035001e0018013100a0004369881f10760b5400389770f221e94224835f0eed0006001801700022014006800b0c5201fc40e817d00860064322810d07ba04c42b4858b0b1e087400e82ef0156165c10d80a7003e0174061841308ae236c46e89db145a28ec0e38785155205fc04a81ad02be042c28d400b80060004402800b0c4a01bc0018017000201fc005801d083a189400c800907b202ac105800d05de20141c3845711b623744ed8a3b1146005402e80250072025401186410b7220ec2a280868047000c2b4858b02fe165c0ad8332802b0bbc1ec80ab04160e1c20e845711b628b401b88d914aa276c46e810d02622c3c0898169155601943c281cb045e11b409b80e90c4e03b408889e502da27cc3a5835c8017000c000807f0032005c00483d90156082c00682ef100a002c2c7808f00a6191c2dc810d0bf2188430d8b370a4a14e429d8015083a03cc443819d00420dc422b88db11b2276c5168a55039601940b480f114dd008600187770eaa077200ac00300fe000404788050b1e191c59b853b0c42002400c800d01ea1bf4014816104ae00540578a0c8017000403f8019002e00241ec80ab0416003417783870042008c02e841d01e6115c46d88d911ba28b452a88a3006e00d4005400980062014004402180320f6c086838704220bbc09880ab014e007420e80f308ae236c46c89db14aa003c0e380f1016e1a0a00ec00301ea200a00cc003018a200a006c00100fe1a1a004c64508aa0bac59b828c8003000c00b800905ba0034400802d07120004314807f018a03d404c84dd024a21dc323805d043615142ad855907b202ac030841308ae236c46e88e3145a28ec45187cf012e00dc01e809500962b0c07b4001800600b400b8389001a200400482dd00fe031407a80530b0a0164108805d083a0002006c00300120b7400b87ed001a18a400c802d071201fc40380c501ea024c55c863710ee007408683db0b720bac500805d0a8a156c2ac871f0e420144209845900b6036c46c88df013e02a40a3827d122a295414c82c08033000c0068629002e1fb400482dd07ba04c400c838900fe201c06280f50c8e18dc43b810d015614bc50081650e4614842cb85ab0b52164c022841308b2016c46d88d911ba011c0278055145a28cc52a87cf00f61e1402487690e8a05b2006c003002e1fb400482dd001a00b41c4807f018a03d408683db083a116446d88d911ba28b40528a551476228c3e78065004203a407981870b0a01741088ac30ec900b6004801980fe041a006c00d0246004409d400d8fda0b7401888df12b2006406280f5021a00b2004c003001201fc40340098006005c01780330c5201fc46484dd024a026405986470a42156c2ac89f50012086c02680ab07b2022c06b813d001a0184209845711b623644718a2d14aa025c0744061800601aa026c003016605544fc811b02f21bbc411866305b2076201ec389043616144814033800600bc00b803d00fe0134029803300b317ac31b80690c4900ce001805d0b0a10744648389041600cc000c0ab07b2009422b88db11b223744718a2d14aa28ec000809702fe0794074405380062c1c2eb85e3166e015a026c00300fe271a01ec003005e01fc059402f8006005c0178629007a01fc323863703160134034809280a3000c3148201035e1e6a026c2e50a5e0e243f681650a4216ac2d48593028602ac022841300b6011c0348194808b000c33f8200808328cc22187a30e3a023201ec003005e18a403f86470c6e04ac297803d02ca0474042403d800614bc2f285210b52164c094807109821a34377869b0eb60102017c003002e1fb4017838900fe062c172841d007a04341ed802d08b2236c46c8a2d014a295403280e901e6061c3128849155e18dc090852f0b2500f603f803380d2000c068403184162be2017c017005e01fc018801100d200ca01dcb0705d6176431080568067000c3128aaf009a18dc09382eb098212ec2ab89ce8023000c1ed810d05c21fb4098820b0b4e02ac46d802b13b628b451981cb161e018c08980bd04be01e400882390f1622fc4474031800626fc509402f80fe1be2016c00307b60e2420e87ed08b2236c516802100ca236452a8a3313b604c410580ab017a097c015816b00c603a43c580ed1059009e001843f0c521cdc05681250c8e20ec2ad855900d50016001843f0c521cdc00280ad0c8e14bc00f81650a46156c2ac86f70f35007e00185ab0b5200f4518401780d2000c39b807f018221244fc40038006028400b86d30f661ed400f87e30fce1f7440e89b70046031408386eb00ea0094041401f8142005c01380330dd6007a013c0170da6000c3ea87df018227e2012c211070e0b941ec80ab08ae236c46c88dd145a29ec4518001006e00ea00fc0030faa007c3ec8024802f))) (q (ReplayFast.packedGroup 4 0x201c31486370c8e14bc2dc821b015610340b28af9003e010446d40098006005403f8007000a0f6c086801b070e006417088070c5218dc2dc864700021b4c560858b043602ac206801f0b52104c22189df08ae1dc43b68176800f000c03f8807002e001c58380530b72006400a810d07b60b84004820b015600ac005800d0fda00c446d89db145a28cc58781cb02260a842ba81750f410036001800b002a001c00480ab002e082c00c82e100fe201c02983db021a107458385b90002163c00986470dd203cc2fc86210c362cdc44385250a7214ec0ce802106e2115c46d88d913b628b453d81cb02d201940a682a48017000c0038009002a006403f880700a6005c00886868013000c03f88070075001e001807f100e002402c800300fe00240598019002a005c00380ab05c20f641c38211083a115c46d8a2d006e23744518a3b13b600f402e815902b60334006814f010d001e00180690032005400b82e100fe00240598387042210741ec845711ba28ec003802500ba025401140098006006400a801705c21074108807f100e0004369810d07b6002c004838b0fda115c46d8a3300d2189455786370b720bac3d0855900bd003e3f6838b00ba036a005c003002a005c1ed810d00320b8420e8211000202ac098801b0056029c00e838708ae) (q (ReplayFast.packedGroup 2 0x201c00386290c6e191c002803f00ae163c2d4811e800b000c03f8007100e18a432380010da6001426e855913be1e3403480ba800b000c00d8015003201fc00388070c52191c31b800500020024005809305d61b8c2ad8559001e104c028400b800601fc003800500121fb400d8193002a0f6c086801905c2) (ReplayFast.packedGroup 0 0x142000c00086d300fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok674941 : (runProg 6 (evenMask 217) (s674941,get4 s674941 0) p674941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h36 h40 h80 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u100 := (R u36 Z1818 36)
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s674941 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3293,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z773 u80 80),Z1544,Z2387⟩,⟨⟨(R u1 Z207 1),Z3454,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1056,Z1755,(R u113 Z2613 113)⟩,⟨⟨Z334,Z3694,Z334,Z334⟩,Z1230,(R u40 (R u36 Z2035 36) 40),Z2827⟩,⟨⟨Z591,Z3866,Z591,Z591⟩,Z1408,(R u36 Z2241 36),Z3113⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3312,(R u65 Z69 65),(R u65 Z69 65)⟩,Z793,Z1563,Z2414⟩,⟨⟨Z258,Z3509,Z258,Z258⟩,Z1119,(R u36 Z1827 36),(R u49 Z2688 49)⟩,⟨⟨Z382,Z3758,Z382,Z382⟩,Z1247,(R u105 Z2106 105),Z2958⟩,⟨⟨Z622,Z3882,Z622,Z622⟩,Z1436,(R u41 Z2295 41),Z3182⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3335,(R u65 Z129 65),(R u65 Z129 65)⟩,Z922,Z1593,(R Z2482 u104 104)⟩,⟨⟨Z285,Z3555,Z285,Z285⟩,Z1170,Z1924,Z2744⟩,⟨⟨(R Z483 u9 9),Z3787,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u89 Z1315 89),(R u105 Z2153 105),Z3005⟩,⟨⟨Z680,Z3914,Z680,Z680⟩,(R u89 Z1480 89),Z2338,Z3235⟩⟩,⟨⟨⟨Z173,Z3418,Z173,Z173⟩,(R Z1011 u52 52),Z1632,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z308,Z3618,Z308,Z308⟩,Z1203,Z2003,Z2802⟩,⟨⟨Z529,Z3843,Z529,Z529⟩,(R u89 Z1369 89),(R u105 Z2210 105),(R Z3073 u52 52)⟩,⟨Z737,Z1518,Z2366,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3299,(R u65 Z24 65),(R u65 Z24 65)⟩,Z779,Z1548,Z2391⟩,⟨⟨(R u65 Z227 65),Z3463,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1070,(R (R Z1762 u97 97) u100 100),(R u116 Z2663 116)⟩,⟨⟨Z341,Z3703,Z341,Z341⟩,Z1234,(R u40 (R u36 Z2041 36) 40),Z2833⟩,⟨⟨Z600,Z3870,Z600,Z600⟩,Z1412,Z2256,(R Z3130 u57 57)⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,Z883,Z1570,Z2418⟩,⟨⟨Z266,Z3524,Z266,Z266⟩,(R Z1143 u118 118),Z1871,Z2705⟩,⟨⟨(R Z402 u104 104),Z3763,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u25 Z1261 25),(R u41 Z2123 41),Z2964⟩,⟨⟨Z634,Z3893,Z634,Z634⟩,Z1441,(R u105 Z2308 105),(R Z3206 u118 118)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3341,(R u36 Z148 36),(R u36 Z148 36)⟩,Z936,Z1600,(R (R Z2487 u80 80) u104 104)⟩,⟨⟨Z289,Z3561,Z289,Z289⟩,Z1182,Z1933,Z2749⟩,⟨⟨Z498,Z3806,Z498,Z498⟩,(R u89 Z1319 89),(R u41 Z2181 41),Z3017⟩,⟨Z696,(R u89 Z1490 89),Z2345,Z3258⟩⟩,⟨⟨⟨Z181,Z3428,Z181,Z181⟩,(R u116 Z1019 116),Z1650,(R u113 Z2558 113)⟩,⟨⟨Z315,Z3637,Z315,Z315⟩,Z1208,Z2018,Z2806⟩,⟨⟨Z543,Z3852,Z543,Z543⟩,(R u89 Z1379 89),Z2223,(R Z3077 u52 52)⟩,⟨Z747,Z1529,Z2370,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3303,(R u1 Z43 1),(R u1 Z43 1)⟩,Z783,Z1552,Z2399⟩,⟨⟨(R u65 Z237 65),Z3489,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1084,(R u36 Z1773 36),(R u116 Z2672 116)⟩,⟨⟨Z345,Z3719,Z345,Z345⟩,Z1239,(R u40 (R u36 Z2047 36) 40),(R Z2862 u52 52)⟩,⟨⟨(R Z613 u80 80),Z3874,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1426,(R Z2270 u100 100),Z3135⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3324,(R u1 Z104 1),(R u1 Z104 1)⟩,Z897,Z1581,Z2428⟩,⟨⟨Z272,Z3531,Z272,Z272⟩,(R Z1147 u118 118),(R Z1896 u33 33),(R u113 Z2724 113)⟩,⟨⟨Z459,Z3769,Z459,Z459⟩,(R u89 Z1277 89),(R u105 Z2145 105),Z2984⟩,⟨⟨Z648,Z3901,Z648,Z648⟩,Z1446,(R u105 Z2315 105),Z3211⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3378,(R u36 Z154 36),(R u36 Z154 36)⟩,Z944,Z1604,(R u113 Z2511 113)⟩,⟨⟨Z294,Z3589,Z294,Z294⟩,Z1190,Z1957,Z2754⟩,⟨⟨Z503,Z3824,Z503,Z503⟩,Z1340,(R u41 Z2186 41),Z3030⟩,⟨(R Z718 u80 80),Z1508,Z2349,Z3262⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3434,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u116 Z1034 116),(R Z1658 u80 80),(R u49 Z2590 49)⟩,⟨⟨Z319,Z3649,Z319,Z319⟩,Z1213,(R Z2024 u104 104),Z2816⟩,⟨⟨Z556,Z3858,Z556,Z556⟩,Z1394,(R u36 Z2232 36),Z3088⟩,⟨Z764,Z1536,Z2374,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3307,(R u65 Z64 65),(R u65 Z64 65)⟩,Z788,Z1559,Z2410⟩,⟨⟨Z249,Z3500,Z249,Z249⟩,Z1102,Z1809,(R u116 (R Z2679 u100 100) 116)⟩,⟨⟨Z352,Z3742,Z352,Z352⟩,Z1243,(R u41 Z2090 41),(R u116 Z2884 116)⟩,⟨⟨(R Z617 u80 80),Z3878,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1431,(R u41 Z2282 41),(R Z3157 u121 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z907 u17 17),Z1585,Z2458⟩,⟨⟨Z281,Z3539,Z281,Z281⟩,Z1164,Z1907,Z2736⟩,⟨⟨Z474,Z3776,Z474,Z474⟩,(R u25 Z1296 25),(R u105 Z2149 105),(R Z2996 u121 121)⟩,⟨⟨(R Z666 u73 73),Z3908,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1471,Z2329,Z3223⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3395,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z986 u81 81),Z1628,(R u49 Z2529 49)⟩,⟨⟨Z302,Z3614,Z302,Z302⟩,Z1198,(R (R Z1973 u104 104) u118 118),Z2792⟩,⟨⟨Z518,Z3829,Z518,Z518⟩,(R u25 Z1356 25),(R u105 Z2199 105),Z3042⟩,⟨Z722,Z1514,Z2359,Z3266⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3445,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1044,(R u36 Z1725 36),(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨Z330,Z3665,Z330,Z330⟩,Z1218,(R Z2028 u104 104),Z2820⟩,⟨⟨Z565,Z3862,Z565,Z565⟩,Z1403,(R u36 Z2237 36),Z3105⟩,⟨Z769,Z1540,Z2382,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3295,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R Z774 u80 80),Z1545,Z2388⟩,⟨⟨(R u65 Z221 65),Z3455,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,Z1756,(R u113 Z2617 113)⟩,⟨⟨Z335,Z3697,Z335,Z335⟩,Z1231,(R u40 (R u36 Z2036 36) 40),Z2829⟩,⟨⟨Z594,Z3867,Z594,Z594⟩,Z1409,Z2242,Z3115⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3313,(R u65 Z70 65),(R u65 Z70 65)⟩,Z794,Z1567,Z2415⟩,⟨⟨Z261,Z3510,Z261,Z261⟩,Z1121,(R u40 (R u36 Z1831 36) 40),(R u49 Z2692 49)⟩,⟨⟨Z385,Z3759,Z385,Z385⟩,Z1248,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),Z2959⟩,⟨⟨Z627,Z3883,Z627,Z627⟩,Z1437,Z2300,Z3184⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3337,(R u65 Z130 65),(R u65 Z130 65)⟩,Z926,Z1595,(R (R Z2483 u80 80) u104 104)⟩,⟨⟨Z286,Z3557,Z286,Z286⟩,Z1172,(R u40 Z1925 40),Z2745⟩,⟨⟨(R Z484 u9 9),Z3791,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u89 Z1316 89),Z2169,Z3006⟩,⟨⟨Z692,Z3915,Z692,Z692⟩,(R u89 Z1484 89),Z2339,Z3236⟩⟩,⟨⟨⟨Z175,Z3422,Z175,Z175⟩,(R Z1012 u52 52),Z1633,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z309,Z3619,Z309,Z309⟩,Z1204,Z2014,Z2803⟩,⟨⟨Z530,Z3847,Z530,Z530⟩,(R u89 Z1370 89),(R u105 Z2211 105),(R Z3074 u52 52)⟩,⟨Z739,Z1519,Z2367,Z3271⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3300,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z780,Z1549,Z2392⟩,⟨⟨(R u65 Z231 65),Z3465,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1071,Z1765,(R u116 Z2665 116)⟩,⟨⟨Z342,Z3704,Z342,Z342⟩,Z1235,(R u40 (R u36 Z2042 36) 40),Z2835⟩,⟨⟨Z601,Z3871,Z601,Z601⟩,Z1413,Z2261,(R Z3131 u57 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3320,(R u1 Z99 1),(R u1 Z99 1)⟩,Z894,Z1571,Z2423⟩,⟨⟨Z267,Z3525,Z267,Z267⟩,(R Z1144 u118 118),Z1874,(R u113 Z2718 113)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3764,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u41 Z2125 41),(R Z2970 u57 57)⟩,⟨⟨(R Z643 u9 9),Z3896,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1442,(R u105 Z2309 105),Z3207⟩⟩,⟨⟨⟨Z149,Z3345,Z149,Z149⟩,Z941,Z1601,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z291,Z3570,Z291,Z291⟩,Z1183,Z1934,Z2751⟩,⟨⟨Z499,Z3820,Z499,Z499⟩,(R u89 Z1320 89),(R u41 Z2182 41),Z3019⟩,⟨Z697,(R u89 Z1491 89),Z2346,Z3259⟩⟩,⟨⟨⟨Z184,Z3430,Z184,Z184⟩,(R u116 Z1025 116),(R Z1655 u80 80),Z2575⟩,⟨⟨Z316,Z3639,Z316,Z316⟩,Z1209,Z2019,Z2807⟩,⟨⟨Z544,Z3854,Z544,Z544⟩,(R u89 Z1380 89),(R u36 Z2228 36),(R Z3078 u52 52)⟩,⟨Z748,Z1530,Z2371,Z3275⟩⟩⟩,⟨⟨⟨⟨Z61,Z3304,Z61,Z61⟩,Z784,Z1553,Z2401⟩,⟨⟨(R u65 Z238 65),Z3493,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1093 u81 81),(R u36 Z1774 36),(R u116 (R Z2675 u100 100) 116)⟩,⟨⟨Z346,Z3722,Z346,Z346⟩,Z1240,(R u40 (R u36 Z2048 36) 40),(R u116 Z2871 116)⟩,⟨⟨(R Z614 u80 80),Z3875,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1427,(R Z2273 u100 100),Z3140⟩⟩,⟨⟨⟨Z113,Z3325,Z113,Z113⟩,Z898,Z1582,Z2431⟩,⟨⟨Z275,Z3534,Z275,Z275⟩,Z1148,Z1899,(R u113 Z2725 113)⟩,⟨⟨Z470,Z3771,Z470,Z470⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u105 Z2146 105),Z2985⟩,⟨⟨Z654,Z3902,Z654,Z654⟩,Z1447,(R u105 Z2319 105),Z3219⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3392,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z960 u17 17),Z1605,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z295,Z3591,Z295,Z295⟩,Z1195,Z1959,Z2787⟩,⟨⟨(R Z510 u73 73),Z3826,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1341,Z2195,Z3031⟩,⟨(R Z719 u80 80),Z1509,Z2350,Z3263⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3436,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u116 Z1035 116),Z1712,(R u49 Z2591 49)⟩,⟨⟨Z320,Z3652,Z320,Z320⟩,Z1214,(R Z2025 u104 104),Z2817⟩,⟨⟨Z557,Z3859,Z557,Z557⟩,Z1400,Z2233,(R u116 Z3093 116)⟩,⟨Z765,Z1537,Z2375,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3308,(R u65 Z65 65),(R u65 Z65 65)⟩,Z789,Z1560,Z2411⟩,⟨⟨Z250,Z3503,Z250,Z250⟩,Z1114,Z1810,(R u116 (R Z2680 u100 100) 116)⟩,⟨⟨Z353,Z3753,Z353,Z353⟩,Z1244,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R (R Z2890 u104 104) u118 118)⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,Z1432,(R u41 Z2287 41),Z3158⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3331,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z908 u17 17),Z1586,Z2464⟩,⟨⟨Z282,Z3542,Z282,Z282⟩,Z1165,Z1913,Z2738⟩,⟨⟨Z476,Z3778,Z476,Z476⟩,(R u25 Z1297 25),(R u105 Z2150 105),(R Z2997 u121 121)⟩,⟨⟨(R Z669 u73 73),Z3909,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1474 89),Z2332,Z3225⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3412,(R u36 Z160 36),(R u36 Z160 36)⟩,Z989,Z1629,(R u49 Z2531 49)⟩,⟨⟨Z303,Z3615,Z303,Z303⟩,Z1199,(R (R Z1974 u104 104) u118 118),Z2794⟩,⟨⟨Z519,Z3830,Z519,Z519⟩,(R u25 Z1357 25),(R u105 Z2200 105),(R Z3049 u121 121)⟩,⟨(R Z723 u80 80),Z1515,Z2363,Z3267⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3449,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1045,(R u36 Z1727 36),(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨Z331,Z3666,Z331,Z331⟩,Z1219,(R u40 (R u36 Z2031 36) 40),Z2821⟩,⟨⟨Z567,Z3863,Z567,Z567⟩,Z1404,(R u36 Z2238 36),Z3107⟩,⟨Z770,Z1541,Z2384,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3296,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z775 u80 80),Z1546,Z2389⟩,⟨⟨(R u65 Z225 65),Z3456,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1067 u17 17),Z1757,(R u116 Z2659 116)⟩,⟨⟨Z336,Z3699,Z336,Z336⟩,Z1232,(R u40 (R u36 Z2037 36) 40),Z2830⟩,⟨⟨Z595,Z3868,Z595,Z595⟩,Z1410,(R u36 Z2243 36),Z3119⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R u65 Z71 65),(R u65 Z71 65)⟩,Z796,Z1568,Z2416⟩,⟨⟨Z262,Z3512,Z262,Z262⟩,Z1129,(R u40 (R u36 Z1836 36) 40),(R u49 Z2694 49)⟩,⟨⟨Z391,Z3760,Z391,Z391⟩,Z1249,Z2117,Z2962⟩,⟨⟨Z632,Z3885,Z632,Z632⟩,Z1438,(R u105 Z2303 105),Z3190⟩⟩,⟨⟨⟨Z139,Z3339,Z139,Z139⟩,(R Z933 u81 81),Z1596,(R (R Z2485 u80 80) u104 104)⟩,⟨⟨Z287,Z3559,Z287,Z287⟩,Z1173,(R u40 Z1926 40),Z2747⟩,⟨⟨Z496,Z3792,Z496,Z496⟩,(R u89 Z1317 89),Z2170,Z3008⟩,⟨⟨Z694,Z3916,Z694,Z694⟩,(R u89 Z1485 89),Z2341,Z3246⟩⟩,⟨⟨⟨Z178,Z3424,Z178,Z178⟩,(R Z1014 u52 52),Z1641,(R u113 Z2556 113)⟩,⟨⟨Z310,Z3620,Z310,Z310⟩,Z1206,Z2016,Z2804⟩,⟨⟨(R Z536 u9 9),Z3848,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1371 89),(R u105 Z2212 105),Z3075⟩,⟨Z742,Z1520,Z2368,Z3272⟩⟩⟩,⟨⟨⟨⟨Z35,Z3301,Z35,Z35⟩,Z781,Z1550,Z2396⟩,⟨⟨(R u65 Z232 65),Z3467,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1072,(R u36 Z1770 36),(R u116 Z2667 116)⟩,⟨⟨Z343,Z3706,Z343,Z343⟩,Z1236,(R u40 (R u36 Z2043 36) 40),Z2839⟩,⟨⟨Z607,Z3872,Z607,Z607⟩,Z1414,Z2262,Z3133⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3321,(R u1 Z100 1),(R u1 Z100 1)⟩,Z895,Z1572,Z2425⟩,⟨⟨Z269,Z3528,Z269,Z269⟩,(R Z1145 u118 118),(R Z1893 u33 33),(R u113 Z2719 113)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3765,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u89 Z1272 89),(R u41 Z2127 41),(R Z2971 u57 57)⟩,⟨⟨(R Z644 u9 9),Z3897,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1444,(R u105 Z2313 105),(R Z3208 u118 118)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3372,(R u36 Z150 36),(R u36 Z150 36)⟩,Z942,Z1602,(R u113 Z2506 113)⟩,⟨⟨Z292,Z3572,Z292,Z292⟩,Z1188,(R u40 Z1939 40),Z2752⟩,⟨⟨Z500,Z3822,Z500,Z500⟩,(R u89 Z1321 89),(R u41 Z2183 41),(R Z3023 u57 57)⟩,⟨Z705,(R u89 Z1492 89),Z2347,Z3260⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3432,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u116 Z1030 116),(R Z1656 u80 80),(R u49 Z2586 49)⟩,⟨⟨Z317,Z3644,Z317,Z317⟩,Z1210,Z2021,Z2808⟩,⟨⟨Z545,Z3856,Z545,Z545⟩,(R u89 Z1383 89),Z2229,Z3081⟩,⟨Z749,Z1534,Z2372,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3305,(R u65 Z62 65),(R u65 Z62 65)⟩,Z785,Z1555,Z2402⟩,⟨⟨(R u65 Z239 65),Z3495,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1094 u81 81),(R Z1791 u33 33),(R u116 (R Z2677 u100 100) 116)⟩,⟨⟨Z347,Z3733,Z347,Z347⟩,Z1241,(R u40 (R u36 Z2049 36) 40),(R u116 Z2873 116)⟩,⟨⟨Z615,Z3876,Z615,Z615⟩,Z1428,(R Z2275 u100 100),Z3146⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3326,(R u65 Z115 65),(R u65 Z115 65)⟩,Z899,Z1583,Z2434⟩,⟨⟨Z276,Z3536,Z276,Z276⟩,Z1160,Z1900,(R u113 Z2726 113)⟩,⟨⟨Z471,Z3773,Z471,Z471⟩,Z1288,(R u105 Z2147 105),Z2992⟩,⟨⟨Z658,Z3903,Z658,Z658⟩,(R u25 Z1464 25),(R u105 Z2320 105),Z3220⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3393,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z962 u17 17),Z1606,Z2522⟩,⟨⟨Z298,Z3595,Z298,Z298⟩,Z1196,(R (R Z1971 u104 104) u118 118),Z2789⟩,⟨⟨Z512,Z3827,Z512,Z512⟩,(R u25 Z1343 25),(R u105 Z2197 105),Z3032⟩,⟨(R Z720 u80 80),Z1510,Z2357,Z3264⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3437,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1036,(R u36 Z1723 36),(R Z2600 u52 52)⟩,⟨⟨Z328,Z3654,Z328,Z328⟩,Z1215,(R Z2026 u104 104),Z2818⟩,⟨⟨(R Z562 u73 73),Z3860,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1401,(R u36 Z2234 36),(R u116 Z3098 116)⟩,⟨Z767,Z1538,Z2378,Z3281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3309,(R u65 Z66 65),(R u65 Z66 65)⟩,Z790,Z1561,Z2412⟩,⟨⟨Z255,Z3505,Z255,Z255⟩,Z1116,(R (R Z1815 u97 97) u100 100),Z2681⟩,⟨⟨Z374,Z3755,Z374,Z374⟩,Z1245,(R u105 Z2101 105),Z2946⟩,⟨⟨Z620,Z3880,Z620,Z620⟩,Z1433,(R u41 Z2288 41),Z3180⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3332,(R u65 Z125 65),(R u65 Z125 65)⟩,Z920,Z1587,Z2467⟩,⟨⟨Z283,Z3543,Z283,Z283⟩,Z1167,(R Z1922 u97 97),Z2742⟩,⟨⟨Z477,Z3780,Z477,Z477⟩,(R u25 Z1298 25),(R u105 Z2151 105),Z2999⟩,⟨⟨(R Z670 u73 73),Z3910,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1478 89),Z2333,Z3228⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3413,(R u36 Z161 36),(R u36 Z161 36)⟩,Z992,Z1630,(R Z2548 u52 52)⟩,⟨⟨Z305,Z3616,Z305,Z305⟩,Z1201,(R (R Z1976 u104 104) u118 118),Z2795⟩,⟨⟨Z520,Z3832,Z520,Z520⟩,Z1366,(R u105 Z2207 105),(R Z3051 u121 121)⟩,⟨Z724,Z1516,Z2364,Z3268⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3451,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1046,(R u36 Z1728 36),(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨Z332,Z3670,Z332,Z332⟩,Z1221,(R u40 Z2033 40),Z2822⟩,⟨⟨Z588,Z3864,Z588,Z588⟩,Z1405,Z2239,Z3108⟩,⟨(R Z771 u80 80),Z1542,Z2385,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3298,(R u65 Z20 65),(R u65 Z20 65)⟩,Z778,Z1547,Z2390⟩,⟨⟨(R u65 Z226 65),Z3460,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1068 u17 17),(R (R Z1761 u97 97) u100 100),(R u116 Z2661 116)⟩,⟨⟨Z340,Z3701,Z340,Z340⟩,Z1233,(R u40 Z2040 40),Z2832⟩,⟨⟨Z599,Z3869,Z599,Z599⟩,Z1411,Z2255,Z3121⟩⟩,⟨⟨⟨Z87,Z3318,Z87,Z87⟩,Z797,Z1569,Z2417⟩,⟨⟨Z264,Z3515,Z264,Z264⟩,Z1142,(R (R u36 Z1842 36) u52 52),(R u49 Z2699 49)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3762,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u25 Z1256 25),(R u41 Z2121 41),Z2963⟩,⟨⟨Z633,Z3886,Z633,Z633⟩,Z1439,(R u105 Z2307 105),(R Z3205 u118 118)⟩⟩,⟨⟨⟨Z141,Z3340,Z141,Z141⟩,(R Z934 u81 81),Z1598,(R (R Z2486 u80 80) u104 104)⟩,⟨⟨Z288,Z3560,Z288,Z288⟩,Z1177,(R u40 Z1927 40),Z2748⟩,⟨⟨Z497,Z3803,Z497,Z497⟩,(R u89 Z1318 89),(R u41 Z2171 41),Z3009⟩,⟨Z695,(R u89 Z1486 89),Z2342,Z3247⟩⟩,⟨⟨⟨Z179,Z3427,Z179,Z179⟩,(R Z1015 u52 52),Z1647,(R u113 Z2557 113)⟩,⟨⟨Z314,Z3632,Z314,Z314⟩,Z1207,Z2017,Z2805⟩,⟨⟨(R Z538 u9 9),Z3849,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1378 89),Z2221,(R Z3076 u52 52)⟩,⟨Z745,Z1528,Z2369,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3302,(R u1 Z41 1),(R u1 Z41 1)⟩,Z782,Z1551,Z2398⟩,⟨⟨(R u65 Z233 65),Z3488,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1078,(R u36 Z1771 36),(R u116 Z2669 116)⟩,⟨⟨Z344,Z3716,Z344,Z344⟩,Z1237,(R u40 Z2046 40),Z2840⟩,⟨⟨(R Z612 u80 80),Z3873,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1425,Z2268,Z3134⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3323,(R u1 Z102 1),(R u1 Z102 1)⟩,Z896,Z1573,Z2426⟩,⟨⟨Z270,Z3530,Z270,Z270⟩,(R Z1146 u118 118),(R Z1894 u33 33),(R u113 Z2720 113)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3767,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u89 Z1273 89),(R u105 Z2144 105),Z2983⟩,⟨⟨Z647,Z3898,Z647,Z647⟩,Z1445,(R u105 Z2314 105),(R Z3210 u118 118)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3375,(R u36 Z151 36),(R u36 Z151 36)⟩,Z943,Z1603,(R u113 Z2507 113)⟩,⟨⟨Z293,Z3575,Z293,Z293⟩,Z1189,Z1955,Z2753⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,(R u89 Z1323 89),(R u41 Z2185 41),(R Z3025 u57 57)⟩,⟨Z714,Z1500,Z2348,Z3261⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3433,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u116 Z1031 116),(R Z1657 u80 80),(R u49 Z2588 49)⟩,⟨⟨Z318,Z3647,Z318,Z318⟩,Z1212,Z2023,Z2815⟩,⟨⟨Z546,Z3857,Z546,Z546⟩,Z1392,(R u36 Z2231 36),(R u116 Z3083 116)⟩,⟨Z761,Z1535,Z2373,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3306,(R u65 Z63 65),(R u65 Z63 65)⟩,Z787,Z1558,Z2403⟩,⟨⟨Z247,Z3496,Z247,Z247⟩,Z1095,Z1808,(R u116 (R Z2678 u100 100) 116)⟩,⟨⟨Z349,Z3735,Z349,Z349⟩,Z1242,(R u40 Z2054 40),Z2875⟩,⟨⟨(R Z616 u80 80),Z3877,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1430,Z2276,(R Z3156 u121 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3327,(R u65 Z116 65),(R u65 Z116 65)⟩,Z902,Z1584,Z2435⟩,⟨⟨Z277,Z3538,Z277,Z277⟩,Z1161,Z1901,(R Z2731 u118 118)⟩,⟨⟨Z472,Z3774,Z472,Z472⟩,(R u25 Z1290 25),(R u105 Z2148 105),(R Z2994 u121 121)⟩,⟨⟨Z660,Z3904,Z660,Z660⟩,(R u25 Z1466 25),(R u105 Z2321 105),Z3222⟩⟩,⟨⟨⟨Z158,Z3394,Z158,Z158⟩,Z968,Z1627,(R u49 Z2527 49)⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,Z1197,(R Z1972 u104 104),Z2791⟩,⟨⟨Z517,Z3828,Z517,Z517⟩,(R u25 Z1355 25),(R u105 Z2198 105),Z3035⟩,⟨(R Z721 u80 80),Z1513,Z2358,Z3265⟩⟩,⟨⟨⟨Z194,Z3439,Z194,Z194⟩,Z1042,(R u36 Z1724 36),(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨Z329,Z3656,Z329,Z329⟩,Z1216,(R Z2027 u104 104),Z2819⟩,⟨⟨(R Z564 u73 73),Z3861,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1402,Z2235,Z3101⟩,⟨Z768,Z1539,Z2380,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3310,(R u65 Z68 65),(R u65 Z68 65)⟩,Z791,Z1562,Z2413⟩,⟨⟨Z257,Z3506,Z257,Z257⟩,Z1117,(R u40 (R u36 Z1825 36) 40),(R u49 Z2686 49)⟩,⟨⟨Z380,Z3756,Z380,Z380⟩,Z1246,(R u105 Z2102 105),Z2957⟩,⟨⟨Z621,Z3881,Z621,Z621⟩,Z1434,(R u41 Z2289 41),Z3181⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,(R u65 Z126 65),(R u65 Z126 65)⟩,Z921,Z1589,Z2473⟩,⟨⟨Z284,Z3553,Z284,Z284⟩,Z1169,(R Z1923 u97 97),Z2743⟩,⟨⟨Z478,Z3783,Z478,Z478⟩,Z1314,(R u105 Z2152 105),Z3004⟩,⟨⟨Z671,Z3911,Z671,Z671⟩,(R u89 Z1479 89),Z2337,Z3234⟩⟩,⟨⟨⟨Z172,Z3417,Z172,Z172⟩,Z1010,Z1631,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z306,Z3617,Z306,Z306⟩,Z1202,Z1977,Z2796⟩,⟨⟨Z522,Z3842,Z522,Z522⟩,(R u89 Z1368 89),(R u105 Z2209 105),Z3052⟩,⟨Z735,Z1517,Z2365,Z3269⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3452,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1051,(R Z1737 u33 33),(R u113 Z2612 113)⟩,⟨⟨Z333,Z3680,Z333,Z333⟩,Z1229,(R u40 Z2034 40),Z2823⟩,⟨⟨Z590,Z3865,Z590,Z590⟩,Z1407,(R u36 Z2240 36),Z3109⟩,⟨(R Z772 u80 80),Z1543,Z2386,Z3292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p674941 ok674941)
