import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s700452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13134604257418382180388) (lf 57349) (lf 57349)) (node (lf 963870386017198214) (lf 70927023808609) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819292311) (lf 3482023) (lf 12819292311) (lf 12819292311)) (lf 131406606508239)) (node (node (lf 22541666230281) (lf 62129722712109) (lf 22541666230281) (lf 22541666230281)) (node (lf 10478164980977407000588) (lf 3522823) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12550774941) (lf 16443416773)) (node (node (lf 42334217805837) (lf 68727597867061) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005338443943) (lf 3309863) (lf 127005338443943) (lf 127005338443943)) (lf 140750441922744) (lf 6376087627)) (node (node (lf 7600770206283894702214) (lf 69827243630651) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176664260774) (lf 3293515) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 50033081294923) (lf 69825498701855))) (node (node (node (lf 4630683653) (lf 16577847527) (lf 4630683653) (lf 4630683653)) (node (lf 10330573028832560988168) (lf 141304359002353) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339638497305) (lf 3375481) (lf 31339638497305) (lf 31339638497305)) (lf 114912858317001)) (node (node (lf 110512261111941) (lf 1957999) (lf 110512261111941) (lf 110512261111941)) (node (lf 52231030431771) (lf 3408145) (lf 52231030431771) (lf 52231030431771)) (lf 1135012671697289372) (lf 14564384919)) (node (node (lf 112710479126669) (lf 1117027413064843444) (lf 112710479126669) (lf 112710479126669)) (node (lf 32438747504683) (lf 3260721) (lf 32438747504683) (lf 32438747504683)) (lf 125907840344261) (lf 9224371956933029609626)) (node (node (lf 114358941237384) (lf 68727732084845) (lf 114358941237384) (lf 114358941237384)) (node (lf 7583670313) (lf 3227987) (lf 7583670313) (lf 7583670313)) (lf 129206375243915) (lf 140202833862815))) (node (node (node (lf 2617319431) (lf 16711983273) (lf 2617319431) (lf 2617319431)) (node (lf 32437673631771) (lf 141303956250817) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115288703129) (lf 3391869) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353737)) (node (node (lf 1812062219) (lf 69826438094895) (lf 1812062219) (lf 1812062219)) (node (lf 122608365592727) (lf 3326231) (lf 122608365592727) (lf 122608365592727)) (lf 69823216672799) (lf 53332287332377)) (node (node (lf 25839664226311) (lf 136905775308983) (lf 25839664226311) (lf 25839664226311)) (node (lf 129204227498123) (lf 3277113) (lf 129204227498123) (lf 129204227498123)) (lf 47834057990151) (lf 68725718491165)) (node (node (lf 86321931657349) (lf 1153060609606975708) (lf 86321931657349) (lf 86321931657349)) (node (lf 1532085) (lf 3318163) (lf 1532085) (lf 1532085)) (lf 12249124504285601153092) (lf 12987084341976450695256))) (node (node (node (lf 13355901063) (lf 8255299691) (lf 13355901063) (lf 13355901063)) (node (lf 120407060603019) (lf 3318163) (lf 120407060603019) (lf 120407060603019)) (node (lf 3959775259) (lf 1294366) (lf 3959775259) (lf 3959775259)) (lf 1744981)) (node (node (lf 13624500363) (lf 140203773452463) (lf 13624500363) (lf 13624500363)) (node (lf 10773348927599370608644) (lf 3473693) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 105015642808479) (lf 123709622493337)) (node (node (lf 96216999387275) (lf 13872496543863466033208) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228243495) (lf 3227973) (lf 4228243495) (lf 4228243495)) (lf 48933166964745) (lf 139103053652125)) (node (node (lf 47832447049751) (lf 141304358887647) (lf 47832447049751) (lf 47832447049751)) (node (lf 16443154581) (lf 3506533) (lf 16443154581) (lf 16443154581)) (lf 1695823) (lf 1153045214564942032)))) (node (node (node (node (lf 1106053) (lf 16443547813) (lf 1106053) (lf 1106053)) (node (lf 31337759301653) (lf 70927023611969) (lf 31337759301653) (lf 31337759301653)) (node (lf 16577388695) (lf 3195253) (lf 16577388695) (lf 16577388695)) (lf 131406606491851)) (node (node (lf 79790579942186610048679940) (lf 68727060930661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 121506572230805) (lf 3391755) (lf 121506572230805) (lf 121506572230805)) (lf 12953493661) (lf 1761367)) (node (node (lf 81000834017453136196747268) (lf 68727329300565) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1384489) (lf 3162411) (lf 1384489) (lf 1384489)) (lf 42336097181701) (lf 8255135771)) (node (node (lf 9346855575561) (lf 13946297033705294348346) (lf 9346855575561) (lf 9346855575561)) (node (lf 3154485289) (lf 3440973) (lf 3154485289) (lf 3154485289)) (lf 50032947060747) (lf 69825364418639))) (node (node (node (lf 11074084997) (lf 16577781927) (lf 11074084997) (lf 11074084997)) (node (lf 119307280507029) (lf 141304358969569) (lf 119307280507029) (lf 119307280507029)) (node (lf 66524816023593) (lf 3473785) (lf 66524816023593) (lf 66524816023593)) (lf 123709085573321)) (node (node (lf 110512261243017) (lf 69826572574823) (lf 110512261243017) (lf 110512261243017)) (node (lf 52231030431759) (lf 3522833) (lf 52231030431759) (lf 52231030431759)) (lf 35738356244511) (lf 14430036119)) (node (node (lf 112711552835717) (lf 69827109511255) (lf 112711552835717) (lf 112711552835717)) (node (lf 58826892337163) (lf 3227955) (lf 58826892337163) (lf 58826892337163)) (lf 125907840311429) (lf 53332555816989)) (node (node (lf 29139004497941) (lf 114852675792889672658419804) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362412049) (lf 3391829) (lf 4362412049) (lf 4362412049)) (lf 1053962173263995018) (lf 122609976598687))) (node (node (node (lf 2617434119) (lf 16174882985) (lf 2617434119) (lf 2617434119)) (node (lf 50031738724379) (lf 9482770506747171700928) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614280857) (lf 3506557) (lf 136901614280857) (lf 136901614280857)) (lf 8855446076609906966728)) (node (node (lf 5033385995) (lf 132507192090831) (lf 5033385995) (lf 5033385995)) (node (lf 999903581552459926) (lf 3473689) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115691405487) (lf 66526963769417)) (node (node (lf 43433863553039) (lf 1144050661371723958) (lf 43433863553039) (lf 43433863553039)) (node (lf 1053944578930204810) (lf 3506491) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 118211393167559) (lf 139103053766861)) (node (node (lf 117108257235077) (lf 69827243728991) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639445) (lf 3473761) (lf 3825639445) (lf 3825639445)) (lf 12249124504285601103884) (lf 123710025212121))) (node (node (node (lf 13745036271623) (lf 8255266859) (lf 13745036271623) (lf 13745036271623)) (node (lf 981886983952629915) (lf 3416479) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1532075) (lf 1572928) (lf 1532075) (lf 1532075)) (lf 6241820693)) (node (node (lf 42332338626571) (lf 9372022478413690945710) (lf 42332338626571) (lf 42332338626571)) (node (lf 99517145063557) (lf 3408159) (lf 99517145063557) (lf 99517145063557)) (lf 9371810785588751548590) (lf 136904298930377)) (node (node (lf 113809185431687) (lf 141303956299993) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049810447) (lf 3211591) (lf 61026049810447) (lf 61026049810447)) (lf 1477220814650114056) (lf 9298167940976811278492)) (node (node (lf 10256777044239291965446) (lf 9445881521099734106334) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3825655831) (lf 3539303) (lf 3825655831) (lf 3825655831)) (lf 52232104534031) (lf 876645)))) (node (node (node (node (lf 1089541) (lf 7449927751) (lf 1089541) (lf 1089541)) (node (lf 48932092846103) (lf 70926889525345) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558553) (lf 3342709) (lf 35737953558553) (lf 35737953558553)) (lf 131405532684431)) (node (node (lf 92919001325703) (lf 68727060930605) (lf 92919001325703) (lf 92919001325703)) (node (lf 14832345237) (lf 3178765) (lf 14832345237) (lf 14832345237)) (lf 16980123805) (lf 6376054807)) (node (node (lf 112709673787531) (lf 13724936101521842143284) (lf 112709673787531) (lf 112709673787531)) (node (lf 11342766245) (lf 3326251) (lf 11342766245) (lf 11342766245)) (lf 55531042086981) (lf 16846135515)) (node (node (lf 1224988445433233416) (lf 140204713140411) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362461225) (lf 3359055) (lf 4362461225) (lf 4362461225)) (lf 12175328513094859710474) (lf 123710025195727))) (node (node (node (lf 13221601413) (lf 16175128745) (lf 13221601413) (lf 13221601413)) (node (lf 828746454143238280) (lf 141304358772929) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94300641405253634983526424) (lf 3187075) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 123709085573265)) (node (node (lf 7379454317793297612932) (lf 69826572574767) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10551960982613777399822) (lf 3277077) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 69823350956087) (lf 53332287348809)) (node (node (lf 7527046286980976582794) (lf 66528440148023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10994736881380318609451) (lf 3391797) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1630279) (lf 68725987057749)) (node (node (lf 29139004465157) (lf 14020088513050675347548) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908652483279650832) (lf 3359063) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 59928551710789) (lf 8265145767599913156766))) (node (node (node (lf 9597689991) (lf 1117019166727536808) (lf 9597689991) (lf 9597689991)) (node (lf 50031738707979) (lf 3187075) (lf 50031738707979) (lf 50031738707979)) (node (lf 136901614182553) (lf 3408255) (lf 136901614182553) (lf 136901614182553)) (lf 712789)) (node (node (lf 10403029131) (lf 132507192058031) (lf 10403029131) (lf 10403029131)) (node (lf 1351717) (lf 3195163) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 123709622509769)) (node (node (lf 25840603750407) (lf 66528440393817) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926403915789) (lf 3408193) (lf 59926403915789) (lf 59926403915789)) (lf 118211393151111) (lf 139103322218709)) (node (node (lf 1237015) (lf 69826975227999) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741415444) (lf 3162467) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 121510062301325) (lf 141302345490649))) (node (node (node (lf 40133852209159) (lf 16040943819) (lf 40133852209159) (lf 40133852209159)) (node (lf 15944730714125) (lf 3514795) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325083) (lf 1835104) (lf 12819325083) (lf 12819325083)) (lf 102762974726248130400518164)) (node (node (lf 15944059559941) (lf 17248952559) (lf 15944059559941) (lf 15944059559941)) (node (lf 56628540203047) (lf 3522847) (lf 56628540203047) (lf 56628540203047)) (lf 4362592313) (lf 9150593986187843240136)) (node (node (lf 96217938911371) (lf 17249018073) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 3375433) (lf 96218744414351) (lf 96218744414351)) (lf 119310502125705) (lf 53332690034767)) (node (node (lf 100615582834823) (lf 9445881518900173848766) (lf 100615582834823) (lf 100615582834823)) (node (lf 3691307031) (lf 3162479) (lf 3691307031) (lf 3691307031)) (lf 61028197523471) (lf 1925349)))) (node (node (node (node (lf 4630585349) (lf 1958119) (lf 4630585349) (lf 4630585349)) (node (lf 48932092846089) (lf 70926621089857) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279136281) (lf 3252619) (lf 66524279136281) (lf 66524279136281)) (lf 8781587041621250719886)) (node (node (lf 92918464454789) (lf 59930162339885) (lf 92918464454789) (lf 92918464454789)) (node (lf 34636696870935) (lf 3211535) (lf 34636696870935) (lf 34636696870935)) (lf 16979959965) (lf 103367511432038939215052822)) (node (node (lf 86321394720901) (lf 139104664461525) (lf 86321394720901) (lf 86321394720901)) (node (lf 11342749833) (lf 3506479) (lf 11342749833) (lf 11342749833)) (lf 11953940561512800755716) (lf 14967070875)) (node (node (lf 114908697043081) (lf 1144052860663316666) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583834159) (lf 3490127) (lf 7583834159) (lf 7583834159)) (lf 129206509478091) (lf 140202833862871))) (node (node (node (lf 7231862348606289805445) (lf 16712081637) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 972878684850667656) (lf 141304224686305) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107875993) (lf 3277179) (lf 101717107875993) (lf 101717107875993)) (lf 114912724066449)) (node (node (lf 1006739467) (lf 61030076637231) (lf 1006739467) (lf 1006739467)) (node (lf 122606218076311) (lf 3211543) (lf 122606218076311) (lf 122606218076311)) (lf 34638576082975) (lf 48934106505241)) (node (node (lf 17043571204107) (lf 13798732086115580952630) (lf 17043571204107) (lf 17043571204107)) (node (lf 102816082665643) (lf 3424567) (lf 102816082665643) (lf 102816082665643)) (lf 56630687899719) (lf 68725987057693)) (node (node (lf 10182981046451145187332) (lf 16980599029) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 483381) (lf 3391835) (lf 483381) (lf 483381)) (lf 59928551710733) (lf 9371950412022486253726))) (node (node (node (lf 10134610055) (lf 7449976939) (lf 10134610055) (lf 10134610055)) (node (lf 10404369013426501148682) (lf 3252619) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1531963) (lf 3539327) (lf 1531963) (lf 1531963)) (lf 1761493)) (node (node (lf 11476787339) (lf 140203773485263) (lf 11476787339) (lf 11476787339)) (node (lf 10773132750418941878276) (lf 3326235) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 140200686117023) (lf 119311441666201)) (node (node (lf 81604190059559036492267526) (lf 66528305946681) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11611185293) (lf 3522881) (lf 11611185293) (lf 11611185293)) (lf 1035945575865442438) (lf 139103322218653)) (node (node (lf 47830433718279) (lf 115457138711704186634747966) (lf 47830433718279) (lf 47830433718279)) (node (lf 1482901) (lf 3309923) (lf 1482901) (lf 1482901)) (lf 936861435992506508) (lf 141302345474257))) (node (node (node (lf 40133315338245) (lf 15772246187) (lf 40133315338245) (lf 40133315338245)) (node (lf 1279038238836817932) (lf 3383707) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16845856923) (lf 2080894) (lf 16845856923) (lf 16845856923)) (lf 14564368533)) (node (node (lf 42334217707533) (lf 140753663541456) (lf 42334217707533) (lf 42334217707533)) (node (lf 10847144912192706764806) (lf 3309861) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12953575609) (lf 1794139)) (node (node (lf 113810124955783) (lf 69827377979483) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384971407) (lf 3490121) (lf 131403384971407) (lf 131403384971407)) (lf 14564335817) (lf 69825498701911)) (node (node (lf 118208171532423) (lf 70927023841393) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639143) (lf 3375473) (lf 12416639143) (lf 12416639143)) (lf 12322920480632667160590) (lf 7852630117))))) (node (node (node (node (node (lf 90117) (lf 2007269) (lf 90117) (lf 90117)) (node (lf 963870386419851398) (lf 70927023808577) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16577454263) (lf 3506545) (lf 16577454263) (lf 16577454263)) (lf 122609573945487)) (node (node (lf 40133852274697) (lf 68726792478797) (lf 40133852274697) (lf 40133852274697)) (node (lf 1279072873654419468) (lf 3178761) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 16980074669) (lf 14295802005)) (node (node (lf 80999653353768227677749252) (lf 66528306045013) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059360903) (lf 3326247) (lf 100617059360903) (lf 100617059360903)) (lf 1613893) (lf 6376087579)) (node (node (lf 7600842263877932630150) (lf 69827243499579) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071952929991475342) (lf 3342667) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 58829174317131) (lf 69825364451407))) (node (node (node (lf 78582687194285503361908741) (lf 16040911047) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10330573028832560971784) (lf 141304359002337) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524279119913) (lf 3408249) (lf 66524279119913) (lf 66524279119913)) (lf 123709085573325)) (node (node (lf 92919001391241) (lf 69826572574827) (lf 92919001391241) (lf 92919001391241)) (node (lf 34636696838159) (lf 3440913) (lf 34636696838159) (lf 34636696838159)) (lf 1135009372759752860) (lf 14967038151)) (node (node (lf 112711552868493) (lf 1135041811574325428) (lf 112711552868493) (lf 112711552868493)) (node (lf 25841543503883) (lf 3326257) (lf 25841543503883) (lf 25841543503883)) (lf 112713432342661) (lf 1810525)) (node (node (lf 114358941221000) (lf 68727732084829) (lf 114358941221000) (lf 114358941221000)) (node (lf 4362444817) (lf 3277139) (lf 4362444817) (lf 4362444817)) (lf 120410416439435) (lf 140202699612367))) (node (node (node (lf 4764803079) (lf 15369576617) (lf 4764803079) (lf 4764803079)) (node (lf 50029859676187) (lf 141303956119745) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184565) (lf 3416479) (lf 136902151184565) (lf 136902151184565)) (lf 123709085524113)) (node (node (lf 2885804043) (lf 110621361578709332567834670) (lf 2885804043) (lf 2885804043)) (node (lf 122608365592719) (lf 3375385) (lf 122608365592719) (lf 122608365592719)) (lf 69823216607263) (lf 66526426865737)) (node (node (lf 43431850270727) (lf 140204310323383) (lf 43431850270727) (lf 43431850270727)) (node (lf 102816082649227) (lf 3326265) (lf 102816082649227) (lf 102816082649227)) (lf 56630151012359) (lf 123709890977997)) (node (node (lf 99516339658901) (lf 2089087) (lf 99516339658901) (lf 99516339658901)) (node (lf 1532087) (lf 3375457) (lf 1532087) (lf 1532087)) (lf 12249052438445024641036) (lf 1585337444088922204))) (node (node (node (lf 13356032135) (lf 7449960523) (lf 13356032135) (lf 13356032135)) (node (lf 102815008776331) (lf 3326211) (lf 102815008776331) (lf 102815008776331)) (node (lf 8254873627) (lf 1376296) (lf 8254873627) (lf 8254873627)) (lf 5973385285)) (node (node (lf 7453250302387237781643) (lf 131407143362735) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517413531813) (lf 3490077) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 136903762026697)) (node (node (lf 113809185431691) (lf 13872528070710259286072) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228243471) (lf 3260741) (lf 4228243471) (lf 4228243471)) (lf 48933166948361) (lf 9298167940976811344076)) (node (node (lf 47832446984199) (lf 141304358756543) (lf 47832446984199) (lf 47832446984199)) (node (lf 1499191) (lf 3359079) (lf 1499191) (lf 1499191)) (lf 61028197556295) (lf 1153045214564909264)))) (node (node (node (node (lf 1138821) (lf 15369543845) (lf 1138821) (lf 1138821)) (node (lf 48929945346069) (lf 70926889590897) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 3228021) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122609439694991)) (node (node (lf 84122371432583) (lf 62129722662989) (lf 84122371432583) (lf 84122371432583)) (node (lf 10537361549) (lf 3440907) (lf 10537361549) (lf 10537361549)) (lf 16980123829) (lf 6376071255)) (node (node (lf 81000834017453136398098436) (lf 68727329169461) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3825541129) (lf 3244331) (lf 3825541129) (lf 3825541129)) (lf 55531042054213) (lf 104576584825608357357895706)) (node (node (lf 1140973581) (lf 13946306040904549089338) (lf 1140973581) (lf 1140973581)) (node (lf 4362461229) (lf 3457357) (lf 4362461229) (lf 4362461229)) (lf 58829040082955) (lf 52232641437727))) (node (node (node (lf 13221568645) (lf 15503777959) (lf 13221568645) (lf 13221568645)) (node (lf 101715094462601) (lf 141304358969537) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023577) (lf 3506553) (lf 66524816023577) (lf 66524816023577)) (lf 132505178595529)) (node (node (lf 6198790635083801870468) (lf 62129856897103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10551816850382935736334) (lf 3178773) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 69823350956091) (lf 16577650839)) (node (node (lf 112711552966797) (lf 69827109511223) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438747488267) (lf 3277107) (lf 32438747488267) (lf 32438747488267)) (lf 1026932878649892996) (lf 68725718605901)) (node (node (lf 46731190542357) (lf 14020102025499227619436) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583834153) (lf 3473749) (lf 7583834153) (lf 7583834153)) (lf 1053962173398212746) (lf 140202699579551))) (node (node (node (lf 4764917767) (lf 16711753897) (lf 4764917767) (lf 4764917767)) (node (lf 32437673615371) (lf 9482770506747171569856) (lf 32437673615371) (lf 32437673615371)) (node (lf 106115288604825) (lf 3539325) (lf 106115288604825) (lf 106115288604825)) (lf 8265082710607389065360)) (node (node (lf 5033517067) (lf 132507192090799) (lf 5033517067) (lf 5033517067)) (node (lf 999903581552459918) (lf 3490073) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115691405471) (lf 53332287234073)) (node (node (lf 25840603750411) (lf 1117028512710705334) (lf 25840603750411) (lf 25840603750411)) (node (lf 1053944579064422538) (lf 3211583) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 127007486189767) (lf 121510733389981)) (node (node (lf 117110136316053) (lf 69827243728959) (lf 117110136316053) (lf 117110136316053)) (node (lf 7852204085) (lf 3490145) (lf 7852204085) (lf 7852204085)) (lf 121509793849541) (lf 123710025212113))) (node (node (node (lf 22541129293831) (lf 7181262891) (lf 22541129293831) (lf 22541129293831)) (node (lf 981886983818403978) (lf 3449251) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1532059) (lf 1638472) (lf 1532059) (lf 1532059)) (lf 7852433477)) (node (node (lf 24740957888523) (lf 1974385) (lf 24740957888523) (lf 24740957888523)) (node (lf 1026919682362613892) (lf 3440927) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 9371810785588751548574) (lf 123709622395033)) (node (node (lf 96217938927759) (lf 16712130777) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770711055) (lf 3260743) (lf 34637770711055) (lf 34637770711055)) (lf 12101460469257547055112) (lf 9298154428528259072156)) (node (node (lf 87421443301511) (lf 9445881521099734106302) (lf 87421443301511) (lf 87421443301511)) (node (lf 7986421815) (lf 3359083) (lf 7986421815) (lf 7986421815)) (lf 61028197556239) (lf 876647)))) (node (node (node (node (lf 872488965) (lf 7986798663) (lf 872488965) (lf 872488965)) (node (lf 31337759285257) (lf 70926889525313) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 3162487) (lf 66524816023607) (lf 66524816023607)) (lf 131406606491791)) (node (node (lf 110511187370119) (lf 62129722466349) (lf 110511187370119) (lf 110511187370119)) (node (lf 990878240020267148) (lf 3195149) (lf 990878240020267148) (lf 990878240020267148)) (lf 12148121757) (lf 7986667591)) (node (node (lf 95118293049483) (lf 139104933028069) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168335497) (lf 3391789) (lf 101716168335497) (lf 101716168335497)) (lf 46734412128261) (lf 14832853147)) (node (node (lf 79724190736521) (lf 139105067163867) (lf 79724190736521) (lf 79724190736521)) (node (lf 3154452497) (lf 3408207) (lf 3154452497) (lf 3154452497)) (lf 12175328519691929477130) (lf 140202833862875))) (node (node (node (lf 11074183301) (lf 16711999689) (lf 11074183301) (lf 11074183301)) (node (lf 972861642219094152) (lf 141304224751857) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719529) (lf 3195259) (lf 106115288719529) (lf 106115288719529)) (lf 132505178595473)) (node (node (lf 7379454317793767399558) (lf 62129856700463) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10551960982613777367054) (lf 3293461) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 35738356146207) (lf 66526963769431)) (node (node (lf 7527046286980775231620) (lf 69826975162455) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10994736874783114616842) (lf 3424565) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 47834058006599) (lf 53332555767837)) (node (node (lf 46731190509573) (lf 14020102025498824900700) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124835161132335144) (lf 3424599) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 42336231399437) (lf 9371954918371161194654))) (node (node (node (lf 10134560903) (lf 1117024664419893416) (lf 10134560903) (lf 10134560903)) (node (lf 10404224882845128286218) (lf 3195139) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 7084382990303170461848) (lf 3441023) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 745557)) (node (node (lf 11476770955) (lf 140203907735759) (lf 11476770955) (lf 11476770955)) (node (lf 24741763391493) (lf 3244315) (lf 24741763391493) (lf 24741763391493)) (lf 140200686117047) (lf 136904298930391)) (node (node (lf 43432789794823) (lf 66528440393785) (lf 43432789794823) (lf 43432789794823)) (node (lf 11068532857727317475340) (lf 3440961) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 127007486173319) (lf 123709890928797)) (node (node (lf 17044108140551) (lf 69826975227967) (lf 17044108140551) (lf 17044108140551)) (node (lf 1515701) (lf 3195235) (lf 1515701) (lf 1515701)) (lf 121509793800333) (lf 141302345490641))) (node (node (node (lf 40134925950983) (lf 16040943787) (lf 40134925950983) (lf 40134925950983)) (node (lf 51129237069845) (lf 3522821) (lf 51129237069845) (lf 51129237069845)) (node (lf 16845889723) (lf 1966192) (lf 16845889723) (lf 16845889723)) (lf 14832836821)) (node (node (lf 42332338626565) (lf 16175194321) (lf 42332338626565) (lf 42332338626565)) (node (lf 56628540137479) (lf 3178789) (lf 56628540137479) (lf 56628540137479)) (lf 70922862583865) (lf 8265118743802991411352)) (node (node (lf 113810124955787) (lf 9445854497302812229816) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384971431) (lf 3408201) (lf 131403384971431) (lf 131403384971431)) (lf 13490512009) (lf 69825498701915)) (node (node (lf 118207768879239) (lf 9408965512754617893054) (lf 118207768879239) (lf 118207768879239)) (node (lf 7986405399) (lf 3244399) (lf 7986405399) (lf 7986405399)) (lf 61029271330831) (lf 1925351)))) (node (node (node (node (lf 1409392645) (lf 2023655) (lf 1409392645) (lf 1409392645)) (node (lf 10330428896601853558792) (lf 70926620958785) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542185) (lf 3277175) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297806)) (node (node (lf 110510650499205) (lf 68726792233005) (lf 110510650499205) (lf 110510650499205)) (node (lf 52228882915351) (lf 3244303) (lf 52228882915351) (lf 52228882915351)) (lf 864793395117523100) (lf 14967054551)) (node (node (lf 95117487743109) (lf 139104664330421) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416524425) (lf 3522863) (lf 12416524425) (lf 12416524425)) (lf 11953940565910847266820) (lf 16846119115)) (node (node (lf 79724123619464) (lf 1135045110511911098) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583686673) (lf 3539279) (lf 7583686673) (lf 7583686673)) (lf 113813212455051) (lf 123710025162911))) (node (node (node (lf 1105927) (lf 16175112393) (lf 1105927) (lf 1105927)) (node (lf 972878684850651272) (lf 141304224686273) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 136901614297257) (lf 3309947) (lf 136901614297257) (lf 136901614297257)) (lf 132506252353741)) (node (node (lf 1812045835) (lf 69826438291535) (lf 1812045835) (lf 1812045835)) (node (lf 105014032031887) (lf 3227927) (lf 105014032031887) (lf 105014032031887)) (lf 69823216705583) (lf 66526426882073)) (node (node (lf 25839664226315) (lf 140204444672231) (lf 25839664226315) (lf 25839664226315)) (node (lf 96218878664843) (lf 3506487) (lf 96218878664843) (lf 96218878664843)) (lf 47833655336967) (lf 68725718556749)) (node (node (lf 10182981059645553180693) (lf 16980599005) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 483383) (lf 3473755) (lf 483383) (lf 483383)) (lf 51132458639373) (lf 1843297))) (node (node (node (lf 11208351879) (lf 8255283307) (lf 11208351879) (lf 11208351879)) (node (lf 87421711769739) (lf 3260675) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341803) (lf 1179664) (lf 4228341803) (lf 4228341803)) (lf 1794261)) (node (node (lf 13624270987) (lf 140203773485231) (lf 13624270987) (lf 13624270987)) (node (lf 10773348927599370633253) (lf 3375389) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 105015911243935) (lf 136903762043033)) (node (node (lf 81605370723237347941498886) (lf 13872528070710259515480) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 95119165653132) (lf 3547567) (lf 95119165653132) (lf 95119165653132)) (lf 1646665) (lf 139103053717709)) (node (node (lf 47832447000599) (lf 115457138711704186634616894) (lf 47832447000599) (lf 47832447000599)) (node (lf 2007221) (lf 3342691) (lf 2007221) (lf 2007221)) (lf 990906280989769868) (lf 141302345441489))) (node (node (node (lf 22541666164741) (lf 1126030764498567338) (lf 22541666164741) (lf 22541666164741)) (node (lf 10478164980977407000588) (lf 3408135) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12953542829) (lf 14832804037)) (node (node (lf 24740957888517) (lf 2007157) (lf 24740957888517) (lf 24740957888517)) (node (lf 10847144912193109417990) (lf 3326245) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 17248559295) (lf 6241869899)) (node (node (lf 113811198697607) (lf 69827377979451) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015105872015) (lf 3539273) (lf 105015105872015) (lf 105015105872015)) (lf 119311039013001) (lf 53332690001951)) (node (node (lf 118209782210711) (lf 70927023841377) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639127) (lf 3408241) (lf 12416639127) (lf 12416639127)) (lf 12322920488879339945998) (lf 7315693637))))) (node (node (node (node (node (lf 90119) (lf 1876165) (lf 90119) (lf 90119)) (node (lf 1253401) (lf 70927023743073) (lf 1253401) (lf 1253401)) (node (lf 12282290327) (lf 3539313) (lf 12282290327) (lf 12282290327)) (lf 131405532717255)) (node (node (lf 40134926016521) (lf 68726792478765) (lf 40134926016521) (lf 40134926016521)) (node (lf 86322065875085) (lf 3293449) (lf 86322065875085) (lf 86322065875085)) (lf 16980074653) (lf 16443416725)) (node (node (lf 81000833945388945089052676) (lf 66528306044981) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981128999046) (lf 3457321) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 46734412161093) (lf 8255135819)) (node (node (lf 7600842271574514024582) (lf 67627146502203) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664260750) (lf 3375437) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 43435877294091) (lf 52232909873183))) (node (node (node (lf 9463472261) (lf 16040911015) (lf 9463472261) (lf 9463472261)) (node (lf 84122774184073) (lf 141304359002305) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279119897) (lf 3424633) (lf 66524279119897) (lf 66524279119897)) (lf 132505178595533)) (node (node (lf 110511187435657) (lf 62129856929871) (lf 110511187435657) (lf 110511187435657)) (node (lf 52228882882575) (lf 3457297) (lf 52228882882575) (lf 52228882882575)) (lf 1564735) (lf 16577716439)) (node (node (lf 95118293049477) (lf 2023543) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438613270539) (lf 3162419) (lf 32438613270539) (lf 32438613270539)) (lf 125908377215173) (lf 53332555817037)) (node (node (lf 1220629) (lf 68727732019293) (lf 1220629) (lf 1220629)) (node (lf 7583834157) (lf 3293523) (lf 7583834157) (lf 7583834157)) (lf 129206509461643) (lf 122610245034143))) (node (node (node (lf 1543626759) (lf 16712081609) (lf 1543626759) (lf 1543626759)) (node (lf 32437539397643) (lf 141303419248833) (lf 32437539397643) (lf 32437539397643)) (node (lf 101716973658265) (lf 3441021) (lf 101716973658265) (lf 101716973658265)) (lf 132505178546321)) (node (node (lf 5033287691) (lf 110621361574202983892762670) (lf 5033287691) (lf 5033287691)) (node (lf 855771350710796430) (lf 3408153) (lf 855771350710796430) (lf 855771350710796430)) (lf 96114251527134608856891438) (lf 48933972287513)) (node (node (lf 25840603766799) (lf 140204310192311) (lf 25840603766799) (lf 25840603766799)) (node (lf 129205167055019) (lf 3359035) (lf 129205167055019) (lf 129205167055019)) (lf 12027736550504451858438) (lf 139103322218715)) (node (node (lf 117108525703317) (lf 70927023595583) (lf 117108525703317) (lf 117108525703317)) (node (lf 12483739828) (lf 3408225) (lf 12483739828) (lf 12483739828)) (lf 12249124496039062568972) (lf 1585337444088922200))) (node (node (node (lf 7305658333200028598407) (lf 7449960491) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751532957843482) (lf 1409068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 5973385237)) (node (node (lf 1155085) (lf 140203773255855) (lf 1155085) (lf 1155085)) (node (lf 95119098552453) (lf 3522845) (lf 95119098552453) (lf 95119098552453)) (lf 140200551833759) (lf 119311307448473)) (node (node (lf 87420906365063) (lf 13872528070710125068344) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600047) (lf 3293509) (lf 7449600047) (lf 7449600047)) (lf 1477229061188665412) (lf 8265136760400524181660)) (node (node (lf 10256632915856673923078) (lf 140204578824415) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228325431) (lf 3424615) (lf 4228325431) (lf 4228325431)) (lf 43435743043599) (lf 1153045214430691536)))) (node (node (node (node (lf 1138823) (lf 1892455) (lf 1138823) (lf 1138823)) (node (lf 31337759301641) (lf 70926889590881) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515577) (lf 3277173) (lf 1515577) (lf 1515577)) (lf 131405532717199)) (node (node (lf 92918464454791) (lf 62129722662957) (lf 92918464454791) (lf 92918464454791)) (node (lf 14832345243) (lf 3457291) (lf 14832345243) (lf 14832345243)) (lf 12953428125) (lf 7986683991)) (node (node (lf 86321394720907) (lf 13724936103172250566708) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920724715757726105608) (lf 3260715) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 46734143692805) (lf 14967087323)) (node (node (lf 1140973577) (lf 140204713140459) (lf 1140973577) (lf 1140973577)) (node (lf 3154485265) (lf 3490125) (lf 3154485265) (lf 3154485265)) (lf 50033081278475) (lf 69825364418591))) (node (node (node (lf 10000375941) (lf 16712081639) (lf 10000375941) (lf 10000375941)) (node (lf 119307280507017) (lf 141304358904033) (lf 119307280507017) (lf 119307280507017)) (node (lf 66524279021593) (lf 3539321) (lf 66524279021593) (lf 66524279021593)) (lf 114912858284177)) (node (node (lf 7379382255801213173892) (lf 62129856897071) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10551960965571011592206) (lf 3195157) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35738356211759) (lf 9076798002144061472918)) (node (node (lf 6346382602072256233604) (lf 66528440279127) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 3309875) (lf 58827831894059) (lf 58827831894059)) (lf 1026937276696404100) (lf 51133398229021)) (node (node (lf 46730922074117) (lf 14020102025499227619420) (lf 46730922074117) (lf 46730922074117)) (node (lf 7583637521) (lf 3490133) (lf 7583637521) (lf 7583637521)) (lf 1679437) (lf 140202699514015))) (node (node (node (lf 4765048839) (lf 1117024664420122824) (lf 4765048839) (lf 4765048839)) (node (lf 50029859659787) (lf 9482761497348356702400) (lf 50029859659787) (lf 50029859659787)) (node (lf 136902151184553) (lf 3359103) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906933904)) (node (node (lf 80396297311661228071944203) (lf 140203907735783) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 999903581552427150) (lf 3522841) (lf 999903581552427150) (lf 999903581552427150)) (lf 140200686117051) (lf 66526963769369)) (node (node (lf 43432789794827) (lf 1144050110474928310) (lf 43432789794827) (lf 43432789794827)) (node (lf 1417261) (lf 3350935) (lf 1417261) (lf 1417261)) (lf 113812943986823) (lf 139103053766813)) (node (node (lf 954862087250813060) (lf 69827243663423) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3557072917) (lf 3514795) (lf 3557072917) (lf 3557072917)) (lf 112713566560397) (lf 141302345490653))) (node (node (node (lf 40133315338247) (lf 109412288176133265261412394) (lf 40133315338247) (lf 40133315338247)) (node (lf 981886983952621706) (lf 3457285) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2056379) (lf 1671244) (lf 2056379) (lf 2056379)) (lf 5704818709)) (node (node (lf 42333143932939) (lf 7584211053) (lf 42333143932939) (lf 42333143932939)) (node (lf 1026919682631049348) (lf 3473695) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 9371806279240076607646) (lf 136904298930329)) (node (node (lf 113810124972175) (lf 16712114393) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943849737030778894) (lf 3293511) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1477229061188665352) (lf 9298167940976408625308)) (node (node (lf 100615985504407) (lf 9445881521099733975230) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309015) (lf 3457387) (lf 4228309015) (lf 4228309015)) (lf 61029271330887) (lf 194620672491620)))) (node (node (node (node (lf 1409359877) (lf 6912794663) (lf 1409359877) (lf 1409359877)) (node (lf 48929945329673) (lf 70926889394241) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772715033) (lf 3211639) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862)) (node (node (lf 110512261111943) (lf 68726792429645) (lf 110512261111943) (lf 110512261111943)) (node (lf 1302559) (lf 3244301) (lf 1302559) (lf 1302559)) (lf 16980025517) (lf 5839052823)) (node (node (lf 112710479093899) (lf 139104933028021) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416524455) (lf 3359023) (lf 12416524455) (lf 12416524455)) (lf 55530505150469) (lf 14967070923)) (node (node (lf 114908697059469) (lf 140204578791611) (lf 114908697059469) (lf 114908697059469)) (node (lf 7583686697) (lf 3440975) (lf 7583686697) (lf 7583686697)) (lf 12175328519692063694858) (lf 123710025195679))) (node (node (node (lf 13221666949) (lf 16711999657) (lf 13221666949) (lf 13221666949)) (node (lf 972878684850667668) (lf 141304224751841) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 3219847) (lf 106115288719513) (lf 106115288719513)) (lf 123709085556937)) (node (node (lf 7379454317793767399556) (lf 69826438324303) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 86441664369572064459407374) (lf 3326229) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 69823350956079) (lf 53332287348761)) (node (node (lf 7527046286980976582788) (lf 69826975031351) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10994736881380184383498) (lf 3506485) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 56630151028807) (lf 68725987057741)) (node (node (lf 46732801187861) (lf 17249050875) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124825265393434640) (lf 3539287) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 59929625469003) (lf 9371954918371161129118))) (node (node (node (lf 11208302727) (lf 1117024664285675688) (lf 11208302727) (lf 11208302727)) (node (lf 10404368998033204142090) (lf 3219847) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9150449853405433594008) (lf 3473791) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 745559)) (node (node (lf 13624254603) (lf 140203907735727) (lf 13624254603) (lf 13624254603)) (node (lf 55528894308389) (lf 3277083) (lf 55528894308389) (lf 55528894308389)) (lf 106115691307167) (lf 123709622509721)) (node (node (lf 43433863536647) (lf 66528440164409) (lf 43433863536647) (lf 43433863536647)) (node (lf 11611234469) (lf 3473729) (lf 11611234469) (lf 11611234469)) (lf 1035945575865450695) (lf 139103322218701)) (node (node (lf 30238650343447) (lf 69826438225983) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622741) (lf 3228003) (lf 12416622741) (lf 12416622741)) (lf 990906280989769924) (lf 123709890961617))) (node (node (node (lf 13745036271621) (lf 16846250187) (lf 13745036271621) (lf 13745036271621)) (node (lf 51129237069837) (lf 3547567) (lf 51129237069837) (lf 51129237069837)) (node (lf 12550758555) (lf 2031736) (lf 12550758555) (lf 12550758555)) (lf 14564368581)) (node (node (lf 24740957921293) (lf 141303419363537) (lf 24740957921293) (lf 24740957921293)) (node (lf 10846928735012546469894) (lf 3227941) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 8657575993) (lf 9150593986187843240088)) (node (node (lf 113811198697611) (lf 2056315) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105904783) (lf 3424585) (lf 105015105904783) (lf 105015105904783)) (lf 14564270277) (lf 53332690034719)) (node (node (lf 118209782161559) (lf 2105473) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 3260783) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12322920488879339946054) (lf 15705358564)))) (node (node (node (node (lf 4630618117) (lf 1892551) (lf 4630618117) (lf 4630618117)) (node (lf 10330573011789929414664) (lf 70926084087873) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953542169) (lf 3309943) (lf 35737953542169) (lf 35737953542169)) (lf 8781650092566125265038)) (node (node (lf 92919001325701) (lf 110016824881924623630630956) (lf 92919001325701) (lf 92919001325701)) (node (lf 34636696870927) (lf 3326223) (lf 34636696870927) (lf 34636696870927)) (lf 1135012671697354924) (lf 14564384967)) (node (node (lf 112709673787525) (lf 134705544077493) (lf 112709673787525) (lf 112709673787525)) (node (lf 828755251310133384) (lf 3211569) (lf 828755251310133384) (lf 828755251310133384)) (lf 11953940565911115702276) (lf 14698504347)) (node (node (lf 936828446616682632) (lf 1144052309766652090) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362444841) (lf 3162451) (lf 4362444841) (lf 4362444841)) (lf 129207314784459) (lf 140202833862863))) (node (node (node (lf 1006706695) (lf 16175112361) (lf 1006706695) (lf 1006706695)) (node (lf 1269787) (lf 141304224555201) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 3342715) (lf 136901614297241) (lf 136901614297241)) (lf 123709085556881)) (node (node (lf 2885787659) (lf 69826438291503) (lf 2885787659) (lf 2885787659)) (node (lf 105014031999119) (lf 3277079) (lf 105014031999119) (lf 105014031999119)) (lf 69823216705567) (lf 53332287332425)) (node (node (lf 43431850270731) (lf 140204444672215) (lf 43431850270731) (lf 43431850270731)) (node (lf 129204361732267) (lf 3178809) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359175) (lf 51132995575837)) (node (node (lf 10182981059645284720644) (lf 17249050845) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 168229171806260) (lf 3490139) (lf 168229171806260) (lf 168229171806260)) (lf 59928551661581) (lf 12987084341976450695256))) (node (node (node (lf 13355835527) (lf 7315742795) (lf 13355835527) (lf 13355835527)) (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341787) (lf 1245208) (lf 4228341787) (lf 4228341787)) (lf 1794263)) (node (node (lf 11476885643) (lf 131407411798191) (lf 11476885643) (lf 11476885643)) (node (lf 10773348923201055662084) (lf 3391773) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 140200551866543) (lf 123709622493385)) (node (node (lf 81605370723245044522893318) (lf 13872528070710259515448) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 3178821) (lf 1433647) (lf 1433647)) (lf 48933166964805) (lf 121510330736797)) (node (node (lf 30238650327047) (lf 115457138711704186097745982) (lf 30238650327047) (lf 30238650327047)) (node (lf 12148056213) (lf 3391845) (lf 12148056213) (lf 12148056213)) (lf 990904631520952460) (lf 1013431976714764496))) (node (node (node (lf 40133852209157) (lf 68727060930667) (lf 40133852209157) (lf 40133852209157)) (node (lf 1279072873654468628) (lf 3424519) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 12953542813) (lf 16443482325)) (node (node (lf 42333143932933) (lf 68727597867109) (lf 42333143932933) (lf 42333143932933)) (node (lf 100617059377319) (lf 3211559) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744825) (lf 8255152219)) (node (node (lf 113811198828687) (lf 68727731871803) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458745999) (lf 3244363) (lf 131404458745999) (lf 131404458745999)) (lf 7969930299079227113608) (lf 69825498701903)) (node (node (lf 963857191877664902) (lf 70927023841345) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16577405111) (lf 3441009) (lf 16577405111) (lf 16577405111)) (lf 12322920488879339913230) (lf 7852564549))))) (node (node (node (node (node (lf 141837671120900) (lf 1876133) (lf 141837671120900) (lf 141837671120900)) (node (lf 13745439023113) (lf 70927023743041) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577388711) (lf 3178869) (lf 16577388711) (lf 16577388711)) (lf 113813078204559)) (node (node (lf 40134926082057) (lf 59930564993069) (lf 40134926082057) (lf 40134926082057)) (node (lf 10537361557) (lf 3358987) (lf 10537361557) (lf 10537361557)) (lf 12953493677) (lf 9003002018649834291348)) (node (node (lf 81000834017446539126980612) (lf 66528305913909) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981531652230) (lf 3522857) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 55530505183301) (lf 6107521051)) (node (node (lf 1187857) (lf 13946306041455445885018) (lf 1187857) (lf 1187857)) (node (lf 1071961176664227982) (lf 3391821) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 58829979623499) (lf 69825364451359))) (node (node (node (lf 10000343173) (lf 16577781959) (lf 10000343173) (lf 10000343173)) (node (lf 101715094462613) (lf 141304358969585) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953443865) (lf 3449251) (lf 35737953443865) (lf 35737953443865)) (lf 114912858316945)) (node (node (lf 110512261177481) (lf 62129856929839) (lf 110512261177481) (lf 110512261177481)) (node (lf 52231030431767) (lf 3490065) (lf 52231030431767) (lf 52231030431767)) (lf 35738356244527) (lf 14967038103)) (node (node (lf 112710479093893) (lf 69827109511271) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 3195187) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 68725987057755)) (node (node (lf 15944596496389) (lf 68727329366109) (lf 15944596496389) (lf 15944596496389)) (node (lf 7583670289) (lf 3342675) (lf 7583670289) (lf 7583670289)) (lf 981897982156300426) (lf 140202699612319))) (node (node (node (lf 4764852231) (lf 16712081577) (lf 4764852231) (lf 4764852231)) (node (lf 50029725442059) (lf 9482770506747171700960) (lf 50029725442059) (lf 50029725442059)) (node (lf 136901614280873) (lf 3473789) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353681)) (node (node (lf 2885902347) (lf 140203907735787) (lf 2885902347) (lf 2885902347)) (node (lf 999886538786652302) (lf 3424537) (lf 999886538786652302) (lf 999886538786652302)) (lf 96114251522628260181950494) (lf 66526426865689)) (node (node (lf 43432789811215) (lf 1144050661371723990) (lf 43432789811215) (lf 43432789811215)) (node (lf 129204361715851) (lf 3391803) (lf 129204361715851) (lf 129204361715851)) (lf 12027736550504854511622) (lf 123709890977949)) (node (node (lf 99516071190661) (lf 69827243729007) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 3440993) (lf 1482805) (lf 1482805)) (lf 12249124504285601153036) (lf 1585337444088905816))) (node (node (node (lf 1122313) (lf 8255266891) (lf 1122313) (lf 1122313)) (node (lf 981871590655615114) (lf 3391749) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564859) (lf 1425454) (lf 1564859) (lf 1564859)) (lf 7852499029)) (node (node (lf 15944059559947) (lf 9372026984762366017742) (lf 15944059559947) (lf 15944059559947)) (node (lf 125905692598437) (lf 3359007) (lf 125905692598437) (lf 125905692598437)) (lf 140200551768223) (lf 136903762026649)) (node (node (lf 96216999387271) (lf 16712130805) (lf 96216999387271) (lf 96216999387271)) (node (lf 7449468943) (lf 3342661) (lf 7449468943) (lf 7449468943)) (lf 12101460469257547055112) (lf 9298167940976811344028)) (node (node (lf 10256777044238889312262) (lf 140204578693311) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825655847) (lf 3457383) (lf 3825655847) (lf 3825655847)) (lf 61029271330891) (lf 843877)))) (node (node (node (node (lf 9262121092) (lf 7986864231) (lf 9262121092) (lf 9262121092)) (node (lf 48929945346057) (lf 70926889590849) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558569) (lf 3309941) (lf 35737953558569) (lf 35737953558569)) (lf 131406606491847)) (node (node (lf 110510650499207) (lf 68727060930637) (lf 110510650499207) (lf 110510650499207)) (node (lf 10537312397) (lf 3522827) (lf 10537312397) (lf 10537312397)) (lf 16980123821) (lf 5973401623)) (node (node (lf 95117487743115) (lf 13724918087123332661300) (lf 95117487743115) (lf 95117487743115)) (node (lf 92919941079177) (lf 3309867) (lf 92919941079177) (lf 92919941079177)) (lf 55530236715013) (lf 14832853195)) (node (node (lf 1140957193) (lf 140204713140443) (lf 1140957193) (lf 1140957193)) (node (lf 7583686701) (lf 3539277) (lf 7583686701) (lf 7583686701)) (lf 58829979607051) (lf 69825364353055))) (node (node (node (lf 11074117765) (lf 16175128777) (lf 11074117765) (lf 11074117765)) (node (lf 119309428007063) (lf 141304358904001) (lf 119309428007063) (lf 119309428007063)) (node (lf 94298575369917379513745432) (lf 3162491) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 132506252353743)) (node (node (lf 7379454313395251101828) (lf 69826572574799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10551960982613777399830) (lf 3227925) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 35738356211743) (lf 1777753)) (node (node (lf 7526974222789667537028) (lf 66528440279095) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994520702001000833034) (lf 3326259) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 1026937276964839556) (lf 68725718605853)) (node (node (lf 46732801155093) (lf 14020102025499227553884) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583834129) (lf 3539285) (lf 7583834129) (lf 7583834129)) (lf 51132458688581) (lf 9371954918371161194702))) (node (node (node (lf 79187223900077411688054791) (lf 1117024664420122792) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 50031738740763) (lf 3162371) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184537) (lf 3383707) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609772716176)) (node (node (lf 9597722763) (lf 132507192058063) (lf 9597722763) (lf 9597722763)) (node (lf 8191210140077751713934) (lf 3162395) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691372719) (lf 66526426767385)) (node (node (lf 43433863536651) (lf 2039929) (lf 43433863536651) (lf 43433863536651)) (node (lf 7315234829) (lf 3375425) (lf 7315234829) (lf 7315234829)) (lf 118210990497927) (lf 123709890928845)) (node (node (lf 954862087519248516) (lf 69827243532351) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7852171285) (lf 3539297) (lf 7852171285) (lf 7852171285)) (lf 121509793849485) (lf 123710025179345))) (node (node (node (lf 22541666164743) (lf 16846282987) (lf 22541666164743) (lf 22541666164743)) (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 12819325099) (lf 1687630) (lf 12819325099) (lf 12819325099)) (lf 7852433429)) (node (node (lf 42334217674763) (lf 1657395039200723052) (lf 42334217674763) (lf 42334217674763)) (node (lf 1368103) (lf 3490079) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 136903761928345)) (node (node (lf 113811198713999) (lf 16712114361) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904807) (lf 3342663) (lf 105015105904807) (lf 105015105904807)) (lf 1477229061188648968) (lf 1826911)) (node (node (lf 118208171548823) (lf 9445881521099197104318) (lf 118208171548823) (lf 118208171548823)) (node (lf 7986470967) (lf 3244397) (lf 7986470967) (lf 7986470967)) (lf 52232104501263) (lf 1892581)))) (node (node (node (node (lf 2483101701) (lf 13208400242012120989734) (lf 2483101701) (lf 2483101701)) (node (lf 48932092846101) (lf 70926621089889) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136297) (lf 3228023) (lf 66524279136297) (lf 66524279136297)) (lf 8191291231262545068174)) (node (node (lf 84122371432581) (lf 68726792429613) (lf 84122371432581) (lf 84122371432581)) (node (lf 17044242358287) (lf 3293453) (lf 17044242358287) (lf 17044242358287)) (lf 16980025501) (lf 7986667543)) (node (node (lf 112711552835723) (lf 136905641074869) (lf 112711552835723) (lf 112711552835723)) (node (lf 11342766217) (lf 3457327) (lf 11342766217) (lf 11342766217)) (lf 11953868503918762827780) (lf 16846151899)) (node (node (lf 114908697059465) (lf 140204578660539) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362461201) (lf 3457359) (lf 4362461201) (lf 4362461201)) (lf 120410416455883) (lf 123710025162959))) (node (node (node (lf 13221798021) (lf 15503794345) (lf 13221798021) (lf 13221798021)) (node (lf 7969822186296669536392) (lf 141304224751809) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184567) (lf 3244411) (lf 136902151184567) (lf 136902151184567)) (lf 132505178579145)) (node (node (lf 1138699) (lf 69826438324271) (lf 1138699) (lf 1138699)) (node (lf 87421577519247) (lf 3162391) (lf 87421577519247) (lf 87421577519247)) (lf 69823350956063) (lf 66526426882121)) (node (node (lf 1171471) (lf 13798705064517816729654) (lf 1171471) (lf 1171471)) (node (lf 10994736881380318601226) (lf 3522869) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 43435608825863) (lf 53332555702301)) (node (node (lf 10182836931263069331460) (lf 139105067245789) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 450613) (lf 3359067) (lf 450613) (lf 450613)) (lf 51132458688525) (lf 9371954918370892693662))) (node (node (node (lf 13355786375) (lf 1925227) (lf 13355786375) (lf 13355786375)) (node (lf 10404369013426366930954) (lf 3227907) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9150418326558640242840) (lf 3506559) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 185823505596500)) (node (node (lf 10403045515) (lf 132507191861423) (lf 10403045515) (lf 10403045515)) (node (lf 55528357404677) (lf 3293467) (lf 55528357404677) (lf 55528357404677)) (lf 140200686117039) (lf 136903762043081)) (node (node (lf 43433863667727) (lf 70926621122617) (lf 43433863667727) (lf 43433863667727)) (node (lf 11611234445) (lf 3506497) (lf 11611234445) (lf 11611234445)) (lf 1035945575462789254) (lf 123709890863261)) (node (node (lf 47830836387863) (lf 115457138711704186634747998) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482917) (lf 3260771) (lf 1482917) (lf 1482917)) (lf 8117504253868195217548) (lf 141302345474265))) (node (node (node (lf 22541129293829) (lf 16846250155) (lf 22541129293829) (lf 22541129293829)) (node (lf 51129237020685) (lf 3358983) (lf 51129237020685) (lf 51129237020685)) (node (lf 16845856939) (lf 2064508) (lf 16845856939) (lf 16845856939)) (lf 16443449557)) (node (node (lf 42333143965709) (lf 17248952529) (lf 42333143965709) (lf 42333143965709)) (node (lf 10847144912193109426215) (lf 3260709) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 1441222253865320504) (lf 9150562459341049888920)) (node (node (lf 96217938911367) (lf 69827377979499) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746027) (lf 3457353) (lf 131404458746027) (lf 131404458746027)) (lf 13490495625) (lf 53332690001999)) (node (node (lf 100615985488007) (lf 70927023841401) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819308727) (lf 3285391) (lf 12819308727) (lf 12819308727)) (lf 12322848423038629232654) (lf 1876069)))) (node (node (node (node (lf 2483200005) (lf 1892519) (lf 2483200005) (lf 2483200005)) (node (lf 10330573028832560988180) (lf 141304359002361) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023605) (lf 3342711) (lf 66524816023605) (lf 66524816023605)) (lf 8781650092016033906830)) (node (node (lf 110511187370117) (lf 110016382146554406048989228) (lf 110511187370117) (lf 110511187370117)) (node (lf 52228882915343) (lf 3375377) (lf 52228882915343) (lf 52228882915343)) (lf 1135012671697354908) (lf 16577667287)) (node (node (lf 95118293082253) (lf 1135043461982748852) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 3244337) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 16846119067)) (node (node (lf 114358941237388) (lf 2072701) (lf 114358941237388) (lf 114358941237388)) (node (lf 3020234769) (lf 3195219) (lf 3020234769) (lf 3020234769)) (lf 120410282221707) (lf 123710025097375))) (node (node (node (lf 1543577607) (lf 16711983305) (lf 1543577607) (lf 1543577607)) (node (lf 17044376608779) (lf 141303956250849) (lf 17044376608779) (lf 17044376608779)) (node (lf 106115288703145) (lf 3375485) (lf 106115288703145) (lf 106115288703145)) (lf 132505178579089)) (node (node (lf 5033271307) (lf 61029808201775) (lf 5033271307) (lf 5033271307)) (node (lf 122606218043535) (lf 3293463) (lf 122606218043535) (lf 122606218043535)) (lf 69823216672815) (lf 66526963769429)) (node (node (lf 17043571204103) (lf 140204444672183) (lf 17043571204103) (lf 17043571204103)) (node (lf 102815948431499) (lf 3211577) (lf 102815948431499) (lf 102815948431499)) (lf 56630687948871) (lf 68725718556701)) (node (node (lf 10182981059645553156100) (lf 16980549853) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1499317) (lf 3539291) (lf 1499317) (lf 1499317)) (lf 59929625468941) (lf 1585320401457348696))) (node (node (node (lf 11208417415) (lf 7315742763) (lf 11208417415) (lf 11208417415)) (node (lf 120407194837147) (lf 3293443) (lf 120407194837147) (lf 120407194837147)) (node (lf 8254906427) (lf 1277980) (lf 8254906427) (lf 8254906427)) (lf 14631485652)) (node (node (lf 13624369291) (lf 140203773452495) (lf 13624369291) (lf 13624369291)) (node (lf 10773348927599102173188) (lf 3440925) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 140200551866527) (lf 136904298930389)) (node (node (lf 87420906365067) (lf 113643749955258445950812216) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449468971) (lf 3195205) (lf 7449468971) (lf 7449468971)) (lf 40136939708425) (lf 139103053717661)) (node (node (lf 47830836371463) (lf 115457138711701987074490430) (lf 47830836371463) (lf 47830836371463)) (node (lf 16443154597) (lf 3424613) (lf 16443154597) (lf 16443154597)) (lf 990906280989720716) (lf 1153045214564942040))) (node (node (node (lf 40134925950981) (lf 62129722712141) (lf 40134925950981) (lf 40134925950981)) (node (lf 1279072873654468620) (lf 3457287) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 16980123835) (lf 14832803989)) (node (node (lf 42334217674757) (lf 68727597867093) (lf 42334217674757) (lf 42334217674757)) (node (lf 96218610196615) (lf 3260711) (lf 96218610196615) (lf 96218610196615)) (lf 17248559289) (lf 6241869851)) (node (node (lf 6420178585566483398790) (lf 69827243630683) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 3260747) (lf 855780147877691534) (lf 855780147877691534)) (lf 1663051) (lf 53332689936415)) (node (node (lf 963870386419859607) (lf 70927023808625) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292327) (lf 3457393) (lf 12819292327) (lf 12819292327)) (lf 131405666967751) (lf 6778560549))))))
set_option maxRecDepth 524288 in
private def p700452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x357a6e1cc27158d37060d280e504e2317c11e8467078a124c63283c7094a125c63b8c5b052602ec00d8c611aca197c37c870d04aa2b3c5698a5114b22a4452b8d71000e081401d82011ade0b1a6b2cc71142a1c8c62f81a50cc21d740df8c6d1556226c5288acf1aca094c12a84630e0626bc6208a6916a22f1427b82170f81369e4508da918ce0e1c0b78c6f115e369a6dfc7991b7b27b44f8886f133536ee63a8db98dbe36d2583ca75160d36de53a8c4a9b6b25046c04d11834a317c11e848908fa0f1414987470ea6197c6d98c5d0d12124463b848d18ca1d5c636889b07c61c8c5188a450fb231e4639819f1b42352461f8a79189a277445888af1a22319a6d9c43503ea366a6d8cc5f0e8e1d4c32f8689092231dc2468c650eae31b444d848908fa0f141f18723034a10041fb84cf09a613ec2018c6718f2366c62e8d9f18ea36846d489f71b5f26bc4ee8dad987e36ae6278c4c9b5322844588da798e6191c47c4da192f61c2412b8ad314b22ca45d083bd035e195a6cfc6df1b01366e36a82349b13069462f823d05261c8c2488c77091a3194244847d078a31c46cd85ad086a367c11a82310d5e19cc05287630cba36243788c79127e36826cfc1a518be08f41498723092231dc2468c65091211f41e28c711b3610d40fa84091b4231d46d285011b3e08ec0d186730af21bc26cfc0a318c6362463c8a2f1b3d369635786c90476368e0528c6a9b4316b46388c770e46368435786730ec61c343888d8918f228ac4f64da1834a08ec6c080a31482318c6cfc3a118e536766218c409b3710d40d2840109a608d463c86af1b1136665488a9514a229645678aaf036e06e41dc8d978ca6095a6c4c9fb113636226cac7470ea6197c0fd879b0591350e5e28a69188226bc4d984631202350c1294d93813631aa6c8c4d10a01363e5ff8c01179136364f68c78996f32dc6204d8b881224fc16482c50e1a05b43d74d899a92361e6208d8594d22f143de4d838ede1df4165816d18dd36064b9867d1006248a6bfc4d103da10d416482351afb1c34339869b0cbd35ee0f68d7b01160594119869b058d35ee0f68d770d360b2416383f702be08c46bcc097001d35de0f6823504660fdc04b82c502be003a6bac40d0852354c1184d73928210f436d89729ae3316c630899f09de0694072827118be08f414980bb0036041408185ad069a35945288aab036e06e41e38661093a1d8c233870d059635be0b58d6d8716319a6b5c96518e935a64638d6790721fd26b2c34d0b5a31744cf84ef159e094c12a84590df212743b183d30ce6358e11d8d618146357e1ce8c629abb276c4ee880f126d356e6208c4316a135662b78c6a9aaf0fdc1e24d55881a103c11d8d538146318a6a8c9ad135e1fe44874d4f8a6e17da6a6cc63013234326a5c3a5075e040a6a4c9af136625ec4bc83cf1a8f19bc6a2c2571a8706fc6a0cacf18622aaa69fc4a5096e31840b582cc9a7b25cc40c8d3b90061fd269cc3fd07ee27b2229c3c10786114a69bc7e30fc21c4c36f4d3582360474632889318d934ce3ce88e502de18c430e4d31914222bc68883849a5f081c105856e9a4f24fc49e893b078a197c69387f49a33137468c4d23931e348a696c7510e8a197a695c799127a27b2694c79d11ca27ba693c3d9100a1a1a692cd2513da27a427188e1078a244c1e989729a4b13744c889ec9a471e4c4f74497892e12141e24d2183a206941038d1f8462317268ec8db131a27aa36fc6d30dbd346e4f489f11322346627183c493cf279c4f283869a2f069c0d58cbe84c309841494d158a12141465fc007197e195a689c81d0aad34460b78c6e9a1f1f843f2869b0f261b7e36f865e9a1b059c0b0800e9a1704dc0b782b10f1e31ba682c08101063412684c84918d5341e03e807b1a0b31ac681c84918c5340640c85db0bbe21c467fc8050fe933f667c8c6299f720c447c88c7107f20f43fa4833907e20cc3fa48e191b623843fa4cf9908e31d267bcc7519b321144238cd899eb23f44b24cf393662594677ccef188133c656e8cef9886308a676c039001d135e26b8c6699d71efc2e48ce9978a339e6218b8699cb05bc0ce4ce395c633865e68c4899bf18cc3df8cdd8efe31ba66dc831105e3366631808718d5335e41d87f499ab23e46394cd398e6334646a88f8999f20bc3fa4ca197b21fb2333c7391942199c5ce8ccd9862301a665c8d311f133264258c6a998f1d0c32f4cc5800e298452f4cc38f021f12660c7c50f8e1dfc39b8c6f0c4e31b265fcba3197b2fdc52d4cbb93d231e265cc433087e0f1265bcc43178932d64658c6699672f14658cc4315b932be47c883d10621fd446488cb118e31bc6338c790efe055c50082b1195b1f14655cae7189e2f0a654c8d518f1329e223843b0789329650c896499471b4436e865e99431ca43998656993f1ce43e34c9d8f8e1f143998c84993712ac50484f69933203c1f986970cae2e7c5d18a5514ba30545eb893911461fb2333c6671221325e087833b06b532562cc85da992712a43ba824f055e3246158804503cd323e20481ef12953236364895a9917318c1808c66991318842918615190f166c0074c858ee21ddc32b4c838d921592640c0db0b5531fe30a861d01b616a263ec61d0c3e189c2d443eb92ca256c1f5893898f715bc2b280430a8d) (q (ReplayFast.packedGroup 6 0x31045348bc50f821abc3668d8118e9361662f81a5047a0a4c32f874b18da1c44386847d09120f1463884351b121e0463c84d313da102449f8235046202943784d4598be069411e848d18ca124463b848908fa0a4c3918c710cc21d74636889b1b0a37846f98df918ea1b343e38bc514d231044d789b308c635126fcca2b18f2362e3c08d8a9be70f1463b87230a0210dc63a86cd0f8e2f145348c41135e35244ba846318f237cc3b78d389bc3317c0d2823d05261d74636866118e231740dc8d8915561dd43bd8da394a22e7432b4d8598be124463b848d18ca1d74636889b0ce611f424483c50e46069420083f709a613ec201823518f2360462e87811a9231d462086cd1b09350e072827119b2316c05d801b1bd204140d28c5f047a124463b848d18ca226c2d6829308fa12241e28c611afe317426883e30e4631c46a187630df21c3412a82c915a60fec52c8b291b22368c63a86cd0f8e2f145348c411adb26bc4d9846312020ef26a1c1a518be08f42488c77091a319444d829308fa12241e28c611afe3174268872318e219846b68d911b4631d43668d430f8d368e11e8a2b18f2360c6c5cdf91a9135b6268823d07f610dc1648c750ede1b346f987c108c633865e58ce1135d356e6c58d8099b3316c0d280e504e2317c11e829318e2006c6348cd9077e0f0c1f18d5b18ee1d7c24c89bd0e9a26ec4df8c650cbe35b46f08da3094a12dc2598c7918ce25144f588d51ba5378650e8a1b141231cc63a8c79128237841fb89eb1ad323346b44de192e61a6c416883913d2376e46387f49b47069462f823d05261c8c6348d6d1bb61a240d28c5d03ea35cc63a8a1b1aea13dc5a98b5714d629c46128bcb1bc20fdc6fd81b9155629445ce86570eea1f0435786c91b4608ca6fdca1b0cca19bc3e08ca50ede37ac6394de19b4a1f1a6b7ca79189a27726b6c23d18c207ec6b68d6e962b313c58a4d6d89c235b26adcc69034a03941388c5f047a0a4c39180bb0036267c24e834d02062a4454a8d991bd2294452c8acf164a2abc6ad4dc99b9213da6eec1631baf02640074d5b942a356c22e8dfa9b83026c0074d5b942a356c1de81bf08c61b0433789ad1ac332dc3e34d5b87720f2412b84f70eea2d643e18a75179d336663481a501ca09c462f823d05261c8c63880bb0036125c63b8de518ca370420683d3093a11642338d5b1ac2196432e87630b5a04146cc820508aa0d3c66c4dc996b236dc4d64d61834a03941388c5f047a125c6f283d3093a11642068c6518ee31a414987230176006c6b0820508aa336444d8c6d0eba1d2c32f4cd9942a35c414c82a119b1361e5698c191651336650a8cd89ae313dc6f08b5114d231044d78ddd1365358614a827118be0694072823d1bca319424b8c77142a316c14987230176006c6cc8105113635c41508d610cbe1be412b8acf14a22aac0db81b9079e19946c389b29ac331740d286610ce606e45558a51149e001c01d82031ac208ca6b8c4f71bc22d440db8a691556310452889af159e37226adc1a501ca09c462f823d092e31dc62d82930176006c6f481051ae216b41028d5b1b9b196432e87629b8331c463481a501ca09c462f823d092e31dc50a82930e4602ec00d8dc11b9a196432e87630b5a04145488a51159e2c946f48dd708ba12bc6fdc2a104ae0ef438483cf135a37e66208a69178a1f0a6fbcc6b013634326ebc0bb003609c42d681051b32317c0d280e5047a125c63b8a1505261c8c6eb8c7504e2317c6facde51abf357c6324de9952a29645578a9114a22b3c12982550772194c0df4dcd84e2317c0d280e5047a37946328c71092e31dc50a8c5b05261c8c05d801b1b9a08146ad8de908ba0a6425782a11bea197c37c874b04ae31b4569889b14b22ca45d083bd079e06bc4d9865718821ad46c24df5942a1c8c62f86610eba31b444d8df319b231d26f9c6cd0f822f145348c41135e26cc6a2c7091202351266cccd91ba537c66008bfe99b33364422884718d6318c36584270f8237be1108ded9b862f1a6f4c1a518be08f4149872318e237a462f4deb8f021dfc63c8c6f11a627ba6f4c49718ee28546f28ddb18c9379e63788d318e5356e62f8de518ca125c63b823d18c23594386865f1ab611741298ad314b2295c003803b040235be6b782c49bcb124c24083c49acb0b2416581650401356e6388a150e46317c3ae8d6518da0f241e7889b1ab5373663881a501ca09c462f823d092e31dc50a8c5b05261c8c05d801b18ba366408281031ae2226c14a8ddf0d5e19cc32f86f91b9a117415082570f822b3c5e28a5114d22aac62081b71bc70f3c4d94dcd9b9a37861e483cf1ab713dc6ad89b29bbf08d411d80530405289e5138c749bbb1c246a34dc1834a03941388c5f047a119c1e2849318ca12946388c69092e31dc50a82930e4602ec00d8dc10cb219743b185ad020a376c6cc4dc1834a03941388c5f047a119c1e2849318ca0f1c2528c7118d2125c63b8a1518b60a4c39180bb0036370414a8dcd1bb7375c6eccd5f18e915ee35787c1178629e457382b3026e067c2bd819a9baf10ac3668dd589ee2d5c5388bcb0f8d357e6af8dd3874a31ca6e8c4f70f822d5c6e7cbcd179537360d28c5d036e2aac5288a4f1b97001c01d82031ac208c26e4c70904ad371e6a58c729b8b30045aa4d5f908e) (ReplayFast.packedGroup 6 0x134c1e24d6b908a35aa72ac8d711f1394e42d898a9c8b0eec7224e1d800e095c70e8a569ca3295c01d8006919f232446787f49c9f31cc6358c6f19af23e446488cf19ad393623e848907892b665328ad89c97075415983e5044139261d1849918c9391e60c8ba083b307641104def885613da6e2cdef0f8d2b3e5678b2504ae37141de4e4588c636f44d64e4391aa34641c04e41867a38fe41e88310fe938f657382b29c77117412b41b983721dec3e14e399722313c5b84e378b2e176a705ce0b037d38d668c88d5070d38ce5108e269c631b2c3668e2f9c3631aa716c151076938ae6398e298856109c67e4dc9896e36846e44e2799f6318c712c39119a2319a711c0870441388621382549bb723346ed4e1f908e31ca70ecc1915a5386e4228c749c3330c46174e159b7a2592700c64518d535664258d589b2f33246314cd9964a0ef24a0c3bd164a2ca45288a5915562b4c6cb81be84a731c41388c5f047a0694072829319b23804129848d08fa122463280f918da1d743a5865f128238526dec3cf0cde06fc5558a51164a2e741de824f0cad25061e28c7713ea28344fd8c7518f210dc4a084d31b6a1a6c6de4e15803602ec13881a501ca317c11e82930e46380463b848d18ca11f424483c501f231b43ae874b0cbe38541d3839f071a0d3c6398c6318ce32e42678501148228bc63a8c790d9a35846a44e1788c626b270ac1a518ba10d40fa82350d3e0e7c1c68c6318ce0bf4267840a9c272ac4708ccbd000d2bbe5ab82b30ec729c4577425398e20694072827118be08f41498cd918d2094c3b18e0118ee285439183af031e0ea46398c63108e31d421586cd0f8e2f1c5e58a6b14e22b1c5ab8d6d84420a6427b476398d209c466c80bb003636643b18d6c999f20ec6674e0f895e077415941b98f8e1f0c33287750372382632b8aab18622e723b1ce0918ea31741298c7118d209c462f81a501ca08f41498cd91c0231dc50a80bb003616b407c8c651bca383c3b1865d075e0e5c1d48c7318ce318c70888490de1384617e84391c1a08d4048809d0802003c19d8381107f2344465883e9c1f317439181a50cc219cc0dc8aab14a2293c003803b027e38341cb83a918ce318c21c82fd0152027411a8c6b001e1004364833b0f8e0dfc1c08bc302ea228453c8c6f17221dfc29b85fc9c1b08cc1fd823a9c170ef45558c31164938266348d4719b1380e46888cb0fe937fe0548c629a8f0ebc1d48c7304ab211c631425398e231a41388c5f034a039411e829319b2380463b8a150176006c6308de91a8e094c6ff8c7484a731c4634827118be0694072823d052633647008c77142a351c00d80bb1bd2094c12a8d6c95a32114635425598c231c41388c5f034a039411e829319b2380463b8a150e4602ec00d85ad01f21d8c63286f91bca09541f18acf15a6294452c8aab16522e847018ad10f8e10745e281bf077a29a43378463188226b2701c6b50d82195a129cc7118d209c462f81a501ca08f41498cd91c0231dc50a8d4719b231c41388c5f034a039411e8293003602ec6f48e0118ee28547018253084e381e63188471c0b0ebc6394e0384e202ec00d86cb18d621146e34e0189321d8463280f918d937fe21586cd04a635b4568c72318e216b43b187c70e1a2f1c5e58a6b14e22b1c5ab84f7094a063c16481d10441094e630872318e2317c05d823d0cb2196c3ae8c6d01f21f1c6328bc7179637945358a7107c62b1c5ab84f7094a11741cb818f04a6319c1108ad103a2295416482c5169605f42638dfd93861eba6a3cc6919b2006c05d82711bd235b46388cd91bfa317463081a501ca09c462f823d1a8e0a4a6fecc5d18c20694072827118be08f414987230176006c33086730eba06e46368aab01f229446328acf1bca094c12a81ed08ba1c0c11a8dfb8f8610346fccbcf1be734e427b4dc58e120f3c4d64da58d561a941644d8b979236266008aa49b0b37145524d6d874604226a3c5ad01f21d8c632870d1bca07b41648d4589c2350e1cb8c669a7329d45ac4cd984e2317c6388cd9092211f42448c77078a34e44fa8a0d13f631d463c843709a6140269cc27118be0694072823d19b211f424483c507c61234632849118ee316c149872318e202ec00d8d431a8a351c32e86890ec616b40828a911b3229445278b2517a2001c69c8d8518ea1b343e38bc3178a29e45348c4d188235b44488885112e31cc3f68a2f18f21e046d08927135a276c480845d077936160d28c5f047a1234632849118ee0a4c3918a41145631cc63c88911b1534e60e9865d078a1c8c6c48c750d9a3614280840d08660ff4631806f04422b1c5358bc70f821dbc3c0877f18f231bc69c89f111b2266a582cc01160936263918941086e360435785011b0b129426784d318ce31e40a88781056632ac3e04d479a8a317c0d2823d091a31942488c7705261c8c638865f0df21d2c636889b1b0a13fc6fc8c751b121b343e38bc514d231044d789b308c624046a34d899bf231d40d28c5d1b4a1f1c5e28a69188226bc4d984631202095c6a081b69b0b069462f823d092231dc2468c650526351432f874b18da226c388870d08fa12241e2872318e2361462e8d891be631d436685010f8e34e45e28c7914d231046a44df39b12378621b85009b1331dc39183f709a6100c63c87811a92))) (q (q (ReplayFast.packedGroup 6 0x28c43ec89b318ea31e40cf81a31882019c5348ac50536369c688429b80ce014414d878f044231bc36781631b8231aa6cacc5f034a08f4149875918ee1d4c3a3865f1c9a12244a28c791ac631d44fb81a518be08f414987470eb2122472687530cbe358c63a894518f2351c6308db318ba31dc3ab8c6d091a319444d8723136630fc6208a7914d231345628c231b42067c0d180671b2a369e14c84c30442319c3678df69b431f2c73989649b2b069462f823d05261d1c3ac84891c9a1d4c32f8d6318ea31dc3448db318ba0f8c4a28c791b42351c630819f1b2a31bc3c78db113ba14041fc8da69b2b05bc3cb8c671ce636a4110829b13b9358e36f84371b69251626689451cd1250611e8c5f034a0a4c7268d4718c21d4c3a3865f1b6631741f183c9128211746b18a4314621f6463a8c790346067c216805118c6026400789f51a221e3c0b18c6e9ac7103411e8c5f034a0a4c7268d4718c21d4c3a3865f1b66317424487591b7231d42168c630a0236c42698c790f1e31bc31881a3033e02346ee4d4789a23652567cd63034a08f41388c5f04a631a45678dbb1a8e31d473a89f50176006c07282930e461d1c3ac87570ea631dc636865f01f21a246328de507c6371c6de8dc918f228b47024dc784e2317c0d280e5047a2b3c12982930eae31b407c8c651bca31a46e38c609ceb0394206842b18ba0a4c3a387570ea61f5c636865f046a03e40fa8e659bca31926ddcc6904a609c462f823d034a03947328dba9ce320b46b34e6b88da119c4f54c95992a31ba732c2930e8e1d643a98c770cbe27f45078c791ce231d2731c3af072e0ea441fcc7311f2319c41f8c629c0f10ac2138e0718e9391633789649c7b30ac565cbcd159537a60eb84f7169e2d4c53c8a6b15ce2b1c159868b04412b5e5e08ad69a8f2b3c6a38c689b7737a46308d63159e31a4129827118be02ec11e801b034a039414987230e8e1d643ab87530cbe31dc636868901f231942498de507c636f471e8c791b9210346dd4e3d84e2317c0d280e5047a2b3c12982930eae31b407c8c651bca124c3a987470cbe1d6463489451cd234646a14de9959e31a4129827118be08f40d280e505261d5c63680f918ca37946e3cd451b2934166828c729ae319046354d63959e31a4129827118be08f40d280e518ba0a4c3a387570ea6197c63680f918ca37940fa8d9b1a9b10e46a4c3a918c52b3e634825304e2317c05d823d003606940728c5b052635244fa87d91ac6371c6a68c79096e2b3c215842718ea318c51f8c730346067c1cc80991a1a319a567c27118be094c0d280e5047a0a4c3a987470cbe1a243ab8c6d0eb231dc39180bb003635c427b889b16a231940818a691bca2a4462083e314a239145674d4d834a317c11e82930fb227d43a987470cbe1a243ab8c6d0eb231dc3918a29145a31d4639842b111e35c42598c670756068c6a6819e9b8f09c40728c5b0176006c6308de902060e2c0cf8d9982d6319a6b1c1a501ca09c462f823d04a6316c14987d70f9a27d43a987470cbe1a243ab8c6d0eb231dc39180bb003631746cc8103113638f46308dc718f212dc6b8840d1ac5371e00d80bb04e236641298a2d1b8d38f66bd81ef1b360b241e98db788ce0f126a4c27118be094c0d280e5047a0a4c3ab8c6d0eb231dc3a987470cbe1c8c63480bb0036398c71e8c731426223c6db8c791a9231045348b511cca12dc27b840d074a31942498de51b7710ac6dd4e6584e239926dbc27118be094c0d280e5047a316c149875718da1d6463b8e3d18e6223c50987530e8e197c34487230176006c3cc8e6b1ce231d42158e731ae212942578e691b7a24944d98cef12bd35c627b8d7116b236dc7224e738d5e1b3c3f1864318d539c636f893d1cda39a46abc3d308ce355a735c2711c7a31cc732c0bb003637a46a54e3d84a609c462f81a501ca08f462d82930eb231dc3a987470cbe191c71e89fd141e31e463a87990dbe1f8a71ec25318b6191c1388c5f034a039411e82930ea61d1c32f86890eae31b43ac8c770e4602ec00d8e3d18ea10ac7328e7118f212dc27b8b5114d231046a4889b18ca37941f18e6a9ce3094c323827118be0694072823d05261d4c3a3865f0d121d5c636875918ee1c8c05d801b0f321f8c3578ca30d3e31ac73484a509ee2d445a98a6914d631045ba8e451ae216f40d18e6f80ce15ba734c79913da11b46df4e6584e2317c12981a501ca08f4149875718da1d6463b87530e8e197c39180bb003631846f4879b02061f8c44d86a10592129427b8d7116a2118c5348c41135d38f63238c5f034a08f414987530e8e197c344875918ee1c8c36f87e30ede1e6c3cc86a518c231e425b8e651cda103427b8b4f1cd229e41038e3c9cdb36041ed89729cd312dc7348b4f16a629e45358ae7158e0acc72582091cd736f46e44e69842e082c577caef09ed399e6278ae69ccb04dc0cf4e6384e2317c12981a501ca08f462d82930eae31b43ac8c770ea61d1c32f872318d202ec00d8c5d1b321b54081834d1136398c3f186471ba5398e63b8c69034a1e6c3cc86a718c231e46cd89fd096e10341e98d7108b21272730cc15126d397e2058e5d98c60bf46334e5b8f7e2f0c5e38a7914d62b9c5638e4a95a315bc568425598e631d41d482549cb3295c0034e57943a388463944cd899a) (ReplayFast.packedGroup 6 0x3942508c75085236ec631865b0cba028c11d86f10af22502250cc5d18b631a407284a10146066c0b58c670732387a250cc5d18b60a6c2068c69034a0394631840f0942375c386870f0e261d24636810118ca37d41c88dc69beb08d411d81eb012e003c0af80e3067637761c88c669baf06942068c5d1a220f2400d865f0cc219cc3ad81bd046a31b455581ed020229446328dc9964a0ef422c8495078912866318c5d18b60a6c1378c6901ca128432d876d1b9225026e6cd8f0f8d372631f83ab18e5368625289ee9283250404581a2894331a4631840f034a103462e8c5b1a220a6c13783c90036197c6d08661016e06f45558aaf14a229645928a95077a11642504db5892a3192250c01b0ed216b4083834d0941360619e8c669abf2f0c5e28a7914d22b9c62089b30cde06fc5558a51164a2e741de865709521dec1574d5b908e20d4425884118e631ac3fa888f10ae1f1c5e38bc914d629bc5ba8bff1ab215b4477866d0a0e20440df87ed155615ee6188bd0853731a4638829b0af610441048217085631d42138c631ab6081462f8723081a09c46da865d0e9a31dc50a8d7918f2357c736893f1b0136d66348c710af610ac63a8e5718d215ec2158c7518be36d47108c731b8312641d28c649b6b31a414d857b1b920f0c1df8c710822082410b842b18ea109c6318d5b0cbe084c39183c9081a37346da85ad0dae31ac24e8c5b04e2006c072834d02162a4454a8a5114b2293c5928aaf077a06fc254866d1b8213a40cd81371b970aac65587c69b8302dc6e080069b9310ac63a842718c6360462f4dc18f8e2f0c5e38a7914d62b9c5ba82ab008e159a6d8c61718dd36066f28c651af7211c6e94d798f0212dc3e08d7399560aba6adcc5f0e460f24138801b0cc21d7c0df8c7715562abc4238a1514a229646398b25152a0ef43e384a917860e9453c810315ce02e4155457b85360a5462f8c7118d215ec50a8a1b18ee31d43a68d728af70f2400d81b7155e296454a8aab14a22c945278c5b18be31746388c6905360a54391840d04e20694072857b1ab61e0425b8d730cba1d2c3a68c6d18ee35e41df83c307c612741de834d12f6040c05c80bd056211945748c43168d35e614a8271003606946ef8de50d5e31943e080ef1786001c53c8ae7056201141574d7398be317420681a51ae635e41df86731b02102411a4d738792006c0db8aaf14b22a545558a51164a316c62e840d034a2b3c36d8235047635540f986ab012e0ef46b989728af731c46348723081a31d421484131aea318c1de81d1014612a411d86730d421bc42bd877f18de18b40d14d5b9ab60a6a6bcc65f0db607d411a4d73801e116405b83c5020a24542d68dcc9ab731e41e4801b036e2abc52c8a9518b6317c62e8295081a31a40d28d5b0cba1c343a5874d0e2231b46b983bf078624fc24e89ed069a10040818231016e35de0458d789ae70f2400d81b7155629445278c5f18ba0a5420681a51bca31940778dca9ab7356c3af8497137e35cc32f4d5b9ab6197c5678673127e39b26adc6db127a39b2567cdb11bbd0a6e62f840d18e231a40d28c610536287450a8a1b18e631dc63a875f0e9a388432f8d1118b90a6e62d8c61053635ea377c165001d13a60468dd68537317c39183c918d209c400d81a501ca0a6c2158429082636ec62e81b718c61d2c3a68d751556028c6368c7703da29440cd8de5164a05ac63283bd18ce226c255897b06422b3a14dcc5f051a270c2068c7118d2039463a829b040a109c63186ef0cb61974386874d09d2356c6afc84b0de513a66b2846709d205ac163819b00a60802377c28d18d21bbc6bb84991abd35de1e183bf093a356c339865f03f61a6c16482c707fe057c0b2800f05ca026418e4d5b877e36d473684031ab51bbe6fa8c68853731d462f828d13861c8c1e4840d0036069462e81b715562acc5288a61149e2c945ce8c0f1aee1be4386870f0e961d346368c770dde07b411882c701160a6a377cc5d18ea0f246348271003606940728de518ca03bc44d80070076370435786ef18d61f1c5e28bc714d229ac6208b75136619bc48786570ffa14ec2b24dc19aaa370425583bc9b8f319c0b582c7045a066a6e0c40d0476355404b83bd001e25ec567815f063e038a6bbcd111b42197c00686730cfa35dc4b9881b12993606339875f1b0136ee206842b085231746318d75014607bc11d8db18ce6197a6d4c16d0c913686688865f0ce608d411d81eb1af135ee63c8c5f18c21034634828d1af610ac63a8df509ca24fc6d08e6d0ce636a432f870d0e2227b26d4c4e50f5607ec1644da18ebe1d344dd865f0f5627b26bdcc5f051a31e463083c9081a31a400d81a518ba06dc5568a55167e35ec6f28c651b4235d421481ef18c6028c11d86731b5136860d2840d18f20a3462e8d7b1bca319463a8d111b4236a632f870d0e22369e1d2838b18e6319c46a84e713dd36860d2840d18f20a3462e8d7b1bca31941e486731aaa0e742184d7b9af607b42728235059219cc3d3865e9b2b27b44f78821191d344636d81ef04692b3e4d78465187e313c5a24941833e068c14dc15f1af109c600d81a501ca08f405d827118be094c56782930e461d1c3ac87570ea61234726865f18ee31b463283e31b661a2407c889b18ba316c6a38c611b7a25046ca89f51486)) (q (ReplayFast.packedGroup 6 0x10ac1048427042e31d46318cff161231846b48c710e4633fc636810118ca1f1c5e18a7915ce039441a88410fea0dcc278819b026e0aaa6b4c835108235ec3fa8c6506e61f1c0d1819b1786189c09b8a7918de2b9c692c77f055933fe6388a1d1c3d2c266348b0901ca211c639883510821fd41d28c6509e605ac19e835b092a120c1888cc9878a13841bf4b3d978e2f245358a6f16ea2ffc0728835108235643fa85bd11de22841cc8c6702d60cf41ad831107052c2613789b781ca1282413c3bd14ca2cba250cc69108e20d44208d7b18e61fd463284a109e70e6463344a182d60cf41ad83d70622127c26d837e86e713a418c834106b502f614d8c7118d212842798c63017a287450d8cf918e502f662d8c5d09e6318c0518c610e46103407280bd136e196c32e86f90e1a1c3c388874918da04046328827094a12dc2598c7918ce27bc47082e7063a0dcc1ad482798c603b462e80a318c20f24638827100362c246398b3d129e104c54987c707322f0c6338a7915ce32bc3c0877f18f231bc0b788e513d227bc30f84e3104e252a657c2af056201140038a4f14a6294452a8aab157206f432881e6967b318c6308c5d079210340d28c750eda1f1c5e18a7915ce0e646338caf167a1e043bf8c7918de23944b589e8967b0abc15883e9008a10c40038e69167932be630823703a20abc6bc82ab0efe31e409b8c6f1a4a239449f861f00c2080a584cc5d01460f242068c71034a211c63a8a93195e3304322863317861bc46378a79046e1dfc57381d1055d26de05e8c5b18ba13cc63180a318c21c8c2068c7104e2069467f8cc90eb6261c32f8c73136e31d427885ad18b63174051840d04e2006c0d280e50732319c58487c7178629e45738c9d1cee0ac43bf8c6f0c4e3392584c6af0d9208dc63586a90c7215f40ce85231a1926de39186db161226dc11b81d11ae533266318c7118c23174051826f0e460f24206827100360694636876501da19643308673037a08dc5558aad14a229545278ab7164a2e7459f80070076080c1f18431077a37d45738a7917861f1c3e1877515250dde34d86a7046d02f662d8c5d09e6318c0518c6104de1c8c63882710036039463b8d690ed202f43b3865d0df21c343888377095e0fa42098c750eda1f1c5e18a7915ce327615782ab0efe04dc637862703391db61e48e7b19910dde1388c71081a316c6318c5d0146261c63985ad18ca0f2400d81a501ca32743b68431129e2a4c3e38bc3178e29e45358ae7184a0e646338dc90cde256c492837718f235e468581d1033a08dc31c86f086ef27b44f48d1906ee0b8c1ad4dc984e2006c0de8aab155e294452c8b9d152a195c083877b01720ac266ec2e500712a4e33286b31cf11db6138801b167a2cfc5288a55156e2a4c5568107037a001405c86510cca079c6e540bd8b5a316c6318c5d0146318439183c9081a09c400d81a501ca19643308673037a08dc5558aad155e07445288a5514b22c945ce8b3f152a041c05c80bd0eda0f8c257820305560164573819d14f2189c5e18cdd0f851db61de843109520aac5738ae914f229a45e18b4708ca25f43e386b30cad1da63b6865b0ed135a66308c7119ff09c40808c6d1ba6261e31f8847107a20c44248c750fea31ac47c86c9118e32bc25b8c7889e7318462d8723079231c4138801b0852103c4c38c75143a285450484f318e631dc63c8cff0df21c34388874918da04046328495108a31ac73d8d6719be18cc5e18c6f14f21dfc57382b102ae319c46a8d1913dd359e6b488f899ff317413783c9081a006c67f8c6d0eca040433086730cfa31940de8973155624fc5288dc899ff1d6c32f86db0eb618fc32f893d12e6244c41687f5118e23e24c3cc6118b61c8c00d89870df233fc3a48c6d01da10a463a83c918e20eac1c88c7318ce21146358e7b0f8e2f1c5358b751bae23e440c88cb1acd39ee33286b11cf338240de4cff930e1c3c32d826f18b6039467f876c993b006c25284a9096e12cc1de8c7918ce2c9459689ef14a2298445088e515222aac5d28c6f020e06f43bf80bf0172199464e85fb1caf2f0c6fbcc4f172133fe1d5839118e6319c31f88f90bb220644658cfe930f10a463a840f18ba09bc39183c9081a31c4138801b1bee261c32f87650d121b6c2d68b09136e0e7472b86650f822f0c53c8ae7055e0ac473bc0b9008a39d60838e73800e2a44734cc31149d395e00d81bd1556294455b8b25173a0ef46498ae714f230be5e187c2936f129425b84b318f2319c49e8d1d12e634f44db89ea96131dbc3c0877f18f231bc49e8973136e27a446c8d3c930f267c2148c75081e1c8c1e4840d04e2006c33086730cfa1d6c0de897318da2aac40d80ed020229445278ab716122c945ce8c2f000e0ef42548df515ce2ba453c8a6917862d1c1d5839118e620e43fa88570f860ccc3c08775130e11926fac4a91bea324e64986569bef09bc62d872304e2006c63b87670ed219842d681bd15562abc5598a5114b2298455b8b25152a303c1de84a9073a041c00280b91bee29e457382ab0562388634881e69bef30fc6a883ab072225ec6398c6718f218fc6684df58ef6077c1574dd798da31ac1d5830b18e615bc2b6863318de14dc2998d149b8f1e0425b8d739ae61f0a6ddc34106b6125417544a198ba316c2068c69034a) (ReplayFast.packedGroup 6 0x1a2c5e18a7915ce327462e81a5081a028c11d82310d420f241f28b2514a22aac0d181bd0c72198437844f381ca13cc4c9c0a3037125b641a88410dce25b44c987f4990b316c1d58c6318e206942068c5d11d636a463085ad014628741e482710036039411881d11abe09dc3458bc314f232140cd8ae718ce04dc25982aa93d727ac63c4da98b5a028c072823b1282066c2bc8da89af7297c5e08bd89abf370462f4ca9955e306454a4c9594d62dd42b74a83900a14aa4c3cc9518d910c6639810b18b602f463480e5086231b431f8d0111f119167358c78886331cc62d8c710c8a31842188a8318c631cc4238c751436261a649ce1f18cd2a0e2148c7501ca316c639810118ca2a0c62e840d034a2ab411b8bf118f228244c34bf19ce2231c4c684951382120c4b383c5080227aa556c6db19252a0e5f88c5c908b12dc2598ca8886319146308c5d07921034638801b034a039462f81b705262aac556846b092e12645288a5507c631945278ab7164a2e7459f80ef000e0f94541823b04621a841ce8431129e066c42286f101ae196c1364a8398ba09c400d80e5014a35dc63580d7033e18cc5418c6f0cd216dc3bf81530a6e37d42fb8d5595da352e6008b9699bb19b42b34a838c6631bc3bf81530a6e0ac45738aed14f229bc5e18b9719be17dc2c08e7a8c8b317420681a501ca2a0c62f81010c8a3192655c1ed129919164a08645081a2fc411d8231033607ac0f7815f001e324c63a86f1085219d466e8c62992739c4373896d1327197c4c989c097e3025c0518d7718c610a463a8e71107236ea541ce830525042e05e8c7118d231dc5418c71021609dc50a8c5d18b60f24138801b01ca0eac27883a50732318c63380a303723184649819d0d162f0c53c8ae717e2316c138801b01ca31b464e86271cee31bc3bf82b097e3006c1e48a1504ee1a2c5e48a6f17fe2f145348c41178629e4573827101da223c4d989af11de19bc43081bd15562acc5288a61149e2adc5928b9d17e2303c0038df507d2104c15582af121e054c3c08d7a8d171f0c3e3868b0eea199473c4c93826e05bc637877f0f8632ac1584c858476068c0cd857902de19220dcc16b0335042e50a8c5d18b60f242068271003606940728c5f036e2abc1498a5908d63a0c54a8c610756352c1d28c63016e319408580a304da379439a888f04621be41f181b903a2357a541cc7718d231cc6f58c73142a3214630898798e6316c1388a8318da261c6318429072231d46338e71119618fc47c4a83803609dc639884518d62a0c528827101da04046494a8387922a0c55581bd0cca19b43e38bc714d62dd46aa856e992731cc4228c6b149e001c64986650cda1f1c5e38a6b16ea15bc021856499272e745928ab709e231cc1e481bd155a295458e8c930f8e2f0c53c8ae71bea0fa42078e2d055537d66fa83bc99272e745928ab7108a31ac1e486b11cf61b243ba8c750f86211c5e18c6314f2103c5738c930779321662e8c5b01ca2504322863f0c6631ac6368c6f01da09dc50a8c5b0792006c6428a5115062aac0de86650cda1f1c5e38a6b16ea39f46aac5650616010c0444c8581da09dc50a801b149e001c29b8c850cca19b47444c8581da006c52780070a6e2e745928277142a0f2464287c317862f145e38a7914d229ac5c88c4116ea355473e8565007a16cc2fb4d55879206f45598a61181e285462e81a50d5e39ec3648d551aa225f41de4e8b935a394c4d94e898f8e1594743cbc71d0b309c5ba4deb98d231dc50a8c5d18b60f24206801b034a039462f81b715562abc1498a5114b211ac5278b25152a3a0c63083e51d0e02dc742826d1aee2b9c32e87190e3e08ec118819b14f21abc02c820308022f0c6f587c49d0f316c634801b034a001c081803b069a0e7424e8c63077e028c11d82310d42080a742c271034a02dc05c8d77055607441184e8388d6096c12f8d77047608c46a4c1eb03de07b4007865f078a19d41eb8038908b21244228c63085231d21f2c3e509520ef205ecc69017a381c6a44e81870e0e1417e8339078939a628e8dd7800e39a45ae4dc9877a16545948c1916f935266388c69017a35246eb8e050e460f244238c751436372407b80e71d0231b2654cca918cd3a0650d801b109231ac36487c7178e29ac5ba818f1cc639f4709c62518dd372663a87230036317c0db8761155631b452880e9149e2f446e48006927b24f463c4dd798e21c8c63b8dd704de039c3b48e13075e28541e4801b18e6063c73186370c4a31ac63786c90f8e2f1c5358b751cf939fe3be89de9cfb15bc2b6866d0a6e2c2270fc831107a1fd4465833d07020c441ad4e1399f238126ebcc7118ee1c8c62f8dd70eba1d2c32f83af0d1216b41e4801b036e2abc52c8bef155629445ce8b2518e6211c63a8413077a31cc50a883d106221243fa8c6b10ae1b243e38bc5178e29a45358c4116ea0e8c709897d0cae19b40c7856e9c2726b44d787f9113d375e70283c9003606dc5558a51149e31b4074800718e22f4463b8a150e46211c6e48c749ba718ac6354dcb83da37926e4c83d106221243fa8c6b10ae1b2403687c7178e29ac5ba856d0ade14f428387ec9a9302f46a48c689af71f9c4624d7380520baa67fcdab169d2c2670981bc853718942cc85d8817b1c8c6388c6904e2039462d829b017a)))) (q (q (q (ReplayFast.packedGroup 6 0x31a47148c69020a02f470241b78c4238da05ecc6909ea31a463880bd020a1db46368d11155a318462e83c9081a09c400d81a517e206dc13b868b04622f0c0e88a7915ce13c415541b798da31841d18bf1079209c400d8c5f036e32a4555800514a22adc5928b9d07ca33345738a7916e22f0c3458669031e39247318c770c6e18943938c6b18de195c73d85330ad9333615582b107d238825f8c145028e374a556cc5d081a06940728d4918be03d46328ccd142a286c5048c7718ea31e45568bf1046d333607281a5081a31746a48c5f01ce09dc1e4801b1c0e2f1c5358b75031e0ea47318c630c6e18946358c6f199a39f2703cc5d081a06943e386af047535262188293047608c412e825f1a91374e6378c671b97189472a4b2f965e195c5328ba69a2331a463880bd020a1db47038d109b8329746afcb2b07792a66003815d14a630d454c4d1198d2381462e8c6d0792006c07283a30752318c048809d001e02dc65482771a2132a600d8109195206da557cc19155d356e66e8c6e9a233174048809d001e02dc0548c6b00ce0f24666884718ea286c3e38bc714d62dd466e8e7d18dd33763128c86999b1b2467c4c878bbe176c0158c8695273a145514a919ace31e23b6cc7118d20414138801b01ee03a407c8a911c0e1db2425c9f118f11db663283c9036e2aac5288a4f000e38140d2840d18be317466e8c61027e0f240db8aab14a22c941f28b9d0752318c4258ccd18c20f243b68d5a909704fc5e18a7915ce0ac4155877f007e31bc4258dd31cc51db66308c5d079210340d286af046e07441558ae714f22f0c345872515261db463a4cdd9b9608c2548c10518d2381408280f918ca03dc07480bd18e231a4138801b01ca38a45484cbd997a0ef2548c06718be0f240d28c5d036e2aac5288a4f164a2e74003803b0752318c054809d18d6003c2188c6107ca04fc4258a91199b285459ec49918ed2a466ad868b0e4a39ea425cbc3178e29e45358ae716ea0ac4155877b0eea012c32b8e7b19b9042e688829304be379432f81ed0dce08d2082cb3d020a31a40858c5b18e203947148c73143a212c6368a9118c23334637862703452a466368a1d084e318c2158c750426085c62d801b01ca357c13b87c717862f1c53c8a6b17222dd41d28c651b8231bc1cc8c6702d6067431c8c6b152202fc05c84951cd617ec3be8c7909ce3a0442088e09cd722844578e8109ce31e26fac0bf017217ea6e0c62702da0672425cc6918e2316c0858b3d1c5231cc50e842718c610ac63a80e5109631846668c6f03360e640b78c669ab71f1c3e286690e4a1dec70481be9097356c2d680e510951bbe0af86ee9097068c42586489ab703946ad4d9991ba319a6bcc2fd1d02136c1e24d5b82da066a666c77f042e08241e48271003633343e280b9179e0ab4692ca7515e1298e0038a6514c52cf662d8c690216109c63184e9016e085c10480bd079231c4138801b01ca38a46398a1d167a31b46ad8c61199a34946374d5b98da287462d842718c613a405b80a718d6084c10b801b034a03942188c5f04ee1f1c5e38a6b16ea356c63783a51523041c5488a51149e001c6b4c5370ad9356e2748d258c4e166c2ed4b3d98d231c405e8c5b021604147148c73143a109c63184e9016e085c10483c904e2006c59e8c61199a31bc0b18d5f04ee04046bc8c6518f20e6463388e506760e1424a8d18999b1dfc3e28bc314f22b9c15782ad07ca054c65e48df91be31e2664ca5516d12cf650e842718c613a42158c750426085c0d280e50862317c13b81010f8e2cf46324cad861e0b8c66449b789c20f12279c3bd0fda2cac250cbf717ad04162798c6d1b8231cc6388c6918ee2854085842718c6085c104842b18b609c407284a1020a09dc3e38bc314f22b9c4db8c610346066c31381371a4a31ba4dbc26f18ea26dc62d4c9d999a2c92082cc6918ee28542138c63085631d4109821704120f24138801b109631ac08280b91ab6318464e87310e4e06fc5558a51164a2e741f2865705561dec6564c9d98da285462d827101ca1f1c5e18a7915ce13c464e4d5b98b603940cd83991b3112862798c690216109c631842b18ea085c10480bd079212826acc51d0add041650a801b020a2a5452c8aaf037e19a433687c717ff2f242b78bf594de2dda250cc5b09d202dc04c80a718da31c46348c77142a09c4072883510821fd42d084a118c22fd413b8d6897eb31b400d80e5020a2a5452c8aaf037e198429685dc894306940728431094113ce6e08c7318e231a463b810b084e318c1098217082210ac1e48a150e6a1f1c5e48a6f17fe2f1c5358b75178a29a46208b87111e31d400d8835109621046ad8d5911de31ac3fa81ab01da141c1cc856d10ae26cc4d784f3121e20446fa8c0d118a25b652e8bf489e713cc4b683bc9c5b243c2bdc7ed0af6301a6fac97b12f225dc1de8b251652294452c8c0716fa243c2ca87fd0b8137ae27387ad059937066348e29021536ee2158cf8997b001c65e8b2a9b530e146334c85881208024b6c56f0ada16f429b8533135e25f468a44f3964a2cac5288a5d180e296c00385370ace141c2de890f136510c612d8292821702f4634810b0862316c1d58c63190a31c42068c5d18da13cc63080a3143a0f24138801b034a039411d823103a21a844b68d5f04ee) (ReplayFast.packedGroup 6 0x316c5228c691a9a39ee763883d106239ec3fa4ecb8706319a764c8791d8f0c641ad4ec59d8620f418c8831109223c43fa835b10f2186402b8d129d8720f446788f89d8336ec6344ebf948a28fc634842b18e93af630b861d10e216a273dc33d1a85353605982bb18c639ec62d48098cb6328c37080b48577047c40440b38a4a042c32d8051001e00ac01280270d0e328c3708d4d05260aec2468c69016602640b58ddd18c53aee492840a81670144007802518b602cc758ce1f1a8535362928051001e009c32d80250526120413645258cb6196400581130a4a3534323880905261bbc0b186790fca1f7451687b89a9b044c2928eb11a993ae660c8a569d6b23f44d94eb1838a0a4a6a6c00d0016353405645259bca044c06f8b030a493abe2bb8686960718ec2ed4525877e044c06b8809001a002c58185251a9b212405545258cb6328c06e81130016042c0e280a90d0e1494175835a96070034005810b015a1b840e289f195061a1a404c647033d042e32d86770d0a27c475882931bca120475786410c8e202421e8235021607c4136800b108e02ba404cc5b091a31a42408de50d0a19dc58188091d6a196c13681ed1a9a08d275bc8b511761fb275ac0dd06b53abe33b87e5147e3aba759c883199b29746664eb18cee3abc51f87e50c82191c42380b5816a00240594eaf90062c0a756c1e91d57195c55c8ea9986a2e7a6bdc7ed1af6001a753ca9f16e230fc0c885670b7a16ec4d94cff940613dc67f8e969d4b1cac4bc89ac9d471e0c3c486569a6f16c469b4ea1828e1e3c74949f186ae27c274fca451a770e5c63449f1804a044c007805100aa34ec4f88c669d3b1b3c2b743df90120f7c51f8a39123d34ee1c188d1119634ea4f8c11f18b627c4401884716070f6c24c891e94cb29945814e9b877a07a474ccb27186a2ae274bc9dd13be25dc4bc8e959252249c6a44e9383222a7c53c8b911d2317f42fd85351d1f14cc6ca4e8d86720dfa744cc631cf712347354e7789660ac2735c3a918d139262fa85350fda25dc441886c9c6f160468a4e298ada38865fa8c289c0f2e446278c209c0b0bec1de8afd186a2c9a6f0c025001d374e048809d001d36ce11a8c5c9b371e7c3ee4d958b02160c6a4c6570fda12862508ba29a6f140c2d7868711f626ca695c7a113dd29463b7878f12df27bc63c491781ee051c0c88aa1154629a45358add158e2dd413f82210ade08fc12181d303ae3452466c96f100621423eac6470fc51f2640a856c8657294c593800706560ef2144cc6118e6316c6348289122e1f243ea8c67119a351c556838d18c923366398c6118d21f546338c7518c231a46398a51119a27c2528cc750f4231e44fb8c771a2227c61c98c628fab13543ea8c7514a227c43cd87a10f9e197c63c867713ee31dc23f88f91382232c4ce49f198ea135428083d3119a115c1e183fb07fa0b2416680d704d6124463b89f718f223544f84a518cb619743ca86f70c821f823eac50107a61b7c6a386d30f2a0f142358d2a8f93245c6308c6918e61f243ea8a511a6e351c3698aad18ca0e3463384d51a570b24165805904012ab623d8487078929463e48c611a9231d248bcc7318c231a452887df1a9231d448b84d1099613641e2844307b62ab44f6c65d0cb23934245876a922f31cc6308c6914a21f7c6a48c75122e31dc245847f1a8e0f1248bcc6114a21f7c6a48c75133e245c32c865d0ed6393432e83bf1ac5245e63087df1a9231d44f689170cbe1c4c16482cb00b2351c10049ed9a8e140422183c508da11ac4f68d2b05920b2c02c8c849a9323344a78d4909a2132c26c83c518f2122c4fb8c769a9314041e9845707860fec16482cd0e260a3406b826a919b253c6888c7713ee31e426c8501197210cc235846d13de27b44668da512952946630879b0f421e5432f891718ee29446318d11891611fc1e28cb91b21294663b848f14a1246648c89c0999b2f5c3f6491798f231844fb8c751a22318c6a38917088633341e24d4789a237825eacbd50fd9245e55689171a8d34462268501155a134426589170789333623d8a51873e3192334c79f18dd0a26144844b0a02134426584d9078a31e42458c7713ee33e2144c66918ee0a2432e8795199a1f7c3768c7513ee31e426c8a510e3e27bc4f688cd129610d42804a518dda31d44fb8c7909b21e5432e8a51045e1402666c7950cba19a463b87110e2629440f68d11089e33346a3c3c509961402688cc7513ee31e426c8d94999b11046318c5b0a021354655c39318cd2ade29985fc94a30b2426884cb09b20f1463c844113ee31d4376823507c22ab2144c66918ee2adc528865f0daa07bc3ef876b164a32ac0e182891a8e0f12655cdb31b3632a622083c4964b132c12e82c894a319a463b8ab70dc21f7c5288441086a113c1e28c75099627dc63c846b08da36541644a5194a231d44fb8b2518f1294632c8a51164b13642804ab78f361e8432f8c790dc227dc63a844f155a1a1411a82c10a012ace2c085851a292ab64b9882d1b222532528c67f0cfa08d44b9882d195519a6334847f091636441e2476d846a009c0e281cb015e0034028868b84d60f1426882c48cd3110421a847f078918960cf81a302be13a21f2c75b0e92197a118c781096e0ac204fc093013e003a082ca61156502f663481051c0a)) (q (ReplayFast.packedGroup 6 0x3b0a139cc6d02161b8432d86df0d5e02cc62f832b109231ac13984e918b63794769862f0f9e31bc25088f30cb20c644188e3f06b621dc4f489ef0806252a144ca0f0511128633080f718f2019c18c8e3f06b6215c7208c67029223040c88aa314d62dd4668856f0a0e3a4c24ac7ed09423a8a139c10b0dc20cac424800b001a02b4323810f1da5042e32d80b318be0cac4248c6b0cc2196403387e50c8e18bc31d8c5b18de31b407b87df0ede042c63087b9028e3b7c18d8847062e0c6471f8ee518ea31a41398dd306820d6c06783831a8509ce0338c6d18be316c07b814703222a8c5358ac7153e29e45738c6b18ba379421586cf06b6088c48b8e4104e639dc633410b81660cac3f286470fbe18ec3178c6f10921e844a3810a860312d44ee410b9a8a2ab46348c79052a1dbc6368c5f18b603dc635834d0cc21964033810b057e014c1008dd30456089405b839718ce0cec1bf8385060222844658e03129a34f43fb8c751d26280c0a18b91078a12541ed8c770d0e1d042818b8514b22dc45b98a7914d2313456e8a56970b280c3308b85171629e45378c4d15c2295e74b84ab14ad2e46501834d08b2120c63b874114ae2b6c56e8ae115c629e45348a6f14e22e445b98b8b189229642818d370d0e17d429988fb1d4a345252cc5c30bca15a252bc74114061984141827f17d629e45b88e4904b22b4c52c8a571742001c32b85090a661adc2b34e49987e2e142c08ea50b8623ec281868697d7280c5c88beb189a3bac74b84b1077a06c40038a5714be29645308ad316162f647244eeb96522cac52c8a5d15a62c2c5eb8e4984b20cbc2c08e4882172ab46348c5b1a86042c1e2833908d60b140288171001e3ac6014802506b535165568c6918b60e5c633849902170f641ed810b0d0d251e19587e50c8e316c6c88c691a8a0cac18d832b1b2231a405987e50c8e316c31d8849128e379475849478fbe1e84195865903da211c18b8831128e102a6c8c4331b213abe2688aac9b43368463c4de5804a24640974cd18a6a15b2610c895168f141c2e44919801a02b2195c65b1d5e0caa3b6cdab1d2d19de5b88b850ada17942e3432b8eda02d432387e50cb61b7c63a86770d5e1f840598c5f12321e7c3ce8c61065623e252ac65717462fdc0e98a5b000d0cae62e8c790bc231ac631842d0ede02d4330865b00ce228446788d70c261fdc6338de5033e130c63b802513ee02c474b803b189a314453c8a6915862dc46108b47044608844b181a9034e075c0ea8927065629545b485470ad90cae2618a53164e0cac00383bd047e25ec23249198eda02d432387e50cea3bb46368c6b18c6196c36f8c7518ba10b435787e10ede02cc62f86610cb2019c6378cd11de6039401281930162015477588510fe21fdc47c88a11df631843dc88d518ce055c55683e31dfe14d47478b9114f22b0c11181a91e02246463b4f018a6a3a3c5c88a7915b61d0477e88830fda2f5c52e827f165609041de4eff8bfa38e42b64efd8a6a14cc7478d951726339c2e34efb8f4223a426a835706fd3be6121823f1a293bde2838e9d0b923bd66738b729de702d4323819f00a202c400580291dde3bac4284ef193ee3a3c5c88b9714f229bc6108c3f18aa258c4d789cb1d2d3a3e2fd8e8f0bf93bbe3f888f906b60de423d834a9ddb048c2ef4cd198d2318c6688ddc9dd7206447c4cd18eda31a432d80b50c8e1f8432c8cd101661db462e8c630cb602d432387e50dbe31d421686770fc21dbc33087a102d631e40cf8025021e02c4029805511f2228440c8de510a231dc774c7f71dd233fa668ccd10f713ba62528e8d04d60b123b6cc6301661b843f287df0c8e18bc62d8e6b0cb619643b687b91dcf3b84772c501090e13323b6c0af0dc2196c77182c30582132c34584410ed93b8e2808ee1886a2ab276fc8a11bb61fdc7494edb80a20602347c5330d1e15b276bc5df18d93b0641d8dda9bcb2704241886f1339353663189e58752316a48cc65b0cb21ee44f289191bb52c0e1c38c6693e3293c00345258016003405844e1822e166c581410b80562a0a057c00b001a02ba059c0b3057627c4085862f1d8620243f2410b9a9a0a2c05982bb18b635342928025001e014c08582c51bca12342708d4318d126de633849989b626da085cc6f01660aec62d8d4d1db631ac072806718c2051c08581a5038a317405a8ec103222a8c5358ac704461b3c67c410b81660aec62d8c6f028e3b5c6a6810b093231dc2928025001e0154072865b00ce1a1c36f86e1101231d462e8ec103222a945378b5506ae12346348a0f072e13dc633884507053b5e76d8ed69dbb10f422483c49db727c432d8eaf994619043f249f19a9a042c32d828f13e2328c75749f19a9a0a3c2928025001e015c09580b30216196c76d8c6f0c5e3af43e889f09db702cc15d8c5b1a9a0a3c1458a2d18f2291463489f50a4a0094007805301ca042c0338ed70d0e1b843e88c5d058e3afc63084b71db3051c6c2c4f71b0a064276bcd4d025600945414ed594ea2aa2766c3830c320cf42d44e8989c2319a6a6c0b30576316c2928d4d18ba374c7444d4d9a9a12346344e7b96e2159a6a6c0b30576316c6a68641040a39ec05a4ec1891a3b026a6cd4d1d9a3b4e47c8ed1863220f441887f510e60d6a767c0a1012a003a766c0b30576) (ReplayFast.packedGroup 6 0x251e1d4839718c6319c0ba8ece919715cc30e484994d208f456e827e815702a404d8c5b0cfe19cc2f088cb1cc631a44a388f91032212441d87f514ae21cc75880aa94af196c32c87e30f723b8c26582c109a20f1422082349197026c62d8a45119631a24f2cdff18b9232e1d48d02813702a4047809b014a003c62e833d18de27945228ebf11952796087891d067a196432d8673128e1ee43f148cb98d219646968c770e9e31b4330894718f2232c70d4947945a3b0447c48cb941e043c48e8c610e46232c3c784b719fe1f9c44a8a56923b057c0cf48cb821e23046338161033d02a648e89470c8e02a40cf410b83ae1aec11040b3912a3ad2056c5030add02a64a3891d015a31bc0858a4518d228fc63a80a918c610a40598067004a048c0878c6d001e35dc0298055011e31746358a830cc227d45228c69147e31d451c8c77145a31e462f87410d9e1254633803b01ca23c43678c5f13ea196c1c38383094a11bc27b826b16a22d4c5348a6b15ba2b1c5ba8c25050609fc110856f12ca06943478ef911f6318434387d1058d0cae465832a928f042c5228c690152353248ec10b148a31a40548c63123a18ec4f2805103263bb42ed802b01b6003a48ec0ad021629146348a3f18ea02a463184290166317c51c8c77145a27d463683850752316c323891c92832504630491d98de24746358741026e31e4330865b0cb2019c2ef8c610f721e3c25b87dd09ee1abc3708b4f16a6317453c8a6b1bd22b9c56382b10566088c1388808923b196c32c8ca301361f7437787b89013074c5a98a6b16ea2d445348add050609fc77c8d2e8bbf019c377816b1282026c6338c5d18d61b3c24a4385804a033c0c9812e815b042c05480b3015a0e14028800f005600a401280271012233c31785df147228fc522865b0cb20d6c234849f07b61a1c65187d110a2344c3f98c7e901302cc0858a45147202a41c280ad00a2003c0158025004e00a43f884e106b611a41e2834b123a05bc404868689c30efc1e1849e870b02b4317810b148a02cc51c8a2d09c2319c46b838517d6015402b8383070e187419c879f09d60efc24f438589c2319c46b80ad0c5e042c5228c690152318c32d8947001e00941c289e4928f015402b8ecc89c3042c5228c6901520e4463143858c5e067a056c10b148a31a40548c63145a196c2708ddd001a18bc46b817506760e141c183ff060a1fcc4158c7f0f3e119c27540a98216291463480ad18de18bc4a38c5b172231740548dd301220e5c6338cdd82ea1964762865901aa344c30c88d71a852e460598c5f0216291463480ad18de251c62d862f145a31e451f8c7500ce2e4463684e11d9e31ac3678beb00760154028805704e6337425284b518ce235c1c34cdd9d7e291463489f509ee2d4c5358ac7044608840d38ebf148a31a44fa84f7169e29e4573862f1a8a001c66e823f02720ac41cb876f18ce235c30e4d4581ca3afc5228c69147231dc4fa84f716a229a456e866114b629745d18cdd03ae195c69ec72f1a13090c13f4cdd8c5e31843cf88f10c392fae6f08cdc97233424059810b148a31a40568c6f128e316c2d68ebf040a18bc5168c7913ea19642ad8de51d3e319c5c884f7096e31840be8ec4972302cc62f80ad18de019c4a38c5b01ee08142ad85ad1bca18bc32c8b5514de2a940c881371d89251e31784e9067b043c0b1819e815b042c19e8c5d1d7e02cc62f8a3918ee02b46368741148a31a45168c79147e31d44fa866100ce212463586cf092a251c6334b85935a271c4af4495918212d427b8b5314d62dd46688a57112a220c24a8cfe96f313a408783731c7d295e27b8b5114d231044d789b311fa33fc3c483de928f251c62d84e9021e0cec7634947867a212405980ad030e379418c89199c820d6a295c00b1231149e5c58c01188d0f7e4bb89791a910cf60598c5f021628e463b80ad18da1d045228c69145a31e451f8c7513ea0d3403386e10152374c051809d18d602dc62d80f7072e319c19d833d11ea0f7c0c881370286051c1c1838518c212946bc83c703960f6c34385030a561fdc29385c3170e2e2c5348a6f16a22dcc62384f70826247c4d68ea512f6245c570827e8a4f1d0433085eb0bd23a5c5c28c5714b229c45bc43df867631b463580b70dc2317c51c8c770e8229146348a2d18f228fc63a89f50cb22a845518aa514d229ac5378add170e31045ba8b5504fe0a0c0d283df06b6149c06783bf078e0f4c1ed83851bbe1a1c25282950a0613dc2e184130b02245c4bd89ad123f25642b74917877a361c12c43df87be0b9c29586868a4f0cec1ad80cf093e119c1c2433d9ba6019c0858a4518d202cc62f8a3918ee028c62d80ad18da02a407b839718ce0cec04e86e10e8228fc19e8a830a4e06445508a6915ba0a0c0d28687107a0f6c48f45278146316c3708137028e0e0c1c28c61062612640e587dd058208d219ec8f1021502b631d80ad18ba374c08b8272815b18ec08580ad062e38fc1398025022e048c0078c5b00a23a7c633832b867a0e0a139ce3f1d92176a056c10b040a18ec2f08a4518d2196c13985df0bb600ac28f88710b563204006819f015909ce2f0865b022e048c62d839718ce380c46585270b561752085c65b0656042c33a84a104e618ec2ef85d511f2045c43885aa8f9f364455644a18c5e))) (q (q (ReplayFast.packedGroup 6 0x196c32c8235159e10041e18501093d13e61df84451bbd12666e9833b016e081462f864718b618bc637864118d631b463b88eb00ce0a543e78171051231a424c849f078e13e418b837e89f313e414a80f7094a139c63c84f70826177c56d8add15c22b8c53c8a6914de29c46268aa116e62e2c62481910166050c52c8509000e296c52f8a5d14c22e8c5ec8ea31d6e3a5a2efc0f7050609fc2ef819115422a8c5348a6b18822dd42f4891f12b2142473e45df82862c2428485df14d22dcc48f85e9188e29bc5c58a588bd33a944d6897b122d177e5c38c41016629642e18b710bd217ac3b644f981ee2d445a98b5514d229ac5378add170e2dd455282830322050c52c84e18a122c2224cc17104c6136c16540ab8152026c3ec80ab0f9e31a43238c5b0ea61d3c1cb8c670c82379427084991c3d13861718918870b115424c83fb059102ae054875301361904323874f18ba317c62d8c6d01ee18bc6378c6b0cb234b463b872300ce31840a3819115422a8c5528a6914d629bc56e8ac716aa02ac6348dbb04fe0e1467c449598ce38d463c44539d1a319a1c2c6cf141e35b2055c0a90ea6317c04d864718b61f64033874f18da03dc3178c6f028e06445508a6918822a7c53c8c4d0cb234b463b87230cc20cf463c878f015614044238aad094a133c63a8c6713ee23040598e96867b3b94055c47b1971028e7578500813712542ef88f9092a177c05580a318ba026c6358d6718ea1b3c631833d081a02a43a98c5f0e9e31b432c8d2d18ee19cc33080671142234c6ed88d50f3e31bc3fb8c6718d21f8c3b787a11de631840728157155a3bfc1f185351e023a3c0d48b9b0446064e53a8acc815731e404d80a3092a14942ef88f91032228424a85df067a028c62e80ab18b6026c6358659015234b463b86730ea61c8c03384e1004a064c05887e30076014c02a876f08a631d442886cf070a1fdc63489f701ca103462f86610cb60f4c1ab8aad08f613e41f1868b06fe318463384c31d2e313453c8c1288a70f4c3098453093d184e21b8aac89c3206424a833d09c231d4738883910e60d6c1e98d7289c312542ef80ab18b6026c4a7838510a231a44038eef033d125618d833d8156316c27084e9021e0cf45168ed2867b02a4270884718ea02ac62d80a318ba026c635874f18da19646968c770cc231e4274833d18de043c391806713ee1b3c30988f9148a3afc634819f02c21252309c4e9021e3b4224ac49518cd13860518c5d0156316c04d8c6b01521d4c62f86591a5a31dc33987230cc2196c0338c630bbe138477285010fc631e45568487094a1dbc1f1840309a2367c63087b918ea27dc21686cf14ae228446786130fee067c74b80e5004a31340588a790076304e5618adb044609fc0d481a71507090411f8cbc94af177c47c47d583ae2952270c5df18c631a471284e08f3f23546ee467d9862304a270cc690bbe02a433987530cfa19646968c79070a31d44b9882d09c225321c2c659015234b463b89fd18c6028c62e84270ea6177c0558c5b013631ac3a78c6d0ce61c8c330865b00ce1b3c1c28a5718c21f543b7879f033e31bc012810f01621254029805518ce23e470188a11dd1295e4fe84b709ee2d445a98a6914d631045638c250166042c4b1892707be26bc44188f90fda22845eb8cff14ba1e1c404cba30cad177e0518c5d0156316c04d8c6b01521d4c62f874f18da19646968c770e46198432d806713ea291451f8a2d0f9a3afc6348c7518f21b3c1c2819f01ca009408780b100a6015c75e8c6f092a319c69f84f716a22d4c5348a6b15ba2b1c5ba827f044208f43478809058d0e1662e8c6b0d9e317c6368067026e01441c280b10052177c63084b71bd213dc5a78b5116a629e45348a6b168a31045638c2501660884111896303aa06a44938a5707be220c1ad87ed063e2f5c52e8b2b077a090423245df82da177c6374a57896e37a427b8b5114d23104059838387be26ba051c0ab18b602a433980a31aee025c631810f123a067c686816318ce295c522838294af318c32d86590fc61ee47738383872231a2055c09b01521d4c3a7867f0ce60e0c5228a830fc602ac52b8ec318c60e4c72a8c669507061c541438381521d3c636809b18d61d4c62f80f70e46019c6348e63147e1f3463a8cab16a22d4c5aa8a6914d629bc56e8ac7154a09fc0c8823d026e0e0c62e8ebf0d9e08840e88297058f0b1c6304cab98d2398c5168c7901521f344fa875318be19643a78c6d013603dc0c3865b00ce32ac5378aa5032204dc1c18c5d0a563afc27b84a5096e318416582cd04d6014c1e18200870731a4731839718ce0ea4631809b0122374c66e8c6f028e0e0c6304cab9cc628b463c839718ce0ea463180a90f9a27d43a98c5f0e9e31b404d8c6b01ee19fc339872300ce2b245708aed04fe08f46558c5d0122374c66e8c6f0706318425b81470f1e13dc159840d03a208d21c1cdd3067605c44788317070532ae5168c79147e31d44fa8ebf0d9e13dc11084a5096e07445c8c2c918c12a0e05a8de51da5251e52287e2919727dc74b40ab81521f343b7874f18da1d4c62f80f7013631ac33080670f3a1e846378c61028e3b7c47c409b8136316c055805500a20254631883b105e1fd41958caa815702a404d8c5b015631bc66b8a450f9a31a44a388f11195) (ReplayFast.packedGroup 6 0x13f627e8c6889cf31e463084e718cd35167448c6089bf31e426f8c6089b7318426d8c6689b331a463084d918f1135e63484d718f113566348c6109aa319a268cc6909a23182265cc690996318230ac61518dd187630e8c6e8c3f187c6374d3398e231e462d8c671a6631ba294c52918d91486636852118d532266368c6f191231aa28fcc6d0a3e31aa291cc6d0a4631aa523c99f129e1eec4e188eb148d342e62d8d0b18cd34c662d8d3118cd25ce4b98c74847708ec62e4237846e317211cc23918b914062808c68816308142ad8309016119263dd85e10b5a23ac2ad864890a7156c4a788eb0612214a326c7bb030e1784475855b0c992156184894f0ab623ac42a464b8f76061c2d6855b0bc2192a327c7bb11d6156c2d681870c9d0d6e1ad8c64812b31ac04a8c62814f31ac62d80a718c506660cc8c5a832f065c62d422d845a3172052cc6b18b6029462e4d2d9b26316a04bcc5b012e3172050cc6b0142318a04ecc63013a31724f2c9e518d50266631809918b5023662d808d18c50bae18482ea90a3253c2ad830910a1172e2e58c6c8b9b173463645a58b4a31ba2d0c5a118d916a62d685a88b5717842d5459f8b3e31b22cec59d18d9168e2d18c6e8b3731b42cd8c6e83fb081414a81fc82670d3413785ad026504b6137834d030e04b20c0c5e1030e0a540c0417f86ba0a540c3817e83070d742f081870305066e0cd8c5a85970b2c63042cf859e3182166c2cd18c106860d08c5a8c37186c637452f8b5a14ba0e7c26f039d073610281cc8a5b156c29646d798d61b5c63a46d398e21b4c63a41f983f231820fdc1fb18c107be63081ef18b912366348c65091a317a249cc5f0926319259ecc5f167a3192247cc7718d2123c632412598ca049462f411f823e317a091cc6d18b6048c632435786ae3192094cc65025231b208dcc5b023631922d3c5e10b5a169a3dcc5e113860a543dc418586ba178414a8184833f067c62d419d833a316a0d1c1a318b5049e636812718bd189e6368c5b0c4e31ba311cc6d18e2188c637411798da045c632411198da044462d411d98da047462d463998d6316c31c8c6c8c7b31b4638863d18b518de6398c6b0c6e31b231dcc6d18e618ec638463f98e6316c31f8c6c8dbf31d436f8c708ec31d8462f45cf8b9e31b22e9c5d318d91d46638875118ed1d7e63b875f18bd1d6662f8c770eb231c264bcc771a5a31c23a4cc6d0e9231da3a1cc6d0e8631c23aecc6d0eba317a3adcc6d0eb631da3a7cc6d0e9e31c23e6c7cd18e117462e88c6c8eab31b4638875518ed1d9613785ad0f761d923b3c7bb133e09bc3b3474d98ee1d3462f474b98da1d2c62f475798da317c3ab8c708ed3267c13787bb0b5a1da24dec9bd18ed1e5e637879718e11e6663c879918e11eae63c87ab18c11e4e63c879318e11f2e3e58c708f631eec14a85e10f610c4e2f087bb13860a541894a4b8f7617846fe47b38f76270c14a87b28f4b31843d28c6e8f5331843d48c6e8f5b31bc63c87ad18c11e9e63c87a718c1278e4f18c78857f0afc63047a198e231e43d08c608cd331c43348c608f3731843cd8c708f2b31843ca8c708fcb1f9463847dd8fba31c23f1c7e318e129266338c5b192e31923b5c99f04de16b43b5449d89de267c1a6849c9487267c4a784ef138623ac5244a2b933e270c27787bb129e292a471cc7518f228ac63448dd98d231d45218c708f5f237447187f4858b0b3416287190f5d047e62d811f18c9350e4d989af120225ec1de4d3b8d9a10ac3e38d2f92c633e65e389ef984e30924f4c9ef080627a23b0cc770ec231b2164c2c904720b3406b809e99bb1b8436a865e8dd71bac62e4cd7931a23644f74cc78fc61f943cb8d2c99570f340de4ca98e2e26721c3c37f070e21cc5ec4c13888610dc1e24bd99032239a5d1c929124e151432b8ea916d10bf60f682fd0872102a5bac445038608ea597c8ff11fa3a5258dca391a5a1f82573c8ff03561b1c5524acf84fa086c553cadd18862b12552c2231c7a259230bc59b0c2d29d653a8b1a94f3174c08e8111001e023c2a7857c94e306ac141449990861262537c4b714d7051c3c782b294d3152430b4a61834a08ce1198c5c94bf2f345534a5d84fe09f407880e714b306a465e4a5791f225744ad84250d8e1e7a48cc9af136625ec4bc88f991fe24043cf48d3819e3782427c74f198d211e40c881b13e520de3f887f3109d1f6631a87e10fc61d0c65147b78d16017c16247b58346047437781a08f3f2cbc1de476d8d9a1f12345c2c505961a9c10046418e6a27ec3e145e9867213241c0425397862f1c53c8a6b15ce2b1c15682530439177e17e83bf1d020e0402880d9001d13e60338083063a31ac1738499906e1fd2189c7b50cba1eda11ac435195102d625284b301570b1463040a9804a04ba04dc09b0c82191c05580b518c602a462d87d9062608d4735431387523b8463442358ce619fc11a865b0cb214040518401159d02ae4238c75015602a404d864718b61f641898c670932121c69d44998cb234b462d87530932177c3e78d3a8933112c69d43138156374c054875318be026c3238c5b0fb21d3c63680f70c5e31bc3e586591a5a31dc33f86730e461984033833b093231840a38191154a29bc5aa84f90bbe1034225831318d2390c63c84b7141e13da2efc67f0ce6)) (q (ReplayFast.packedGroup 6 0xc6e18d8c62908731ac4218c62906b31d441a8c62907331cc41c8c74907731cc41d8c6a9a0f341c6394cf799ee31ca416cc73105a31d2417cc73105e31aa479c8f318e5336e66d8c729af336d463b448798ca121c634448b98ee122c634449798be125c63b449198ee317c2488c68937726ec63b49bf937e31da146c28d18bd120662f848118c9121663b848518bd11f662f847d18d115de2bb8c6a8ae715cc6354d739c5e31ca173cc6505ce318a18cc31918c50c461888c6286ab0d54632457d8afa31aa420cc63108231d26a9cd9718e90c7618e8c6285c7318c1718c6485cb31941728c6285d30ba4631443f98c610fc634443398d210cc6314cb998c632e46344ca798ea329c6314d0398ba354c62d444d98ea318c2268c68907b31cc41e8c6299fb33f46394cfb98d6340c639483198c620c4639475398e631e467d8c628bb3176463645dd8bba31b20f8c1f118b9153e2a78c6a83e707cc62e45538aa631ba047cc6b011e316a049cc6b01263172048cc5d0122318a045cc5d0116316a131c26318c1096e62f825b18c1181e3038c6e82c3319c0b08c5a82cf319c0b38c5a82d331bc0b48c5a82c731bc0b18c5a82f731bc0bd8c6682eb319c0ba8c6e82bf316c0af8c6082e3319c0b88c6082ef319c0bb8c6082cb316c0b28c6082f331bc0bc8c6082e731840b98c6e82d73184633816b18b51b9e638875318bd1b9663586e518b91b8663a86e718b9126e62e86e118e10d3613784ef069a126a3cecc7118f21e74637454998de1524635459998de166463646058c0a31ba304c60918dd182e3058c6e8c1b1834637454d98d6153463745518aa231ba0b7cc6f18ce05bc62d4d719bce31e246bcc6f18e6235c633417d98de319c0be8c6082db31bc62d816d18c1235663c8c6711aa31ca3a3cc710e8e317a2cbcc6d0b2e31ba3d1cc790f4631ba3c8cc6f0f2231c2130c26118bd176e2ed8c6c8bab175463645d78bae31b2687cc7918ea343c63847df8fbe31c23f0c7e118e11bae63586eb18e108a61148c5c8aeb15d463545798af231aa36ccc5d0db231aa36dcc5d0db631d236acc710daa3172368cc710da231aa651cc6b194631c22b8c57118d51bb663a8c710dda3172371cc750dc631aa36ecc710dba31aa374cc6b18e21ba463a46f38f7608142ad86f28deb08143dd894f0de91bc63dd855b129e1bc24b4c96918e904ae62f8c6d02563192090cc5f18da048462d4195832a316a147c28f18bd0d661ac8c6485170a2c62f411398ca044c62f410f98ca043c62d4285850a317a08ccc5f0232316a086cc5f021a316a08acc6d022a317a3a2cc770e8a31c2316cc6b18b618b4637462998e231bc3148c6a8c03180463746038c0631ba310cc6d18d618846374cdf98e6337c62d463598da31c431a8c6a8c8731c4635864318b535b66388d7118e533066608c5a8c5731cc635862b18dd359e6398e1318d918be6398c710c5e31ba323cc7318e2191c62d463198e231bc3188c5a9a6b31cc7008c5a8c6731cc62d863318dd1f463e88c7092e325c463a44fb89f631a24dac9b518ed1f4e3e98c708fb71f6c63848f791ee31ca47ac8f518e51f5e3eb8c7089ff13fc63449e193c231e2478c8f118e5289e6398a2718f128a663a8c71145231e251acc7518ee28d46384a2398f231c45118c76948331d46398a4118d128fe6398c75147e31c2519cc7318ea28cc63b4a1f98f231d450f8c76946f31d463b8a3718d128966348c79144a31da510cc7318f2288463b4a3b98e631dc51d8c68945f31cc63c8a2f18d128b66398c79145a31c251ccc7318e228e463b4a3d98d231dc51e8c70948b31a46388a4518e528c66348c71146231e237bc94f0ab6081437b4a4d929e267c47584ef0f762932426c55b129e23ac42642ed869a0bb209ac34d04de061c2d68134825f09bc2d68187025d34366338d0d18b504c6137834d0b5a061c0984d279a6a316a473c5e111d6270c473494d938625322abc55b0aad15562ad85e10aa915662f085589293253c4e1894891c331e44708c669247267c4914921929e248230cc61918dd348e63b8c791a4631c21c0c38118cd20ce63a883318d531fe2d68c7f18dd320663a8d2718f1266e4cf899a91d31784640435d86ba17844e188e898fb316c63e8c6e933b270c4ce49f393e631e2694cc7918ce31bc6948c7084d709bc135449f933e09bc277849e84d309bc14a826884cf0a5413782669a3731dc63c8d1b18cd34766338c771a3a31e2149c29318bd0d161a28c6686930d341a44d4d9b0231921bcc37918cd0d061a08c648677319419d8c6686870d0c6334347868e319a19fc33f18c90d2e1ae834a9383270463b4315862a318a1b8c37118cd0dbe1b78c66862f0c5c631430f861e318a17fcc6705fe318a182c30906090c1e1ae830686070c0c63344ed86ba0a544e184ec9297253c4a54203852a080a0ffc205052a07fa100c2050401128e137899f069a128a68ccc791a32319a22ac94f040a13bc22a4457929e0c241028456890731dc2418c6488f7319423d8c688673319c19c8c6488ff31dc23f8c68932f265c63c426584ca3182269cc6909a631e226ecc7909ba319a275c4ef13860a54275437586ea319a1bec37d18cd0dee1bd8c668993319c2648c68899f31a42678c6685830b0463042bd857a3182161c2c318c1) (ReplayFast.packedGroup 6 0x270a1f0c83f11e6340c1f0883f0c8e34d4319863f19fa0efc0c3849707ae0c7417f88550e6e040450186c90efa1ef45e28c4315ba09fc5e18c4f189a2f3c5ad8b59170e215c1e383bf04761bc43308673138225d443b8d1f040605ac6d484a509ee276c20989c39252249c080891b11321fb474a8bd70492370248dc5c90b8e141c6ca43e1907e34d467e86470d9218cc3be8a0311f60f8448d89491a06270c378823a9387280c4a48d0310a92526215876d19f2259242ac23b0d42347a3b2c3bf144223543a981870c7e18cc3238d1d131a139c65d83db13821c3424b87b10cb21d92371c3a5073a33f41d183bf124a1b8c510875319f6206c0c386330c8e252c4c686c914361a94355869f1b4e1dfc3e28bcb179a30ac4b1842b1a060f6411b46e399fa0efc40d89488daf1b5c371865e90a7376c4f447bb90aa1fbc42947af874e123a2f0cc6f0f5e319a162c9c30bc21eec1628c6093d327a463c42c998d631741648c6096eb317466e8c70963731bc63b8cd718f129e66378c77198e31c2475c9c319510e1e2f088eb18ce270c1c349ed98ea304c634494f91d6270c2f08bd885fb31746318c6705fa3182466cc5f18ba2dd4631461798e631c458d8c768c2731b430b8c6e8b5b31cc6678c6a8ab7316c6368a7918d51266635849918c513be63485ad13d90e166348c650c2631d2184c3090ab6233204dcc7318ca026c63842538f76094a102cc6709de08144a7838518c1380e6398e0318cd384e62e8edd18e9351e63a8c611a8e31a24a3cc7318d2251c6384d1198d63b3c6314beb98d2318c63b8d1118c12c9662f8c69164a318215dcc7118be319462d82bb18e529a66378a6918d5233e6368c6f17d631ca137cc6f119e31ca0c3cc731c7e318a054c26f030e16b40544289830e16b41448c709c1b31bc2d68ebc8a5708140c3855b0a55376e63c8ddb18e5211e4238c788d1708143458c608f6f08143db8c60936f26dc63045e998ce31a42f48c6488a7114c63245df98c6319c2ef8c64955b31a45568c6496f3316c6318c7316f2319227ccc6309f2319219ecc6918f2318c19e8c648f9f31946348c610f9e318a700cc7318c63b0c63744a198e6318c63784a118e137fe6368c5b1dda31926fecc6518d23b9463c427398da31cc631827318c934ae6308c711a5631e2195cc7318ca0cac633491d98c2247462d40a398ca31a40518c609b2331a46308d9118c5027e635809f18b91ed66308c6d0f6a316a11acc5d046a31a26e9cc5d1ba6318a6f5cc6518d231e47738c5c9b3731c46308d9b18dd213e636884f18e120de475894f061220da292c3090ab6081429240af8612156c0c380ae852b061c14a85e11db51f666368c710fb231aa6dccc5d18c2316c7418c5e933f31d44cf8db918e1358e63a8c7118d2267c6b1494598f2267c634894518e137a66328c671d02318a5f8cc6d17e231ca6f3cc731ce231d2649cc7318c6324c6324845908a31ca6f2cc6f18f2319c6f58c60990f31bc6438c6c9ab731b46ad8c7289d3316c2748c629aef316c6bb8c5c86ef0ddc62e41b798d631bc0db8c6c886331842188c5e8c4b316c631862518c102f63dd84ef0179344e2ad8d12853731bc639829b18d90dce6328c6306e6316a6e5cc7318ce31bc6e58c6c9b4f31e46d38c60928331744a08c5a990b08146424ce598de316c6728c66932731746338c6318b6264c63041b998b6319c0dc8c60995b318c6338c65195a31821f2cc6d07ca31da377cc5b0dde3182548cc73152231d2665cc7918de332c6394ddf98ba0a546ef4ad198e62b4463a4d6b98d635ac6394d7f98c231746bf8c689bc331cc63c8e3318ed37766398c6518ce390463144cd98d2133463c4dbf98be39346344dbb98f2267c6df8c709b4b36946304cd398f2334c6334db59c1a31726cfce3118e536664cf8e6d18e9365e7328c5e9acb316c1028d6518c134fe6338d3f18b5360e62d8d8318c1364e6398c671c8631e224ac49518e535d662e8d7518b5361e63c8e2718e5237e46f8c6e91a331cc4688c669b03366463748d998de236463c48db98ce236c63c4cb5996a31ca464cc6f119231ca463cc79118e31ca4cac99518f1263663b898d18f10a1e1438c5e85230a4462f4943928631e249dcc79127631d212ecc5f04ba318212fcc5f04be31824b3c96718e9244e63a891318ed26e64dc8c76856f0adc63042b9857231821bfc37f18cd24fe63a893f18f107de0fb8c60922b31d448a8c769237246c63b448998d2122462f4999933e270c4cc426d852a09b20e4c1c918b9070662e81c118bd071662e81c518bd070e62f81c318b9072e0e58c5c838f071c62e41f583ea3172647cc5d18c2253c64741eb98ba07ac6304225844a31720f6cc5d03da318221ccc6308723172308c61118dd183e3078c6e8bff17fc637454b98d6152c637493d927a31d24c7cc79131e31da472cc6f18ce239463c49e798f2279c633499198f2264463b44e598f2139463044e398f2138c633443598d210d462e444b98ba31a42258c62887731d421d8c62887b31d421e8c5c888f31d42238c62888331742208c68888b31742228c62889331d42248c5c88a331d4631845118b908ae1158c5c888731d42218c68886f31d421b8c68844f089c62e422f845e3172227cc7518ba113c6344d019a0231b24b5c96b18e9))))) (q (q (q (ReplayFast.packedGroup 6 0x16142c18d7a9ecb06840cf810f09d13d8e20c8f6183aa08827afc8f913653d767ab80a29eb71f0c3e3877f0d9218aa7accf471eaf11ec11a4f5591fe146a7a9c13716053d463b987791a29293e110810b044607540e98007149e294c6188c351556305449c895f120223fc0df44f9810213e27a7ccb9191617a27a6c5c70b92160c2c285070a1235ea7a5c38501453d261c28f478a023d162678aac9e8708fc1e78b089e8313542804f3f87863cf61df84a29e7732c45504f399696131279bc6ab12e53cd602d83049e673ad478f444388861332798c5d7052600d4296413383460684067813300120612797c05103093cb63ca87e09e571f943f186e70e8e3ca63cd865e9e4f3c8c36f8f258e8e1e443f04f238fca1f8c37387470f2e197a790cf1f09a636fa78fc501086e36fa78ec66d004206fa380c7070e020ab2596cb2d07793c6e5318b8288e732ec425847313353c660d481ab121d3bf677e85fc9e2f00940994b87978a2f246218c01170e2ddc2b685350a66246a78ac1690aad33666188cd89a43019c69049f1986227c2789c57f0e413c462ca8e478cae391c5be4f0f9b66073c11c80271b653c360b9861a9e171bb43f24f098f22197a780c4cb1e013c1e6a38f0588fe3c0e24583c49e0313441e24efb8f02130c0a282b09de71fcc428434b88d20d2a405c80b0a593bbe4c385ac962f300458b4eed8b3221ea775c80705d53ba658d81869dcf1cd439c812a9dcb16bc2b34ee189923b82771c3af0f5d3b8626783c49dbf0e8c59e4edd85fe3b6e19581869da7135c581446f9d962c0c2378348852b0a5439b87351da60e8c2484ed3852a3b1e39b8b598e6a2cf24dac87708ee0d2a398c71f04d9044e0898125001d0a5639187310e721ca43998ec71d9e123c2418d79075e0e5c1e283e31cba061c65a8d4d06560a546c98381026e25d44da8a09094a26dc41f87810c6e33f43648cc3179e2f0c5ad8c4f16b22bc462684f70562276c20f82411da324a43cf4c67859a319c05548d380a2234a14ace5d196a35341958d93070221ec50484a5136e0fdc20085990b420a540c0800919fa33ec3648cc3179e2d6c5ac84f708563b22767c3a707460e3451d847f091620fc65c83c51cba133c76789c119fa061c41e88f312422c0c1c0868101b221e42ee812d005e009418e4ecf878a39740c38ecd996a21dc1c04ec98472347c33c81ce9d8f0ea4761c39f091d1cc639883a9119f0e7c24647319d621c8c46783a3072e04ac7618b3d1b2e120424987270e6228541f18e5d1bba3b2c6c9835b070204dc17282e7094a26dc3c08cfd030e33ec51586c91b961f145e78bc916b630045ac8af1172e13dc535842b1d8e15fc2fb85330a6e3aae75581e69d8f177443d852d0cb62662761c7231d85233e3918ec3119d3b1604181909d873ac447888f31a0220fc1c6812a919f233c760c38d0919233e75888cf1972132418a81871d7f0d141c048cf919e3af672e8dbe9d6f0acc0e88da6919f3ac43918eb507022c0c06c81871a9a21e446781770a02003c47b8eb6919f20f40c38ebd063a014414a88ce9d7b3af41eb82ec95532d6c55481909d7b0024093803703020a6a75bc1270bb53ad62678dbe9d630ebc757c3a709193aa61de89891652306461b4ea3828e17ea74fc825060934c64588d30993b0ef464e89109d370bbc0324e99912a3a4e3fe89b29d1b15347404a91944e2a42744c95f1d0727244d64e819ae2187273bc979135d39c63d6861a9ca330647284e6d8d9a1b2c6a94b1398862c4a735ca3319a9399635485589cab1e545ba4e4d8d4e325a724c6c919f5390e093800e9c83166430a4bff97fe1f1271fc7ad109538d648889609c67249447d89609c631d54717cd0119a91d7e25283808e9b1d7c3a6865e9c4f129425a84b702d62c0a63fc65d0d3631fa712c5990c31387e0868119001d0c0646083009c370f4c1eb831c9b831e9c1354da7888a362e0e18d1e99f310ac50d8dd498b727d45198a3908561b2462d4cdd8236343266bcc8b063a2064274816106763b2a1a3c3471af1331e41d8cc6999f353424c4cc787220ea47018d3519a932a666a8c799076380a63bcd4d0b5931d62a6861c98e7046c686810f001e023c0d04c718c8e28e466a4c6f9406249c4ef4c6d9aee06825f3cc0117ce205a48dc5c90a0a246a635c87f11de218c2e34c6995c22e2e6008b8a984b30946138c5298cf1c641354c659b1606421a3c3d3068d318e4c6818698bf249c4eb476581ca066a371c16b1b510f862558c5e868f0e741d283a307161b8c3b283e111e20d1a62fc4b1096e3a6a593cc35164e0ef21a3c38b07460e941ce8cfd0dc61d941f08a3914060f1c1df834718be04dc0b7816b1a1a1df425b82e9063a26d424b8cfb030e0dc443d86c90afe1f145e78bc916b630045ac8af1172e13dc68582b30bee10ac20982410a6614dc630c1e71d320ef262fc38b07460e941ce86e30eca0f8447b838b07460e941ce83470341317630c861b0d46344a62dc7371ba9304e11e80aa868f13a40b08187062e0d1a5ecccb305050f861ec83e090ab34340cd43e199fa280c1f0842b10a9270e18b84e9032e0d1e1a38eca90ab20fc3238cfd0c661df43b68bcb179a30ac5e28c43170e2b7469a86c90c7e0f1c1df818712c6215c495849702021cdc13f82830356) (q (ReplayFast.packedGroup 6 0x2dae5fb8b6a96432fdc5904af797ee2bda586cbf716192bfe5fb8afe977b30645ea4b3398322cca1decc1907792eee60c8e589773306460b4bb79832302a5b0cc1916c12bd660c8af4975730d45d54b31986a2cc2003cc35000d2ed661a8c32975330d46044b5f986a2d7a5adcc3117510f465ad83d0819b2d6c066404f96b6013a011cb5b00452b965ad8ae48e172f343854b39979a2ce25c6cbcd17192e665e68b9895c72f34571486d980221b2543cc01150d29ee6008a7a94a730045294bb3984e2eca5d6cc2717592d166138b44951f309c5474a89984e2a2253bcc2714ed20066218800974f310c5d34671988619c2546cc43151929fe6218a7e94cf310c5334bb1989e2ec25a4cc4f16912cee6278b3a9653313c5944a7d989e29f2539cc4f14e521b65f6886c902f2fa440b4bb397ca205a5d8cbe3102d20065ee8800975f2f844004bad97be20023f6cbdb0fd92eae5e987ec97532f443f6470b977a1c2a5d3cbb90e152e865dd870a973f2efc3854b49976e1c2a34ccbb50d312d165d9869896772ec434c4671975219c259ccbad0ce12cde5d58670966b2ebc3384657974e195a599cba10cad2cc65cf865688cb2d242324b29968a11921facb3b07e92a3e59c83f487a32cdc1e84a8d96620f42545cb3507a12a2659983d0877b2ca41de40cd951e0332543ca8d01992a0654580cc94ff2a240664a7d950e0332027ca81009d29ee53f804e94ef29f40274a7394ee013a536ca7b009d008e539802294cf299c0114a5394da008a003ca53000d40864a0810f1aee3de2626c8951899267e32e899e9ac719746b14cf98d9a33e24a4ca1b12913b3e1cf8ece928b0efc4a24dbb8cba36ea69dca1b1a75337e66f8646851327d41444db9850e36e2685cd0b02d5407e7818fe09f0f03147c34f7d9efa3de280eca371e0d406e07c87649b071e046c1455b8ba2156a80cc633199534fe25a8d3e9aeb10ac6ba4c8d942e32327e8ca3d1fa13c963148f249fd328947f44fe3944a3f8a80bc8dd1e653c864718f20a02b18ac72742fd9a8a0bf26f2c17d1bc9404e31b8cd49a1f28a46874cc78756331a691ca231a4537fe31f8dfea02328843a944ef877e13ba807c10d086132ae00f8caa990b1aac642500d89aa36a2805c6190c361ea42ab5009928204446bb500793d6212c802c7171335400e6df843509a21402800c52d0cea08e27ffccb71231390e0bb800e8ebb0454721474b8eba1d2c32f4ffd83820a4a5d2c8f912c9296e5fb8bc114b62e94003853b0cad3fee0f682cc9ff313540be8b0282e705cc0074ff78b3618627fac70d0cbd3f467e88a790e8a2dd27f9cb7d0b253fc628f865e9e4b3c8c7928ca294ab042c52a82209fdf2c0c06c83489fdb075c3bd82b2973b042c1118657173a30c45558feb9e3a15ba7f4cfe11fcf122c2664fe583be0aca7f1c48b08fe133465c85009fc314047efc47f04693f760e882b29fb71b347c74eb59d6a3f662198dbe9faf15fc2e34eb99316001c75c8c369fab08fc7da4fbb886a3eea7e9ce9512c53f463f287e10f222dd2732c6af0d921f8a578c57d1cca08ca56ec57d046607142974acd9f921f04120823f178a2f3c6218b5b15ba2bc456682830566081c7da4fcf994615f27e6c7e50fc23f2e3c98ca29d2f27dc74a8e97184a258a7e4c27f0562399c56d4c4d8a0e02cc29385c89657130c4fb87c116562f0c49388bd189e31327e3c50107a6128c1e184569f8b069c1414fc38b923f0677a856e9f7f28343bf876c9f7b36fc2198fbb89a614027dcc7e30dce1d1c3cc865e9f6f19e40e64f3d8a02119c79e84ec9f6b088411181d503a606a40d38cbc9f67119c2764ab38b8e2acc2e44fb18a0a15ba7d7c9f7135e26cc4bc8977165e258c6168b5b159a042c1108fad83aa24627c9c8d71f253eae3e089271a5d24664fb89189f1323fc5844f7f9256258a798cd1f07b2073a013c757004d313662689de9a87175c08e81111a1a31b22ebc1a3033e05846bb402780a2350c0c2800f004e00ac14985d70e3a3e226a1c0db01ae175c7988683052531063f087e50d361bdc5ebc65b0f712f2e0b78f7e965727dc36687810e721f045e28bcb18862f346208c2b136626bc47e88ff12f225dc74a87ed17ae2fdc5958d430832258a23bc4d71f1627ac58180d908ee0d22563c2ad158e309c5754fa98476347c70d86a105fe080a7d3ceb508fa08d2781c4cf09923c0a7d2c7e10fca1e4c5ba4abb98322aea7d1cb03070203640c04fa188d20d227cfcf231e4a2dd27cec6c90f8d3e6e0ba800e9f33196c3784f97924e258a664c7ed0a8a33245e94eb59d6a14027cac4a50a013e4e30c8ecb1b52153426783049f23283439a87c69f1f28046614f8d826e14c430c4f8b89ae0e025b1cbf716c53e2614985d708fa166c1364f7f8c322c0c765859b1efd3e1e0a3813f1e3616527c2c6a30aad3e0e4a989da9f0311f41364f7f89920d22794c7951e513de60d08f7903453df60478d2d0dde003c087819e9ef718947b28f7982361bba7b4cf751aee06847b481a29eef046c0074f75821e058c0cf4f73974a195a7b8c90113653dbe1fb8457078213b25cbc10b0446074c68b4b7780ce025c6bb80a50f86043c3648bc9033e300409b8d0d02c62e5c5bb88c1170e3db62fd85b30add3dae0878f69823605a40074f678b8e) (ReplayFast.packedGroup 6 0x166c65e903102de00dc8454cbd8c7e421c24ad0710c7e125465e8a2d1b0f1e843f04cbd8c7e41c484d8111197a361c24a81210e7241fa6c3ca2119aa376c4638805100617544e0898f0b5532f684d811d092a1bbc81e863f1ae21eb430e80570f691256834909b024240f408880e50c7e2a4465e84951b0e28b439c8a20997b426c0909069207a044408e80e50c7e2a446b88cd5145a288439c8cbd0b32422284dc63f20e2176c76b819f01b637340d14bff94361dfc3648bfea1130e740c3508196da3072838c63f20e242248408123033e1bbc0af802b0f694246172835a805700ac01485d921220d6a84cc1e915822d9a844c63f20e2422409190978b5a068c0478d2d0aee003c849c5a10bb142268449071024618fc8498ddb118e201440385d906b603848315093a0e2048c31f909303454256299908ea12741c431f8cd5145a2a4436489f520d21c8c844877f0f822f1c4f78bc917ea2f3c69c8a2100ce2de4668856d085214cc4b189651202423c27b509190f2418a847c4a9095e209c60f8938a11341c4091863f211242360b1903102de068c6e680290536422e1a5835aa11341c431f90878246067a842c16d1ce141c683490710e4618fc83f8a2d210a335283fd06920fe42161c588d4a0ff18fc8348a91073a41fc088908389d21ed283fc38b02d641fc18b819ca10318fc6b8816d1ce2173c0cf507f833a2c0c681907d894a33e283dc38b02dd41e643089aea0ef18fc1ce9076a0e318fc834839d20e241de1c59072a0eb23f41f550738346067c0b084e8a0e31c8c834863f15220394090811d022240f42e78cbd20df0e7467d506d99aa231c2d64cbd892a35c48188cd50c3618644f1806307162c0a24ac03b1b0e27d45168a210efe1b243e08bc5179e2f246588b131a722fd413f8283047e09041ce808d197a0e2c46a816705fe2c0c765849508de129418f83c7088a215c27b831d08260b446af83531c22225c00a8cd1199932f667c81a7035212bc65e50698c7e28bc66a88d51bb6231c0c3880520d20e246ff4441846611040e750698c7e28bc66a8ddb100a231c6b888e920d2048a474c5d90e1e23a40cf506b8daa1f8a834ca2f0c7e3354463818720cf0e2446a506596c6357a831c70f0b5541865188fbc8f271e643c9865e9f4b28c47d247b98cb2196c33a87b90fb9317e5c08b0e94ff331422d8ca112f2317a22dca631706164a198cb1114c608fc53f82b108b60cc282fc2ed063941765de85431775416e7a3905988662ab282bc4d711c236a282ac4d711c22c0a829c0831d3941463f287e10e2a1b7a827c05b00b2102a423c5ab0fea1c6c38a88469b9b01446e6482586fe36a441288e6a09b22b44538ca0a09739747825049a07200bc18e5047984a275a768c96512b6106476850458c4214842ea504385fe112c0489041900e0c72096c009001a04b281fc009001a04b43138169011a068281ec11d0222003a81dc17b05fe2c0a46fc8df11b21fd281cc31d100e122c17642d3977e307449b4023834e0b4c01150378f822f3c692903585620acc11f824103aa32f2819c42d0442088c4b2896303a6069c3fe89270a8e30645af8b68a06305a40b1800ea05f33145318ca112fe195a475c9c108da23aa462c8c5177a2fca816ca050f021f0a60cc66b0a39181e31185db0b36340460c8d110c0e30c2815c62117da1852814c621204e0f940db865ea04f1d6c60b502596b614f44f8502391c60cf27c0cf8105253fc646e86df18653f3e3c885971b6130ce3f28c330fc51bce33987670cba1bca7b9cda30a722d6a72cc19f034618340b481630bb23736015800e9b73067c0d1816902c6358e696800e9ab31b2c6e688ee9913067c0d1816309d11c8621686cf15ce3562304c7970c121e4432f86750ba9181630285490baa00c4290851f0e42197a62dc2430f0e25e413d8ae5173d20ce47c8a57177e30b4596842503520f42390c8230a9a1fd4007886f01a21c82356c8711065182e30586ad0c0e18542a4884f0bb617540678031001d181e35685970c0e328c644857c8d5b017402c86ac8c171e5c3058791109e197c627c51f0ba91ab630a85970b32328c2be88050a3e1fd4356865e88cb12f423245cd989e15342a58549109e316c06a85970b3217340078ca30cbe1fd401688030d0d316e427861b0baa1e447f84c4f8c3a18643c885cd1f9d1196120897b08c920d642088350fe9310e35d8c359252258a619c797109d30c660c861d0c3615342a4859b001e213c613c5231dad30663cb8791109e197c60bc51f1dad302e3b386730af9302608b8129001d202e01b880a980319d476b4bf78012016402d8da7063a1b9640382ec8db31b9436c865e8d5b206c3564bed8b3212625f4c51f0dca15f2181cb0306062ab25f2c5d90bb6186c28f8be38e1a1d9a5e5c16900aa015c7128bca97c30e142804bdf91c62f76425893f15592f6e0bd8b0300c618725eac4871bd12f4e2ed8bd18c361864351874a96ef28045bb4bcd98b628ea4cfc3bf133d2f061df8d6292931b344a4494594622512144ca0b05112d361458db896872d345a14b23969a2c8a54ecb4d15392ad65a68ab495f72d3457d4b11969a2c42560cb4d15812efe5e08f7297032f045c04b6d97822db25b2cbc116c92a5e5e08a96950b2f045424abf97822afa5bfcbf716fd))) (q (q (ReplayFast.packedGroup 6 0x41c0d590399a7a202281bc63f06a2009c2eb86cf08560d2c52c878f1206280c25b84f7169e2d4c7338dab1b8627bc55d90ab1c623a5c4428897206e2e9615882b3048609040ea8ba4a06f1e3c50184b7026e054c0a6819d1c223314033909b1176328274bc78f140612dc21586cf09ee2d445a78b531b3a399c6e18abb1ab642dc32b90ad1cb30534619c23f05612966013863f02de067a481c63f0eae41cc6a181a3033e14946e68ed6804f009c4818a890245240e1a889030c7e009c51f9069206e067a481d0a90c7e0d44013838b147e33547178de70e9e21cc43889028c13079c49b83739582307a196c7910dbd009e1a8834b0c7e0cb45228cd5114220642e7835d10ae1fc4428802701ca048408e8111024640f427481a100b6182422586cf06e5182679e903886e7055c3c784c318821c8c3aa884f13ee3cf43448fc9081a090c11f824106e6075447c8cf312ca225c6118e97196229c21b9c2b315d6370c4f790ab1efe2962013c63f065a0d445228cd510320d2c2e7835d0fe221440d1819f1c620dcc013831b1e79173e6198e59023a40f481881a100ae173c3cb884f0c11173e3f085cf1b610cb6854832d06a20d2c31f838b20f6068c0cf8d770136036c06c89039206176283dca030856055c3c784c309ee2d3c7338df720f5240e405835a865b18fc48186cf0659240e857811d207a40c485a432d8696130c1a8863f065a0e2c09190af120638c42158a0309ee2d4c6e18e8513de42ac4b28963188623fc47e892719fe22dc6508b6516da147463d50b78e5e39da196c351069618fc481838b024642bc2158e310f0e1e3450184c309ee2d3c5a989ef12ca258c49589c9165e23e4120832d16511c6e40288030e3542d604581a0a167221444b8fd303561cfc1414e31947238c2858c965165e258a857c1a3033e025c81850ad885642ac531807114a942ae0d3807d0445356e47f873f1365240e1a8863f02421d5c0d1819f00a2321a1a8c63f1ab6240c1a8909d9482267684e8cd486a3356c31f8351022240f4481816718da1b2c4ce803b024203941a5878114021db45e28bcf17922f1c658819317ea27bc55d905f1476335441f8e03085a021c3fb822312ca15bc85281a70356244428e8b65181d417e39c827f0506090c5e5c23f1a2d2aee0eb853312522d12481c99d06a240f401d812102460d2c4818a89871233f2481c8c102ae130c3c08a010d921f145e78bc917862f1c6928d4b1b560ac415985fd0bf6277c4ee8243048208fc34b853510ce24ac22d859316fa2aec5de8b33077a079c16b81ab12061094544499d9ab60d4481e803b0242048c088811d01ca18fc818907f18da1b2446488d717960682464c34b0c7e41fc5958a3b19aa23241c481868e3727042ea871b08da2672595c4c314021e0439c8b2b0f82221444b8bc5178632c46d5828304fe069c0d5823f14c6232c45e87ec9ab70d4481e8123022204741a587810c7e12dc5048d5b2156428436487c5179e34e427b8347073a103427482ff107a417a855c35121530e2c0914dff830e20f42cc86190c3617542a88dfe9ab70d446ad8122a14f277484d89771999429621290a38352088a84dc9df13ba232c495897b0356426c6af50a19cd6427665a8de686a318fc1a8819ea137109411150778722340a6ffc52d0cb61eca1a8c34b0c7e04dc1a89077213640dc50086c9213a058468681a31b9a00ac6ff509d8f0242343e2509ba0ee0d4409b834b0f0218fc25b8a0921362f3c8468d3902c2343484e84f7214233f421385d6a143103451589bd1af2120c76b83c50852373401b909f9cba0c7284eccd51c060de4403835aa13718fc1a58a090f861f1439186cb0bb6036c65e508d979e2f245e18d251a9641ee6d5907aa0ef0d4431f908c8c1b0e4467e43518c7e183483b8351206d4226402852ca06f29047178cd51072379c70188710bb219ec2968e158012002c0c24351a0ee183409b834b0f0218fc50086c90f8a2f3c5e48bc31a4a352c6d5907b06a228ec7178cd5196a380c40288e886a31e0409b8a010d921f145e78d251792352c5e18dab20f634340088161197a2f1c4f78bc51b3a38541a84a599f6a087c0388a589c2b058409b81a320e6373421685d912c615fc4e985fa86a3064c69286c914021e0415882b31fda074c0ea8e150e72090c120903706a2246270ac1a31c2a41ca83dc8c1098617f42fd89dd056214d429b857f01921c1c43385d90bb6164c22d867b16fa00445de87f70a59356e6ad9071873a33f26adc63f069628ac1c5839d107d183631f907b1ab628ec66a860d04de20142ec4d5b8c7e41ec83f8163197a40c4008816f02d204dc1a58d5b20e141fe5209069a0d23352838c4c30f0227ec36487c1179e349415982b1178e27bc0c98fed03aa41c40d18c891c2b019c2168e15044541c6261878113f61f045e78d25056607540e98fed05622cac1208243206e0d4647c842503520f441a88acc9ab718fc3918d5b034541be7359069907209ba2b5c04b0ad532f66bb81a298eb35c43d68c7486970d2c834909b17ff41bc0914ab586b60f5c1754495956a307a1a5d0710c7e12546ff81230bb62ffc0cf86ef02d6057c01b835b10f20d2a5ffc63f152241c424a81231c5e28b48348dff0a0632f45ff8067034532f631f9071092a048c2ed8dff130e) (ReplayFast.packedGroup 6 0x49e01386c906321bcc7c78bc917ea2f3c76a838d073e20fc0c388f10b42039409381910ada04dc0a38bd18a623892093c5a101ca009c1cf83190d921bcc50087811f1e2f146588d9d179e2f246a58295030e215c1c6883f11e220f451d8d2500ce0634041806d00f22f4473b844b024e1d7417f8bf7063a2c0c17684a51d6d2f4618c8027073e020c225807900da019c2d080e5071a20fc36486f314023e3c5e28cb11b3a0a544788187147616645e8812d18ba09fc14180cf047e003c017831d06e23bb44ba89ad12023e225e8c1870b32009c041844b00ce049c3ae8bf717a237fa2d0c027073e0c6436486f314023e3c5e28d9d179e3b545e48295030e215c1c6883f11e228ec5fa8cc30b4206442b7856d069e140c4d98a8f053623f447f8cd11d3714cc6a445a1804e0c6436486f3073e28043c08f8f178a32c46ce8bcf1792352c14a8187071a20fc4788cc310ae20f451d8bf51a4a019c041806d00f2063c22580350b4239de13f8d3d047e3844662845b1d4617dc45d8533194220244dec8971ab51686225837703a229ac2528dbf1cba07c47d143779a3e362c0e081c505da14b418e85d905fe168400740358b32261c14d85030cf615942968531006a18541bb89bc9c6313ec6494cc3826e051c2cc89870c36186435189bd8e1a1eca474cabd12c62594495892912022cbc6af81e7049e0aba379c027145e335446a8ddb072620f218cc02707521bcc50d86c919862f3c4748397030e0a541d18d39178a32c425b84f719f2103418c80e50256045c60482831ba60bfc0d2832b00b2347a18cc027072e0ea40c38d4d107a398c649835b08ce26f4172831909d63b5c200900091d3009c3798a2b1cc51bce013839707460ea40c3863f1a9a302417f832b1b26234c70d463f830e324c6a68d190b9f0b8c1ad434b8ef62efa015c6931271009e31f8027005607fe3da808f1a5a40f4377819e8057009c31f86f3005628fc0ff884f0da61e6c3f141ff8fca1f843ca86de80571bcc015863f004e1ed463881ff148a0d2c0b584d5033e1404088903d07a613a402a845716060dfc1e18cb506910d2e31f80270de61ed4474811109d207fc522834b19aa173c48ec81910a21fc41ae48e98de607fc522863f004e31c401587b5123a067c718862502da373473b8fc705861f8466a85d910e223a273bc7571dad00ae31f80270f6a048c48e819f0dde05b46e6802b1dad1bce31f8e770de6427431f80270de605ac74d90869e7b1df43e24e9b873a3a6a72bc1ab122e09f207dc0fb1f891bce73b80270de6395c5208f4a9caf0e4474d4d47877e127a379ce770c7e009c63886cb06960e2c83f8a410efa230466a87b51a8e379c67b8dbf1e0a21c439c89fb0f8a395c5e28bc91786039481e88d319622fd46d5827f00a615bc11e85030156175425284cb0de6277c4f689251b313a6e67e8e77804e18fc0ff87b51cee05ac26a819f0222048c81e805500a62c0c1bf80ab196a3a5e23a83489cef18fc013834b1402395c091863f004e1ed41a58a011cae04441c484e89caf1ed463886cb0c4a067c292813702da37343be88c10bb23b5c2bf87230bf6395c3de41ff83fe048c1ce8027022218fc8414dcb996a061a638d0090f692ffe0d58733050507fe31f802703fe2ee60b5819e974b418c2ec41ff8c7e009c1c88624804f009c0ff8d72951f1c9c73b4a5992f6276a1a8c257126e2ee456941ff804e0d2c31f81ff06a229148098a9519f616b441d886f10e22964090811d024640f404781a100ba01643408a8f0dd62fa422046818eaa1a02547cf3d1ede3f1a1a8c02717fe0d42464c8bb18dd0d4631f802706a22caa0ffc027069618fc3c08a0111922a546388a3b174a0394090811d022240f439c8d0d0076023c63686cd0f822f145e38cb1050609fc82f81a70352090411f868903ae24a46628b2d168a0f8c20c84c1151e14c40ff8e9a98f325ec4ee4c71804e2ffc5d24c419312276a5d2c63f004e2324595c1a3033e2aee6968d0c952b31e480948c9804e0d2c31f8a9501ca048408e8111024640f40478351119231b402e805917d2110435786d9157628ec3a490130b5a15d443885d4957728043c0873915761f02220c44104712aee39c8bc519620a0c0d28d1f12430e2422548c986a218fc0138a95207a00ec090812301ca0d2c2618a010f021b344648b2b02ae28ec8098cfb0b5a20ec216886f10e21a043918acc8d0327042ea868107b6248254ac02714b318fc84b4903958230f21a8c027020f0e4467d40278c7e0d440138107064f28fc4ce4107804e0d441a5863f020e29146e5883f19aa350c3c7842d010e228465a8e030d9e31043fb88050e461d543ab88e913ee03940918ae71f8e12944658c5118b232c40c9827f1a7a42ac11f8a54820f009c1a8834b0c7e041c0728121023a048c81e8d0d216a0c9c4818a390eaa31c465a871b1c05240e50184b7085613dc5a986cf13de2d446588e971a7a42ca193c1070242048c1a58a03096e18fc1a8903d004e047468690b5085613dc5a989ef16a232c45a786cf01ca235c6388d3d12c62594621892b11f22cbc120897b064e2ca2083c34b140612dc01383510c7e240c52c878f0bae10ac36790371c6213dc5a88b4f16a632c47338dc313de2aec8558ba5026e054c0a6819d1c222eec0338a950446)) (q (ReplayFast.packedGroup 6 0x30240138319022a04ac1c9817709aa045c46b8ff91b522f6c02f83390f4a400e13580aa9de71fc47794fa383d6003a3d4c7a50f52197a609ca3b17a33f842688f0491d3045433ac39f004d168651784d90a01049e2bf85d8822b00d418c8027022a3e2450086c9024e19d447482950f8e2f245fa8d4b01061684460808302921df42fd857f0bb2140c74e4675804e020c0728c090cea135441f88f116d119d601382950f8e2f3c5e48ed517ea064409b81491c02061c4788bd10ad9049e18c81151f12280401a86c9004e112c0938067090e0a5478087c7178a12345568cb103da347c11c81a50cf209f4378823d0d362e42093c03506323b1422581151f1228043648027024e23a424382950f8e2f145e48cb117ea3c042468aad08f607b433a8c011ba6347c11c86790b42073c00481829803036406d900906b519d605582cd047a1c6413e826b034a037406f8db306b617642ed867310150dde0c8827f026e304a093c44b14020394095811718123e8c7738dd303d62f145e78d1f047232c476a81a50cf2064413d86f1026e08f434d82c6822b0c64013838d1f12280414a80350d921f1c5e28cb1022a049c0338083031e112c1bb8283034a08ec68f86a10de219cc6004127822a009c18c8f8914020a5436487c7178636ac5e48bf5179e3b540c98bc51b3a32c41c6883f147600d426a867501ea09fc1418191024e069c09b90031b52061c2b788790a06176233ac027071a20fc51d8f8909aa36fc1f18e5d2016334433a813703220d3c4d989af11fa389648084f392f625dc27946759b7e39744788b02822b009c18c8f8914020a5436487c7178e27bc5e48d4b178a32c41c6883f147600d4072811500ce0634041806d00f2112c712827f0506069411d8d1f0d421bc433086730cea17542bf818710ae16643be85fb0bee22ec2af85331cfa091c73c890120270f244b24e7d998a2c246508901079a225c5d6411581ca009c18c8f8914020a5436487c7179e3b545e28cb1071a20fc51d803509aa064409b8115025a09fc141823d1cfa049a801c0c114021b2445088d71c061df466881430fee429c5dd8cc508ba2b4c6508259110a2a3a73ecf3f0d15049e060823d026e2f245fa8319004e0e3441f8a3b1f1200d426a86c9059602ac0f781ed200636a44188187068a15bc09383c500420f1c73e50038ede03045e18dab17922fd45e28d9d14021b2445088d71c0633440a18a4b0fee1be438687150baa140c2b38533200606cc6ad8cc5110a3282801cb3311962b4c22e8258822b00d418c8027071a13543ae811516d20bfc65a837f08fa0d221bbd003089613546df8e5d03da23c4581883d030e05c46e98376a017235c7fc47ef8fe21fbc1ae50098bb2176c33d880a9c4b112c3ae81eb0122347c11c8bf70cf2389434d86f0a00319e43784fa38d923e743e287390ede1df43ae81791c493e2651787529edf088c20c81e904393896225809103d6389468f4ec594762faa75bc7fd18310c6601383a9063139de5fa856c9c6314743d9cb6310110c6601380350f660c64604839705fe05dc76d4e25850a0b1a5b4c2ff02ee2c0a093c17d024d1ece3d9802711e2398a3d9c03506323354379863f192628ac1a389b68de70e5c01343198746009a093c5992076402a01ccd5f15ee0b7a01ac6c9004e0c643798a010f023e3c5e28bcf17922f0c5e38cb11daa2fd46d589ef052a049c01a8085072615bc2b68531007203940958c09032200ec09b814702722fc446b8a3b0c3218742bf85970f661a246ff850f0042143413d8c5b053a2cc44658b691022151a6ffc00713e22da45ae85470fce249c60c895a807300d401386c906321bcc7c78bc917ea02142b785030726352c3c085d90afe00e44508ea311ad00e60938035004e1b2418c86f31f1e2f245fa80850ade140c76b85d90e1e15b42988393052a335451d8039026e051c30e87b30cb21d9c2464cc3800e2bf201cc6c91f1e2f245fa80850ade140c2ec857f0ada2f1c4f78d4b179e3b546e787811402064400e803919a214dc2fd88b5173a108c20b848d01ce2eec6628b0b165a0ccc2324b9d99ea259452dcca116ca306201cc6c91f1e2f3c76a808503222f245fa856f0a061764387857f0ada14c46928bc51b3a373c3c0859b173a12343b380e70cb21984339867f0f6618740bd800f09fe0074281803900520d6c18f8aad08ca36cc1f181d1055a090c1388a5b0a76202448c8b630ff6147252dc9f1198a2d74596851d1202108c16a8a8a807308dc01c81d104060b4415982ad07c612f412182711986357c52d8b2c998724042118a8a973b2f245fa86c90ada15bc5e389ef179e064c5e28781140210b412981d719ea258c4b282232066249c48088ff04e22e741ef8ba6806b049c364802706321bcc7c78bcf1daa00d447480e518120bfc66188d71c06051c7629042998720fc0c38d4d09f60e02474ce31107d00d60938027052a1b2418c86f31f1e2f1c4f78bc31b562f3c76a8d25178a32c43c08a01028a130c77d82b3006a03940958c09032208fc01d808300f2384455e88e91142277c495892903cd23a65a08cd51476061c42b88e907d210bc1e48282806b1b2418c86f3004e05147c78bc917ea1e04500908d006a16860c3856f0a060a6a01ace010de6009c0338083089620f40c388f10069) (ReplayFast.packedGroup 6 0xf8c34b8243048239ca34bc2b1055a09f425c81e7165a1a5c48083c912bd19f601380ad052a0c6403c806d006a359c5068f9d178a2f3c5e48bc3196236746928d4b1b5619f4246885b155a09fc69e83e3047e09045dd8cc5186e39ce596888592023a2a42dc85b047e3bea33ec027141a3e745e28cb10632020c042844b00ce02b42468aad050607b41bbc1a51a3d0c66056848f004e00d46b38377028e1dfc05686c9141a1f1414a8bc5179e2f245e18bc71b3a34940c98ed517ea27bc0c88cd1110a0c641298e4b03a6075c739842d0ade088c67a8965003a09c43368c1916ba19f44f88da3005602fc4bc8b489ce70ecc58e848d01e2039c00343199ace33440138147063215b42b785330a6e007424680e7000e2eec7088ab9182a2fbc5a082ad048620246ad88ff0a16227c4d6897707d52d060f384171edd0c661d98b1d063203c4073907a910b009c01a8d6706ee051c3bf86c9141a1f145e78ed503222f0c6d58bc917ea352c69280ad0726221412981d31ce62d04078885b145e0cf25a0cb41021139ce0a380bf01763a8c1b282b0821339cc0844b41803a15ba4dec4a5099a23044ef4885804e00d46b38377028e1dfc3648a0d0f8a2f3c76a8191015a0e4c5e48bf519a22f1c4f78bc31b56352c6928bc51b3a32c414a848d01e2039c42d8aad07c635a47088a6318722d0460d8b67110a00ae4b1802b0ad922162178e7d07720f244d689b304fa1c24729485b828e1dfc4608efb0986090c75185fd13ba14dc4bb845a86ef02b424780ad006a359c3648027141a0a543e38bc9178e2fd44f7885b06ee039482f8885137a039c841842d0ada33d429b9048a1071354649507b9ad2001a82fc8f71eb939de4bd89ac86ef216c0138a0d0d920a543e38bc713de2f245fa8bcf1daa064c5e28cb1015a00d46b38191028604f41bb89bd1cee10b467a90ab2093375c3904e7789aa324c60488f316d126f6056848c86ef13542468aad03da0dda42dc027141a1b2414a87c7178e27bc5e48bf51a962f3c76a8193178a367405680351ace05240c889bd1cee123407880e71ad233445318e11157a216c110856d0a6607a47b7c3f312c5216e5b38e7d135a26cc42d87ed0ff63a7273bc14919a23d7451788c1091a2ab42fe85fb01e2039c1f185330a6e2464531885d0fda1fec2b749bd804e02b450686c9052a1f1c5e78ed5006a359c0a4819117922fd40c9877d0eee1dc45178f5d091a03c40738d6911d3298c7088657157a06ac7b7488581e21232056c027074602b22e8c92512c5168629a8564822b0f8c1e240ad806a359c36480270ba203d4056877f028e045404181911b122f2414a87be822b009c01a8d67015a051c2e880f5022a16840368079110a28ec80f48858efe1b2450687391d9e2f145e48bc7196236746a5828304fe34f411f88850bfa17dc431845a910b298c2af85350a6626f432b88851ab51c5611d8d1f0d42080a2d0c1470d9206446c48bc91f1e3b3c517901e815b009c1cf8027006a359c2e880f511d202b2181ce77179102b608a84d5004e00d40568085089623dc28040ad8ba2304c39c802701ea1b247678bc5196209fc11e8bc917ea2f3c76a811509aa0c0c01a8d6703220e7c1bb8137089607bc16585a114961c3438a80ac9d9f283464f40af920202ba056c0ad0bb939f647f88fd0a3a247a2e8c027073e1742734ca0d0921174601a8115063323dc75a4303804e0e8c07280351ace009c1818083022a0c642e88a3b1cd2051c0c88d8917923f6c46a84d70a023c141fc83fd1a3a11da734c027073e009c01a8d6701ca0c0c18c88e99d8a174604186c9141a1ce47ce8bc5179e2f246588d9d1daa2fd45ff827f01f606446688143027a298c2b685330cae1c244d689af11fa22143f64319822a009c1818083006a03946b3875d073e0c640a381911b122f247df8490863313545b488f51d690c0e013839f022a00d42e880e51ace1b24013844b06061dfc0a3831911d22f145e78bc9178e32c46ce8ed51a96064414a8ecf004e01e403680351ace051c3bf80e5141a34f4141827f047e061c42b845b0bee157c29a89bd998a32844de8e7c91d31efc7c7873911aa135c825904911a62c0a3d2cd2105650c6647b8fa68607112c08a803511ee3d0208ac38d004d02be2118964806b009c01a8319022a021447487a5206e0c0c05783931de612347348cd51c5e380c4028807200717641ad833b20c539a621686c9145e28ec3be87c5179e2f245e3819317ea27bc85582210ada310c67a89630e42012c4959098815f0c0c18c8027022a021447487a5206e00d43648f5d182628bc779848d0efa1f145e48bf50ade140c2ec8ed70e1e1d9c83186730cfe02bc6da8aac860723a418c8115006a39a426a817d11ae3fe46d48303103e0cec19c8c5d060a165c2029003091940de506848ea0130e4c0134e69804e0e4c08a47a591d20c640138115010a00d436480e50256045c0948c0900760e4c3d28441085a402466a88d51c0628043be87f70f8a2f3c5e481931daa2fd411190ab032215bc336813d1cd140ce26a80a3155a0d5c1fc837ea01310b404286c913ea28bc51d877d0f8a2f3c5e48bc703263b545fa89ef2156064467a8721027a375a220c17709aa3d740f580ab145e0b34162871904d6196434d845300aa11023d2c03511d2)))) (q (q (q (ReplayFast.packedGroup 6 0x9a1bac0350c763bba114c035147229142188757109e1d0c3e686f318620dd41148035147e31dc3678027010610c43ab884f0e861f343798c31148a10ac4fa81d10442370c5a984f7075212946494c77886200d43ab884f0e861f343798c31147229147208c771e5939063798035109e10c40fc81fb11e216b44178cfb1a9a0c1419582bd070130c660481f92125217e1758cfa8fa325dc42f89ae857300d43e6884f0c7623c47204229806a28e452284310c761bcc85987d1025608a461887dd0136071411982b905251f4601a86f30862009c3e88a451e130ea434b47d1806a1bcc2188a45147242cc784863b022e30240f590890fa21e54618809b0466072c34189b70baa16ac6a68cb5217542262188c0903d61bcc0bb8129006a291451c90b30c761f7484982c70dd6126c38e90890ba942ce3ab884f0e861f340f7909306eb3cb419d833904d60b1c1ba8b90a127045c6048177059a0b1c26d826a8de700d43798a449c83152472085ac9e5b0d6c1eb849f08d6119c5c842298eae2dd4114825f02e205dc007875d1ff908a63ab87d116ea097c163822903d61d741494f098c7605f446b86691b36186c2cb8b749ce33cb45ba4be99b2236fa4e8c96312ca274447f88fd21351c6e29b8e108863009c1d184308d0318ec0c3883d0d0119d601a863b19aa20643aa88511de61c6a218c027006a291431d8675071a20fa04fc977135d024e3ee8c310f3607140498be9046620740f585588127024c04f875d08611a0643788710d011bfe4bc86ff135d330e5dd8e0f077930c679487dc981725dc4ee460b99860be22e6c60b0b9a30c244fc7971e1118de37587e488831f643cd8795109e328c3f24035804e00d431b844120da13f4517457788d609b22bac17d1ce1110601a802721662a542208a3b09fb0ea467d4441806a35cc85c803521662a544fa8a2b18161df467d85ad10ae123439c87c3178a2f1c6ce89ef08821b342168cf520f6258c4bc8927177a26bc5f7889e8883009c85c8c0b0efa00d431b90b3152a27d451585ad1a9a123439c87c31792352c5e78d2511e23b3441d8cfb2126148c2ba857708820d6c24382ea888312340138ecd006a2a5408b8c09088213f485dcda900b60e02849d0bb013e045c84950bba17a302485d8d4d0baa21ec38886d9133215f403185e89f27117413f4c0b806a18dc8598a951456235c67d85ad105e35342cc8c0b1f2643062918f9b82f63e6a85fc6b5101113f625284fd0566074411c50bd8bb242ee2bf859d0bee1b64298857ca17300d4013839f19f542d656d8e67055911c616382cd08e209aa859c035004e42be1c98cfa9817166431b829b0baa04ac604854d0c321854469870d181542b60d3827b154e088a854c1931669428e26189dea13b333484d81e11abd426e66683df1abe24ac4ed50998ec6315a84bcccd194220241268cc4a11b3364843caab0379420e4d689cb12b541ee2d688571ae6258c5978d6a91d323fc404489791fa225c4d9467d966606cc5dd425591d2069c10e40358cfa009c01a8254a0bf26dc6f44f3588ce324a6b3c0f1198919f601a867d1ace29047a44ecd826e051c8064e4792f635426b3c035004e34861c98cfc92cf25e485b87f9135919f6013839f0cf9245648a89671a323472431c82d1bce289c46a884b12de24fc43b8ecd1e6a36a23afc421214519f601a8cfc8c7f26dc0b88da88633374c00781c10475042612d80e2815b391c2c94035804e0c641d481090cfa0c6450d8027015a00d46b386c910c618fc3bf81470f8a2f145e78cb11a7234943af8c93094a348414a818f05051d7e0138d670efe1f145e78d251a722f14658814701ca30241ab82ff052a23cc3af8f8f8506348627b82b3081a3482431c1090632286c01380351ace1b247c7877f028e1f1414a8bcf03263b540c880e710c610ac67c84a91f69218e056867d004e0c6401a8d671f1e051c50d86c90efe1f145e78ed50322039408480e701e22f246a58d251a72417c1a38483078a0f8c72e8ddd1b2612dc11884f70486090420f83bd1abe2df470885370bee17f44318592a0bf324c252846709ee0acc24f840d03a20b8c1ec8d1f20930d6c19d8dd29f1f19f405680350c7f18fc34b4f6f86b611a41b88e1b093d1a5e64989b70b9f0b8c6ee835a86df26dc1b785ce8c7f30241ab82ff02ee23cc76541098632009c1d480ad167a19f4056812b1b2e0f8c18c8a1b004e00d46b386c90212020c036807911ee324c31f869717e212943c08f8f179e2f245e18d391a4a352c6d584f714de08c420f8e7d0192092c2fb8b2d0a662afc0f34e7d800e331455c8b2d03ce25ec49489da821319f40568ddd004e0c6401a8d671cfa051c50d86c90efe1f145e78ed503222f245fa8d250cfa02b46cb8e5d0926364c11880bb0ada15bc29b801d021139f633e80ad0d2f04ac6cb8d45192519f6379831889cb137c27283c48633009c18c8085015a19f4247869701ca2ab42678c929ce70b8c18e4697815a009c18c80850cfa123403c806d0d921a5c39c8ecf178a0ecc6588b1d000e216e11f827e8d2f009c18c8083015a417c01a467d804e0c64041807900da02b401a8d670d920a540a4848f141a19f47ce8bc5179e2f245e18bc7196236746928d4b1b5627bc82f877f091a039c42d80071776331455c8c37155a) (ReplayFast.packedGroup 6 0x1f92876c9731006248a3d3c7a709ca0b2a7bbc10f1eed0ade0f582b7001e43ae08d819aa1d332c467382830b8614140de4fa382d606e4055810f02363e8a873c16d0595439668f82390cf21b6c32f432183da365a01ac3210069438e48989c0a1c314cc2fb47318966055c158426184c21c443868d8c84c30a4c13087310e32363286fcabf177e079c3ba82aea1bb1dec35887bea1b70abc155877b017232fa62fc7810efe35c20fcc7ab03f121ae435859518be0cda869c491167a0e8c86950d98272384286bce55058d43565108d1ca1a7125c59e8491051e043470f8d7703e2347c1ce8438a1a3343458150cf93d61a944a550cda1920e02865c35b2193353441a50c789aa123c23f8f05218e28941d383a1210305ac72e8b0306fe21cc1a48e9701a60b2c840819ea18f3c1424783a709aa05ac7a083f907f62c0c1bf80ab10e63a5a79eca051e7943160b8800ea1872b946024e0582fa0b323e4c66905950fc611087c907e2012470243d58f4e0f5231fc3c3078200340b883430c7e3a7c1bf50c197762a6a85ec6a9040142e642185e0a16701a403a8cc4a1270dfc74f900ca11308846e18aa2a1030e1c3004e9781ba3a5a835c6c7037d419615e8d1e9f1b06447c6856ca06702142b75009894a36a2721c1711c8535fe6df82911afd400e47f8bbe865b1f8419687e49fef03c47e24fcb8f1e17ea075c0eb10b53cd679587e11e5b1b747944b6b80b2003a2a3c54716d62ac2729cd9d196234f413f8283048208fc7178cc5136626b461d8e529ddf1e6c835437386e607a20b9c17902e53bb6397867b8f0e19ea75dc547210224e2720cba9122138be33783cf1cf136865418b2d0a1a2efa6b1c0211611351e0d38e1098f3258c492884a892b125478e4c7792ea3682630c4e5109530c673c824716112fc65068f9c97cb1af45df4bd391fe0faa5ccc8bf19992d7e4cd89f28d4b25bc35289ea956b06a468b8e111306357a54ac1a9034e209c59686570b1a33124cbc5310bf9261e0478d628d5b1ab42ec41ad83d23ab455c81ad000d21c65c08ca08b371764860859a90bf05ec00747d983a208ca33dc97904862e9a2cdcbe517a503862cd85d90a4219ec3a5865f17c62f94388861501b2152c07047d782ea3fda0fcc1f905991f364bd89790f3d12ee25d8c788f7314cc35c856c8973090425c82b08ceb19d43ec8799109d1e965af851c8da71b4c3f14721847e116a379c07919891a0647e89aa8ceb1f647e587e48ce327dc46589dd13be31bc39f897b12561fb414181b5104d18ee0a0813b1c2116763a4898f13810d361df834c8ac307e403245538dc2197a2a8c9970e2e0f1449f884a8a5b0acc0e990348a1f074475d44319e020f140f682c482ff033c0bf43d58f56197a1bac9ef12c50dbe4bb88b513b90cc635b8c34864723fc3618964857314d414dc927176109ce29989290bfa277c5cc8c56846f249c6504035806a2cb2114c8cb117a3282094c2c50d360b32070ceed0fe9018e47f8670806f2f145e78cb11a4a1e94141403586463312013c0350c7610c40318cd5006e235c65a8e03100a201c01390031c5d009e01a863b00c600dc41f8027075210c4604812b01ca00d431d806319aa00dc46a88d7107e2a5465a8de70cea27dc70187f7004e021445080e117e21e3c0c88a9f1546399c6fb8dab1b863a142fe85351eb21b3c2168e4b2156429c8528721097a4192070c177206500de01a863b0862018c66a8819025208a4717874f01c20d743f7887310e20d6c2ec803707ae14b442f40e1845210c401a863b00c633546ed88c7100a201c2ec835b01c2422a114c02700c600d431d8e63004e3484218812b004e08a4604803b022e03940948149006a18ec0318cd5114240247c4868119f6061c261878f13ee215c11b8d050d9e064477f8a9f154614d47338df71b56370c74290a7056217ec2b78243047e143c22d42379ba6112c2808aad06b20ffc18e42298862018c01383930f9d04a601a8063004e0e4c2504063886200d431d8027148a28b41148063025208dc3ab8ed70de62ad41d481871a9a0d6c3dc880a82531bcc01a8a45004e04a403184310752061c1398d4d053600dc1ad4273806a18ec0c3883d130e0a6c3a7852c846f1bcc11b8063045200d451c8a2d148a10c46498f351a8e13aa11bc035148a0ea4013412980c60ae41ba4063804e00d45228229145a12dc51c8a3f13ea10c431d80e5025604a4604803b18621bcc031814707520bfc0c3883d0656014402c82370856020c6c2423790ae051c3c784b713ea09cc03c836f07aa08dc27b8b51169e2d4c6588e671bee36ac4f78d3d0562232411f845b066217dc3f6856119e908de206841f082608dc0d2855115b62a0c13c45518826107c0a3878f096e399c6d58a6f056208fc73e43d596ea126c2ce852d0ba90dbe3a787d7046608e41ea81ce84e7051c3c784b703222a7c5518d891cce3a145aa8a6f056213dc3478241083e104c63040638de600d452284311812009c31d88d702f609cc03185990752061a031c17b11ae10c401a863b0c3217542a98063100a0cac3fa4273909e1f342a8861c84531bcc1148035148a10c431d802718ee0ea46498273136e0dbc70d4ab58862148c29085ad19f6353455a4c77804e00d452286f3086230240bb83a91db930c601a8a4509fa)) (q (ReplayFast.packedGroup 6 0x36ac6978a3b203e22f645e90a29a5f008c50080270e6a1ef46d5802314020a445e48bc717ea27bc69786331f56277c45e881102de0684033856d01493eae31984a5098605bc46b85d71b52034c6364d2f9b5637dc50088bb13be275c26084bd12f2256c47c853f16760a8c2fe42918046009c366829113ea28ec51787350f021f045e18bc713de34bc6d589271f56228485188d69f5718cc6d5892712b6258c48088ff085a10640c38cfb1f561f344eb89db117a12940b7903b1b5221e462e4fab83ae14e459d429185221dfc62f8e378c663352148c0230522009c39a8fab15a22fc45e48bf51a961b347f2880f102624b42b2856d010e01c47c48e370c653f960118291004e1cd47d58ad117e22f245fa8d4b178628343668351081a10b47c486330a6a40d46688565041a2cec71b88bf09ae140271bc5fd0bea053471b4fab941a009c39a86cd0f02249c3e08bc3178e27bc69789630c6610b47004d2f9b56249c3c08a0d0d9a22ec73f89d7098212f44bc8a570a7e446a148c291091d2b4669a906c8a872a0c13d43518d9a34bc3b6429180461b3401384911e0a1cdc1f182910c66380466a842d1ae2317c5008faa8523040439b86cd0efe1efc5e28bc319622ffc07d827f0506090412181a9104e2a0c32b81d30a8624b459d4023804e29048878d730efe44841488351004614d456886cb19ee0c0c3df4ad18efe448c80f8fe902ae22f424785fd02022e4c6fb8cb117860a0c3df81a50d5e3cda011c351091e009c8908a411ae6443c148877f06a22b447f287bf179243b481a8022a1db009c5688899052204048908a411ae6443c3bf83511fca1efc5e48bf51a962f3c6928bc519ce32c42279123203e3fa4252815711820ac415985fd1d1e0a0c02581b322513f963bf86b10d7a1b2c891901f094a055c2478101110e22647e48ccd04862022568c3510522009c8908a411ae6443c56886af0d621b2c8918f37091e0694080891b18d20a0a568c3510522009c890910f0efe29043df8bc51792339c5fa8ad119ee113c891901f094a055c2478101006d2b466b9910f004e35a47f28f4c86a30a440139121221e1dfc5208d7306a21b2c67b87bf17922fd481a8cd115a23f9607e80ed14c63f9481cc5070add3f963f688571bcd3c7e44a88830fd92b468878a411ae61dfc013912105220d443658cf70f7e2f245fa903519a22f146738cb11e9a2b440138d73221e1ee43044ad199622ffa304c8951106333481c43518efe448c1a887bf0f861abc4fd8f3707b213321a8c467094a1dfc5e28bcf1962339c6928351155a0f14080889b078e09fc1418d3d0b921424282911d1cf2054c7f24351978636ac5e48d4b179e3494252877f07c6133c2698157118227ec15985fd1cfe012c29985350c110a460139121221e1dfc5208d731e663c7c0ab8f210626230424889fb06a2113c24684891b7e226c4a68403052243b435786e10db61ef4568865f178a2f240338d9d1a96347c4d785fb050e3c4e4ba8f12a1db36cc0e290ec95a327ec3bf80270f7a2f145e48d9d1a962fd454785fd0bf635a4299858515a10a465208351089e12244a6848d1e660a4472dcd1f0712340a568cd1515a10d467908a41221e35cc0139121092227ec79988c11e3e12940ab877f0d9633dc3e18e5b179e2f245e18d251a9636ac1588fed0bfa17ec73f84bb0a6a16142c08350a2431cd488fc7370921446e0eb8b3aa06b2fd4748c0711ad1008e67e8a411ae61b2c887877f004e1cdc3df8bc9179e04047488087223e14240114e91a242443c3bf8a411ae61cdc0808e910f7e1abc36591231e6e0694141911b15c13cde2278db30476014c4a6840104060f6c79b4e91a21e1dfc5208d730e6e04045e28bc91962339c6a58bf5206a113c13f8283225214240d985c91136226480f8fe91182055c7485129834a090c11f87371c2244741e381b5129a202468f853300ce449e358856ca23b08fc7088ab102022a0c0de83e3223940d65e78d2503262f14658877f0e6e040404386cb0ebe42ac1109035224b0a5c13f5121a21e1dfc5208d730e6e129489186cb22421efa891c44f0a0144865e78193178a32c439b8101010e1b2c110829904fd447e3bf87371716446c5e28cb1020209fc14190f9047e0f241f1841516124476782865111362aca88dcb8b0e6e040486e87bf15661b2c44d8389203d43e613f90f90505446609c80e90321445e07b8741222544560138f5d091a03dc889ca8304fd444625e8b2ca21f18cc83f4f0b8a4a3cba6ccc6ed1b323c2a886ca2f1bd5442e50686c90e6a25ec3be87bd178a2f245e18d9d17ea36ac05989af135a15bc2b68cd11106254c47f85b10a6632844ed8bbf08ba2e9a140ccd91abe2aac708858501da170c282855f037a17dc0608280a21318cc7b45107918212ec6af8e11029e44162c285faa2071e043be8633220305b40d050ff955a046c087828f03e2003a764c3bf08023b2287ece1f03d6362a87dc3cb136543e61e48a82a1ef172477a8564851f347c11c867907b200b40e7828e9feb1f947fa87e2929b140423384010789206e40d894c9feb1a9c7fa50f58d6e14cc4948b3a84cf003c13381eaa1e707bc32f4a358dda009c3238a3f21de28d43f1870d0ed53936541827c946b1bb451a8f0b1c9a1f8a878c4b7096a05aa877c647147e) (ReplayFast.packedGroup 6 0x56c51d802315e200dc1ae8369004e1cdc500840d0fa23f945e28bc919622fd401e901f1fc2130c697848f1e0a277c08083e3080224a4141827f034a0f2412082431a3e2cb45df80671f62029201ec02715e2008c01b8a0106ba10343e88fe5178a32c45e4815b14761cdc20c842d007a130c41f848f1a6a18cc08080fb206a43e201ec023084a10b420c802715e200dc500835d081a1f447f28bcf1a4a056c51d803d0412069c15782b3150605440a98633107d00f60118419084a2bc401b8a0106ba009c39b840d0fa23f945e28cb1179e34943048b2d032609f414882b3043a00f46838a828523090c212841914023f945e28cb103ae074c5418bbf01fa2ffa0adc02315e200dc1ae8369004e1cdc500829102b610343e88fe5178a2f3c6588d250626106421284231e3e209c304c241097a09f410482ae8847009c6ce84191c49105e42b81868627009c5788023006e28041ae836902b610343e88fe51792352c5e78d25178a36746738bc30e6e0a4418986090c66108c71284c1082e0fa468190f50566246c09b87648847008c5788291006e0d741b4815b081a1f443048633004e28047f28bc51b3a2f3c6928bc91a960c4c6738cb117861cdc44a88831e3e108c1db83bb1256130420b83e913be340c87a82b3213604dc2f58505033603942e1442396861cdc2118d03085e0f2413e8283047e039407e85b90336298c09b8d4e8847108c185910b104d1826206802714023f945e28d9d179e34945e48d4b06262fd465887370fb2019c68184170ada15bc2828fbb22122ddc29985bd0c111f666ce8ce7081a068c0d080e5019e04dc3ec90311a1a003c26184b9118200ec159912b1e9a0fa436cc8271e3d0c4e01387690e6e280469a80a50346068433d86d906261f66004802d02363ffc38a4313826e40c468683130986230415889dd0bf608f478947d18d5e1b3436480a51a6a068c0d0867b847608e4067802d16d50da65008dab185d056e0118af1052200dc1ae87d1004e1cdc500815b0d5e1b3435986c90d7e029461781a30342399c072867b0f862f146588ce71b3a18242e383691b2919ee09b8fab20620acc01687d886d302cc013415b804e1cdc5008fe5178a2f3c5e18bc71b9e34944f78cf51b3a32c433d912f12ca2a74013890111fe232c4b1892b13a2209c120846504fe0abc158836901da01140ad467b9b3a009c78f87ed12ee26a447f867b10c330d432b467b8b0e19ea3e8c0270e6e280469a86331eb61b245e28bc917862f1c6ce89ef19ea21843f687d12251218667a8dab1b3a44bc8968b8510c2276c4e889ac90c325ec4e38860970b24045c2512f898212f44138901135a272c4af512d93ba277c465897b1256141441381b500c544ae6ce83c9016644ac465509d9aee066a4e8c8fd11fe271c4948dab116a36544e88b2f049e2d2256ec90112c921866d589db13be21844af8cf511fe426c84e90f486bb009c0118af1052200dc500835d14761cd456e87bd178a367487b512b8a0a018a436c977110621b2894cf1f0fda25dc436c583116a21b288fc1a1033e023c70f511d9b72387c04781690341446e45b88caa1ef36fc2468fff87c63eee44d8e249cd3067c0868c6c9c6f058c818811919792b763668adc9c4b02cc4d78e2513650d76011803714022bc4013912106ba14042488dbf091a103421a83e311361b343e08bc5178e36744f78c4312310d760138023224200dc5008af1094a12446df848d07c6133c44d8d2f1c6e335440c835d04de20ec36487bd178a39146ce809e86bb28041ae88571c8a3efc56e87bc9c8b28045e28bc31b3a36ac54789b3165e277a71bca011a6a18cc36481570f7a09cc7ff4d2f9142230471b4add8d92029469a81a315ba0682279c92b09e5336e21284190426393201bcd2f004628bc56886c915e2009c89087bf178e27bc7228633179240d45fa8bcf03262f146ce8ce7196243dc14880370a0210347348a2f010e336c2198cb908da433a734c6c90ade14247dd8e6909221234527889b01de3d327ddc10b0d923be413f810101da16f42478d151f6a28344be89ae806f1b2425284d3099a135c5568f051b7e0f4c0ab889b0e6a3efc0808037170d34be5178e450c66008c56886c915e20a440138fe9221a3eec6978735141a226c6df844b0f7a04042808b87094a135c0ab8036a1ef23cc722c023145e2b443648af10522009c7c48cd5114235c446a8ddb02ae1fdc697842d010e391450690f71792447c3df50f79a962fd47d88e8e9c8b1b243b68bcf17922f1c0c98d4b13de088c7228e8e9a5f1b2451780271fd244347dd8735141a226c6df87bd02022f145c38ce700e63d32578c7810efe317c5178e3685230a44011802715e2249c409892d1fd228bc8868fbb15a21cd4506889b0d9236fc3de8101178a43dc6588d9d0a120a0c69e8e2f13652bc61488023004e2bc47f48a2f221a3eec5688735141a226c3648dbf0f7a04045e28bc31962339c6ce828304fe34f42e489b31ab60f3c11f85091c5e2c2429c81df16752bc6148880d0046280469786af0d92029469a81a103462b746178dab117a05bc6868167005a00c45784c2f804e1cdc6174add8d9234d405286af004e387c08c805d00b220ec56e4d2f804628040138d2f17863f9424890ed8e6a1ef27f2c7370f8134be0118a010522))) (q (q (ReplayFast.packedGroup 6 0x2022270c0270e6e1f0c4fd848e80ef01dc24784e1043109be13787c280ef086401b807705221e0401380f70e6e27ec3e18bc5179e2f246738ed517ea0e7c0c88393026e051c46b861f202a13ec41cc15b0b59187e46b8077004e14242e1857f1072379c2b48d4d0a6236a443d861f09921c5c4cc48398d9240ca10cc2910f02009c39b8037043227ec3e18bc917ea33ec67e86c910c620e403c886b8a1215ba431c027006e1cdc07b8219052227ec3c087c3178a32c442d4839804e00dc39b80f7007a086414889fb0f021f0c5e28cb119ce367467d8cfd179e3b543ec882f1a4a001c58e88391df60eca41cc037004e03dc39b82910f0208644fd87c3179e3b5467d87d9000e2c74531803d178a32c46738d9d19fa20bc0c388570d922f1c4f78bc31b56090c85888391e3e249c45e83b29073090c5318b830b92171c87d8d150b2a2a0c0f090f4905f226c2e4828304fe26cc6ad85091e851f6609f806d03211d9644d90b70b920a0c4d985091c5d18261ee81ce843333f451d82910f0200f401b802701ee1cdc50087c3178a2f1c65889ef1c9233ec0c3860919aa192c10c8283079e404a304ccb5071a123a148c2910c12392467e4423800600142114609806e0e7c30446c1819621aa304c609004e00dc54888f31ae6379c325839309ae35345ef86031b511ad656081e7104e09041554609852200dc36484e1072628bc836862b09ae23542d6882f107635346d4838121760c140c083bf0016033c175835a89c30e7c01b442390b6298a20bc77f0f850d76120827e85230d7401b802701ee0a4467e8de710720214211839f0726353420b4423806e0a4467e80270e6e36245e487bf0ede0e4c26b8862882f06441c9813720ad0a4620b8d7106ba28bc01b802701ee108c148808503220e7c1c9813709ae2c0c6d48d4d0672123c5568407200d0a4651784171ae23354148803d006e009c39b81870c121efc5e389ef0d6a26343608961124a13844f546c1978a32c401380f704320f3c14146b5804e1cdc01b86090f7e2f1c4f7803d145e105c6b88cd50522283435a4609945e105c6b8818719aa0d74148803d006e009c39b876f0c122fc45068bc713de1ad64b28901043118265178b1b09c3135c266838d1af1108e1ae803d004e1cdc6c48bc917e23fa220bc35d006e009c07b87370c961dfc0a38f890f7e0214632435d852228bc01e8037004e03dc39b906d0c561dfc0a387bf178a2f3c5e38ed513de06444798d7319f616b4417835d07260e7c0358077141a135c6a68d6b1f1642ec480830507c632c488a435d9d8633ea148c0270e6e00dc14887bf18be1dfc3bd87750ede1f1c517803d01ee3354315835d15422a8c6588e850846021467e8417141a3f9a211c0270ade14142848283079239e21aec03706ba135c20b8863073e40da20bca2f19fa061c5068b1a86bb00dc0a2838d03220c2c81b8cfc85232f3c76a8bc5196200dc01380f70e6e0a440a2838d03220c2c67d807900da2ab41f190f885232f3c76a8bc5196228bc01e8037004e03dc39b88d519aa0a0c1e482190c96051c67d830b032108665e28cb1004e03dc13f8243047e0a0c3158291010a105c10c429197922fd45e78ed5032215bc09f850509c1086607b807900da27c45dd8aab16fa1654874403d806e00f420682190f0228bc6fe8501071a135a10cc03d006e009c07b87370522051410c8191154236246588bc90506085c3df4291807a00dc01380f70e6e0a4410cc21904262f643df4291852200f42068037004e03dc39b835d0a0227d451d8a410f8610642128bc5179e32c476a8ff7222e04fc0c8435d81ee1cdc27d84d7099e416c78289fb11361f0c5e28bcf1962339c6ce8ed51fee34f42e389af0322219c7c34291807a00dc2168a4107260e7c7a4426f940235ca01ec03d006e009c07b873705222b145648cb11b1209fc7fb826f00d20d72148c03d006e009c07b8737052200040e9813f00d2088410d81910d821ad40d48aa11962339c6ce827f0482090c5df8da318762cb45ae83e31e0a2ab444d85c90a361fa474c87fd13f6262c4d84291807a00dc01380f70e6e0a4404080750846182413f8adb1962399c5e287bf0f861b3410789f5089a3e5415746098e6e08fc1218e1106ba2f143df86c1217d108e3c0877f0c563e221aec23f13e22d746628b0f048203dc39b8cb11626339c1418bff03522a0c1f18f05155a226c1c685c90a361fa43ff833706a50a4601e8037004e03dc39b826f154232c413f8283047e09041218fb50d6a345a137c191026e05140a388d70c56335467d85ad09f60e7c0adcd4d1b5100f601b802701ee1cdc04186cb007a088c11090ab035207540e98a8304fe2b846588d89178a064415287be807b1b2c04180f70e6e2b145648dc3196236245e3911903221efc86e813f053e1dd468b827a806f056c01b83e31e0900de0138023006e0d740ad8313007a0a445788a010d9a3f945e7819304de42ac5e28cb10e6e0a0c13f81a9047e0904541836980e23ed2189c101091d09be0138af1004600dc500835d05221b3401e815b14761cdc69a8cd50b5a20ec1378cb502ae130c247810115990a460ad8a3b00462bc401b835d004e1cdc5008fe10626123c08087d11fca2f146588283034a0a42189c3f71e090a467f0901f091e3c142008e5a807b) (ReplayFast.packedGroup 6 0x3d42cc8781004e0ebc1d6829517ca408c7ce86c917922fd40c7856c97cb009c50e8a11091d16663bf876f01c216640138be5075a40aa5f2c77f004e152c3fa83ad1085038631086150a9a15242ec90290bb6148c070800e97bf22bc3c785fc975319b40108e78869b0f0c1a64b858a6a3a6a5bbc11d0c72309a5b5c6cb010e10b450b82231bda1f12399c7330042007414182790e5226161208da08e672a0c4c287330e5238c24c2c27f04fa06ac28e8b5d19b227c46d18b5b017e26145a44b618f021dfc4724b5785960b3412f90f281bf037c1674b438e6a226c2e44b3f814a4402343ce1f033d08961128686963b05e463a469192521a444ef46118c1e1844163840105952bc656b8258959b00dc880484990922d42513c74704be0a4a4d8cb6115a51ace39a89fb0f8d1a3651990e2881f26c403f803d0752406401e8a270d1a2f245fa8bcf1a72349427b807f007a0e441d4839d0236331c0058d77081a0c2c20784291bce215c6a686b306b61abc019823a944f1a345e78d39153a00f2346c68d007926c601e8a090f0226c47338bc30d1b1a3401387c30e6a278e1ce8b3c9363009c01e839d1d8e00f4504878113620acc1d481d10f862f3c69c89e3144e2a7621384f6944f002c6bb81c11a3e103427b49e3979e34e401e89b10462282400889e3144e2a0c20784f6944f106c27b49e3807a26c4118824104862f245fa8bcf1a7228243c082b300fe331c01f804b1c1e077c27b841b0ada2f9459649d18012387c7fe49b1936204dc01e800b07520e746bb90ea936300f403f8cc7007a109c3c08a090d96218e6fc87c48d6304dc7ee407f80fe1ac46f346bd83aa075c5938e608d6300f4148839d00fe28cc42b8a270f0212dc013873513ea19045e28bcf17922f0c6ce8d251a722fd46d584f70616103c20d84271ae61ac435991088d631af435887cd1aba35445d48c148d67009c2b680730ade14d429985050a0e1424650909721bd01fe01e839d07220a444fa802708521acc3bf89b110c61cd451587c3179e2f245e38d391a962fd44f784f7095e12a44e88d350d9202bc03f49d19a9a32d421480270e6a1f0c5e78d3909ee12946d48d0d02360d6c1688011026e0e041778bc51b3a02cc5e389ef1792352c583885713a21b341a880af061a2cb4413806f0fda3314407910493a3353439a87c3179e34e427b84a51b5234340b0811b197926c6359877f004e00f421489f510c61cd451587c3179e2f245e385ad1a72352c5fa89ef0d9202bc27b807f80e610a44b184af09522c9c5968c15133201fc6628585029a17ec2fb880f21292666668802a80e701cc6b448638d661dfc013803d08520e744fa8a21096e13dc5ab8dcf0f861cdc59e47a38bea17ec02385448d7f24445df87fd0ff216042e046b3807a10a414889f50d7e1e8c25b8df90d651e8e148803d072205bc46b8633073a1e8c3f98ef31a9a0cac6d484e313c63a3418247a3807a0a4435f8a21004e1cdc1c8816f0c6610a41ce89f50f4614c42d686c91f222f145e78bc9178e32c469c8bf513de13dc2b680af064612bc254808700fe01cc66c90871c991afe1c8839d0d7d1e8e46b80271d0218644f187a31b520cec2d446bf8c6605bc08f819e8d671e044fa868d804e1cdc3e1461f84822efc61d898a85230ea401e406b81d2331201ec291006e0e7c01b806b028a051c46b8137007a009c30f87810d1a28ec3208bcf17923b545fa8a410a86235c67d818711ee1b243598c5d1f1a186481d806100ce020c6d38ee08d6721e427d8da88d1b00f40358137006e05140a388d70c3e1e0409c813f004e3e9c41f8cfd0c56061c3668fdb1402020c42b8bc917862f1c5fa8dab13de15b42b785070a12331465089271022277c4b1842512c1187e26b842f9d7a2c0a035c03d092200f4035861f004e1cd43468fa7043227d452087810c8236fc2468bc5178e0f8c44d8d9d13de246471289af151e26cc35987eb12f624045938b3f085e42c2346c0270e6a00dc01e861f0a8633f467d808318ca2fc230fc03d119e00da2a1c02709c303e42464291807a1232137c4151ec108665178fbc80ef2af40f3406b807a3b0401b403d8c3e00f4270807704320a443c08037004e03dc39b826f178a2f3c5e38cb11daa27bc0c8806b0616218c50086bf12ca258c483866f1256150a30fc03d0ca6138403b82910f0200dc01380f70e6e051409f8139028e09bc53188d70c562f145e3907f19aa339c4f78a010d7e28ec2d688ff10ae256c7c389271e3e171a01ec4e105221e0401b802701ee1cdc01e8bd904dd00f603b82910f0200f401b868d133206f40828961156222f415982b1047e090458481df0c3d26661488781004e1cdc7338bc30f86280443149618982444245ec13f21b11a36270807704320a443c08037004e03dc39b83cf0792218c50087c3178a2f3c5e38cb11daa27bc13f823f04861a3409f8e1110121acc6b5468d832201ac708895d12ca1a3440448639ae6138610c8037073e138230fc1bd1cf22aac558824319b2130415782b103ba4362270c219006e021403b82910f0200f401380f70e6e0e4c2708bc5179e2f245e38cb11daa2c1c5fa89ef03221f6488c81371c22187c7d8827f048620241418e1115622c2465583c910c6280419848639bce0c34177832a8c3f384435886bd1a12)) (q (ReplayFast.packedGroup 6 0x25ec4448b350a3242a410f49678d8e06ac39f8a0b043a2b14658827d04822cd457349518d8e06ac47f873f004e282c662813f00d2074c10e8ac5159636746158aad07c6420c6b445998a2e077475e8a3101e2039c2cc878704862544662813f03a60ab24a8c0f701ea07742478ebd146216644bc82430f0e254428b80271c72282c07880e71066074c0ea8bbb16fa259c15884bd12c229744808ae3189226b24b3c97904861e1c013814718320a8c62889dd114622a42c88ca1169230fc4b3483383ba3af45188e39055e0ab425e896103122cd40d48ace8b33254428b81dd1d7a28c471c850f01ee03d42478c2f004e03c407387d5177e202445e8e1100d2341c2cc8c4b15ca064c13e821b04822cd22ccc8091c222efc5878af90faa282c04f83330b322cd410d8acb106613044b0891911f2222416e8a8a9a0f09c40d4896105552cd620c8425165920ce0c98acb1416027c4198919136626bc495841907ea23f417983de9067282c4448ca1115220ca4a8c51703ba3af451880f7004e03d42478e39141630bc07880e70e5e09d413b87d5177e202457c88bd1c22368415680690982273c25e896111f2109410d8ac51b3a2a344d5888905b9145e0ee8ebd146203dc01380f5091e38e4505850f185e03c40738ae915d636746e18b35183225443c387d51012145c708887d12ee027c03489ab04ee08744ac821a983336740138147027e22f468388090e5e027a4a8c0f701ce03c407a81dd091e38e459a876318ae2bac6e18ae91b3a3af451880271416143c6178c190faa202428b8e1110fa228c4bb809f00d2275c4d5827712a2087259acaeb1b862ba46ce8cb11a4a009c505873f11fe06ac3638d5b166a09f44448519043a07546a74519810601a46eb85189a9f087485281d31505145e5758dc30faa2efc6d18809161e2d74708833300d2166428b8b2d084a353a28bcaf915d6370c3b18027076e1304495841907ea0bcc16c8fb519421b3c44488fd0a2e2eba60cc76318ae2ba46ce8a31004e123c505865312f21cbc85b8eed013e259c76388cb09823062763c8ed004d30660138a0b1196275c53f84bd124e01a40e98c189d7b03d4617850f20b507f682781fc9d37311c746cdf111dd3a0e0e982b29cc32fd45764c198fda32844138bbf084a06a41218ace8b3312f4120859908c91ece47f87b31831396e3c585331dfd39264a2865e9c73143c07a81dd1c6323747a44ded9c7215a252ec29903a61f543978a5c978323745e0884e906730b462c88cb0f0e2efc74a8af913b20b744d0897b106610644ae4da78f1a075c4ef90990565368639782750e7e1f5415543839ab60e0a6b5c873093135a615582b30486090452b88f91d053546172831c9a9f06a410d46758c6a19d2683cbbb14c62df468386569a13075c1564d078b223bb263ac5690ada198c28e4817a056193642188de8bd3249c40b45998ec60aaa287c0f708170e6c01341dd81ea077407b8027075e123a0eecc2f0b3203dc01380f514221ce43e18bc5179236746f881dd11120ebc1cd89b311fa23bc450848719563b8486641dd81ee009c1cd80f7004e0ebc07b8c2f01ea102c0ee8027090e32ac77083811a9a17a20eec40b03ba30bc07a80f70b3203c407380e520b2121c7708cab004e284439c87c3178636ac5e48d4b179e34945e28d9d0c9a0dfc1ad82e7155a178404f81370bf617f4287880c813f21f404f480da0ba3fca287c9790e02143c4eb464d90e617a641a84c5948e416a205c1dd185e03d407b80270b32284439c87c31792352c072840b11c2239451282e70bf632ac1ad857f06760ce465c831d1a22201432685d88817135c0ee8c2f01ea03dc013859914221ce43e18bc713de2f245fa8df1179e349407880e717aa121c65581371f1617a419d8d4d19720f1426287f505ce0c740338d111ba62104365856f0ada3564129887d03a240942058b5d124a306464644c5826e009c40684c516962eac43e88ee83bb30bc07a80f7004e166450887390f862f3c6928bc51b3a22840ee8c3509ae2f5409b8487195631d440684c5169621645d54cab9cba2ab263ac4871142135c5ea8137004e284439c87c317922fd45e78193178a32c45e18f8b0bd20cec6a68cb9078a1fd41f182e7063a019c6888dd310821b2c2b7856d214a094c408869500961cca262c4d71e9e322c2f483c507c6250c20581d1055a0acc22e84c498bf0ac41f682ac986b0ebc013485990b241e20eec0f7004e166450887390f86373c07880f501ce228c45487ed199a2c44531833308ca0ebc09f803b01ee009c45788a10b32284439c87c3179e34945e28d9d185e03d407288ed03ba30d40e982b3139a26ba61ac44b090e37a40ba8dd3001e0dc6172831d06e20d6a0eec4a51dc20acc1e381dd1abd30be07b8be5875a009a42fc8e309ae2ab449f89eb12e625d447d89ac8faf18643eb885e96c3120c1e24a25828e0514472459981ee009c2cc839b16c1166607280f701ea166451286c9004e0eb401383af186928960c780e501ee03d407880e7185e16643c0877b0eea1dbc01383af075a0e6c14a84d717ca1f1c5e28bc9178e36745fa89ef186a15bc62f866b0a16256c4928813109627cc1f58a2512ea30544d4887d1755317e4048bbf16c6384460e851d0a7a1ff41f54c358f02408a617c0e501ee) (ReplayFast.packedGroup 6 0xe2331c7370cca0a0c5708cb117162f142e486630f7d1996332866d19d525ae39285810b8d22e62c188b90bf521be2828b848b3b0a0c13f8259122e2b4c0da8b3287cb3f6c4b58fab143e3ea42ce83e50eaa24f46ab89730dae21bc2a9496b9f56009c50f896b137625cc64083ab194d045e19d811706b537567f7838099033eac6ea80269377287c49e83e51f5216744e08991190125ae4b58a1f13763ea47edcfab004e0eac41a4fab943e3eac7ed8fa908fe3c144f684d3137625ca7edc8351f77123c1d080269f7322cc29987770bf926ee1f289bb0d3636327d5c93f1e0921be49e8027143e21bc4b983ab194e37561d2848290df1b2c7d580270756009c50e8a1f10de20d42528fa90e4637527d5c027127a287c206842712e6210441a869b131a32ec1cc88e09f5326344e0486f943e1a6c49e884b1b1a21bc41a4c618c8e3352567c7a118c1207e40f831c84cf2b3c7b08b750cbe08ec11c81c903da099c13183c4959f3d8412f8ace9f3f29142258f010a013e565318f1e9047208c2ab4acf96ea2b3c32f4f6183de1b5411c4ec7807a3b1a37dc6fb0e0e09ea390c7010e420ab27adc13f00d20642632c2e305ce3b846324f4793d6135c7c58b0301b221dc1a44c9f862a0e02632c5e11bd12f663f6892b104d2aa65088c9e801b0024006812e919b22844774833874e2ab236dca110e721f0a2a9c6db0aa520be0f382ad0e0208fc2c941f583ea05141c6839b221907d6225882f1e8e07d441980671ba60cec46690231eb629ac2468aad09f61ce472e902d06fe2f3c09b8aa8919b20cc04e89e500ce112c4178f4714d607d4364848d155a13ec24785df148e3b3c5128c64906707d4225882f1e8e29ac38d8833105e112c7a38a6b03ea408c7ad897104760694246873917b240b238dcd5308963d1c28bcaad091e3974523831d05ce0d64470871a83eb112c4178f4714d63d8428b88331f2a23342258cab03ea0d6418e4f958a2e112c4178f4714d63d8441986eb047606944668a3d13ea223c3a08f95155a0a0c72e8ae1063a37c41aa88ef11420e027cac44b09f63d1a419ccab0a77112c18e82e305ce3b8429d4517889620bc7a38a3d146229ac4fa806713ca374c04e80b7067613ec2468aad1cba177c1bf88a1026e05d40c8878f15422a7c52f8cb11bee300c69e85fd0a2e23bc29a888910fa223c4194a6b807a2912417c44b074e009c01e8f611d8e29147d38501203e12843a084a509ae3b844fb81471f0e019c0c88aa1153e32c46738d9d1cce1d9441781df14d53e1e1df83d91f513d8646e86ed0a023cdc1ec8ee09eb728dc80f4f4f9b0220d27a1c3a714893c4e5188fb90fc92336375844b0476070442182ed889623342468dbf05da427a77dc57d100a14ba763ca451d8d1d1e3a386e70cbd3bce534865e9d8f35b46544ebd8c5e41ba019c0331a3d3a863178f9e9c732e045df873d0a0a17242e1885d0b29375e28388990b893686362856e9ad314242b34c958d8615ba0a2c38d072e12341cd8397007a0e4c52284a1004e35a40a280f519fa375c04186cf0322368455185071929375e1c9839b19fa03d41cb803d071a291425080271ad2112c280848f155a1d044fb83ff080231346d080671a3e3b246d3c03306393686460839b004e35a40a281911d422a8c28286c3192935a61cd90ae9a9f1d0444d89ae8cd719ac331895a9a0f0e6c66dc397007930be01382330afa070441d852e98331c8c3ab888f0b8d2f5e494878d13bd0f9e49583e712c52ce639f8062959f071411d479f835606a43cf481b8806206a561c65917ad156640e8558954b090c3c382b0951b24a46d34a8b83661cf413d4a5d81ca171a4cacdab17f109b623a80dd04d9259e49289f292a3019400749439082238224fc35b0672127a438c4a5096e236c1c04517915e145a419c8710b251c6e24c8d4d06b60b8c18886099a320e022e6c99510f503d607b8027075e03d22ccc6350b99150625484af1abd145e3c78ea28a1f0b940eecd7909060f1472e84390639062668c88e11bd242ec6a683390fea0f144a18439209d03d60ee80f7004e03d40728c2f0a1e32ac71c8ebd031207d427d851705ce14ee1aa83811032213228cc71b0ad1145e2258cab20920c720fac44b195618d44f286eb063a08e411d82e5155a07d43048683109e3b5a13bc72f0e7e2efa0c4c1dd1d7a28c471c80f701ca30bc07880e70a2e1a24494878d0d76075c4278189198a04fc034851915d60acc15684c104e2353c561827716751466344884f168a09de2a0853b0c0d062628b8e390d76077475e8a310f1a24a407b802701ea123c505818915d61d8c4f78c5712c6109459a896114b1062628b81d71c721aec0ee8ebd14621e3407b802701ea123c505851904ea09dc15682af031212f44b08b3512022a9228cc51703ae38e435d81dd1d7a28c43c6865501ee009c07a848f141620cc1388241166a087c5628acb1b3a30ac04f90b08a2f077475e8a3101ee009c07a848f1c72282c61780f101ce145c2cc86530e7e23fc0d586c712a22be44b381d303aa146404f89ad136625ec4448b35165a0b745468c232161146636381ab189631245728193167209f41208a831a9e2cd41e887ff0a31259e36381ab0e7e009c4b3806914ba312c572819319b6087a52ec6c711fe009c50589ad1366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x445486683ab0145112645088af089110f686683ab0879112668c8da8887b00dc8104261806635dc0458097219a384c227843d0722098219fc6ef0155098619f8d0d1aae07ce2298e9f1b5100ce86680331c26113c2d3802710de07cc22484810e6e137c504877d0f862f1465883910372136c31f8fa301ca08f413282b704c1137e22485a70066113c70990cd0722137c46a83390dc511262d3886f03e600cc21e844f1c26433403f877f0892355c24184690dda211425b84b30c8a0e0485d893b06091bb601387351bf5112650a848283e7169c437803308921bb43238a3f21de437454890210fc6047c08d8f770e1a2b0c0f9865e90df43343198a3520421b8603f8a3e8b4f00cc879844e8aa7175c1ffccdd03410f7607685850bf617e42e1878510dd07ce32c81f3039e08ca130c27b0aa62982019d0cd0dc200dc1d582610dc200dc866807f146a1dfc0198a09142a0e44195cde7131a35e454888f3004e353448a8d1910f629e46d480db0e1e169a019c261219a1b8403f803720d2379c41688f307223534019840f1a1a0cac6d483dd07fe13ae23384ea87bb35342718d19060a017c1ee828f06b50f761ee8d1e806735342528871217636a41828f771a1a1014019835aa0d333546f38391196928d631990688cff12cc0ab82b284c3098437682390476445c877867f1469445e3709115806e43ce1d590cca1bb191c0d146e184c2437437790f30dc14446457910b911e23ba879d0f307b2347a879d0dd0dde43ca0e5c1cb04751b8637090f383d643cc0075105872a1352879c10f03353fee3d684e51ff643ae27283c508d60b2a161c9eb058632ea86ec11b0372433486e839121cb29047ae50e3838e347a86ec11b21ba06e286fc28304fa02ec12c50dd872a4332130c11f219a066c13086ef1a1a0e4401b4261a19a070411d8d1f0aa61bb459e8d97090207b4200848d142a10241d581c1023e442403f877f04c212dc20750d99dd60d6a866d0bf19f91b8668f82390dc2073a85fd0bf08a2340c866819b06e23432866c4511a06043c08d800f05fe2152861d0c311dd42fe2288d03073200dc05190bf12e208e285fc1ed155942a618e837f05ca343284ec8130d2635225a3c88b168d2cde28286c503562cda7cdc8a1115e3e6c765509587fe119c6bc83c490ab0c74172835910a929e651989c08dbf0cb453c87450dbd3f067e085c0a10f06a41414d47904e357c32b86fb0b12351a7c0c5310ede18726dac00b0382025c01b8f811b7e197432d86f11b6941fe36486cb006d413e365808706070c0c3e2503f8d8a06ac1114da78b2e1d0c2ed4627a07e189c013839502de369a81fc62720fe413c644903f207941fe3138121191141e63f9846ea0df422c3f9c7f10fe6213282ec6cb142e0c0c3b6504f8c4e048c644504982de068237ec9ab0dfa262a81ac1d30441404e0b684b302dd401e36790b09fff207c4264ffd8876365a7f9c12303393fc67f888dd0f221d0c3f04fc5803a3f127f7d03103413f9e33782829fcb090c37e827e9fc30e940134da7833e369c0134fdd8e7235627edc05100ae36c2489c91307c9172e2e587130a46148400787f510e6038a434c86913153eae69282ae9f53064c62c4dad935e36b44eb4f37843e370c540461f8486187a779c1a9043d369e1d081229903209c6084c25871e048a600c82718791ca6121872904fd2ad60d38ab497a730944ef45cb8a3e172c77949b9994233345df8c1b17a520be68f8715080a0c72412c16f03351a164dc89ea8807340c0cd42eb847e20320f8c6a71b6500de640803714d6237451b88e3080607c4444889110fa223c556848d02460f8c34280971a0602946bb882f033e189c1ca8a4906760bac3f88824905f048c0cb8c008d0b1e040cd81a3026e189c31c86db115e2f3c5e48d251a962f7c2fd85350a6614dc6668ca1157a2e0441741f19e6e00dc4fa8a6b11ba28dc471868503e23ea445787811f56369c4b88db49b4f113c01b89f514d6237451b88e30f021a1445781f11f523eac09b8da709860e3c70a848d039e1b6c32d8bcf21ca34947ee4da79a1a39746d34fab9c6e36fa79bc03713ea29ac46e8a3711c61a1445787811e6d3ea604b8d03072a34320f8c03711c629ac34288af11ba113c3c08a3713ea07c479bc8ef1806373c36d8e8d874212320ccc1991e6d07c6681819b051e07c471bc6db137f3a345e44685889e100c01b88e311ba1e0451b8a6b13ea1a1468189bf116223bc6018dcf0db638dc0cd8f3783e20a3a71bc16902c638dc18c86270d5e43b24dfcd0302de26fc0cd873501ca43fc14781f10db6128c5e283c308d232c41bf828305fe3cc60d2871483e336fc0f88e1e8d0b00dc46e840311c628dc53589f50d0a05bc1d08781091a1b6c5e48df111de34c41ab833b213926fe3138d428d0b00dc1ca8a6a89db0e546a9440389f600de22791231dc2133423384ed08060ffc01b86850dc2248c4df8d99871e1232675c1570bf526fe4a684a3072a340c18e82e51e61248e1c7848e8d0b448c770844f08ce13342768403129a3cdc4b988030d0a248c7878490806f113c01b86470dda1f946cc89bf12e532062278c8122460f644dd8f37006e1bb2640c44f14d626ee1df8aad07420e3c6818f868fff07140e184e516ad19964888bbf181d00e601083cd0ffe) (q (ReplayFast.packedGroup 6 0x8ae1d08d02844f0724265822708d602aa113c47f00a2089472a86690f423ca40e4847d0996448c7ae850113ee224411582270342066c3e586470c7a03945fb874117f6339c6ce85c71a6e1722112c4cb03920b2c02882650782098c6bb826716ea089422582cd03d611d41ca84da839311ac0e442258c8e251a0e4c0510996072472a8b91045e140411281c907862ab4490816a955f18f463849218996014472a8b91045e0afa0e4c3c3155a0144265866302d6072449082bf8a020e3c52241c99e520afc0e4492180a2112c27f87e3072a191a331c3c3155a01441e08663073e3e7a331c3c31065089602883c31e862ab20e4c15f0dde35dc0e4823280a30f0c6df866309960f0c2358aad1e0a11a40288225124207ac6c1816b201a0dfc1658e9f155d360e11283c3071e2ab2490c0ab11f70e3c0b5422588d6198c2658225015623ec0b542258cc6132c1128501089611a41e18aad03d624840b59092959b18cc56649219242140247dc4cb044a14041e18921155908961e18f05004e1da455681010cc601445068739112211ac26584ff145e1f446c187bd178a2f245e18ce71b3a352c6d585c91366140c47d8e7d1d9205b4873863301561ea40d0822d04493b2644b88911ab628bc013810111820e2446583631dfa33ea73ec46908d6132c1e1816b201a0dfc05588d111ea07ac1828d030341014633183c11cfa29040284e7d878611a4556846b0cc6132c73e816d015607ac1c7816d09960f0c806837f1b023a7c41a4e7d87862ab4235866309960e3c1d0816b1a06264c0d080ab03d640f43248d528cc711ec3318e129a830fbc49b4c1399ce36742e489a911fa146a331c3c31b7e11ec1d38662955f112c7a08a4708d2278480646638e6e11ec07c84cb08b239f40088c1311223504225850108d227d45208a2f071a3ac43be87c30cc62f146588ce71b3a0a0c13f85c712d626cc064825912022b4c55781bc9d6305f446b900c9cfb304c23d81310e6e03e423584cb11223504225850108d227d473e838d1c8539f616580ab0ede07ac3e1800f178a038c6738fd69a830e7c23d4cbf9a82096244dc5810b0a32fa448c89b1122009a716ca450a01072e32f8b75039538960f68dbe95eb0b7c57a8b7c936326c412c4e13874e009a6fdc1fb1b732e4416680d704d51e7e1ae827f0506090c3cf4da5843e088c01f81e89b0f07b424b4887910e160c2e34d219b4a3632130ce8f0f161e145df4051806e3c048914023878e098469080230c8e01446dc860d87223dea028cd21004635cc1308a350c8e2a444608d87078e009c0ab84c300a237ec67e8cf70842267c0728f770076123c0d4878f076e1d041418fc915b62b7c11f82431bee36ac6e18e8513be1ee4306499f8c8e067c78590dc80a335cc3238a350576047c0d18e1500a2026c0588185039a035c2408293078a329c3ac899f0e8d37ee20e84c30f1e055c46083b709ee2d3c5a98e671bee36ac6e1867f05622a944ef81d303ae08fc306c5fd0a6a24dc1698c150d8a42ac0034023878e3484011860d04c137ae69a8f7c8047008c6dccf0117c1361e0198d219a4209826bfc8c11cfd09861308cfc905b39741e2426184c2379c4168d4d196a35fc1c090bb060a0fe41d485009aff0f1c1d48ee08ecb1d043b2413593ee429a098c131001604d21eec14d07b934be84083c499bb27dc73e4c7f93ee426a53fc9f714fd172e2e5861a870727dc1c14c6193ee420a62dd0f7092130664fb8e2484e71e2413941f3878607ca5fbc9f922212f365088fdc952b06ac54a4bc193ee42c25acc05117ed18163978c5a8bff17fc3024b3f98321d623d9c7fd0f6526f64de8ee0966f2f3401344499166112258ec73d166d2c160a38bde951f1a7463f4a8b81fa2a2a04fc9f9013d29e64588d2e94c31e2487a4a3f87ee3b224a2c1491d9924564fd8a8e921b12dc847487b8cba2512422cbc10ea919ee469867a8e4b18b488e463f8c5a2cfa300c6430c6d15ee5188d86851b0a346bf4575946237aa227c8e50ae9110631a8440887b18ac58e43cd8c463f3a1a0c6231fe10cae3168db883ff18e40ff4289941a0a2217dceb1004d098651a80270066379c6b98cf710ae32d463086cb1e92109c1a0826105f62b245e4875f16b21f1a17dc3b70d962c145fa90390ade15b403985050a6a2e143f6872514ca1f1c17d8bcf061a064c1e6822284c328d46f38cb518c23d241a08033084e35cc365802710ae33dc130832b0e6a1f1c5e78bc903262fd411190390ada19bc29a8e2c8657009c6b98de710ae0cac3be87c506062f2429a8bf5207215ec48643419412285419542619e9200cc6b98de7196a31843658027146a33dc213826106561df43e28303179e14dc29981931a7208841f084f684c31b2c39a87c7178a2f3c5e48d9d032634e45fa89b3135a088427b856d08be0fb429a86d8806700cc1308d77021e025c1a090cc8643096c19080aa868310f41a090d8887b169c1a0c3411bcd10c62d389b684c30984019808b1aee433421e8197089e0e541d5833b006e3d0447184d50c7e136c806848d06fe18042438aad080a21142184871914222cc437c33b1b51211609486591e1d1bb655684fb03da02aa371c1ed04b602aa2d3c3d706b5137e4588f9a889f433422783ab11b9136e1668da906fe07b474f444f84c2) (ReplayFast.packedGroup 6 0x32c467385c7168e32843f68b8108461ca42ca45d580a206f480f8a6b0996340c7f48a3d0f0227d415f871b1126124439b87c3179237c447788af0c5a4122265c051203e29ac1f2c3a1091d0f5e1ca8f58857f18e46a141f5837a18c47e841bd80a206f401e82bf01ea0eb40fa43bf91a615f21bbc8750c290dae48983e5127e238434242278a921534113433f848209e209fc13f02723312176c6210c250b2658180d907010afe02881bd1d5e00f20dec051037a07d407a82bf028a418215fc051037a07d407a8eb51d5e291215ec44b047607041768dbf1cba4102112c799192d06f61d681bc83df1cfc4d382771d2a1adc4ad41bd80a207bc0a28a6b037907be1c98a31037b0e7c7ac405183de06f41d681ef037a0e6c0de81ef074e13541128051046a2ab40f68e5d057a08e2112c1bd03de0e6c1d383ad1066135472e82bd037a07bc1d6839b00a208d44198e5d1b220e9c112853b0a2e1baa15ecdd302e20a3619d837e844b07bc0de822507361352112c1bd03de014411a822503da0e6c1d383ad014625a472f428781ce359a112c1bd106607ba0dec1bd091a009c15e8051046a06f40518a450e6a443411281ef01ee13ec55681ed051a2f141438cb100ce0ddc141428d8e6a19047c88bf10ede1abc1644287837a014411a81ef004e028c52280f7057a1cd45e28bcf19623b5413f8191047a04dc37641bd83de0e7c01382bd00a208d419f8f41148a1cd451784d503de03e4448822505120a1c25183c707b20a343578f91178a32c46738d9d050609fc2e485c71ab642dc6a78021037a03244bd8cbe851b1da439a8891047636cc6e989e503a205c45f88bc5178632c46738d9d04fe17242e38765047a34dc53087a905950a1e19f84d500a208d4143828d1ba605c415f4287867e014411a84d51b7e397480581ed1e8228bc522812902e2374c143433f871a07ba178ccb119ce367414185c91ab626cc1e78d62850f014411a8e251b16347c78081c1001e0a1c5ac80aa8453446c11442bf8dc636fa146c23b0472070c0f683c4845719747cc422583de4394112838d09a9089652082be83df014411a81ef051a08945208500844b0bc40f78033057a0894028823509460f64115823a85e307bc4b8828d057f014411a8500851b07bc01984d5071e2a22116c81b12e5089614684891e0107be0f782bf044a0af41168051046a291c28041ef857e07bc05280970dde08b468182f10742408424386491ff507be19f822d03de23ec0d041ef80a208d415e833f044a0a3425183d90476347c1eb82f1045a0afc2808a47071e0e840f7881f0af2323c37886490fe6196c3d688e516bd0cfe17882bf045a014411a9021155a43fc0f6819b0472132c0b642bf844a014411a833f0a020afc8108aad0fb607b411c42bf857a08941468051046a140419f84a307b208ec3ed81a1057e05aa19fc33f03da08b404b86ef1a06022c6bb82250f950cfe04b86ef044a014411a82cd067e1f4c280433f812e08946bb833f01a22502178caaf0c4e0894028823505e238941b58d1f047207140e086630dde197c5ab81290f550dae04b85d51aed0bc611282bd045a014411a836b05e2025c6bb808b1a061bbc1df81ed0f970e5484983a106750efe05582cd01ba0e547a0900d148e27821b5c111207a07ac0b28c6685e308b40ff819b0372057c377838f072a0ae6172906e844b0dac02882351e0208941e384d5045a136445884a5057a282c15c819b01ca43f4612888f0e820efc32186311ec2072c37c88ef17f62fe45fe8ce71b56171c2e48b470b06141474a88cb170a27643c483df0f9a0bc45d943bf857a08b426c84d5148e0e3c7ae436b80a208d4780822505720682160ce710fc90ae611691051a0508960af8d77044908b602882350572136478084d506d6191c4a0822d11a60892116cf0100a208d452283d90c8e25040d08c6d01a208b486b8db2845b0b0411687e28573014411a8501148a28bc1b583bf057234d21dfc16b051a014415e81a112824084636808b1a06128c06983bf21250ae602882350a0228bc522836b02d61f44013912113ea0a3415e863311ea1df48068b030f7a0bbc5e28bc31b3a02cc3e581d103da29845568891070622ec15c47cb815604a406e8d7704710dae15e8051046a0dac448902111ee028a1b5c051046a1f4401382bd06d61f2c14684a5159a05b43198e68959b1cd44fd877d0f7a2f145e18d9d1b562b32146c051046a36fc1468b4d03da274419f4acd91821cd44fd8bd086d70af4013873500a208d43e889fb1bd644243be88c10f7a2f145e48bc319ce36746a58bf51b560dac5668bd19cfe24a44958918959b36ac25f848d1366246460c80fd12022984668803f220d0dae6a588c10efa1cd42e385c912d630842c185050a122e144658e951dfa05541b58be71ecd1f2e01381010f95248606a8c5c8f970af4013873500a208d43e889fb0712340c566910311821ef45e28bc919ce36746a588871c8a0d8c25f85fd123214fc60c471790ce2622331c1c104be0cfa2eac25b067d136e32e8470899719242bc43c1872a340a15ec48f17a228ec1c790c684cf148c2ea42658e3e1c5c5c84227981240a2112c2bd21c61bba0f9c741111e171c2c28e111ee2357a028c66300a1072619c81f280a307240288225044e29143e981a12042))) (q (q (ReplayFast.packedGroup 6 0xab204bc48d009206f42ba81f50e6a223c00e8051006e282c2f28bc5179e2f246ce8d251be223bc1b388a7115a2ab41f180b31ab60f5c82687750695007602481bd0aea135c2ea801d012e02946bb8d0d021e21c42eb864905f1007602481bd0aea07d40288037141600747bb811f02463b9c0b3888f0342031c4778d8f0bc9175626b88e50ba900760de81a3003a066a2f2ca0b0db63e743bf862c803b007424680c703ea223c02481bd0aea014401b8a0b02de1dfc71b40c7891a06f40248575003a135c45085d50c920294028877f03ea1cd444780c70db604dc2f58bc50336339c52e45d5837a05bc6d48339067608d46bb90ff1049031e0288049037a15d40fa86db178a367400e8735006e282c45588a50166014402481bd0aea07d436d8bcf1a4a2f146ce8735111e00dc5058ccd1872031c1218241131626ba2a2c93112c5031e0fa8051037a00dc5058c5f07ad007624681bd0c4e0be445288ab00a201242ba81f50e72031c5e78d25178a367400e80370efe282c55683e311da0f5a265cca1170208fc121859321c226e21ebc9b3135e240447e8ccd1abe090422f82b085f3031c5e48df100a206f401b81f514160be447740c7837a01242ba80510c4e1dfc06381f485f300740288049037a15d4313877f03ea123436d82f91792352c2fe42f983ea21f444481bd057e189c29a87ed1646333455e85330a6e0074024857500a241fc01b877f14161b6c5e78bc9178e34946a589ef076217ec4dc8b410e0100760de80490aea014415f907f006e189c3bf812309ae07d4505813702a605340cd80671aee0cec43890570fee123436d8bc517922f1c1818cb11be22fd44f785330a6a23bc2b7887d13721fb4394801d14c501260fa8051037a00dc26580491eb2291c065863d00a206f401b81f5099601247ac8a470196190c1eb88af0f1e282c44788ef17f62fe45fe8ce71bee36ac74282f90a8a03947bb811f00761d047a68ab30a6a2f5c53082a317bd15166ce81bd03ea014401b848d033604dc68685fd0bf6004429b85331ab6226a17ccce700a21e3c0fa81bd006e019c6bb80b7091a1d0415a815305f217d42b685690b021adc68a42f982a61d0467385e50a663bb468a85c0856b17f42fd85370a66160468a8ab30ade03f4361889a8197175c2a9810f1aed012626583d7115e01443c781f5037a00dc50584c3072a340c02489dd18aa37c4065910b037a18f422d40cb87ae22bc0fa8051037a00dc50584c30f1e01244ee8c571b9e132c063c6db0919012602883d702ae130c457878f0092316462a8d251a9617ec06380c90561031e02881bd006e07d41eb88af009231546f8865b0f1e055c6a585fb0bfa316453a897912ee25ec26184cb14160ad4065836d102a031c65042b5961e031e5c0910b0b2501260fa897712f601440de803707ae132c1ca8157098622bc3c78a0b21462f5c493892b0a8a2e6c6fb8d2514ea2fe432d8ccd0fda2af45328b110092079c17c82b506da031c19a404983ea25dc02881bd006e0f5c457878f1416428c49385451bee2fe432d87ed1622333456a8bc3173629d4692897912f6132c1ca8d0302ae130c01d80051eee0cd40d1836d00920ad44778257111e1b6c31e454580a206f401b83d7115e1e3c0fa8a0b214624ac49384c317ae25e44bb897b09960e540ab85fd0bf61514560804d16322c543b18bf90baa196c0f38ca1056a2e0447780c9111e164a2a2c1f512f201440de803712ee0f5c457878f1416428c597892709862f5c1ca8d0308962dbc3f686570fee222432d8bfb180a34942ea85450a1620041688ffe809b299458880cb06da013417c40cb81960cd232dca0b111223ba2eac05107ae055c261878f00960aca265c38f00a206f426585d70742112c68181a102ce3434017802d105d14ee0de85d71cd2059c70f44cb874206f40fa80510896340c2658eb51e7e14047c38db6899706f4681844b03ea22441eb88af00a200dc5058a470fb6190c31e82bd047204043a081d111de2fec5fc8ce71b3a298448d8ab3123214d449382f31761119e22581bd03ea119c02843d783ea01440de803707ae112c68184cb0a7641243188a4708cf3ad428089bb08ce128a29dc38f09970f5c0fa81bd0c4e223c028803714163da431884cb148e2f2482d8df1116223ba1ebc1f500a206f401b83a11ed218c452383d6899706f431381f500a218b4318907f0f0243b222dc1bd0847048c0d141f583ea108c1c4848e83eb108c02881f5124600f20fac1bd1a06108c7ef8051147a07d4280849109163c1451f894d1c2a0a3c0cd44239fd201440de901f13ea29ac51e87810baa41fc211845b11de300c6e787c488b7108c0de901f147a01442ea907f09963f7c23f8fe90f0229ac4fa853b08de04dc68681610022349c65e8649038e07443e28bcf179234946a582ad0bf62f7c38380c910ba14dc22d41c7837a340c02880371a3e08e40e390011dc20f1434f8e5e88df06f46818051006e100c0d086490246044481e904305fe21343f9881908dd14ee0de8d0300a200dc313816f112614ec20144238baa01440de901f14d6132c6818fe9147a27d401b88a1114622bc454862702de100c32d8423112614ee7bb82ff0a75196e08f810d1c3e184e17f9078884706f40b7840301ca340c824862700a241fc39b8cc1178a) (ReplayFast.packedGroup 6 0x6440a0813b02920e4c5e48bf5178a367465883cb17d240545568bff1fee09fc1f1863b14c6357c2318249135e202478f85390ad923ee07b848c90db21ac715803c90d70e5c00e481f874a33f240dc78f19d5200668684028fdf1d04141441b812207ac11c43cb8796107c20e841b0fa30ebc1d2803288370f2c20d841f19f91f2e0728283022513360be88d720bd0f2e1e583c7081a00742128421099a1f2c67e801d0cee1cd44478a111ac226ca3e5cf010ed3237428044cd803a10941e3840d0f9623742668ee10a01133600e8421084a33f4206801d084a1f2c46e84210a020f1c2668769111e27e44588e9b21f51f2e00e842508421da433b803d1422223c3e38cb721f51eae1cd8cfc8ed31c8c39a874111ba3ad43b48145073608623b4c8dd1d6a00dc318832c8ecb141c40047079962339c13f85c30e0e09623a5c9dd101e276a2c7c07d10d509463298911180e2d6c4f88cd912fe163c1288ba68e3712d473f46f3931a35346bc8d19060b27ac85d8381127624fc182406b81e601aa378c41d0822209a376ce5d1b2d1b8e5938b4b098d1b5613e820b05591b361d58d528d9734646f446a385ca4312342c8ab114a3332084c33b021119de36686cb045e354c1d58d728c6f18b41d58399014e33921becb65177e0df428d4437886e3c12117c6cd045e27b42268d9f074211ea2eaca11218d08be6cf8e6d074208bc36688e31bf908be6cf8e6d072a17543428d9f0cee28443658e6d0d5e18dc457877d0db60eb45e48d4b1be223bc4478123045d1a166cf8e8d1cd919de73683e51b3d19d640982d28b2717d42fe80c50b25198e05f85928c6f1b2c7368d9f0baa0eb415f45e589b21eb458d45d59cda0e846cf457991562294650422f8c72067c1178d0c8a7722bc3be8a05111221f466683df1836202429d8bc31b56275c6a089dc8aeb17847fc453b8ee21c9c3e144c98efa1902251cf2b1e6a1b443a3446f90da311c60c446780da01e444d445b80da1bca225c6b714c239ea21ac5850b85101e15f832b074218b412943c181fe03bc662437d834e1bea1a5c40710520c1a195c2bf19f6029c316838f20910c2e267837f07f2140215fc32b0c5a3dd408d89871fdd094e5358e4e846b1534100422f8c7234b4291819d0afa04dc4cb41f5824218e40d140d783ae2f3c0c98bc519ce1b340858253043a109478e85c8806f00dc246838f007900de0ab801d006e019c6cc802714d6191c66a88a103ea0234830809909d2029c67e8b791c3e1e3c248819f091222444fb80d7045e1c8c3f0829315860732117c01d0d9e3bfc29a853718b6311c5c58d4b17ea3db47a641f5871212320e3c8dd0dd21f920deca310ce906662c087850bf5025e04390390ada15bc29a85051d1e09841538b2d0842088201bc0371b32191a01bc037023e068a028c7470dce1d5c36887e30d463bea024c1191c2a067201bc389034238540d081a31c3e016c08f8fd9063a1224372401d80a206f401b801d14d600f43238cd5009206647d38ea1012e39a40e381a31c3e016402e81f5123a112c5ac41f58c6e1bac3738c2e838f029448e8d02833307d4024889100a2007453581bd007a191c66a8037033227dc0e34049803a06f488680492211066600e805114d606f401e864719aa0664250910903e30e2446b4199803a06f40288a6b007a191c66a8199221a071e8338f888333007401381f50e82014453581bd007a191c66a88a1006e1e3c024810103323b1c2eb8c4d038e019c6bb808b11a602dc069822f0a023cfc2528ee107b208d43578e6503e2377a11ac7411f8614144658c5118a631546d58ce71d0a352c33b82b4845f0074028803d037a191c535883f19aa206411a843509920c141bf41c780a206f401b801d004e07d47638c4d007a191c2eb878f14d6335445081a1026e059c686837d005a140420681c704661abc5ba8cf30df223fc77e8ef1172a1fac101c9ef1781071e21a8051003a00f40de864714d608bc10186591fe90666028801d007a06f432383890896340c71681a3051e10047d9404980a2007453581bd007a191c66a8f590fde01242258d0321fe068a024c1bd00a20074535803d0c8e335440c803710a2029437581a103463d5c33d401d803a0e3c0e381f5003a0664448804900a206f401b8a0b0742119c2258d0314621ce43bf89bb0db6128c5e28bcf17922f1c1e18d9d1a4a352c6f889ef112e0c2c15f846f20fe23bc09b88ab114a0f5c2658c5e861732c4075889102020bc4141803b1e61071e0cc801d009207d40de8051071e0e8426b88e502de112c6818da91f0e11a42514199861614ec0de801d038e05bc1d0844b0332100a15eca0b135232344ba8966838f014402481bd06163e9c518801d06960afc09083a10896340c15e84031a1a11f46da81c70d421d2a1a5c04906163e9c518853b003a19241d081bd014a14ec2bc82bc86170e3c00e42f991f22594057830b104e15bc2828656818f1e2c55b40979e263e9436a8746803b123400e81bd012e3da402880490aea1dfc0fa86db179237c41e0801d037a025c7b488b303ea014401b8a0b2216116a04bc01d009206f42ba81f500a200dc50580970c4e18e43bf88b302ae41fc24687390bca2f3c5e48bc71a4a352c6f889ef1f7217f4477865b0a6e14d443e87ed155a132c56083e303ce)) (q (ReplayFast.packedGroup 6 0x57c15c40e7804e0e640568027074a048c50980e7037104d63138df51ce9039e20a80ad01e2189c01390bf0cee039c79e8bc917ea37c45e28d9d196222bc3be806709d202dc09a8739013e062e39c867711de0c0c2b788890a6a14dc7e28d7a826b13a419d812302d6120465690ca81e318f43da8625011a40f2073c4e702d6250c8648da8815b009c1cd8c350a76105401390c70d02282c61a801d082a14ec34086cf004e135486382fb01060e9c65587cf14622ab427f83e303f60e1c09b817702e23024351800f1b9a004417280ad09f21fcc6028bfd1daa064c74281910ada1ee407385370bba38442d58abd0df207a412a40ad804e22bc367808311de196c43e80ad03222a8454f8aa31b3a36ac6e18e8513de414c2b68cd1026a328439781ee815b009c45788ef10fa196c0c580e701e202b46508b8116ca0a1c29b8c751dfe2dc43c18df70cc617e2056c027115e249c668853516e22fd477f8df718521e243c185f912b623fc05641fb8f9e13fc5568cab09aa188c0be842118ca0dfc0fb81fb063a0d5c4278c868d03135422687688bab22243404575927a357a29dc027073630d400e8083045e0bec20a8027218e175439c8aa9074e2f145e78bc917862f1c6558cb11b3a064c6f88bf51b5627bc7fb853b20a615b42ba8cd10f7204d44e4865b11de21f465089b916ca194c28e49c9804e23b445289b311fa296a09ac027013e22bc32d8a5b026915d6013801d045e431c5548bc917ea15b45e389ef178636ac6f88bcf03262f146ce87390baa02447fc8575013e22843fb88ef026a23fc4d08eb716ba2d6c7b989270ee6275a09ac95b135a318440989c9026914ee20a8c3505f6009c00e90c7074e32ac2ea822f108215d429d902296833c6486f453b915e2aa45e28d9d0e72027c6588ff717922fd46f8808311de15b43dc88890a6a14dc29d8ca117fe039c6624b1b91ca05f43654b19906a35342d346a3863a1a8c1c34acd8de21fb22aaccc5166902464728ff880cb05dc17f8acd05fe07ac0bb809100ca3d8440e8554850b0a141194b1588a62ada566c445156e26dc2294ab7887211141e24415804e0eac20a4aaf936626bc38288f8864305ac0dc83211aed2a262998535126d29966a685aa94bb188c6cd47b38a6a333220ac4151f7510de21b850086d7135c51b836b1e091e9612084bd056110560138395082a009c5f283a10c7a007409181a3033e00a42928dcd0edb13e476b472784862e82336c2651b1910863348e04882b0074013822f082a19b41ca84208cdb009c5088087085a2f943138fbf0efe2f245e3904f16d62fd44f785330a6a15bc4b28021173a1ecc43e88a50e4e3562210c01d082a009c508822f010e2f94313877f0f8a413c5e28bcf17922f0c29985350a6e32c46ce819317ea09bc2b7842111c63ccc3af8739004e284439988891d25108650887c5178636ac5e48df1179e064c45788ef10fa222429d8ccd0cda306c11189370842275c4bd8d5e861705ac26a848d1e8236fc1fc830b160621cc7d04415804e284400e822f010e0eb41d083950c4e13540b58415085a1e945648dc3159637c45fa8bc7185615b43e3876d12ca269c2f688ee8f4b10b40138a11010e088c11081d1059a1dbc3b68351209e2f245e3869307e614dc5fa89ef03d215bc67a8323157200843d244159422007411780871e92238c3be88af1e7a413c5e78bc90a6614d429b81931be22fd4477856f10fa222429d87ed0cda2b04111821d082a07a22c8c42d015e25a41114029833e068c0148d0c89f31d3c3a18757109e009c27c8f290b2229741d384d508f637ec5564a5d8c7a2ee22c8c027075e16424ddc66f21bd13e627c85908c0b261c2918d0d0339164631e8627004e067c83981a302c237341d085d906b6353483144f98eae1d5442786890e9e1d0c391802701ea26ec56f8ae115c6370c74289ef1b12312461a801d074e0eb423d8aad022e0d6c6558cb907c62114724831f1a9a0c744ff809f08ca13e468886cf0ade1f642b68191214a051c09c8b2d1bfe2e0428681a70b2218145df49bb8eae1d5442786890e46009c1d780f51a7a0a0c1ae801d035606a45df8b2d07c620ca4cbc27f050634f45e5497f8c42176a49ec8a31152333249dc93b127a155a4b9c33b062e3b2a4b8c3af00391c0e17f90c91d9513d6141827d017611743818916854b1ce427a82a5003a28543e38bc51962062c14144f58e722b146e18cb1178e2aa401380f705050a9639c821d09ea0a9414b8cb30f7d13d60c58223026e1ce41418cb1178a2aa43e38ecf004e13d44fd863b11aa33f48068de7073e353214bc0f5052e09ea2eaca1d0ba925a678e866d1c11259e3af826f104d25363ce86270c621f8c3f0894d192e2a3c34f898d197525363398627003a101c3b5865d0e221c3c37b8cbb0c36185449d8f1484cb2e4413284791b71250615582af02a61e2c68b42c194723bbc64b82c092272cb448b81050b0a43a2436ca09096a35fa31dc38d045321b41cb822913ea27ec50684d9155a24fc31d8d711c7d18ee11489fb141a2a443258d72845321ac682873510d619dc3e38bcf1daa0e5c47d819106c60e4c09d81410c7629045178cfb178a339c39a8c21178636ac5e48bf50cee163c2b78cc50a0a3d44114463b90d619dc436839711f61cd43e38bcf1daa) (ReplayFast.packedGroup 6 0x3a144f78c031a7a42942b6865b11de21f480384cb1a7a357c5968ccd03de14f429c89968a0722847a981fb91461b3c50580f5010606445508a9f154632c47338dc313de34f4852900703f6132e25e82410556082413c4341822e0d02224c0ad05f603d408b801d004e08bc1fbcaa90e722f145e78cb11daa3fdc13f82830fb206a454183e3155907ee3678a0b01ea020c0c881fb154613044e989ef1abe256c47e893c83f7228c3678a0b01ea020c0c88a9f1546399c74289ef154a414c80384191abe24f447e850b1da1077600e8419084a2c9c79c4117804e0e940138399015a30d40918415089235e401381fb1432189c24183c51cba17340ee863d0eaa3b5c2ed84cb07ee13dc25284b70a0623841738529022e003a281c3810592348c53243f783f6077461a8123082a18f42eb86cf08921d542ed857f1dae140c6bc8483078a39740138627015a2d3c5a98df71d0a15bc0338ff3026e34340b082e50a520c743f983f7108e22bc7e544cb811a059c7f941dd804e105461a81fb0892048c2e680ad09962864313877f0d921f145e28bcf17922f1c65881931a72352c6f88bf513de147447784f7194a258c25284a90ff2077474890ab026a2ffc3948355026e05340cd80671f690d562fd85fd10ba42720eecd7909060f1472e8d03156e07741aa90a88b9b35e424183c51cba10342158d0303ba4104172884d1032343440e8ecb16060cec20089508a3b1dfc50c86c90f8a2f245fa8bcf1a7234940c98d7909060f1472e83e3114222ac4578d190d960b2409b8d0d09d2004417281dd08562524748835109ee14740d48905043e1a140eb8c1b127114765418d091219132e59e8449804e0e940138399186a112420a853a889330d409181fb015a1054013851d08920e642d5444983f6147420980270d9230d431380ad0efe28643e28bc713de09545e48bf51be22f146588a4d0e721734477865b10fa11240a68153099617746668d5f017b09041ae80bd04f91776364853519a2006464144cb9cea43e2224c027186a189c056877f03f6286436487c5179237c42e688ef10fa196c28e84f1178636ac5e389ef04aa11246a58bcf1a4a17f415885350995173639c81fb0a3a104c01380ad186a189c3bf8a190d921f145e48bf5179e34945e28d9d11da229445583d70be2320c18180191391147601381fb0d9230d431380ad0efe28643e28bc713de09545e48bf51be22f3c69c84f7064633d425784a91abe2d8c34288ef10fa333429a8cd11906006428e45ab881a10ac6818801001213ce17281c1105d112650c84b7115e277c4ee88c90cb613ca0fdc027074a07ea1b8c1d300e214dc53d434382420d0a0fdcc35082a009c091839903f60d1c2418ca7078a0dc472e90cb06aa3b2c224863d0eaa3402224cc350c4e02b420a8123004e0e640fd834709060f1472e8ca706e2432c1aa8ecb12861e3c503837f094a112459e83e300660cfc5e788551a72019c27b841d004e02b419f8bc917ea37c45e28cb1178619dc4778e9106061ee42b785350ff61cca0fdc027073210540fd85ab1286111c6538d190672327a2d5c415186a048c013839912860dc458c86ca86e3048c686809906e107ee0138a13073202b461a80330c4e10540fd833f0a77048c1a141fb986a189c056878f004e22bc25b8a13179e2f245e18d391a9636ac27b89dd082210744bd8b2d164e2e0460a81fa868718f4839433f8efe19dc3e241fb986a189c0568027096e22bc3c789df13ba25dc4bc8a890b2506262228e7281e320246af81ab067d039e4708d190312060419d80db0592322c72e87f50b9a0f1205ccd191b522c0c1a1882c815b009c05c80ad1246431a056c027082a02b405c80f101ce285c00e822f0c4e16ac459838f02461f3c2468a471d9e2f345e28bc9178e222443e8cb11be22fd44f781fb00ce14ec3dc8cd10ee226e22d5c027082a02b405c80f101ce285c00e822f0c4e13542d588910bba1ce47678bcd178a2f2445088ab196236745fa8b6901f640f44e48e6f037117760b584d501e2009c0908eb50372291c6df84e91cba096c76989e1059516ae0b584d5024632ac0dc837f067613a2073c415015a02e401380e7071e408c80e80f11422189c3be88b3003a08bc2468aa9178636ac25d8739178a367404f8bc917ea37c46a58cb102463a4455683e30a76066c09b86ef1f7217ec0088a95026a0a0a29dca1100ce13a405b818a81cf105405680b901e2009c226901d14220074117862709aa05ac0738f4111c62aa44578bc91be20a1c44888ee88432b546068b40850f009c655838681cf11347a088e309aa123423e84891a5d02e605c80ad0c4e10540138399074a0d1c0b581230842120c4db8de9078a39741bf833b09d20e1c470904107f6201440180e7059e0f544f389e10eb62702073c26b0e3a1d242ee40b9815a1054078802701ce284c0568627082a29343648287073210ac1d284210e722aa467c8d3b178a2f3c5e48bc7094a24946588d9d0326352c6f88bf513de42ac12a8cf506463a4405c88ef135e2284457897513d502e639c802711da21f42408f930c4e39d409a80b9017e1dc484e85f889030fbc6af8b27199a2d2c49384c68843048c0b5819b1b2e13a472e8d4505190a1e0568415004e340c1cc83a5024606e212ac901083e32920fdc19b0dde)))) (q (q (q (ReplayFast.packedGroup 6 0x1344214385908623821b5c0d9004e00a450b836b070a1dfc262801d045e0cfc5e28bcf17922f1c65881931a9637c44f784d3085a0e544b2844909da11fc477813584de042c1108223214a1fe40e981a70cce04d488944ed898a0dac01384d3072a013431c80d9005222bc26b84ed02c234343028837009a18e45d28b7689db013431c8027033a21c44c344d3809a0dac31c80a70345010e1a8896510261a4c3fc8cc9000a010c7da44cb804e00a450b80d9003a0cfc5e48d4b0efe22cc2fd8df111de21742fe8bcf1a4a12e45e389ef091e00a42128419104e009c50b865b0ece1fb437c853f1026295a262c04d06d618e401383ab073241ca0e3c26f038d0e16078836b804e0eb40148027186a0e6c24784c5069f32ac0268ccf1f15039e07386ca84d30cec135422792e2009a0e3c10b127105ee21c8d9681b3009c31383ad009a071c06c8c09011e1934026854d0c4e18840138619073605ea06cc1c7009a193406c41c7809a188431380270052071c604854d03fe023c30c8db1044e35f434d82690dea25c2134c04d189d089e026854d012a1884313857d0932147c6c081450f5107fe0bd814502f1071e06c808f01c30134310862712fe176428f85230a4217840a287a902e636c42a5854d0b95036602680d917da0134310862701c217642ed851f0a462f8c3d482271a0e1f5a06cc627004e0e6c047812b01b2013431085db0b361d8206cc04d2171023e0268bec805300a402684ed004d00a61a780d9009a023c3748635038e213c2ad802909f107266d58e671836357c120897b055e075c6ae40ad8982357a047c02701b2023c5088a0506d5023e06c808f091e02b4013408f804e023c056c3a10159023e1a7804d0c72048c04781c911c2148435641c981b2023c47184d7069e112439c81ff003a189c19f8bc51b3a01341c2885f155a121c36b893f0aa227aa047c0d9069e07fc00e8627067e023c09b804d024618e40cf408f869e189c01388af009a354c0918bc91a962f3c692844903fe1dfc31c85fb0afe132c6968987011e343419d80e3047a0ac425281c904d21c4c2ed44cb869e048c0268639033a058430285d888ff013431c862700ce049e0ce813702c217ec30281268893013431c911f157607d220acf030a01024e02686350eae024a1a7c027075a02b21a0cce10f8d07fe013804d01e2045e1d68d5281e301340ff40d9804e0eac056cd53009b009c026838f082a03641a08415022e03c40568fe28317135c825847f031502b601380ad022e007406c86270892285c19f8bc31b562f246f88d4b178a32c43bf804d115e23bc4468881069e132c5ff87291d2a2e1473f83510b2612f45c08b348997045c0788490889303c408b836b01b2189c08b801d045e02b40138f3d17922fd46f88d4b178a32c44578a0501e228dc799877f009a3a44477888d11020d3c5ff8729170a2f7c1818593029a01f478d40f1809a009c1c7841501b203c41a0c63d20e640f404681fd82ce0682078c117003a03c4367802714160364313804d112202b419f8bc5179232c46ce8df117ea23bc74888a1115e135c0fe873901f603ac44b82d3998a15e20fec04d022e105401381ef9b7e0f0c72e818b8fe63752078c117082a036422680f10c7a23748398501207a3b8404682ff1c3503c608b80d90c4e0134448801d015a009c1178a11067e2f145e48cb11b3a37c407884d711c63ccc39c80fb01d626cc4d788ef12ea1ce4508833f17922fd45e78d25178a32c445088a512de1a943d886f91d22331461d857913162424120845f06ba1f5486d40f1804e02b406c8627022e0074508833f179237c4026889101b722bc47740d99c26013608b848f01e2189c01381ef116602b408b8415006e055c00e8aad0866013426980d9031628c428040d9809a105408b9022809b01340fe80f1024618f40cf8627015a07bc0d18f2f01b2036c1ad85db0bb21d3c405404d822e2ab41f180ad01e2189c20a81ef006e048c00e8027009a18f446e884520a2176a026c78f13f2130c45981570db61ce45e28bcf17922f0c6ce8d2514ea352c6d5809f09723fb440d8bdf13be14d4026428d94620cf20c5c6cf14161dfc36d8739179a2f145e48bc7111221f46588d4b1be22fd44f780c70bfa17ec748853513721fb44cb858d14c6004c0c541fd822e0074367802701e2189c056878f03de130c01b88b302ae1b6c5e68bc5179e2f245e1888910fa34946a58bf51b56232c158881b1d2206ac59c850d047e29fa026c937009a307a0f7c415022e32ac0788123155a133c219907310aa13a40cb828c81e3009c1cd8117091e045c00e8083015a009c1a0814708920bec07a819115422a8c6588dc31d0a27bc69e8aad07c607bc43d81fd14161b3c66890530f723a448528985132e03c413c827716c6069c60e8eb707d507f620a81170866133c655801d015a210449f905503fa397a0f7c0f5028e020c0c88aa1196234f452f8c03153e36ac6fb89f9115e1e3c5ef80c703de14d429b89970e7e0b4c4eb89a511dd0d0620a8117195611243118aad08f6133c1a08a3111ca34a47c5887706ae369c4cd4341882a045c55684cf07c6121c01384490682188c05682fb1956007428181ef026e31946f4837f0bc20d5c402876c83df1b3c50580f5010606445508a9f1546297c6588e671b86) (ReplayFast.packedGroup 6 0x240918029809a010c31a8b2a8013023c013800901c2051c07a878f186a00740788bfb180a2fe45fe8cb11daa37dc6d589ef1eb606445828075025a002469e808f0f1e009c457802913fe013462189970e7e2e8c4eb89a312b903c6013808f115e00a432d8c35003a1e3c00480f5028e27fc477887d01e206445508a9f154632c46ce8df71b5627bc69e8171124e24a41aa8ca104ee29c20b8c9d713be25ec4d289a10982318435d8a5681e3023c0a3800901ea1e3c61a801d004e21f4457802913fe01d4034812d02e224040d481cd01e225746788282839b023c0048029009a009c49389291942332413b899717be05ce6a58ae082e3023c3c7812d004e21f4457802913fe00240b88a8302e603c413f8adb15be399c4f782ad041e258a078c9a7134a03c20b9c08f0f1e002401489271252048465084bd04ee3f220b8c08f0f1e009c457802913fe0024260892b0a5a42644ef412d801200a421284190426083454190b504f104864938bd881e3411c4ae40e1804e30d41d684d500860134220808f004e32ac27f8171070d02860268cab093235347a28380811f189c5f2808e812b082c1574093821638f4621408f812a189c00480a1008601340478ca30f221d0c0788121025a024a050c08f0086013465187430b2e02840478043009a328c3c8874301e234442b888d305d9025602680430c6a023c65187430f2203c42cb84cb04ce05ca047c04d008618d40478095109e1e5c2a48a69205607340708816839b013402186350ba60efa0dbc21b043a060e59a86bb177d02563138e13012905fe14e829f119505e610a8213178104ae15689d50555049e69e8ce3216d0286021804d208a17842cc4095812a0282090c59700861d0c313804d0c6a30242a683cd0c2a07fc27c409382fe024a08ec139186502560478627009a010c31a8c09012a15342cc81791b6212640ff88d88127010c0268ca30e8603c42cb863506d50026013800901260eb4090409380861d5c02686350126049c08e82fb089200dc60b8f28823b024c0218757009a18d460b889e8127009c0048043009a047409381bd012606dc1d68448824f009c1d580088127010c3ab804d0c6a024c3ee8ca30dba289c1ec8c27039904760048be50c4d03c60268043024d0026013800902420e9c0954009823a010c02681bd01e200240c181b7828a00da0c1c043004e0d0c1d3811d091905e602680430c6a1e4444f854d1946147c2be411d804e0e640218027075e0d0a078c08f00861d5c23f40e3870a1b2a050c043009a181a004c02700120e9c0784009891a010c02686351ef604ac0bc84a3023a1d5c014802703ea1f74651825f144e02842498b3d1f6e290c004800b03061e9a050c04d00861d5c31a84a3025607d43ee8ca304be06dc0508d111c860cec2cf80e283eb013402186350052009c3d08f291486409a0dbc12b008604743ab804d0c6a00a43ee8ca304be289c2498d97040a3edc72e8d5082f3010c3ab804d0c6a29743348ca30b2e06dc3ae854d02f236c20dbc04d00861d5c52e8127836e328a08ec04d13ca089c0fa4093809a010c375875701262972021c02700860e840218027071e134c026834f024e0a1c08e903d1a1a0bfc4219054850f049c27684d30c4e1dfc143804d014e11241a780270052285c19f8bc91a9618e40ce813702c23434302801107ae117c2bf85fb1142412c24c88791f15117e02686390bb10f5e3bf834f004e00a450b833f1792352c5e78d25178a367465886770086224439c834101d626cc44b89010a5a117c0ee83d70bf617f4382886710190f5e39c80431122009c0148a17067e2f3c6928bc51b3a1dfc45288ab07ae0fbc1a8412789da134c3138287009a11240138029142e0cfc5e18dab179237c46a58bc51962010c457812701ca047481e8d0d05fe12641c388ef10ae12944468e7f17fe1ca474a41278c4e009c45784ed0efe01340538639024d140e6aa85fa89f3411446f44ed81e2134e709804289970134310836b8c360dac6d84177812a153c17f81770ac1131643a89f288ff01344bf436b8c1e17fa1a7c027074a010a175c4ab104d0a1e013804301b30e9400e4043804e010c09183ad004e00a450b80d906d600740218123050e0cfc5e48d4b0efe0d3c75181470bfa03945e78ed5032201d45e389ef1be234945e28cb1052a08bc604803b025623bc42e8721041a081c4b2827b0df61fe4175434f804e010c09180d906d60e6c45088af069d0a1e0218123004e0e6c143436b808630d409142879812013404a82ff02ee386c09ad05f136e35ac1bf4043809a0364276801d050e1dfc09a815706d622840138029142e08bc3e28bc91a9617f420586390bf615fc2ec851f0bb62f3c692803709722f1c4f78df1032623bc265885d00850a1e09a840b01e104d6276801d045e0dac45080d9004e00a450b8287085a13143bf87c5075a2f145e78bc9178e112465881931a9637c44f7847f11de04d44b244c5804e0eb4078428789da41641b584d301b20a1c0a384ed003a08bc01384c511c23cf45e78ed509f2019c0c880f5091913e62768027195600a4026831d05c63b8428b8500850f0dac26288e109da036482c84d519560134013828702e305dc0b88d110d4513b601383ab186a0dac013839909a7013431c80a71fe60de48488d0c898b)) (q (ReplayFast.packedGroup 6 0x12ac04780e50e8231340c88aa1153e2a8c76a8cb11b3a37dc4f787ef04fe00a400081cb165a2c9c55f8afd03ca0bd453084230491072e00484b109561d0462683cf039626b42c289cd139e17ea000c0090e8232c413f8d9d000200140e589130ca642320e5c0090e82378c0da83cf11063a942ce8e950d6e257a014c00915463a146e187410d9e429466886d9005106ce00482fb011e03943a08c4d02620e140d9806700da01e40c6829b081a0f2c2098f61025a0bbc11b89b703961be40c383d9051e215c11d81d10d5e0d0c139824515c22b945c5842308161fb2122c00900f21d0462687ef04fe38bc1b5897b048a26b422d8c4519420d1629a892717650d0e00488bb0fda298c4138585048a0d0a11bc009011e0bec09881b300ce039414d840d025a0bbc1c28f6108260f2c03c806d0e8231341a28273062a220c11b8ae115ca2e2c1df842303961fb437c840b94c6089c21a4237801201e4036808f01ca0e143a087ef04fe08dc6188c510ca623fc6ce8e77122504b6820831d1bba380c09643bf85de397421183c50fda116441342378012023c072806d0e820c544418079070a31343f7827f0ce230c43c186c311fe0dac4bd824513b2116c11b436b801204844898c2312b50d1600480e5114222ec45a83cd0fda19ec5608a63104e2dd40f28585048a1be41a1c27f15b62b84174c3431716170a14dc00900f201b41c28741189a13dc5a88b4f16a632c46738d9d1bee36ac4f787ef04fe0a6c1398ab3110619c43c183451c5e1b0c744429b80121d0445d88b50fda298c2c282470b86158c5e041b38012023c07282fb070a1d046268131077e26dc1e3840b032204dc0a1813d1db60bbc0d984f708260a6c56d8b71187e1fbc13f82e906d6194435b85331ad22c221b5c4130882092429a892706d631ba174c8bb116a32841aa824885370024209813d02861d046268dab05d210c418a888305362dcc22089dd13be25ec090444180121e0c2f78d150ad10a6e00484311b561d046588d9d04fe19c412485ef053510c66d5869114c10ba60a188bb116a17cc3f6882705d225ec4aa89da836700243a08c4d16a234e46588ce705e2108c3f788831e3e328456c8a630a1206cc38385c307760d546ca440b8012023c09889b701ca0e1422283c70e8231345508a9f1b123b546588d9d1b562d543f7827f09ee0694209840b1db60bbc2118c191e3e092441389290f122962211c8bb0a6a17a2124c0090e8224644418f1f1942209c4bd8249200626b2205c8d320c90efe004808f01ca0bec09883bf032204dc1ebcdcb079b37746d443bf8012023c07282fb070a1d040988aa1153e2a8c6c48cb11d0a2d543f7827f09ee06941e4823d081a0efc7948e55013608ea1dfc2cb172219ec0e886af16ea298437c8ba90add0e16004874101061b3c21584f716a22d4c5aa8cb119ce3a146c48ff719a206440a1813d1f2a3d3217dc39705f50d16004846706890bee1d182fa86d72f9c62a4355801214cc55f8cc503ca1424225434f9dca17da1a2cb850bf10d0e45d88b514c2089a18ac0091232149c55942fb811e049609281131c863b72174c009027a17ac2f88a630a12170c77a8566811f023c1cd8cfd00120ba417d831513ea0a2450090110c9617940c34315811e0e6c67e82e9011e0bec760838d090e3c042478149801203dc00e822f0e6e1f1c5e78ed5010606440a0813b06c605241b38bc713de2f0c6d58193178a339c31d8c21054a088481f8311145e35c43d68c7886231a4446587731a2d0bee047839b05d2023c522838d0f9d0bb65228be885d30e5c0474287810619dc11142778cee088c11082771e3a15ac0f442778446088478e86950acd099e3ac87e0844f002428385051a91085600489190e761f344ec8953135507f600485b70b722462047c08f03fa082e1d380f599fa3b140048891003a020c07c86cf01ea1cd47c88ef7178a2f3c5e48ce71daa2fd45a181910a120574102c0470ad9057600485c7018a2eec54d815d19a23d9a07ac009003a1b3c04184d5148a3ad42808d910e82103465c846b08d205c4102813701ea06445498cd0840b1edc1bf41fd8746023a0fac98d1a5507666d48b03068a20b20e6c3151d7e2ada0decca116b62afc60381e9076e0fcc71a41718cd205f4165412d87023b2c4db82e91c85048e171812c811f1a5c091808e825b26dc17382e51c86417c1bf88e10bc235344a741238012048c26a801d0d2e223c243812d1a9a0ce441a8cb9078a282c2468e5d01ee1d040b888a110320de44778bcd17f614046588a3104fe239c11e87c882e3002400e848d0e8203dc3678a0b010613544478de91ff204dc5c381911f22297c2808c0301b628c2096c35b05ca0c44721843106fd048e1d7869682233344710896481eb00a40c840f180121b3c2838cf51c423a72070c46f001100a60048aa11546339c6e1891b03b23d32013c56d16f62fd469c8c2909ee274c4b14009804e00241ca80e10052102c00440e1804e0e3c004404d9196010e3638bc08053013405380430c6a108a004c043009a00240de8027075600a2050c6850a8100a67f08029008614ea014c027074e009c0048c35009a0eb41c280a0801301340218635005200240138c350f5d023e1d790c6801301340218635001200a60148111207a261c0fe40099c26) (ReplayFast.packedGroup 6 0x8d630d82c71b62184411a4081873e13f4040862b04a616b41c98d4d1d61020627e801d085a192c2f9883b010229146b68cd50726380a040c5ad003a0204117836b09921df41c98bc5179e2f1c65a8d4d1daa064c4f789450c7a41ec0c88979094609c45d3465b8cba0802326cd5f19b2384455581d30c99196617f81128c9b086c83582208c9713f43258d6d0c99193e02c8c848c9b28bc836464b8c9613f400e85f3048a03dc117803d0b322f145e78cb119ce367476a864d112203ec2e985b1112e09fc5ff86230a36118c38480c91361193600e8a2f01ee405485788d519f616b40408d4d128a06420c0c8d503020cec06785cf06b60b9c07344c7898e1b8c5a58901176a26b43848e8a8c9713f4324c8cf0431190625284b716d118f633b8081044518ee46b817d107118e633b82208c6b0fbc4b146278bd20e1a311c7c719d208da2f0c5e10bd24102310c38106722ada30ece11157918561a2832f1941183e01e8ec48c0f28f475a45f38be60ea476185f28c0b06ac36382228bff1a146af45f39dc633ea2f4ce5d0a5735e45b043cb8fc61d1465140a98a5602a2004c3cb001117963f78008845308a400445dd91f60022035c06b00110f061e080088bb7244c00445d98e0e00222e9cb430011172e3b2800881af035c00442f985f20022264c4c9001106660cc8008826704cc0044097812e00222c7c58f00110ad615a80088b933f0400445c7a07200222e2cb470011170e58e80088b83304c00445bf91360022130c261001116f66a3800885e30bc400445bb910e0022006c00d001107ce0f98008826304c400443dd87ba00222dcc96b001116de6eb80088b6b22e400445b39c7200222d8cd4f0011138627080088b5f2a3c00445a98d7e00222cfd1290011166e7d880088b333e4400445978d660022189c3130011164e61080088b1b316c004458b951600222c4cc190011161e32080088b0b441c00445839e3e0022140c281001116065c380088ae33c5c004456b956600222b3cf670011158e77e80088ac33d34004455b9f8600222a8cc4d0011153e2d480088a97406c00445499d32002229fcc6b001102a605480088a7b193c004453b8c920022297c64b001114a63b580088a4f246c00444ef89de0022291cef900110a2614480088a433834004451f9b2a002228ece8f0011145e75280088a2b3a9c00440b381660022289cef7001114462d980088a1b16f400440f781ee002207cc0f90011142e2d780088a1316fc00445078b6e0022282c5bb001113fe39e800889f31cec00444ed8a0a0022269c5b50011132e2d88008898316e400444a38b02002223fc72d001111be395800881df03bc00440ed81da0022233c5890011117e2c2800881d303a4004444b8a220022224c507001111062c38008886b162c004440b8b06002207fc0ff001103f607e8008877f145400440f381e600221c2c50900110dd6289800882030404004436b8e6a00221aac73700110d3e44c8008868b222c004434391060022197c87f00110bee449800885d3170400442cf8b860022132c5c50011091e2e48008848b1d0400442378b8e00220facd150011079629780088367225400440e1911e0022000c001068e03840d8c4e5072e28e446a81f5030d0386004808f05f604c400083471472038425284b5107e0d5c24183c51cba23cc1c040e1872e002404782fb026200041a389b7090603841e28083087206c2070c009011e0bec0988001068e26dc51c84a101ca06cc27b8b51169e2d540708ce71b5636240c88137028604f46f488a11c0610c43fb8cb100122acc141827f039619f468a8bef0b86160c44e41cb8f061c244ee41b3868e26dc206842b16c206c672e81ed025a234c04d8f29059904be00486b70a661e241a740e180121cf4396813101ca2d3c5aa8d89032204dc0a1813d1bd22284218865714c60044097833b06fe39745b04001872e002417d808f001a03940708001145a1e8446a84e71a56212c49281b101061b3c2158385190a06cc1ba8ade8367002427387410fde09fc0d4823d08ba0b3c371813707da42240c841b184ca20c464740e180120bec047800d02fa235c334862f0c3a344c32c865d0d3a1dac6cd400180120bec3a0808f026203940d984f1095612c4000808300da01e40c680e1165a209c5938abf020a116c57e81e50b0a0bd48748c23064642343f78adb15ca29842118f1f0629038600487411202072c0048901096212ac3a087ef04fe06d40d880e10a6a249c4ae8c23185236746a589ad139e17f2070c00900da1d0462680e10b0a091c11b86b7125214cc4af8e070bf108de00483151d662022070c00900f201b422d8a63161e328478f832f01c106c6004806d01061d0462688bb116a27345d58ca1135a2ae422d8c47187e07942c2824705d1000600484b10956129404780e50e8231340988001026e050c09e81b1165a209c59383bd198a2bf4585801105ea0cbc097833b1b52228411b8ae115ca108c894423780122b5c3a08cc50a121c1c5c9827f1fee09641aa85810f060c542fa85351e3d06c60048741120206c40e5cadf15c627bc62489ad139625720d8c009026e12940478131078e37a44508901027a050c25884ab0e8203943f7827f036233147088a6316022b5417a82590caa3a9418a8c45068a3c7a000c0090962))) (q (q (ReplayFast.packedGroup 6 0x12a42968c6314a111066fb83bd165a3ed45f98bbf14fa066443288c2823b10ac00786cf010604c425b84a1028e1e3c0c88a9f1546399c6e18a6f154a04745cb43ad852e3f8c007808302620a5c51c84a1028e064454f8e670f1e1e940988297147212840078083028e064454f8e671546370c367878f1c9642945968e85154232c43dc856f0f3e13b423f8bbe852f003c0418131052e0dd4507842b075a28b42208147032236245aa844b089f12a427b444b82620a5c1ba842b001e020c1d68a2d0882051c0c88aa3141e09ea220c13109410eb6007808302620a5c1ba8a0f085612dc76c83ac886b2d5427b43ad82620a5c1ba800f141e10ac367808301260eb46e18e8513de09ec11182210ade15b44b183b903a63c744938546875b12dc1becb5309ed09ee00786cf0106370c4f7822112ca07544808cd9155609ea1baca6b1d690a5e00786cf010604c4122820b0c5e0a34507842b094228b425b84f716a22d4c6588dc306ba3f5413f428d94d620fa105c245001e1b3c041814703222a845518cb119ce370c742835d0b2642946688f6303f7357c4138ccd0b0606de205823682630ebc3d783af036e003c09880e5075a023a098c00f003a1b3c04181b70262038450583ad074e0e6c047828d1dce14f432586230b0215fc22741b792e20ebc0db84e1001e1b3c041813101c2282c1d690610a7a192c1b58d590c462f3c5e48581114215fc76a8bf51f1906de00783af0d9e020c09880e1141603dc1228513075a0e9c1cd81b703222a845518a5f19ce3a1460182370a7e15b447785e3102223120dbc4d7026e28945ea413183f6290c1d681b702620e6c007820b091904c60fd8a43003a0eb400781b7011e04c4054839b10660d6433541b7874e07ec521801d036e123213dc00f0d9e020c6e18e8513de088c2c78323037d07ee4b883af04f60eb40fd8be884f70eb400781fb011e0ebc107c1310f9d07ee0db83af07363ad20dbc00f0d9e020c0708a0b01ee09142ad8385036e07ec4778bfb180a32c46738ed506ba08dc3ec8191166a031466241fb801e038404186cf01ee09142ad83850a26228c4548ca1027e07ea0dbc00f01c2020c36780f7048a156c5058093036e23bc45188a9024e089a0dbc24501ee003c5fd8c0517fa32c46738ed513de0d7411b82470fb20cc4191896512c60e142918901125609ec2de908c83070b2c3278b9082ff339c2ec845f059d05e61418039048d050e1568e3b056504f609e845f0bed04ae26985f4822f26dc2f4845280d326dc313400f801e01a46b94081937e0cfa03ac9bf205901a608b800f8be6003c5078289141642bc763400f81020ebc1d385dd01020e9c1d7848d025636746738cb1001e18ac2f9808101c2091411b824700ea22a445180690caa194c4bc89a911fa0df465040698102003c03a88a3115217cc070812b19ce0914123823709fa32c41ae81430c5605e42ca8b7d17022ef459a83bf089617047888069012505e6122885a80eb02042f980e10256339c1228247046e13f4658835d1b3a003c31581790fd225dc22089a911fe19f47ad843500ea069c0c8817f04f505e604085f301c204ac6738245046e32c400784fd028618ac4778c0517fa3b540c989ef1eb605e423386fb034e17020bcc4fd010218ac7ad8143025632c42f980e119ce091411b824706ba003c0bc85950b822df403a81a706ea2ccc0eb81b682f3091409c823f032205e413d412b81020e9c1d7848d17f6003c2f9808101c204ac45188ee825717cc122800f010213f431580e1041e08dc5c78b8b15ca311c35188a902561e1c4bc8726825709141ae8c2302560a5c47e89a9138e256c4ae86c703050a5e1228aa11eb632847fb8cc4841f17cc27e8081001e0384093820e815b22a449e80ad18fd083e2bf85f3048a050c040862b09fa2f14325862915423d6c5628611001e0e6c1d380e10d4622a4095859516fa2e0c5de8bbb16220efc0088075034e0ccc123866703222e3c5c6861b15ca119444f82970cc206da095cc2315d22a8409c823f032204ac10786ad841a2f02351cbfb0d2f0384477469397f623ba2e0ca6316ce2e0c2e085948c2302043088143073642e20bfc29702fe3ea40db467d94be300c29f400f81020e6c1d383af0286184426b88e5207605d4688800f05ca19c6556866b8866427a0bac17510dd1706329846f12f21702333c17503fe003a27ec1430c2202041d783a7073605f485c84d51606322c8068d4d10861fd221ac977086a26a453184fc8cc703dc270414381020e9c33185f30cce17740a14667874e09142464143810219ac45783a70cc618ac2f980e111de2fec6028cb119ce3b54123823708be123433390b31f8a06440a18cc48ccf02042f980e1115e23bc5fd8ce7046e117c205824717fa27bc6028ed51b3a18ac338819100ea01a4333467188be102c04088af0be603844778bfd13de2fec6ce8cb10c56050c7fb866794c62d9c2a486668cd7198c04083a70bba17cc040862b0c22198c1d3828d0c962f246f88bcf1daa2f146ce8ce70cee0dac0708623048e23bc45585eb032201d403485490acd199e650851b124e19aa331c3af0101192e33b85988c7b0dac20b41cb89461e0c4bc81cb174118ae4b880808c230eb404044fd96ce3d52040c08119f508d638787130469094e4bb89790b29) (ReplayFast.packedGroup 6 0x108c37c8ccd0b0623e41138bae83c31e3c00e84b7141e25ec0f081ff169e30fc27b82650ec6315c4ed89dd12a622d428b89ad135613e40d98e9484cb0eec007807900da1e3c0a3801d096e29bc15881e7049618720ffc3b90776003c03c806d0f1e051c00e84b71cce36ac53782b1049633720f0c97b0772003c03c806d0f1e051c2998273125222ec4ed8c5918a631546928d4b056204f4230845b14c6167c57c8583089223f416c8bac8387117c007853304e604f445d8b930b063334673844904c90606007807900da1e3c0a3801d096e2d445a78ce71cce37dc6d58a6f056223240c081e715722b04003858308be04f42af82648303003c03c806d0caa14cc09e8e1c827f003c03c806d0f1e051c25b8a0f082624ac27b8b51169e339c7338dab14de0ac446489db03c225dc4bc82271c3a117c13289a5059d04e6035801d026200341d1811d91ae365c21c8e5d1bba3b2c33381ff013a13ca088c13f1a32138c0e184451b16062402f8714801b01ac00e83a9001a003c035801d14360d547ce8bcf1a72349476a8bc5196204c4088811d0a5e051c3bf9011032212dc7c7411d826201ac00e8111068e235c08e8a21202234641d186cb0c063ba208ec00f001a01ac00e8a1b06aa3e745e78ed50fb22f245fa8d39178a32c436484b709ee104c87c8079070a15ba088c00f001a01ac00e8a1b06aa3e745e78ed50fb22f245fa8d39178a36746738cb10d9234f42c9835d04fe08fc17883430222047427b8009082643e46af8079070a2dfc66682cf19a2165208ec23f001e1f64257829d032201e422d8a8318762212088c06b003a003450d800f06aa3e745e78bc519620d745e48bf51a721b2425b84f70012104c08e827b0add0036035801d075201ac00e8131001a0d1c088813911aa34640c08a391062061c4c6834d219d060646a801d068e039e41e80e6827304c40068111028e01ac00e8a39001e12dc3c783a3107e14ac1f18ddd0272107c0c08191153e2a8c7338dab1d0a29bc55282b11192090459681870d1e215c5df82271929060672e843900ce0c7447982e5147e0e0209cc06b003a12dc50181471b0a01ac00e800f096e280c1d1852b07c61e3c036807909ee2d3c5a98e6713de29bc72c800715720cc40f3411194721282006c06b003a04c450781110272051c006829107460602148c01d082600241228a0f001e06445508aa3196236747428d3d06ba09ec1de891f186e3a2a0c0c06b003a104c0048147048a04c4007806d00f204fc87c8a83094a2b6c56f8ae11f92399c7428b8b0f0a1e2c155856b0d6a3aac2c184ed0d861682006c01d0746051c00e800d032236245aa84f7094a04fa006c245003a003c0368079027e129468c84f7078e173c5a88b4f001a32c47298e670f9619443c58e59161104fe46a81871a9a36a485d8180827328b4250411180d6007409c83a3022104e600e84b7001e09145078551028e1e3c7e4824102720024209811d03222a8454f8ce71b5623240fd4139941e003c14d8d84822301ac00e84b7048a283c09881110012104c08e818710ae04e409f8b731962339c13f8d3d06ba0b3c11f8dc8827f0024122800f0ade247c36186b712aa1f344d68c4b187e3b545728dab032209fc14f89da8273007425b8245001e0e1413d824106ba25ec56d8ae1165236240c88139027e2c3c199427b801e13b41c28b2d211a04fc2f28f3b0321047600e8413001212dc1228a0f001e01b403c90f915062b6c5718e67189206347e48aa505561e340f38eab157223fc73b8b268223007425b8245141e003c27b8b5116a62d546588ce713de362413f8d3d0fb208fc178834306620c8c2918f11059d01ae08e80f901ee01ac59e8131007a10ac50d80f704f501ae035811d0752198a035c11d01ee03e4098837508562cf45078291145a12840888dc316a613dc215811d01f203dc59e8a0f0222370c5a9844f001e020c3678ac917ea33445658c2b095e2b740a3800f165a357c0358aff05ee0dc2088c1470522003c041842b141e03c407b80f301d21b3c111822103a601ac1be8b9516a6311422783ad120206bc0888a55194211bc42c819886fb003c36780831d0a27bc6688a4e85230a4425b8a0308560df21d6c22103aa1932148ca03085603dc07980e9001e1b3c0418dc31d0a088c085822104e2074c7088ab10ade1434282851103ea3c743c389791bc6082e3858c48823b04c408e8291023a0ea4105811d085a003c3678083026229ac14b814703222a8c76a8dc31d0a27bc08585c72066163c7488cd109da16fc22083ad0921110626b88d50a0236fc244848d07fa0fe46c989eb10ee11da1d6c42d0216088c13789f70f1e0f7c4b285911b7a11bc5cf420b823a0ea408e813114d60a5c1058ec2852f235c3178cd4823b04741d6829702623b7c01e43ad852e04c401e842b143609ee3258bcf178e34e4227827a852f04c401e842b1436003c04183551f3a2f145e78cb11daa064c0c891250c710476098800f0d9e020c14b8a39023a181c3ac842b068e0eb48088d190c5e051c0c88aa313de061c4c690d51c6627021d6c42b026228e40078083140612dc76c84a0823b04c414b8a39001e1b3c04183ad08560d1c08e88d520223464317814703222a7c5518e671b863a14852903f2156042c1108cd103aa074c2df8a830882)) (q (ReplayFast.packedGroup 6 0xf8c06080a9040a3312054cc0f1c8e2cb2047c00f003a01e4014867701062f3c76a80f703220a940d38bc917ea2f14673836b01c20e6c11b80c5040a160454c4079891a00a401e8ee3003a00a407b803d0cee0fdc007402980f20e4c0144079805200043d54047800233f2014c00111ba00047a4400d890e3d3c6f4400180520e34014839700020e4c0144001800240dc006800f011e039409880010c1e04c40148001052a0074023800f0d921f1c5e78ed503220d8c1b3814102762f1c4f78bc31b56064c5e28ce7001a08a40788639050e01e4324869101461dcc0d681f51256091c4af89a113b1028e25d89dd1196277c4bb81af024101e60078001003a0a1c023863901e200a400681310292181418884d8808f00a4007808310d500a601483a3008d01b64db81d9030d011e014800d0262011c0728f08808f00a41d48131000200a450d800f0d9200340238347099a14bc808883f0efa1f145e78ed500da064409b88f120bd01b6006800f011e019c04184830a560d6455b909e808f0034007808f02620494000800f0d9216645e48bf5179e3b545e28cb106d600a4006813104fe01b40c881370182011c51588d509ce0f32023c029001e0004364800d1cc614bc2b7856d070a011c54c406d80020dac00786c90b322f146588029050609fc67385931792352c6ce8a1b001a04c4041806d00f202a4004841301d2139c05180f31862194c47f8e170bb503ce00786510a661ddc09e8b0881d304c4006800f005202a4209800900f201b404180010d9216645e389ef178636ac5e28d9d143628ac41f852f0146129407482491862249c47f895a81d31944494877914b24232054c00f00021b242cc8bc713de2f3c69c8bc51b3a0dac0148a1b001a04c427b84a508ba028c2978e63145618d426340a391ae05f41e64029801e00340988029073e03d2014c131005203dc2a140298052123a04ec77304a100a6007801d01060004364800d06d616641448bc5179e2f245e38ce71daa064c5fa89ef0b260644014842d0ada163c4b18639008e1a541f9881302ba07a4042cac10b0500a60078001003a020c3648599179e3b540c8813702620214014848c810b2354035c4870d9500a600e800f00021b240418599179e3b540c882a5034e003404780a902620ecc5918029081a32ac0964029801e000404186c90b322f3c76a819106d62f146738593178e27bc5e48bf5032600341448639008a05747cb8582800300041cf8001075200041c98131001a2914051801d001e000404284d5052e123407b848f155a11ec24383e307f60ff41fc806b026e064401488d5159d01ae16680ab06fe1e541344029801e03dc0068289048a154421686cf010a2a8455180291962367474283b904fe33443dc824880030034035800f026200045018a0f068e06c2035c00d001e023c0988a45041e0bb2006c06b07260032035c00d0262336c006838d001a0e5c098800d028a28b419e400d80d600741d48131001a03e407b809d01cf365c2498e5d1bba364a04ec00d031e04c400680f901ee01ac00e8b3d096e283c08e811109ee002407480f3028e1e3c04e800f02722ba457687631b3a352c5fa8c5701ce357c4bd813f08de13e4097880881cf01ac00e84b70262003407b80f9023a1e3c59e81390ec6315c4648aed1a962ba46ce8aeb01d203cc0a3809d001e2bfc70882f70a6e039c53b413980d6007425b8a0f022213dc00680e901e603dc0a3878f013a29bc158813912f606040c689db18a231546ce8d4b01cd06360078537028e254c4aa856d0a2a2dcc6fb8d9d01cd0606004800f1c22337455e8c5303ce3a143474139801203dc07980e9001e357c1de8e1115a614dc12b84a308de25e42fb8b931a96367462a813e822301ac00e800d01d203cc07b81470f1e027425b8a0f16a22d3c6ce8e671bee36ac53782b11192039c7088a6319ba2b542c183b90dfe095a073c78f028e003c29b81df03fa17da04ec4b7141e0eec209892b09ee2d3c7338dab0562383c4ed89791c390036035801d075201ac00e809d001a3b7a04ec00d00d60074098800f013a1b242cc8bcf1daa044446a83a301ce04dc089c4930d95039e46a819100ce04e468c80e7022504e62e786590311044e46a903b0226324a088c00f013a1b242cc8bcf06d62f146738593178636ac69c8d9d179201ac00e8a0f001a12dc3c084f7074600242098111031a04fc4bd8138827f3e0c4d6413997ea003c6af8cd915ee22f455582db0b360e140dd8a52822301ac00e84b7141e003c04e86c90b322f3c69c836b178a339c76a8d25178636ac5e389ef0f0213dc20980090fb2164c1188191056601e466e824b0192209c31183430b0604843a589a112b50276035801d0262003409c8a2d1d420e8c04e84931a31027646a8111013a177c6cb413980d60074507800d001e12dc09c81470f1e04fc0c88aa1153e2a8c6c48d9d1cce37dc6d58e8516aa29bc15888c909ee0024209818112f6093c4ed89dd1252255445a81c3844e15ba0c0c01d141e003c1de882715a6160c37f858904ae13e409780051d5504fe035801d141e04e41d1878f028e12dc0068131001e019c036807903c204fc0c08d9709ee10e472e8009063a061c6af8b27104e0b441ac885715fe384455c8c9305ea070c0f3840114de08e43b18d2516ea) (ReplayFast.packedGroup 6 0x4c54140ad848a02cc6ad8919082633fa02ec0010c8e029437590dd03423ddc08d805d00b215f4119883b0d060792028c00d096e10ac27b8b5116a627bc02180498d9e36746588245188605244b289631232240449383430b06209c803835d03fa3bb2021c00d0016041c07c400b801a0e64000800d1486010c0568049023e038425b81110f1e22bc4778bfb17f22ff46ce8dab08623a144f789dd13be25dc4bc897b12562cbc02888cb0f9a172c12a82d501661abc40087230fbe002c4e887190aed0146000811f0d860c8c17c85aa809300043218f2501f20294300804900a102b6021800d085602b41cc81118002047c09d40ad81c212dc457808591de37cc60240438002003425b8043009a02143188f68810b091407084b70f1e22bc4778bfb17f236746d584310166356c4d788c907bd013612280e1085613dc5a88b531b3a27bc04f90b7200d010e000800d0c86010c05283990aa5010e00080e1001a091425b842b09ee2d446ce89b312022d4c4f78cb11886010c0c78636801b1234000801d009a08bc1b580ad010a3d2c52080e106822aa44bc897b178a2f246588d9d1be22fd44d988ef116222bc15f800d010e04442e38420810b0004056804d003a08bc1b5811d1bd63e745e48bc3178e352c5fa8dab13de02142c78149036206ec3be8e910b0906ee000801d009a08bc056836b023a37ac7ce8bc713de06c40a48bc51b3a02cc658816d0c66067c7b280e5085a09fc6218963124e09220d8c00915b9057653087b9041a310a097c3830b12076c53040858002013400e836b015a04746f58f9d178e27bc5e48bf5179e064c5e28d9d045e04bc21680871886258c2b686391256249c02581e9010a1622097c00109aa05ac7bd87cf11ea2f5208ec0ad009a0074117836b01c2291c55483410f9e033e5e3897712f210b410140ad809a00741b5803d01c2033c05688b11ab102b606780ad003a0134117836b007a03841a0902d179e064c5e688af139a003409780870ebd0036000816f155a133c00640cf8002013401e80e106d640b45e48df1023902b6026803d01c20dac00e902d178a36744d9822f068225ec4bc8977178e27bc5e18dab179237c46e787811ab602cc4808b2f0d2e22a405689cd0b12075c20c83e707e901362468001003a033c3238a45009a04c40ae8f7901363ca44a387e1035b1bdc0a0c65d0a51013600080cf0c8e291466a88a1048a00740268e31028a28d40118cfd19ee130c3c7899f02ae03947e48241012e063c56d8e671bee36ac15985fd011e277a04bc6b91cb50136000801d019e191c5228cd511422064122804d0d9e0504216808710a2024c57387f70fe2201c04b84c3123a3dd4845818f15b62b7c5718dab13de3124465896312ca3ebc3c38343165d025e000864719aa206442888070fee228414b8097031e067c0c8c37906b5025e3c78087085a1b3c56d8adf1bee36ac6e18e851196088413784bd0546025a0a0c001003a013436780cf0c8e291466a88a1048a050441f818716f21e3c261815710ae437413980e51eee063c7e4803b15b62b7c12185231cce3a144f7856f0d5a0aca026c001003a033c3238a4519aa2284122840719f63b1c2d6878f085a130c0ab885710e62a340c880e5031e3f2456d8adf031a090c6d589ef036601320c8c00121ba0d6c2d38d2d1dd5063e000824501ca3ddc01d8996831b2b6c5718e6718923eb415940cf80020074067813102ba04940b686310cd206847ba819f1eee014c7ed8471030b1c7416341258d9e038412288af11de2fec5fc8bfd1b3a3a144f780b3136626bc04f90b71ab625ec8038b2f170a106452b856d041a2982067c0cf1c620e54067814511ba2f8471884c311620074070824502822ab4243878f02ae0f8c4778bfb180a2fe46f88d9d1a4a37dc6d581cb13660acc25c80c717be26f429a86bd121619d2067c0cf072a033c00e80f9031a049207cc0010c8631cc09c40cf800200740708245028222bc0c6864301f2029c7b284c302ae068c0678185151a039401d90c3132d063645780e1048a1b3c4778bfb17f22ff46738d9d1bee3a144f780b3135e027c85b8e910b1e25ec1ee8555200d060600080e51eee00ec2b0417d81c226fc554415d91ba3d2a0a4c4191efd051e0768cc4828b000446e84070dd2190c3f287e30e1a2b0c2944141800218c47b28f6b191104f65e48df101c2036a09dc00102de18c40cf41398002190c59541318002190c7be412f848a40b45e48bf5179e064c5e18781010e044413781c8808703843c788af11de2fe45fe8df11b5627bc0e589df13ba2f5c495897700861f32092c0010f760afa08ec0db080d044607080870b8e24f45e640f98002029c32183ff034503de000816f0c623d9207ac38502fd03ce354882281d3117c66240c589f211bc32b407980f220d2060c58f0a5902a62768da0808f16ec4c5400180020ea4023408391aa1bcc6f340478106011a047c5350d79020e1d7800080f3263451488d90f3a27a429540299d9642546d4400f879206fa000c001073e011c1d38001891e020c000808f0919000600088e300f21364014800f152214bc3d68d7117b9023e00e80290cee023c5544083891a003c00e80290cee165c5e48bf5179e3b545e28d9d196227ec1b58083000203dc0c882a5034e06ac0d48aad04fe))))) (q (q (q (ReplayFast.packedGroup 6 0x5ba0b5c00102d5068600081b8833b0004807419b800235d2081c001020502260008088832b00041da4161800205820afc00102bd05de0008194821f0004087410d800204320acc001198104fe0008158826b0004685409980020262096c0010335048e00081a0823b00041d8411b80020672056c001034502160008a4880a300341d58001001a002c070802700660214457824501f205ac056806709d202dc08884a5136e0f1c028841111de2fec5fc8bfd1be232c46ce8dab1d0a072c4d787b912f6395c3e6405180a20032088c00109d20cec1bf830f149102b6000816b03723ddc17f8123063a0e1c22389b6810b04ec1d58042804f0004070800b0066003425b8027022203e43c788af010a109c208841d009a019c4778bf917fa36ac74280ad13b9041e4bb897b15990136000811f0336343417286ed1ffa0c72013c001001600cc00684b7004e01340428411083a22bc3c7824501c223bc5fd8c0517fa36746928e85135e39644bd8b2d013e02b63dc80a90f99027e03e807119890216457800d096e01460708084809b0004013804d001a0eac3188ce500ce13a404c80b70676014402e8bfb0d2e137c6988e5d09d50176000800b0066003420e824501c2339c6ce90b7013e26bc4d9897b0de22e0c608859505d21124276890e80a30004122800d001600cc25b80e109ee2d445a98b5519ce36746e18df1216e027c4d7903f12f63ed435c8f1110120ba4224893d11dd0136000800d001600cc07084b707560914021878f115e23bc5fd8bf91962339c6d5818f030224cc4ef404380023ddc0b38f4f0e0501060008636804f002c366800c80170004006800b00820dac0268deb0d92010c25a805122121df446087bd178a2f0c5e38d9d1b5627bc4368027097602cc4658121083e0c8a028c4b500b9010e00080410016010c006811f00a202b402ec36b19f101460008041001a01341b5800b008637ac364811f02d6067c319877d0f7a2f1c4f78bc51b3a129425884ab064210ac028404d801a0e64000800b0086047c020800d02d6066c026805c815b0c84051c493136d0176000836b075633e4681404d8002010c08f800b02d6066c033804101c20dac00684a5096212ac190842b0cee192c5e28bcf179236740c98bf50442088c0e88de301563364593825b15562ae413b898680870004006804114560dac02680431f3a2f145e78bc31b3a34e46d580b300ba12d467c84f70722107c6819109220621b446080270976048202ec001008200341b5800b145601340218f9d179e34e402e8cf909ee10342148d0313263ddc17f812c80bb0004005816b008200341b58a2b009a010c7ce8bc713de2f146ce86c9094a12c4255805d2042014421488f3079901460d880b3066201444b1405d80820034515804d095612c41b5800b00863e745e28d9d01662f1c4f786c9085634ec0d88c4300a312041a18918809b0104006836b01c20e6402686c91f3a0d045e28bc9178e25dc4bc897b1b3a37c44f78bc1016623bc12a84130ae901360008041001a28ac1b5800b02d6013467c80a503723ddc66382ff031204d2026c001001605ac020800d1456129402680a50c7e06e47d1810f1eee0adc663817705890136070836b085619dc7678341178e25dc4bc820280830004005800d00820134006839900830004020811f001605ac09c81110576066c03380e1115e23bc5fc8dab180a34e45fd8d9d001a014421884f70826107c10a40518002038445788ef17fa27bc7428c0503262fe408f800b001a1294190842b0d9e0574748822104aa0f82020c001001a01040058399009b191c306404180020104005816b048a003402686471ef23dec0cf809b085203947bb8f2909ee014c42482c6809b0004020800d00a2091400580e1009a408431888af11de2fec6028bf91b3a34e421884f708262462020c00d0016010402dc00102d6191c7bc819f01363ddc79480531a7d0106000800d095612c402882450016038402d90210c6222bc4778bfb17f22ff46588ce71b3a37dc74289ef216e356c059809f136626bc2c4891906623a545c2890112b2273c6688565176201041c2828080b700340288125075603da028c00b0261009e45b8c0a801700040058781001a28ac1b584b7004e3e745e28bcf1786367469c8dab016613dc09f84290826107c4bb897b1abe048466689df119224f43198e00804f00340058a2b004e0e64021ccc719f5009e000800d00161e04515836b096e1f0c5e28bcf1786367469c8dab016613dc09f8cc70826107c4bb897b0242357c4ef8b21127a0ed2009c42b0cee3742005c001001a002c3238013023e437401390770195009e00080430026002c08f90dd00ce191c00684b708561b3c01380510f1e230407884f719fe2d445a784ed09f236ac051806280a300047ba839109d1009e00080430d9e003421580130016047c86e8067057604dc25b81111a1a1e3c00880f1012613dc0568b4f16a622d445d80271cce27bc29b82b10646425a009c0010016191c00684b700a2032c7b488c10f1e017400981b3015a10342148d031eca437470a867b1eee126c02d80590312073c6ba40ad89ee33fc5a989ef0645004e25b8157118209cc3c78245015a312c6238c3f1a4a34e45c58d4b17ea36ac72c867f0e6213dc2fe88c9056a0fa4025841f0a4e) (q (ReplayFast.packedGroup 6 0xdd480b80cf115e1b3c4778bfb17f22ff46ce8df71d0a27bc748815d0b1e052448c84f9018a16fc5318127829a17ea027c0270f1e007400588910202091402788c10986055c022820319f604cc67e80670d9e09cc0c68eff0a6e265a027c04f024b080c146404f80160404448801d024e0914013878f115e04e4092844d11ba14042528ee11b5e0f1c4bb897b0d2632c46738d9d01d60a0c07d85c5136619bc78c8b850faa301c60789f119b2368c5ad809f02a61ae449a869905e6013a09cc027115e002c0808891003a049c1228215014e051409181370376004409c8cb119ce367414182471ab626cc44b83cf0a362d745b28da312c22a3209cc027115e002c4488692819f085409c82f5023206ea013c02700160e7406741af83fa0a0416c810d0495033e0d781fd045a033c013800b007a05b40b482f900aa0e2480540cf804e002c1ce81af045a091400580271122007411782a50f8e033c1a0422d835e002c013839d0016009c5228389052d06be01381ad8742002a06ac673035901760fe80d4804f0174013800b07160e940fe80c8820f33e467e40f385fe0922064c0c905290176013800b0716017400581af11ae07f40b68295072e15c40468921014d017602e8027001604041b588910f02049c1c58587178a32c45898ce71b3a0a0c075835d0ba608dc2d88de300421524360825315ea0d4a02ec0270016017408340d582da05a404682f880bb01740b686690452002c0f081230ae2023405380d101aa3c3416380f31b6106be00583a5004d05a6056812302d2092202ec00b004e0174083c38b01b708a409d80c9872e02fe046824880bb009c005838b004e08a402e8cfb19fa01240e58396809312dc21584f716a22d4c4f7804880bb0e940054027804e00340fe800b071e002c4488027001a08a41b5801d03fa0cac75a816f1ab2228427d842e804f0cac00e800b112204041228027045e0d043e3862312ee25e44bd8bc5178e32c46738d9d13de2ffc13f82830b2626cc06481a90b2a2df45db83bd0292243a013c01d001608a418880270cd205b40918571011a034406a87c9058e36c426890bc804f009c0228a45094101161c7800a804f08a4188832b003a002c146816f072e019c2b8808d013203540698027094a3b8402e80bf0d9e011205fc43f04520cac46e83db065a13bc1168d7d1b62208c30d4045848a002c08088910aa2156c27688ef008a2fec5fe878d196227bc0a4879e80bb05bc19588a109be186430d8c8b1f090116005889111de2654465402784520c4400583970ae2034c0b7831706fd0036188810d049207240b48122801700340058033004e0dac33b805d01b602fc21381070efa13241c88bc5179e2f240b58d9d032634e46a58bf509ee1294258837d010e088411185c703a20b1434483271bc60f3c0d783430a2e26b45c28ead008a27342fe4327804e036c006800b006602fc213810709922f3c69c84f7094a0e440b581930cee01741be808704420744162868917922fd474883e082130b841864107801a002c01980bf084e036c02e80270cee07f40b68d73010e165c5e78bc903262c1c69c8bf50b8e040c3af90ab193613dc2588d5f15ee0b841c883f10619040e08f819e81b7002c01980270cee00341b584b70f021f045e78d39153a02fe005805d19f9028e05f82e880bb009c070800b006619dc2cb8bc91be2036c006800b0732017408f816f014604b41d581c90212169441a40a380ba047c0058033004e19dc006859717922fd45e78d39178a339c070836b096e0d0427b897b082210740208b2d1abe2a5c6ac858f127a11242e282e9017e040a02ec00b0066009c33b800d0b2e2f246f880e10756036c0058033001a009c1b580e10cee0d042cb8bc507322f246f88bcf1a72339c02188ef139a22a427b804100ba041c07685c4804f009c00683910146002c67e40a3801a0e640134051842a029c05640278016009c1018326804f0034013816b00a2047c09683ab02d6028c0884001800216aa1d4c0010b990e9e000894c8747000420342bf80020afa195c0010655032e00080ca86170004185439f80021c921cdc001100100de0008036826700040994397800241221c9c0011eed0e360008a34806700040194383800221521bec0011bd50de600090dc86b300044cf434d8002100a199c00110490c86000901286230004644430f8002274217cc0010d0d0bd6000911e85b700044c342d98002440216ac00114f10b460008ad0856f000415b42cf800243c215dc0011f450ad60009108854b0004887429f8002434214ec00122050a6e0009030852b0004839429180024212144c0011ee90a1e0008f68850300042eb427b80023de2134c001204109960008f6484af00047bd4169800205a20b3c00102cd05b6000816c82cb00040b2425180021bba045c001011504660008118849700046bb411f8002047a046c0010119029600080a4814f000405342498002387a118c0011ac908a60008630842b0004321420f8002270a102c0010c59080e000864683ff000469a41fd800218ca0cbc001032d07a60008d3283cb000463e41e1800218920efc0011325076e0008e26839f000467241cb8002340a0e4c00109d1067e000819e8377000468641638002058a0dcc00119bd06ce00090188347000466b416f8002) (ReplayFast.packedGroup 6 0x32c46a585f50982134c13f412b84220824106856d16e62dc46588df7025609f2097c78f104e2cb461e8989094604bc6aa85f484c70cbc1a28615199a027c60d8d5f126e09040eb87b91cc20aba0f1c8af001601a43c78111006623bc5fd8c0517f22ff46588ce71a4a37dc6d58e8513be27741318535126617d42fe84a302a6078c55a824104fa141c13c42638f1e098c120898313020abc0eb8211041a070a131c827165a307c04f87b9126d098662c8d2518a232c4157820904fa09e423f84ff01fa1f5212cc5330d72075c5a242538f1e22bc27b8b51169e2d4c5aa8cb11cce37dc6d58dc31d0a37c44ef878f115e0444477825304b214d42fa85fd0946130426981531a2e0a0a12cc32f068a22bc3c781110c2a2eac04f8c15207e24dc5df83b7077604ba129c7b91266027c30a422d82de08a402181cf035b0724295833b1cba3d3c76541358016030c1a3800b167a03e407b800b00d21e3c45780c3004e04440d681cb026a0ea427b41e3965a0ef45df8c3709da13fc38b82e8826b1e3c4578111035a002c5a88b4f16aa32c47338dab086237c463789df13ba23bc4958345065e2ef46668c37026a262440483b9048213fc2c58caf04f904d61218fe5026a039409641ad915e10ac36784f701a22d4c5aa89271b863a146f890ab1d2223bc6628614831b039408d4171924e2cb40908b6d089231ea09ec1c107350196032839303bd04be25182430f1e044404f8aa5055e054c35e8cc50a6a0e146f685f48223117c72c814d0a05034e04f8fb515922fd4748858f198903465e9896280d305ac034404182de01041c982ff093235346c08eca818728f40168d570829009e005802700b7080c51c883e804f1294005802d074a009a022c13b045205c41cb80d1039100b651e850108663c12013c48f094a0b3c25b805b01ee04440d0839305fe0e1a005c00b008a0e2c0058045073a034c01380c319f9009e013802d0efa0dac09e800b008a224436487bd178a2f0c6738d9d1b5626bc4d9889706de232447f858919420f7c53081e307821582069c045094a0b3c25b84b1018633f4013802d0efa0dac09e800b11221b243de8bc51786367448c868914c20744162404989620baa016c04500160e74013800b008a22440618203028a0404122804903960a04091813702d60b3c0dd81670f1e0044016802f1f9220bc120823f081a114427b8b51169e32c46ce82f11cce0a0c6ad8e0f1bc64232024c0c319fa01140618203028a09140058101004e04f444886cf085601242a8816b03c2048c033808d03920344069818d094a13dc5a88b4f16a636747428cd1025d06360b5868b02bb39741bf4145852a043412481c902ce048a027c89106d626cc080804f0a92174a09ec04500160e7409e413fa18204fa09eccfb0187002c1d28045818601141c4800a8187030c09e803d004e1df41b5801d045e1ef45e28d9d19ce32c40058891035a05ac26a815d14820514799415d804e030c3be836b003a08bc3de8bc713de2f245fa8bc51b3a2f0c005889102ba06320d6c02701861df41b5801d045e1ef45e28d9d19ce32c40058891007a07fc0b584d5018a051685b85b1136625ec07d40f1803a00dc09985251e5e15c40cf40c3801601141c4813d148a080c022801d004e002c0a2899d01861c8c12287e10fca1a6c37b8ac30cf2067418540c3803a0114005813d028a021c0138203112210b436780f119e623fc0d689af188e30fc6228bf513de3a44061815d02920c540b580e5033d030e0058045027a051400e86cf004e2244043842d01e233cc47f81ad135e311c5fa858f1d22352c4808a4504061e3c66a88a11b5a36bc4958927097a25844138d5f0b3e09840618e10835b25dc4bc8bc1170a38a20a2ca45003a3b1c0678d7309aa3f1a09ec1ad0089031617a815f04a20b6c08c80ac808b0074013804506d61df411787bd178a2f245e18ce71b3a352c6d580c519f604f467e800b11220dac4d789771366245401388c10efa225c480822d11fe03fc5c288cb028a17f2116c02711821df41b5800b1122174c2c9838509da232c2b18145897e05542c2413d804e01143be836b003a08bc3de8bc9018a00f467d8bf5178a36746738cb1178e2f0c005889102d6135448a89af136625ec07d8eb5148204f42a5806719a2163209ec9ef004e002c4488e9102ba15aa07dc10101f60a0c13f8237079e08f422f891704b20f8c5698e510d15031601380450efa0dac00e822f027a1ef2027c1011e320a0a022c01d004e002c448804f018a2304022820305da29140f08101048a364467d8cfd1062061c367855110ae05146738d9d216e356c1168123026e09440b2802f060e0c7420690071852352c5fa85631d221e242b5422d8016013c02282ed112200740628101048a009c67d8cfd028a367485b8551030e215c6ad8b850d9e2304033831b0ada38b45b88bf5094a30a4218818d829224620a2c6cf004e002c4488b731726308c6288e910b1e05240d885850f120c52022c045018b013c00e816b0d02135409c80c50406291471681231b2232e404681c904c61a2a062c6cf004e002c44888af11de2fec5fc8bfd1626367474289ef1d2205742c781490362246427c80c50f9a2bec53188270baa03bc19282df06a504e610a80a70245013e00e8027001622443c7804f006e))) (q (q (ReplayFast.packedGroup 6 0x1660fe8e008037002c59e800b0182023c02c87810066003c001801b1182032200dc00b0182023c02c878101e600cc36487c5178636ac5e48bf5179e34e4692800f0006130c00d88b709ee107c209810713b624a40b8824106be2ca2083c8b70986002c1b38aa509723aa200dc0030986002c060808f00b21e0407980330d921f145e78d2501020d545e18dab17922fd469c8bc51962003c5eb90a31256061c42b84f7083e05c4120827d04fe006c65740598396080c1328379072601642418ab7051d023e079800b0182003c00181070f0219dc3e28bcf17922f0c6928d4b1b560434519838d00460b540ab87310cfe1c6c18085fd08c6023a086c00f020e1e0433b87c5179e34e400184c31bdd041e079800b0182003c0018a3909420b5467e8b3d09861e3c2158157151a002c0888075013e30ec27b8b4f1cce37dc6d584b9103604bc4ee40f3818233ea056c11f015903260ab84c300160d543e18bcf17922f0c6928d4b1b5619fc25c8aa5103617f45eb90a313ba0fcc02581e712061c5a060c00f0732000a05bc81312b502ae11482868103052c619406d8a9a0e4a007c0030986002c00e800f0c1e33ec51d820309420b5467e81870f1e00dc0ab86cf10ae0c4c546848f0266019c78283e300da01d40408ae915da32c46a58bf50f3e206c285856e810310942618aa509722cd40908bbf069e13fc289407582ae1b3c77f8537022201d45768aeb1a962fd46e181990b1e181452a4075856212e42918fb50ade2fd4564406d8d9e277c0688c5918a610946928e85018101060a88e82804f00141b4400f80060e3c09540038016009c00780410c1e0d1c036816b136e02040e581a10006361c05581290509000e007806d02d602040e5812303fe002c013860f068e01d42a589b700821df41aa87c3178a2f3c6588d3904fe08f416580ab0d4e07440f68a4b078a116467e80030962104c27b40038df20d543be87c3178a32c414181a519ce16ec13f8bc713de2f0c3648a610456167411d800308be10342ed85b7036a3f4a040c00b001e009c307834700da01d44db816b00821df433b87c5179e2f0c69c8dab010202dc1bf80c91606228465a8e0313ba3a5c4ba82cb01561a9c3a68def0d1903263078347016e051447981da816f26dc0b58e5d078a09743db4081804e002c007860f00820d1c036807506aa041c3be86770f8a2f146738355020216ec658827f04a62f246a584b1095601245968ad702fe02046b984490fda22ec29a85f508be128c48b40818efa19dc3e28bc519620d541298049182212c42558b2d19ce04042dd8bff178e27bc005842b10c219542dc85a9069e04844af407582d6372c82f406d801e33f40078075010205140ff81cb00da002c013860f096e0d1c020877d0d921f145e78d251a7213dc20680b70232070409686b1033502de0e5839b0dca03ca040c00f19fa0104013833f179e34e4005800f0c1e12dc6f7407580da002c013800f0c1e12dc020877d06aa04043e18bc5179e2f0c6588b1319ce34e46d5835d01d613dc67e810105060f242dd88c90826209c6af87ed161a0d3c19b817906a501b60058b3d004e003c020877d0016183c25b8cfd00da072c0f1818711e63534014850f037501b61aa80128083003c005816f11ae0104762834700d9010600781fd0192009c007803d06aa002c0fe88d71cd61e0425b804102021f0c5e28bcf178632c46738d391b560d7439480eb050613dc1e48413104e2cb461e8cfb030e16cc42b89291881010646b816f030e3534014400f801601041308041074a003c457802700820bec040801c8073074c10f400f80820e9401387810072010417d800b003a08bc1958eb50f8a28dc5e78bc9032637c45fa858f11de228445188a900ea019c0e4856f20ba02dc2768449204a32845558cc503a60874007863880eb0cac0b7812d0492043430940398082002c1308039115e009c1aa804105f601d201cc041001600e4130c3a5218d00e601383550082040417d800b074a40b400e822f178a188c6588b1319ce0d741238f050e520a0c1f186c100720d4a129c101210d06b610f8271055d01060d68027008208b60f1853b1aa5078e132829502ce0e4a0d6c041008605bc00581ad06650106020800b167904d608f828100d314ec24c40418256009c005804100d20d543be87c3178636ac5e48df1179e34e469288af096e33e473f88c917ae13dc495841f11de0d14197861502422afc1208c911b8d010601383550256002c0b78041026a3e745e78d3903c613dc67c8347081a072c2f0905e83c7009c0958355026a3e745e389ef179237c45e78193008205bc11689d303c634ec0e5422d825612ac25880270d92002c47784f1068e0d141978ca512c60cc408b8925124e12041e28615079e0bf455f8da48083009c1aa812b001612dc8168bcf1a7213dc1d4804080d30d1c03441e3914219041c981a0826b0104095412f89461c5a095c00b091d016e21281a9043e0a6413e40278016016c013800b074a030a079c0f30639049e22f8126804f002c02d800b026a08b445780330186009c1a380690f1e354c59e811104a6104420e81e3068a0cbc0958c5318aa09847428d4b0482357c5968ccd013e14d42b484cb0be904ae19788af0f1e044400589df13ba098c29a812f048204ac1578ae915da) (ReplayFast.packedGroup 6 0xd6016800f006a026c4608052806b00b400788a1000627d44ff820319a900b600189f5141228044fd8a05007a3c1a007c003005a00d40078a0713fa04fa007c035005a003c00189f500a6016403a82031e0e35cc04ec0f1091d01d60168053072a00d202cc02d00a600d41c4800313f227d40168de710ae00d400e8d73010e003c0298f4b06b21e3c2618157006e025c07282451f92063c1218adb15be2b846fb8e85171617f405485931709014e00189f5019227e4101899c806b00b40018035140e33f201ac02d000600d467e89f9124500d600180c30d0227e4092402d805a03d40168003140627fc4fb89f5025e00d40298490806b00d400189ff140627dc101848f005a00744fa812f010e1b3c007878f19aa32d470187f7100604643918759021a04040888121026e06ec77f80110a6a14dc662852d19422ba467385ba806b000c4ff8a0313ee080c247802d003a27d409780870d9e10b400784a5138a14042488f0500a60f8c25e8cd511a232d470183090fee04640668723024100b60018a03003a27fc10189f7001e27d401680c317d6129401b878f02ae33ec18981870d9e044442b848f0266019c77f80970a6a14dc03a84250832255c01a858f070a069c5b98b7b17ea299c69285c305ae2a945c240358a5a182c01a8aed162e0db2007c003001e027402c800f000627d44ff829701eb0e240018a0313ee123a02cc00f0006016404ec09b140e27f475e409b801e000c15289f90095016600189f513fe0162007c0031412000c5008a050549002e29991268007002c04d81290efa03d40078003073a00cc213867710c5002e07a84ab096212d404d81290efa0274007800300160e741d584f1006635cc5198677010e008c3e280c1165a357c5e78bc9157e041457b8193160e2fd413b83f12156042204ec0f5001e000c04e8129013603d425b8003084e37e419f41298016003c07a8003025204fe1018391214104a609480f4827711fc2518236825728dc7a440f58016003c0648003071204aa064cf03146e10da060c7c51d0e171a04ec39d0065026e04d8003001e002c1d58a330719026e0078003054a0e84095404b946e08a436f400f800603241c8800e80930e4c08d400f8292000c04d80c90852003c36483551f3a2f1c4f78963066225945e48bf51a962f3c69c8bc519ce32c409d804b01ea002c1ce82b50efa01cc27b89271256274c0248907079e241413e82830a3a02ec07e813e809312ac02483bd165a304456985a90ca626ea025c09b0292003c0648003010e1b24214800b06aa3e7469d8bc5179e2f245e3892b124e24a40c98bf513de42ac1108605214a171c2b689650cca012c04e409b827605ac07a81ff01360294091409b8192000c1ce800b01ea003c064813b018a0d540b58347136e18ec67c800f0efa19dc06481ff027603141aa87c7178e27bc5e48d4b179e064c0018429096212ac69d8c4313a6053c593809b157203020a7cbcf03262f1465881a9214a0a0c033818c8297047c0d0413b8276052606480030016278a09dc00f000603241aa8391001e032425b800301ea01fc214812f1bf23e72097c1ff195104a61d58002813703240248b6f0cae128c04d87e70f45026e6088003019210a400586571222128c4ae89270f45003e00180c9073a002c59e80030192002c07a8129001e0e44029c203058205ac091819f021a026c29283931e52014c26d8616801f000c06483910192000c1ce800e81271b0c27f8fe712c9003e07a80c9096e000c094800b1472080c21480cb19aa0a5c04386cf11421e3c049800f022213dc5a78b531b56370c74289dd044601cc55a4129801603d451c80c9198e000a07ac0030756032202bc16b0cd208a4144813b04f60e4c02b80531fb6061429040d1865e06da064c00b09220344064803d003a08bc0958003085a002c1aa80f5010e3e740908bc5179e2f245e3819317ea27bc85586390c0a15b42e3833112ca05244b1804b1d5a204c04e40f5825603240058a3b000607fc1c48ca881a3002c24880c9040604ac001801d0016034407a810d071205aa086c19f024614942b840f5840628f407a86d10f36251a07ac203192e185c79687e481a304ac0648203001628f40018cd51142206407a88510fee1fc440181190e4607c4001801d0256021c3678121001e10b404981010f1e033425e835d01a2044456f89271b86181408641218ebe2a9c129411991d61f82086c241097a1e3c080835d1f9242b456d8153205e35ba066c1011abe006c11f814d024e117c77f8b9b019a14d41948ccc81eb0324095800307123b1a064c12b0742000a00dc0d31659003e00181491c7a09ba001c01b19fa000c005801b001e3b14064838b167903ce0f0812302ca0922062c1ff0189032600d800b001e3b14001838b0016006c0078ec501920d541a38003096a03cc0e5829d056a0df44608f9d178a2f3c5e48bc3196234e46a58dab10da0c0449584f7083e03d422c8463078a09f40f68107834a066a07ac827165a357c61e8ad7025e17ec09b814f02aa0d3470880e501e903ce005801b001e3b140648355000612d4079877d002503ce005801b001e3b1400184b500b22cdc67d40c98036003c005820300063b141c58256818306ac6d2408f8732007200dc003071e000c1cc812a801f003c001838b0035)) (q (ReplayFast.packedGroup 6 0xb341d28d7904ae05ac094811703420f140fb839281e7000c02c800701e604ce1018de081e7001c1d580f2824f000c10a8fcc81e7000c02c80f304064042079c007073203ca08cc1cb023211147c340c7818e0aa42fa40c78332031c5c285bf0bf104965648139043e23bc15182a7026503ce00383a500b20d1c08c80f31679046600181e30252346407b81bb02ee0b942f481910c420c7207bc0031a3204b4365839311c20bfc58a904081e7000c0038059068e0e940f1812901ee03cc50c842b0d9e049408c8137037605dc00882e50bd20c7422a83fd0322346c3b787930cc204fc21a41198006078c0948d19025a0e4c17f8118824b000c07986cf000e10ac02c8347074a078c09480f7143212a42578127024a1dbc3c9813703761984008813311de0d1409f8c29027232940d48c9c827f352c5fa80c70bf63a442df413995c22b2410f829904f2142413e4133980a2fe40c98df7004e031c2df85fa8253000c68c81c9032e0cec2f4837e824f000c00383a503c601641a38d19024a06ec0bb82e50bd20c7422a83fd0322212a092c003000e01641a383a51a3204b42f4811986ae0dfa084cae1159209fc84390ab150503ce003839901e5038e00180e281e7085400383a503c501660038059023202fe1d5800680b3000c02c87a10212080c3f187e103c219cc67d81250a5202fc0794125800619cc418865d0e221bdc0e58123030e20f4463885312960b0a084c007074a0422090c3a5000d04260708059000e283c09888ef17fa27bc1cc800304ae08a43d08a0f09ce05ac03282cb08561b3c4b189251096363446d84790e3e266a02cc00700b2042408cc3910006080c66941118d9e283c1228ae709ee03d45a88b5301fa03b46ce8dc3135e3ed44be8a54821b000c1c089eb10960ce48024109800e0eac02c40f180e603c202cc0590406000c3a94059800e0e6402c8203107d03d621586cf09ee2d445a98cb119ce370c4f7835d004e03c6061896280b3001c1d2805880eb3e1c24e405981c2001c507805911de2ff44f78e85180a34e40c98bfb1b3a339c03a822900da000608f80010136035608f81cb069a04f41cd816705ca05ec417409b941e03844778c051a72113c5fe89ef06463a145fc8df703261b3c74882550b1e026c27b409d9abe38440a6809c819b0754498892f035a087c28f878512d20ba2061c561125a15aa04dc4af0a822cb47088105024e06fc153821e80db03840038a0f11de2ff47428bf91bee301469c8d2503262fec6ce8ce7196209146ad89b3135e2404036809b09ee104c061824106ba25f413e80fd01da39e43c58cae818724041228827187a025c072834d026e0276063819911f1026e25484af0a82209c61e809701ca03f4076834d211a384409b827d0a6e0a842fe409780063f94068898a80db283c07082451366240421586cf09ee113c013858f095e01b203ac00301c2283c0a280cb048a10ac36789af09ee113c01382550b1e25d425284af1a5201b600d80ed03e501660038cc700b1018e001906c80b30164003839919f501660068cfa806b000c053821503d201b40e7400d800e0e9407c4007800600d410180071462014c1d0800c806b000c0038a31001a00d41c4805380062f842218dfc806b000c0068007146238c41d0899c801b000c0038a312046113467e8501071e135a003c003146200343d08031000e014400783950405003e00184d90f4228c42bd82670fc6325c350869f0cd900360038051001a0f94101400d800e0144006800f013a00d2028c0031fc500d60018007001e007451884d701861404248848f1e0a122c08683fd07f2058468e8fa10742364a007c0031462003c3a2875119461e4c3f14007800628c400387a1005e080c0188395000613643d08a31003a140465c843308d611b469082308063000c26c8f4102d60b341e983fb21d500be00184d90f4228c400e857b0fc619cc01785290cbe1a8434f8b251b7500be00187130e2200b60c18d8c800f000c0068a31003a001c10182d11f123354367808711aa376c01b815701e21fdc1ac802f0f261984016402f800628c400e87e101aa1f8a016c01d012e1dbc77f85350a3a05cc0c7400780060034518802d042a001c01b802e800f007436780e1141623bc5fe8e851d22163c5fc8df717f6339c122800702ae00d2016c0e1001a282c00e802d0d9e23bc5fd8bf917fa339c6fb8e850b1e3a44018803702ae091401ac199018e15ac0768a631a2e07d403186568063000c016800d1462001c017ce8d1d69001e001801d0d9e282c07088ef17fa27bc26b8501081a258c4928965120233d47428e910b1e2fe46fb8c0503262fec6ce8b13196209144d789751b1a1dbc0938007198a305461d8af9005e021c1378998805f000c19e8cb905be040422c83531a7a21a2016c00d005a00dc067402d801a00b41ca80031462007426b8fc701f100b6001800f14620cf40538051027204cc0dd816709ae00c401785010cd632e4236802d0fc615f43cc8558805b000c6be86d11b1a25bc410894a801f000c5188fcc801b000c1148a310f3a1f843f1800d0ce6007400786f70d3a07a41ca8cca801f000c51882290f3a1f8c3f0801d0746328c368816d046900360018673003a0cac00686f702823f8a001c003005a003c45080351406281c4fe82031cd5) (ReplayFast.packedGroup 6 0x146c09b82e90bce14b2025c24508560f1c48081a901c626cc0dd8c4b00220b741e84045848a03842158a190d9e33cc47e89010af21a142a0811101ea03b404f40078006011451480070002048445983ab1e6501160018a29000e000409088b31e6604cc45083a5000601340e48197092602e2003c00700b2012c1d5804480f3090c23f813b18d209fa02cc045000e000445983ab01910116003804500f20e940254045800e000445980c9074a0492003c007008a000c00088a114520eac1d34045800628a400088a1000e0e9c1cc80031452000445083a7074a000c3ce8229000222840b7861b03d228a46a98043039e02340e4893b0b4616942394007800628a400088a11166001c1d584d70a0227b423684690609001e0018001116628a400384d7001311342804007874a000c0008d53021e1dbc3c98661000e01c403e8a131156229412280e102f20024001807100fa091402c84a9095e01146738d9d0ac226bc0768eb8808b01c403e8ac515d20254531804500d9025611f814d01e6081c156406d8faa3bcc00d405989ee2d445a78b5319ce399c6e185611cb21f5453181ad008b1ae432b4007942622ac45288b3048a03844508045000e090c251815b01fa03b402c84a9095e01b456280951f6901b61228cb119ce367413e82e9089201b204ac003158a2e4c09883c703521b2c093813715c217dc5c5855d05d1016607088a51156284c003815b01da03f42518243048a13dc04a8b531d0a0572003c003048a001c5b98b7b196236740c98d39135e13dc22784af024e262c0d48c00808b284c45588a5048a038420e841109e20554208841d048a001c0a88b7316f632c40c98d25008a39640d380590a5a054c541410f800600046a98a131156229412280e1145205c403e807102f2043c004c2430946056c076809f1c22328422482e9171e2b9469c827d001213da087c003114209140a4807100fa05fc27b84a512de212c4ba8925135e311c6228b8b021e089c17485e30b7e1b142b2417f800601c403e824516a22d4c6738d9d0ac226cc4d780ed12ea027c7088cbb19422494484810f101105e6038807d083a10442788213041a2a0c079827d013e2b6c5708ca11cce2e2c22482af0bce0ba20b8c003000222cc6a98a131156229412280e1145222840b8840d09e205e45748b73000e1e1412184a302b6396415780fd042205720bcc00303c6339c6ce8181135e25d44b78835041e0e0c1bd812c82e3000c50988ab114a091407088a10292001c3c282430946056c07e80ed02ba0254252896f12ea082c4d7409589ee2d445a78cb11cce025413e415d8b923a4422482d282b704ec6348d3c800f000c3dc80a9048a001c11385690bc617b42f882e9171e2e2c5728d25188e1b5430f89ae82ab090c25181550892172417482111f562e3a0aac4a30ca603843428c0d1abe243c4be820b1365054636286b9042e089c32b80f30de209040a8827d0ad22b842f18b8b05d105465b98b7b1962349402c827c8293000c5b98b7b1b3a34e44d78c7709ed001e3dc81c2800300040038203017d04ce0018a29026502fe0018a90800f02fc0034121800608a45148f26818f16fc063400983521502003c00119fa0484000800700120e64001814189ce05ac41a81398006236c0ad40098002002467e41339a1e1b9c3a387930da501e600180788013001c1cc800882632cb46af809f198a2bfc0a981d30a6e0bdc5364009800200240908125824a10ec295412580ca02140e485e90639002600383a5000600040048145009a07240cb833b0926365c68c815c8013091400380011aa600cc0708a1303c608a400488ef17f632c409280ed10b5049650980e111de301469c84f7095e113c1228bfb1b3a26cc5fe8e85032632c46f8813100fa01c404f8e11165a242c0d4827d024a090c35c8808826312bc12281271bc6069c036854108921462093c27d0532086a087c78b04b103ce00280ed050631a42b0406d848a26cc6f18c811e3100260f18229048a001c0008d530066038450984f1001210444778bfb180a2ff46588d9d1a4a3a144d7883510ae01b4109807d00e23932036c0030f7202a430f827d042e08242b682ab0bde0aba032c00305ca0b9c17181bb11c21b2a02cc2091281011610e828304fa074c07e8a82803f000c09c8225024d005e00b801f04450006001800700b228b41d5800300b228b400383990001003608782b68003000c02c8a2d001a27d451180e111de2ff44f78e85180a064c5fd8ce700021e8400384e702d6048402282cb00ca10ac3678e9112c601b408f80c384b607240d0406d8006139c02280650d9e10ac3d0816b059a074412280c30442039403381a0801b000c0008059145a001c1d281308003000c02c8a2d000e0e640018059145a001c1d5800300b228b400383a50006003406d80cf00b228b45118001000d00360018059145a001c1cc8003000e01645118245145a03844fa800d11de2fec5fe8ce71d0a0e941d5806d0f3a08a40b781e911ca186c05585310afe1b3c2b6823700ce03940e7400d800601640068a2c80b3000c003805901e604ca09fc0030cd903ce003839901e504e610a83cb024d045e001816b09ce07240d08249023e0bfc5b4837f11b60d22079c05901e6001c1d58116825310a43678e22822f000c3d084e702d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1433b804d007a2aa45e78bc9178e064c6928bf513de016402b88b3115a229c102858f06be0d9c1b28fed00be01c40348b6d198a007c63d823f150e119c11340698002000c4568a0d183a41d4826405f80023fb433b858f214a01a42b74057800200f433b8aa9179237c402b40598002001400d804d007a19dc5548bc917ea37c45e78d2503262f146588059114222cc1d1836706ca017c035811b0536058c15c406b80023fb40c74069844e1dd4296405f800219dc2c78067039242942b681631f0214b202cc001007a015e0708a0d11dd0136000804b86d601162598cf8803701142468003008a039c0018001008a0014506836b0cee03843e38bc91be2233400d816f0225006e0008045000a2834070836b0cee1f1c5e48df100362334003806880370004022800506d601340038499009641f400d404b800210ac506836b0cee1f1c5e78d39089e2f1c4f78bc917ea34940c98bc519ce038412a809b0b1e012c7488cf51a760c8c34288ab0ace03346af404d80020014506836b0cee1f1c5e48df101c22332022c001000600145068677008a00f40708aa9178a2f246ce8df1009a233402b853b02de01aa02bc065014e19c2026c0010006038426b8a0d06d623bc450811d00362c7c45288ab01662ef2022c00100060014506836b0cee10ac0f1815919f22f145e78bc9094a32c40c98df100b615045908195149a03841a08975119a27ac4b789250ede0d42021c0031e4100160018005204600c61cc8cfc800f000c6a684930dda1822002ccfd000600140b788e500860ccc4b981c8800b08b4000c003000a080c516800111423352002c007000a023a003c007000a0362003c003000e1e8400284e702d60b34165800100ae21c412582b6800f001400e8399000a00741d28006805f2864452868500b1003e0e580750039001e002801d000e0eac06a4007800a00741d580050232038400180050396007400080ab1156229401980f9019628644508245000e103421c8ab7088a137419c80f70c1204dc0dd8c8b002211b486787d30fb627cc492894b0d121aac11981a501e6003c361802f11fa02cc677895c805f328428f8cc5177e14dc3c282430bee05cc13e400f9156229450c8cf312c623f46118c2d1942367469c807d09ed001e0e58065003a0c7417f83931ede0d32002c003000200143d08007146200c44598229005e003a003c399000a001c1d280030f4205ac27382cd0002228458184051b2d001e1d28003000a1e84273816b059a0b2c00088a100ae21c46d48b030672101402f865b04d500160018001114200140038a31008a22cc3ce82291e461f843a3869f0d3a16bc1bb8cba808b000c26b8501091a36fc23e83f907fa3d1a003c3ab0732001a00bc01705bd00e608280ff078206fc01c4007874a001c00280cf0d9e036c00088ab114a10ac50c80451876307430a8ca1089202345a98b89188a13dc25484af165a24144b28c2917ea15942f182e9167a000c02685d4811b000c22480011156286474289ef0aca258c67a8533068e24e42428114808b001400380cf0d9e036c2158a19000201145a98c4509ee23b459e807d914a28640258c2917ea016434284490166159423784f90a662efa02cc003095230e42a089010dfa26ca026c46f13150116002811f000e033c36780db000222ac452842b1432370c74289ef1d22163c4b18cc5029a117c02684f7008a2d4411e80bb049a339c59f8b3d05260c8c67a81a51932087a026c001167a012e50c8cf504aa0282022c4f7169e399c15582b103ae1e142f682270ac90016001800700022284002804514620e5426b850107a6115c1e183f907fa3e2c16489eb10ee0d24086848e808b0eac002403582de186c0ba8bdb02722c0c1c9854f1056073c32e855705b5007e07e8146800b000c00088a1000a007c51883a6803f0e640038005074a000c3ce8229000222840b7861b0afe07a429880350d96006c25280030d9e10ac50c84f716a22d4c6738e8513de15b42b2896300ce112440781cf118a03941978237048a0d1a00dd03b02ea0e4c0e481ce800b000c0038001114222cc00283a51462135c2808cb9086611b43228469219e20a47c540058006000445980051462416a002c045000a000c511801e800b00044768003000e1b3c0228a230856286400088b300ca22841a38d190d9604dc0dd8011013217a4304831d063e11541f183fd10961dbc3c986610096001427b8b4f16a6399c4f7852d120a3292002c4490d9e10ac254800508fe013400d81a9120a25946118c2d1962064c13c823f00d9006e413801b0cae08fc22f8a810a663a142b2404d88fe03b413a806d0faa2b1a002c4a90d9e10ac026801b000a03b411f845f150e0422026c90512ca308c6168cb10326016a025c6cf0856286445588a5116615e43428bab15fa0bdc025847f177e075c57784a90a82034c0d480ed047e117c79b404b8d9e10ac02580f509ee03b45aa83711989012e254854101a606a407940458006001c2158a19000222ac0708245008a085402588fd016633cc6258c450d761b1c5728d3913de13dc4ae84af121a24e40d48c1504fa090c598404b808a029c12280e10856286445988ab114a15e43428b5b16ca30e4579804b0a8213dc5a88b4f1962339c6ce8e671ab626bc026835d012d013607280fd0236) (ReplayFast.packedGroup 6 0x437a00cc00106aa00144138b2d00721dc43bb8018807317f42fd853701d100de00080030166357c1de8c3700621dc43bb88f91d1500c62fe85b50f65008e001800502d6139c01888d516d22c0c72e80230492030c34540238006000401180050026286c33b8355020233e43e38bc51962094c13f845d0dc60fbc69d4031874a008e0018001002600c4002803709ce008c3d688e51636005c1aa8d3b124a212c5268346806f000c273816b07ad008e000800502d6008c29d81028063000c002802789ce05ac09c8498804700040018a1b0cee0d543e38bc713de2f245fa8bc5196233e4002816b085614ec7488d3b006e0fbc371845d04fe039400f811b183a019c4cc401399fa0e640094019808a13d200bc00302d6139c165825b04ba045a009c81f00060504002c001000a006401e839d003233ec001800100261dec3ba8005003200f401381fd202222441b5802314363e7467c8bc5095212bc6ce8f5e8027000c0008005003200f401381fd202222441b58d710046286c21586770f82004c5e28bcf094a12a425784b306422c4c6ce81931b5202cc4d9831f120223fc2a08b2d15ee00c400b8352804f000400c803d0046286c002833f178e27bc01c838b004d00e60008003003200f40118a1b067e2f3c69c8193178a3674673842b000a19dc1b58891068226cc2278cf9120223fc25783bd165a30dc01885b9008d00c60008019007a008c21580050cee040401c40278002000c00c803d0046286c2158677068e34640c385d121a9008e0118001003200f41ce8004804733f400cc005071e00141d080010046009c0188a17000a0bec028836b0c962f145e48d9d1be223bc450804f0656225c00180010062192c5e48df1142e001417d88ef0cee0dac02686230bd62f1467385b90ba622ac452877f178e27bc2bc89b916ca041432880d70032146a026c0010062192c5e28d9d06d6285c00282fb016626cc2bc88ff0099013e00184d703dd01360008ad716ca1dfc018864b179e34945e28ce706d6001417d80ef01fe0f0428d815303a60ba43808142804f00141d0800300020014080835505f600c450b86770f8e2f14673824719620d741298bc713de2f246f88bcf1a4a188c011802706561dfc47785eb009a006429681dd06a225941f787fd0bfd013600080030046009c1958677000a0bec0188a1706aa040431187c7179237c45e28ce701a2117c47785eb11561dfc1238cb106ba094c5e78d2503263ed472581dd104e14b41df87ec804f0004001800502020d5417d8031142e19dc3e38bc519ce091c658835d04a62f246f88bcf0326367401183851ab214fc450818b0b621ca4075898b186e0ef45dd8419004d01160d58656806300141d08030808316043df40319aa600040188a11000a008c020838f000605bc472904b1da501060188023008600041aa800505f6040433b877f0f7e2f14673823708be091c1c284ed0b7232c41ae8bc917ea2f3c0c98a1100463c141f18e9121f201b2018cd53000a00c41c7800100060014011804302020d5433b87c7178a32c41ae8d9d19ce0bec311816f11ca3b4c394904b0b62013c4338c071c32262a018c001000a008c021810106aa0bec33b87c7178a339c12384ed0b8a188c3bf80d10b72117c5c280010cee0c0c6ac809f0af1008e1d280058006000433b8005004601042168031007a01fc50d81b305a21dfc19f808712920d441818bcf1792030429a819317ea015c11180a9182a0f3c72040318062008c24740418002000c0118005143e010401e839101050106011800500620e5409540238002001433b836b004600f450880e10f8e2f145e78bc9178e339c0c98df113de014c2168cf512c6259402688ef101e23fc0208045074615e43428b651836015c03d8567198a146c05140578002000c2168677038d011600180010cee0dac3e38bc713de02bc216896517922fd45e781931786021c022858f0ade042c1378223149e25a46de877508ce25f45a44041800200f4070836b142219dc3e38bc91be223bc5e389ef085a258c4078bcf0326013467a8bc519ce32c402083a30af2229400f87ed06ba091c2b3801912cd01060008003101e2f3c0c9842d009a2f245fa8677010e042c13780411d7615b2029c0030046238c029404d800219dc037903480832f245fa85c700e6160400f8578804700040028a15084e00c4011807f0c962f3c69c844f00820114025c1ff00c50116000864b178e27bc5e48bf5179e064c33b808704de088c191858f015e382a020c001084e28543258bcf1a72113c0c98bc519620dac33b8cf900b6331c2578129004e2cb40eb80408047000c0008031000a109c50a836b0cee1b8454881ff004606e40438bc5179e2f2465881931a722fd413782230442113c59681d703a604147f5804180020dac00f899680630eac002c0050062014201bc00106aa19dc0a74031800a2cf400083550062011401b4031806200de0018001000a078c00d80290a7605bc47283470d9500a600188d5068e061c68c81d902ee324a00dc00303c6019424c88db1a9a0d6c0bb8028800b000433b836b000a283400d804d009600dc01e839f01c22fc46ac8bcf17922f1c1b288ad114e0d9c6928bf513de3fb42c7806916da31ec2768449044e1dd402090970561012e000801b00960012026c0010036)) (q (ReplayFast.packedGroup 6 0x249442589eb1322263c1e287b107c61a2427b801f01e21ca414180930ff20f3c332401f8012000c25480fd003e30745968939120a241c3f58535101e031a015c00500060004004800711aa00cc50d801d179e34e4013802b00fe331c0048001143600745e78d39085213dc257844f178a36740598bc713de2f245fa8ce719621b2403980af0646258c596801f0e5207ec4968bbe80570014001800911aa01940158ab7088a137419c849f21760e4a015c065063a061c17f8d4d07260d6a013c001000a00240198a1b0396092c21481610676402427b400780120e94000800700330d5400c401b837604b2003c009074a0024003802b004a0e6400d402587560022003c009000a00ac0528025000e0e640a5400780120014000802501c2287400e8bc91be20e641d588cd000e04d2012c025004d0036001800509ce05ac0d082bb001a0b32013c00900560eac1cc8003004d0096000800901c2287400e8bc91be223bc0048001004a2874070801d178a36744d9890101662f3c69c8cb1149a22ac452802f0fda13dc20980bd104d004e0028013033a092c6c38d1f0872125a009c005038a004a015c0090732002400083a50a760eac0f14025801200143e8402381ca092401d856a803b105c0004013800a000c0e083d504a21ffa005c005039605ac0914009803a001600180050012004c26c800b0f5a05b4166802303fa3a040cf812300c215cc01280b0804700241d0800b0026002415f8087091a000c0008023142e0024216800500161eb400984d902da0b340e8867706aa3712011c003000a002c009800911c6008c152400b8006002c009802b145e12340048389088100ae00483a10016004c246400b8006004c0168a2f05a2000c000867706aa001400984d9005a28bc280800900560f4c22b83fd07f604fc3b787bf178a339c01c81010b763f1c5e389ef17922fd45e7819307aa198421680870016334474886390b8e06f201cc001000619dc1aa8005002613640168a2f0a02002401583d308ae0ff41fd813f0ede1efc5e48bf5179e064c1f1842d06fa123c043800b19a23a44506863906a20dcc49c402d80120e541d08003000200b40158a170cee002421683550f8e2f1c4f7896500262f246f88bc519ce32c400284d902d6431c0708cf511fe23bc438857905b62d9409680e5048e3f1428d402d8002004c0158a1700120d5433b87c717922fd45e28ce7000a021c29d800b072a334405485c702d6431c28f819f01c2039411b402b80060014009800911c63d2c01583a11ae500ae0018001002600144718f4b09b2002433b80871e0e010c280836b112204044f6846b08da00ac3b780408057000c002801309b200b2011c3a11e95004e004839d00120e440018023023e0014009816d0f5a139c47283331bca04e40ba82cb16060154202825f04021aa40f2401380120e740008023002600661b58b3c8027000400180050046004c1be80090032286c04384270cee33e47ce8d3b179e2f245e383ef03262fd44f7822319a215bc4b283cf092a00aa00cc0090722006201ac003144206ca011c00300020014011816d06aa004c3d681fd1d0235c401c800919f20e741c884a5006900e6011801303fa02fa011c009073a0004001801306aa19dc0118a1b0f8e2f1c4f78bc917ea2f3c58381930012109c0028cf9072212940b588d502722c0c17785ad010e04a4855830d19a21d7c2e382e115f60fb460f802a804700241c880130033000c00284e702d600241ce81391bcd004e1d580098006001400984d900321eb40b68009004628bc6c8850107a643aa004c00311c60022011c00100060014009805106d6006419580e114221eb40b6803d1ab2008c26c867715522f146ce8bc713de228415e88fd209a32c4165823d059a0d0413f8975003e27cc01d8c848047000c002801300321eb40b6803d09b20b34165809111ca397417f8da9040211d406e865d04d5006600180130032008c10c838f007100f600184d90596096c0e4828b025900e6009848d004700040018005002601441b584d90cee008c517833d0a020404448844d1972283476784590c460d045e2845f0816128c658898b04fe2bc461d40238002006400980510cee22cc508817c8033000c009800509b205ac00c80171f7a27842174019800a004c00c800302d6136451788d51e8236a42348cb88033000c00080050026014433b80190b322f246f88bc51b3a339c6588a0d02d60dac26c80e1068226cc011810104fe04ec23180fa8047000c000805101c20064506816b09b223345ea40198006238c2268f408027008c002801900260e6402e40138002000c1aa8005003205b40118013143619dc67c87c7094a129c2568bc51786339c1c5839906c60d941b081fd029e209c5968039087a029c02440398002000c00281fd1ae20a442bf816d0f5a3a04298901106aa00e411b85831762061c49284c48073000c002816d0f5a0394076801f0236027c53981c903a2037a00cc0230716000400980230732286c002867700322cf4062836b0c9633e45e28bc9178e129c2568d9d1a9627bc1b18365006f06c401b40198002004c011839906aa33e425384ad06c60d9467d8001143619dc1aa87c71792352c5e78193178a32c467c842b000a42ac00c81a9214a421c03880ed1c222af456a8da50caa) (ReplayFast.packedGroup 6 0x11c020404b801e01740148cfb00c6012a01ac04f0491001e0038034800b001400381ae80eb001c0b44073800e05d2038c005031100062e980008007000c365406f80063a2a036c007066501ae00189b880d31ca40004067800a2ea2031c07f0001018600280070569017e002828080bb3e74000405b800e000c6b840598006001c47240578006001c3d640558006139a029c00508890146003816c809f0014045404d800a092a024c0070409011e00381fc808b001c0e74043800a072a020c003202100f6003816e807700146574039800a39e201bc6c9000100ce3bd8000806300140444009883e0022017c413001100b63ba800080570e2c004402987320022011c36b000100861aa8000803713dc00440198966002200bc0091436000200ac001142a0022009c001143a0022008c3a50011003e00480051bb200ca003c00900220e2c003800f03fe00540098144801f0024008839d001d004e004839d0021003e00480110716000c0008009000a005400388d5004600643648a1b002e004c3de8bc713de2f246a58bc51b3a00a4008801b0a660084015801d08b22adc007402b8012000400c8a1b081621642fa40238006001427381df16d20922010c009000a000c00388d50396005400883471a32125c24290d31cba10e409e8dd51a3e102486a401d8002000c00486550d92286c4d989af1202262c61b83bd0826151200dc0010012001400c86c91436005c00987bd179e34945e28ce70052072c00a801d03be0d3409e8137003611642548ab70566074468f401d802a008a009c00100120014001800711aa0054008872306d6004c51083471a32125c2428e5d1b260a7c6ea8877061e27a438c826c803700240008005000600a400b80190d92286c00a80110f7a00845e28bc9178e194c2518ce71b3a352c4f785f705d217ec11b85370a6a157c22480e5078204f46078c1d19420fac42c8911003a0edc00d40298012000c0028001000e235400c8015002222444188a21068e061c68c898d03b2073486789e90d4a05ac0b08167063208ac3d84017800200543b7877f002d00860028001001200643648a1b0f7a2f1c4f78bc917ea352c5e78d25178a367400a8021007614dc12485f70bfa077c09e840b1c1e2abc00e8029044e203c4b14029800214dc641801880430024000800500321b2450d87bd179e34945e28ce7002a00442b580e501de03fc0ef8e1d1c22317c03b82ac802b0024008838b001200441ce8001000a000c0048007002a07fc00c8a1b002204041aa90110016224431e877f00f22f145e78cb119ce3674692828301d60d742dd85d30b62378c17880211316054c6618c36802b0024008802707160052013c39d001100560008009002204041aa801914363e745e28cb10506069413f8bcf1a72367400a845d08c613dc2d8801c802b000400483550022040400c8a1b1f3a2f146588283178e27bc3648015083e0f3c4b240158002002400183550032286c7ce8bc5178e27bc5e78d390d92009c27b80150c6a1b8a00ac0010012001400c8a1b06aa3e745e78d39002213dc0808bc519620a0c5e389ef095e2c9c60a809300360054846402780020024001801102020d546588283034a339c2dd8d9d0032286c2098827187a007444885b10276262a00ec0030012001c46a8a21068e34640c38831131a43548678409033500660048011000e41c2008c001003200240038011003a00a41c88005023e05ec01340298012001c008801d0722002400080050006001c014801106fa00cc50d8f9d179e34e45e28cb1003a09a46bc84e5005600b4072839302ee07ac00484f704fe08f405a402d800a009c2418ab680570014001800900020df41348033081a009c1c9817703d6106c0fc9001033500a6002800900020044003837d0066286c7ce8bc713de2f246a58bcf1a722f146ce801d0d9200a427b836306ca129c2568036805300040028009006600741be8a1b1f3a007c5e28cb1081a009c0728393050607ac0834027800a000c0e5801d04d20d340af816504a223cc47b82e506b60c744da834b0585007e1c88008803b001400188d509ce05ac6d4833b0672092c0a5800d1b820aea008c009000a00cc003801f00220e440e580ad03fe2cf400480050002286c00e8bcf1a720e440e58d250efe19fc0e887310966055c5e48bf51a962f146ce80b309ee00ac206802d033608e4231824f200226b434488e88023007c0088b3c8037002400080030d922f1c4f78bc917ea286c4cc4011800a000400480030066001c00f811f050207fc36488d5143600745e389ef17922fd46a58bcf1a722f146ce877f004e006c0088029085201cc057840f089e258c4b284af0a8202744b68859101e230a014c00301cd007e00280010012000c0198a1b003a2f245fa8d4b179e34e4692877f000e007c0ab84b30cfe12e40148a2105a213dc016c00100120014364841f0826357c5968abf005611242b78565007e14cc0f3402b8b6a2e640184029800a0004004877f0066286c00e8bcf1a4a007c2598e591792352c0ab85b5097234e453a8bc51b3a02cc27b841f0826357c5868ccd066a22fc1b688150bf9007e00280030012000400388d50066286c00e8bc713de2f245fa8d4b179e34e45e28ce7196200ac5108de1068e04bc0148d190d9210a4039896312ca))) (q (q (ReplayFast.packedGroup 3 0x17467d806319510026023803d024600d402f4001978a36746588061008e003c080835d004e01a41418041112216c46f18cfb11222f1c4f78bc51b3a339c000823700ce219c00e40078052003c0258bcf1a72007c5e4802b00862fd46928bc51b3a32c45e18019008e33ec00380ad0166006c0178009030e215c016808100722cb44138a85187a1fb4018803311f201ba019c243006634f2018c0370a7224b42b2856d16760e1401f8030807309041ae803384fa03f401d402d801e2f146ce80b3006e2f1c4f78bc917ea32c4016803300d600e427688ff016e159201cc033005a195c413824106ba09f407e8038809f) (ReplayFast.packedGroup 2 0x4001800700160044002400b8002000c003805100ae0154165823d001e040413f8cb1178a009c02e80490015001e02a805900ae0034039804c800700a401580608003003c00380010022009402c803d00860194001805300e2068c17f8393008a01244268805010a0f646764001800e003c02380090002)) (q (ReplayFast.packedGroup 1 0xac59e4007800e0044001811f00d9001e001804700e9001600180010012007c027400180460002001c0210003000400b801300b6011c00a8e6a8003) (ReplayFast.packedGroup 0 0x40218025000900060018001000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h40 h80 h94 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2548 u52 52),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z562 u73 73),Z3270,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1379 89),Z3830,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2011⟩,⟨⟨Z158,Z2738,Z158,Z158⟩,⟨(R Z696 u30 30),Z3349,(R Z696 u30 30),(R Z696 u30 30)⟩,(R u94 Z1534 94),(R u105 Z2151 105)⟩,⟨⟨Z267,Z2959,Z267,Z267⟩,⟨Z969,Z3505,Z969,Z969⟩,(R (R Z1657 u80 80) u88 88),(R u41 Z2287 41)⟩,⟨⟨Z348,Z3120,Z348,Z348⟩,⟨(R Z1196 u88 88),Z3668,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z1873,Z2392⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2612 113),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z590 u16 16),Z3292,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1408,Z3858,Z1408,Z1408⟩,Z2057⟩,⟨⟨Z183,Z2787,Z183,Z183⟩,⟨Z740,Z3393,Z740,Z740⟩,(R u94 Z1550 94),(R u105 Z2200 105)⟩,⟨⟨Z288,(R Z2996 u121 121),Z288,Z288⟩,⟨Z1044,Z3548,Z1044,Z1044⟩,Z1750,Z2326⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3163,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1214 24),Z3701,(R u24 Z1214 24),(R u24 Z1214 24)⟩,Z1907,Z2418⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u116 Z2669 116),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z621,Z3308,Z621,Z621⟩,⟨Z1432,Z3874,Z1432,Z1432⟩,Z2073⟩,⟨⟨(R u1 Z205 1),Z2807,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z769,Z3430,Z769,Z769⟩,Z1572,Z2236⟩,⟨⟨Z306,Z3035,Z306,Z306⟩,⟨Z1078,Z3585,Z1078,Z1078⟩,Z1783,Z2349⟩,⟨⟨Z496,(R Z3205 u118 118),Z496,Z496⟩,⟨(R u89 Z1273 89),Z3756,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R Z1945 u40 40),(R Z2458 u16 16)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2692 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z653,Z3326,Z653,Z653⟩,⟨(R u25 Z1464 25),Z3898,(R u25 Z1464 25),(R u25 Z1464 25)⟩,Z2117⟩,⟨⟨(R u65 Z239 65),Z2831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z908 u17 17),Z3455,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1596,Z2262⟩,⟨⟨Z329,(R Z3076 u52 52),Z329,Z329⟩,⟨(R u24 Z1153 24),Z3635,(R u24 Z1153 24),(R u24 Z1153 24)⟩,Z1827,Z2375⟩,⟨⟨Z531,Z3245,Z531,Z531⟩,⟨(R u89 Z1324 89),Z3782,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1977,(R Z2485 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2557 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z568,Z3274,Z568,Z568⟩,⟨(R u89 Z1383 89),Z3843,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z2017⟩,⟨⟨Z162,Z2745,Z162,Z162⟩,⟨Z704,Z3363,Z704,Z704⟩,(R u94 Z1538 94),Z2170⟩,⟨⟨Z272,Z2963,Z272,Z272⟩,⟨Z989,Z3517,Z989,Z989⟩,Z1725,(R u41 Z2295 41)⟩,⟨⟨Z354,(R Z3130 u57 57),Z354,Z354⟩,⟨(R u24 Z1202 24),Z3674,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z1880,Z2399⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2616 113),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z595,Z3296,Z595,Z595⟩,⟨Z1412,Z3862,Z1412,Z1412⟩,Z2061⟩,⟨⟨Z187,Z2792,Z187,Z187⟩,⟨Z744,Z3399,Z744,Z744⟩,Z1556,(R u105 Z2211 105)⟩,⟨⟨Z292,Z3005,Z292,Z292⟩,⟨Z1052,Z3557,Z1052,Z1052⟩,Z1757,Z2333⟩,⟨⟨Z471,Z3179,Z471,Z471⟩,⟨(R u24 Z1218 24),Z3708,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R Z1922 u97 97),Z2426⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u116 Z2673 116),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z628,Z3312,Z628,Z628⟩,⟨Z1436,Z3878,Z1436,Z1436⟩,Z2077⟩,⟨⟨(R u1 Z212 1),Z2816,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z773 u80 80),Z3436,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1581,Z2240⟩,⟨⟨Z310,(R Z3047 u121 121),Z310,Z310⟩,⟨(R Z1093 u81 81),Z3595,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1796,Z2363⟩,⟨⟨Z500,Z3223,Z500,Z500⟩,⟨(R u25 Z1291 25),Z3761,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R Z1950 u40 40),Z2462⟩⟩,⟨⟨⟨Z146,(R u49 Z2699 49),Z146,Z146⟩,⟨(R Z667 u73 73),Z3331,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u94 (R u89 Z1478 89) 94),Z3904,(R u94 (R u89 Z1478 89) 94),(R u94 (R u89 Z1478 89) 94)⟩,(R u41 Z2124 41)⟩,⟨⟨Z251,Z2839,Z251,Z251⟩,⟨Z923,Z3462,Z923,Z923⟩,Z1601,Z2266⟩,⟨⟨Z333,Z3084,Z333,Z333⟩,⟨Z1164,Z3644,Z1164,Z1164⟩,(R (R Z1841 u40 40) u52 52),Z2379⟩,⟨⟨(R Z538 u9 9),Z3258,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u25 Z1344 25),Z3792,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z1992,(R u49 Z2491 49)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2587 49),Z35,Z35⟩,⟨Z575,Z3278,Z575,Z575⟩,⟨Z1400,Z3849,Z1400,Z1400⟩,Z2022⟩,⟨⟨Z175,Z2749,Z175,Z175⟩,⟨(R u94 Z716 94),Z3372,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u94 Z1542 94),(R u41 Z2183 41)⟩,⟨⟨Z277,(R Z2971 u57 57),Z277,Z277⟩,⟨(R u116 Z1019 116),Z3525,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1729,(R u105 Z2308 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3135,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1206 24),Z3680,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z1894 u33 33),Z2410⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u116 Z2661 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z612 u80 80),Z3300,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1418,Z3866,Z1418,Z1418⟩,Z2065⟩,⟨⟨Z191,Z2796,Z191,Z191⟩,⟨(R Z748 u16 16),Z3417,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1560,Z2228⟩,⟨⟨Z297,Z3009,Z297,Z297⟩,⟨(R Z1064 u17 17),Z3564,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1765,Z2341⟩,⟨⟨Z476,(R Z3183 u30 30),Z476,Z476⟩,⟨(R u24 Z1222 24),Z3716,(R u24 Z1222 24),(R u24 Z1222 24)⟩,Z1930,Z2430⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u116 Z2678 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z638,Z3318,Z638,Z638⟩,⟨Z1440,Z3882,Z1440,Z1440⟩,(R u41 Z2085 41)⟩,⟨⟨(R u65 Z225 65),Z2820,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z883,Z3443,Z883,Z883⟩,Z1585,Z2254⟩,⟨⟨Z317,Z3055,Z317,Z317⟩,⟨Z1114,Z3615,Z1114,Z1114⟩,Z1809,Z2367⟩,⟨⟨Z512,Z3228,Z512,Z512⟩,⟨(R Z1314 u30 30),Z3765,(R Z1314 u30 30),(R Z1314 u30 30)⟩,Z1965,Z2467⟩⟩,⟨⟨⟨Z150,(R u113 Z2719 113),Z150,Z150⟩,⟨Z676,Z3337,Z676,Z676⟩,⟨(R u89 Z1485 89),Z3910,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2143⟩,⟨⟨Z258,(R u116 Z2871 116),Z258,Z258⟩,⟨Z954,Z3467,Z954,Z954⟩,(R u24 Z1611 24),Z2270⟩,⟨⟨Z340,(R u116 Z3095 116),Z340,Z340⟩,⟨Z1186,Z3652,Z1186,Z1186⟩,Z1853,Z2384⟩,⟨⟨Z546,Z3262,Z546,Z546⟩,⟨(R u25 Z1355 25),Z3818,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1996,(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u116 (R u113 Z2602 113) 116),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z585,Z3282,Z585,Z585⟩,⟨Z1404,Z3854,Z1404,Z1404⟩,Z2026⟩,⟨⟨Z179,Z2753,Z179,Z179⟩,⟨Z736,Z3384,Z736,Z736⟩,(R u94 Z1546 94),Z2195⟩,⟨⟨Z284,Z2989,Z284,Z284⟩,⟨(R u116 Z1031 116),Z3542,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R Z1735 u33 33),(R u105 Z2315 105)⟩,⟨⟨Z392,(R Z3154 u121 121),Z392,Z392⟩,⟨(R u24 Z1210 24),Z3686,(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z1900,Z2414⟩⟩,⟨⟨⟨Z87,(R u116 Z2665 116),Z87,Z87⟩,⟨(R Z616 u80 80),Z3304,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1428,Z3870,Z1428,Z1428⟩,Z2069⟩,⟨⟨(R u1 Z195 1),Z2803,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z763,Z3424,Z763,Z763⟩,Z1567,Z2232⟩,⟨⟨Z302,(R Z3025 u57 57),Z302,Z302⟩,⟨Z1070,Z3575,Z1070,Z1070⟩,Z1773,Z2345⟩,⟨⟨(R Z481 u9 9),(R u94 Z3191 94),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u25 Z1257 25),Z3735,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1934,Z2434⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u49 Z2682 49),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z644 u9 9),Z3322,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1447,Z3886,Z1447,Z1447⟩,(R u105 Z2101 105)⟩,⟨⟨(R u65 Z232 65),Z2827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z904 u17 17),Z3449,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1589,Z2258⟩,⟨⟨Z321,Z3068,Z321,Z321⟩,⟨(R u94 Z1138 94),Z3619,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R Z1817 u97 97),Z2371⟩,⟨⟨Z521,Z3233,Z521,Z521⟩,⟨(R u94 (R u89 Z1320 89) 94),Z3773,(R u94 (R u89 Z1320 89) 94),(R u94 (R u89 Z1320 89) 94)⟩,(R Z1973 u118 118),Z2475⟩⟩,⟨⟨⟨Z154,(R u113 Z2726 113),Z154,Z154⟩,⟨(R (R Z692 u16 16) u30 30),Z3341,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u89 Z1492 89),Z3916,(R u89 Z1492 89),(R u89 Z1492 89)⟩,(R u105 Z2147 105)⟩,⟨⟨Z263,(R (R Z2890 u88 88) u118 118),Z263,Z263⟩,⟨(R Z960 u17 17),Z3495,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u94 Z1633 94),Z2276⟩,⟨⟨Z344,Z3108,Z344,Z344⟩,⟨Z1190,Z3658,Z1190,Z1190⟩,(R u116 Z1861 116),Z2388⟩,⟨⟨Z556,Z3266,Z556,Z556⟩,⟨(R u89 Z1369 89),Z3826,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R Z2000 u40 40),(R u49 Z2527 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u116 (R u113 Z2550 113) 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z564 u73 73),Z3271,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1380 89),Z3831,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2012⟩,⟨⟨Z159,Z2742,Z159,Z159⟩,⟨(R (R Z697 u16 16) u30 30),Z3351,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u94 Z1535 94),(R u105 Z2152 105)⟩,⟨⟨Z268,Z2960,Z268,Z268⟩,⟨Z979,Z3506,Z979,Z979⟩,Z1712,(R u41 Z2289 41)⟩,⟨⟨Z349,Z3121,Z349,Z349⟩,⟨(R Z1197 u88 88),Z3670,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z1874,Z2396⟩⟩,⟨⟨⟨Z61,(R u113 Z2613 113),Z61,Z61⟩,⟨(R Z591 u16 16),Z3293,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1409,Z3859,Z1409,Z1409⟩,Z2058⟩,⟨⟨Z184,Z2789,Z184,Z184⟩,⟨Z741,Z3394,Z741,Z741⟩,(R u94 Z1551 94),(R u105 Z2207 105)⟩,⟨⟨Z289,(R Z2997 u121 121),Z289,Z289⟩,⟨Z1045,Z3551,Z1045,Z1045⟩,Z1751,Z2329⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3164,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u24 Z1215 24),Z3703,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z1912,Z2422⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u116 Z2670 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z622,Z3309,Z622,Z622⟩,⟨Z1433,Z3875,Z1433,Z1433⟩,Z2074⟩,⟨⟨(R u1 Z206 1),Z2809,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z770,Z3432,Z770,Z770⟩,Z1573,Z2237⟩,⟨⟨Z307,Z3043,Z307,Z307⟩,⟨Z1082,Z3587,Z1082,Z1082⟩,Z1784,Z2357⟩,⟨⟨Z497,Z3211,Z497,Z497⟩,⟨(R u89 Z1277 89),Z3758,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R Z1946 u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2693 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z658,Z3327,Z658,Z658⟩,⟨(R u25 Z1466 25),Z3901,(R u25 Z1466 25),(R u25 Z1466 25)⟩,(R u41 Z2119 41)⟩,⟨⟨Z244,Z2832,Z244,Z244⟩,⟨Z920,Z3456,Z920,Z920⟩,Z1597,Z2263⟩,⟨⟨Z330,(R Z3077 u52 52),Z330,Z330⟩,⟨(R u24 Z1156 24),Z3637,(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z1833,Z2376⟩,⟨⟨Z532,Z3247,Z532,Z532⟩,⟨Z1341,Z3784,Z1341,Z1341⟩,Z1989,(R Z2486 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2558 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z569,Z3275,Z569,Z569⟩,⟨Z1392,Z3845,Z1392,Z1392⟩,Z2018⟩,⟨⟨Z172,Z2746,Z172,Z172⟩,⟨(R u94 Z705 94),Z3365,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u94 Z1539 94),(R u41 Z2171 41)⟩,⟨⟨Z273,Z2965,Z273,Z273⟩,⟨(R u24 Z1006 24),Z3521,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1726,Z2300⟩,⟨⟨(R u24 Z356 24),(R Z3131 u57 57),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1203 24),Z3675,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z1881,Z2400⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2617 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z599,Z3297,Z599,Z599⟩,⟨Z1413,Z3863,Z1413,Z1413⟩,Z2062⟩,⟨⟨Z188,Z2793,Z188,Z188⟩,⟨(R Z745 u16 16),Z3412,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1557,(R u105 Z2212 105)⟩,⟨⟨Z293,Z3006,Z293,Z293⟩,⟨Z1056,Z3559,Z1056,Z1056⟩,(R Z1761 u97 97),Z2337⟩,⟨⟨Z472,(R Z3180 u30 30),Z472,Z472⟩,⟨(R u24 Z1219 24),Z3712,(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R Z1923 u97 97),Z2427⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u116 Z2674 116),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z632,Z3313,Z632,Z632⟩,⟨Z1437,Z3879,Z1437,Z1437⟩,Z2078⟩,⟨⟨(R u1 Z213 1),Z2817,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z774 u80 80),Z3437,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1582,Z2241⟩,⟨⟨Z314,(R Z3049 u121 121),Z314,Z314⟩,⟨(R Z1094 u81 81),Z3608,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1797,Z2364⟩,⟨⟨Z501,Z3224,Z501,Z501⟩,⟨(R u25 Z1292 25),Z3762,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1955,Z2463⟩⟩,⟨⟨⟨Z147,(R u49 Z2700 49),Z147,Z147⟩,⟨(R Z669 u73 73),Z3333,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u94 (R u89 Z1479 89) 94),Z3907,(R u94 (R u89 Z1479 89) 94),(R u94 (R u89 Z1479 89) 94)⟩,(R u41 Z2125 41)⟩,⟨⟨Z255,Z2840,Z255,Z255⟩,⟨(R Z933 u81 81),Z3463,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1602,Z2267⟩,⟨⟨Z334,(R u116 Z3086 116),Z334,Z334⟩,⟨Z1165,Z3647,Z1165,Z1165⟩,(R Z1842 u52 52),Z2380⟩,⟨⟨Z543,Z3259,Z543,Z543⟩,⟨(R u25 Z1345 25),Z3801,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1993,(R u49 Z2495 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2589 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z579,Z3279,Z579,Z579⟩,⟨Z1401,Z3850,Z1401,Z1401⟩,Z2023⟩,⟨⟨Z176,Z2750,Z176,Z176⟩,⟨(R Z719 u80 80),Z3373,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u94 Z1543 94),(R u41 Z2184 41)⟩,⟨⟨Z281,Z2983,Z281,Z281⟩,⟨Z1023,Z3528,Z1023,Z1023⟩,Z1730,(R u105 Z2309 105)⟩,⟨⟨Z380,Z3139,Z380,Z380⟩,⟨(R u24 Z1207 24),Z3682,(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R Z1896 u33 33),Z2411⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u116 Z2662 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z613 u80 80),Z3301,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1425,Z3867,Z1425,Z1425⟩,Z2066⟩,⟨⟨Z192,Z2797,Z192,Z192⟩,⟨(R Z749 u16 16),Z3418,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1561,Z2229⟩,⟨⟨Z298,Z3016,Z298,Z298⟩,⟨(R Z1065 u17 17),Z3566,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1770,Z2342⟩,⟨⟨Z477,(R Z3184 u30 30),Z477,Z477⟩,⟨(R u24 Z1223 24),Z3719,(R u24 Z1223 24),(R u24 Z1223 24)⟩,Z1931,Z2431⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u116 Z2679 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z639 u9 9),Z3319,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1441,Z3883,Z1441,Z1441⟩,(R u41 Z2086 41)⟩,⟨⟨(R u65 Z226 65),Z2821,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z895,Z3445,Z895,Z895⟩,Z1586,Z2255⟩,⟨⟨Z318,Z3056,Z318,Z318⟩,⟨(R Z1120 u30 30),Z3616,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1810,Z2368⟩,⟨⟨Z517,Z3229,Z517,Z517⟩,⟨(R u94 (R u89 Z1315 89) 94),Z3767,(R u94 (R u89 Z1315 89) 94),(R u94 (R u89 Z1315 89) 94)⟩,Z1968,Z2469⟩⟩,⟨⟨⟨Z151,(R u113 Z2720 113),Z151,Z151⟩,⟨Z678,Z3338,Z678,Z678⟩,⟨(R u89 Z1486 89),Z3911,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R u105 Z2144 105)⟩,⟨⟨Z260,(R u116 Z2872 116),Z260,Z260⟩,⟨Z956,Z3488,Z956,Z956⟩,Z1613,Z2271⟩,⟨⟨Z341,Z3101,Z341,Z341⟩,⟨Z1187,Z3653,Z1187,Z1187⟩,(R u116 Z1854 116),Z2385⟩,⟨⟨Z547,Z3263,Z547,Z547⟩,⟨(R u25 Z1357 25),Z3821,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1997,(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u116 (R u113 Z2603 113) 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z586 u16 16),Z3283,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1405,Z3855,Z1405,Z1405⟩,Z2027⟩,⟨⟨Z180,Z2754,Z180,Z180⟩,⟨Z737,Z3385,Z737,Z737⟩,(R u94 Z1547 94),(R u105 Z2197 105)⟩,⟨⟨Z285,Z2991,Z285,Z285⟩,⟨(R u116 Z1035 116),Z3543,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R Z1736 u33 33),(R u105 Z2319 105)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z3156 u121 121),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1211 24),Z3688,(R u24 Z1211 24),(R u24 Z1211 24)⟩,Z1901,Z2415⟩⟩,⟨⟨⟨Z88,(R u116 Z2666 116),Z88,Z88⟩,⟨(R Z617 u80 80),Z3305,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1429,Z3871,Z1429,Z1429⟩,Z2070⟩,⟨⟨(R u1 Z199 1),Z2804,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z764,Z3425,Z764,Z764⟩,Z1568,Z2233⟩,⟨⟨Z303,Z3030,Z303,Z303⟩,⟨Z1071,Z3578,Z1071,Z1071⟩,Z1774,Z2346⟩,⟨⟨(R Z482 u9 9),(R u94 Z3194 94),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u25 Z1261 25),Z3738,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1942,Z2435⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2686 49),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z646,Z3323,Z646,Z646⟩,⟨(R u25 Z1458 25),Z3893,(R u25 Z1458 25),(R u25 Z1458 25)⟩,(R u105 Z2102 105)⟩,⟨⟨(R u65 Z233 65),Z2828,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z905 u17 17),Z3451,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1593,Z2259⟩,⟨⟨Z323,(R Z3073 u52 52),Z323,Z323⟩,⟨(R (R Z1144 u88 88) u118 118),Z3620,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,Z1818,Z2372⟩,⟨⟨Z522,Z3234,Z522,Z522⟩,⟨(R u94 (R u89 Z1321 89) 94),Z3774,(R u94 (R u89 Z1321 89) 94),(R u94 (R u89 Z1321 89) 94)⟩,(R Z1974 u118 118),Z2478⟩⟩,⟨⟨⟨Z155,(R Z2731 u118 118),Z155,Z155⟩,⟨(R Z693 u16 16),Z3342,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u94 Z1528 94),(R u105 Z2148 105)⟩,⟨⟨Z264,Z2946,Z264,Z264⟩,⟨(R Z962 u17 17),Z3496,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u94 Z1636 94),(R u41 Z2281 41)⟩,⟨⟨Z345,Z3109,Z345,Z345⟩,⟨Z1191,Z3660,Z1191,Z1191⟩,Z1862,Z2389⟩,⟨⟨Z557,Z3267,Z557,Z557⟩,⟨(R u89 Z1370 89),Z3827,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R Z2001 u40 40),(R u49 Z2528 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u116 (R u113 Z2551 113) 116),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z565,Z3272,Z565,Z565⟩,⟨(R u89 Z1381 89),Z3832,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2015⟩,⟨⟨Z160,Z2743,Z160,Z160⟩,⟨Z702,Z3357,Z702,Z702⟩,(R u94 Z1536 94),(R u105 Z2153 105)⟩,⟨⟨Z269,Z2961,Z269,Z269⟩,⟨(R Z986 u81 81),Z3512,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1723,(R u41 Z2293 41)⟩,⟨⟨Z352,Z3125,Z352,Z352⟩,⟨(R Z1198 u88 88),Z3671,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z1875,Z2397⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2614 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z593,Z3294,Z593,Z593⟩,⟨Z1410,Z3860,Z1410,Z1410⟩,Z2059⟩,⟨⟨Z185,Z2790,Z185,Z185⟩,⟨Z742,Z3395,Z742,Z742⟩,Z1553,(R u105 Z2208 105)⟩,⟨⟨Z290,Z2999,Z290,Z290⟩,⟨Z1050,Z3553,Z1050,Z1050⟩,Z1752,Z2331⟩,⟨⟨Z459,Z3166,Z459,Z459⟩,⟨(R u24 Z1216 24),Z3704,(R u24 Z1216 24),(R u24 Z1216 24)⟩,Z1913,Z2423⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u116 Z2671 116),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z626,Z3310,Z626,Z626⟩,⟨Z1434,Z3876,Z1434,Z1434⟩,Z2075⟩,⟨⟨(R u1 Z207 1),Z2813,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z771 u80 80),Z3433,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1575,Z2238⟩,⟨⟨Z308,Z3044,Z308,Z308⟩,⟨Z1083,Z3589,Z1083,Z1083⟩,(R Z1789 u33 33),Z2358⟩,⟨⟨Z498,Z3221,Z498,Z498⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3759,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R Z1947 u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨⟨Z139,(R u49 Z2694 49),Z139,Z139⟩,⟨Z660,Z3328,Z660,Z660⟩,⟨(R Z1471 u30 30),Z3902,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u41 Z2121 41)⟩,⟨⟨Z247,Z2833,Z247,Z247⟩,⟨Z921,Z3458,Z921,Z921⟩,Z1598,Z2264⟩,⟨⟨Z331,(R Z3078 u52 52),Z331,Z331⟩,⟨(R u24 Z1157 24),Z3639,(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R (R Z1839 u40 40) u52 52),Z2377⟩,⟨⟨(R Z533 u9 9),Z3251,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u25 Z1342 25),Z3787,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1990,(R Z2487 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z573,Z3276,Z573,Z573⟩,⟨Z1394,Z3847,Z1394,Z1394⟩,Z2019⟩,⟨⟨Z173,Z2747,Z173,Z173⟩,⟨(R u94 Z707 94),Z3366,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u94 Z1540 94),(R u41 Z2173 41)⟩,⟨⟨Z275,(R Z2968 u57 57),Z275,Z275⟩,⟨(R Z1013 u52 52),Z3522,(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1727,(R u105 Z2303 105)⟩,⟨⟨(R u24 Z359 24),Z3133,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1204 24),Z3677,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z1886,Z2401⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u116 Z2659 116),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z600,Z3298,Z600,Z600⟩,⟨Z1414,Z3864,Z1414,Z1414⟩,Z2063⟩,⟨⟨Z189,Z2794,Z189,Z189⟩,⟨(R Z746 u16 16),Z3413,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1558,Z2221⟩,⟨⟨Z294,Z3007,Z294,Z294⟩,⟨Z1057,Z3560,Z1057,Z1057⟩,(R Z1762 u97 97),Z2338⟩,⟨⟨Z474,(R Z3181 u30 30),Z474,Z474⟩,⟨(R u24 Z1220 24),Z3713,(R u24 Z1220 24),(R u24 Z1220 24)⟩,Z1924,Z2428⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u116 Z2675 116),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z633,Z3316,Z633,Z633⟩,⟨Z1438,Z3880,Z1438,Z1438⟩,Z2081⟩,⟨⟨Z218,Z2818,Z218,Z218⟩,⟨(R Z775 u80 80),Z3439,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1583,Z2242⟩,⟨⟨Z315,(R Z3051 u121 121),Z315,Z315⟩,⟨Z1095,Z3613,Z1095,Z1095⟩,Z1798,Z2365⟩,⟨⟨(R Z509 u73 73),Z3226,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u25 Z1296 25),Z3763,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1957,Z2464⟩⟩,⟨⟨⟨Z148,Z2705,Z148,Z148⟩,⟨(R Z670 u73 73),Z3334,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u94 (R u89 Z1480 89) 94),Z3908,(R u94 (R u89 Z1480 89) 94),(R u94 (R u89 Z1480 89) 94)⟩,(R u41 Z2126 41)⟩,⟨⟨Z256,(R u24 Z2844 24),Z256,Z256⟩,⟨(R Z934 u81 81),Z3464,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1605,Z2268⟩,⟨⟨Z335,(R u116 Z3092 116),Z335,Z335⟩,⟨Z1174,Z3649,Z1174,Z1174⟩,(R (R Z1843 u40 40) u52 52),Z2381⟩,⟨⟨Z544,Z3260,Z544,Z544⟩,⟨(R u25 Z1353 25),Z3806,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z1994,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2591 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z580,Z3280,Z580,Z580⟩,⟨Z1402,Z3852,Z1402,Z1402⟩,Z2024⟩,⟨⟨Z177,Z2751,Z177,Z177⟩,⟨Z724,Z3375,Z724,Z724⟩,(R u94 Z1544 94),(R u41 Z2185 41)⟩,⟨⟨Z282,Z2985,Z282,Z282⟩,⟨(R u116 Z1024 116),Z3536,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1731,(R u105 Z2313 105)⟩,⟨⟨Z383,Z3146,Z383,Z383⟩,⟨(R u24 Z1208 24),Z3683,(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R Z1897 u33 33),Z2412⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u116 Z2663 116),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z614 u80 80),Z3302,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1426,Z3868,Z1426,Z1426⟩,Z2067⟩,⟨⟨Z193,Z2801,Z193,Z193⟩,⟨Z750,Z3420,Z750,Z750⟩,Z1562,Z2230⟩,⟨⟨Z299,Z3018,Z299,Z299⟩,⟨(R Z1067 u17 17),Z3569,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1771,Z2343⟩,⟨⟨Z478,(R u94 Z3188 94),Z478,Z478⟩,⟨(R u24 Z1224 24),Z3724,(R u24 Z1224 24),(R u24 Z1224 24)⟩,Z1932,Z2432⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u116 Z2680 116),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z640 u9 9),Z3320,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1443,Z3884,Z1443,Z1443⟩,(R u41 Z2090 41)⟩,⟨⟨(R u65 Z227 65),Z2822,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z898,Z3446,Z898,Z898⟩,Z1587,Z2256⟩,⟨⟨Z319,Z3062,Z319,Z319⟩,⟨(R u94 Z1126 94),Z3617,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R Z1812 u97 97),Z2369⟩,⟨⟨Z518,Z3231,Z518,Z518⟩,⟨(R u89 Z1317 89),Z3769,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z1971 u118 118),Z2472⟩⟩,⟨⟨⟨Z152,(R u113 Z2724 113),Z152,Z152⟩,⟨Z680,Z3339,Z680,Z680⟩,⟨(R u89 Z1490 89),Z3914,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u105 Z2145 105)⟩,⟨⟨Z261,Z2874,Z261,Z261⟩,⟨(R Z957 u17 17),Z3491,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u24 Z1624 24),Z2272⟩,⟨⟨Z342,Z3105,Z342,Z342⟩,⟨Z1188,Z3654,Z1188,Z1188⟩,(R u116 Z1858 116),Z2386⟩,⟨⟨Z548,Z3264,Z548,Z548⟩,⟨Z1366,Z3822,Z1366,Z1366⟩,(R Z1998 u40 40),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u116 (R u113 Z2604 113) 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z587 u16 16),Z3284,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1406,Z3856,Z1406,Z1406⟩,Z2028⟩,⟨⟨Z181,Z2756,Z181,Z181⟩,⟨Z738,Z3390,Z738,Z738⟩,(R u94 Z1548 94),(R u105 Z2198 105)⟩,⟨⟨Z286,Z2992,Z286,Z286⟩,⟨(R Z1036 u88 88),Z3546,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z1737 u33 33),(R u105 Z2320 105)⟩,⟨⟨(R Z402 u88 88),(R Z3157 u121 121),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1212 24),Z3697,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z1905,Z2416⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u116 Z2667 116),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z618,Z3306,Z618,Z618⟩,⟨Z1430,Z3872,Z1430,Z1430⟩,Z2071⟩,⟨⟨(R u1 Z200 1),Z2805,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z767,Z3427,Z767,Z767⟩,Z1569,Z2234⟩,⟨⟨Z304,Z3031,Z304,Z304⟩,⟨Z1072,Z3581,Z1072,Z1072⟩,Z1775,Z2347⟩,⟨⟨(R Z483 u9 9),(R u94 Z3200 94),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3739,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1943,(R Z2456 u40 40)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2687 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z647,Z3324,Z647,Z647⟩,⟨(R u25 Z1459 25),Z3896,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u105 Z2106 105)⟩,⟨⟨(R u65 Z237 65),Z2829,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z906 u17 17),Z3452,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1594,Z2260⟩,⟨⟨Z326,(R Z3074 u52 52),Z326,Z326⟩,⟨Z1148,Z3632,Z1148,Z1148⟩,Z1820,Z2373⟩,⟨⟨Z529,Z3235,Z529,Z529⟩,⟨(R u89 Z1322 89),Z3776,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R Z1975 u118 118),(R Z2483 u80 80)⟩⟩,⟨⟨⟨Z156,Z2736,Z156,Z156⟩,⟨(R (R Z694 u16 16) u30 30),Z3343,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u94 Z1529 94),(R u105 Z2149 105)⟩,⟨⟨Z265,Z2957,Z265,Z265⟩,⟨Z967,Z3500,Z967,Z967⟩,Z1639,(R u41 Z2282 41)⟩,⟨⟨Z346,Z3115,Z346,Z346⟩,⟨Z1194,Z3665,Z1194,Z1194⟩,Z1866,Z2390⟩,⟨⟨(R Z560 u73 73),Z3268,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u89 Z1371 89),Z3828,(R u89 Z1371 89),(R u89 Z1371 89)⟩,(R Z2002 u40 40),(R u49 Z2530 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u116 (R u113 Z2552 113) 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z567,Z3273,Z567,Z567⟩,⟨(R u89 Z1382 89),Z3842,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z2016⟩,⟨⟨Z161,Z2744,Z161,Z161⟩,⟨(R u94 Z703 94),Z3361,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u94 Z1537 94),Z2169⟩,⟨⟨Z270,Z2962,Z270,Z270⟩,⟨(R Z988 u81 81),Z3515,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1724,(R u41 Z2294 41)⟩,⟨⟨Z353,(R Z3126 u57 57),Z353,Z353⟩,⟨(R Z1199 u88 88),Z3672,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z1879,Z2398⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2615 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z594,Z3295,Z594,Z594⟩,⟨Z1411,Z3861,Z1411,Z1411⟩,Z2060⟩,⟨⟨Z186,Z2791,Z186,Z186⟩,⟨Z743,Z3397,Z743,Z743⟩,Z1555,(R u105 Z2209 105)⟩,⟨⟨Z291,Z3004,Z291,Z291⟩,⟨Z1051,Z3555,Z1051,Z1051⟩,Z1755,Z2332⟩,⟨⟨Z470,Z3175,Z470,Z470⟩,⟨(R u24 Z1217 24),Z3706,(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R Z1919 u97 97),Z2424⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u116 Z2672 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z627,Z3311,Z627,Z627⟩,⟨Z1435,Z3877,Z1435,Z1435⟩,Z2076⟩,⟨⟨(R u1 Z211 1),Z2815,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z772 u80 80),Z3434,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1579,Z2239⟩,⟨⟨Z309,(R Z3046 u121 121),Z309,Z309⟩,⟨Z1084,Z3591,Z1084,Z1084⟩,(R Z1791 u33 33),Z2359⟩,⟨⟨Z499,Z3222,Z499,Z499⟩,⟨Z1288,Z3760,Z1288,Z1288⟩,(R Z1948 u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨⟨Z141,(R u49 Z2698 49),Z141,Z141⟩,⟨(R Z666 u73 73),Z3330,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u94 (R u89 Z1474 89) 94),Z3903,(R u94 (R u89 Z1474 89) 94),(R u94 (R u89 Z1474 89) 94)⟩,(R u41 Z2123 41)⟩,⟨⟨Z249,Z2834,Z249,Z249⟩,⟨Z922,Z3460,Z922,Z922⟩,Z1599,Z2265⟩,⟨⟨Z332,(R u116 Z3080 116),Z332,Z332⟩,⟨(R u24 Z1158 24),Z3641,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R Z1840 u40 40),Z2378⟩,⟨⟨(R Z536 u9 9),Z3253,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u25 Z1343 25),Z3789,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1991,(R u49 Z2490 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2586 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z574,Z3277,Z574,Z574⟩,⟨Z1399,Z3848,Z1399,Z1399⟩,Z2020⟩,⟨⟨Z174,Z2748,Z174,Z174⟩,⟨(R u94 Z714 94),Z3370,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u94 Z1541 94),(R u41 Z2174 41)⟩,⟨⟨Z276,(R Z2970 u57 57),Z276,Z276⟩,⟨Z1018,Z3524,Z1018,Z1018⟩,Z1728,(R u105 Z2307 105)⟩,⟨⟨(R u24 Z365 24),Z3134,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1205 24),Z3679,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z1891,Z2402⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u116 Z2660 116),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z601,Z3299,Z601,Z601⟩,⟨Z1415,Z3865,Z1415,Z1415⟩,Z2064⟩,⟨⟨Z190,Z2795,Z190,Z190⟩,⟨(R Z747 u16 16),Z3415,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1559,Z2223⟩,⟨⟨Z295,Z3008,Z295,Z295⟩,⟨(R Z1063 u17 17),Z3561,(R Z1063 u17 17),(R Z1063 u17 17)⟩,(R Z1763 u97 97),Z2339⟩,⟨⟨Z475,(R Z3182 u30 30),Z475,Z475⟩,⟨(R u24 Z1221 24),Z3715,(R u24 Z1221 24),(R u24 Z1221 24)⟩,Z1929,Z2429⟩⟩,⟨⟨⟨Z113,(R u116 Z2676 116),Z113,Z113⟩,⟨Z634,Z3317,Z634,Z634⟩,⟨Z1439,Z3881,Z1439,Z1439⟩,Z2082⟩,⟨⟨(R u65 Z221 65),Z2819,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z776,Z3441,Z776,Z776⟩,Z1584,Z2243⟩,⟨⟨Z316,Z3052,Z316,Z316⟩,⟨(R u24 Z1111 24),Z3614,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z1800,Z2366⟩,⟨⟨(R Z510 u73 73),Z3227,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u25 Z1298 25),Z3764,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1959,Z2466⟩⟩,⟨⟨⟨Z149,(R u113 Z2718 113),Z149,Z149⟩,⟨Z671,Z3335,Z671,Z671⟩,⟨(R u89 Z1484 89),Z3909,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u41 Z2127 41)⟩,⟨⟨Z257,(R (R Z2861 u40 40) u52 52),Z257,Z257⟩,⟨Z936,Z3465,Z936,Z936⟩,Z1606,Z2269⟩,⟨⟨Z336,(R u116 Z3093 116),Z336,Z336⟩,⟨Z1185,Z3651,Z1185,Z1185⟩,(R (R Z1844 u40 40) u52 52),Z2382⟩,⟨⟨Z545,Z3261,Z545,Z545⟩,⟨(R u25 Z1354 25),Z3813,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z1995,(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z2600 u52 52),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z581,Z3281,Z581,Z581⟩,⟨Z1403,Z3853,Z1403,Z1403⟩,Z2025⟩,⟨⟨Z178,Z2752,Z178,Z178⟩,⟨Z735,Z3378,Z735,Z735⟩,(R u94 Z1545 94),(R u41 Z2186 41)⟩,⟨⟨Z283,Z2988,Z283,Z283⟩,⟨(R u116 Z1025 116),Z3540,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R Z1734 u33 33),(R u105 Z2314 105)⟩,⟨⟨Z386,Z3147,Z386,Z386⟩,⟨(R u24 Z1209 24),Z3684,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z1899,Z2413⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u116 Z2664 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z615,Z3303,Z615,Z615⟩,⟨Z1427,Z3869,Z1427,Z1427⟩,Z2068⟩,⟨⟨Z194,Z2802,Z194,Z194⟩,⟨Z761,Z3422,Z761,Z761⟩,Z1563,Z2231⟩,⟨⟨Z300,(R Z3023 u57 57),Z300,Z300⟩,⟨(R Z1068 u17 17),Z3570,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1772,Z2344⟩,⟨⟨(R Z480 u9 9),Z3190,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u25 Z1256 25),Z3733,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1933,Z2433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2681,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z643 u9 9),Z3321,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1444,Z3885,Z1444,Z1444⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u65 Z231 65),Z2823,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z902,Z3447,Z902,Z902⟩,Z1588,Z2257⟩,⟨⟨Z320,Z3065,Z320,Z320⟩,⟨(R u94 Z1129 94),Z3618,(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R Z1815 u97 97),Z2370⟩,⟨⟨Z519,Z3232,Z519,Z519⟩,⟨(R u94 (R u89 Z1319 89) 94),Z3771,(R u94 (R u89 Z1319 89) 94),(R u94 (R u89 Z1319 89) 94)⟩,Z1972,Z2473⟩⟩,⟨⟨⟨Z153,(R u113 Z2725 113),Z153,Z153⟩,⟨Z689,Z3340,Z689,Z689⟩,⟨(R u89 Z1491 89),Z3915,(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R u105 Z2146 105)⟩,⟨⟨Z262,(R u116 Z2883 116),Z262,Z262⟩,⟨(R Z958 u17 17),Z3493,(R Z958 u17 17),(R Z958 u17 17)⟩,(R (R Z1629 u16 16) u30 30),Z2273⟩,⟨⟨Z343,Z3107,Z343,Z343⟩,⟨Z1189,Z3656,Z1189,Z1189⟩,(R u116 Z1860 116),Z2387⟩,⟨⟨Z555,Z3265,Z555,Z555⟩,⟨(R u89 Z1368 89),Z3823,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R Z1999 u40 40),Z2522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u116 (R u113 Z2605 113) 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z588 u16 16),Z3291,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1407,Z3857,Z1407,Z1407⟩,Z2029⟩,⟨⟨Z182,Z2757,Z182,Z182⟩,⟨Z739,Z3392,Z739,Z739⟩,(R u94 Z1549 94),(R u105 Z2199 105)⟩,⟨⟨Z287,(R Z2994 u121 121),Z287,Z287⟩,⟨Z1042,Z3547,Z1042,Z1042⟩,Z1749,(R u105 Z2321 105)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3158,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),Z3699,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z1906,Z2417⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u116 Z2668 116),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z620,Z3307,Z620,Z620⟩,⟨Z1431,Z3873,Z1431,Z1431⟩,Z2072⟩,⟨⟨(R u1 Z201 1),Z2806,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z768,Z3428,Z768,Z768⟩,Z1571,Z2235⟩,⟨⟨Z305,Z3032,Z305,Z305⟩,⟨Z1076,Z3582,Z1076,Z1076⟩,Z1782,Z2348⟩,⟨⟨(R Z484 u9 9),(R u94 Z3203 94),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u89 Z1272 89),Z3741,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1944,(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2688 49),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z648,Z3325,Z648,Z648⟩,⟨(R u25 Z1460 25),Z3897,(R u25 Z1460 25),(R u25 Z1460 25)⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R u65 Z238 65),Z2830,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z907 u17 17),Z3454,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1595,Z2261⟩,⟨⟨Z328,Z3075,Z328,Z328⟩,⟨(R u24 Z1152 24),Z3633,(R u24 Z1152 24),(R u24 Z1152 24)⟩,Z1822,Z2374⟩,⟨⟨Z530,Z3236,Z530,Z530⟩,⟨(R u89 Z1323 89),Z3778,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R Z1976 u118 118),(R Z2484 u80 80)⟩⟩,⟨⟨⟨Z157,Z2737,Z157,Z157⟩,⟨(R (R Z695 u16 16) u30 30),Z3345,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u94 Z1530 94),(R u105 Z2150 105)⟩,⟨⟨Z266,Z2958,Z266,Z266⟩,⟨Z968,Z3503,Z968,Z968⟩,(R u94 Z1645 94),(R u41 Z2283 41)⟩,⟨⟨Z347,Z3119,Z347,Z347⟩,⟨(R Z1195 u88 88),Z3666,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z1871,Z2391⟩,⟨⟨(R Z561 u73 73),Z3269,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u89 Z1378 89),Z3829,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2009,(R u49 Z2532 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700452 ok700452)
