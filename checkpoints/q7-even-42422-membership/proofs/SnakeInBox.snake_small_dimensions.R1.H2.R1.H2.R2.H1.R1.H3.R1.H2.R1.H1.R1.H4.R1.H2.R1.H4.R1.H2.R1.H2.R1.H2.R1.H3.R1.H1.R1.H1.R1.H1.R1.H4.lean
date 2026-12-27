import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s700168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69825498701915) (lf 57349) (lf 57349)) (node (lf 10268876937) (lf 1144052860663316666) (lf 10268876937) (lf 10268876937)) (node (lf 132503030833297) (lf 3440987) (lf 132503030833297) (lf 132503030833297)) (lf 14564270279)) (node (node (lf 40134926082057) (lf 2007269) (lf 40134926082057) (lf 40134926082057)) (node (lf 10671579279) (lf 14167666970339759095872) (lf 10671579279) (lf 10671579279)) (node (lf 66524279136281) (lf 3416479) (lf 66524279136281) (lf 66524279136281)) (lf 12322920480632667160590)) (node (node (lf 95117487743109) (lf 62129722712141) (lf 95117487743109) (lf 95117487743109)) (node (lf 10847144912192706764806) (lf 3391773) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 95509714816837451367415836) (lf 102762974726248130400518164)) (node (node (lf 14026940557) (lf 66528306045013) (lf 14026940557) (lf 14026940557)) (node (lf 11068316684945203691532) (lf 3309885) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12953575613) (lf 136903761928345))) (node (node (node (lf 4630683653) (lf 105785658228184424664186910) (lf 4630683653) (lf 4630683653)) (node (lf 10404369013426366930954) (lf 139104664395965) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12483739828) (lf 3490145) (lf 12483739828) (lf 12483739828)) (lf 58829979607051)) (node (node (lf 7379454313395251101828) (lf 1892519) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10537345169) (lf 3424517) (lf 10537345169) (lf 10537345169)) (node (lf 101717107875993) (lf 1425454) (lf 101717107875993) (lf 101717107875993)) (lf 8781650092566125297862)) (node (node (lf 43431850270731) (lf 110016824868412175078228012) (lf 43431850270731) (lf 43431850270731)) (node (lf 10920724715757726105608) (lf 3260711) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 139100905906333) (lf 7986733143)) (node (node (lf 10182981046451145187332) (lf 2023543) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 846771849111306380) (lf 3293509) (lf 846771849111306380) (lf 846771849111306380)) (lf 46734412128261) (lf 14832853195))) (node (node (node (lf 1543626759) (lf 140202699579551) (lf 1543626759) (lf 1543626759)) (node (lf 51131384569877) (lf 140204578824383) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685058197) (lf 3211631) (lf 12685058197) (lf 12685058197)) (lf 51132458688525)) (node (node (lf 10403029131) (lf 16711983305) (lf 10403029131) (lf 10403029131)) (node (lf 1351717) (lf 3178765) (lf 1351717) (lf 1351717)) (lf 4094124059) (lf 123709085556937)) (node (node (lf 113809185431687) (lf 61029808201775) (lf 113809185431687) (lf 113809185431687)) (node (lf 32438747504683) (lf 3457325) (lf 32438747504683) (lf 32438747504683)) (lf 69823216705583) (lf 53332287348809)) (node (node (lf 30238247673863) (lf 1144050110474928310) (lf 30238247673863) (lf 30238247673863)) (node (lf 105015240155307) (lf 3293515) (lf 105015240155307) (lf 105015240155307)) (lf 47834058006599) (lf 68725987057749))) (node (node (node (lf 1122313) (lf 1013431976714764496) (lf 1122313) (lf 1122313)) (node (lf 1302559) (lf 8523817025) (lf 1302559) (lf 1302559)) (node (lf 12416639143) (lf 3211639) (lf 12416639143) (lf 12416639143)) (lf 990906280989769924)) (node (node (lf 15944059559941) (lf 7315742795) (lf 15944059559941) (lf 15944059559941)) (node (lf 99517413499013) (lf 3227927) (lf 99517413499013) (lf 99517413499013)) (lf 35738222026781) (lf 745557)) (node (node (lf 1187857) (lf 140203773452495) (lf 1187857) (lf 1187857)) (node (lf 102816082649227) (lf 3424565) (lf 102816082649227) (lf 102816082649227)) (lf 140200686117023) (lf 103972048137830297584173128)) (node (node (lf 31337759301653) (lf 69827377979483) (lf 31337759301653) (lf 31337759301653)) (node (lf 8781505959233624260750) (lf 3277139) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 118211393151111) (lf 123709890928845)))) (node (node (node (node (lf 1106053) (lf 53332690001951) (lf 1106053) (lf 1106053)) (node (lf 1269787) (lf 8389615677) (lf 1269787) (lf 1269787)) (node (lf 132504104607889) (lf 3244381) (lf 132504104607889) (lf 132504104607889)) (lf 14027399365)) (node (node (lf 92919001325703) (lf 16443547813) (lf 92919001325703) (lf 92919001325703)) (node (lf 122606218043535) (lf 3195139) (lf 122606218043535) (lf 122606218043535)) (node (lf 31339638497305) (lf 3178881) (lf 31339638497305) (lf 31339638497305)) (lf 122609573945547)) (node (node (lf 112711552868493) (lf 59930564993069) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005338443943) (lf 3522845) (lf 127005338443943) (lf 127005338443943)) (lf 103916399599773) (lf 14832804037)) (node (node (lf 1220629) (lf 13724936101521842143284) (lf 1220629) (lf 1220629)) (node (lf 11068532865973856010252) (lf 3326271) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12953559225) (lf 1794139))) (node (node (node (lf 10000343173) (lf 123710025195679) (lf 10000343173) (lf 10000343173)) (node (lf 981871590655615114) (lf 139104999932092) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 3825639445) (lf 3195235) (lf 3825639445) (lf 3825639445)) (lf 129206509478091)) (node (node (lf 1138699) (lf 16577781959) (lf 1138699) (lf 1138699)) (node (lf 15100780689) (lf 3522821) (lf 15100780689) (lf 15100780689)) (node (lf 106115288703129) (lf 1687630) (lf 106115288703129) (lf 106115288703129)) (lf 8781650092566125265038)) (node (node (lf 25840603766799) (lf 62129856929839) (lf 25840603766799) (lf 25840603766799)) (node (lf 1333096278779019272) (lf 3408169) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 9298010295745849426076) (lf 103367511432038939215052822)) (node (node (lf 99516339658901) (lf 13798732086666477748310) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026049810471) (lf 3260743) (lf 61026049810471) (lf 61026049810471)) (lf 11953940565911115702276) (lf 16846151899))) (node (node (node (lf 79187223900077411688054791) (lf 9371950412022486253726) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10478164998020038606868) (lf 1148555360443678942) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16443154581) (lf 3375473) (lf 16443154581) (lf 16443154581)) (lf 59928551661581)) (node (node (lf 13624270987) (lf 16712081577) (lf 13624270987) (lf 13624270987)) (node (lf 29139809902597) (lf 3440913) (lf 29139809902597) (lf 29139809902597)) (lf 94905178124558541550600218) (lf 123709085556881)) (node (node (lf 113810124955787) (lf 140203907735787) (lf 113810124955787) (lf 113810124955787)) (node (lf 58826892337163) (lf 3408175) (lf 58826892337163) (lf 58826892337163)) (lf 69823216672799) (lf 48934106505241)) (node (node (lf 47832447049751) (lf 13872496543863466033208) (lf 47832447049751) (lf 47832447049751)) (node (lf 131403519221927) (lf 3457357) (lf 131403519221927) (lf 131403519221927)) (lf 47833655336967) (lf 68725987057693))) (node (node (node (lf 22541666164743) (lf 194620672491620) (lf 22541666164743) (lf 22541666164743)) (node (lf 34636696870927) (lf 8389599345) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292311) (lf 3309943) (lf 12819292311) (lf 12819292311)) (lf 990904631520952460)) (node (node (lf 42333143965709) (lf 7449960491) (lf 42333143965709) (lf 42333143965709)) (node (lf 1026919682362613892) (lf 3375385) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 68723570860061) (lf 1794261)) (node (node (lf 1224988445433233416) (lf 9372026984762366017742) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1053944578930204810) (lf 3359031) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 105015642808479) (lf 136904298930391)) (node (node (lf 48932092846103) (lf 13946306041455445884986) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030849709) (lf 3424597) (lf 132503030849709) (lf 132503030849709)) (lf 1035945575865442438) (lf 123709890863261)))) (node (node (node (node (lf 1089541) (lf 69825364451407) (lf 1089541) (lf 1089541)) (node (lf 32437539397643) (lf 8389369917) (lf 32437539397643) (lf 32437539397643)) (node (lf 8855301943827363070096) (lf 3244383) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 50033081294923)) (node (node (lf 92918464454789) (lf 7449927751) (lf 92918464454789) (lf 92918464454789)) (node (lf 12953313437) (lf 3260675) (lf 12953313437) (lf 12953313437)) (node (lf 66524816023593) (lf 3309953) (lf 66524816023593) (lf 66524816023593)) (lf 122609573945487)) (node (node (lf 112711552966797) (lf 68727060930637) (lf 112711552966797) (lf 112711552966797)) (node (lf 1035923583082487942) (lf 3473695) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115557138589) (lf 14295802005)) (node (node (lf 29138736029701) (lf 136905641205941) (lf 29138736029701) (lf 29138736029701)) (node (lf 103915460059301) (lf 3440961) (lf 103915460059301) (lf 103915460059301)) (lf 1613893) (lf 6376087627))) (node (node (node (lf 11074117765) (lf 140202833862863) (lf 11074117765) (lf 11074117765)) (node (lf 15944730714125) (lf 8523735103) (lf 15944730714125) (lf 15944730714125)) (node (lf 3557072917) (lf 3342691) (lf 3557072917) (lf 3557072917)) (lf 129206509461643)) (node (node (lf 5033271307) (lf 16175128777) (lf 5033271307) (lf 5033271307)) (node (lf 15101075609) (lf 3424519) (lf 15101075609) (lf 15101075609)) (node (lf 106115288604825) (lf 2064508) (lf 106115288604825) (lf 106115288604825)) (lf 132505178595533)) (node (node (lf 43432789794827) (lf 69826572574799) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416524455) (lf 3522857) (lf 12416524455) (lf 12416524455)) (lf 69823350956091) (lf 14564384919)) (node (node (lf 810733705035423876) (lf 140204444672231) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 61027123585063) (lf 3408201) (lf 61027123585063) (lf 61027123585063)) (lf 125908377215173) (lf 9224371956933029609626))) (node (node (node (lf 13355786375) (lf 6510321753) (lf 13355786375) (lf 13355786375)) (node (lf 14832345243) (lf 1148553160883421374) (lf 14832345243) (lf 14832345243)) (node (lf 3825655847) (lf 3482023) (lf 3825655847) (lf 3825655847)) (lf 12249124504285601153036)) (node (node (lf 7453250302387237781643) (lf 1117024664420122792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 55528357404677) (lf 3178773) (lf 55528357404677) (lf 55528357404677)) (lf 12819325099) (lf 132505178546321)) (node (node (lf 113811198697607) (lf 132507192058063) (lf 113811198697607) (lf 113811198697607)) (node (lf 10994736881380184383498) (lf 3522863) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 106115691405487) (lf 53332287332377)) (node (node (lf 118209782161559) (lf 16712130777) (lf 118209782161559) (lf 118209782161559)) (node (lf 131403384971431) (lf 3408207) (lf 131403384971431) (lf 131403384971431)) (lf 56630151012359) (lf 105181121531399715726983244))) (node (node (node (lf 22541129293829) (lf 15705358564) (lf 22541129293829) (lf 22541129293829)) (node (lf 52228882882575) (lf 8389533761) (lf 52228882882575) (lf 52228882882575)) (node (lf 16577388695) (lf 3187075) (lf 16577388695) (lf 16577388695)) (lf 61028197556295)) (node (node (lf 42334217674757) (lf 16846282987) (lf 42334217674757) (lf 42334217674757)) (node (lf 25841275035655) (lf 3490073) (lf 25841275035655) (lf 25841275035655)) (lf 35738221912093) (lf 6241853525)) (node (node (lf 9731956877) (lf 1974385) (lf 9731956877) (lf 9731956877)) (node (lf 24741897609229) (lf 3211577) (lf 24741897609229) (lf 24741897609229)) (lf 7084410014100092207262) (lf 123709622493385)) (node (node (lf 10330428896601853558792) (lf 140204713140443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751783057) (lf 3424599) (lf 106114751783057) (lf 106114751783057)) (lf 1477229061188665412) (lf 139103053717661)))) (node (node (node (node (lf 1409392645) (lf 52232641437727) (lf 1409392645) (lf 1409392645)) (node (lf 50029859659787) (lf 114852565098911132447113276) (lf 50029859659787) (lf 50029859659787)) (node (lf 168229171806260) (lf 3375457) (lf 168229171806260) (lf 168229171806260)) (lf 50032947060747)) (node (node (lf 110512261111941) (lf 6912794663) (lf 110512261111941) (lf 110512261111941)) (node (lf 15100797081) (lf 3326211) (lf 15100797081) (lf 15100797081)) (node (lf 94300641405253634983526424) (lf 1277980) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 122609439694991)) (node (node (lf 7527046286980976582788) (lf 68726792429613) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31338833174565) (lf 3260709) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472861) (lf 6376071255)) (node (node (lf 46731190509573) (lf 139104664330421) (lf 46731190509573) (lf 46731190509573)) (node (lf 6936768500368374268044) (lf 3547567) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 55531042054213) (lf 6107521051))) (node (node (node (lf 13221798021) (lf 122610245034143) (lf 13221798021) (lf 13221798021)) (node (lf 51129237069837) (lf 140204578889967) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622757) (lf 3391851) (lf 12416622757) (lf 12416622757)) (lf 1679437)) (node (node (lf 5033385995) (lf 15503794345) (lf 5033385995) (lf 5033385995)) (node (lf 1008911880251736216) (lf 3391755) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 7084382990303170461848) (lf 114912858284177)) (node (node (lf 43433863667727) (lf 69826438324271) (lf 43433863667727) (lf 43433863667727)) (node (lf 11342749833) (lf 3260715) (lf 11342749833) (lf 11342749833)) (lf 35738356146207) (lf 16577650887)) (node (node (lf 1237015) (lf 140204310323415) (lf 1237015) (lf 1237015)) (node (lf 11142328850567594852366) (lf 3539273) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1026932878649892996) (lf 53332555816989))) (node (node (node (lf 11208417415) (lf 15101321425) (lf 11208417415) (lf 11208417415)) (node (lf 12684861581) (lf 8523849825) (lf 12684861581) (lf 12684861581)) (node (lf 3691307031) (lf 3195253) (lf 3691307031) (lf 3691307031)) (lf 112713566560397)) (node (node (lf 42332338626571) (lf 1117024664285675688) (lf 42332338626571) (lf 42332338626571)) (node (lf 99517413531813) (lf 3293461) (lf 99517413531813) (lf 99517413531813)) (lf 16845856923) (lf 8855446076609906966672)) (node (node (lf 7600842263877932630150) (lf 132507191861423) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 129204361732267) (lf 3277107) (lf 129204361732267) (lf 129204361732267)) (lf 106115691372703) (lf 66526963769417)) (node (node (lf 963870386017198214) (lf 16712114361) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8781505959783715651750) (lf 3539279) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 123709890977949))) (node (node (node (lf 40134925950981) (lf 7315693605) (lf 40134925950981) (lf 40134925950981)) (node (lf 10551960965571011592206) (lf 8120967233) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953558553) (lf 3277179) (lf 35737953558553) (lf 35737953558553)) (lf 61029271330887)) (node (node (lf 112709673787531) (lf 16846250155) (lf 112709673787531) (lf 112709673787531)) (node (lf 56627600613383) (lf 3277083) (lf 56627600613383) (lf 56627600613383)) (lf 68723570810925) (lf 7852499029)) (node (node (lf 11879456911) (lf 16175194289) (lf 11879456911) (lf 11879456911)) (node (lf 59926403964941) (lf 3506491) (lf 59926403964941) (lf 59926403964941)) (lf 4362592313) (lf 136903762026649)) (node (node (lf 10330573028832560971784) (lf 139105067032763) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97318390276241) (lf 3293529) (lf 97318390276241) (lf 97318390276241)) (lf 1477229061188665352) (lf 9298167940976811278492))))) (node (node (node (node (node (lf 90117) (lf 53332690034719) (lf 90117) (lf 90117)) (node (lf 12416393365) (lf 1135045110511911098) (lf 12416393365) (lf 12416393365)) (node (lf 106114751733905) (lf 3473755) (lf 106114751733905) (lf 106114751733905)) (lf 119310502125705)) (node (node (lf 84122371432583) (lf 1876165) (lf 84122371432583) (lf 84122371432583)) (node (lf 10671546511) (lf 14167666970339222224960) (lf 10671546511) (lf 10671546511)) (node (lf 35737953542185) (lf 3506557) (lf 35737953542185) (lf 35737953542185)) (lf 12322920488879339945998)) (node (node (lf 112709673787525) (lf 62129722712109) (lf 112709673787525) (lf 112709673787525)) (node (lf 10847144912193109417990) (lf 3440925) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 106115557187757) (lf 14832836821)) (node (node (lf 11879456905) (lf 13724936103172250566740) (lf 11879456905) (lf 11879456905)) (node (lf 11068532865973856059428) (lf 3326269) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 12953575609) (lf 8265118743802991411352))) (node (node (node (lf 4630814725) (lf 105785658223678075989245982) (lf 4630814725) (lf 4630814725)) (node (lf 10404369013426501148682) (lf 139105000128732) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1482805) (lf 3514795) (lf 1482805) (lf 1482805)) (lf 12175328519691929477130)) (node (node (lf 7379454317793297612932) (lf 16577847527) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953297049) (lf 3449251) (lf 12953297049) (lf 12953297049)) (node (lf 136901614297257) (lf 1572928) (lf 136901614297257) (lf 136901614297257)) (lf 8191291231262545068174)) (node (node (lf 17043571204103) (lf 1957999) (lf 17043571204103) (lf 17043571204103)) (node (lf 1333096278779019300) (lf 3309863) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 7084401006900703232156) (lf 6376054807)) (node (node (lf 10182981059645284720644) (lf 69827109511271) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 846773498580074636) (lf 3342661) (lf 846773498580074636) (lf 846773498580074636)) (lf 55530505150469) (lf 16846135515))) (node (node (node (lf 2617434119) (lf 140202699514015) (lf 2617434119) (lf 2617434119)) (node (lf 51131384569869) (lf 140204578693311) (lf 51131384569869) (lf 51131384569869)) (node (lf 16443220149) (lf 3244399) (lf 16443220149) (lf 16443220149)) (lf 59928551710733)) (node (node (lf 11476770955) (lf 16711983273) (lf 11476770955) (lf 11476770955)) (node (lf 29140078370853) (lf 3244301) (lf 29140078370853) (lf 29140078370853)) (lf 4228341803) (lf 132505178579145)) (node (node (lf 113810124972175) (lf 69826438094895) (lf 113810124972175) (lf 113810124972175)) (node (lf 25841543503883) (lf 3506477) (lf 25841543503883) (lf 25841543503883)) (lf 69823216705567) (lf 66526963769431)) (node (node (lf 47830433718279) (lf 2039929) (lf 47830433718279) (lf 47830433718279)) (node (lf 97318524510351) (lf 3342667) (lf 97318524510351) (lf 97318524510351)) (lf 56630151028807) (lf 53332555767837))) (node (node (node (lf 13745036271623) (lf 843877) (lf 13745036271623) (lf 13745036271623)) (node (lf 17044242358287) (lf 8523751521) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416639127) (lf 3228023) (lf 12416639127) (lf 12416639127)) (lf 8117504253868195217548)) (node (node (lf 24740152582149) (lf 7315742763) (lf 24740152582149) (lf 24740152582149)) (node (lf 125906229502117) (lf 3277079) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311931) (lf 745559)) (node (node (lf 9346855575561) (lf 140203773452463) (lf 9346855575561) (lf 9346855575561)) (node (lf 129205167055019) (lf 3473717) (lf 129205167055019) (lf 129205167055019)) (lf 105015911243935) (lf 103972048137830297584173080)) (node (node (lf 48929945346069) (lf 69827377979451) (lf 48929945346069) (lf 48929945346069)) (node (lf 97318524526761) (lf 3293523) (lf 97318524526761) (lf 97318524526761)) (lf 127007486173319) (lf 139103322218709)))) (node (node (node (node (lf 1138821) (lf 69825498701903) (lf 1138821) (lf 1138821)) (node (lf 17044376608779) (lf 68727732019261) (lf 17044376608779) (lf 17044376608779)) (node (lf 7084346957107568115856) (lf 3293533) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13490495625)) (node (node (lf 110511187370119) (lf 15369543845) (lf 110511187370119) (lf 110511187370119)) (node (lf 8191210140077751713934) (lf 3219847) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 66524279119913) (lf 3211649) (lf 66524279119913) (lf 66524279119913)) (lf 131405666967755)) (node (node (lf 95118293049477) (lf 68727060930661) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617059360903) (lf 3359007) (lf 100617059360903) (lf 100617059360903)) (lf 139100906021037) (lf 16443482325)) (node (node (lf 15944596496389) (lf 139104933028069) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318390292645) (lf 3350935) (lf 97318390292645) (lf 97318390292645)) (lf 12953559217) (lf 6376104027))) (node (node (node (lf 11074084997) (lf 123710025162959) (lf 11074084997) (lf 11074084997)) (node (lf 981886983818403978) (lf 139104597278908) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 7852204085) (lf 3228003) (lf 7852204085) (lf 7852204085)) (lf 113813212455051)) (node (node (lf 1006739467) (lf 16577781927) (lf 1006739467) (lf 1006739467)) (node (lf 15101075613) (lf 3547567) (lf 15101075613) (lf 15101075613)) (node (lf 136902151184565) (lf 1835104) (lf 136902151184565) (lf 136902151184565)) (lf 8781650092016033906830)) (node (node (lf 43432789811215) (lf 69826572574823) (lf 43432789811215) (lf 43432789811215)) (node (lf 1333096278779002888) (lf 3424553) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 1564735) (lf 14967054551)) (node (node (lf 117108525703317) (lf 13798732086666477748278) (lf 117108525703317) (lf 117108525703317)) (node (lf 61027123585067) (lf 3293511) (lf 61027123585067) (lf 61027123585067)) (lf 117111747322053) (lf 16846119115))) (node (node (node (lf 9597689991) (lf 1843297) (lf 9597689991) (lf 9597689991)) (node (lf 10478164998020038606860) (lf 1148555360443678910) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9002857885867424645268) (lf 3408241) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12249124504285601153092)) (node (node (lf 11476885643) (lf 16174882985) (lf 11476885643) (lf 11476885643)) (node (lf 55528894308389) (lf 3457297) (lf 55528894308389) (lf 55528894308389)) (lf 12819341499) (lf 132505178579089)) (node (node (lf 113811198697611) (lf 132507192090831) (lf 113811198697611) (lf 113811198697611)) (node (lf 32438747488267) (lf 3440943) (lf 32438747488267) (lf 32438747488267)) (lf 69823216607263) (lf 66526426882073)) (node (node (lf 10256777044238889312262) (lf 16712130805) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015240155279) (lf 3490125) (lf 105015240155279) (lf 105015240155279)) (lf 56629748359175) (lf 51132995575837))) (node (node (node (lf 40133852209159) (lf 1892581) (lf 40133852209159) (lf 40133852209159)) (node (lf 52228882915343) (lf 8389599329) (lf 52228882915343) (lf 52228882915343)) (node (lf 16577454263) (lf 3342711) (lf 16577454263) (lf 16577454263)) (lf 990906280989720716)) (node (node (lf 42334217707533) (lf 8255266891) (lf 42334217707533) (lf 42334217707533)) (node (lf 1026919682631049348) (lf 3408153) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738221977645) (lf 1794263)) (node (node (lf 149534722342924) (lf 9372026984762366017710) (lf 149534722342924) (lf 149534722342924)) (node (lf 1053944579064422538) (lf 3424567) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 140200551833775) (lf 123709622509721)) (node (node (lf 31337759285257) (lf 13946297033705294348346) (lf 31337759285257) (lf 31337759285257)) (node (lf 106114751783081) (lf 3473749) (lf 106114751783081) (lf 106114751783081)) (lf 1646665) (lf 139103322218653)))) (node (node (node (node (lf 872488965) (lf 52232909873183) (lf 872488965) (lf 872488965)) (node (lf 50029725442059) (lf 68727329366109) (lf 50029725442059) (lf 50029725442059)) (node (lf 450613) (lf 3293535) (lf 450613) (lf 450613)) (lf 58829174317131)) (node (node (lf 110510650499205) (lf 7449927719) (lf 110510650499205) (lf 110510650499205)) (node (lf 15100797085) (lf 3285391) (lf 15100797085) (lf 15100797085)) (node (lf 66524816023577) (lf 3342721) (lf 66524816023577) (lf 66524816023577)) (lf 131405532717255)) (node (node (lf 6346382602072256233604) (lf 68727060930605) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1035927981128999046) (lf 3490079) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 139101174472885) (lf 16443416725)) (node (node (lf 46730922074117) (lf 136905641074869) (lf 46730922074117) (lf 46730922074117)) (node (lf 95119232770189) (lf 3473729) (lf 95119232770189) (lf 95119232770189)) (lf 46734412161093) (lf 8255168603))) (node (node (node (lf 13221601413) (lf 123710025097375) (lf 13221601413) (lf 13221601413)) (node (lf 33537051025429) (lf 8523604031) (lf 33537051025429) (lf 33537051025429)) (node (lf 7852171285) (lf 3391845) (lf 7852171285) (lf 7852171285)) (lf 981897982156300426)) (node (node (lf 2885804043) (lf 16175128745) (lf 2885804043) (lf 2885804043)) (node (lf 15101075601) (lf 3490055) (lf 15101075601) (lf 15101075601)) (node (lf 136902151184553) (lf 2080894) (lf 136902151184553) (lf 136902151184553)) (lf 114912858316945)) (node (node (lf 25840603750407) (lf 69826572574767) (lf 25840603750407) (lf 25840603750407)) (node (lf 11342766217) (lf 3162411) (lf 11342766217) (lf 11342766217)) (lf 35738356211759) (lf 14967038151)) (node (node (lf 954848893111279748) (lf 140204444672215) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11142112669538808283150) (lf 3424585) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 125908377247941) (lf 1810525))) (node (node (node (lf 10134610055) (lf 1585320401457348696) (lf 10134610055) (lf 10134610055)) (node (lf 10537312397) (lf 9408965512754617893054) (lf 10537312397) (lf 10537312397)) (node (lf 3825655831) (lf 3506545) (lf 3825655831) (lf 3825655831)) (lf 12249124504285601103884)) (node (node (lf 1155085) (lf 1080990369708572840) (lf 1155085) (lf 1155085)) (node (lf 55528894275589) (lf 3195157) (lf 55528894275589) (lf 55528894275589)) (lf 16845889723) (lf 132506252353681)) (node (node (lf 113811198828687) (lf 132507192058031) (lf 113811198828687) (lf 113811198828687)) (node (lf 10994736881380318601226) (lf 3162419) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 106115691405471) (lf 66526426865737)) (node (node (lf 118209782210711) (lf 16712130745) (lf 118209782210711) (lf 118209782210711)) (node (lf 131403384971407) (lf 3440975) (lf 131403384971407) (lf 131403384971407)) (lf 12027736550504854519879) (lf 105181121531399715726983196))) (node (node (node (lf 40133315338245) (lf 1876069) (lf 40133315338245) (lf 40133315338245)) (node (lf 52231030431767) (lf 8389402689) (lf 52231030431767) (lf 52231030431767)) (node (lf 9076653869361651826838) (lf 3195259) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029271330891)) (node (node (lf 42334217805837) (lf 16040943819) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628003282983) (lf 3522841) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311917) (lf 5973385285)) (node (node (lf 9731956873) (lf 7584211053) (lf 9731956873) (lf 9731956873)) (node (lf 59926403964965) (lf 3359035) (lf 59926403964965) (lf 59926403964965)) (lf 9371806279240076607646) (lf 136904298930389)) (node (node (lf 10330573011789929414664) (lf 140204713140411) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 132504104607919) (lf 3178841) (lf 132504104607919) (lf 132504104607919)) (lf 12101460469257547055112) (lf 139103053652125)))) (node (node (node (node (lf 2483134469) (lf 69825364418591) (lf 2483134469) (lf 2483134469)) (node (lf 50031738740763) (lf 139105067245789) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499317) (lf 3408225) (lf 1499317) (lf 1499317)) (lf 58829040082955)) (node (node (lf 92919001391241) (lf 1958119) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953313425) (lf 3350935) (lf 12953313425) (lf 12953313425)) (node (lf 106115288719529) (lf 1294366) (lf 106115288719529) (lf 106115288719529)) (lf 131405532717199)) (node (node (lf 1171471) (lf 59930162339885) (lf 1171471) (lf 1171471)) (node (lf 22542605918217) (lf 3309861) (lf 22542605918217) (lf 22542605918217)) (lf 103915996946589) (lf 5973401671)) (node (node (lf 46732801187861) (lf 1135043461982748852) (lf 46732801187861) (lf 46732801187861)) (node (lf 846773498580123812) (lf 3178821) (lf 846773498580123812) (lf 846773498580123812)) (lf 46734143692805) (lf 8255135771))) (node (node (node (lf 1105927) (lf 140202699612319) (lf 1105927) (lf 1105927)) (node (lf 51131384569883) (lf 140204578889951) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622741) (lf 3178861) (lf 12416622741) (lf 12416622741)) (lf 59928551710789)) (node (node (lf 5033517067) (lf 16712081637) (lf 5033517067) (lf 5033517067)) (node (lf 1008911880251736208) (lf 3457291) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 9150418326558640242840) (lf 132506252353743)) (node (node (lf 96216999387275) (lf 61030076637231) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879653513) (lf 3309867) (lf 11879653513) (lf 11879653513)) (lf 69823350956079) (lf 16577650839)) (node (node (lf 17044108140551) (lf 140204310323383) (lf 17044108140551) (lf 17044108140551)) (node (lf 11142328850567594819598) (lf 3162443) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1026937276696404100) (lf 51133398229021))) (node (node (node (lf 13355901063) (lf 15101305049) (lf 13355901063) (lf 13355901063)) (node (lf 14832345229) (lf 8523849793) (lf 14832345229) (lf 14832345229)) (node (lf 7986405399) (lf 3277173) (lf 7986405399) (lf 7986405399)) (lf 121509793849485)) (node (node (lf 24740957888523) (lf 1925227) (lf 24740957888523) (lf 24740957888523)) (node (lf 95119098552453) (lf 3326229) (lf 95119098552453) (lf 95119098552453)) (lf 9224227824150619963546) (lf 8855446076609906933904)) (node (node (lf 7600842271574581174410) (lf 140203773485263) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 102815948431499) (lf 3309875) (lf 102815948431499) (lf 102815948431499)) (lf 140200686117047) (lf 53332287234073)) (node (node (lf 963870386419851398) (lf 16711884985) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8781442908838841073806) (lf 3162451) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 127007486189767) (lf 139103053766861))) (node (node (node (lf 22541666230281) (lf 7852564517) (lf 22541666230281) (lf 22541666230281)) (node (lf 10551960982613777399830) (lf 7584096321) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524816023607) (lf 3309947) (lf 66524816023607) (lf 66524816023607)) (lf 61029271330831)) (node (node (lf 95118293049483) (lf 15772246187) (lf 95118293049483) (lf 95118293049483)) (node (lf 30239724199943) (lf 3293467) (lf 30239724199943) (lf 30239724199943)) (lf 68723570810909) (lf 6241820693)) (node (node (lf 14026940559) (lf 16174948529) (lf 14026940559) (lf 14026940559)) (node (lf 59927477723173) (lf 3178813) (lf 59927477723173) (lf 59927477723173)) (lf 4362575929) (lf 136904298930377)) (node (node (lf 10268893333) (lf 140204578791643) (lf 10268893333) (lf 10268893333)) (node (lf 132503030833321) (lf 3342681) (lf 132503030833321) (lf 132503030833321)) (lf 1477229061188648968) (lf 9298167940976408625308))))) (node (node (node (node (node (lf 90119) (lf 53332690001999) (lf 90119) (lf 90119)) (node (lf 14563877013) (lf 1144052309766652090) (lf 14563877013) (lf 14563877013)) (node (lf 132504104607913) (lf 3539291) (lf 132504104607913) (lf 132504104607913)) (lf 13490512009)) (node (node (lf 92918464454791) (lf 1876133) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819095695) (lf 3162371) (lf 12819095695) (lf 12819095695)) (node (lf 35737953542169) (lf 3359103) (lf 35737953542169) (lf 35737953542169)) (lf 12322920488879339913230)) (node (node (lf 95118293082253) (lf 68726792478797) (lf 95118293082253) (lf 95118293082253)) (node (lf 100617059377319) (lf 3473693) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187741) (lf 14564368581)) (node (node (lf 14027202705) (lf 13724936103172250566708) (lf 14027202705) (lf 14027202705)) (node (lf 11068532857727317475340) (lf 3211583) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12953575601) (lf 9150593986187843240088))) (node (node (node (lf 78582687194285503361908741) (lf 123710025195727) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 102815008776331) (lf 139105000128700) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094107701) (lf 3539297) (lf 4094107701) (lf 4094107701)) (lf 12175328519692063694858)) (node (node (lf 7379454317793767399558) (lf 16040911047) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15100780697) (lf 3482023) (lf 15100780697) (lf 15100780697)) (node (lf 136901614297241) (lf 1638472) (lf 136901614297241) (lf 136901614297241)) (lf 8781587041621250719886)) (node (node (lf 25839664226311) (lf 69826572574827) (lf 25839664226311) (lf 25839664226311)) (node (lf 1333088032240467976) (lf 3326247) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 9298023808194401697964) (lf 5839052823)) (node (node (lf 10182981059645553156100) (lf 66528440279127) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1433647) (lf 3162439) (lf 1433647) (lf 1433647)) (lf 11953940565911115726917) (lf 14832853147))) (node (node (node (lf 4764917767) (lf 8265145767599913156766) (lf 4764917767) (lf 4764917767)) (node (lf 10478020865789331144716) (lf 140204310388959) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12148056213) (lf 3285391) (lf 12148056213) (lf 12148056213)) (lf 59929625468997)) (node (node (lf 13624254603) (lf 15369576617) (lf 13624254603) (lf 13624254603)) (node (lf 24741763391493) (lf 3375377) (lf 24741763391493) (lf 24741763391493)) (lf 4228341787) (lf 114912724066449)) (node (node (lf 113811198713999) (lf 110621361578709332567834670) (lf 113811198713999) (lf 113811198713999)) (node (lf 58827026571307) (lf 3522861) (lf 58827026571307) (lf 58827026571307)) (lf 34638307647519) (lf 53332287348761)) (node (node (lf 30238650327047) (lf 66528305946681) (lf 30238650327047) (lf 30238650327047)) (node (lf 131403519221931) (lf 3391821) (lf 131403519221931) (lf 131403519221931)) (lf 43435608825863) (lf 68725987057741))) (node (node (node (lf 22541129293831) (lf 876645) (lf 22541129293831) (lf 22541129293831)) (node (lf 34636696870935) (lf 8523751489) (lf 34636696870935) (lf 34636696870935)) (node (lf 16577405111) (lf 3252619) (lf 16577405111) (lf 16577405111)) (lf 936861435992506508)) (node (node (lf 42332338626565) (lf 8255299691) (lf 42332338626565) (lf 42332338626565)) (node (lf 1026919682631073957) (lf 3293463) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 33539064438813) (lf 185823505596500)) (node (node (lf 1224988445433233416) (lf 131407143362735) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 129204361715851) (lf 3506485) (lf 129204361715851) (lf 129204361715851)) (lf 140200551866543) (lf 103972048106303450790821912)) (node (node (lf 31337759301641) (lf 67627146502203) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751783085) (lf 3342675) (lf 106114751783085) (lf 106114751783085)) (lf 1035941177416278150) (lf 123709890928797)))) (node (node (node (node (lf 1138823) (lf 53332689936415) (lf 1138823) (lf 1138823)) (node (lf 32437673631771) (lf 8389501021) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855234388183685070992) (lf 3342685) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608)) (node (node (lf 110512261111943) (lf 1892455) (lf 110512261111943) (lf 110512261111943)) (node (lf 10671595673) (lf 3227907) (lf 10671595673) (lf 10671595673)) (node (lf 66524279119897) (lf 3244417) (lf 66524279119897) (lf 66524279119897)) (lf 114912858300559)) (node (node (lf 112710479093893) (lf 62129722662989) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875364007) (lf 3408159) (lf 127005875364007) (lf 127005875364007)) (lf 139100906021021) (lf 14832803989)) (node (node (lf 29139004497941) (lf 139104933028053) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915728511147) (lf 3375425) (lf 103915728511147) (lf 103915728511147)) (lf 12953526449) (lf 6241869899))) (node (node (node (lf 13221568645) (lf 140202833862871) (lf 13221568645) (lf 13221568645)) (node (lf 981886983952621706) (lf 2089087) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094074917) (lf 3260771) (lf 4094074917) (lf 4094074917)) (lf 129207314784459)) (node (node (lf 1812045835) (lf 15503777959) (lf 1812045835) (lf 1812045835)) (node (lf 12953264273) (lf 3358983) (lf 12953264273) (lf 12953264273)) (node (lf 136901614280873) (lf 1966192) (lf 136901614280873) (lf 136901614280873)) (lf 114912858317001)) (node (node (lf 43433863553039) (lf 62129856897103) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716168335525) (lf 3457321) (lf 101716168335525) (lf 101716168335525)) (lf 35738356244527) (lf 14564384967)) (node (node (lf 99516071190661) (lf 13798705064517816729654) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026049810447) (lf 3342663) (lf 61026049810447) (lf 61026049810447)) (lf 125907840344261) (lf 14698504347))) (node (node (node (lf 10134560903) (lf 6510338141) (lf 10134560903) (lf 10134560903)) (node (lf 10478164998020038557708) (lf 1148555360443547838) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1499191) (lf 3441009) (lf 1499191) (lf 1499191)) (lf 12249052438445024641036)) (node (node (lf 13624369291) (lf 16711753897) (lf 13624369291) (lf 13624369291)) (node (lf 55528088969221) (lf 3490065) (lf 55528088969221) (lf 55528088969221)) (lf 12685107371) (lf 132506252353737)) (node (node (lf 96217938911367) (lf 132507192090799) (lf 96217938911367) (lf 96217938911367)) (node (lf 58827831894059) (lf 3457327) (lf 58827831894059) (lf 58827831894059)) (lf 96114251527134608856891438) (lf 53332287332425)) (node (node (lf 10256777044239291965446) (lf 136905775554777) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 131403519221903) (lf 3539277) (lf 131403519221903) (lf 131403519221903)) (lf 56630687948871) (lf 68725718556701))) (node (node (node (lf 40134925950983) (lf 1925349) (lf 40134925950983) (lf 40134925950983)) (node (lf 52231030431771) (lf 8389599297) (lf 52231030431771) (lf 52231030431771)) (node (lf 12282290327) (lf 3424633) (lf 12282290327) (lf 12282290327)) (lf 1695823)) (node (node (lf 24740957888517) (lf 7181262891) (lf 24740957888517) (lf 24740957888517)) (node (lf 1368103) (lf 3424537) (lf 1368103) (lf 1368103)) (lf 35738221977629) (lf 14631485652)) (node (node (lf 149534722342920) (lf 8855513644349823500462) (lf 149534722342920) (lf 149534722342920)) (node (lf 1417261) (lf 3473719) (lf 1417261) (lf 1417261)) (lf 140200551833759) (lf 136903762043081)) (node (node (lf 48929945329673) (lf 13946306040904549089338) (lf 48929945329673) (lf 48929945329673)) (node (lf 97318524493969) (lf 3359063) (lf 97318524493969) (lf 97318524493969)) (lf 48933166964805) (lf 139103053717709)))) (node (node (node (node (lf 1409359877) (lf 69825364451359) (lf 1409359877) (lf 1409359877)) (node (lf 50031738724379) (lf 68727329366077) (lf 50031738724379) (lf 50031738724379)) (node (lf 483381) (lf 3318163) (lf 483381) (lf 483381)) (lf 43435877294091)) (node (node (lf 92919001325701) (lf 7986798663) (lf 92919001325701) (lf 92919001325701)) (node (lf 10671562897) (lf 3293443) (lf 10671562897) (lf 10671562897)) (node (lf 66524279021593) (lf 1179664) (lf 66524279021593) (lf 66524279021593)) (lf 113813078204559)) (node (node (lf 7526974222789667537028) (lf 62129722466349) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1035927981531652230) (lf 3522847) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115557073053) (lf 9003002018649834291348)) (node (node (lf 46732801155093) (lf 139104664461525) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915460059277) (lf 3506497) (lf 103915460059277) (lf 103915460059277)) (lf 55530505183301) (lf 6376087579))) (node (node (node (lf 11074183301) (lf 140202833862815) (lf 11074183301) (lf 11074183301)) (node (lf 51129237069845) (lf 69827243663423) (lf 51129237069845) (lf 51129237069845)) (node (lf 93091568025198314593222676) (lf 3424613) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1053962173263995018)) (node (node (lf 5033287691) (lf 16711999689) (lf 5033287691) (lf 5033287691)) (node (lf 864778000343957648) (lf 3522823) (lf 864778000343957648) (lf 864778000343957648)) (lf 136902151184537) (lf 123709085573321)) (node (node (lf 43432789794823) (lf 62129856700463) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879653541) (lf 3195179) (lf 11879653541) (lf 11879653541)) (lf 35738356211743) (lf 16577716439)) (node (node (lf 954862087250813060) (lf 140204444672183) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11142328850567594852390) (lf 3457353) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 117111747289221) (lf 53332555817037))) (node (node (node (lf 11208351879) (lf 15101321437) (lf 11208351879) (lf 11208351879)) (node (lf 12684861589) (lf 8523849849) (lf 12684861589) (lf 12684861589)) (node (lf 4228309031) (lf 3539313) (lf 4228309031) (lf 4228309031)) (lf 121510062301387)) (node (node (lf 15944059559947) (lf 1117019166727536808) (lf 15944059559947) (lf 15944059559947)) (node (lf 10773348927599102173188) (lf 3227925) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12550758555) (lf 8265082710607389065360)) (node (node (lf 6420178585566483398790) (lf 140203907735759) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 102816082665643) (lf 3195187) (lf 102816082665643) (lf 102816082665643)) (lf 140200686117051) (lf 48933972287513)) (node (node (lf 819742003801809030) (lf 136905775325369) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 131403384938639) (lf 3457359) (lf 131403384938639) (lf 131403384938639)) (lf 12027736550504451858438) (lf 123709890977997))) (node (node (node (lf 22541666164741) (lf 7852630117) (lf 22541666164741) (lf 22541666164741)) (node (lf 52231030431759) (lf 8121098337) (lf 52231030431759) (lf 52231030431759)) (node (lf 1515577) (lf 3219847) (lf 1515577) (lf 1515577)) (lf 52232104534031)) (node (node (lf 81000834017453136196747268) (lf 16040943787) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 30239321546759) (lf 3162395) (lf 30239321546759) (lf 30239321546759)) (lf 68723839311901) (lf 5973385237)) (node (node (lf 97316511015049) (lf 202317723713644) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538124898317) (lf 3391803) (lf 33538124898317) (lf 33538124898317)) (lf 1581121) (lf 123709622493337)) (node (node (lf 10330573028832560988180) (lf 139105067163867) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 132503030849681) (lf 3211609) (lf 132503030849681) (lf 132503030849681)) (lf 1477220814650114056) (lf 8265136760400524181660)))) (node (node (node (node (lf 4630618117) (lf 69825364353055) (lf 4630618117) (lf 4630618117)) (node (lf 10404224882845128286218) (lf 139105067245757) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1532085) (lf 3440993) (lf 1532085) (lf 1532085)) (lf 50033081278475)) (node (node (lf 6198790635083801870468) (lf 2023655) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15100797073) (lf 3391749) (lf 15100797073) (lf 15100797073)) (node (lf 106115288719513) (lf 1376296) (lf 106115288719513) (lf 106115288719513)) (lf 131406606491847)) (node (node (lf 17043571204107) (lf 68726792233005) (lf 17043571204107) (lf 17043571204107)) (node (lf 31338833174537) (lf 3326245) (lf 31338833174537) (lf 31338833174537)) (lf 139100905971885) (lf 5973401623)) (node (node (lf 46732801122309) (lf 1117027413064843444) (lf 46732801122309) (lf 46732801122309)) (node (lf 792728653582860428) (lf 3195205) (lf 792728653582860428) (lf 792728653582860428)) (lf 55530236715013) (lf 104576584825608357357895706))) (node (node (node (lf 1543577607) (lf 140202699579599) (lf 1543577607) (lf 1543577607)) (node (lf 33537050976269) (lf 140204578889919) (lf 33537050976269) (lf 33537050976269)) (node (lf 16443187381) (lf 3244397) (lf 16443187381) (lf 16443187381)) (lf 42336231399437)) (node (node (lf 80396297311661228071944203) (lf 16175112393) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1008911880251703440) (lf 3490059) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 1531963) (lf 123709085573265)) (node (node (lf 113809185431691) (lf 69826438291535) (lf 113809185431691) (lf 113809185431691)) (node (lf 6789194545579406164104) (lf 3326251) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956063) (lf 9076798002144061472918)) (node (node (lf 30238650343447) (lf 140204310192311) (lf 30238650343447) (lf 30238650343447)) (node (lf 91277957943849737030778894) (lf 3244363) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1026937276964839556) (lf 68725718605853))) (node (node (node (lf 13356032135) (lf 15101305041) (lf 13356032135) (lf 13356032135)) (node (lf 14832607389) (lf 8523817073) (lf 14832607389) (lf 14832607389)) (node (lf 93696104730989123407757334) (lf 3309941) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 121510062301325)) (node (node (lf 42333143932939) (lf 7449976939) (lf 42333143932939) (lf 42333143932939)) (node (lf 125905692598437) (lf 3162391) (lf 125905692598437) (lf 125905692598437)) (lf 1548349) (lf 8855446076609772716176)) (node (node (lf 7600842271574581174406) (lf 140203773485231) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 129205167038635) (lf 3326259) (lf 129205167038635) (lf 129205167038635)) (lf 106115691307167) (lf 66526963769369)) (node (node (lf 1253401) (lf 1121531563521802424) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651726) (lf 3195219) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 113812943986823) (lf 121510733389981))) (node (node (node (lf 40133852274697) (lf 6778560549) (lf 40133852274697) (lf 40133852274697)) (node (lf 10551960982613777399822) (lf 14167666970339759226976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 31339772715033) (lf 3342715) (lf 31339772715033) (lf 31339772715033)) (lf 12322920488879339946054)) (node (node (lf 112710479093899) (lf 1126030764498567338) (lf 112710479093899) (lf 112710479093899)) (node (lf 56628540203047) (lf 3326235) (lf 56628540203047) (lf 56628540203047)) (lf 68723570745373) (lf 5704818709)) (node (node (lf 9731940489) (lf 132507124760752) (lf 9731940489) (lf 9731940489)) (node (lf 59926403915789) (lf 3244349) (lf 59926403915789) (lf 59926403915789)) (lf 1441187619047702584) (lf 123709622395033)) (node (node (lf 10268893321) (lf 140204578791611) (lf 10268893321) (lf 10268893321)) (node (lf 106114751766673) (lf 3359067) (lf 106114751766673) (lf 106114751766673)) (lf 13490512069) (lf 1826911))))) (node (node (node (node (node (lf 141837671120900) (lf 69825498701911) (lf 141837671120900) (lf 141837671120900)) (node (lf 7969822186296669536392) (lf 2072701) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030800529) (lf 3178845) (lf 132503030800529) (lf 132503030800529)) (lf 119311039013061)) (node (node (lf 110510650499207) (lf 16443547845) (lf 110510650499207) (lf 110510650499207)) (node (lf 14966579343) (lf 3187075) (lf 14966579343) (lf 14966579343)) (node (lf 66524816023605) (lf 3383707) (lf 66524816023605) (lf 66524816023605)) (lf 100949364644899552838074382)) (node (node (lf 112710479126669) (lf 68726792478765) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218610196615) (lf 3490077) (lf 96218610196615) (lf 96218610196615)) (lf 139101174472891) (lf 16443449557)) (node (node (lf 7674638247921714299016) (lf 13724918087123332661300) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11068532865973856059404) (lf 3244351) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 106115557171377) (lf 9150562459341049888920))) (node (node (node (lf 9463472261) (lf 140202833862875) (lf 9463472261) (lf 9463472261)) (node (lf 837756402579759242) (lf 1139548161054572732) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 3825639461) (lf 3162467) (lf 3825639461) (lf 3825639461)) (lf 120410416455883)) (node (node (lf 7379454317793767399556) (lf 16040911015) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12953297041) (lf 3514795) (lf 12953297041) (lf 12953297041)) (node (lf 106115288703145) (lf 1671244) (lf 106115288703145) (lf 106115288703145)) (lf 8781650092566125297806)) (node (node (lf 43431850270727) (lf 62129856929871) (lf 43431850270727) (lf 43431850270727)) (node (lf 10920724715757726105608) (lf 3375401) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9298023808194401697948) (lf 7986667543)) (node (node (lf 86321931657349) (lf 65427854778423) (lf 86321931657349) (lf 86321931657349)) (node (lf 34637770743847) (lf 3211591) (lf 34637770743847) (lf 34637770743847)) (lf 11953940565910847266820) (lf 14967070923))) (node (node (node (lf 4765048839) (lf 9371954918371161194654) (lf 4765048839) (lf 4765048839)) (node (lf 10478164980977407000588) (lf 140204310257855) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16443154597) (lf 3342703) (lf 16443154597) (lf 16443154597)) (lf 51132458639373)) (node (node (lf 11476787339) (lf 16712081609) (lf 11476787339) (lf 11476787339)) (node (lf 55528357437477) (lf 3408145) (lf 55528357437477) (lf 55528357437477)) (lf 3959775259) (lf 132506252353741)) (node (node (lf 96217938911371) (lf 110621361574202983892762670) (lf 96217938911371) (lf 96217938911371)) (node (lf 32438613270539) (lf 3359023) (lf 32438613270539) (lf 32438613270539)) (lf 69823216672815) (lf 66526426882121)) (node (node (lf 47830836371463) (lf 8120901689) (lf 47830836371463) (lf 47830836371463)) (node (lf 97318524477583) (lf 3440973) (lf 97318524477583) (lf 97318524477583)) (lf 56630687899719) (lf 53332555702301))) (node (node (node (lf 40133315338247) (lf 876647) (lf 40133315338247) (lf 40133315338247)) (node (lf 52228882915351) (lf 8523620417) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292327) (lf 3277175) (lf 12819292327) (lf 12819292327)) (lf 990906280989769868)) (node (node (lf 24740957921293) (lf 7449960523) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026915284316102788) (lf 3326231) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 68723570860077) (lf 1761493)) (node (node (lf 1224988445433233416) (lf 140203773255855) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 837765199746654346) (lf 3522869) (lf 837765199746654346) (lf 837765199746654346)) (lf 140200551866527) (lf 123709622509769)) (node (node (lf 48929945346057) (lf 13946306041455445885018) (lf 48929945346057) (lf 48929945346057)) (node (lf 97318524526737) (lf 3391829) (lf 97318524526737) (lf 97318524526737)) (lf 1035945575462789254) (lf 139103322218701)))) (node (node (node (node (lf 9262121092) (lf 69825498701855) (lf 9262121092) (lf 9262121092)) (node (lf 50029859676187) (lf 8389500989) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827497287824) (lf 3211615) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051)) (node (node (lf 84122371432581) (lf 7986864231) (lf 84122371432581) (lf 84122371432581)) (node (lf 10671595665) (lf 3252619) (lf 10671595665) (lf 10671595665)) (node (lf 35737953443865) (lf 3277185) (lf 35737953443865) (lf 35737953443865)) (lf 131405666967751)) (node (node (lf 112711552835717) (lf 62129722662957) (lf 112711552835717) (lf 112711552835717)) (node (lf 127005338427527) (lf 3440927) (lf 127005338427527) (lf 127005338427527)) (lf 106115557138605) (lf 16443416773)) (node (node (lf 46731190542357) (lf 139104933028021) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292621) (lf 3408193) (lf 97318390292621) (lf 97318390292621)) (lf 869299194305118384) (lf 6241869851))) (node (node (node (lf 10000375941) (lf 123710025162911) (lf 10000375941) (lf 10000375941)) (node (lf 1286173) (lf 8523735135) (lf 1286173) (lf 1286173)) (node (lf 4094074901) (lf 3309923) (lf 4094074901) (lf 4094074901)) (lf 129207314800843)) (node (node (lf 2885787659) (lf 16712081639) (lf 2885787659) (lf 2885787659)) (node (lf 15100747921) (lf 3383707) (lf 15100747921) (lf 15100747921)) (node (lf 136901614280857) (lf 2031736) (lf 136901614280857) (lf 136901614280857)) (lf 123709085573325)) (node (node (lf 25840603750411) (lf 62129856897071) (lf 25840603750411) (lf 25840603750411)) (node (lf 11342766245) (lf 3506473) (lf 11342766245) (lf 11342766245)) (lf 35738356244511) (lf 16577667287)) (node (node (lf 117110136316053) (lf 13798732086115580952630) (lf 117110136316053) (lf 117110136316053)) (node (lf 34637770711055) (lf 3375433) (lf 34637770711055) (lf 34637770711055)) (lf 112713432342661) (lf 16846119067))) (node (node (node (lf 11208302727) (lf 6510338137) (lf 11208302727) (lf 11208302727)) (node (lf 10537361549) (lf 1148555359906676926) (lf 10537361549) (lf 10537361549)) (node (lf 4228325431) (lf 3457393) (lf 4228325431) (lf 4228325431)) (lf 12249124496039062568972)) (node (node (lf 13624500363) (lf 1117024664420122824) (lf 13624500363) (lf 13624500363)) (node (lf 55528894341157) (lf 3522833) (lf 55528894341157) (lf 55528894341157)) (lf 16845873339) (lf 123709085524113)) (node (node (lf 113810124955783) (lf 140203907735783) (lf 113810124955783) (lf 113810124955783)) (node (lf 58827026554891) (lf 3506479) (lf 58827026554891) (lf 58827026554891)) (lf 96114251522628260181950494) (lf 66526963769429)) (node (node (lf 100615985504407) (lf 136905775554745) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015105904807) (lf 3359055) (lf 105015105904807) (lf 105015105904807)) (lf 47834057990151) (lf 68725718491165))) (node (node (node (lf 13745036271621) (lf 1925351) (lf 13745036271621) (lf 13745036271621)) (node (lf 34636696838159) (lf 8389533793) (lf 34636696838159) (lf 34636696838159)) (node (lf 16577388711) (lf 3449251) (lf 16577388711) (lf 16577388711)) (lf 52232104534087)) (node (node (lf 42333143932933) (lf 109412288176133265261412394) (lf 42333143932933) (lf 42333143932933)) (node (lf 30239724216359) (lf 3473689) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311925) (lf 1744981)) (node (node (lf 149534722326536) (lf 9372022478413690945710) (lf 149534722326536) (lf 149534722326536)) (node (lf 33538124898341) (lf 3178809) (lf 33538124898341) (lf 33538124898341)) (lf 140200551768223) (lf 136903762043033)) (node (node (lf 48932092846101) (lf 140204713140459) (lf 48932092846101) (lf 48932092846101)) (node (lf 132503030849705) (lf 3408215) (lf 132503030849705) (lf 132503030849705)) (lf 40136939708425) (lf 121510330736797)))) (node (node (node (node (lf 4630585349) (lf 69825364418639) (lf 4630585349) (lf 4630585349)) (node (lf 32437673615371) (lf 68727329235005) (lf 32437673615371) (lf 32437673615371)) (node (lf 483383) (lf 3342687) (lf 483383) (lf 483383)) (lf 58829979623499)) (node (node (lf 110511187370117) (lf 7986798631) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953313433) (lf 3318163) (lf 12953313433) (lf 12953313433)) (node (lf 94300641436780481776877608) (lf 1245208) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 131406606491851)) (node (node (lf 7527046286980976582794) (lf 68726792429645) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1384489) (lf 3178789) (lf 1384489) (lf 1384489)) (lf 139101174472877) (lf 1761367)) (node (node (lf 29139004465157) (lf 139104664461493) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915728511117) (lf 3522881) (lf 103915728511117) (lf 103915728511117)) (lf 42336097181701) (lf 8255135819))) (node (node (node (lf 13221666949) (lf 140202699612367) (lf 13221666949) (lf 13221666949)) (node (lf 33537051025421) (lf 115457101795695841518534718) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685090997) (lf 3539301) (lf 12685090997) (lf 12685090997)) (lf 1053962173398212746)) (node (node (lf 2885902347) (lf 16711999657) (lf 2885902347) (lf 2885902347)) (node (lf 1008893188419813520) (lf 3358987) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 136901614182553) (lf 132505178595529)) (node (node (lf 43433863536647) (lf 69826438324303) (lf 43433863536647) (lf 43433863536647)) (node (lf 12416524453) (lf 3244331) (lf 12416524453) (lf 12416524453)) (lf 69823350956087) (lf 14967038103)) (node (node (lf 954862087519248516) (lf 136905775308983) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11142328842320922066958) (lf 3490121) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 125907840311429) (lf 68725987057755))) (node (node (node (lf 13355835527) (lf 123710025179345) (lf 13355835527) (lf 13355835527)) (node (lf 14832345237) (lf 8523849841) (lf 14832345237) (lf 14832345237)) (node (lf 4228309015) (lf 3178869) (lf 4228309015) (lf 4228309015)) (lf 121509793849541)) (node (node (lf 24740152582155) (lf 1117024664419893416) (lf 24740152582155) (lf 24740152582155)) (node (lf 10773348927599370608644) (lf 3277077) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16845856939) (lf 8855378520966094717072)) (node (node (lf 7600770206283894702214) (lf 140203907735727) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96218878664843) (lf 3227955) (lf 96218878664843) (lf 96218878664843)) (lf 106115691372719) (lf 66526426865689)) (node (node (lf 963857191877664902) (lf 16712114393) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 7010555477762724118670) (lf 3490127) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12027736550504854511622) (lf 139103322218715))) (node (node (node (lf 40133852209157) (lf 7315693637) (lf 40133852209157) (lf 40133852209157)) (node (lf 10551816850382935736334) (lf 8121098305) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35737953558569) (lf 3244411) (lf 35737953558569) (lf 35737953558569)) (lf 61028197556239)) (node (node (lf 95117487743115) (lf 16846250187) (lf 95117487743115) (lf 95117487743115)) (node (lf 56628540153895) (lf 3244315) (lf 56628540153895) (lf 56628540153895)) (lf 33538661785629) (lf 6241820741)) (node (node (lf 114908697059465) (lf 16175194321) (lf 114908697059465) (lf 114908697059465)) (node (lf 59927477723179) (lf 3473723) (lf 59927477723179) (lf 59927477723179)) (lf 4362592317) (lf 136903762026697)) (node (node (lf 10330573028832560988168) (lf 139105067163835) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106114751766697) (lf 3227993) (lf 106114751766697) (lf 106114751766697)) (lf 12101460469257547055112) (lf 9298167940976811344028)))) (node (node (node (node (lf 2483200005) (lf 105785658228184424664186958) (lf 2483200005) (lf 2483200005)) (node (lf 10404368998033204142090) (lf 139105067049149) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1532087) (lf 3473761) (lf 1532087) (lf 1532087)) (lf 58829174300683)) (node (node (lf 7379382255801213173892) (lf 1892551) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15101075615) (lf 3416479) (lf 15101075615) (lf 15101075615)) (node (lf 136902151184567) (lf 1409068) (lf 136902151184567) (lf 136902151184567)) (lf 131406606491791)) (node (node (lf 25839664226315) (lf 110016824881924623630630956) (lf 25839664226315) (lf 25839664226315)) (node (lf 31338833158153) (lf 3211559) (lf 31338833158153) (lf 31338833158153)) (lf 139100905971869) (lf 6376054855)) (node (node (lf 10182836931263069331460) (lf 1135041811574325428) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 846773498580123788) (lf 3260741) (lf 846773498580123788) (lf 846773498580123788)) (lf 55531042086981) (lf 14967087323))) (node (node (node (lf 4764803079) (lf 122609976598687) (lf 4764803079) (lf 4764803079)) (node (lf 51129237020685) (lf 140204578824415) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685058213) (lf 3342701) (lf 12685058213) (lf 12685058213)) (lf 59929625469003)) (node (node (lf 9597722763) (lf 16175112361) (lf 9597722763) (lf 9597722763)) (node (lf 1008911880117485712) (lf 3522827) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 4094124075) (lf 132505178595473)) (node (node (lf 96216999387271) (lf 69826438291503) (lf 96216999387271) (lf 96216999387271)) (node (lf 1400875) (lf 3391789) (lf 1400875) (lf 1400875)) (lf 34638576082975) (lf 1777753)) (node (node (lf 47830836387863) (lf 1117028512710705334) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524510375) (lf 3260747) (lf 97318524510375) (lf 97318524510375)) (lf 1630279) (lf 53332555767885))) (node (node (node (lf 7305658333200028598407) (lf 15101272273) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8117414155484147122316) (lf 8523817057) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819308727) (lf 3342709) (lf 12819308727) (lf 12819308727)) (lf 121509793800333)) (node (node (lf 42334217674763) (lf 8255283307) (lf 42334217674763) (lf 42334217674763)) (node (lf 125906229469349) (lf 3211543) (lf 125906229469349) (lf 125906229469349)) (lf 35738222026797) (lf 712789)) (node (node (lf 7600842271574514024582) (lf 131407411798191) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 129204227498123) (lf 3391797) (lf 129204227498123) (lf 129204227498123)) (lf 140200686117039) (lf 66526426767385)) (node (node (lf 13745439023113) (lf 2056315) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781505959783715618958) (lf 3227987) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 127008023109831) (lf 139103053766813))) (node (node (node (lf 40134926016521) (lf 13134604257418382180388) (lf 40134926016521) (lf 40134926016521)) (node (lf 10551960982613777367054) (lf 14167666970339759226944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279136297) (lf 3391869) (lf 66524279136297) (lf 66524279136297)) (lf 12322848423038629232654)) (node (node (lf 112711552835723) (lf 68727060930667) (lf 112711552835723) (lf 112711552835723)) (node (lf 56628003266567) (lf 3375389) (lf 56628003266567) (lf 56628003266567)) (lf 95509714830349899919687724) (lf 7852433429)) (node (node (lf 11879456909) (lf 2007157) (lf 11879456909) (lf 11879456909)) (node (lf 59927477723149) (lf 3277117) (lf 59927477723149) (lf 59927477723149)) (lf 106115691421873) (lf 136904298930329)) (node (node (lf 14563877015) (lf 140204578660539) (lf 14563877015) (lf 14563877015)) (node (lf 132504104607917) (lf 3391835) (lf 132504104607917) (lf 132504104607917)) (lf 110514274869385) (lf 53332690034767))))))
set_option maxRecDepth 524288 in
private def p700168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ec6568a671966381428f828f193602b400c81850df61e3c704884d0dca06fc69680071a0a1b2c35f86d1194e32a465286470c82170409a806b0cfe17cc6cbcbcf190e2eba682c4dd1a523274247806903ee2bb45518b911a0934b63c786fb150a365c546418594f632b45338cb31c0a29e465784dd1a5a34440c2817b0da230746108ca515462a9c5768b951bee15e4132853903ee32840408e07060a32726fbcdb90af934b670284dd1a5232742478d2d10a6099c136857d1bee2e42696cc21154e2e546964e0d8c4e199a705c9b51a9538263c786fb17b62f7c6cbca87151e2b4457b8d969c0f35244ab83de9c0b1d6c3ae8e019bda32926ffc957194137f6249848f1a55365e1108415034933e61188c99192a0a3c64d82a719460a8464b8cab015a006406987b314f629cc53c8a67195a32c46578cb30fe21f7c3768dfd1b7238042bb84c1085e365c20c844d037a33e43d98dff1a2133e64d98c9b19f20fd470287fd101a32a44aa8a51149227cc2b84e0590a637fe60e8df795462bb46ff4cf99bee203467c4df790a6306460e8aaf15462c2c576827f03ee046c6fb4e019b721ecc70088531a222034133826d1a5232a42be8c9d1bde2e442ec8aa3194a2bb4701c08103ed380660e8c2115462a9c5768b950afa09946ffcd1f03ed36e62478dd2929f253c6dc4dfd992e37ee3ad8dce9bf3327c64e82db074537de03081869beb23246564df39b9a08845ef8df198ca2bda6f7c7fd101e32cc4aa86a902f225f26f6c8c7195d365e21784c11b2d361e3688ca4919b32744668d8699eb33d464e4deb96a610626f4c4191b2f2d4c5ab8a87151e2b4457b8d970349379e21986ff034a2b445438b5317b6106410d86e49bcb2b5c6f1cce1000d2c4e5538b129bc320f44aa86a09a0722f46814ddf8a6a37760e2827e9bb71b94693cad118e22f6a4a9c953129a349a6eccc7116a5375e4a9894d10e137566bf82209ba7232464e4dd198ea303a6e7c8c7194937363a287510dc9372e0dc81f69b9305b46e3cc1f1b8b31445654da39b462b2a6e1caab172d370603482f103ee36fe1948aef165b31445964dbd950e2f6c3724d8b929e362a6ddc9dd0e5622bc45d8a491b7325244384dad8ffa36b46564db7990e2d1a6dac091001d36ce5398cb09b632bdc6d7cc6516ad313e6288c4e9b5b203c4068cb3195225545274dab99522554656451b8a3614242104da9972a369e6118c209b4b313c6d1cc51172536866378aec9b3f20b45268a5111e2280a6cecd39136d2cc65558b30936f26dc6c94c85990e32126cdcd391b2531fe6408c7e9b33067c0d084151b2f1b841104093812632926caca4d1965364e4ee870b1102267a6c8c79f0e061cac3764d8f811e003a6c6c9b7094a1dbc4ee4d8b9292362645d88709b0f17ec6524d8588be10826c1c5c50cfd360611081a51aff2bd46388ad09afb277444d888110e135ee4f789f11a7227744c688810dda21c444f8d6e9af3107420f84b89aef29945388cb3196220b46b54d759062259c0a286bd0d510e661cc8c9e9ae7077c0f185fa9ac326d44d989b108421bb46b088708ad726344c7898b0dda10844b1882d136615ac5284d71944e263c6ab8d498aca35226b7c82d1a7535b665c8637019e0f826aac9f11aa935ae3f187d70dd935a64168d67936629326abc98b1aae258c4d98a4a9acb20c46b1c967149d358622088830e29357e26e8d469abb13c469b82d716a631c458b4d5b9ab22934524856b12c610844c589dd086e28926acc56513e629326abc98d13161bb44b18d55904e293a6a9c8310d7a21826a8c51f0a1a10826a7c8c31a9a22dc4384d4d92ba27bc5254d398ed234e26a5ca4914a227cc6a4c56b0841351e4c58a2a9a8b290c51f83de9a87062c0c78ce29a83165c2c98ce3800e338c3724d3f8dce34f644f85e69a7726cc39e4d398ee61bb269bc4ed09c2106209fc13f0276003a69ac34b025e0ee2699c07b00fa34ca686c8bf117a3432699cca51a63232c64e4d2f9136199c33588f3110621c2696cd05196614f42be4d2b9a463272682c57d0a7232841fa8d049a53101c459897d1292349e45f88709a4b230445a887092c725744b188709a4723246574d21995e347e46388c91a1934765828b4198a22d0268dc55f1941346642986531836345e6408bc49a2b05140c34d1393e62892688c6bf10a620346544d0f916622c4686cc9d01023292685c8bd10e134264be8cac9a0f32b4682c95712f9340e45888709a030cfc1c34cff901a214a67ecc2f10d133ee1a083b899f332a467bc95512f933d64668ca499e720c44304cf18faa1bb2677c893060133b6094816a90eb21d443d838899d7001c54b8a9499d30d041c04ce78a5e15f2672c0db199b33340038ce397c233866228a9099bf29246594cdd8936129c2104cdb929a328266ccc811601335e5858c87183133564ab8cb299a712b4251842099a318b43334ccf8ece1dc43764ccd8f721f0c372429d853a3252665c185192933263bd877f194a325c04081f8998f03dc1ab839c998b18a43334cc38a5e200c10d827b04fa01040e54cc18e2611244ce4309993a0c246504cbf8d5a16bc3508cbd8c56003a65dcc9d193e0b741d14cb9819218da346c66b0d1a19a21e1c3a107460f0c1b54cb78d421aa40648634996b17ec2f8803f0bad) (q (ReplayFast.packedGroup 6 0x87c28c825f0fe21fcc3ef8ca70dda03ac64f821d195a29d45318caf196626cc693826b0b0a0f941fb8ca1193a04a403d816d1a5a2b1421481e108fa2abc6f48b0b168e131c262827f07721ff44918a5084d732640c482090a32097c3f887df0dda1fcc65387b319560a4464d82a3192e09ac03e8955194909ae38b8c990a320624696826b08ea10a4551858f16562ecc70c898f0896255416082d9194a32742fd85f908fa0c946f4804704363502693cc990312082428c825f0fe21f7c3768cab195a29d46578a63196626cc1488c9b0546325c39f875b109e07b46938df3194a1e644aa85850b1a0f944ee8ca11a4a286c0948a4b1246256c6548683179e05b46fdcaaf1589255669289ef144a27644c78954843b061410f82311932062406982090342146412f87f3194e03ac64f87f119560a4464d82a3192e02b400c83ff07460874657875d14be32cc6e98dd5193a01ec6964dd585ba0b646894dd388ea12542c78c9d05b2386210ec185043e08c464c818901a608240d0851904be1fcc65380eb193e0ffc1cf87df0f6632ac1488c9b0546325c05680191bf60874659880f10a6306460f8aaf154a2c2c5658dd300f6058c0ef8c9d04fe12cc295858e9ba7326428c8d2d02da11d4094858f194213442ab8359140a10844c78a24843b00640568231195606140d08c990546325c1488c9b043e034c0c482090a32097c6fd89c312e21ecc5038575145a347c53f8c8b15162b4c696826b085208726e7c4731b3332741828ca09b1b214c60c8c1d155e2a8c5858aed1c21087e6c68231193206140d082a3192e32ac6588a6f195a29ac6578d1f0312087c1488c9b015a00646cc8de9085234b66e7816d15922b2c5518aa515da307c0fb81bb04ce001c69688529b9f048c131800703ee34b45768c6f04d5366664c8d1f0412034c22681bd0a0a097c3d9826b15462bb40fb847d1ba509ae5648c1d02da09ac4294d8d846232640d082a3192e32ac6588af594de32b45358dfb195d255670c858e8abf248c4aa86831951087e00c80ad046232ac0c281a119320a8c64b8291193632c420a84c7098a349c10f8a6b195e29bc656816d158a2b245578aa316162d1c5768bb30abe001c5428a8715a206943b2c6fd03b1157e52c8cb314d632bc5378cad193206ec13f81f70ffa203423a8ca912aa157c6508a8f1ba5157e2af83f314a2163c4da8504843f00641188cab193206841518c970522326c693841514d632bc5378cad030a02b4091816304d6001c5428d2d150e214c5688c1d043b069455186fd176607662fd8dce834306140b08cab046202b400c80d3194629ec5398a7914ce32b46588caf1966076413082bd03ba382410e800702461d946bf816d158a2b2c5578aa51616307c10f8af50852387c13688530df61e3c6ea81a095eb0874003819f1bd22b446ef8a8710062bd4110421f995e35fc0ee8c99082a067c5688ad3150e2a2c5ed8b71043d35fe0328dd2843f086c26284c7082e105409181dd195e0624104816d1c3e2b14565847509322abc5528b47183e087c3fe880d101232a437289550dde2a3c6508c2104be1f7c37689b30ede352c4c789dc9843354428f8e0a951f0bc41d9421f843e1bec429476583ba0874003812314f632b45398cb114f232bc5338cb30312082464c873f109e1bd40d08ad115a62a1c5458af517b62dc45fa821f04421b8c3c4876500ce05b45628aaf1616377c6f484230852387c29585391942255c547825f0fe21bb44d98a4b13e6286c6c68420951f35444da84a5151b277450e8a4a843f048c20a8417098a086c37281c704fe2c2c5578ac5171a05b42be8065093108765428a8d150e2a3c5688af71b3107660c28cab14f632b45398a79195e08c464c80ad0032326c707828d192e076410f821d15ee2a3c5468bdf000e018c0b68ac915962a8c5528aed183e37ec610857903ee115c0e18de9032a1b943c7879510a5308610f821d15ee2a3c546800700c6388a10fc415098a35fc6fd8e2303d6018c2be8007172a2a345538a8f18422bdc4298795043d07661188c9919360a346558a67196629ec6568185015a082400c811b1c42087457b8a8f151a001c01d8125024e3284654856f12ae210c1458a5108e21cec0ec4e239b72387a6bfc6fb0f1e06946bf821e9c43006405682311956061453d8cad14e629e46578c991936383c1468c97098a37ec0b18e230afa38845c887951546087c5768af703ee2a3c0208e27951a001a712ca7b1b7232b2711ccab14f632b453c8caf1b72325a710c57d17222e545518aa715da30840fb8853008234b40034e1f82da38766d1857c9c372a94565816c9a2738642c784b319ba26746894e198aaa156c2104cef877233bc1d94e17993a0b641d14dcd92b225f2693c751082a086c0d28d271b9937c600382211be22a324a8c94b12a221c270accad194a32a4709c97d1296254468545058a0a14442104afd95362bf2708c1bd04fe113c0fb4e0f996208c464c80ad0412062406984dd098210bc12f821d0fe62bd46538a8701d614065bd85009c1332c41188c99041200640c480d309ba1304217825f033e1fcc56a8ca7151e03ac5be85009bef31945ef4d05838607da67cc3590da322fc4598870830b08c464c818901a6082467c825f195632541538ca314e632c41508c971aa2) (ReplayFast.packedGroup 6 0x10826c9ccab194638d46c94e5394f632b2728c8c914f232ba66accd51941393e3588ca89c9b26cc6594e4b983a2a8c5d98e418bf617e437e85c51c91382645988bf10e20fec4a6835907b20cbc1ce4dd9893210646ec8b6e9b27325c6c9816108ea32ac6518c9d092232bc704822f01d2329c72087ed0fb61bb43b78a7b14ce32b465989b313ba347c50d89491492210415d4e499bca068a723c6b10c521992704c491195e11dc64b8cab085211d40b180191932067c5688a87150a2d4c20c8e410fe21fcc3ef8ca70dda03643b7800700ca0a3464d852f02463824722c16d0082390e10e8ac49c8336cc6554d939946364c6fac493091e32bc64e8cab14f637d26b3ccb31082359a717c41915362d726c9cd931956328c14a8e2f1c77327471aca7b1c6729e46918cac808309ec13e8041000e2a145448a8715162b4456f81a30dbe072a3fdc72b0e6e081a3fcc7fb0dd21fe26b1c80d196632846b18ca89c5f326c64a87b3085232ac0b18019092211dc6578a7b14e6299c2bc8cad196232cc71787890f3e1e8c3ed8ca701e6327c2008dff118e32947168e311a221afc60c8ca9155e2034585827d027232844ab8d49149d38c66c5897c9c5f325c117842908ea00640c48e2f194e1fd407986ef0e061c2c64f81a313ba2b444d889b511762a1c4388b5313de10646ff84bd084138be3f686cb0dda1dbc4d98e2f13ba27cc4c588af10e225244be8a490e6e060c1034e2f8fda1b2c37689b313ba263c4c588af084221c40e88949040e060c4be4e2d8dea1d04715cddb034538966438bce99ef100467b4ac1800e2b046388a849c131ff4407880d196632a44d989dd143629244ad8d7c998714bc7048cc30dc9388e39181ca9c1320240e3827a852b325c14a8c949bff263c28e8a249bd314741744de78a56293a6dcc359194136d66388c269b47069437e85fa9b27328c6558d4f1b1f124c7128cae9b031a8c6544d7b89922c346408b749a9f3254699cc990542325a041c0831b1d0a3e64c8c95051e326a3b8c0851b691496461887084632d1c6438c48830b17242fc4163846206140b182ab1931146e69c849f136d097670c89bd04d5058e6c98ca3030a08c464c80ad041200640c480d31c120a4c64d8d7b02c6097c42e88550fb21fac3f28cb10dda296c5368a71196632bc65689b31a66097428d852b0a7237fc528451b9c3e05b4260842f158a2b246f48aaf154606f45858aed04fe07dc3ca86f51b01097608d81290256328465489570d4e2944524856511ee280a0b1cd7b046232640c280d319460a4c64d8e091b2602b400c84dd04ba146c6578a6d14c229dc6588cb3195a14846a8851f02c6327c22680eb194e1b1c29284c50a7237a4650843112ae25f41f78c9d00f61a1e1958b2b15462b240b645258d8e19ac6518cb3195e15f45c68b93155e2a945858acb0a4a09fc0b687fd00fa218465287711c5e333a292c1e30376099c0df80071bce2a245458c6117222a8c6368b8d155e2f3c333860f0cd6220c4e489af111a223c44a88710d0e33ca28dc2311932034c0c28ca304ba13746bd8293193638246c980ad0032146c65885211aa2147c64f844d01d6329c2928cad14ca32cc71a8da3098a14e41348de9194205b42188d4f1c55368e2be8e1f172a2bc4719452599361b1c2928cb30a7a15f45c68aaf1616368c7168e1e9b4704ac6548d89998a347e4578d888a4b1b1c335844d136a149426285391bd2328421889571a3e352a292c57d1b4636e228dc1851946364c70482311932034c1498c9b1af6137412e8a5b196629c46568163140e02b400c8e310a56131429a85391bd23284211843112ae146c64f852501d6133c6538a4f1a3f1b1c3358e231a3e2324715cac9193a2a8c595832a8a37146c4da8e2a9c6313746518e3b0d9a38c271dcca309ba15f45c68aaf161638ec716c07d03be329413f877b1c5938ee65184dd1c3d38e626784cb149533ce6628ca882c704ac0b18269195215f435d8b9515e233ca6bdc0d3031208241188c99030a328c7048493091e32bc64e8d7b04be1fac71c8cb09af7006405682311c12328c2478c9d092632bc64c81851b2638ec7208cb11bea32642498caf03d615e41498c9b14ca32cc0b68ac5155e2c2c5a38d7a9c83328c2498caf091e38e464e4e3f82da0ee471ecdb7158938ee1498c9b0252328471c8cb11aa2147c6a78cb314ca37d26a7c9b51a9d38e65388df492a732b44be8ca112a6327271bc4931c3d38d603d807d19e938ce095816319521abc6794d7b993235444da844d0a3e11d424281e1091e37a464e84c71a9e328409483b904fe248c3fe8a51149211a46bd4d4f9a92353a717c5ad13e226745114db98d8e26d46dc8e2f1c4621843bd8e31994a01f470f4e23905a209c7114e2f825204ac6508ca912ae20c46a54af198462bc2679c263025633cc0fb4e2d8ffa2182679cca90e7e33ca57dcc1515f538ae4ab83e914a221644be4e2980fa05b2711c6ed1a7216ac4308ca5106232a403e8e21825605b2707cd331959382e3668ca49c1306141188c991be70a9464b4d93846232640c28d8585523252693cd391366087c1358a4d886e132c6c2426b905a29342678d9e843f364c22189dc843b321c58541a194b632ca0c2c231193202b410480190312034c655818503420a8c1488c971936))) (q (q (ReplayFast.packedGroup 6 0x73475cc6e515be39c663a8bdc95ab21a456a8006985b097c7388c2c9d6f04b429d8e1e9d5b204440b86e4985f04ac40e8bce985b097c149822d09aa0e7a54ac22f0dde0184069802701f60444082800f194e325401d82a5192e3ab419f838f072a3adc6578eb9194a029c3af8881116621c446d88f506b223e4650897d14521aec4cd8ca9084604b40b38ac515922abc5518ab715da2ecc2fc85fb0b8617042ca859710d23a3c6138c29185a30bc5438a8b15262a5c5688adf17c22a540d286e5000e07cc0fc80bd08a608640e64eb98d9a2204458887111ea25f275bc8c9118e029a75ac75f0bf53ab61528027020a3ab40538881118e22c465788711d5e3aac1cd83ff194629845368eb399663ac665889ef14513abe22382e89d5b0ce41fd888111920e6c755c4430a42266a592ca970be62a542cb800695372a6c5924ea988320734753cb5518ea2b7a5e7c167158a2abc5e786850d06170c752c5c11d1d3a8e1aa83d69d4314e413e4e9f94c232ca74ec8f914093a6e3418dfb82d237ec5e74e9987d232b274bc30308322c7c63a8b549d2b1484749ca6d19613a46013800e8113022404a800e9d1f18443098e8d8dca21a4735ce6b17c13a2e41a8a4e9d1324d44ba4e878ffa2074742ca4f19653a0e4ec888111a93a0606980eb1cfb0e8c64f4e61913217e272acc9b053e328a27cc91d09f20e222a3c2ef0a8e0eea729c3410a820ee2728c34307713916281850f084136d64348db5191138364ca8a229bfb30b44344de9985621a26f2c8331951364e2e08684895312a42104d7f8c2218546a04cc5916622fc6624ac38fda1f6c37647658116025c0074499952e2b6200ccca319560064729428d8bae001c5d38c75151100666518dfd1956328c00c8e52833f1ab4706409b931e147451540198eca12646538cab1946026c0b08d930852058c069828d193629cc53c8a670af232c46578cb31b1232a4095880d04fa2c2c5578ac502da35fc00c819f045e0aea0cfcc9f0312034c64c8ac30a4202a412f8a2909b227c411640198032039c06b8de5033d3736094812b1c890a3664b847503120a3464c80e7193e29cc53c8a67196232bc6598de91b99392e03f816c9b9b398410343dd823604b465083e90ade255c1ee83591a3d1ac63588dcc9c8b32a465086b112b2363e1f4897c96bb2d743728a9b17c91d966518cab1b26026c24c8d8f0ec92d665ac84189c5b10846a8898f14552b762d481a51c5a2e7a3b2cca719461d9464d8add1ca538d6721827695bb018456e8e5119392b762148163003211dc71a800501aa02ac0cf816d15a22b145438aaf15ba2d4c5858e5504fa09dc40481ca9c6b12446578477194e10a40b1801901a615e46c48ca9025620347224ac3803203d4561819e9987390c0b64765994638d43b24cbd8d6232f23b2cc97194600640698cc3193e0a3464c823f01aa1d947294e2d95262b5a65ec66b0cce00b465e4765993a12446578061085238b41f48ca11c963624654812d02da2b245658aa3154a2ecc60f8853100a1ffc3b28e2a9c97058421486f503462b445438a85000e00ec4bd866b1cae00b40504d898d623622716cc9d092232bc03081610852299c6598e310d861ac46528ca91c5a39f472588529cfb10a43fe88050ffe38ac37e8e7d1cff05b472fce5f159139f608d812d1942255c2b783dd149e23e468f4e7b824e17140b685f31cb22b22716cca50dea38b40d1878915a22a1c542800700760284005802d005619a41ce88fb0c6d39e67188cb29987325c073828d193112666558ca30136364c0b1801901d203640758d8f09312dc65288cb28933327c214819f15a22a1c54280071ca6062423a8c990852067c5698a8b16e2330c64e8a7314f2299c6588caf093232cc2908e77089a28a44f98420998701946614ce199c21062661c429033e2b445438bdb16a62b7464b8c99092211dc657828d1936048c0b68ac515922abc5518b0b1766330c37a87649a2b0fb468a4e77931e0b6428e844a9ceb376c0d24225844a136a6fac95f19412c565558b149533001c54d8a988137328c6fa809a9ce717142fc4e7181960e7a4b0c961196539be5458ba68ad315a42104e6d883221a45ac8e6b988a30b2734cc1f0bf6399e5528bb49ccb124c6914ce1800e33845ac4e6387ba328204dcca3013629ec6554a4b949632ca56aca95182a30ba561cad518ca2b0a72fcaa3176617ea6d9c779131a1c52679c8830b710a866798ca6813732b46d98c951b2632ac65180d30136329c36582a1193a101c697897c8543328c2488caf01a61b2c3338c971a5e347c4be88f7054210045148a230886272c2918a671c7338e46594d338d0638945c6409b992a32ac699809b1c6738cc64e4e099c12328204dc491195e034c64a8cad01e6327c04d8c9708ea06246f482071cbe398668f894913de28a46ff8a230a16272c2108469149537a63b78de88137026c64b4cd58a7a14e466a4e5f94ce32ca72ecb1117ab31445ea4de99a3e1de44eb86ed13ea288a04dc401011e026c0418c9d092232bc68f88bb06be0e746f4839e9b6736cc6554cc5998a21c272dc6f51c55330e66184189cb331bc5d94db39b66328a72bc8cb118e32742488cae9cab113c29784189b2732ac6518d8f1b25359e29585390a76359c64d430587c60f7c1ee830506aa) (ReplayFast.packedGroup 6 0x250c0b38ac915462ecc50085fb0b2a2f3c4348e6b1d59027e0148775012e232c005800d013e1b4c07b8ece840319c42fa417d8056009c1ce40958dca39c458f402982fa21643638ca7014e32643698c9501d21aec654809711960fec0308a8b117e232419c86d1195e2abc64d812b02ce2b245518bb300520224100809506be16e41ce839b0e2a0314221899b143a23f2014ccaf194a018464b8a85056a1d7c1d185fb0a1e145c014859113361c52557cc9500c20a7c14c8ca3192e2a14249839d07460d6447c84dd194204b475b8e1f1bce32ca545c97702f92a1601388330229289e37288211ba22f72500c5c30bf1265648b88498b2a194a0bec6e9014e025c46583fb0dce018476588611d8e32a44ca8ca7117e0ce476686d1129e05f407f88f5129a32cc4248c9501120e6c650829f192e13746518e651d6d26567638ecb0c721ba437388bf06723b344a7802702fa212408a82991067003404f46cd8dca2f8462281bb1522001a34fc6851b2e17e22b4c20f04163502293cd1717610aa63418ea50d090956084866a8343170467140a1944e32c204bc0a71096025c65481a11d820aa42b486cd0d8e029412a82990562080464d883301410f7e5ad8c1517c502860308c95193a328c09580a503ba09546528c9912e21bbc4bd80a1194214e434f881d1032204c3728bdb150e3224293802d0056009c1ef87148a4f325464e8ca3022a33cc38a88811d5e0f7e1d1839d09ba110c2668e1f0a4e12445038a7c8143325464e825500c22654050811519e6013c38a83df07b62204757852b06b20e8c68f84dd195e124470f499580c200b401580270e2a0e8c1ce888109ba0d644388d1f114232bc1ef84910a56387a419c04b02ad15a615481a11d82325404b8ca9193a029c64c884b0dde018443087fd0ad2329405281dd05320ac464d8ca30d3e363c650469f825605b45648aa317662cac5628aaf161614e4750827f041e082c2d886e517b62f745f08be3150e2a2c5498a9717e62b7c5488b5b0d3e1d8c2488e1f06520bbc69b469f8b6217e42fd85c5000e072c0118477065516c62e0871d0bf115a64be83ff194616c465988c70ad117fe3358ca68b6325f41f48ca107fe328c64a8ca9014e32640308835193604ac29c88bd1cae22c470f887109ba13d475842a983423b0404b86e90dce0aa465182b1053e02943668861109222f44a742a983423b0464a8097193a029c64c80610552326c14c8c97014a123c3668861106a16c465884f5196632a444d8d0b129a37f22d8ccb30dd217fc5158a230a1623c450242a9992a32a40538c9900c209840958cd5055232c42d8897710c116c637486e7109228fc706894e855313d470f8491195e296c6c58cb283430acc369818302fa328c2d8800b005625f415481a119610aa637483a3073a226c28588f510e20dac4ca8957140a288a0d0c1a110da0e8c1ce8d1f099a0aa4657469787be32822d8c2af0566328c0be81830da616c2305ca85000d06864a781a08b6325f444d85b1073e0e8c47a888510e116c62d8839d087e221417445b19136133447a88711a3e22f465780a3001a0aa61b589571d3d025e35d8097055e060c0be897d12a2252c4ac88bd110a0e741d184cd05520daa014c029088206c2154c00b001a028a04bc6bb014e32647608861106620c464d8cb30d2e0ac410085b11946012c34f86990a7a025c64a8cb3193a1ba4050802d004e0aa433584dd1d85025e02586e9012e22f430588b1001e1c5443880bf018e3abc47e83a1143a133c5004697814a0ad41ff8e128b631aec76082b10402328c34b808b012e003c2d886311a0516c62d887151a4618143524d239102254234bc6bb1d8221844188cb31066326c29e8c95193a029c64c8d2309ba3b0c6c4839712fa254434b88830cc136264188cb31b1215a2761c061194e03a40b78acb154a2e4c52d857d196212446578db3005a33ca691c8311966348c74eca5b1961348e51585ff931a15a65308cae855332cc015802714b632c451483a109ae3a7212ac00b001a0282053c2a90bfe029c35d8ec71d85029e14980a6835732842b18568814f32a41548c9504aa17fc65280d300c2326c09580a7031206ac64b80a51d8a059c5648aa315da07e43af8d22814f3b440538e9519621ba438a8d39195e0aac75f4ed18bfe3b42252c4a5095e10822ffc255014e1ba466782530bfd3b4612a8111004e33ca6f9caab159d09566f982550556328a74ac5211455095615482550d9a077405283fb119232bc19c8e9507453b161558ec484ab0954767cecb06723b361fd88bf116621c447a839c9d970fec4be4099813202340074ec987b63282763c3fb117e25444be4ec59cca328a749c6a30d5223cc31a42558552029c76281ab014a231c65782ab04aa328c5158e929d8b0aa476080a70e2a182c76243e187c23282762c2a91d870a940524ec18dd2333c3ba80a49d7f29b46514ebd934211ca755c27f04fa06ec6f84e43837a06ec6704dfd9d6e32822ffc60b0e2916c62d885ff12a21a92053c2a5014d30b65498dfc814f029c15488c9118e029254ace4304f9029e54a87130dd230b41fd84011d7a027400688811d5e3aac0534ebd952a1c4c374800b00563af4053c25f07420a4c26a822c814b029c00480a4985b2a5438986e9185a3af64408eaa9d77)) (q (ReplayFast.packedGroup 6 0x25c44684cc99956332465746578cae329a32cc659194d18c63188ca88c6b18e431a4d378cda35b465046378cda18da316c62d194d18ae653862b1951075e0ee826103ad044e117836d02c2044a0abc66d02c209840ab4155874a09840b0815482b30e94336816102b1056e1d2826102c219b40ad428b8516326a353c6a7195116f631c85bc836f08bc0db41b583ba06d20d9c22f03ba06ca2ddc5eb0b751db6652876d195d1da66558769195d074e0e98c9a871f0e3c64f4397872e327a28acca3193e145464c45219932327c2908cb08a2f32c46518517193d0e361c68c9e8217327c0858c98820b041464c4109994e32540848c9e872b0e5464f43f9993e32741fc8c9487c7328464f83e319390ffe64f8ca307fe32b21fecca3192a0ff464f43e5993e328c1f28ca0821f327c0878ca6820332540808c9e87cf327c64a83e7194118ce33686390c65057e1d2866d04c2057a0aec3a504c219b40b0815c88170e942ba831702c20db4205440f874a0c5c0b089710aea103a0c3c18719290436653810d19311ace6538c950d6632a2357cca719561abc65440ff994e03fc64f40f9994e03e464a4103994e040c64a46c5994a32543628ca68d93329c65586c919291b0e6568ca50d86329a363cca7195a1b1c65546cb995a32543658ca69a4732bc69c8caa8cab195465347f38fe6326232dc65b194d197e32f8ca68fc732ac3f18cb08fe332c43f88c988fd7326465887eb1955331e6588d6b19551f6e65387db19611f5665387d519551fbe65387ef19311fb665387ed19611f8665387e11955197632e8ca684b7096c64c47e7994e32ac3f38cb08feb08bc31c884b0fe91fde4258a07045e1fda3efccb10fbe32623eecca70fba32623f4cca719321fa4655483d996620f4654482b995220ac655482d996620b465548419966210464d48279966209c65546898d1232a242cc8591955215642a8caa908b212c130866d1089211e4258a2d04c2211a41ccc9b107232a241fcc9b107e32a2421cca91966210c64d483b996620ec64d4287850e326a144c289193520d66558cb3106a326a636ccab1bca326a417cc9b105e32aa414cc9b105232aa430c8611955293e6508c95198e327a1f9cca119460fcc65643eb87d6328a1f8cca3192a0fc4650429f9946326c14f8caa880b328c6568405193910266568c950812328a0becc9502fa32aa4b2c6a510b21aaa4afc95f12ca21c2082cc95020a327a524cc6f18d911ae527846b14911fce65887f3194d342e0b7816b00f604a41f5450d8a1a354466989b513b930863f5883112ce30846b889f313e2334c2b58d3913ba28f42924a5182de05ac03d812d07d732741f58ca08eeb1dd43b586ec8efb1df464b4525949e29444f789b10a4933c603e816e997b27bc4ad8a4e97c310c40d149b393de353451489b315852a362838513084226d45464bdb825605aa5dbc12d1ca52b363d48a04954f37ec3424a9f8956127c2104969913625a219ac39f066a0e8254bc11d176d2a4603d80e709fa05945488acd06522a9c5974a93960232045754a9180f605945638a9f1602092c126820f041a063c0c686e517c22f8c5498a9715222d6c00382f508312ede06a820b02ca02f45628c87156d2d4617982f115a91a8e31586a295572aac5a84509918a14225cbc53d16bb04ac40e827e96a717643514b0b98462b321efc3df08312bce05f8e90955f1f846784aa590da21bc4684aa396ba106245cc1290a9638fa3fcc3550aa20f62284c8b910e112a61c3838906820d1416182c71cd9127624e84a8811b142428587f8805300a442e808c9517009c08a4a8785b2112a542c5971c9127166508e071965266e7518ca092fb2aac57942b3893e39120bec2b3194502360468c95056605f2463c20d041633821f4c1bf0d9905f60be80290dce35ac6588ca3118e328c1f48cb2929b2f8437242af855e3252046c02902fa1b9c6b58cb1129a023465188c794da38c4657408d8052058404687e50fc2231a4a6c0290fc202343f281610dce35ac6588cb314b6328c463c2b1014a2a1476743e980521b9c6b58e9c82fb01841ff8ca3080232541f48ca100521f9464c86e71ad632c427a87e1194e03a40468ca50f6605bc5638a9f1602092c1268acb154a2e4c5648aa317660fec05281dd193a1bbc14c8c9b0a72083c106857d085211dc20c8b5316b62a1c54b8ad117c6068c37285970bf61c6c2fa408d80521f9464c87e1194e1b9c6b58cb100c2253464a80e902fa0024006808d0116045464e8c97118e22f44588caf10e225f41ff8ebe92fb12540b78ac912fa2a8c47a8b2b073a232e160832a82fb00a44a686e71ad632c44638caf14da328c1ff897d1136232c45e8871056223d40be809c929b00a41598ca30dce35ac6588a6d1bd923260df874b03ed215e2c885fa812f253404b4833972e17ec5558bb88cd71ef4107824a87b73a4465e43a3801620ca1accaa7176d0ce64e285fa813f10646d88222812f0d641ed40298dd2025c0148705014e027c363866b0cc23b2c07f88f30c6d029e35d8ec6813f329c01487750dd234e439f80a71932025c4658ca5013e1dc464a8a851d9e1aec42b8ca9074625dc1fd86e7067222cc368839d11f22924527846b137d16e65368e5487471bbc0748cb307f6018419c86d1073a236c67c8ca1025a) (ReplayFast.packedGroup 6 0xcee19d8c9c82f305e464a417582ea32521f6cca1193a0fb464a4401993e32542008cac87ef327c65183f71939361e64f8e99194125ee4bd8cac92f325e465643ef994232b41f78c9c880f32b464e840719290fd66508cad07ea3252201cca3192a100c64e43fb993e32b41fd8c9c8b1b1634651458b8b16328a3ecccab0fb23262668ccd1194d189e6538627195120de65988371951209665488251955199e3338ca68cc3198465346638cc6329a6a9ccab196632546a98ca89a7732bc69d8cb28efb32943be8caa840b081464b46078c0e32923b7cc970ede32ba3b5ccab0ed6325a3b3ccab0ece3292667cca5199e32aa301c60319491dfe6578cab0efe325a3bbccaf0eee32923b9ccab0ee632ba300c60119491dee6528cab0ef632ba3c1c84b03ba17ac3c1478583ba212c4e18784822332646538111193d041e64c8ca7020e32521c9c393193d03ee64f80fb193103de64f80f71929094e1298c9882ff05fc64a40fd994e03f464c47d799621f5c65546098c12329235ccca5192a1ae465446b5995632a435a8ca48d231a4465446ad994e32943568ca89a2332b46888c948d83329c65586c119491b3e6558ca50d9e32526c2ccab1c1632b235bccad194a1adc6544d75995a393c65346bb995a32ac35d8ca88da732b465586d319291af66558ca90d7a32526b8ccad1b0e325235fccad192a1afc65446d99096058431c866d12e21b62148cca319360a4464c429b9936325414d8ca2852f328c64d8297192d0a6664d8c97053232aa14ac29519350a4e64d8c99052632aa42dc85b195509461288c9884af095c64c42ab9932328c1558caa8547326464b82a319450a9e64c8c95054e328a156cc95192e0ab465142b1992e328c1588caa853b32ac14e8c9a90bf217c65542038406325a0b8c1711929093e1278c9884b3096464c42a59932325c1528caa855f32ac1578c96998332ac6c28c9882f705ec64a41818302325242ec85d195527064e18cc08f0f270c2f581dd0f0d233e2f589c312e2233a175c36d05d504661b6822f02c218e408c4115845e18e40b08114827f328409f8c9488230db418b816112e215d42084117845e0db431c8161022d0aee117884b04c205842ba82ba857b0774425857502c2098415e42b7845e212c0ee826102c20ada15fc22f109605840ee8575057d25b651689c091a717ac4b8831711a5179e2f585e68bd319b42f445e58cda17ac2f243a5874a25c4336896c92d70e944b88a2d12d5258e65989631941267e503899e85cb0c5c1b682e4933b270c4ce46a58d4a32a26aaccb11966355465543d987b23282692ccaf1a4a329265bc639196e32a26b0ccaf1ac232ca501ca07140532e63368cb892df0e943368a2d12dd28165168a0494a7294c6594d69995e32cc6b48caa9acb32cc6508ca91aca32aa115c22f045508a6130822f045106c611781dd03610ae6425822f03ba15d413082b89a9732c46598d4b1941356e6578cb31942356c6584d4d994232c46a68cb284bf097c64c436386c632821b4c36d06d10d761ae8c9e9adf36e464f43d387a632821e2c3c519410e2e1c58c9e87830f04650435f86be327a1abcc9f06ae32821b0c36119410d961b28ca086b70d6c64f4367874a0db41b3436b874a0daa512ca251961288e5118cb087ab0f546504331866232721e8c3d119410f3e1e78ca086670ccc64e432d865a32721dfc3bf19410c1e650830719390c4e18b8312878f0f1c650430f861e32821e4c3c919410c561d28314861b0c34650430b86163282188c3a5062e0c422b9c3a504c228b42b949bf938626fa0edc26103b507560ee826103a914a61178a0706da14a26a4ccb31a92328225cc1dd0aea0c5c25c44bb93860c5c0ee84ba8a1732c42858c9e8a07327c2818ca286ab32841aa8c9e8a0f32c42838ca29ab332cc6588d59194127fe4ff8cb293f327e4658455b9946156c659457f8afe328a2b2ccb30aca32822aacca30aaa32ca1e5c3cb1941154665085511945155e651855719410a161428c9a8b0b161465145838b06328a2c0c581194515c61d2857504c215c22b7ccb3193615bc65045679966159c64d45639936158c65045619946326c2b08cb29a37328c68d8cb28abb328c64d855d1941156665185591935154e651855319350ad6117857503ba058413082b49adb32bc6598d6f19551a863508ca88d531aa465446ab8d5632a26b5ccab196632546508d75195116de2db8ca68b5b329c2d68ca4997f329c6548cbf194916ce2d98ca68b57329c2d58ca48b6b16d465345af994e16bc65245fd8bfa32924eec9dd195d081e1038c969a8f32bc6598ca1196235c465543c38786327a1cdc39b193d0e861d08c9e945728ac6584a29945232c21cfc39f193d34e66578d471961163e2c78ca2814707742f5831701451b5e33689710bd618e40b086d691af17ac4e18971062e235a36dc84b02c219b44b885eb0db5236618b89c30bd625c446c46d59096058431c85eb0cda1b5236ec84b12e217ac31c81610db90e761ce8c9e82ef05dc64a409381263252047cc95011e325a0b9c1731929024664e80911929021664a80851939060e0c18c94813b0c5c0ee81610139029618b81dd02c217ac052440d874a25c40b0831706da1032174c31705d10b9e18b836d05cd23564e185eb062e2352468c3171386)))) (q (q (ReplayFast.packedGroup 6 0xcd464e46a3994e1a8c6544a8b995a340c6524509994a142464e4317862e3aba159cca3193e0acc65745eb862e17ac7414029995a327c0148caa92a332b46eb8ca0894b325c2528cae8133329404c8c9c8da332a45a98ca487b7329c65483db195918e66548951195908be65686d11939058611781610c722a2a2dcc5b919550e8e65486391d2507760ee81610bd60e8a4a7ccb3129e32b20d5c1ab19352a1e64e8a87193d08961128c9a8ff3328465187f9193d266e4cd8c9e9bdf328c7228c9e992b32c464f8e951931029e6568c9f193a32a40538caa84ab329c64a8255193d2abe64d8cab1d1632ca552ccad193e3b2c64e4097995a327c04b8ca08ecb32943b28c96893b325c24e8ca28113325c0448c9c9097329c5578caa811b212c31c808d193d270e4b889c3062e2a926cece17193d281e6578a071b3a32aa28dccaf1956328c503851a84bb32cc5038ca304ba32aa6d9ccaf192e36cc6584305993e32841828c9c9bdb32746578cb11cee327a1eeccad196632bc64d83dd193d026e6578cb10136327a6e6cca7193e37346564d1f995a347c6574cd5995a32747048c9e998b33546564771992a1dc464e4083992a020c64b47fb8ff6325a0cfcca51952067c6534575995a32746548cc5194d006642585750031379e6578c991c5a32c26b3cd67195d34f62f58d3c9bcb32a46568e47194d1ac66568ca119521ac46534d159952327464a8d15194137866578cb11bfe327a561cca7158632c2679c6390bd633ca6eaccad1cf232ba67bccb3195232b464a8cf7193d374e6568cb31bc232a26e8cca3196632c464e8dd5193d076665681d9195d23364668cae92ab32bc6598ca5196225546514cf9995a327c6508cf9193936ee6518cb31ba6327a6dccca31c3232ca693ccaf140e32cc6938caa8a0b32642828ca29b3f32cc5038d9f195509ae5038cab04d632ca2afccb30abe32b2683ccb31a0e32824dbccaf140e26da6d8ce05195936ae6568caf1b7632ca689ccb1194632cc6898c9c9b37281c6578d9b1955087e503821f195d35f66be8cae9af30c5c0ee85751af135de6bb8caa938b27146564d8f995a32a46f78c9492c325846544d5f995e357c6584cdb9bea32a24adcca912b632ca4aecca112ba32ca522ccdb1959252e654894b195925266598949195927f64fe8cb293f727ec65949f593ea32c24fbc9f7196128fe51f8cb29483290465949ef996227bc6594a39947232ca4dcc9b9196528ee51d8cb2947b29146594a1d947a32ca4ddc9bb196526c665989b1195d27364e68cae9397272c65749cf939e32ba4c8c991195d265e4cb8cb0931732bc4c58cb09437287465849bd943632c20fdc1fb192d0f5e1eb8ca0936b26f46594999995e26d4659451f9932147c658498f995e263c6584993933232c2288c993195d098665185111931089e1178261044d08b6130822c834f325c0d38c98835332640d48c96835f06bc64b41ad835a325a0e8c1d1192d07f60fe8c96839f325c0e78c9a894332742508c9683ff07fc64b469d8d3a32a2347c68f1951176e65285db1951177e2ef8ca89b1739346574d57996632c46578cab1aae32824f8ccb313e232c24b3cca91942259c659456b995e32cc6508cab0ad632c26a2ccb31a8a3282521ca431965291e5238cb293e732cc4f98cb08adb32cc2b68c9a93ab275465744b1992e328c2588c9c894732bc2518c9c895b32bc2568c9c895f32bc2578c96896f32bc64e84b7192d12ae65784ab1945127e657849f194512d66578c97096a328a697cd2f194d27464e88cae93af275c65748c1995e230465248b5994a22d465748c5994a231464e48b7995e22dc64e49db93b632ba4e9c9d3195d27664ec8cae917732b445d8cae917b32b445e8ca49a1b34346564d219a4232b2457ccad115e32ba458ccad116232924bbc9771959343e6878cac8a3b32c428e8c9e8a1f327c2878ca28a2732c42898ca29aa332646a88cb08a3332c464c85191945287e50f8cb09443288465845878b0e328a2c4c589194518163028ca48f0332946578781192d34fe7008cac85bb327c16e8c9c866f0cdc64e42e385c6327a16fc2df19390cbe1978c9c87230e4464f42e185c2327a306c60d1949230e64e88c3195d33d667a8cae867b0cf464e42d9993a0b6464f42db993e0b6c64e44a7993a129c651449b9946126c64e4cdd993a33746514cd3995e334c64e44b3995e32742598ca2917f32b445f8c9c9a5734ac6564d31994a34c465648b3993a22cc6564d29995a32cc64a8d29193919963328ca68cd319a465345e38bc632a2043cca5010e3252045cca50116325a1e6c3cd19411a5634a8ca88277328409d8c948d1b32a43468ca6828332a40a08c94827b32a409e8c9482a332a40a88ca0829732840a58ca8828f32840a38c9a829b32840a68c9a829f32a40a78c9a85030a0464d41499936052465442838506326a3f2ccab0fca32624c6c5eb1a7d1de6657898d1961148e6578779192d0db6117857506da148a418ccab196620c465445d999521764652462f8c5e32a2314cca90c52329a349c69319511a6634c8ca88d371a6c654468b8d1632a22eecca50bba32a22f0c5e1195105166548ca1028a32526c4cdab196525666548cad12b232820a9cca91942054c64d4143995232540a18c9a92af32cc65089571959) (q (ReplayFast.packedGroup 6 0x3c64312484780f605ba417c72b108d20a6414882e9e9f04040074f4d982a1d4c5f1cbe30dc93d2e6dc858e9e9320c43544f478ca218543098ad49e8b12047a1c1bd03ed3d061aa839e9d4731b40a786a895b30b5c7518ad89e7f337418487f89e7b194432986130c2a16542cb8ad49e7721f41954f39908a1b9c4cf4f3786aa398a599cc7116653cd666c8ac69b8f371c4294f33970a1532798c5050b1d3cbe03d81649e5b2f345a2cb9916893cae02a83129e530e1c793ce71158d3c4e1638f129e4b0bcc1944f139e260e2272bce57077120be41786ec9e471bf401081a49e431e643c882789e3f139c78ec341070d13e616184f896b72d6c20c4f1b8f22203478686250b423c6654c8bc29e2f03ac0b74f1599be2dc42698a02978b06340c78986976b306c60f8c8118a22f145da85f90b8617046104f1386562cfc6408b289e2311f41944deb98e237aa305cc710c153c3e2b08b709e1b20344048f0b8c4a37de3728df71779395e1dd83451cad3c2641286ec9e03154c7804daf883236bc5be4f078f66214a782c9b119bd3c0e32888530c1e1ff43504f018ab2108277fc2c706553bf60df81f69df71c0c3c18ef98dd61fd277bc80f0a9604a413e4ef383f207dc42986fb037e06f43da86e517c630545ad8419085e0b0c1c44b2b94962b2e4c78db8862f31bc595410b9de6042c3e3852115961ecc18b80c31ded0c5e2908e7d110a3be477d822f062e28aa77dc52111f228a277cc52100163bde76f8a28976721bc46a410b82162ecc77aca791a7d2ece7798acb02161ecc5338a7910a234ac6ea8d1f00fe35d447c812d145205b477a8ac90b2231bc5d981d89deb13341ca866911f6033c1b54ef394e6042a778c4cd06d5222e44585ba969b31445a64acb82162b2c7194eef8d063b0e30786669597042c5398ec302161484285851d0f8e1ee43e18421089a299c53c8851109a26646ea8d750d8604b403f816d15962b246288c6f15de2c445d98d1f12ee17e44f785c10b8a292c295856d04fe0f7c75c4ec58c5223f2761c7b307360e7c0188ec31d8a3b1c5154eed910a0ba2762ce33021506d6546822e82171ecc0da851714563b141cd839f00623b1c0854ec58f6606d428b8a291456042c76f800b01863b1c73e41b58f661f143e48ec30a2a0e7c73e810b036a3bb41b5886d11f6199c33486c300723b12776c00b019e032c333866904be1b0c44587110b7506d628a841d09aa0d741ad825f054600d40da82e90dd216cc2ff86690c6e35d2761c7c50f920442085c7b31dda042c28b8ed91451042e77687b30f8a1f2428a810b02223b0c73e4eed9dda1f143e4851502220e7a776c7b30a2e28a4695822f14be27ba775c39b07ae0b647734ee9888e22241754ee78aa2155c2104ee599ba163a771cd1b0d2d3b864e0825e9dbf23e426b836a9d9f1ebc1164df99ade0e7a1c9c3550726337419e40fb81f63b3a085c10b1bf12bce0258af29dbb02fc1eb4edb948a23e41ec4b8997162e2276cc8f9045d3b5e38785ba9dab33742ab858e9da725c450287ab0d553b4607f8ecf86ae0e7a766c10f1bf13b2e4408a2a9d8f222418b4ec585d2111412f8291045a1ba43d685bb0cd13ae675c81ca9d870b7475f822f1a6223ec1af86690b761ba4388825f1d8308b41484ebf86ba08ba026c04d08e5390e0958682960305945638acb190231445808b11049a092c13f818d0316082c72143df84fa09fc11a820d037e07e4372848907bd3ade2b783e0802b005437a8e489d63229c1894eaf8142337c6c58cc69d5b34e43d18a249d4f27bc6924ea586561b9416b8be31d47305458d4e9f83ee0ca402fc1b905da017a74eca6714f2375274ccd890d513a5642186a89d27210c3534e918eb634fa745c75d0eb633d2741c6291cf3178c4384e77983639c66408b3e9cd7124c67a4e6593de289272bc34316a1395638881b29c9f1ebc5024e4d8ebe0aba723c7591a613916086800e9c6316443304e2d8b7e386631486a09c17382c6954e178ae22dc2709c52b0a72210c5b84e0b94f229847028e0b088608bc4f7885d1445382e5308e0b1c0138364c489c89c17298442e8e049c13337c5128e07934225fc4e44e059a1225241174e01993e28a26ffcd09117e18e26fec7e71bf734bc6844aa585b20e6c55288f5045d37d6096816a9baf0b646594d0b86be0e6a681c7f10fbe1bb265eca611a5532ce6b7839a996310dc21f833c995f22cc18a4cad943a288a655c35701ee0e62654c96d13b9329e6848ca5917a254261ec7b3145530ae4348c3d18ca30aa33dc2770cf609ea610c6530b26308261cc5e11ad523be4778c4b190230e2651cb05179331445e44ca19b8e059a64fc9ef045d32765128a2b0f4628125aacc7516aa106264dc5c1193317140e58ea70831325e35286a70e6634f2610c6530ca216547474b5389ba289246cc76d0eee1bb2389c94f08d5112622487130369235e46c886b11ad259665589651951257e654895f194111ae2358cb2959b342c651450d995e32c464c8cb30a1a327254fccb3195e32c464c8cab193a32846108ca894a329446514775992e1dd46554525996632746588525195d2a366548cb1197a32ca4d9cca7194232cc65789b3196128b66588cb3195e2a346514971945a2b324b4ccaf153e328a336c971145a19b44b44335993e) (ReplayFast.packedGroup 6 0x28b42918f7116e13ea62c78acb14553e9e37d8be29f4b145c7664cbf8d5e199c3158d2f18de026465f8c709f4728a44f98cdc9f431ab462286a09f3f1ab47ce8ac3033e1bb27cec7ed18c93e6e68d8a2d0b1d3e664a686e51bc62b9c08e820b02d62b1410e827d04f215240e54f879b1620f466f4f6f8a2a39f276ac8250c4e36023fbc7030fee1bac3c145c79b7a171c5d240938126003a452c6930bb2198401985ad0b56229437648d18c1a226c44188d09c4f2c245bb4de98ef621825f3cbe71899229645285dd10e2003c47880c10f6137464798d249b1f03840c5816518a33cd412646998d32314465f86a10bb2212c3338661017e00cc0074cbf98a2189c34a8ccf197e1832628c05700a6314234cc82b0d32209442586ed190f16ac3304c518d42189c3148ccf0c1a220c2d5887118a21bb232ccc870bba176c2ec884b1b1e031431386290cb2003c66786ed10e200bc44087149b1f212c3538661104a3e1a643c6a90d4a209432c8f6e93c7083427489e316c5320646188b710e131d65f1894d19fa0b346f14c7390961bb42da85fe98e331bc35486a70bba1764315800f109616bc2ff4c6f9056209442586ed18cb16ac2ff4c6381fe043c007488b8072222a62cc88505d5314644e873c988b18a42844c378e5e1bb261ac6650cce1a9c2d58c338f3e1fda618c1410bba1a94614c6291a49309e25a8b710b1e308e4cc8dee982b054434b805d0d51304e18289918a1e367216fc2df1322112a605c62b06d1301633386a70d4a1ccc3ee4c03901a363a600c3f71ba1281e20d8a068a37106c28d49b990de26e25c5c3eb1da903ee29080fa97072e2c5c14adb97162b6a58ecb8b16392cf65c58b3c95cf2e2c5734be3982a2f8a5ffcc1518252ff660a8c0a97f330545fc4bc1982a2f025d5cc1517552e8660a8ba095cb30545724bbf988a2efa5d4cc4517512c666228b189673311459c4b21988a2c825fbcc651bd12d9e6328b668833319420c4bf198ca389a5f7cc6518c52fb66328bf697cb31d45f24b6598ea2d92003cc75000d2fae63a8c7297bf31d462c4b9d98ea2e72569cc7515a52e966388bde973331c45d24435973210d205ecb99017901265cc8048804b2e640124b0997322c2255acc2315692aa66118aa89797308c5e54bd798462f5a583cc23160d2ace6288ab297cf31bc5f3472998de1ca25b4cc6f16d12d5e6378b56956f31bc55b4aa598de2a92544cc6f151121fe640887e97bb32045ee470199021c02264cc8109912af66408abc956332045584a9d99022a725bacc8716e92dce6438b7296bf321c5af4abf990e2afa556cc8715592a866438aa090ff30cc43f4be9986e21fa5f3cc3510fd21a6618886897cb30a44344bdf984e21a23cecc010f392f765ff879c96f3300c3ce4b77980a1e725bacbfd0f391ca65f8872896e72fb43944b6d97de1ca2380cbe70e012dae5f5870096d32fa438046e597ca1b925b3cbdf0dc92d965ee86e489932dd42644b6396f213225b0cb7709912d7e5b984c888bb2db422e4b5796d6117255fcb6908b910d65b38434957b2d7c21a4abb96ca10d255ccb6308692ade5b0843488332d5c20c40bd957e02f255acabd01792ace55d80bc95632ae405e4aad956e02f2024cab500912aa65598048954b2ac40244aa1955a0122012caa900492a7654e802495132a8401240079512001a0aec3fb0a3a367416c839b018610741b5886f0836382c5528edf1452197466e818104b604540048161062a0cf20adc15d001a056a6c7c6bf1b1d3bae1f58eea87bb04ac1ee49558a2e2552503c6eb140d146e375851a9b77124c6dd425d8836097273dc0671cf526e637589b89b57362c6d54d9f8dd6367a135c6eb04d5349e3758d26976f250c5db4d119a221b4a4dbc41b136d332639f8cc89e3302d478c4f3f87c63cfa786c7911e19357e27a8d5e9c2714ec7094b5389ea2d4a6ebc3e31bad3ab64c58eac9c9b1d647264ed5883e3b5207dcd8701f530f63e78c3c99ef1afc67b4ea182523a8269ac53f1a6935762168d5c802b07b400a4f978d6e38526f6c6c31a111fe61f287f89adb1da46b64cd18fb6334204bcd87012d0956365825492a70fbc4a94cab87ce32aa256c4ad1bd9293e1f38a4e97c3007c5f04d7794f635da72ac0371ca93e562ae8e629e1f1ff44058f0e9c8b053400740fd81fa39123eec7ef0fba1bb27c9c55d02a61a5a0a4c149001d3e4657986a49f1f18ac3524f8d8d4e1a8402b85e69f170bbc19449b9905a26e478a4f89977a188a7c3c5ab0dd93dce6e98f728d9b232436681f69f0b012c0aa800b01393c762728f1c9f070d045ad4f818d2e031c1b44f7f85860caa7bec1bf101209fa7bdcf230bf53de60e3827e9eef27c466f4b3598ea2cd27bac5130a0e10827b9c6a11ee320dc3764f6f999e18327b6c24b04fa3dae10e8afe9ed3062c1264f678ca6149e29385fa9ecb1cb42f34f6383ee07e40de81bb031a062c6704d7f8ca235fc3294f618b2617ea548c49511922a42576caed18de2c3a7afc62303962ef4570cc6515c13d761ec80c702ad2eee6388bba9eb713341b44f59951e3ae2737c8690baa39bc6144f5785e639b27aac2f305de39b25cfcd1b07b12d1e6228b9e967f3cbc5638ac51902321c59f8b471ea7151c2544acf97322b3c6764f518c4e1a8278cc12b0246))) (q (q (ReplayFast.packedGroup 6 0x7dc17786fd1d752ece4368bb28b6f16dc0074839907220fc376500fa01e422652f8d06a01f421c8448495211600b453c807f20d21d6452f85611a1237ec6c4894f129204b4441816d0cca29ac56487a1201e2b0c6d08cb9019a21040fb81b90515422e843802d00fe41a43ac80d302de2b246d083171cb217e42fd9089092a0cac1948f3b03f207dc16280430dfa11643929024a11329e48348296a10f297c7024f9392b23e4a842c86d10d625ba3e0c7c10f6e1b92841c345076d420638f907f8b5241f65a3894ca0f70c1c0a68696a0f3201c4008aa2a0ef23dc4e080a0a0eb2d64839cb1905a93ca608f80d706863ca40b55071800e2c7a837c8770b5141b62e08e8ca0d31d6452f9068a0d700e43325069805a34244ab8d89129e04a440688bf110601fc0b68ac51b8a389460f855f10a6183c3d98660a05318ac353402d805a40a414e5067839a0c0c832cb2115c5418e39285f8a0c340d4353505f81da3da2814c02d20520a6a826c2ef031e4092817c18f0f860932016c02d1a7e40bc826505d8fce415282ccca51bd941565118a290cc21c3c221899c8d9737b44a58a8a805b1b2c0169055206d411e09880a3841609f2016c02d014605f2083c7e7208d028e016905520b2034c0838109055e13c405186cb2056250c09c854b1a563484247857d1f662e3c5c68b9105e60bbc7388db7062e12a41dc83730655416e52d87e6a0b300b405186cb14b637f282bc7e91bf54156016904da09a05f2829ca550fcd41463158ef0a09f220c81fc881207d413653080a2a097062c03b81f8a0930d0c06d8386805b1b2c016902f206d40ce1058d42805b40cc814802d1f9a00ec08381090206028c40786cb0a9604e44a18a5f1a1234ac68f88db11e223cc52c9043208e1ecc56188530e2e309460f8aab162a2f5473383b904fa1a0c1a1820f2002188c03c8bbd0bf6166c5b35047944641167f68660a0871d6c156504189ee2ada81fca230cc228ac3d5903d899e281281dc48d207306340fc50379a12291468f502d8b8619f2016c6cb205a061c0518a5f14b237ec68487ed1176347c4798665005a16ea81ac6291a3d40ce05186cb14be40aa818c2a11a3d40b6365902d205e37ec68488bb1a3e254447986650e1216ec0afc0090016057a817ca5f014540b63658d090d3618e44418664a057342445d86388bef01142fb502994ce028a813c74d1d7140766f187c10f6e2532051c6cb0146404280cc2c50711405e1a2893b0771028e80e86cb014604246fd40a38146406414e42559a12253c4a488831102198451189f10c6d028e0519027020e1b2c6ea8255202d409e80e86cb1bf540962d481cd15ce2e8a811c53904fa09fc107820b041a253459c8351151e0ecc810c2ef1d713bc61ce8ef11cf9407e0a18e92a03b028c3658dd52032406e53687e6a0331b2c6ea8a790145405e3658cc4a02b04f43158c96a02702040fb832908b20bcc4d750119a1225245454cc59b12342212ac4f11a12248c4ab8cc5129e2524117813910e612442be8b8d172236dc18b8e5700f203e6162832a81471b2c6ea829b1a12248c4ab8d89129e25241178a8b1102220c05182551a5e3934330810701f218dc37586e90f561e9c51182ad10e6343424a878710c21f2480840a38d9634244a7888312922a2c1178d890146404c08440a38cca1e848078cb9001600340c380a30559404e15681070d960a6c6848949045e255c3d9894f10e6362454589231baa343424a875f02fa404609c880d10a636346128c1f16622aac4be8e67065607e42fd82c50586063c72b85a90a7e2d1c5ac500f8f4218da806c861201720b41cac8270dd90c3e68d8963061e01545cf87f9072a3ff2804c12b01a604445ed8ac5043a36dc712827d0772390c05c820f041a23b41a88623200f2f0459d50058a2e28aa801c5511335400654c8bc30c453ffe5fb85d117e13fc66b7809b0a2e0ba41cd430f9a36258c7fd8ff11cc60c3c7e7887104b20d8c7fec9690b1d3fee68d89630d2d3fe62d58ccf0dda20b44304ff780fa3ad27fac05500a611ca7f9cf75133235f4516404d809e01327f8ce630d2e0d5418589691fdf37bc2c74fed8ef2262c2dd4feb8fce1abc31386291f553fa62ec86d10e5618327f3c12f0686082c55a8fe5969e0eda7f1c92f125233f27f0ca2b1452163c4f78db9132e21c27efc1110a2e03fc0878a2b14523b1c4f989ef07360dac68d858f056e12727d1c5891f453f764f98a289fb7346c6cc8fd99eea163a7ebc2eb00620cf27eac7c30f721b927e9c6ad0b5a19827e8c88506793f3e004800d02253f3608180f9001d3f2e0a883070d2d260e5f18c5d16b6260c7e4c2c3031a122455c8fc7965a0caa7e2c97509523f0e5a28c549f83144c2838421133225a47b8895b12c235f44c5876f0a46288c7dfc9f10dd93dc628389690a2636e4516876f1ee13ef6461896114963eee4f78c8092c325844ad887085d70cf44428ee905d6144c515402583160b140124383870a0e0c06d84e519c13ee613e827f041608347dbc1bd19c13ed62898507143e11ac2104b9d973a2e9a7d4cfa9145227cc4b44fb387760ca47d8c31716953ebe0a0813d001d3eb635786670c4e31bc66788609f57348c430882b10621bb43bc8a231456133c4b84947928e2fdc6214f718a0e144c2108999096a) (ReplayFast.packedGroup 6 0x3a2b3c5670ada1082343c02d0d0e01f403f84b100c22e245608a6b0a2e3e945c5858f1da2003c2a8830708420b6419e4ac1805a1a1c03e807f171229ac258851702ba163c52f8db88d0f00b48078d750d0e04ac3ac8b89101a29ac6e48517005a297c42987b3021640145148ed11a3627c44f989ef0b1e08b41178881093a0adc7ef8ee081eb2b0407a4cafa0ca072a343cb89201e35d45358517052e3334069839f1cfa0b043438caf092a4134597832aa0d341c4181504d94d60a5c8078b891aea145c66680d3073e39f43438caf092a1574148875915e2369c0fc823f20991a1e1608297005a04b483484950d0d41ee1958317159141a628b815d05ba3c042c78cdd09ae28a451287ed1339333653582971712145c8078759005a33342ae82910b1e11d48128caea09b2e2428b858f201e1d644298a5f0ffa255c5b8889d0bd6235480288850cba39f2812c16f1592368418b8e59207607e4825832b0bf6063c43e85a905ae2c745d14ccd94d60a5c5c48517201e35d43ac802d021604b40b38ac7158a2b246e28cd91b6e368472c8c1f10a6202c40287ff0ac20a442c7903b08ea07e40fb904b031e2d9c3728b7d0bf2171433c8a991d76105c22b845909fe0ef405b824a995f157466a8c6312ee41ea5c4ca79005a409482682b7005a403c6ba904d204a039c6578b8900c201fc2588a6b025605ac52f8ac712ae346c7ed8e710b1e0cf45cf84dd05820cfc1c04b89825620343ac8167158a2b246e2821d1cb2307c52f8a6b10a6346c3d987b90f8633342c785f91eea17042e2844d1faa2e248464cafa09a00b48078d750256203481280e7195e1d6452f8ced158a2b246e28a6b043a389472c8c1f10a61ecc666906900fe019c03988b31fc23dd422690950b8219fc30786690b2217c284ac7c30f723f5475c8a992123082c13c5069a09a00b452f8759201e35d481280e714d620346768dc5183e214c3d98ccd1592292472c8ac5043a2b1c738812b20d14136016902501ce403c6ba8759209a0a5c03e909102de12545648da1062e39640fc81f720960cac1948a010bf617e40c782c7008e1164849c3030b522e84591509194d641342ae8a5f12ae22cc11789ef1a9a3a144208287137e366434b508386621a5a826c02d204a039c8078d750eb204b40b58ac91b420c5c72c829700fa420c24a85fb0bf207e419481f720963cec2e085c52099420e016900f1aea40943ac80e7025a05ac6e28c1f14d60a5c52f85611592396403e8a011b4240ec5628db7158e39c466c908310a61ecc3dc87c31f46163c7ba844d0bf241bc2e29092a1071ff440287ff210613747ba844d1099420e2c784751f46129c66e81f903ee1fb425e89f3031e344c7428be310e6248c5ad8cfd08b2420a847c37d064940762e085c520394096016900f1aea0a44095875914be409403f816d1592368418b8e5915ba0a8a812ca6b0fe6423a657ca79195d3f5e7178fd4995f00b46579091056e42440168caf00fa034c8078d750eb23f5c24a88471592368418b8e59209607e40fb832b065217e42fd818f008a16c4163845920493f5e84a855d201e29ac32e8a5f12ae3e8c7eb509780fa211c5648da1062e396456e5095805a32bc84882b7005a32bc03e80d302de2b246d08759212240ec6e28c1f1cb20c5c5638e71201e35d484a84950bf207e40fb8329209617042e2818f05de41bc75d87ff10a542560168caf00fa424453580d302de2b246d087592076403c6ba8e591b8a307c5638e7119b2197452f85611f46163c26e8f75205e11344268853212a00048375095805a01f4069816f1b8a307c3ac88530f722b246d0903b1cb22b1c738900f1aea424c837c7b90bf217ec2e08fd51b7a38bc5cd906f1e39424e0c581f30b623aea426d02f109a20143ff905f04962f8c3728b5b042217e42e28a98a12300b4657807d01a605bc5648e59062e3684807865d0eb22b7452f8a6b211f14647d1908991663f8256ec4950bf607e41958f3b0dfa00841618adc995f034c8078d750eb200b4657908900fe0a8c0b78297158a2b246e2880d0256087418b8e59183e297c2fc85fb10a617042e286f70f723f546de8b891736423423f832b1e760b142d4508d9d7209e413f820d0a994226657900f0cba034c6ba8759005a12c414b880d05464224845cc251be62f6a844c85314be1f244ab8d1b1faf3f6c7eb8af30d2d32be807865d01a635d43ac802d025a32bc03f8169158e2b145648dc51ce2087472c8a49183e0a5c4068a6b14be214c8348ccd893a16247ee4cafa01e35d4016812d0cba034c3ac84b1211201840338073052e20346768a5f158a37146db8e25183e214c5358fd705460bb47e78caf0b1e3dd42378ccd1246327c5254ccd8d0a0edc2e08343199932be2ad8caea11312c48078d75005a04b432e80d30eb205a45638ac515923714738821d1cb2292460f8297101a29ac429906985461f0c3dc880d0eb228042fc85fb0b8217147ea894d15ce41a42c784dd1eea113475c827904162a64011859d210f0e041a28c2ca0d314ac2c0827f1456072c4bf845308b62722807ca79201e41a452f8a6b1a12145c4a788851cf941a68078a79005a421c83480d318c600ec844807f0eb2042c0b78ac91b8a297c6d083171cb2307c68482970bf217ec4298d89092a17043ff832903f2)) (q (ReplayFast.packedGroup 6 0x26cc64c86871baa35d479c89571a5622ec68f8d6f061e0e7c1ce843f1a920ba47688e630012002c0ab8286861f318c539830e9e7300b44d98c990d0e37546ba83dd0216426c69588bb1a3e01fc8108a73056637bc287816d0ab626646e28a4b16e2307c4fd87fd10a61cfc3ad89dd1e720a5a810c6871366326484d8d1f11b600b4695810b1baa35d41ee8a731e1f01fc0b68ac51b8a08746db8c1f1e1e214c3ad87410e9a12d414b909f0b1e0a8c1cf852b067e09fc13e8a8f0766083c8104f0f901a3c3c2b089d30b1d427e631803b022201fc0b68dc5183e2b2418b8ac5043a12d414b858f101a14ac429827f04fa40243a0874d0416083c4a08c751d720bbc192509b99321a1c4bb8dd4a09b12cc2c74c9994ce32627f8c1ab0609326664c89b30d0e34ac52c85171176347c4a88d6f1a120e7c087865d1fe13cae1cf8cd58b1e0d544b44c9994ce1a1c0168c9900fe34aa64cc6871bee250c405802d025a26cc52c8517021605b46e28c1f10a61d6c14b854b201222e419f839e93671a1c016904d00fe326466a86b1136637544ab8d1f21323cac4f790b1025605b46e28c1f211a288c3d986551586214c47e8dab0eb60d8c252508d931e272c6a48d4c9367299c4d94f838fe6426a795c7fd101a15bc768c8af1a3e255c5b88e85133223e476d8f2b1cc5335653989b399324134343802d1bee1f047688d1b1a3e353466a89b29da341340168687193201fc6fb87c11da2039c0b78dc5183e2b2472c8317158a389410e8ac719b2202c7c184b5052e04ac68f88db211a1d043a690ad21422c7c84f8b6717c62ef485386850cfe28c4859c0a30c4542b6095880b00fe039c0b78ac9062e2b1471287b91faa2d9c5f18a9b177a429c33f8623000600147cc50a78b86171467e82c7213b0cac19284510605423668f88db1016214c2fc81d90f861ee42e185c10b8a3e645f1859d19f93e0e3438df7101641340168c9900fe1f0476880e702de371460f8ac91cb20c5c3ad88530f861ee468f81d90bf2236c2e185c10b8a3f545f18a9b19fa0b1c79d832508fa0c0a768c5190fe628ac5148d1f13b227dc2c785571bcd1f0603f8a591a3e236c3e080e70f9213f40b78ac71b8a33647388c1f049a092c76888530eb61d043a682970cd6082c1068b671b7a2cdc568835317c20e02768c957115e347c68d87fd101a3c3c742899911f23b6c18980551f291f0603f8d1f11b60a8c3ad8291101a04ac0b68ac51592371410e8da1062e396460f85f91c22076442985c30b82171437b87c10f6e2a6c5f1830319fa0b1c1924c99805a413403f908d1da204b40b68ac7158a2b246e28cd91c4a368418b8e59183e326407384f1214e3e0c3ad848f205e214c84e81f69f07429c8468c9909e200b4073904d00fe3b44096816d1b8a307c5648e59158a36dc10e8ac71ce233643438a671baa29cc85687410e9a21441258d1f213227bc8588539041e387c13f848308ee3e0a858c83b10822b0c857c6ed0ef2288a856c8530bf21f0c3dc85c30b82253468f81d911b630b416388770711429e846868714ce375453987fd2133347c4bb909913de337c6c58ac2993300b4846904d00fe3b44096816d1b8a307c5648e59062e36845628e250d0e299c6ea8a730fe632643ad848f03f207dc85388530df642ac26e909d9c3e14e484e50ab945242a64f78d1ea13b00b403f812d0bf21704299909d0f1a1a0c1d88328a14f1a1c8468a7314ce37543f987fd213142767398eba993301fc096816d1b8a307c5648e59158a38946db821d1a3e25dc84c89ef0ffa28a451184dd1aa2272c2268a4b0a5615b470f827f04fa120c2d8909d0e9a3e0c3cc821b193219fa852cadf03953e0e75c8be31f062a3a84ec5b103b217e442986f70b8a1e3c75c509b9aa228aa84ccd1f12ee27bc66f89cb14454236016904d00fe1a1c6fb812d211a4264073816f158e2b145648dc519b208746d08e59183e426c53f8c8b191a42843ad909d101a20143ff856116ce40bc0c784dd03f2428e23a858ea14312d414b880d213a1d043a6885116ca427e107827d049614ac26e858ea13b214c2fc87c30f7217045b2509ba09a00b43438df7211a426403f80e702de371460f8ac91cb236845638cd9025a1f2427e824d0496426c3ad902f031a214c40688050ffe21345b3841708fa2bdc0fb85f90446115c33c83431c7d426e826802d0d0e37dc846909900fe039c0b78ac719b213f43e4824b049a371460f8ac51c4a39c40968297101a19ac10588530e821d344a68dbd177e2b445f0838107120d1448c8623185a170c33f5099825a01fc151829102da1d6c4068ac51592371410e8da11cb2307c70888530f6617e484c85191f514266096807f02da2b1c7388a0d14223ca42e1901d01c612a2846c02d0d0e37dc096904d00fe202c4a1908d01ce05bc5538e9b158a2b246e285c10b8a08746db8da1183e2edc2a390990eb6214c7ea8e2f2073122481c5099805a0a5c45c854b1dee0d0c1a2827f041e3d7a846c943101604b4151829102da1d6c45c8ac51b8a0d0c1a08345043a389460f8ef70d06214c3c786230442419657e8bc2a09b1a1c695500f8356051c7314fdf8b8a2a827d2c5c30d013b463438df79aea40aa6e4cdf70c4533564cc8f748d0f29e43434ccd835633525c4c2d919f20e72560cecd1da2) (ReplayFast.packedGroup 6 0x7642fc86290b2216fc6e990dca1c313f43e4866b205e092c1268853041a082c0c688091ec62f8c23e8b5aa10b42148285035a06a198280ec02d080a414403f83ff01a643840968169158e2b146e28cd91ce236dc7128c1f052e438c15147b780fe04b40b48ac51c4a2b1c7388a0d0f6e28441c48f29120e0b1480e90010cfd438e40684fd0f9219ac483824d10a61d043a686e5129a2b6c5df8be11b1e0e2448c8c2ca1c300b482883ff1aea25e48428a6b1a3e18a486d90df9f9e0a8a86ec7dd0cc1436e64b90d1817e0552842c02d12f235d45358a591a3e158442186290d4e1a845b8814f0e7234f282cc8410dd941465358d3ea013189c7e94f918b0a0a2a6c7c94105e61a0c1db80bb0c452a467978d8f158e2b2466c8da10496082c5484f098c0a3e42410c8210dd9056605f81589d8b2c841814dfd9cb217d204ec027013937ee23783129b9b01cc54e4107820e2d6a5d9c93f19f921fe163887e92df3b144384907868a241c1c3494b858a0c92187c91904ab0b1c1c44107868633aa016c30f0d8e3424016895712a641645228d1f14aa2eca016c30f0d8e0954684889b129600b46fd87e1020e25bc84288f511e60e741cf8665007210fc2dd8dfc820f00b412a830f0d8e34244a7894911062214332839d019e3bc2016c30f0d8e34246e6802d1a7e375452d8106805b0c3c3638dcd1a1200b4784822f14b62522016c02d061e1b1c6e6894b025a342424890090a722984808894f00fe220470f8a6d09ba40963f38a2aa0133734248802d061e1b1c12a811101a64024808807f05321d7c812500994c237364a58255061e1b1c6848923005a37348288dd50a9620748045051861e1b1c68490511c0a2954784505184aa044401680d312960c3c3638d0920a2404403f82b10ebe12548125051913625bc84290d09b9b0c3c14f494b84aa0c3c3638d09129618e4441888520a237340885051a0a219926e6c30f0d8e34246c4902b14c20954631803b01a60c3c3638d090c7221cc7cb802d014e01fc6c4902b05621d7c24a829f1b9a05945628ac9043a368418b81f920762324825832b031e0b5c58e86e50a9620547dc50d99bd60bd430550d7918e091286ac62d1515415e3ca824aa09f01ec6984e19800e0d2c5aa4dfd85d234c2638c5d91c322a2a410c6e90b661b2e33085ff0d63031431b455f9ce22d2212ac30f0d8e1ac4683830f0d621b1c6ea802d04aa1b2c6849057124636244a7812d10e622fc0b5807f09222b1c5628ac91b6e389418b832b06520b1416182f105de0bcc72b85390a5a0e9c84c8b551c5e303c434861f0abe1a0455887950b822082358c6b1197a09520e0ca99038238ba56ec36511f6003c827866693673f3c08980bf192d1ac6365830f0d8e1ac43f38dfd1a12226c56e81068d63296c12ac6cb061e1b1c35889b30fce37f4684889b020e3c245d988d504aa220c6384f098d8e08bc45f8f08820f1f9c3638d1f11e223cc083904f806619825d9c30f0d8e342444d87e715bb23545d9904e93670c3c36389b31c0a0c3c36389b31baa1b2c01686b100fe0a7c095816d1a12415c5638ac51592253c66c8e251b42220c56e90710cc2218430787fd0abd41c603f87b30fd213f4125820b05622a443af849520952b764d9830f0d8e00b46ea829f1a12253c44188730d9601fc358812b02da2b2472c83171b422b147128db712ae248c39f885b0562198424a8add2096183c0fb8e5704e6157a4d9c9b314aa34aa82ec12d103a152c341868507762d7413e87990172170c2e284590c460c0454d8bc29bef2e842d449b3861e1b1c4d98d0912a2295445d49b3805a1b2c03f86b1061e04b44a1816d158a2b2410e8db71c4a0c5c72c8bb70a8e0a7c40e854b16ba1a0c342827d1c7e16c42e2879901720d143119099177a0cac57084190912072a358c30f0d8e342431c88731b12248c1588df71bfe125401686b120ae1b2c3af807d053e0aac094854b02ca26cc5628da11b6e412c72b4f0991e223cc82e4ddf97e2377c20c4c71818a198234cd0710601196634c865918e137b64158f088d970c3c3638ded2022416436590851a7e2a2c868c8f111e6295482e50c380f60ac282bc30f0d8e00b406980e720ad0c3e18786c32186404206bc0d721a201940388a9881af035c090816aa1a702a454c50d182de05b406b80e3024e2a6274ac1531d293dce54586290d8616ac2fe8f729047208c867cb67182143360908de2a19700341b280bf1d92398c864c4670625431e731805507b1431619482ed0d2d430e18790c194be34fa85fc799200142f619590bb9662309285cc3810686378a85bcb590b9a30b285ac2f306860eda856c5d90bfa2b0c33050a196a20c9284fc32b06520b1c5a8509b9bd62b440d15099858a0b0c6705021823604a441c86a89e732d9c0cc8bf09e1f0eec64ccb4d162126ce5a58ac91cae038c0b24687a05e417c671430f8d0e26cc64c8dd5061e3c3c4ab8d1f1ade27bc84688fd0caa288a787c30f005a26cc64c86871baa35d41ee810b1a56347c84c807f11b627bc3fe90b102da2b146e2821d1b6e307c429875b0e821d34787851720461482787c02d1366042c3438c99061e375484c8d1f13de42c43fe8d7507ba34ac03f816d1b8a307c429874d0e821d6c5628db7043a236c4bb90ab1e1e408c3f9430f805a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c78490fd0fce44247f5866100663fb4515825913660e5a884ca612211442e1498c6d02a63f3c43086a91ecb227c7b2510980be1b1c01690fd0fce3c2406983ff080a0fcc155829f0b160ac486d807f092a04a4514875f0c1e18a43138165140a2b2425e8da11ec60d0c54b50fd9e1200b402f86c714aa347c3148a5b21b725e41f9829f21fa436a784c02d12f2017c3638a8b0cb218a47844b3f8a5615f2509ce3f07760d047aa4919805a05fc02f80d31232296c1ff491994b610141f982ab0562284c09684fd10c6246459f4ab98c4e348a509c40505560a7c158807f09fa152c0948165158e2b146e28cd91ce236dc4838e530a8e0eec72b82f3058a062c82f8b3f10d2284c71784891571441e1059000a20b1ac433051038e7e2182880c12d05620a7c8618495103a152c0b28ac5159208746db831716ba09f41dc8bb70a8e06ec05b90ffa1320caa87ec3ff1f9e0aaa87dc2c309160caa87cc12521ef047c6f1405f805a017c0bf50f59a3e27bc01689791d0a337c6c589cb21e72b0c65644cd93de18a47c38ac3099943c64ec8a2290432b0c41050ef8fb627c451150ed88360db2875ca730811438653c8408a1bf083471750ad9a3e42164f7908d144538b65158a291fda27fe47b866080bf00b402f8e2d13fe255c8428d1f13de4234511865b158623f46c583c11a99421602f802d14e60fca837d0e91d0938b602f802d14f20fca4ffc05f005a20fe53383f28f6f148c37647a99b162664376851108410f6e4ff87a9084226645b8405f80be0f6c71944cd9446262c4c78a2906da38e426689b111fa21c21edc05f005a102c1c7839714f229cc533897907b6347a1efc60f0cc10f6e4f78a290cb623f21b3c9f11451056e13f81bb1f7102962058d3080bf034c01683ff080a1edc1ed883f025a3cbc562821d1b6e38941b3875b014a0f7c3f980fd0a32425c51490a9025a250c40586850b7e0a440ad854b16ba017c1dd43df87b60d9c3ad80d3005a10141ff883f025a3cbc6e28c1f1592396418b8da1158a38946db821d158e39c403d87b7207238b475e83df0ac225e468f89ef21623a121efc07b207204b44068e1110a629fc3e187b919160f7c29f8b54a06b28a451589f313e2263c3bc84210dda266480ec84116e13af63ad9039092a17ec2fc81f920960ca479d85c1031e16a4177906f1736214c3ff8dbc9c5b04b44a1880b176e151c34288531c5e17047ea43678f6e0d9c3f9851914524304874436781a60f6c016840507fe20fc0968f2f159229246d0807b0f6e3f3c8608979151622c445e8d3f13de0c4424a875d06ce288c51481f712fe3dd42c389c90afe06e475e4dcb83ee07cc214818b1c5e2d6c37285cf19d520fe016840507b601ec3db83ff01a635d441f8dcb0eb6211c5648e590bf6164471687f3212e40d2716c02d07fe10146e5807b1aea36240698847159239642fc85fb062e36847e78e2d21b618a43158d1f0226125400881f903ee23241948f3b031e06ec1798b9d8b522e742eb4e2d9aea36242fc85bf005a10142b0884316e238b4350889d0cb6235444090ea9b9735d46c48dcb15163dcc7e786290fe6198241fc3db005a101406990c1108e2b2472c90e10eb635d403d87b714be437c561883f1c59372e6ba802d12f22a2c6e58629215a43443524dcb9aea00b44bc8a8b1b9618a484243db8f6e00b420283ff07b640748769087054604b4069807f02d2371460f8ac5043a2b1c7388ac9156e0a5a843c02d210e42ac2bf8f75133243bc8548a22a1df286c4c5894f1495421e25a802d15861dbc6c589dd12f226f45954ab7901a396418b87590bf617e450088530b8217143d987c30f723f548438a2b12fe2adc75c909588fe3e2a55bc27f04f21514262820b046a08ec717909909162ada843c7b90f86253426e8f75089a12a484a8877058a421a876c2a3025a034c03f8169158a38946db821d1ebf3d7c14b50e993de2a2a80ec2a307b604b43db802d080a0ffc069816b158a08746db8e25052e3d7c4bc8a8b117a34fc4f783670b1628a21b3c7ed0cb623f40618367083a141c4ce8a249ebf203409689430a963bdc72185470d0a2d741dc820f04161c9402283451ebd0f6e15187b71aea407414b90e11b1200b41ff80d319da371460f8ac91cb22b1410e8ac71ce204a4202807f1f9e436c32d86290c4e18ac68f815507b6044c3ac8011005e17ec2fc85bf0d521ff441e88530dda1f0c3dc90e90b0e3f7424e50e9a1d243ae2c58a2aa1d3220438388d5040e22340dc81db04f21134105823b095221dc873c5a9173643966de85c90c1543866ba87b714be43843f9810d0a3228ac7f69034a1c300b41ff8a5f1aea3f3c4bc8d1f0c52436a86fcd1f03b218a47184e2d9aea00b44bc8d1f1c5a17e286ec5bf0d4140766ba802d07fe40746e58a8b0c5242b484286a5017e437c0aa5085907e20e45618c86a03b25e40164dcb9aea2a2c31490ad0d411ede016840507fe034c828807f203a1d6c4238ac71592371466c8da1183e42146e5880d21c2214c07e803b0f6d372e52c85610522034c4238dc5183e2b2472c8da1158e33643ad807f09fa3f3c3e4824b02b209344298209031a1ff4426828b08fa372a842d01d005a10141ff80d320a2211c6e28c1f159239646d08ac719b21d6c03f8d75210a438484b8a591a3e) (q (ReplayFast.packedGroup 6 0x425e26e8a2aa0a326c4438503d9e7616a2818c7ff0f72214a810c53305de0eea809c3cb0d4d3e762b38b709ee719fc426c5910c1e19a20e0c12d00fe05b46e28c1f159239646d08ac51b6e2b1c66c875b0f9213f4073905f2072214c817884d100a1ffc20b847d05de1b940fb81c108ae0d0c1d94f5f85863d46214832a9ddf1dbc6c58d7c9d471ccc39c8cde9cf31e9c73c46c39dea1b0a73cc7ab19bd1b0e361883f00be00b48288f9d12f22a2c4f78cd10dda16146fece850e6a292a4ffcd8900be3dcc6f28a8a907f00b44ff883e9aeb35d402f9030950704dc17883ba93ff00b45418a67005a1014860807f13fe04b44a1880b00be05b45628e250d06183c6fe897b0ccd37f64ff812d101600b420290c100fe05b45628e251b8a307c6db821d07fe29643d987f310a61d6c7af4c97831a062c7178b5b0dca18746754c3589be2d6a603ce251ddd0896112842093ff27fc52c84439aea017c2ff86670542189c59f88870e1e110c4ce8d1e88872cfc20e8443140a28a259fca23207a28aa56ec067024a05b24ffc02d13fe2a0e53384088127021c04949ff9aea017c0168a590fda297c69f89791a56347c45d807f1bca18a42dd85910012002c64b8155023620e40b686a1159216fc6fe49e1839a3aec56f8193000d25be5e08cfc87bb0f7437685b50b6639e4007491993c216de1078bdc8a2318ac33285ad0e121f743768c33186a1e8c35080c70bb625ba269c14b1f1d0f762ef85e10b6e21c2088c12d20410436195832901fb0bc484c405f80be043407e8d1f02221f9c87a89ef105a209c857438f8ef21bb2088c02d01a624640bf80fd1a5601fc02f86c712f204345418d1f180e05bc6e28b9315923964562821d158e33642888d87071e044463183dd09ea00ec26989ff0a720ad4335857d0efe11dc43087fd105a209c13f86ed0b621bbc75c49ff853220d42478b3f21b5134e425865b1e1223f429584d30afa11d42478a070ae20a62288c02d01a624640bf80fd1a5601fc02f86c712f204345418d1f180e05bc6e28b9315920c5c5628e2511b622bc20584f31d463d440958511054a123c19583290afa0b1c161852b08aa14bc86d8b590ffa30b42e188930d0914467a88fcf15ba0ad43bf8861105a209c376851113fe404c52589dd13fa1292809c99914760c4c47e83e1018a055a4ffc9cb0e1e27fc52545119a92291c28884af13b93d4641a856f21b53a8e01680d3123205fc07e8d2b00fe017c4bc810d150605bc6e28b93159239645638cd90f661fa44258f09049a092c38b852b0ade3524106820f0afa108c23b8b5b17c634f637e86f503b1301e41886290d4e1a8402b8d3d18c6362c205839787962dc207ec02d15062464086897900be1b1c07e83fb045e22cc45f8a6d0fce27bc5148a2304b2110c4ce836d0dce107c4df8e3881fb05fc0698a6d0fce03f43b58397021e28a451589ef13e222043588ed70cc11dae3b582a50ebe425a3b5c49100fe05bc564831706560b0c16283291b8a2e4c5638cd90fce13c42be852b08aa35543b582b50a5e1dd46f5886115a2301c41686ed0dde068c12682450f1e1f423b5cd550fce20d4557886116e227bc44e872f1042235207ec7e702fe20c443080fd072e04446318a29145627bc4f8888110e21dd444f82b51d4503f63f3883110c205fc205910b0ed603f412c8151145228ac7a489ef1102227c438476b9f9e0ad43b587751a7a3d42541c919021a00b44bc805f0d8e034c1ff840508120fcc03f8a831a3e236c155829f0b160ac42c281291e5e2b1c5628ac919b239c46db8e251cb23c2480990db0ffa20b441386ed0dde4424187910f8ef228aa187c4fd0cd625345df8d8f061e26ca884c5c10e9217e2880c20d0a7e09f286dcb7113a22182809c05f0d8e2a0c68f802d0812246431490da9e13212c42a8e2d9b162dc2541c919005a1014204807f07e60ffc086805f01a60aac14f858b056204a43af84951e5e2b1c5648cd91ce2368418b8a4903f223241958329031e0b1c17989b30fce28ac4bf89c91506404c5f78c8c936713f4483866b1d192466086802d12f2017c69f8a8b116222f4698891902fe26cc3f389ef1452288c12c83970886102c6a4899d06da292c373841f137d26ce48c8a6d1a7d246602f8a8b11b63c246988d3f01a600b41ff840907e60a7c861812d02ca2b14564821d1b6e0c5c15582b1092a0cac19482c7058a0b0c17882ef05e621a484f88c71c5e0d0c69a853f152e19cc13e410d805a05fc016897900be1b1c4d991011a56347c69f891922121f9c086910f072e043c716510f8816443a086c10d04b238b2887c07f01a605bc6e28b93159239645628e25043a236c7e784f115ba443c14c812b103a14f45cb827d0afa16c4106820b041e120c23b8b5b15ca2f046c1c1cb0c46360a887c07f02de37145c98ac9062e123c19583290afa28cc16382c305da14ac29b853114622d641f08c2d023644362e18aa6a213296c48cc9b3220234fc695807f005a017c36380d307e6250c0968169158a389414f858b1232207472187e70c1e28ac33080331fd944064d9802d00be034c8808a6107fe10141f982ab053e0ac403f8943025a294440e854b0ebe125474d8e3f159202ec1a08da11ec544065308d311366017c069802d07fe0fcc87ec943220126ce016897900be) (ReplayFast.packedGroup 6 0x1f843f3802d05321dac6c48d8b1e123c54266862920251dae088905b05611b0e41589190fc2133600d81110d8e017c01689791a3e22ec3148de5072f16ec35380090016055200dc1110d8e017c016801b081210041fa840709220e5c2668e4d055e02042ff8591053a330429c84f1106615f21cbc01b02223304016801b0812044436384cd080213c4203849107ea017c33385ff0c1e0a7429c857d171a38941cb84cd0d8600b400d83f50272250c40e8682899b00b400d8a910811110e06d820b0495006e088801b0886133461b82a500fa164414982a5025627fa266c01b0886044436384cd180a017c016876b07de0fec09684f101ce05ac5638ac51592371466c821d1b4239645c985ff0b22360c29c82b50afa271c243847b1cf617ec2f880730b82231c13e824b048a204c37d8e2a9b0704b414c849300fa1d7c70f85f31cf640ec0fb85330a5a1704754476b8036110c08886c7099a301402f802d00fe1dac6c385ff025a199c2c8816d0c1e2b14564821d1b6e389472c85fb0e7e1d7c3a3875310c20a643fe8e431276408a3b5c02d099a006c08886c70886298420580e712ae29b43b54cd18602088457d8b22986f04443638c050aeb017c2ff4443899a3014530805f02221b1c2ff8667072f43547fc401b980a006c08886c700be15d200dcc0500362564361802d099a0444363805f0cce17fc150862b0c4e220c1ee88d5113a29b42218831072e3a6200dc4cd0922301408886c700be00b420585ff0cce18ac61b853919a2006c2be8a6d09ba325451488810e1e267422380f59dbe0e8200dc05f02223eb403f81290d8e199c31385ff054218ac1ee8b8d17222e4c10e8db7062e3714194832b02ca0bc400d80f5015e02b41dc827d12461ff435488611106055438280090b75334661b81110d8e017c60284cd0cce189c66884431062218415a877499a329b42664c71913a23523eec7dd129930de08886c7180a017c2668667053231b431385ff054218ac1ee8fad10c21c143c3872f14da110c6c48e99050a2dc2602c4cd1523044480d49198222212c415891892f71cec1454149829e052248cc1110d8e00b44bc8c70907f07345728b1a899b0444363805f005a10141f984cd107e0ac403d8919025a17fc2c8897b13ff1d7c73f497b82221b1c02f85ff0cce00b47fc85ad0b0a209c3d5894f1d09246608886c700be00b46c4883110c2161433385ff16e2189c3828c36907f04441558111005a0fcc41f840507fe039c87e483f899a295422147dd8f7a205448c46c38222017c7d644cd805a0fcc202811107fe1ecc3f387e9099a04b407384fd053e430c54882b0899b0444266802d07fe1fa407387e707e6101415889ff053e04a47978ac7159233646d09070899b414c088c05f005a1b0c4bd8111099a34ac68f88db0fba20fc20083f5180a35d42ff85911a9e1d6c040848f0bf62ee472c8b3112fa307475e8329065607dc0fc8ae509320bc417782c50586069436f86fb19fe073241fc7dd099a347c6958111005a25ec41f805f180a199c47b8cd1144628a4846840b0a41334653987dc980b1f740888a730fe51fbe2b7901c8fbb13346958111005a25ec4bc86c3107e017c20483f300fe1fbc09687dd0bfe16440b68ac91cb230142fd47dd8fba362c55b880d0f6605b46e28c1f10a630163ad82a2956f158480e47ef805a0fcc20484cd1176347c088897b12f21b0c41f805f1aea18a46f287dd0fde30146c58dd3107a16ec02b8b71001605542b044cd94f20444016897b0d8620fc02f8a6b0fe614642ff8a291456220c4f989f10e1e27042dd825f00163b02088c02d12f625e4361883f00be0444204840107ea101c2788ab71a3e236c84390f513de334426687fd216204e429c88450e2e362c6c18e390f66214c3a68d7b0afa2e345c8821d062e09f4107820b17c61b9475e807900da2a626bdc53909e211dc2418d7b041e09f47b68b0d0032438666c82489af72f8c63d8b5b13ce0d041068d7b220138e65148a231c72263c1b64d838a7204e46128c1f1b862c545ea857d04fe440413e84770906123c5ac8b55041e082c5df8adf1b05421e016811121d53af6194832b05e60b1c67e4ab7805a044487041c18dfe10cc7154111907e04440e08ab721ea347c4f782bb21612e763a69022956f29e408841c194e60446361802d12f620fc02f83ff080a0fcc073807f02de2b1c5648dc51ce2368418b8e59183e0704088875b0bf617e42c885ff0f662b0c42987170ffa43d475e84950652412c79d81f905e20bcc37e8b9c82230704361802d080a01fc1ff80e702de371460f8ac91cb20c5c562821d158e39c466c83f312f625e441f805f210e1d642fd85f90b2216fc2ff86650f662b0c3f6829710a61c5c0888ab70ffa200c354862b02aa00ec61984e509ee42545ad90e322172f8c37e8246a1c7231c5ad859b17c530ce125824d04163d7c37e80211c910706361802d080a01fc1ff80e702de2b2472c83f314d6347c87181c1186635d2871c6c3005a101403f83ff01ce05bc5638cd914d6371460f8ac51c4a36dc73883f32216438c6ba510b805a0ffc361840500fe29ac073816f15922b1c66c8d1f1b8a307c72c8ac51c4a36dc73883f31866438e09690e3052d30ce016897b12f21b0c02f8de50c52164438485f518664372857c18b1bc5))) (q (q (ReplayFast.packedGroup 6 0x1d6c0738cf11b8a307c531807f159239642fc85fb158e33646f289151206243c70b87b3137a2b0c38b8d8b10821fbc4ee83cd12ce1cc481885c31f2233f4104910a9c2f27bc81a8a2b1472275c6be4de58aba0a041f58c411b06374e46989631362292a6cdc9cb211a275c6be8a4a9b07298c14f4d759616314c4ba4a919a4a0a7c5488c9b94c627ba548cd2514c64234512497b8e6a25ea1e9c83b20b10a062ae829f0502278c7fe8c9b050e2a4426b83d314c63a1264dc55d13c63ff48268297004e0a6c14880e7053e211c56483170b1e11d403d90c501ce211c564831700f6326c1eb82ed0651326e26b8a6312c631064c58a2486c3107c20e800d028e0d848078eb107ad301e4bd89be956b125455a4a8799e2142248cc70b13390a062ae8a870502157426a83d70b1e0a6c013833108ea0bb414880e712320a5a55ac07b0eba05bc1e8c1f71b422b22013c29b156a0f941e8855d004e301c1eb4c3785820e6a603c2ed0a2e0a5c2c7807b08ea0e7c069816f15920e6c5f6c31705820c824dbc495123301ec48c832887a30d541f2855d0a2e2a1a013cab507ca145c2ae802706aa3b92112c22b0515009e01383e50a2e15741eb8f951b320c24183800f072621c44788dd704490e4e16e839a804f0f9428b82db0736157416d8c07004e0e4c6cc8bed005e145c1aa8d6f07a210844388997136d0e4e1f2839307ad301e1f285171cf93016402885297db0c241f2833d11363cfa55ac3e50a2e157454385170aba0d5414f82811523136c53189f2950f278c7fe4a0780f605b24f1ca75053d26de7f88cdd150d24665978b0b02dd20ce0de81bb1d2d20a63d086348ed72b740758f1709be05ac03990f716b11b1e03f85fa8d8700c408a4575828e3912266c071058a41ec0b441118c4a194202fcbe31d7900b638187848053209c430401b805a00a4200840902221b1c00d84cd198213c41fa829d0a72101c157848f0afa2e4418b8b9500be199c3b5860f02721b0c0408d1f06560ca446d82c505860bc4177909f118e0d0c06d8ab4899b044400d8029053a00b41fa84090fce212c2668d8b105a25e468f8f0919be27f42b8845f140d1336088802d0052416c2044029805a00a41f786c300fe0444363801b099a15d44198829025605b45648e59062e2b147128d8707e6017c33385ff0c1e164468f81d90bea236c316873f0b82170c43087fd105a390c37689450dde31046218be517da0b1c3b1830f891e0caa014c829061e14e441986c302560444363801b099a017c0168667005201f40b68ac9062e34ac68f840b091e23ec70f832b09ba1c4616083a080530444363805f099a17fc3338829061e14e441986c30256006c2ba802d0efe0a9443087fd105a209c376870f0e2234ac68f840b00fe23dc014816d16a62b1470f821d08ea09fc0dc8206861f20cc361882902560444363801b099a15d402f802d07fe101415882ab0b16161403f86670bfe039c7108591158e2b145648cd91ce236dc7128e5912f2347c0ec910921b6236c47b87550ffa0c3c51448298036044436384cd0aea20d44308d2300be199c3168d1e8aeb1334088801b0d8e017c0168833123215d41f78d87105204ac29e89b7091e01ec70f84dd09e6199c51488f71a3d26de48c88290a7a20cc40e812b005a15d46c383ef02221b1c266805f054a13c407386c300fe05bc70f8ac508ee120c10e8e250cce2e5c13e860f041a326c33f4829805a15d46c383ef02221b1c48c8833099a017c149829909e2039c247807b02de2b145648dc51c4a0c5c5c986670afa183c29b8531146228cc3418121024e43fa2bac1110d8e20cc266805f025a250c2ba881d10521b0c03e816d180e2b12414c8330aea20744a1812d02221b1c266805f005a0a94333860f0d861a0c5ec8df31c4205ac03f80e707f515d64198943025a0444363801b099a017c14c8575158a2b247128e590cce17fc3078591105201f434187fd10c21cfc0ec457582221b1c00d84cd053215d471488298ef616ac41488608aeb044436384cd0ae9246641984cd02221b1c02f802d07fe10141f9812d1286199c30782ab053e0ac4073881d00f63a6a3b9c86115721a9a1cbc8610ee6348c31383970cc520ce266876b803635d2266c11100361b1c02f802d0f661f9c3f4884b0fc21f54266876b07e60fbc6c384f501ce20cc6c5882d12ae1fbc69f8b7119be3c54095807f117614ac6a488f702ca387c2118665158e2b2423b85910b76336472c85f50022092c2e288c690670444016876b0fce296c1f9476b8222006c016876b1066161448c4833803634ac08887e70fd213d441986c300fa133400d876b025a00b42478e1f0a5624664bc8f089067044400d876b099a04b43f487e705320ac427a85390d8620cc23a84b700fe387a419c11100360ac414c884b105a362c3b487d50fce00b44db8d9b12f2107470b476b899a04b408887e90fce1ecc016876b10660ad440e83ff080a01ec27e80e70a9605945808b0b0682278a419c11118091b0e00d8d3e899b006c088884b0faa1f843f386c7123220ac41986c31b12362c7848f15099a18a41428e92906720cc00d811110961b1c41587e9005a0fcc4ac82b502a64182361c1110fce2a4408886c3109530163f38a9194b60a7a4ffc0e11ed120ce00d811110961b1c41589190faa) (ReplayFast.packedGroup 6 0x4424505505999b21d6c2c9818f205e28543804a0b922e24146168e8f129a083c5ba8a0b0cd5311e3e382a691cb34fc695808108120a9c8438d3f101a1d6c00d87c710a6307c66b8d2b1cce2f546128b1512fa306460d903920b2163c23a8969209607dc0fc84bd037a06fc0c78c971c5e2d647b188c7188e1b94829813101ba2f742fc8683155a23942e18a350756251282cd0871a7e20343ad801b054e1f1c4298c1f19ae399c60d8cd909ba347c0ec85f92212236c2cb85950ad2170c1258cfd01ba33aa736c5c1037e2dca66bce6704c701ac73940259a56102469f875b210e203400d87c710a6307c61280f304c6020466b85970049098e843880d1a7e1f1c13182ad0eb6214c60d8c1f1a2e399c7364263a10e203469f87c720b2421c69f82ad184a2c544be8c1b19b220343e380f301021d6c81c904b03ee3ee482981bd04c62d6482dc4e5049539b6843880d1a7e1f1c156875b10a630944be8c1b19b21f1c07980810eb640e40fb845704ca06fc12585f91afe13942e18909123639b266bcbc9101a1f1c23a8cd70a56163c15690610eb6336460d885299af41c466b905aa10f102480950718f8e03cc82d8c1b19b20ab423e84891e9e414c2728b58a0c303cc26e824b049a3d3c1058429089a11f47248f750dbe24746bf505b8f8e416682188529e9f092c7a7824ca0a73ee40988de2a047047406c8166a03b04a40b6501b8a862d6a809c6bf2055403e19f839a9fbb243c67e4fc19ee23f044ad8eef15853f0e5618a2a9d2f245474b4f69837211ca7a7c429118d3b065378f749d53298c6dc4019810201fc00c82ac9d47041c09c8935076d3a5e0798e891f860e2274acbcb18a53a4e4638248933f2774440899e9cff03dc7a74e4d99b2345c126864d0b26068a083c341020d39164c58a229c73379c6a88fdc9c5314848554b5f9a9a347a528cb55000e0d1c06f838091bf131c05b8ce08e7714e4291c13904f90066241849108ee01fc036807901020184157873b14f6237c157801b1a9e1f1c14a88c708ea15ec5338a730af200641258aff160a336410e8bc91836385c5288e2b1c52148c25e8b5a94a3006c3a686fd10a6344432687fd101a2a1c684860f02f21a9a46fc2af1a9e0a5453d801b0f8e231c46f874d0b2615ec1248b0319b2396460d85f110a634442df87fd101a2a1c68481790d51237e3e388c708ea15ec5338a730af2092457f8b0519b208745e48c1b1c2e38a463d8b5b097a148c3728eb91532294413b80b5016619445af88df13cd148e3c488030dda09ec3bc8523037227741038999035e1082714cae517c6072c401827a9c2f20243a088529807200c5f14a5184f609dc40480ab19c51cee03f8081090601e423b806d055e124403084750ede1cec1038a7b14a12cfe5838b9494a306243b78717052a353c46382af08ea006c3e38a5103962b7c5aa84e10a5e092457f821d14ce29cc6c58d1f13ba25244f7908d1d463e1c09c8c0304f929466a78189052a231c6a782af00361f1c14a857b14ce29cc2bc82491a3e2bfc4f78949043a3a8c601827a8e770abc39d873714a2299c5398d1f13de252466f4a87901e20346c44a5194f60aba51ec89106560c9422880470bae24d418148218f161bdc372478591da189480383528c0f29843bf4587823a378a144c9f11b290a1e5258dfd137d016668d83eb0b1d009e013829f00b21574143858714c629d47f9895d14590a1e02c829f0b12009c2ae8a7514c60a0e7cd895d1fe5009e02c8f75053e009c53186e90dd6157441d89f11b2a26643c28296839f181c3334027853e016428c85131eea141c26e80270aba0a1c0e981cf08da11c437686ef0e061c1414d80e705120fac14183d70d2e23d41ea8b4316162a1a144c0e703721cfc531807b108e35345638ac91b8a2c2c7388da1062e396460f8c5303ee125446c87f11a960f5414483e087ab0f541b447f18bf2248c4b389752062240c38443d5867e030c0678387122a19a2143c29b053e016428c8f75004e15742c58589052e0f54143872b0dda1c0c38387f11b3211cc1eb869711ea2cfc51e47f18e561ff4073873f14c6211c4218dc514ea307c46c899910a61b6c2398d4d0f8e0c34410887087ab0a5c02c85890b160a7c28c802701ce3dd4283855d07aa0a2c11580c101960f5c7ca8d9908de248c531884713c636544b38b0b11b2287c62986db0b1a34ba1eaca6307aa29d44cc43d588e60f545b847358ef22772384d10917c62c8c853405980b20a7a36cc92312e90f364e08a2a80b329d402c43c796123152140c6fb03f101666c18058844b11bc455873512d9016614083cd07920f1c1f583f10aba0a5c03d802700b23a145258dfd155e20ec421846f11561bb451483130f661fc456187030e1200ec02e804f01ce294448a86d9158e2b243068d171cb244246bf405993e627c44b4829100b2210451d86ed0ef227743818e1680b32dc423788ab0626003402c82248b1b24544ba43cd850216341e64de5924a240c4ba4c0b88b2010c7544a9183ee398422c80431d2d0f36548855d052e379414083eb07e201fc0138291053e039c678875b159237145858e59183e314c2fc8a6313e627bc1e689751246302c42987b32069302e49185bf0ffa19e40a98e9507c21aac36e8c0a879b009c14083eb07e21574148829f052e)) (q (ReplayFast.packedGroup 6 0x1ff440186e515b6311c68d8ed0838315fc012801b01d207043d1807f02dd1e8e0e08c131b12342423f89a3004a006c07487c7045e32844298c1d149229ac4f787a3139226845b48a4a8f47306c66c801b01d225fc51284dd0f4610cc1264ca1982608bc0e08025003603a43fe8a6b16d22a320e0cc131b1211fc00d87c7159237145248c1f10a629ac3fe81c1045e335c4f785811c11070600d87c7004a371460f885310061ff42bf8a6b1c2e2b245248e59062e2b1c66c8c131b1211fc4d180e90d8e164c2cb86e515b6311c68d8dad16e227cc4d0849d1392163c0e084dd0499311e2c9807f01d20cac1948be105e215a41234c138afe009400d80e90f8e1b54406812b1c0a214c03f8ca08aff009400d80e90f8e15fc80886b7101a422c429457f88fe009400d80e90f8e2a145648dc51492307c42987fd101a2a1c69f8a8b14d62a344f7857f1c1111fe4d18025003603a43e38c4710a61ff44018809101a2a1c609840507fe0fcc5428ac7159233647388d171cb211fc69f8a8b116229ac54689ef0afe156c6dd448b8dd626fa23fc01b003211fc7b08111803603a45f18b6719222ef453f891d09fa241c794811088ff03a4245847f0d8e164c2cb86e51a1a38bc10682469827006c3e38025188e214c543880d1012200c3fe89a301d2342435b8c13158e2b2466c8e591a1e01fc695822f1166335c535855b13de3dd46ddca251452337c3858ef9137d343e00d85fb0bf216542c985970dca2f8c686824d048e109410685691c5e172c67e88db1a3e11fc1174d0d885238aa609cd090d6e00946098d1b19ae00640b74cd79a5608bc5358a8c988f11d44d18025003603a43e38c1b184a33646f98a851826346c4ab858f1a121374126842917b61e8a609cced00492a1667683f28f47306c66c801b01d2092c107820b049a1adc542807f0f46304a542cc1f1cce30946f981670bf6048c2c98a84982703a403980670c162fc45688bbd0c4a39325b4cced1a352b56123826703e5282e880818d03c609e413f820f0a8a2a8a4d2c405101e203435b8e0493470adc012498194fe25b67178c9288130e6c73e8a2501863b7a012c02514be102248cc06b1ec51c060c7870091cb28945148447111224623d1c8db045d102600d8c4714160ab420489a312da1afc01289a50eb223943d1801b10a6309460f8c1d162a399c66b8a4913020a9c88487590bf616542c98e8f0b2e2c544be903b0ad2148c2c7847503ee06f456a8c5f18d626bc5358e0c95ab2c5454c8e2f0262037405e84c31f71260620489a50036020403b8d0f045e236c15389810a46163c24d8cdd13fa0a1a291c52b0a46346a505c2ad0812268c4b686bf004a26943ac88e50f46006c26e8b7310a6306c6128c1f183a336458a8e6719ae0a9c2c0818102f6282c0408077045e236c56a89818416083c6758de319fa16542f885c11a8625344c08b6895ab092c12480f303be304c09c827894170a9c20482ad134a23944b686bf004a1d6400d8b7310a6307c66b8e67184a25f460d8cd909ba1e8c88485fb0b2e16545058569092a092c11780dd11b62b525b9c7c50f8e1462505c8c909ba15a412580f314d6145a4d1c97712db009420489a50eb223943d1801b1c0a34244918d8912ae253c09c887311020ab40408a6b12da307c42987b30f8e1464515496d97aa399c7b082a891cb102447247a38f460ab2472c80d150e1afc68447a3804a29ac0128a5f081200943d1851711ca20343ae896d134a268c5128a2912fe1ecc4298c1f183a399c5248a01139202046dd8a0b1a51268e20480250f46145c47289a50b861d7444689ef134621c2505c1811cf926966b8901093472034505496d881200943d1851711ca20343ae888d1342223c4d247a3804a1d74446840912da239440687a31342223c4d189a5912a26944f7887114172a2c68688810bf228ac72c87b3183a214a4d2c80d14521ecc4298c1f17aa1a1409c8d1b12ae292a3d1c02514be1e8c204802512da2394406801b0eba34a41538d710f8e03cc4298c1b183e307466c8e6719ae29245008077193e28944bf89c903d6123424088c7048d1e8e204802511ca203400d875d0f46311c42947a3804a10244b688e5092a297c3ae888d184a307c60e8b311556399c52489c912fe28944f788710f4634246b88d0d14011e8e01284950036248c4ab813905e60edc19183bb054e0dbc2a287a292db0094204801b09ba14647ba844d0f46239635f8d0914be36223d1c0f30f8e1d7440688531836306466c902f20be092c126820d041e063471788c70dca06ec2e889a516e50096156801b188e34fc84382a7101a410c4298c25162a25f460f88e51a42335c295802508ea12cc4b481f7209640e425e81bd20a62d62012c8e50a56421c69f880d0036311c1538a0b2086214c60f8cd71a4200947338c25162a1e8c09c8f7d04fa15a42fd47a38a2e346c2ab85510842263c04d8de1193a3bec3d1886f13ba1fd4373896c804b006c6238d3f210e0a9c406904310a6307c1568cd70049282e153801b188e421c4068d3f055a1d6c6908853183e399c66b8a01141603bc06e8a9920c241c62ca85faa0c321a482cc8db1a3d245e48b890510d1282e8438d3f101a006c62382a7055a1d6c6908853183e399c66b8a011836345c66c8c191e7a416400d8d3f210e) (ReplayFast.packedGroup 6 0x644717853f068209f413f83b90766130410b81bb11260c041c082c51bc5064624681f9085e0644218838106861b321deca131346161c00a802500361ff4401880d129a1b945f18b831a56269403e822f02ce236c5628ac91b8a36dc72c85f90bf616542cb8cfd1cc222442e588951bc60ef42408e2f084636e466b4481837a1514240845c877b14fc1a583bc97072b6c5d4801b00f640745628ac91b6e368418b8e5915ce2e0c7178d0f092a34fc2fc85fb1e46165c0f981bb1bc6175c4488d349a1f07e40d2801f06552e0e24481f916ff10c41954ae788fa3d0a509c0150545268e00a8db1054522e64cc8d8b1a0638e22c3ca5f002a0a8c012874302d62b1410e8ef71b8a307c5638e710b0e152c4078f7d00f622e4748885291730054012801b0f6a25343728afd021622e426380b7044122e645c8939127e30b43e0c2c712360e12085c3ff02151d0e52f8d2a8b0f006c3df880f004a05ac6e28a5f183e214c3a68d3e864f1adc68441c18a92406a04bc1230b0d005600a8a5f012e34fa0d6c8530e8634fa04bca130382005440789a3004a006c07487c700fe025c0b78ac7158a2b246e28cd9043a0c5c60f847f10a6385c3a681ad1ebe068c7158ad115ae083c6f5854904f609f40e28586835b1d3423f880f049a091c27b820b041e343c37281231c5e15246ee40978382009403f8a13002a203c4d1801b01d21f1c57381ad1836309460f8cd91be62cc473381670f82408c08d8de316fe343c7b08b83041a0c9c126809714b213fa04bc42d084a025a193cde315ae39245f08429012f297c68f832705da025a687cde30e821d344a6820f1707092c123842f1c9106b61ff801b0f8e214c3ac8a59096a145c2c785510aae343c210898f05c206b42254ae780fe203c094901d0a962b146e2821d1b6e307c8808ef710a6385c105820f0e9a3e644a682f1151e2ce41dd893906a1284e0e08015101e268c012801b01d21f1c0088001000601c45738b830b2e284c1ff851714be12d42c7852b1a1e04a480e8ac7158a371468b821d1b6e307c32686531dee09fc4298e1711c2083c3a6894d1d722efc2a389430c49343e28b83ff0aa2155c210898f193a291400d88af1a3e35bc1cf90cb0229284e00d8b830b2e2b9c0e0802500e2000c0088015134603a43e3816f14be0b145638ac51b8a12d454e8cd91ce2345c10e8db7183e06240cc819708fe194c70b89091236284c1f98c47049613742c785510aae10844c788bb19430b9c2254c47841e08cc4a6838118272ce41a94a138252152c77b8a13041e24fc7464b83a1820052573ca5900292a162cb85fa9303083c10580e90ad225346e68de28f83048c03381668f0b11140db41c19a56297c00a411191ca0e6a00ac1c1002a391c6954015802a044469f449d8f3e1fd2088c111004a1e14094849d003603a403f816f158a38945638d171ce233640e0874d0e8200544d187c7101a1f0430886e517c62b6c6488a7f123a13f41268be107111f0633f85ed0c99044601287850252127400d80e900fe05bc5648317158a36dc5638d1719b207043a6874113461f1c08888030dca2b6c4c08a851e1a19343e08597188e35046868a8f04da091a542c003000a2da24c0c01520b1044601287850252006c3e380e9093a01fc0b78ac719b211fc562821d1a2e39c40e0874d0e820054088820f049609f427b84fd0a8a26023e0c34506861944326891b06e6165c8504785804a006c3e380e9093a01fc0b78ac719b211fc68b8e711346005425a81c10e7e0fcc4ab8f9b123a13f43e08651070e19ac2bfc0bb0f0912764d180150382006c3e3802507fe37544bb8d3f1a3e1d043a686d511b601fc25a80e902de2b1c5628ac919b208746db83171cb212742c7852b1a3636e409484230afe0bc417782f30e9e2eb443487a38bae16542fa474f95ce072c717820d04ed15fe1d98325067e30da24ec4dd1ee237bc126824b0cd6113410686e51c5e10c47a840158382009400d80e90f8e1d643a1874f002a404435b880d025615fc291816b14d62b1c5628df3043a389488087a319b21272291d0110d6e346c4ab8a8b116222f46b78e6307b2431c18981570836002c05f82e9073912762bf802503821d6400a90110d6e04ac406874f1346006c07487c702d629ac5628ac90a2e087418b89c7150a12f4106849d0a46163a542cb83150a0cac03280711532082c1258247085e13fa542cb8315b62f84126842d09fd15fe01281c10eb2005480886b7025620343a787431346006c07487c702d629ac5638ac5159237cc66c8d171c4a0c5c23f89c7099a15fc5b4806521f60ca417a8e2e8aff03a463e86e5041e18447218b770ca223744f4401583821d3c3a189a3004a006c07487c707fe0fcc5428129158e2b145648cd9062e15fc032807116d21b94107824b048e13dc00a83430c322ab25b4cadb1532082c125824709ee068a3d1cc7d0dca083c3088e4316ee24ec4f4457f88fe04a43a78743212a43ec7178b5b0dca12641078247138e13340d1447f841a416a0e0c9a3004a006c07487c708fe15fc0e0840507e62a145638ac91b8a336418b8e59183e214c70b88030d8e164c6ed8c46838315fc012801b01d20704695807f02de15fc01281c11a5601fc23f89a300361f1c5638ac91b8a336418b8e59183e17ec4298e170b26)))) (q (q (ReplayFast.packedGroup 6 0x429413b4aa9813637844c78ac3143a1dbc4ee4a87849a092c107820b041a25340cd819916b22d442a283ba94a324c440e868494270fec70249e592ae361c68449a38dfa008471543698922123c3bf431f825613c4073831f091e3874797431f81ce13c4095831f02d629ec5638b0b1ce2314c12a89c506d10c7e07384f10256006c0b58ac7158a371466c8e711a2e08745c9857d09220c7c4f2827d04fe083c105820d1c5e2d6459c8a13038e1c9484c82e5154e0e0448d88dd06a625044d14a13803605ac5648e59158e336437287cb1a7a09324f2c01b101a20744098819134a08347178c930dca29f43e5891d0ca61bf412649a5849609dc12287cb1d720004715431f81ce04ac0b58ac5043a2b1c738807100ca0c7c4638a5104fa09dc56f83df9032072a1b4c0e709e204ac0b58a7114ee2b1c5628dc516161dfc66c8e71043a2e4c62983690afa25d448a87e707be006403880650d82231c43087fd04f90f7e0958a7101ce05ac5858c53158e33642788e7106d225d448a87e714ee1dfc53289a50d8221843fe88271d363fe41ef49c59206249c4ba4255921e09524d2c12b02da2b2472c8ac5043a2b1c7388cd909e2039c1b489a30b862a9c2fc85f5102620643798b6517ea1d8a4d1ccfd185a2d64106847f04fa091440988191f4d0da6496897319fa30b41c3838909322d6426382c508fe091437d81a28277258c4698dd3130e21bc4f9869707b204ec1b449879142234a46ac41f21d922562e1906c8fbf05fc66585fe803b1f7c010801d049a09143dc888f841a438a3efc8c70fbe1f0c3dc907e8fbf092c124818f0b522e6c6f5860b1b7a2e9405889e516e91c86390888f1d191d0e407880d12cd1a46066828a8b0f13ac61a4523929a2d1c2d34505837601a417881331551139e8248f1d0445133e51184cf06d912ee832862489571eac73c846b137d12064448ee088cb142c7a0443d8e8234fa1dec06d1ce50cde1868e6306aa1082193c4f910ea261a172cb5b213233ac078838884c313bc5ad425781b233aa0c8c07101ca05ba012c025032204a409583f312b20c9c01281910252098400a85570a0a346c407855104ae0fcc00d82e510da21bc151875b11aa0cdc52c8de6866f1ecc12d88531bf230940758df3108d0b9601281910252098468d8a59002a00940c8812904c2155c2828ee70aa2346c64e8a5f131d098612b8025032204a4095895907e6046c00a801b0d2e398c13085191a12163c35b88a108c217ac1898a2b144a003402e87df1a06135c47c8ed30c6a20f43554261804a064409483f30256256408d8e630036098448e82e484c300940c8812907e604ac4ac811b1cc60984172cd6f14d6347a130c025032204a41f9812b12b2046c731833f04ae04740918015003603ac1518d0900f6211c35b8ac715921d6c7388da115ce0e141c384e72131095e00a819102360094094812b12b21d0c1f98d1b0d2e0cc46cc8f3083230054085819104ae14646958b8b04c2346c4ab88b3193e0a1a130c1910e85095e0c88a6b1a550646172810b07e6064400a833704c2106c20e83bd0b1e346c52f8a59131e379c12b844a877b009400d810b07e6064400a833704c23a040b38dc5183e2b246d082a3084611d4255843d0eba297c46481f914d628ac51287b313de214c54588030902164c6ed8f22866f042c1f98015004a3b9c17283370ffa203c1de8a6b1da10cde1f982a31dce006c19b89571a120ef43e28a6b12ae006c7688d3f1a3e1d6c36a88530d2230947318df31ade03ac0b343bd87e6255c68482a31dce006c28c858f06c612ec23284611a9a2dc44e28a8b0daa1a421b1cd1f1172353219bc3f314be296428c858f1ffa276451289f71a3d0b9600a802500f60a8a0c8c10b05820fcc00a802500360a8c03d81911a7e125452f852301d641ec423419182160fcc00a80250322006c44289511a121b5419b8a5f07e622144a88d0900361b5419b82a30eb622bc68f82e50aa2155c2828421088e0d8c6fc80eb108e371452c8c1f1e0e28aa1b1c25b14b228aa172c36307b2431c189841b093e0b9428a858e866f22144a883f31a360cdc46a88711da21a4473183639ade0d8c172896904c2163a19bc89d11422dc4348869683230fcc3fe880f101a2a1c68d8d0916e23b444428c710d6d042e00a80250036064406980d901d60ffc0858f6f0582284c1de875b00fa0cdc80e8ac91b8a0c5c72c8c1f1c2e214c40185fb064a0bc46a04337804a006c0c880eb07fe005428a80d31ede264419b839f1a5608bc47c8a5511c90cde6dc83370b1d0ef650980250036064407583ff02163e5c4068587077a214a2c3c75d1a7d0ef66128df31a6206b603d901c83230054012801b035a06441de874d0b26120403e82a28903397c0b343bd803606b40c887bf004a284c3a883bd10a630946f9904f02cd0ef60d681910b0e284c3a88015004a1ff454389a51a7e2a2c03d901d14d612544f78ac90a32289466f8a491c0d06b62c38809077a120470b81ac890300945678c24877b1c5c012801b0f661f145b98a13145228ac0b589f113de2b243768da10ef2264c6dc8a8b00fa232423a8495080a163a0c8c0251426383c1de8a131346161c012801b02ce2b1c5628ac91b8a39c410e8db71b42307c70888530f8a1ed4085894d0dca2d945908c8b14fe) (q (ReplayFast.packedGroup 6 0x4ac09484350d5e346c78487728e3301ec3fe87190d8237a43d9884b0e2e386c7b187610dc21bd440f81f11c42099c8708ac68e3301ec7258ac91b420c5c72c8f6306521c643aa86e510260a3481e85f497eb01ec074823901c2039c06a80d3024606ec5fc8ac5159208746d083171cb207c40fb818f02c6063413b8bf50652011c86c85f5173640f25fac52b0e321ff436087611bd22fd44258b551a4e15146614bf98246281a045c23901d2038407384dd046e08f404581230562018c0dd8ed117f20f945ff8d1b0b1e11d40f88e1b9c362bba5ffc1bb02462ffc13b8a3304f116ee72f85ba99870f947954bff80c6048c66145bb8b7639225fcc01b0376048c1788bf90a9624cc787827697f30bc40dd8063024606b45628ac9161608745508da1062e314c13c81f103e6125421282770e7e1c7c3fe801b0a5614fc2a28b5b083237ac5ac8bf917fe2df458b84ff1dee171471a86af12ea21844918f089def006c3b08e350dc23a2440f4ed18116039c11c8237056206ec0318123047a13741fb8ed102d93b5e42585d91da73e8446289609da32b14564821d1b4209dc0f8852b214538d648588ff1552111617c8c2c811708e415880d501c233ac06980e901ce08e426e808b1c9239cc2748bf1166e08dc0de84450252151413b8b11169a264c177899787ee0e7a4c9c3b3077623a41a8444581a6039c26e808b07170f941cf408b81a603a4073823901aa03846758ed1047a08dc26e85bb1ce6022c158807d037a0e2c09485451c6a40721c5c07d07ca0d5473e842105823bdc16c408b9da60cfc045842106aa13440948545071639f44cb83f68717151419f82c10716163c23a844509620bbc1d98fb1064511162a286c1003606f413b8b11161e2d346d083b903e2248c49a80610cb1022e4c98ed707ca39f416082e1088a10e4007808b056201ec77bc47d03e23b867e38aee811706f43be81b9037a022c1034ed7867e04a42a289969da70cfc1ab835b025215142108993132f0bbc1d98b4f162609dc0de82b093270fdc4c845bb8fce401451484d70842111c4c989971cfa0f9476f800b019e199c33485bb0d813b4626e844d1ce61f9c72f8e91a00a28a47248edf0016033c33386690d82221c76b4e498fce28a4802839f07420fdc763800b007219a42ff87ab11ee392272fc3e51cbe0e7a739c4e909f62d6a72fcd6f06ae106c77383e5083e1f9c7fe8e7d200a2e2c4448ec7133a00e437486690bfe392631b86ae9c1313842768b5a847303a400d8a7b01d2006c0738e090472034c1fb85171322298c6dc82b70962163a723ca7b0035383e16c851d1cf938260748de794de006a6e3cfff1f110c1e1f183071b3237bc5604d9d84fa115c13c423981d2006c537823895530ca4192842705ad08e611c80e90036039c53d8a7514c6374415b896b9b1612d43b789dd1316263c6dc8dfd16e227bc4f987371a4a10844c384728e2337446c5883d1f0e2dc44f98db91a3625a404d898f15521ecc4ee81ad0e7e371a11cc0e90036298c11c45118a161082227c8f11a4910d6095812912cd08e606980e901aa039c070844f0a22006c53a88c101d2006c53a80e714f629bc6e88d8b0e2e258c4b0812901ce145c06980e901aa038422785111246006c3888e21035a01943c084b5000e33ac56f8ba71b3a0c7418d82ef05e608e4744896b17b22c548808b5b0396277413c897f02c608dc21a4dd18a2e2b0c8028a290ef23efa11ccc551892314c58a8e251b4e1a142ea871b0e4a214c11c82789b3b2fc459b801b1b3a3a2462a8c49162a2aac7129101076e1a0c47683509b3b2fc459b8d9d17b225ae342896b0d05367658a8aab22020edc69ec8e306a11c4600d8ac51616389462986850d063a244b5806505e21c424b5c8e120021b8c4b5471195920c5c5628db7076e0c9419f871092d7182c0038c3b174e248443185d48a23248c00d807f14f629d45378a630a2e14444b18961025240745628dc5161608747128c1f18a61a143418e890b821714470800720022b7c818820f1e421d6c13e84570395144628883e51a363caa288c86b10da01fc00d901d12d6371460f8a7b14ea29bc4c58517200a28943d98ac313e6214c4b4875b1ddd113e07480e101ce0354069880d1012203c28889230e86258409488731a7a367403f8b8302da0a345628ac91b6e0c5c1dd83250652113c29f842705ae36ee58c8b589b3b006c35685ad0cca29d46e84d3d901e3672288c84f0a21309e11b82768a23034c07480e70a22203c613807f1b39309e06980e901ce14444078809101a1ff400d80e101aa36ec6e68d3d14f629bc6ce85170bf60a346f3812907ca346c6134de782da2b145648db7062e379a146c899008e0a326f3c32506520b04213887d074239f416b833f07ca2c5c1d9853f0a8a37aa6eec99913e610826e6ca75003536ee06980e901ce03546dd4c27856e309a6ddc511003617e469ec80f1012200c3fe8bb91be625f40b68d3d025229ec53a8d1b07ca309a5bacdb90b022dd26cec01b14f629d453784b307ee145c4c88f4a9a7b09c40918d0f9a8607ca66bcac9186b39642fc4b8380fe40745648e59109e17e2288c80d0ffa144400d8a751851144635686a10bba17643328f9f0cce16bc288800e96eb0fdc6ce4b73839609da567c3bb07720bbc17888df1c32) (ReplayFast.packedGroup 6 0x308c53185ba98470354532884c8c13199c304866897eb00d4174484d8fe614843d8cea71451035606980e9003608e40458c2314ca29c43f380d5044f1b043bd88610bfe209c7fc40d581a603a407382391846006c0458a711b7604ac53287e70136038406a822700fe392c5628ac91b8a2c2c10e8db71c4a0c5c72c8b9318a61ec45fa85350af20ca461d884d1bbb17142e190689877352400d8923125a309c61d85c520d130ee7b985f497eb026c6a4801b17ea248c493892d184e09f413f820f046e08342d8857d090611dc71788c70dca21a42e285990be9309e3fe8e871bba2dc25fac01b01a625d45fa85c5109b1a0442685f497eb182c0038b1718762c7c5fa8c270606218c4338920984f11dc22c8c270af92fd6192887915511ec629c893520420ee41dd8e8915060bcc4718bf119d61e4c59b8e0910ee0d442be85f5082a123c2e08ace844f034c07480e70472308c045801b14e236ec3f3809b14ca320445b89ef144628a44e589d70ef2142c210839508d2089c376882d0e7a11ac2f288f300123fb43344227803629c43f38a6513de288c413862d0f622fd4113800b1fd90e566b483951b29374e4cc85109b771abc65f4d9f89ba28a2693c52b0a7a25741ec4cc390da21bc4694bf992622fe265fc7e71fd6199a637c96f0c4531964fe88fc984703a400d8a7701153046360865897ff14bc29a8b5897f3207472149bb974233f2250cd4912c60c141f190c71ade0d544388421137612847fa408b81d2006c06980e7047216ec534808a97eb199442e866897e73fd40eb4b75837609fa4c8ce671621140e6cb868084d720642e0869e811703a407380d3047216ec045826b060e0fdc25982b11322346c02c8def0a0626646cf847303ae230c0298ffa9323039c11c80d301d2006c52b85ba84d7034c07480e7047216ec045801b01aa295c13548a387720eec1a88b3717ee0bfc5f8435b967a1b92135c35b19ea0fdc4c88db90d820fdc4c88b7504d6209c42a8ff90bfd09ae2dd8bf304d626ec4518def08422fd4742426b8d823654135884b0cce17fc3d58ff884d7367c1358bf497e71b0400d8bf3074a23c447a88f31b2a0e7c3338def136a212a5f9cb711d0a2fcc42589b51bde10845fac4d7073d2fce36088610cce17fc7fc876709552dd63608cbf18de3b5a501c3e904ed265e0dd869887232c7c180435b803616ec1c887e114ae280c1fb8831132e25844ad82dd073a0d6c778499787ee265a501c3f70036248c4998831132f2dd45b88c2320991f86534801a87231f8400d85bb072237bc287850310be126c00d8935025216ec46d8a69132e280c0b68ac5043a36dc71283bb20ba0bb46dc89991b3e11cc42581b90cce09fc47988f71d0d280e03e82b0932f006c49a81290b7614ac2a582b1133201f46cf816d10962b143338e250c1e23cc47b8e870d05217e5348c80872324d41fb83908fc3006c1fb85bb0d5e24d43f083918562265c19f83908fc3006c5348a571bde126c2878db910b2217c3dec9991b2a2dc43b0c8f11af90e46094807d02da38fc564852b0a7e36842c7904d08ea1d7c7b1435b82520ac41ad8cdd067e0fdc03e81dd02da38fc562852b1b6e163c1db839105da0cf22ddc7e70a2e3a442dd408b81d2006c534808a8e330b5c58e88688a3723245f1408b81d2006c52b808a87330b84007439783763c82045c23901c2039c06a80e901a6022c1cb8831104e20b4376884b0732146c691812b0036392c03f8ac515922c2c10e831718a61d84880871905611d861f28d1b0b1e37bc281899913ba22046e988d310de280a1ccc01b08ea0acc25a896900f612f47108ac916160c5c629832b05820e6438cc7191d11146e3608c64872f0e5c360851b1bd2160c4258f09089e35a21cbc7610036392c03f8ac916160c5c629839708ea0acc25a896906520cac25e82c107320bc4177871919d6378c5ac897505963f8a1ccc3e506aa0e621cbc39707ca346c5f985030b1d0e5e00d87611c962c2c6298ac9062e2b1410e807f22020ac438c89751d12248c49789290d5e1e4c4398397109626e44694793974a2d4458b8aa88e33242c47f8b5106522aa423e84891b75022e11c80e90116038407380d501a61c64158801b0ffa11d428d876100f611f42448bf516aa37ac5ad8b59181e2c5c67581bb17f22b1c5648b0b18fe0c5c6298e3512ea248c3c982ed05e21fe45f94793862e2a9438f85c5064a2aa440f887b0f261ef450c451b8d821dec430851b10961f8420e8d8b133d2fd623a87fd0ec212f41068bf30a7e2fd4725851a97eb2b1c5628cd9043a09dc0dd81bf03c22a64124878b0f9a1b925f9c3e51a36163c6f789991b3e2dc46ca884b12ba280c6be87ab10be199a38cc0e901ce08e43fe876101c203540698719097a08344b482b100f62fcc0dd8bf9158a2b2410e8da104ee07dc295853f0e7e0f942c78def133227745b8888112c52fce3fe8761056201ec1068415082e12f400d860b000e2c5c58f851b1c962b2418b832906560b5c43183030a7e2fca28dc9690d821dec6f4884b0a36349c6c5842113ba367c22385851cf92fce03d8e4b158a2b24585821d062e3964629827706520cac0df82d712163cec744828d0be91c6611c82b101d208e43fe87610116038406a8bf50c162fc454c8b9b17e6304438c47618236))) (q (q (ReplayFast.packedGroup 6 0x37fa444c0f5111234aa604c7550bf52ff624284eb0af92cd64f58a9597c61d547b049eb84321e3c3cc8ceb0b2e1932444c0f51112297c35d8a61080a37fa4e0c2191559260644c85f48977131c3cc88ed09760882444c0f500361a2c094816d158a38946db821d0a9620744a18b5d1c861a1413e8e3f0776185430885c50b86131c22c8cd085a7006c06a8167158a389434285c10b8a082c6a08ac91cb22b1c0de8d430bf61d545e7898107d22f8c1698b5a90af33ac59d47ad8f9e0932345c0f50d161c3c6c280d50036152c094816b158e2b145648e71043a36dc18b8d311a7e2a2c5308a5511b6044415887ad00f6125451790fb099a056a426c4f716a904461ff85171a1223d447881108fa313dc1c447ad8a8e0ee41dd8e5306860bc484c87ad12360e2427b82b1020e125426647ad85e62d44434807121f638ba3d5c2ef075242641c0470f81ea1be2345c0f50d161be653380248d170aac53080f51a7d1a2613b816303e118265a78b0b02d50f163f3900481eb2974009c0f5002631546f981ad203a01f467a43c1846a07ca1dfc8e311da193c32886f716ce30243e940cb8b4e1932019cbe50721004e5318a5701ea004c499854b025200cc4ba8a651202245448680cb02d62b1c5628cd9043a36dc1dc83bb078a02bc05b8d350ffa206c40a881d04ee0f0422c86b51bd20aac1df8449831e063455143c58a960ee445184c7097e0aac13b824b00de1f2c1f443c180fa24cc094854b02d62b146db83bb07722b2472c821d158e3364486890114c6001405780b71036205413b83350eaa078c4a68c2d11320aac2fa8645048d0efe3d982470fd50cd673085f917ca2e9c2eb403394c6295c07a80131266152c09487e7066a01f44ba901d1c7e29945628ac911c608746db8e251cb20eec1df86af197e3fac3308591006617d42fd8fed0e9240141a1828c877f004c499854b0252207482e8bf9015e09f454190be866b298c52b87e701ea004c499854b02521dec36088610ffa0cd44ba8a650556022c5ed8ac5043a36dc7128b5d00de09f41dc8bf90376082c4719000866b1f9c360877b10c237b42d58d25045b18a433040f594ca298c15840e18a3228a2037c20f102a09f2009ca631266152c0948013158e2b145648b0b19b208746db8c5307720eec07087fd1036205440e806f04ee25d422c8e5911c6299452e8a5701ea039448a82ab000600040d38b671d722cdc6a18351097e09120d3c1990f96091a037c0e104ce152c094893300262b146db83b9098e207440a881b0ffa2b2472c8da1158e345c0018a6314ca297452b81a7066a038c1a2806f045a18945de8bc316ce2bf42d082210f96194a037c00300021f9c15886af00de218439f8d0f05550cd600181fb0022032c11687e70d5e3fac80290451bd108b632786510b2e1ecc35a8de883f723b41a890070c49069e263800311c603d4072891506a22cdc59d8b6717822bec2d0862504421f2c32640f58fce0ac43578feb00de37a443086610e7e215a070c9330252152c0098ac51b6e0eec1dc8b0b18a6321410e8ac719b22b240018a6304fe09f422c84c714ca297452b897511c603d415580e1034e28dc4f58c7718f231ec20c8b3917fa065c1a8891506ee0dcc12687d10dee1be41588a8903ca2aea0d3c8e308b21c9c44b89ad18c22cd45f2890f06a103d610782aa802704a40b58013203902be05780b7152a05aa065c0d50196298c3f540cb81aa148406983bf01ea026c69c8a2909b2032c767800b057903d61e080d301aa148412f83bf006e026c69c8a29145603d41518203034e07ec4e582bd11f2135c64084211d8e1a2c1168e80857b0e84174833481eb0af42248c23001600d407a43c181aa1484069825f077e00dc15282ab013628a45158449001600d474083a109ae3b7c1e283c114ca0f361ed856a877f035453a8a77055508b61e083bf08e500de06a852101a61fcc01b822d079a28a2223caab17b10f363f9852109ae13641d0825f145622244e0422d8d1203543f980d3079a111c11680cd0c11111e34480d50fe6034c3d68608879b1a2401b80d50fe61484069825f088e16b41e6444781a603543f98521006e19a438780cf088e0e82387c0d50a421fcc01b80d304be19a438786890bfe1ab431b87ab109a0282387c86d20ed1a2601b80d50fe6148406986890e1e19a470d8447888e28aa70dc0d301aa1fcc38786690d1200dc29083a11cfa033c47d836b14ee0f92223c447111226744e086e904be033411648878f5a08b2387c689006e03543f9852101a6386c443870f1382222c12f83a1019628a270dc0d50fe63252065c0cb1d9d1a2606980d50fe61484344825f083e00dc7c1884d91022702344c0d50fe6148426c8a28806f0354069884d006e1a225fac5bf0d5500de3f98521013634e45148a2b0ef2386c01b8bf51901386e47b88f90cd2222c1d04bf589ae13641d08bf504bd00de3f98a2b1452393c502825f0f5619a401b8fec8d131a2406a87f30a42034c71c88b9083634e45148a2b13de27c43bc88710dda3eec3458d4912c60c345b889d918771cdc239468b881e39f41cf82e900163b7a344c84d01aa1fcc29080d30b76026c611812914c60a8c45c8db900fa1d6c0b68ac91cb217ec2c885ff0cd21b6c344868b16e1308e1f28ee71e55213606a80d3109a) (ReplayFast.packedGroup 6 0x7bc18c8a9c8477006c43985950c7243742fa419d81ea1a2c0e2807f0e1e02bc00d81290a96064c075816d1592396418b8ac5043a2b1c68b8e7119b209f411d8939127e043417d8595058e246c65f85f5064a0e14023819c85f7006c67e8c2d059a2d6424482a48477152c094868b038a01fc07a801b02da2b1410e827f04fa02bc0c980eb159239646db8ac71a2e336471f83bb068a0bc41799099033a32fc72b8cfd0f360b340d3419d9a2e33643cc84bb0c4a0b345de8b5b19fa2fc42ca8197153902be07a8609003604a42a5868b038a01fc0c980eb02da2b147128db7043a2b1c68b8e71159220744a18a831c861a145db82fb04fa02bc2a390990c2617042e18569033a246c7a9823b0ca5182607a801b0252152c34581c500fe1c3c0c980eb02da2b2418b8ac51c4a36dc5638e710816298410b881d12862a0c7218685176e02bc2a390990c22184c2e085c31a82067448d810d0af63d4a10bc6bb2055069e38782a48327064c34581c500fe03d400d812902da37145c98ac91cb22b146db821d158e345c66c870f0a96085c15280d500de0b3459d8609034e001454782f111be264c20a84bf098e2692304c54b103609fc38e9062834f152c00d82a5059a2cec03786bb0c12237c0d3820d16b626b41588ae1890615f24d6c4ed0561069e13b81cb1d722b7c0d3800691bf105c17789928c13152c166806f0006082c13e82770ffa18247b08eb90a8e17ec49c893f0b2a33f2304c73f10c20ac43d9824b048e13b472d42cd80de0b343048b7317c6082c3e58f610dea091a304c81b04fa09fc105871d0e4a2c92166c06f000a2dcc40d8f78842f1a2c0e2807f01ea006c094816d1592396410b881b102a2a541664607831e07ca166c8df042e205440d87fd01ea1a2c0e2807f0e1e064c35d801b025205b45648e59062e2b146db821d158e345c2a586071c7e0eec17882f31a820b3447188ed0c96193c3d980e510c20a3439f85f2859b2cec67e83510c120b3426385fb065607a413b48df842e205440d868b038a01fc07a801b025205b45648e59062e2b146db854b152a181c71f83bb1a6a0d3c1798cfd0f46151c5ad4607945e085e0c9868b038a01fc07a801b025205b45648e59062e2b1410e8ac71a2e152c13e827f037a06ec0df8607127224fc3cd860901b2085c59a888996b633f43d1c48905960caa3cdc1bf0376396403f80e50b2e2cd467e82cd1ae62a22304cceb153233f45d687a28c0f152c094868b038a01fc07a801b02da2b1410e827f037e06ec0de827d03262b2472c8da1190a36dc5638d171c7e02bc1dd84c705e607ec303878f0f3628dc3048b350ca22cec69e460980fe03940b18ceb11be31a424489ad0ebe07e2303c27d03f6131c13f81bf03762a546a08b3b06a2238c32780d501ca3aaa0fdc4c70f3207ea0c9c68b038a01fc07a801b025205b45628e251b6e0874564854b103a250c5ae8a831c861a1413e8e3f015e151c30886130b82131c6a08351166e2b845b3841917e2072c0c982c901ca2a2217dc94300fe03ac0b48e9b154e2b1c5628ac91be6185430886130b8a17042e18e711a2e36dc7128d41176e151c84c82fb033a246c7a98c2117d21ecc4bf8a171455067672b82a910d22a240ce8e2e85f7137428c891d095102be09480af01b218241dc41c581ea1a2c38781c500fa32f415841c581ea006c345854b0252222406a870f02da2b1c5628ac919b208746db8e5900de071420b8415041a440413b881b05f6269427082b085f7006c0dd8a9505f617ec3af8d2a85f716546a08d3505a724e45d942678f96063c12341c58252152c44480f500361a2c0b68ac5043a01bc5648e591b6e2b1c68b8cd90e1e035465782d3038a181c40d826704ee06f454a8b5a84cf206c3fe86bb1b42006c2a5820b04ce2dcc5ad8b2118f616542b482fb154a0eec2e5893919f931ee00d8c7b0ca52c863d98235220607ca303c27d04fe082c0de81bf16e62d6a0e2c0f511121c3c1698caf0252152c00d868b02da2b1410e806f1b8a2e4c5648e591b6e2b1c68b8cd901aa2c84303827d04fe082c22981c9038a11645b98d4107760ecc59d8939127e0d4467e891b0ca608ec2be82b08c0f006c72c8b210a9601bc3fe881b0c0e334413384590496091c1d989a30ca619341bb80bb03f5334600d8e591642152c03782770416334432886530b2615a44a682fb177e0eec49c862499a3006c1058b73167631ec2b489a305f609341d98377132531ee00d864d11c231ea303c6bb0f660ac4303886098f71aec00d860f0c4a18fc5de8c7b05f60eec552892321b931ee5f88f39049a2a241bd80a696e72f045f187cb0b26194c32688e10c492c862a5806f16b638bc5ac8bc115ca2c8459c8c7b10362f8c3e585930ca619344708625000a082c5b94c7b8a9601bc13e827f041631ec1dd8993127224fc3128869197f165448d864e98f7010c18081cb0e3a3982169c1290a96222407a868b02da2b1410e806f1b6e20744a18b5d04fa0eec169845918f532be094854b111203d4345816d158a08740378413195e20744a18b5d18f60b4c13e4caf8a9603d4387812902da37145c980a7195e2ff42028c22995f03d4387841318f6308c65e840498f71a2c094816d158a38946db821d0a9620744a18b5d0d0a0eec02285c3060217046574c238d76)) (q (ReplayFast.packedGroup 6 0xb9e21182e71f0632f608d808103660024005801102be055465e86b31cce1a842fc860f1a020bbc6684d01969a2cb419283b3058e0dcc65842e78236108c040844b05820b9c004800b0022057c0aa86b30d42183c51587f3197a2cb4733832b064a17e423e8cd185e20a3408388c701b62aca65ecaef16222b9c0ad8f7d10062f8c5ad834109ca08345b04cb18036313c73389750bf637dc7f14caf89123b8481c438392fa2d145988ae7064a0bc40838382994b337c0508c7b8e562b0a634c9f30aaa292a59acbb300362cd44ee8969198627cc28385551882292c44d8870976726646c58f751f852cd625989dd1b1632045618b2593de288a374c6eb0dd21e0a590c1f104ca091250bc9f11a45267e41a8f9c92df20c4430479b91420cf231cc63906791b6e074816a8cc70094086458d8f1a1e6412344b19e42441c13c43db9bc6187c61640638246018c0b3420585b20b74773820486771ff46b140898562009453a8088866734741c442df9e3218942d1896e840b257c18241fd86a62cf4434408985620094531808906761bac15880250962270c4f881fd00b233b46e28b0b183e314c199898f01421ecc3cf8a170e7e08143c0885305be1e6c4068960866736e419982eb93e20bac742433393e21bac4918a290b1a2b0a175c79f145107f619d89c313e20ccc158802501121ba4258858b0b02144c7ba83db13322c2c4618473149636547de8c5303fa258c3cf87a719ea0cf41758e8911161b6c01889150cc514a62c58cb086670ccc20d833b056200944cf8a6f131e1f92199c2b1004a0cec2588db907b62b146db833300b204a4294899f94de27c2294c99f0f3e14a24cfc2ed1b2a3a144cc892308420edc19f84db0f4a14a65378a2887b733b45ed8967106e0f6a199cdb905620094044833b054612c476086e9083e36644cc846d0a5233b44f88fbd1616292c6ca8c530f3e288c4eb8cf506663a2436d8207122a34bc01781b681130cec37482b1004a12c41fb8b25133e04a46768ac51b6e02245908db90b1e29bc28b4b2185da0fdc258850f05b2163c295900f076507fe004800d022902261fb86e9096207fc28782d9067a02246858c8083ff36e42c78def03fe145a4cfc4b11a362c8402c8def0a1e36640ffc99908e607fc4cf4b25815e270c590c3f70962145c565c58f1dce27de6eb8c8086770ac40128a630675270e38782b086771edc158802509620cec1f5805914de0a0a220c441040d0a0e68d828286771edc158802509620cec1fb89f714de145c4e18acb0b1d27de4fb802486770ac4012833b13ef29bc3db84b1142e263c3bc8db90dda1ef46c58421190227dc6ca4a1793ba26646408f751cc90cee15880250f6e0cec53789c28f6f1dbc3db433b85620a8c01281290ffa29bc6768b0b18a62b14712821d158e33644c787791b721bb438b883d126a320467a86851c8625d44e289ef0b8a170c48789151bfa33f447a8bc115ca0cec22681cb04f23c844f5c20b0c450cee2588f750842163c51484db06761ecc10487fb0312091a4e1c4b113ba26b64cc8a3b0fcb3dd451247d9933236523cdc9f10e7e337c4d889cd01421ecc3d08ac310a61b744068f8c8e1f29bc01243db87b63a1237cc9131d111a2e53a80248c73228418a460992460f622e8c3cf0735152e26e8d008a8f0b0419e44bb8d6a20ac2ec88d1138632da17dc7d90fca1bb211dc6d10dd905a6075812b02d205ac5638d1705f5069e3e782aa82d303ac0d380af0df20434095807f02d237cc5638e711a2e0c7c5628e25097630b411d8ac9062e08742a382c316b215242a5832908b22d722a5c47d0561151e075812b00fe05a46f98ac71ce2345c18f886915362b2418b909c8977207449b86131c850c7e2ca82c712362fa4329838912fe1ecc50b9096834f04ac075816b158e345c0d342fb8df2207409580eb015e24f416981a702190b4e03f910c84771be440e812b01d602bc0328169158a2b247128e59034e08ec49e85d10d0908ee11d810d9b0a3294086423b9c4a001440e85c50d0a19fc49b8c2d17ee2cdc2fa83530b2618ec1c28e8f0586071c5ac82f51541069e37c8a611a7e04ac40e853d01d605ac562821d04fa2d746e28b931592368403f81a70afa13ac27882a5037a06ec0df841916b638bc57b89eb04421b9430a85930eaa0a0432641c5858a165c54441a7890611dc247831f05490676570857d08ee2d6a0c9c6bb14561de44eb8ded10c104361f98d08815f04a42a580f500361a2c0e2807f02da1c3c5638ac5159233647388d17043a36dc18b8e59032603ac30480af033a04342a382ef127224fc194832508fa0b1c0d382cd19f9067600d854b0682394c49c893f0f8233f416682aa821b03d434581c500fe1c3c057801b0252152c0c980eb02da2b2472c8317158a08745638d171ce2336408683431c7e24e449f87c1185a0bec7bf8b58821b03d434581c500fe1c3c05786bb0c12006c094854b032603ac0b68ac91cb236845628db7043a2b1c68b8cd9033a1ff440d8815021a32fc169864d0f660ac4430873f055640e41668b5a821b067440a881b0ffa03d434581c500fe1c3c05786bb0c12006c094854b032603ac0b68ac91cb20c5c5628db7158e183c11d82d309760432169c5970b26395c5f182d2897717d42fd85bf0d42248c15883bb1cae) (ReplayFast.packedGroup 6 0x914672824880930b140c5832503e60bb47b44001976600bc28389691a4a32040408f750ab61c4411c85170036113428c84dd0e7e015402680490002000c16280ed03160b9c5828aef20be40bc12281f30f72027c75d83410e4a0e042fc835916850126040801b0e7e01246e28c4f1cce17e42fd85910706170c4e28e89121e21a406b829a87070df41c140498102006c2ad873f160a307c02488530ffa2dc444d83a511a621cc441837d205e092c3ca829b02de2b2472c85f9210217ea1bec0d301ce08d2024caef0102156c226873f00360df44388987111a226c2398ab716e206e43c1884303e61c1449a823f0092243c7e2437d90e6220c024c7b90f8602041be8ba117c616a42fd8bb91be6012467580db07050dde49a85c1100a1a12024cdf301020bc42e481c315ba0ddc024437d8f721f0c00d80811fc60df44ba8c4b189a39c472c90490bf2439c2fd437d80361ee43e18081120633f417983c30b520df42fd43c38036240c0408b9b0b8e17e41becbb91be62cc4192837d070733c414d4377807604dc7e682358d6617fa026c73f1902006c692808100aa288c4ef844d009a1f0c3dc8377070621cc1e1823516b60d04106853f16c10f0e00d8e67196217e42fd89030b52171c5cd438380361cfc226808106ee1f0c02a86e910e2261c446889b08e62dc40dc873103ae1ff4422878300761c144638107070637145a08e67203a17ec35985ff01a609541c385a9120626ea1c1cb11046a09ec29f8b5a846b2c4457787b90f862f8c0df880903e608d413c8133025e33aa1bbc055058a03b40c582e7160a2bbc12281f3041a06fc7eb42e796822cb412a838907020c9448183411ead013639f8c811a4a020402a844d009a0b14076818b20be2c0c5828cd915122d0460d859d0b360e044298e170682200c4c14055858632ba026cc811a4a006c02a804d13be288a02ac081089a1cfc4388987113611cc5b881b90e62075c3fe803b10a6231c1c1404d9a4a1ba46408081089a1cfc4398883009a2dc43fe872b108a214c3c18c1b184a307c3778cd91be6399c80e85fb0d6616a42ff8b9b01a611fc6f5404d90d621cc040801b089a1cfc49183a505ce1e0c377805508e606e40eb803b009a3fd402d88c7020e0f0c1bb83c9160a307c125824910a6036c4018d428793006c7338cb112060cd21e1ce1710120e0e6128b1504f631ec13c405590d621cc040801b089a0bb4188805500ba00ec02688c7020e0ddc70b8c1b184a307c66c8b311962423c1254377807623bc29f89db13060edc4018b4f1b4e214a173c44d0e7e1c5c396873108e60bb418880550076013408388ef0a7e276c5ad8377076e33ac1948b4901b633647a742399586287c3958d94805f1c4439f8bb300360b9c11c896910e621ac46190ef145628946928883110a348c3db87b30e061fcc56189df01021c5c39687310e560f2429585611a3636e452084230896334435581b3005e1954005801102360f0c65e8383125e0bcc72b88b7169606ec2e58aa4879328ac5618717144a277c3f987b321de006c2c78b7107921084211844b031206cc017800b002213241f882b7004d132649189df00360e9476f83a1081a0a6c35986650c1e32846688ca51706395c5ad8b490682139410684c899a30bbc23e8dbf15cd3296099812f19d6231c0838b5b09ca2d8c58382489943151429f8b5b170604cc63dc3af13b52e0e6808ceb05e206ec2cc81f315de313c5a6897506e60eda1e4c9230036113423982ed07920c4402a83a5001a00ec026822b1f220adc1fe86b302fe199430788ef0a7e276c1bb832521322cd606d8fe686ef2ca45938b2f062e33646db8af1189a0edc81c897506ee417c08349db8a7e04bc13a909910a642ec19248ef807622dc09788ef12ea31544be8b31155640e419283b5058a041a477c03b11de2c0c5a58c1d076a214c1bb837910061a1a477c03b1b420c5c81c8e9f064a0b141bd909906e60df44638f4f160e2d8a45bc3bb1f662d245a58db719b20c5c624832512ea0b141bd837d1e9d1c4659a8d24847321c411c88b685cf27cc2aa82e1814231ec6ca42398e7e21c44468bb3003634944ed889b113e32944ef89f11a461edc0408fc30dce1c5c3958ab716e214ac2ad8d1b1b72108c1738a2b1f061ecc355865502360b8411c8e4b0e222b1c5648b0b1706200c66c8da1062e39646298ad50bf6062437e844b0dca253447782c115362ea451e48ef9c7e25d4471887718590b861fe813d1f5e04241708ef08d57203449a813910a6363434f8c25183e171458a8e6704fa44042fd820f21c50b9e00d82e70caa20347c18139126a108c477801102b62c545888c55169a3a244878e568cab1aa4355865514550b9e2118871111a0b9c7c1838311df06cc6504383831e046c00d80810012002c008815f02aa1acc350860f07060b1c47782f1037607cc5758aef1ce22cb45a68329076611f41b7837106e612a2477c7c3031e34046688a9919d621a47f1834511de25d2680c34301b6082c5598b05048d3346481837b06e60df4434902f15322bfc1058aac8707063c04083831206243c5f28cfd174e16642eb8ceb0bf20d0c06d820b15622ec22ccc2f1037633441924383831e02041c18bb918aa17e42fd89750b3224a47f1886917562a6c2eb8a3d008a33465978af103e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dd45154adb841e1ee4713898895131e7c32f88d90c1923be477801b12c2276e531817c937738bc63e4989841e1ee412548ef92c222de532801a86ff09241bf82468caf1acc30285dd0bfa18047e686568d27298c00d46578cca1a4c306423b8b56195c11d47f1855e1c4400d47ab8ffa20344b08cde8f0727cc252473192c6292a396ca1b14951cae1fc81868e2329ec15647058be2365c3424703901a214c60d8c1f19b22f5412586850d06082c6e346ab9b72263c661869193ba08e650e82388b93263c4ee459d91da0d0c311447188e2076a2cdca7b14ce1afc66241a3893233ac0d18213088f1d245f1443d87123cb432941c993122f8c62e4021804210c443e9074833312cc02c83eb0505005609c880d01e61f1c0cc85390a7e005448a89350caa389434186110d2207241268b0519b22f2460d86530de6214a0e4c6f50dfa34620ccc139101a03cc3e381990b9209fc586821d19b2306412686f510a506663e380f3101a04e47b6820f041a06642cd90170f8e03cc0cc8703101a04e47b6820b041a111c178909905e61aac012820f0392246c1c48b431ce2369c5c7843d10a5066622382f105e61c0c35587c701e6203409c8f6d0416083436f8199049a2bfc5828cd91c4a2d0460d843709521eac429891b0d0a1d3473744478e061aac01287c701e6203409c8f6d041e0834223859d0332093457f8b0519b236dc5a08b8f07762b844a08b590952246c6164199804a20343e3819b0dea1bf40cc8853118e307c022803d1cce17cc77a47038d5600943e380f3101a04e47b6820f041a0bbc1858447171e2e345ca8cd9043a369c126827f10a61bd42ce46ab8f8e03cc40681391eda082c107820d122a24d435582ef07762d245a78cd91a2e2c4c126865304fe1bf42cd46ab926a245432a8db71506426474b46918272203407987c70a8a14e400a8915126a195471286850d221c6c2e688531cee12a2348c6e51c5e0b0c74b465598923a222e4c139101a1f1c13f8b11043a2f546278b8d183210dc429843d122a3a2221ec139101a1f1c0128a670afa29e4539843d1af5167609c880d01e61f1c132859b0776250c4a08935004a0724163891b07122d0c7388da7171e29cc429857d0e3a35ea0e4cc2d10d225340e4871d1c5e214c6d48ae08b3703cc3e38b49169e36dc66c8e711b4e2e3412688530e3a078c3728be315b606745f08015122a0e22264c7b50c221942223c345086e111c1d944378c2624ec34143c98b2622521c1c74118090df6299857d08a20eea185c4770a6615f2173c24d0496088c04f8af703362d9a07ec38101fa0eda12cca251bc2144211cc9990fca362c5118cc714f6347a0a6c20d1545013603e8cd71e2d01264e28894805f01240178d8b21e500be000801b009a27c4017804913ba29348128e4700010136024804d028f27745268a24809b0004877804c8093000400d8a7b0091035e4f7895b1495012600080490116277423a80d7094a334c87787e7164a28ac21b842108c6118412c84dd1a4a1f9c00d82390a42051c15a81090d9234bc3338c270c1e34dc49a8539027234cc2be4147803620d44cf889b11a60e94441814d01fe051c3488668829b08ac31b828b0cd2053463142399a4a02041b68239198109663f386af1f5508e600d841106da137412c8239133d096600d889b11a60e9412c88830cd232e431b80cf07ad0b866d2857c847304ac2088e1f0a7204ee7c083d881af012404589f31b2a27cc000801b1aee288a045cd8b15862c948778a2b144627cc6b0404993a2000402482e113e201367238d22809308e4000801b144627c4017ca7b1a4500764138d2280032ecc00089ef164a28942838f7512d2156c11c89dc80032ecc388802f1eea156c11c8a2313e21edc5d9802f0a0e34943888f750ab6320411c8a2313e2348c28b801b089a146426e873f0102000402a8027009237145a08c4f165a399c2fc85fb0b22022c4b1874312ce013443985c322120ef460d8c1919b20072045c01b16e21cac422837d19e20f541f88382809b02043a187f10f86214a024c01b004e1cfc28c8517190234940408d2300aa3dd42ad8239089a141c4b484dd160a307c02481b9037e06ec239898710e6220c045902f009a062c82f82450f7208344c1404da05e06ec0df808100aa113402688c7165e092c1ac87b920fe17ea045c0ed01b6035c4638a991faa0922024c5071eea146428b89690ab6349464082391a46006c0138049183e2c445778b0501021cfc0f9818f03160b9c04580d707e2220c09d42e78036009c39f85190a2e320469280811a4601547ba855b0472113428384dd05ce0fc409d887311060c2c5cd85a90bf62ec472c8e71189a0f541c18967138a0f0e818889487072dc4731872b108a0512185cdeb08fe1ee48728dbd015217047ad8967028a398a173c01b010201540b78ac715922c2c73883171cb2314c12a85fb0fe216a45b88b9b0ffa37ac429820d0f7209e408e90e48093307c5778b050e7e020402a84dd0bf22ee46f98b31009201340f982e708e61cc40eb8783001a3fd43828f5b07ae035c67883f085cf02042fc8baf1c4a2ee46f98bb11ce2006c4c3830b1106035c67883d507e23f342ff86690d6605ec307880d1cc6248c33e40d7847e33fc1be404d889a06e40df81bb08e6231c176832903c2) (q (ReplayFast.packedGroup 6 0x1c4e68f89ef1176006c511808d13321c4c6c889dc8f43347c4f78e851bfa292c42289cb0f3e288a319cd1f13de37846ea8977003635bc8468d4911fa288c73180c90f4218ca238c4012025076e23889cb19be292c39b846903b511c64ee8dab08e1290629c813904fd27d644089dc9373023405049ad849a0924056822291af3bb41ce48cf8e2234aa454c0431d711c4638882ae8c730b6431c4849849a092c05c8d428fcb28a451589f5071d1cae48688488d67164c3aa818f16d502365128de1011a108234acd991ee9035e06b8a7b0d2a263c4c58db910d51a5634a8ea714f6035c34a86b313321f92359c6b30e55075668181d48e573a9c66f469581ae1a544c7898b0e5621ae4b08b71151a414234ac69514f621ac4ee82a112d225844f98507188121ae4cc8f751362362c4e98a2513de27c44f988710fef1bb4210888515ba1f7e386844a8fa316542c9865a8f373c7468e847e8d2b274453d86948ee727cc6ca46958002035c34a879b10e61dcc39f80f30f8e24543e8892312ce1f7c6ca89f10f6e3bec4ba88c318963134629808119b239c468b8e591b4e2b74592902f04963c7432885f910a611343cc871f13051f7e0008a4114463bec15647d196e236e428982ad1df628aa3cdc77312c22dc466f89f10f6e3bec53d855b15b91dce4c7898b139a25845b8872b94f636e2016c96116e2337c6a589ef13e227cc2b888710dda11a401646e9939a3ddc3db469594f60a9a293c5270c95035e53d80d683ab354405040d790861ff400082ad054e035c0ea86950d6723044b040d7906e20f437687790966100c35989dd1b2232044f780d70b020282359ca4713323f6234ac001107a20dc3768779054e210c15687fd03aa23644d682a08bc728ec5124505826614141788fe48bc301a409981bb05e22a822efc4f70ae70634126452985861f42233ce2f16b21b942c68619215d11762a2847d037a0bbc22e42a198d225a44ee41d5a086020448a87c701e601544298f671836309460f859519b2345c4be8c4f1cce11fc3288ae712ea17e471788e7112221a2081c081092a232402ec3350651000600d810314f60002016c5df0e79000602e8009005a040c00086b303aa0a8218ac98f005d0a8600d8a6314ea0a84017882f131e1bb46dc82b9907a38b2150c8370dd6189c4f886a119be22a42f341d59bce040a02ec01b020629bc00d8103005a01741508faf03aa298c00d883d106e1bb446b882e8543040c00d82a114ea2d82150c6930205087e41e8837071e00ba0b9c755031e07e20b8c8310ee505063a48efc8207040c0be813d94e2006a081c05d0036040c01688d71b75040e00d817d14ee006c00081031f5e05f453887e70d6608d46918a651aa501760b9813d00ba05f209ec173054d017600d8a7500b90216233846f16e101766408173096604f4042829b055a100c000802d0d6621b443786290282040c7e6817103aa1a9402e85e1067a3ba462c841d083614a410f8ffb0dd232a210fc01b0b1e15cc537802e828318a40b98085055a0a6c00d84030d660ae468a8faf028241ac43784b3067a0c54233846f14c629bc06b413d805a05cc04282ad08061acc0848ca10e563ebc09e814105b6178c259833d0f36320418a846f1d9a0a8428b87f7043d178e00d8ef110da21bc4674085800200b43598771010a4052236c1070d320eca1eec1bb03ed05ce00d8a6502e508d631388250d4d075600086b3194a1a9c3548e83001d05ce72380010d6620c40b983dd1f5e05140a0817102f207542f186a10c4e18a434a823510d63f4418a846f08da1cf46394235906205cc00088710f3600e411a884b13721f9a34ac627003629dc69145e387ba05040168f651c8e30146a941d59c8e0a741ee817102823ebc15786b3180a075400d86670c4e1a546398a771ad9075623181d487bb391c41880010d663d24353862907ba3f342f18b8310e10f767238831194a1acc00086a70c523d2431383dd02e600b40c38caf113e179c39c87df1e2a1f9a657c6b31c8e20c40b98187194a000435386291e92189c1ee85e110961f7a652c0010d6604f4814417380021acc0b990290ee120be3bc802e8dd31ba4417472b82121caa650c14507ce061a000c01b000205f453289611707006c5328b8298f70c0c62eca9b10d11c66194832b05e610c400f87189863433c40f4c27841e2a8a602c01b176729c43f34b9596c22582000c01b14ea29bc5318a7b0002262c4b0404b809601446c04b83803629c453b8b61931600ba32cc35918a517f6236828a847708ec3d280d18b5e16b4007887111ea034215cc1870572100a049c4f716b5021e6dc8e84805b00b43598087185230c47e686650b5e17f47d786a4810f00b435980870126373432c409382ea024a302c1bb1b81021e01686b3003618147e6808716c230c2302c02d0d66006c3028faf02e616bc3328c2916c329d432c46058d66024c0c34333858a03b4199905e812700b435980930c0a3e3a477c27b0fe308cc0fa469b8bb21a8232dcbe31fc5195e0c681f4805b1acc0168faf0d36040c2d78664805b1acc47788831182195c5b0802d0cca18ac049860d003629d442d402d8fe21acc7e6865b010e3fa4306802d10952d8647788c10cae220c359801b0cc234bc31380c50126183453a8cce964b137427e8a2a95bb) (ReplayFast.packedGroup 6 0x1f3c3e688950b5217d25b4cf7514512d0e216824c959b01cc01185fa81c7008c0718388936b2ea42eb40b5816a394249fc5af0cc120ee4cc883b1b2924766318f9e8f5f1ebc51447a186aa1e82489c8db06a5154e2a98933126a27cc421855890af29bc01346c382a625647ca46b78c22185467145fd96a22fc41db8b3706a100d601a83a08ab3248c4998e848a8f006c5148a250e161fd22a0c91d1226006a16fc10f1d8d084600d839f0d860e6a0d1c7b30f9228a20cdc40d004d065e42b83528323064414f854714c6151c16f85191eea064414f85590a2e039c26e87b3032e0a5c6d8819b158e371466c8c1f0496214c104880b0b72054c2fe419b81ce08420cbc5190322145c0738197160a37146fa829701ce211c678819a832f151c0cb8ac30a32064414f851701ce13743d9824b049a0a5c4ff902f034608464238cf11a61068e7ba8db10a3206342268ac71b8a39c460f81a320f2214a0d1c5190a2e039c78e891b1212297c2c582110a820d040c680e71a56211c5a88ac51b6e2edc1d983b52056049449f89b50d6e068c67e49b5908e371460f8a2f10a5151e16f85191eea064414f8559089a145c0738a1f09ba1ecc6ca8fb51332248c53a8d8912ae04b414b816b1b622b1c5628dc519b236dc60f824b049a40bc8188aa1031a2f8c5ad8341098a0ee216fc197158614647ba8191053e113428b80e709ba1ecc16f88430a8e009c48a8df51e522b1c66c8e711a2e092c12683891e3a1324218809e8a8f064416f88430a320a7c0cb8ac30ffa145c0738547136a211c14b49b5853e1ecc6e28c1f10a636c414b45478e221b5469845079be637d216fc1971586064414f851714c61ff43d98a5f1a7e34ac03f8f171b8a307c429875b052d066e20286b71bfd065e28c8f7503220a7c50f86e70dd61fd400d819714c621020cbc01b0ab2298c4da8d948323141c15881910a2e1464073850701123dd42268513143e13743d9802505be11fc125824d088626242a38ac91b8a0c5c60f8a631b7225c437a8be30336065c5ad419b833601947af909a92e3214c3fe8a750fb1151e0b5816f024601c40cdca99118e066c37242df804a145c28c80e70a0e2c146e28ced0ac6298c4b38a751ee1064628b851901ce141c0448f75089a13743d987170dbe1b8c6638ac3004a245416f8b051b8a2f245a0816b032219441c388ed1e310b7e073847f049a0b7c5638e71071214a4162909a85bf110c073824d08fe3c5c0b5819100fe019484d8b69213214a45d1843d1686169c5e5886310ca0b7c32845078a0e1c5c2a38cc68a0f3dd422685190a2e039c26e87b308922c146e2854719da141a2a3c2b70a31141e7ba844d0a32145c07384dd0f661f9c6638717056211242838b050cc637145a08915159a211c78b83890936366403085468a0f039c2248b051b8a33c2224c47f04960934107844888df04ac03e8c2f02ce063c62843d5853e05f41ea8a2b1446162c7ba85810b122774692899908de23c447c80af07b10f56155829f02fa03541588cb913ba28ac511900509ba162c7ba85070b02266423780af07aa3b6c68f43d599e22b1c5858e7118a60f541ec892311e225d44b8866d122a32f6357886087ab23e41ea4cb98b1228aa304c2ed0c1132c6773904c995f37b4654c6b510c1329666f80a103eb20dc1c7403d83ea07e401e81cc86e30dc41b9865299430d0429683b8992f24243098650954320143a2885280db17140368aa098e70aa440c8c5990262f8a623c5171f513106295853b108622e46c48b708db7371436d4337866e1a5a61ecd6f1bf20e6c0188eec9803058c6234bdb848e063c125842f1545046653d8e9c822f045c0058118879304c41e44b0190ce363a11dc23b0d4d0c7e5e6831e95b70354580476b89d61daa16fc12b05bd0f364c783cc8f531ea46b047a1883e1e82544c80315b522960978d008d1f063c64b44f789ee3f2232ec68f1149071632e8a8880f301e40e244ab8dd612aa560c6c11ff1203e28b8c008d671f2c35947ab901e1eaa46bc12b14a1233e29c8d26910f0f8c560486f90de432a3c2c3eb1fb5158e06a8bda84bb1bac12e42358d5e08d201bc03700350d862b183608e23101470245b987e63e4a26cc3e5200510fe3578ed486bf30f400d41fb94d616e20dbc0b703f503360668886806b00d43c240f789b23b3a047c1b70e22100404180f7011e233c21f835f11ad10fe21f835f86be347a602c1ab087f10fc1cf4b6b86ae398a21fc43f0739266e17889928f43266c7588e62836f0abc0db84b50f421292592c3d9218e26c418947a194ce29cc28589f30e27276451243c981ba185434186810c9a204c1e4408b945236544e7808d011506de15682af14f606da319c83719bd07464f789f113e6349443886ed0842261c44f81d11a76290c23941c7805e26640468a22836f10041578295055a233c238880d14ce37546b88a731a9e006c3e38d1f12ee236c4f78de10c6614e409c87a10e2625fc4e589d70ef2337c24e90ab09ba132c210844d08d2081c0c08189036e004401a839d067e2c940e3820f04fa3dac1244b2589062b845c78b8d19b22af46db824d04920b2c1d980ad16a1071e09c85390f8e071c5868b1119b22d345478e92838f04e429c880d0f8e1cec5209101118e38bc0e38a8f0dca2d342c9874d16d5))) (q (q (ReplayFast.packedGroup 6 0x1d6c69280d1131e326c51240d19b620344754858e81a336c43ae875b1a4a034464d8a2881a336c453187b31d1636c44aa80870eba1d6c69288db116a1d443a289ef1b7228944bf8d9b13961de449a840d1496365414d8ccb02fe05e447987fd093a04e4332859101262bfc6248b271d1207b43418bd917a62c548808a0b17ce0dfc452827f0412083c2a280d10de600ec5ad9099091241020f6c139126a33945888bd5169a1a1415881ed06ea31ba0f6c1ed03de068a637c37f0b1a31ba672d10117ce3312049c139126a1d443a2821d1b6e38948808a0b0d0a1a0c1ba8cc5037a2f9c0498b07165d331613c8f2118df082c6e44be783d2079c0d140938e8a163422486f3012521fe48782c717ce3a221bac139126a036c0768bbf1d12312c66c887f01da036c09c8dc716a2083c1db837504912efe487837916a20eda4aac75d0eb6349428b896b12aa27bc1fe8de1145228946dc870b1396365415b849d21612cf60588622810f1d743ad8d25118236c459e8a630a2e25844f78f871bc228a45128dd1010e1c2c24e4b3d8eba1d6c6928db112d6035c15b89c38ac2210c546496b94c636c21b0c92d124e33f2027c04f1bf508461b083550421148e26485230ca51fee5cd85a683470a5c19581a306511fde03380730d6d1cce5538e9b0c26225238ecba116751c6e387817c8de71d443a28be28d1718942f1c18b0b19167e2c190828b3b1ae41fe817d1c2a29d42ce4225844a27722cec3fd0d7238540be89db14de255225ac1bf04f5107e23e8489020d0cee1dd84c3076d0ab61588297055a11f471742b18a7e33ea156c32b06520b1c16282ef1cae0a8e29f8e2e852f12247bf41c58c22204c34141a3858e3d52005c00b05590226044835281fb20646c940e381760d42044cb3d18f9002e14b82b1004a0a8c06a80890346002c34589c314c6346c071873f0f021edc03f89f102de371460f833b10a5038e00582b1052e0094531868b138612d407180fd12ce3dc441e88370dda1de42f189dc81fb038c1588297004a298c34589c3096a068c15180d50ac62b1c6e28b0b1a2e307c62981c5131627d407e8a3b038d0716071800b05620a5c0128a631a361a2c4e184b505460354044896312d628b4175884481c7002c1588297004a298c68d868b138612d40d182a301aa1ef47ba858f07ca038c2b18ac71b8a2c2c68b8c1f18a603f44b18b711d0a26c44f7887081fb2d84460891507063084496897481c7270c345800b05620a5c0128a631a3612d43de8f7505460354044896710d625ac742898b13e627c43fb400b852e0ac40128a75001500d6579860c80170a5c1588025015e03f40058a6f0629002e14b82b1004a29bc14b80af1b7203f407184b505620a8c06a8089004a145c6e8882f16c21dbc4b58d8b03a228a46be8d95198623d4399800b0eca1fec0e280348017002c07f82bc81fb038c25a82970562009415180d519da371460f80af03460224537851701fa16742cf841f13e626e43bc89cb13e6145c6ca849d1451167e21089990b3e1ef44fa89dd0ef212740e88a288b3f1cfc3db89f112e11676662898f13ba071c4d88d8b13de27c443886ed05c606bc22540fd81c6145c25a82970562009415180d519da371460f80af034636e4662898f13ba28740e340e3896a0a5c1588025054603546768b0b18a6371460f8ac51b6e08745638d171ce23364057812903460224537840d01fa245432886530a52038c2c7852b1b72263c2ce871b048e163410587c90b3e214c13f86f30e3a25345df8e890c491f261a289290771167e40686251e1a2f042cf85a11fc6395a38dc23304fa200c40489a28b3b39c466c824d07120624160844a81c739c414b82a301aa022429481a319b211fc26e8f75049a038c22686fd213503f614b82b1004a0a8c06a8089081a068c6768ac719b211fc53784b51b8a307c5628e251b6e39c4057812918a200bc2c78a1b09ba3dd47e08989088609542268971101a24d407e86830d0a0d142ce871b177e2a1a0d1c2b105461f2434587b3052e009467281a3145228ac3bc86ed14c627c20d1c1a305620a8c3e4868b0f8e0a5c0128f750b02298c396cb61005e26644b1872c8347068c15882a30f921a2c25a87b90f8e1ecc14b802501aa022409480af19da10345638ac51f5239c410e8e2509ba3dd47e08255089a203449a8e430d0a440468587250b9a09e4254820b120631ba685c7c30f721f1c7ea894d1c5e2efc161859d070133960d182b105461f2434587c30f721f1c3d98297004a03540448717129a2f8c5df8ce5158e2b145858e711b6e38946298d0b025202bc206896b1f522e5426e880d1602271412a8cfc9a170a5c15882a301aa022401287c90d1612d45318d1b12d6362c6a68eee83470ac415187c90d1612d43e387b3052e035404480250a2e34e480281a301361de4680876f1396074405783e51dce163a680c5171ba21bb405789f907ca3b9c7fe4ce582d605bc0388096923b17642ee891c99c708341224cd7824604746754cc58e7e214c53a87b7131e27c475681c70f551a8e35686a287170d541c5468b85621a2c14b4cb994c60092628c3151b71270e4e18296818f1a5c06383d897973d54434874f103244025dbcc531d112e8e27e866b0a8227144ba892d174a2fdc5cd8b37174611fc22183529747) (ReplayFast.packedGroup 6 0x1dea02ec933126a248c0058553012620c40be807b01aa04a40b28ac7158a2b2466c8d171b420c5c72c805d09761a6c48887cf0ca2194c274860f0ece1ad435386a10b7e17742f0815501521a2c3d18f3b0b4611f4670468b9246002c49a89330aa6024c0be807b01aa04a40b28ac71a2e01745648da1062e396425d869b0f9e2444328860f10621d9c35a86a70d4217740aa80a919b22b14497892910d23f8c37f8bc10d151d9e2a9809302fa035402e800b00f604a40b28ac719b22b246d083171cb212ec34d87cf09d2345c48886530ca22b144978929132a165c4348fe30ece17b43efd03915ce38ba3b3c5e10bf22a643a4861915291bfe35386a10b7e015c2f090d302a91a6e49989351062002c49186af0b320cd443087d51096362c6618f148b331abc6f4884b18521a6a25dca6900bb002c49189351266154c049817d00f6035409481651592396418b8da1106201743f386af10c20cd46f48ccf0ece27c43138cdf08d61a842ed89be866b1cfc49a86af00f624cc4188929124617ec2fc85bf0d423d24315862702aa348c01d84951e76040a02ec553126a24cc049817d01aa002c494805d09760cd44cc8d8b1eea331c1b3910f0dd912ee2a98093126a24cc0be80d500ba20c425d877b1b162d3225dc553012605f406a805d1342002c03d812902ca2b2452483171b421254464832b09761cfc667903903f227243c4818f10f6072225dc9350d6a24cc4188923169a1bac2ec84bb1f0a3d2202ec00b00f604a40b28ac91cb20c5c6d08933126a20c4494892319be2dc44f789f11b7201742cc83350d6a2d342ec8cb68b33263c150433580f604a40b28ac91cb236843af8495119226dc83886050669017649489350e7e348c6678495119241c4302805c81af27bc66f409394de1f7c4998935012614ac2cc8a7501ad166649a87df00021f1c00580870aa624bc494859d010227544298e1712e6200c3e88f670a4e17ec07780dd1772399c786862516621acc37f8bbd0f2621ec2cc8bf093ab02044978929126a309460f8b151662399c4b590710bf21e4c7f18005025e2eac7be85d6812724d43ef80011266248c53a80d713ae145c1fe8c690b1e275404949d781ae25a428b83fd0b1d23f64f98ffc8fbf002c15b855385360a7c47e8a7505c724cc49a88430ac215644f8855312462dc430b886b057225a44cc86ed1eea10842c7840d1a720b8c3ef48fd94de0a7a274c4e909a3083412541af8922123c23a84d113e227cc0e889f5131622144418d8b13321bb421081af0e2a287c22544d1892211d47c381f5136226644eb898b0ef2263c43886ed084220dc3178e8509a223f24ebc49108ea07d47c389d71d0a08e46618a7b169b331c65441c7838e2cae6638a2293af29ec41841f59f0e27740fa8cde83a327bc438889d13ba27d43bc898f03a11ba67c380d181a2340c65240a18ede1edc681883713e21ba405048eb84ee09ec09a88191a851e5e7ba89990ab6365236dc48f05c30b844ba442b93ae288a212cb5b013e126430a8e4c834f000c1628ce9013d042e38f804c80c71e543724017802e120c2438d2b14e2005e005848d0912005c14f8a6f1a55005e0058489091a10ac2128429082a108c0d3870f02163b9c155817d01d209345828b071b8a2f246418d2b1222286403186530ca2295c4ef88eb0f2e35944f6812b0c2a31e40b380171bc5042e387817d084a069c21481290db629bc08546db82520aac074824d0db62c1257ac3891e4e05aa0d3c7c5034d2b66308878b0c992a1633e8e9b0b8a4332505c5c50be90a063aa828093fb396418b8981064901e607880789373336468b824b0c9a1e64111496b80ee2a124aaca7900491fbe095812d12c61fba398cd8b0a56359c39848ad93de35bc6f08d49114b292c86383d91362266418948518ace27c4514883b0a21095e07282568ff7121423c8e2e8ebb24d41dc454f96aa2e142a743059a920c123adc92d124e30b23a8c0870eb61d74289426189c60982280cdeb0a011d164b08f868e6f2b640d240cb985a2e944a68b9b0f22032a389c51d1ba51bce7318ec90d5222b48644617931e262c2b3886a8bc733647388d170496417c1c486530ca221f42d3879920f9169607890188a2729ec69f43758002006c4b0801312bd0b7e1cf82df07350d764768617070a36f416287fa86232e845f185e30b4d024e1598969093e27cc04989cf1371096e4b482b307fa04241cf835d1a490946460896283cf3a141758dfd1089021e3ae8087093e36c476081e683db362c6ca41e78eb61d74692875d010e25a44b589fd15ea1c4a043cdb114de1d6c3ae8d25116a23047458db10e7e021c531851913de03444ee8093131e423447a8db91452163c6ca8d0304b60944153873709b6103421082bd08e6002418840d19332362c4e581d481272cac15040879d1636c44aa80870eba1d6c69288db0e7e034426e8f750a26113453189ef1b7226643de8a2d13ba3534491897f0ef228840498015108220ec37640938eba1d143a888510ffa42c409c83751d12024c3418bd117b23364555905f08862efc2244093921e1d6c3a8874501262bfc5938ac5089207b40d680d30b221b142ff409382721d6c3a88745043a024c8808cc50b4a079c5cd84f71bd50dd609c8c5518922c545988e2519ca1a0a068cdb10eba)) (q (ReplayFast.packedGroup 6 0x4c0e9817c802713dc0058013092a1d7c040801b00a618140d68cd1158a2b246db8da1062e39640fc832b1fee2b342188f3b0dfa16a45cd8ba10c1637ac7f18d3480a713dc0058013092a1d7c0408053025605b45648da1062e396457381f906560ca47fb8a01077a2b3479d86fd2125014e0e982d31a36014c3f384f70016004c24a875f01021abc4b3883105562dc443080d519e226843978787136e2b1c56486ef0e0e368418b8e5914920f1446481f720762a44825832b0bf227240dd820d058e0a340e48103023a0d243108ab089ef074c14f42d38036297400941d3803629d4009c0530016020400d82d3002600040e985b3054e1cb4017897f09ee05f40058139126a0204043880d19a209ac34f85c30ee627144ba890f185a2d64447d10119320ac23b9cc5518a62cc45558da7055a3f54429472d93b6006a2d9c01305350c364b489cf0ee5074e00980010036014c00580810a2e04241fe85bb1cfa021c160829b14c620346288c470b1e1ecc23a90bd10a5004e00d82d300a6002c04081d3061a0a7c00981ad025231445628ac910f636dc18b8935055a324c540430d83a6006c169805300160204043830d002606b40948cd118a22b145648b0b10f636dc18b8e5918a624d415882970bf617e44e2897516b221dc2e18c2c861b002c04382d30036074c206805301020b8c4ea8a63025a1584017831502da2b1c5628ac91b8a2c2c7388db71c4a368418b8e59183e314c1bb8925052e17ec2fc83bd138a25d443b85c319fa30b4572849916b2073425e8341067607dc0f98ffd08420c6479184dd143625c411f838083a70b4c029801b0a2e074c3f383c5013628a43bc829f0026340462889f30ed220b44b487bd0841074e00d82d300a6002c040808703a6004c0d68c51158a2b246e28b0b1c4a396460f8c530bf617e443d8935101a3a24721885310ee238437b878d1129074e1698053003627545318561062a37446c58841156e365447883a5114e27cc4b4842103a611ca169c05305a600041f8817d0036009c5318d1b16c2258c1758ffd13e6079a175cd1b0e5a3dd2169c0530036009c005808105d603540b78ac515922c2c10e8da1062e3964629830d0fce1a6c14b84d3025627143708931103a16cc4ba82d31c2217ec43b8c2d16b21c26106854304f91b865b089630dc116ce3aa801b010203540b78b0b18a627145648e59221204ac18b8ac51c4a08745638cd917f22944662870903c61632269c7e70d5e134c39f8d230bf6189c71844d38d5e1f9c4308ded0ef20f542d9895f09a51b8668d802f0b6b35546ab89f30ad5134e3f386af1b763fac4308fcf0cc237b42da898d09a6003a34dd0050a2e0f9404d82df1dce3352186c01b00a6009c00582b705d70aac02981718a321fcc00d802713aa298c68d882f16c20c544b181e705d627bc4f986ed117238e443889691a960c3461d4053803629a46f3817d1bce006c029800b02e2150414f81ad15922c2c6d083171cb2314c34d897482e3379c00d80530016020452381ad158e2b245858cd91b420c5c72c8c53124a1a6c4ba8a0f141a23fc48582ab01aa27fc125824d04161c643c981ef1e9e172c2fc4053803629a46f3817d1bce291c00580810036014c2a08a571a360aac06a84fd19e22b1c5648b0b19b239c472c8c53070e0e2412a8975058a248c5d18f090d5e20c455c817116e2015c0ce4053948e006c6f3800b01020aac06a8cf1158e2b246e28b0b19b2368418b8e5918a6014c57390390bf617e42df8a571a362ae41de9109179225d450486e10dee1bf44478246941319c433c892701aa28243358be3129a22545918ba910fa28f2504ca11141239cc5f1820f16f12f265078a0d0b352ae6357883112ce2c1c55c86a080a7002c5238de70556035400d8cf11616314c5648317158e33641f280810e7e1d243aa8a571a362c1c5df897512462f245f3832905da031c34b87f902ae25a4029858f1bde26642394be7801611d424481ef0b1e1374335814d04892f261f2800b089a11f46f783290b1e0bb43fc8968977f283c506866b0b3609342748be30bce06345ad4b078d5e20c44b38f0910c1291e6f3829e924b0bbc788403980361da45328a7117060c54469889f11361cf466f8b711a96267c4f984690ae100ae01580390c1920f668d8dfc8bdf2f1450c45e788fa0bd4194459b84960934335903285771ab433341db924a24ac616419d9362362c2f3418381d233c20a3c75101e61f1c27888531836309466c897d088611fc7b1408d801629ec53c90a9001629ec53c88370f6e20f43768779028e006c2898d8910861bbc3fe8a4b13422664511808d03aa1ecc38684f101e6274c68f8d2b0576236c2cd86bf07ea060c0bc8539040e06e40ed803b00b61a943078a470bde06745b3847f041a0d0463b8b0713ce2d8a2f7c00b01e613c470b87411836309460e872919b2345c598864d0bde30ca523c20f13123dac13d419d81e613c45f1819d171e336468b84431a8219320a3ca43148e051a5c2ca8d1a3d02b61268249015a13143ca809e93af063421381f890af29ec42b49d594f6298c5378a751267314443dc21f16c221aa40fc90d122a0b5a00fc431003e39d23d1cf230dfa376a3b3c2f100d20ca2345c07b01aa05922d1c27d04ee06fc40f44bb93de2d3466f846b137e) (ReplayFast.packedGroup 6 0x344c2c787ed1f45012e6f38037005205f201bc02900260fdc00580e7003601f401b80f5025240745628ac91b8a2c2c6db8e59183e314c02885170096061c3f38fa91f461d7c500858f1d1214ac1b4875c809700a400d80e7006e03d4028801307ee145c005807d203a2b146db812900c21f9c35783c510623e8c51488610b1e27cc383852b101e012a028c01b01ce00a4005807d006e40745858c53158a38945638cd90252014449a815f09ba145406a8e8901ce19ac00d80fd0052002c47f8a0d1792093400285c5031e3724340415f8052004c00d80e7001601f401b901d00a229a45628db7025203d41fb904d0a5636e43ae80ff85b2403a028c01b01ce00dc07a80290026018441887e100a237bc2c0899916e2230c1ba40518036039c01b80f510621abc014800b00fa40745628db70252004c1fb84b3209a14ac2aa8db905b2012e73e839b18c603fc19f836b076618a4176804b067900de014800b00fa039c00983f70036057c01b851700a204ac0b38dc5183e061c3f38205043f3e8c02c42058036057c52e80290a2e004c1fb85b31961061e0058087101a214c5318a750f663ea2028c0130052057c28b888707ee0c1c0a8820509b23bac66e8d6f067a014403087e7087e28a4502805882bf00a400983f70036379c0af8def14ae097453480130052126c2ab830707ee002c07388c313323fec5f98dce82bf006c014801314ae346c534904c81232d54799406193aa006a014c01b14ee01840098091027a22dc417802f062a391c36487e719823eec34c83951ad2273401486ec821f181c6e5409180c2042400983f90002039c00d810f14e2299453d802f0d921f9c2ff8fed02be02440c3410f8026006c5388a65170629ec2d984a080c3006c53b801b01ce004c14680f5025214e45388a7b1f76018408786f100fa05b470f8ac5161636dc7128c530f92087c49a875d19420d0c3fd8bc31d12243c1bc88690b861a0455388130c45087e10f8b950cce274466f46f180360a3403080e701ea004c538831514f63eec3f3802f105e0a944e583950d3328a4265836c8ccf1f9c10f8cbc821f004c7dd87e71b3d018600d80e7051a03d40098a71062a29ec7dd87e7005e20bc29c8129006e043c6768a29126a2b1c5628ac91b8a1374290850b19b208746db8e251cb22e4c66984210eba03f41be857d13320e5423482b500c118864a68b59031e338a1b4c8e306d217ea030c12907761dfc64088db00c210a41069101048a092c13b88130df622a2214cc8111b63764214824d048a083c05b8351166e2d9c37b86f11199018609483bb00c2019c03982070312091410680b71146218c34c428d8026006c09e8a65170638ec14644a183a600ba184cbab0bad06ce4b183e31a9212840ab83570192031c1848d9910e2319421040e78366039c14d43cd95362a641a18053076e1a042e1830083670f34073c0e7053e006c53b81b286d321dc1b4440f910243ba0f6c5c10be106ce0738013003629c4532882f005e0c542b38fbb13960e52073c01b14ea006c2da8e47001601f4043840f03da004c53789d5036604b449a80e702da2b1c5648dc51616336472c8c1f18a640bc818860592ea17e44e2890f112906ce28b81b28b6b215c00d44d582a6259c421856f0d2e398c1848d99084227cc26a8c0714a516ce28e89f689ef295c00d440f89ee0a421e6ce47053907b61e6829f003629d41e684dd0026006c5378a63105e00bc2b083d3081e2b0c4de81ec881f3eec51441b380160fdc8268ecd1e0212b404d87ed03650f3600d8a7709ee13d472387e709ba004c00d8a2914ca3eea087c7e70d5e36ec7f5810f2089033e22b854e807324a449788688027006c0098a77007102ce08383b68073006c0098039016600045388a65170629ec417802f062a1f9c36482af1982074c2478081027214e449a8fb305e6033c36d857d171a2e446db83170eba0c3c471837310f20da66158920819f000426e84f1021228a42ff866713de27c44458637019e0e8218ccb61051b00bc18a81d283a31e0c0e840b38072006c009807f016629945c18a7b005e0c540e9901d02522b1c5628ac91b8a2c2c10e8db71c4a0c5c72c8b9318a60a344ba83350a720c2c2be8ae11c7e0eec247836911c60bcc18c82f1079a03f456782a501aa1d3c5fd886910ee17ec54e86f50ec50f3600d8b95035d0cd62bb857b06560ca42168e3f10f2238c25f8f54851b006c03f80390166004c5328b8314f600bc18a81d3203a2b2472c83171b421f9c49a821f0d5e218419a877e83a735244b185b48207263c4f98d49079903b6260878f154500e6009801b051a004c08185b30102123c00d8a7114ca29ec18a81d301da1f9c2078935025a05b45628ac91b8a2c2c6db8da1062e39645c98c53204205cc18791091d120b0443c86050afa14b401c87891306214201cc01b002629c45328a7b106a20bc3768d8b0071181626e857709e20e6c19f8e3e8b67004c27bc01b14f60a4a169ca9106510a3653d829c8207040c14c41d3862a159c43d41c994ca03b2081c01b14f6004a076c82f16c200bc2b780ed07a6258c50d8e8481db20bc5b0802f0ade0f4c4b18e85137a40d2059c01b14e2004a058cceb213203b41c440ab80a61a0c05980ab070d014e05880bb070d008e18b8e5915520c9401185f48027)))) (q (q (ReplayFast.packedGroup 6 0x391c3bd813d105e036a073c8d9139a0a22025c04b01ce0ad4030801b14f6004c3bd86c10fd2218441688270dda29c441740e780360184009878114e220bc53d86c101b71f9c806404b803629ec030801300361b043bd8bb3009501860308693116e05f2030c8b7006e006c0578d82806f004c03080db006e346c07382511e11039e03080db002600dc3bd8d1b160e057c155800b0d8237a441688271582039c67a81131f9e027430688b50bd1044e0308013006e089a073c06101b600dc00986c11bd2209c5608d1b07ca17fc6318d2512ba35bc863403780c2004c06d82ab006e057c06a800b0ef61b0400d84f70fce37a43fe8171005201ec0e48ded025624c47108e9b154e2b1c5628ac9161616fc10e831718a6039c7e7809d0c1a16442d78205022625d44e2829702b602a448781c11b8e0e5c67540e781b6002c0af84f7005201ec01b806100260aac00d86c10fce37a40e48ded01aa1ff40734205858a062c54e41c9802601843f380db0ef616ac3bc83d482e301843f380db07ca145c34d809b1961057e06d806102f9039e09589311d863a6a06dc8b7027a018418c4091966e0d4a030c01b1c8e01841f88a6f14c6346c1758b61005e163c7fe8963139e31a2030ce47001600dc15b8e47003629bc0b840378b6a00dc14f404b906a218201bc01b14e20722014ccf50027006c0738029001600dc03080910026036c025817d126a04e43af807d203a09ac5628ac9161636dc6d08e591492314c1588a011d122714487886917ca31847a28e2f135e12340fc84331391012e014800b00261d7c00d804b01221f9c01b806101ce0004357807d02520aac80e8ac515922c2c6db8da11cb2314c81d8ff70bf216440af82b112ea243c48186610bfe18ac08980111e8a02ce71788690b962264059415f8052002c000807d00261d7c0738061203a2b2472c85f90b7e3fdc2c880910096036c15588310d5e1f9c01b89230d521a8431581551f9e1a32009c0db009602443f38029002620bc6288fbb072a26645b440db80c200a407380af0e59024600d8a7500961a4c017802918a2004c259893302be100c2c78a2101ce2034030801b126a04e4005808701b602446248c4d1c4a396434185fb0c1e164433081810cd102460148693009624cc073880d0016021c0308139003624d406d869f0b8a170c62880130966057c201858f1eea113426e82a7006e3a244e2890f19fa2f9458f8301040a1a0c59a8bd117a638946758cd91cb2306482f9031012108160148693009624cc2e18cfd1782171462880130966057c201858f09ba039c03082a7003624d409c800b010e00dc10288950c462cf43e180030e05081681887b90c3a306c6758cd920bd036e014804b0d26314400984b31266057c201858f1eea113426e80e700c20a9c406801b126a04e40058087006e01dc03580db189631546248c531ce22aac7128da706ee1a0c342885320623f542e187c315320f345f1861f1fb9036e014800b00d601dc07380610d26012c499815f054e203400d89350272021c01b8e89138a243c06d8bd91c4a2c5460c885320621f0c44a87050b522e6c6de860b037e424206dc029001601ac03b86930096314400984b31266057c201858f09ba039c03082a7101a006c49a8139010e00dc34186850b8633f467580db0c3a1c0c3e1889482bf039c4068061003624d4014800b010e00dc03e901d158a2b246e28b0b1c4a396460f8c531c86214c3c680918bf61bdc302406180520244030817c8123004c014804b006e002c073801b00fa01843f382ab01aa33c45638ac515922c2c66c8e71043a38946d08e5918a6057c09582050ebe40ec500910914ba17e44e2809112ea243c7d18c2d00b213747ba844d089218843c5878d1c850246005875f07d6248c33c8e1112e602443c280590a962e7a048c00b08ea337482584bd0122056a102c0e702be04ac009802900c2012c155800b003603546788b0b18a62b14712821d158e33641f586e112622fe446b80fd0b861714073881d003624c401b80290016004c4e28975121e33f45e082050a56150c2a4904d0d1e13742c689eb0489081603790b282bf004c014806100960aac005803701ce03546788ac91cb21f9c1f586af02be3fdc2c8822d040a346c4b38d6513e633743c2813a840b006c52e815e830f335c0ad415f80c200a402582ab001600dc07380d519e22b2472c807d09a5018600d80290096004c5318a7505d612cc02c405199d60d82025c0290096379c0be404b806e1504014800b01ce006c03e804b203a2c2c6298e8909ee379c01480e7001601f4025901d158e336401b85410556035427e866b003600dc0738029001601f480e8ac71ce20aac06a8389070e3c7400986af1616314c4ba807d203a2b2472c8da102520eac02885fb159a21f401c8b1d13ae0b52028c83100fa1cfc3a4875510c230c43d98ada809713dc00d80370052002c03e80e70a82004c1f58d1b14de0aac06a816f1616314c534804b12ea04ac2a084fd01aa01f40b78ac71ce20e1c19f838919b219ac5648e59158a087449190c71cc644240ab80a900a21d543e682630b3501464938b6717c62cdc1b0835305a208342618a02809700a468d801307d6259c4188ab91f9606745b840378052004c00d83f7006e042402585170b7632ec7078a631b72) (q (ReplayFast.packedGroup 6 0x12e7e7809d182100d63f08028805f00d4000822d029204f4009802f199e20943ea819f00963f3c0a74149805e04f40098ccf0faa189c146802f027a004c66788250faa067c04c860315e61a8a01bc18d048900d6009813d0d8200bc66787d5104a067c3138171127e0522017c013027a1b0401782ad109620ac2ec86d11f4200d401b8ed2806b004c09e86c10cbe00d2156c02f002604f436082ad190e37b215dc38707120b440fe42ad802604f43608860832f08341058196851b04f40098fd312be30420d9c4e109da2d52025c627027a1f5400080130d82318c2ee843f0d42012c0d9428995e630420a7d0d1029d096e08e80a2829f04f40098ccf0faa067c31386c1029d08ee52e8028833f004c09e819e845b073c09e82aa844f04f400080af106108164308367199d079e009813d0d8216b42ff41cf803629dc01441c98d8217fa0cfc19f199d070672e868283673f4c4b0417180261ab40a7c6a7029e36020afc6eb045625ea0a7c69d0cb904f600d8a750051044e462896281cf440471740db83660c1201fcba9185a1754471803f008e05b471e83b680c30d5c47d863680970544057814e806f004c3568001057619942d585af0b5a257c0578839029236042ed85dd047500be0098c448053004c00d803700c2012c005802f0d820a7c155817d025200a43458b0b18a6036c07386f9105e1f9c8058de881cf004c01786c10096018407387e71ba220b46f440e781ce236c0098d2481cf006c017804b02fa0aac01b800b053e00a402e80db02521a2c5858c5315920c5c5638cd9158a01ec06a892512ea283c506890b13fe09340c78719177e3d3c2e785e081b7012c017829f00260184418859911820dd2017c0610096002c01b80130036021c07380010d8a24d46f3802f12fe036c14d880d0272044c014815f09ba3dd450d8a21089a1e5c447817111b21e9c09e866101a63f342c8803b03822f445ec8e2517ae39c44be8aab0caa095448181cf040a40e47aa81c8838307046f38061005e057c00980e70d8a28840258a1b0f2e05c446c87a70cc2164409e80d30f1200dc00d8001126a036c005829b101a04e4089888f1eea113426e802912fe021c43f805516b638bc5e081e7101a1a0c34288690c4617340018fd50e0507066f38061005e057c00980e70d8a28840258a1b0f2e05c446c87a70cc2164409e80d31eea113426e8029022625fc01b801b000224d443f81c103cf219c4818fc48383012c005802900ea039c0008037002601846f3802f053604e4406801b126a1a0c0af8a2102e2286c3cb88d90f4e04f47e6803b01a61e2426e80db2002082c0e08b49169e3364589824503be12c20e0c113006e004c0b888d90f12039c6f38061005e057c510804b14361e5c3d3813d1f9a00ec005802900ea000414d8139101a006c49a868320020d0c34280db111e13744bf81c1076e06fc7aa831d063612c40c68b13157505c601b801b01ce000449a80db0096002c00980611bce00bc628829b101a04e4089888f02be3dd44cc8a1b1496127c2268a2109ba00a44bf86c5010e3fcc69788db11e6034c7e686610076164443f817117a22f647128bd71ce22aac32a81cf00aa08147aa8ea2839f04e449a80751cae07241d3831b0701072609c8935076e3a8c1b9841f031a2aea0b8c0db0096002c04380e70002004c0308de7005e314414d880d003605c442987c3206225fc01b80290226057c7ba849f0d8a28844cc8a1b14963fcc47986610b2221fc46d89350272223c22684dd0d0a07244c18055216d0726025800b005201d40738001006e004c0308de7005e314414d8139101a006c49a86830d0a25fc089815f1eea127c3628a211332286c5258ff311e619842c8887f1a5e3f3401d88db089a137406d81c9037e17342588869162638bc0c682c309122aea0e4c0e7000200dc00980610096379c0178c51053604e4406801b126a1a0c342800b010e036c0b88853206225fc014811302be3dd424f86c51442266450d8a4b1fe623cc330859110fe34bc06988db089a13740e0855f1a1505c600d80611bce00bc4bf80370052012c089815f1eea127c00980e700021b145108c511332286c5258ff311e619842c8887f1a5e3f3401d80d311b6113426e829b0272203400580db126a021c60d8c25183e33647388b1517aa440434181711a1606fc2588075040905c64c4905f0e05057e0308de7005e2764014801b006e044c0738001002601840258de7005e314414d8139101a002c06d8935010e057c3d987db158626f442988d90e2e362c0f38c1b184a307c6be8cd9162a2cc45558bd5189e236c88086850d063a24487817103820ab45e18b0110d10706014801b006e044c07380010026012c14d8139126a002c03480751cde42d48004171841e3c841bf8d9d03761a3a0afc0131bce34940308eb28227012c0308de718a2039c00983fd0a2e096c2c740e78096002c6f380db02260adc073413d8026073c33440e780960184628802f105e00dc009801b07a60c3407387bd1eea33d4206858e8227036c01b80610096379c499812d18a200bc417800b010e004c6e887170eda33d403d816d158a2b246e2821d1b42307c81c8113101a38448808fd710a5044e6c583d3156e0c343b08d9481b7379c3f9804b0a32018400987b080970184009804b0d8a) (ReplayFast.packedGroup 6 0x7dc79187250be506ae45981aa85d7000426f84eb0ed62d545ac8107158a2c7c87c8db719dd035e42080d6845b00045ac8b19071217ec4b5859505a9035600980d5045a0a4c1838577055b0a64000853b106a14b4299852b01d201f46788ac7158a2b2466c8e251b423964538857902e60ab44b9890d122a240418a82eb16b238bc6168319151a320218cc00100fa04b488485c30dca184434042eb831a3eec12687b314510ab600080e919e22c2c6298ac91cb22b1c68b807d05d638bc15642eb800203a46788b0b18a6108c1758974860f000414980e9045a0354009819f09ba13d427684e1053201f46788ac7158a2b24532857b1a2e36dc7128da11cb220d40b9825912e62434144861706310a26000807d025a44241dd8bcf1816289c0fb861115b217b43404259833e299427a84f105120c1c22688350c2e3eec12c4307800203a46788b0b18a62b2472c8ac71a2e13b4270807d051b3824717828c833f0a640008a65106a29c41838973121a2454480819f0c2e0c5418ccfbb14490c5641a851d0a163eec2b387d90841067e00080e919e237145c9857d159239645628e251b6e2b1c66c807d14ca04b43ae9109061a131c12582670f76067a186c479090a1fec5ac88691672170c0718680860f00040748cf11b8a2e4c2be8b0b18a62b2472c8ac71a2e39c403e8a65106a29c4144861712ea248c16f8f1d05d614747dd8eae85d720d47dd85670ab10b7e23c84850ff60ab65ad828d800225d401c872b0b2a1eec3e584470bf50a2600080e919e208ee5858bb6846b00045628e25158e345c4348613086e193c32886810e3e2082116ca7701ab035469542278ed2348c66389f11aaa39144a741c9800201f4074817314fa322c6488b55031a091412681f90f1e111a0dacd8b198e40d206ac0d50026072463680a7052613c414c82130a5614ec0da42138052124c70e41c98002004c0e480eb052613c46fa82130a6614b414c81e78926079a109c00101d637d46e28b93159239645628db7158e39c4278812d0afa121c4e3847b0426019c039810707720ecc1c3893b12820c0448d8c5c8427000450085fb0bf216542cb85930b8217147478107029e11b449d8ab1042601820e4c00101aa004c1fd815d052603a46fa8dc5172622cc0d584dd0a1610840e4844d0afa14b414c81e780022b246d08ac51c4a2b1c66c80e9025a01f43af903b02e607dc7178b5515be079c37281cd0c221eec2e290570cfd079e56481cf9cb244220e4c493053106ae65d839f1cfa21c447c88e4833f289c399414f87720eec70c839080c300042ca85931d19004e0098061027a215c14f413d800215741f580eb1a5604f414f819f0b1e3dd46cc814f0b71067e0008291053e1f1c0058d2b0ebe157466e819f10a61ff452f895713e63a120cfc00b00fa0fac6128df302ce046c4a989770b3d053e36a8952827b29ac14f406180c2215c0a788c3027a018453281518ade20d44b18524829f29dc030413d94e201860098d2b045e236c0308e3b053104264f78aae81ab07ec695406180020fbc03e802909261d7c564804d1b42396452481f70bf6011439285950b2607ec70580350b86298426a403599fa2e945728c57039a104c22d8e0c805f014c1a94029800201f478b4013802600a401383e31c1e1194210802f073a35bc53b8c80805f36640d583e305ba0b6c2ba8ff107ae258c4af8d6f0cd900a600980291ade217a014c3e3073a0b6c1978575180a0f5a00dc16700022b1c5648d171b4230846828f3c802733341f18b88800304f40e7817d039e002c0148013092a006c0178061000204f414f8139126a08b42b1807b158a2b245858db7062e314c15889c50345004e0e7813d02fa006c01781cf027a0a7c07a80d50002006c017822d027a004c0e78035053e158c5628e2502721f9c49a86c10c1e1a0c3fe8861199e18b428440d5827a00d43f380130d8200a433085ad158227c482a4061839e04f40098035053e1f9c01780010d82006c2dd8517021228a407a89ef13e22b04882402f827a00bc0e7817c80970bb41f0402f80960004009813d0d82073c01a87e7005e162c51489ef13e22b04365402f800208b40a7802f0052054402581cf001603544db82ed027a00d43f380130d8201847e7817112ba258c2d68661081e1ac20b8cd1b02e1018609e80350fce012c0f3896300c1054609e80350fce012c00981cf0d820fac0a889630b5a079c7d186610f0a3f44062809882a3012c0a781cf07d600bc68d8001045a01847e7815102e33d7477141518096073c01a83310f09018609e804b039e004c01a87e71a36355456081c8805f04f401a87e70096073c00080130d820f1428b83e5005e28a416f89f115820184330414f827a073c14f414991aa28a2017c13d0fce004c28b802f145223c4284404b8476006a017c01307c60c1c2848d6f07b2155c7738def1bad0006009813d0d82006c00081cf005e00d43f3829f044e03d40a7886112c24024667402f827a00d4017883112ce053a017c13d006a1f9c00986c1005e336c4af85ad207d00be0a4813d039e00bc0058001045a004c0258035027a1f9c0098fac829f04f43f380130d822184667819f051208d20a4c13d006a1f9c0e7802f00261b041f283c50b76145c16f8c63123a28a46b7835502a210fc6678a0512dd))) (q (q (ReplayFast.packedGroup 6 0x1ec0b78dc5172615f4295817121d22aba0b8c2b5001d044e4ab8d851062044c24d82b50efa2d342ec8f4907964042086ca77001f077404c80e90016043424a807b004e05bc4db8ac905da368418b88c90656003c3d985570b3e043400580e900f605bc5858c531a36126c5f1809d0a2e05c4086800b01d201ec0b78b0b18a6346c24d8be3013a145c1f282c10c01027620f82c706c225d2007c099001601ec24a80e902de2b2418b832b158e3364007818d1685003e0ee80e90132002c086807b004e05bc5638cd91a2e2b246d08b0b18a6125418b832b1a36126c1888517058226dc176800f10ba02740b8cecb12c5027628b83e502e1003e04c81dd021a002c07489b700f612540b78ac9062e0cac0138ac719b2345c6d08b0b18a6346c24d83110a2e0f9409582c1158a389417686391246258c4ba8873110210cc73e839b145607fc04e835710b623442a3800e8c73145c1f28d1b09360434300c02702e305c40ff8e7c8a8f00442df864d0d022c5c58d850b174a0be46754311892a232420f847f058e0eac1eb897506c2142c18887571ec5126e4b380c483bb297c53081dd091702bc14f411182222a2a0eeca5f14ba298408641139b0a25640a98c6d0d5217643008b4c8133026469840ff880a163c64f849b0a8e122c6ca409981d229d453b8a5d022602643d981dd083e0fdc28b86391f4637d42c78ac51b6e03fa0eec0990f66044c53b8a5d14ea03a40ee823b847637d20eec8310c7216040ee46398d6a20c41024099822629dc53a8099053e087e28b841f01d233b43cd8ac719b239c468b837507ad02660898a5d14ee29d4074821f083e030c1fb81ff053e33b48688ac5013236dc07f858f094e3e8c3f188c51a2503fe1fb852b1b7203fc19845098b1e33747d189f31bfa331a25fc53f097e0cc210fca7714ea0a7c08980e919da2b1c5858d1718a60eac3078e8914ba29d436c88310d6a1a842ec85db09761422089ca7714ba29d40748393004e0fac20f813b0ac62b1c73884d70f66087c26e8f75070e366419f8113173d135e53b8a5d0726009c53a813b0ac62c2c6298ac71a2e39c466c841f01d211fc1eb83750db2135a255c4ab199d144628e85108ba30f8c2e840c590621ad45468d55018904ee1f58d1b1062259c6b28a8d09ae27cc34a813a89af016466e89f3107a331c514432d87360b6c1968edd02290e4e28b8b8b07d6346c02c8cdd06aa27cc1c989631e7e0a1a062cccf078a17645a640c38a2e0fdc7078e7d073e36e447284d71dc9026628b83f70d6a20c431c8099018603141c989610d4d18e60b081dd951a14220b0c3f71b72156c2c18638802f07740b04001802e00020a3c1470001193e3d680008c9b207c000425784ae0002212c4250001192e4dc80008bc7178c00040cb8196000203cc07900010d761ae80008a47148c00041c5838a0002324c96b0001060e0c180008b4b169400045278a4e00021b8c3710001191e83880008c8b1cac00046438fa20002320c6b3000118fe35b80008c7b31cc000446788ce000231dcc97000107fe0ff8000893b12740004117822e00021e4c3c9000111be23780008c6f1f0400044c989920002133c267000118d654a80008c5b32fc0004437886e0002166c2cd000118ae5b98000863f0c7c000443d887a000200ac01500010136026800082d305a40004327864e0002172c2e5000118a64ca80008c4f269400043bf877e0002311c9170001188641480008c3f3c6c000461d976a000227cc4f90001186e78b80008c333c0c00046159df60002309cd7f0001184677980008c0f3d1c00046059e7a0002301cf67000117fe31a8000822b0454000416182c200022fbc6dd000117a667980008bab1b5c00045cf8daa00022e6cc21000115a62b4800087470e8c00045cb9d1e0002154c2a9000116f674080008b772f3c00045b5985e00022d7c63d000116b6324800081d303a400040eb81d600022d5c645000116a632080008b43191c000459f8f9600022c9c593000116663df80008b2f18fc00045958c7600022bac6430001156630880008aaf1eec000454b8f6a000206fc0df0001037606e80008a931864000450b8c2a000206cc0d9000113de2ca800089b3186c00044d58c260002078c0f1000103be077800081cb039400044d38b2e0002258c5a1000103ce079800089431f14000448d8f8e0002236c91b0001116e4868000888f2414000443f92120002219c9010001107e48a8000881f192c000440d8c9a00021f0c64f00010f5e3298000879b1f3c00043c5996e00021d5c65100010e9e6a08000872f16f40004391922200021bfc7f5000104264ab8109045d00c6000811707f60dfc7f88575045e00c4659437f8002045c1fd895119f20e4a1bcc9a30bf50dde000861110223a6a1b4c0010fee2254340431d8b82205c55340138002004c06a800b063a021c14880e90f8e0da453a8a6f14c633c42b08ac71b8a2c2c68b8c1f18a6214c1b589150ca2194c3c8810b92ea000408587d086eb13747ba8389049a1134010436b87ee145c82643699a56000406a8405063a07ec52f8e050daa270c117431d853e035606a8a7b06390cc6096875c865f01f43a881f8863b38cc06a4315800201f426f84eb0ed637ac5aa8ac915a22b7c6d08e590ea207e40fb83071e4617dc0e6430783f2) (ReplayFast.packedGroup 6 0x294004839119ea01ec02e8d7502dd02965378a71055602fc0758a7100160e441e684fd056602944238333158e33647388d17049a092c1c3825507ae18ec0c784c7016e0d4c38e85a6856702fc27e8a7100160f34075800914de0e4414f8cf5108e2b1c66c8e711a2e13a433583870afe0eaa05fc19114e2346c0048a6f0ef6002c1c882ab19ea03a41e6829f00f605bc5638cd91a2e13a41d5860f073204ac05f84dd056637bc126844d0f7a06343fe841915b62e1c2a640bf801206445388a6f055603a41c883cd19ea002c03d816f158e345c1d5860f07320a7c1f28d1b0b1e25a41aa80bf073d0e6667a83e51a36259c41886b50d422dc460a85db13320c4c6f787f91ff906465318a65091629945318191044b03a4155419194ca002c0048cf500f605bc5858c530732107c0c8893112e906461cc841f14ca295c0048a630ef633d4005807b02de2b1c68b8e710d6a176426e81910b02162c2c48387195e2184460833f0ef2257c11283d88bb31ad420f8d2519b619343d98cc710aa0eac2ec860f0d4119363bd910f195d0e665328a57004e00245318cf5001601ec0b78ac51c4a08745638cd905560e64498881d02562fe40e2850b0c9a14ac7738b5d04fa108c0de81bb037e083420c84671a862df42cf84ff0499193652b8a6314ca0e641f280090556145c67a80271ffa18e623280bf83fe1e8405f815687330e6415540d18e8a2584068460d8a222892300d0851a4916166c5825116e1151e6c58d5a8a471dec41886b510c22d343eb85d9118225843a289ef07890486090850b0cfd13360ae8f0120990e660048cf50a2e0f946928cdb1ade30f41cf839b03fe21bc1cc44bb89e60e2217dc83105720bec430431189ba13f41fb904c814b33d4004c00914da29ac0fd8a5514d2002c3318d851a62125403d8129014a03ac7978ac7159233647388da1062e3c9477f82ab1192044c4d9428582962daa11ac20b04cd086649384d50d01081631f82f90b9502462a08e711a2e13e41c383e10832014c26a809082cb095c5ad40a587fe4042038c2d7064100260048071046a059453c8a611b0a08140529010840b1fac29090e9145107764f78e8482cb08d4038800914f2298469887eb1b0a1244152829313ca01ec0ee80eb02ca2b145648dc5043a368418b8b9311920a142be8bfd09ba081426f87fd201609fc13e86ef037606f41888b5b04322f8a142c23500e229e46988491001236143f582a500f629844f280eb052607740b28ac9062e3bfc6d088c9158a38944ab852b0a6a14bc1428d55199e218480586ef15160a5c4db88db17fe2d6c6168be311260712255c121024e378a24dcb23060511163a8807b03f110763a881f6872f0e0421f83528623124426f90fe850b14ac29e849a846b29dc03841dd823604ac21a88310d6a3d2435388610bb612aa088c45b086633f2062c71903f101c600482ab00e20266012829080e30024007ca75055500260048a79001d00fe21983aa801f002424681dd013203a40058087092a01ec53a8071004a158455a816f158e2b145648dc51a2e38946d08317183e044c0fc8f2510a6062c391800f124636244a7812d206221cc4a685230b9600fc340407183ba03a404c8009091a002c53a89571a3601ec043816f1b8a307c429800f8ffa41ba004c1dd013203a400780710922002453b829900f603140968df5158e2b145648dc519b236dc7128da1062e2e4c0898f250222248c4a7902110e605c42be852d046a135421b86810e3e289c2ab9056846b3c945f28c2d15be2d6481c818d0e9607c43b381cc82e303a46fa8ac51c4a04b427684e116b238bc616823509aa10dc340871f007d0446074809903ba003c038800914ee36140628df5158e0a6403d849115920c5c0888da10226345c66c812d106a2a2c45889b70ece425446d89ef155e337c235852b0ace14444df8e1f084628a438b84e11eaa1ecc2338f3b081904462059010818b361441a8d89018a0a14086ce99151622c42ec84ba801302640388491001e077407481290a7229dc0048df5158a37146db8b930afa13b4270810d1246253c81083bb077221cc71782f31eaa238c11a410d89ba2a2c45e89ef16a628a43f18cc7201626746fe846b083a15c2004cd851b1220c415a877d169a1b9c37585d91e921a841e280c910da1d940aa860d00120e5a038c29f0132003c0328d850222002c0ee9011021a01c2089c18f0eae07e2086c0e902523cbc564831700f61254545832921f61d9c84a832b099a236c1638b51020e142c54b40719b1216140624065801601ec24a80e900ba05bc4db8ac715922c2c17882ef05e633646d0831718a625d422d841f08661c646168cfd03f207c457187570e9607345f1820f0aae091a007c1dd013203a40078491021a361408989e509e205c43be82990256158c5638ac51592371466c8e711a2e389418b8b930afa14d4297831100e201941e587b30b3e21843fe84450586426c86b444586460e2421f846d0b2e31ec44986828797092c221863b2132065c1c043118ac62b2418b8ac51c4a2b1c68b8cd902561df46c280e906221ecc2cf88610ffa43ec194832b099a2d6484d82c7048a231c17c8047185a2a9c473867e8623110c31d90fb06520cac5ac82c7088a42620b8c00f03ba04346c289e509e20264248895701d2)) (q (ReplayFast.packedGroup 6 0x243af807d012a05bc4db8ac91b420c5c72c8ae703f207dc19586c71cc206ec21883031e462b4c58f409581ce1254004875f00fa02540b789b7159237146d083171cb22e4c573903b20960cac3238a911aba339a04ac0e7092a00243af807d000e0fcc09d812b00ca059c5638ac5159237cc66c821d1c4a368472c8ae7207605cc82588c90c8e098c50085cb118e05844ab81dd1a1208ec23f89b70aae0254181423b9a36145c2c7885d10b240145b8889d0bd50586004875f209601f481d812b103a05842a1815a8277256435d8d0881cf001c4aa800707de00243af807d01ce04ec15587eb0926382c5308e051a921aec09581671592292411789ef1a9a381c511413b800e039c1f780090ebe01f409d84931c1629844ab8e051a921aec0958167158a2b2410e8da11cb240ec0b9904b119207dc50081bd037618fc46381dd0a5e056c64f8e8683bb389420c8b5b1ec6310c5f18aad038a23a44a2413b800e039c4a9813b1a36255c117885903b904ee004807d000e0fbc611812b02ce2b1410e881d0e1204ea10fc20d04f904ee004807d000e0fbc611812b02ce2b246d0875f158a087440e8e11207639647128df31b8a2d6c0b0813b0a562d74037825b037606fc5f183a70672190209dc00701ce0fbc611800900fa04ac0b38df3158a08747128ac91b42058423a875f103a384481d8b5b12a604ec72c8ac719b2163c26e91090bf611242c9855717c50586004875f025601f440e8e1120762d6c0b9904b11923d8c5f1815b0416142c2ab81c5146a2dda09dc3ef0a2e21740e98a290b1e3b64196839e81cf039c53682aa81cf001c03280c38d76254a032c3cd00121d7c03e812b02ce2b1c5648cd91a2e368472c84e90c5240ec5008f4500932d647178c2d0c46003e26a83aa800f29dc00380e9001d001e53b8006802f002403e816f15922c2c6d083171cb2314c0fc864712ea24a438c400793c6003c004800b00fa05bc5648e591fee13dc3af85f90c922c2c6298da1002e01944db8ae71cc2011c63d830308662c7c4ba800711d2239c54b40178012002c03e875f02de2b2472c85f90b7e3fdc27b8da1158a38945638d1714d2012405780e7083e10cc2d580c30a2e0fdc00b81ff14ea43440b0858f0a1211d466e8fa3124612f43eb885510ba3d8c05483c90745039e09480af001201f43af816f1592368481d8e591fee164c27b85f91616314c562821d158e345c4ba8a751d1200e409d8e1101cd04ee38f8c310aae1e441d540498012002c03e816f159239647fb859309ee1d7c2fc8b0b18a629a40048a7514ba135c1c98557009204ea0e9c51700160024773858305b2383c2e880170679066e448894680f7046c21a8305094e143c02c4009801201ec69f419187a63e72065ce8519be29344e78a24814b362431940879a2e192c285840c80f700240c880a51d4e032c052807b0a3200240c88a7b11821fac2918521083e03ac28f8a230476074a03dc00903220294065821f14f6002c0438cf500f63a9c460819b0f66340c6c587450fde05b46e28c1f10a62034148421f9d4e05c63f58a28819702940c8800901d209440658a7b0a4604b46fa8ac51b8a2c2c10e8db71726314c0b8821f09ba148c28e851113320d9c41a856d133e113c6ca4367926a0df429c83bb0afa33d46928975091e2a0c1798ae111b6116c5e5417184a203a40658009014a064453d85231bea2c2c6298171043f107c7444171801202940c88ea7001206440658a7b014a066c6638d8b0fc60e540b88de10acd05c61288009014a06440658a7b0a4624d409680e91bea2b146db819b198e359c1dd83311b1635dc66f87170f662c2c6298ac719b2087c1b38eef11b633d44ba902105e6116c6168171150d0d9e09680e91bea2b146db83bb1b8a2e4c10e800908ea129425b857d097a408417984ed16b205c45678b3910ca000c1a8421f84a2032c0048a7b014a066c6638d67032203a42918df51616314c6e28b9315920c5c49a812d19ea25d403d848f066a15f20cdc0a51452002405281911d4d032e05281910012087c2c0856106ce032c2c7819b19e9032e1b3841f001600240c880a50a9a021c246825101d211d4259807b108e2b1c5648dc51ce2345c6d08317183e0eac1eb844503ee3c944298f3b031e062c391835d01950d9e0c885810ac200240528ea700161534043848d01d233d403d816f1b8a307c42987fd1b2a362c4e581c6843f00240c880a5043e3a9c005854d010e123412880e91eea156c24f89711fe628b4612850712b5087e0048191014a15343bb88d913e2087c1b3849d0b0215844e88d948b0300240c880a50a9a0ade15b800a8aab0b5458e8038843f064405289f100121534246825109ba145c7ba87970ab620ec41b8015043d0d9e0c880a500120d9c46c454d8ef63a9c141c2831452331c6c58d690aaa36e44b485c885073dd43cb849f13321cd48054251814a0644004828310ae15bc41a825087332c945b8425184a23a9c7424283814a064400482830732122e53d877b1aee331c6c58ea71ab50e6600480a50322180215dc41f17fe1d6c4ba4283814a0644004800b056e346c3bd82830576331c42a8584850716242c582828577351c12882b3820628aa05fc38706a607f415d8b37059e377a010c24d00420f5a052ca7114de0aac538800b01d2) (ReplayFast.packedGroup 6 0x52653080668213361c09d40c3800e361c04a80670922002403f806501d205bc5648da1062e3964195832902760a64004807f00ca1d7c81d81f70c92098c884864705ae116441f40c1892a00243af807f00ca03a467889b715920bbc1788da1062e396481d81f720960cac32385f905ae1c9441f40a780ca07ea04ac0650012004c04a81170525025603280670012001c5308a6d0026034c1fd80a71c16159c084812d052602546fa8ac90532368403e875f092607dc70f84570a5a079a04ac00700ce01940048a6d14c20fec70585670212029c00980d31bea2b246d0857b09ba284c41a81ff02b20a6403e875f03ee05840dc828b10ba03043d7822a80cf0a7c032c00712aa019c032814900150196004806500fe025480e8ac9062e43ec07590951cb236845638e7119b22b14094875f092a19243b3804d119207e42fd8f25020e164c0a788c70186092c2d584a8829f06943d18ad11732182c2eb850b1381030e07584e508ce2a5c7b1406780ce030c0a4c2a500ca0254004807f203a2b2418b849106520bc419581290a72387c21690951cb22b1410e8e0915ca032410788c7159a1d1c7a640c98a7204a47508e2304ed030e04a8065001201fc80e8ac9062e124419581290a72387c21690951cb236843af864903f217ec32385931aba1cda033c09500ca002403f901d15920c5c84a8e591b422b14094800b0ebe12543248767044a17ec32385f91e4a23240fc832b0b2610c416b8b171732182c6de8deb0bae142c1a5821b1559019600389550186019411782a5012a00240a480eb19da37145c980c300ca14e42be848708f6271c1178ac91cb22b1410e8ac71ce233640578007029e1aec4188d8900ce17e42fd85bf09a63d2435080c902aa00ec7a781070b560e1a033c5390252002403380731e9e231c2ab8ea104ee0576391862680cb0254004814901d633b45648e591b4202bc00380c300161014155807d0ebe308c3888065207622cc42e8fa31fc23dd422681ab02ba134c75a41ab84c600220aec00900fa03ac6768ac91cb22b1c7388cd9118e041c133824b070e155c21f846d0b5622542f94149800e05740d580d301d229b42908148845f025429c8129001201f471b41ab812a057429c8007014e030c6fa8dc5172615f424982a5029f025400480c30a7237d46e28b930afa121c23d89c709262b2472c8ac51b6e0874094816b140217e42fd85c10b8a13dc269874f029e24ec434416b8a7237d46e28b930afa2b1410e8ac719b204a4004806700e63d3c46385571d422064313415d800e025405780a707f6002c155871101d2019442e8fa30a2e4222061c00712aa030c07480eb01a6137400382ab14da05261fd81aa8187001c4aa8095015e001c061815d02920a920aec0950252030c0b58ac91cb22b146db821d000e029c0ae82a483bb2064372415d800e0254005853909ba04a4057800909ea13b4270815d045e0584210844d1c1206cc5ac8e2f15ca2c7c59c823b03ba000c269899304a32604180423b812a14e409480090b8a055c520881310321b942c987530be5077600585390252231c0ee422f800e002c27a84dd012a02bc0ae84ed0a7204a4004806700e60584210844d1c12231c57281dd9d420f7c13b416187f627cc4728ebf0735055e00280431325030e04a8129015e001c004807d0ebe059c5648da11cb2030c0a482ab092614e40fb81bd03761924175414989ba13c427e84051c0a327c42e8a2881870254057800709ba030c1558a6d0fd63802061c007012a02bc05383fb001204a403e816715923684562821d158e33643af84dd20760194702815d0186124c29c84e11ec607e446481f72096056c1058241037a204c5ed40c39b72163c42e8fa2812b02540058a79012a030c07482a4822b036400480fb874e17ea061c0c3012a002c53c80950549031e03085fa818702540058a79012a002c0038009018601fc248816f158e2b246e28cd91ce2345c18b8e5917260cac1948a6d14c203ec06384f11dfe43ec162857d0a5e14d47178b5b022a0ef417c87530e8e21a45f185570c75045600584f10796231c2cf909b0489031e00380950016030c004807f02de37145c98a6112ae124453680fb15920c5c19482ed06563964562821d1b0e04542be852b0a6a031c34b81570076052426982c913023b145ff4149800e025400580c3001201fc0b78dc5172629844ab8d8709222b2418b832905da2b1410e8e59065629b407d81150afa14ac063869702ae00ec1ec833f0a6a04ac5638cd9029210c4122824d041e082c2cf8a991bba1b943a385f8829314d45ff88c71bc6142c5564115800e361c17682c1001201fc04a800b09ba39f41cd81ff06ae04540ab80110d2e14ac0a481b31aba2c7c43184f714160c0a0a4c12b0012116417a827704fe083c105881915321b941d387530d8d03ee00589590d76279441884f10afa14ac6aa8a8d16e21dd41e288610e72331a061c0950016001c1f780fb1c16030c0b089571a920774459822f13de37f41438cc7029107764ab800b07de382c45f80da82c30254530800a81f70254536800a81cf00242c984d3001613d45ad909b19ae193c79a8166812b02540038954812b001c04a80eb1b0e03a406980e70fd603ec2908c95145216f407b848081cf02545368224812b001c4aa80e7092a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f40a6815f035a2b246e28b0b1cb2307c62985fb0b5a16844ba88531c2e200c321415f829a034c00380ff0182052428a83e51a3611947fe414d80120004012800701fe03040a4813d00161d4403e816f159237146d083171cb2307c57386470bf619242c9814d018612240a784330b56214c70b8803129a018458c82f31551053e09480090ea201f40b78ac91cb217e42df85fb1616314c6e28c1f158a08745638d1712ea053c01c82a31ef9053e00485f71d1225d449186430a961862061c00900fa05bc5648e590ea2191c18b8da10186005a0a6c51507ca346c7fe835513e6136c127838a827b14541fb836b1b7212b416c813c829332e4000413d84a639f207fc2b70001030e19784330e310306387800180020a7a023c43308b6249479287670e3204440fc81f115ca1d240e6400180020aaa01ac009035a2c2c6298975125224bc7448ac9062e2b1410e8ac71a2e04a4057807d0c8a0eac1eb8be509a6303c3c980b90a92168a000c00b0012000401a81ad1616314c5648317158a36dc5638d1719b204a4057807d000e03a402383ff1baa1aec06083cd0c520194274847d09122d640248b1905e6170c01140c187fe375428b885d2155019600481ad1592368403e817301d239645628e25158e345c66c8129079a13a4032807b031a13ec126407b801218a4717804912820c62032c3cd043a06f42a282ef15ce01b40f882770e9208cc2cd40478012002c03e800700ba25d4492845b072210cc5408c8b17ca3c94179848906762d5201ac001000e0024005807d07ca0aac074803508ea01ec09d8065025620740b38ac51592087472c80470a2e163c2958b5d04fa06ec0df81e90ad217ea023c009001601f4074812b02ce2b1c68b8cd91b8a0f340238593031e19041eb8a15049901ee0058001006a122423e8475000e0aac07483e5001201f46788ac7158a2b245858cd91a2e087418b8e5918a601ec28b858f0a56346c773898f01821ecc80240c181d20024005807d0182048c08e80c3041a091c0f781e10bf217ec13d871f102a0e9a061c00b16b237ac04b8b7b09fe27fa060c00901d21914005807d018208345ac8b5b1bd6076c1668b7b09fe11ba060c24703c209da03dc00901d20f34314839109d20eac1eb897516b238bc26988e7163221a44498aa8806b001c15580e907ca0004004800b00fa00d409d812b02ce2b14564821d1b4205cc032881d008e145c03d858f0a563b9c5ae806f04fa108c0de81bf029901ee1f280070b0618e44b4406587ca346c4f2895710b23a145b88d1f11f226641cc4047801203a4005807d0256059c5638d17079a18a45648e590b6a24dc49e8c2d2212172c3ee4035800e0aac07483e500020024005807d19e22b2418b832b058200d428b80470b1e1544773898f1986327468d40478a2e0f94003896906aa0e6a01ac00900fa03a46788ac9062e0ca46d081731616314c5638d17079a18a41c8803507560f5c4ba8a570e92134c44988e7040a251a000c0071a56002400382ab001601f40748065053e04a40b38ac51b6e2b1c66c80af00f6000428b836b0a5636e4211898f095a062472a80470f6628a450b83d4808f0934123820b041a011c27f845116f62ccc4c940018012002c03e80e90252059c5628db7043a2b1c68b8cd9000e0f34000839109d20eac02381bd0a8a114413b83b3077624d40db407b80ca001c15580e90012002c03e80af0252059c5648da1018201ec69540c18966002c1b58db9131e12b40c481f90e7e0a0c50e89dc80f7002403e80e90252059c5858c53158a08745638d1719b20f341c8803507560f5c3a489750c8616340f18f2080cb0aac14f8043014e295c032807a814f001c695407b800e12cc1558043079a0a7c0748009001601f41c88a5700f6016468d831102ce37bc56380351b32266412e8cd90e9211cc2cd803b03ad01960218001079a03a400384b30012002c03e807b00b2059c6f78ac7089a336427480479bd62dbc24b4043800e0fdc28b81d3209900d61e680e9001201f45638ac919b2345c6d084e9075607e40b981f7031a06f40dd81bf08cd001e0238a79008e00243ac80a70086001c075816f14d62b245248e59062e2b1c68b80650016030424a8f250c8e1b1c55a8925009a1d9c2c987251d76073401a854b15c618ec4da40c18012001c03280678026045c148400780ce010c032800b000e03041484007800e011c032800914d6297c14885170e22158445985cf108603fa053c047001201f453c800a8087011c53c804280cf29e402340438012011c3ac8065000e002c03e806701d604f44238ac9009a2ad44db8e590e4a010c730845920cd02566ee85f880cf001c032855d07e6011c00480a70132145c2c7806712ae27942e7815310861b0c2dc828516e20d5423088ab02be26fa033ca5f008f0194149809500ce124402380c301d6002403f861b09e22b1c5648dc51ce20c5c5c98eff212a3c9487d83290afa12a4296843f1ea9011e0328293012a01940618149053e1244075800900fe0a6430d84f10ebe053c5638ac900aa084c02689b70a9e33646d084c5008e044c0fb824b0e4a05662ab8eba8187019406180950532030414940c380ce0024061809500ca001c530883512ae15bc5b88a6d0fd632544408c70829f00243af849100fe26dc0b7845907a1) (q (ReplayFast.packedGroup 6 0x22e471c8a2b16e2262c3bc898718761bb205cc853101a1862059c0b90f6602ca05cc007008602240098fbb01c102ce02180890a32001c259801300b200040048065001601f4012861b1616314c6e28c1f158e345c20f875101d6214c1eb88030215022615b8064802702241488089001601943a8800101d6002403e8117091a004c0b78ac7158a2b246e28df319b239c468b8db71cb2307c18f8853146628bc400880b100e02cc0af843f02c2047c092862b0d0e0e9c67e837b13f902ce032800b091a1d44004800101d601f4044816f1b8a307c429880b0ffa001c05983f302a625643618d1f009a23ec5fa40b394c60192044ccb900cb0a7c15580070086019404480b9025200040758009001601f4695816f1be62b1c738831f1592396418b8ac51b6e3364059843f01820bcc4928329064a0b141bd8373076e22442f085f50b563d3a060c00101d60024005807d02de2b246d08b0b008633f44348c2d18f203042ab859f17c6279c3a487df0a7e0d0410684e516c5030600080eb0012002c03e816f159236845638cd91b8a11fc2ef80c08167001c0218065011202e400080eb0012002c03e8d2b02de37cc5638e71063e416400080eb0012002c03e816f158e39c478e852902522b2418b8da1158a36dc6e28043000e3d540608925064a37ac1628c57130a190405985e1018642640838a968167224405940c380160004075800900fa05bc5648317124a2b1c7388f1d0a52336456285e1009a1d2423340c1801201f40038869185a38bc3ef8c6708ba1d244d440b992ae02e2044c00700ca00040758009001601f405783f3055604ec095881d02ce2b1410e8d2b0e1205a2032c29f0002107c0218009001601f4003861b1616314c032808912ea248c05c805d055502e668d8d551a460a0c08182a11332362c6638adc8113019400380430112146404ccfbb02e10226003804300ca022409480010012002c03e861b158a36dc5638e71083e03ac78e8099068a1f2454083870a8a21346454099800e010c032808900020024005807d0c362b2472c80b90aae167c04c8a8109ee322c2fd874916c902e60008009001601f430d8ac701d6001c02180650112345c322809980ca0004004800b00fa186c5858c53083e010c0038975150224bc6da40898966066402c8d23003a27c43cb40658556002407a8001001601f430d8b0b18a62b246d08ac5043a2b1c68b8e71083e03ac03285291bca25d44988a2f146202242ab859f0132095431b862d09ca15fa04cc92b03b6027c4a6820d096902260008009001601f430d8b0b18a6107c4ba8a31125624c46f28ac91cb22b1410e8ac71a2e3364075864507ae33f42698cd7059901960048001001601f430d8b0b18a6107c6f28975126201942cf855700020024005807d0c362c2c6298ac91cb22b1410e8ac71a2e107c075808909ee18b44ba85fb145e28c43a4825b1e150226032859f0aae0004004800b00fa186c5858c5315923964562821d158e345c66c841f01d625d449581db146233f44a682cd0e92192466b4065801203d41f5800709660004005807d0c362c2c6298ac5043a2b1c68b8e7119b2107c02180eb08fe19141eb84d306ea163c2958ee7084637944ba892b145e061c67e40438086022404c8064813f33f44348be31c5e1d24573408994de01961558043800215040758009001601f427e83cd0112029c0b78333158e2b2466c8e711a2e3684126824b070e13e41d5818f0172131c3cc8043004a027c111847d15ee10745b381c317e1010e14f800101d6150400584fd00860224053800900fa05bc5638e71070e0f3468b83ab11da33641258799098e02e4126818f09f237cc18f8ac91cb22b14712833307d23c6406080c300ca11f403d40c38c1e1aec4188d890c4a1bfc5e140c191da1e6426380b90afe07f40cb889505f22a92044c043079a000427e800b0a8203ac004807d000e186c5638ac9161633647388d1718fe3964629905f049a092c1c483870c520eac0c7818d0172131c3cc88ed01822c5c62b82d5064e28644ba89ed00ba0222060c00900fa2eec6de91090c49010e52b83cd000213f4005854101d6002403e804302de0ccc5638ac919b239c468b8317049613e41c383ab0172131c3cc80c1013e088c57b85e717e103060b480af0afd010e52b80a680030304148813d000e030400580010ea2002403e80e9091a010c2b0814906d6009c6788553158e2b246e28b0b1a2e396460f8c530c8a17ec2fc89750b2610cc1e18009027a145c0218149000e03042b0836b0002009c074800b19e21d4403e8ac91cb217e42468dc5183e214c38f87fd0b7e17ec2c980c308ea17dc4e188230c2e1e248028a25078a185451c89dc8087000424680e9027a145c0058751001201f40a683ff008603fc6788ac7158a2b246e28cd91a2e36dc6d08e59183e40e43238853146628bc400880b100e057c0b0811f024a18ac6a18b81049a091c26084fe82c3002403e83b90776238c179863519f9057e00483d70756134c2c9894d21f20ee41dd80bb11da2d42021c3ff027a145c00380c1099a010a0a6ca63000104f6000813d14de052600380c10ac2000400483ff1baa173c4218d8916e226644e98fee827b296400040ff81821574003858f042225a2060c00b00021d44004807d000e009407f80c10292) (ReplayFast.packedGroup 6 0x11dc24182a50092002208fc001023e14e400d80cd001201fc02b812b1c3e13d4152411f80360004066800900fe015c7108ac91cb22b1c68b8cd9023e11dc24182a500930f3427480e70c5217d42e18048823f005c0038d87019a002403f80571c422b2418b812b0276347c6b7811e8277005c6c38001019a002403f80571c422b2418b80071a3e0ca46b782ed119d006e00080cd001201fc02b812b008a001c00b848f0036038429c8e1f14fa13746458c8d19262fbc09d87eb215504ee09580090002033403f848f0a72387c7108ac91b422b146db8dc5008a001c27081b30fbe408422e8749128226a2092c1b30fd5038600b8001019a002403f8e2115920c5c09580e080370004066848f001201fc02b8e21158a36dc5638d170256040c29c8e1f141e2844271801b0c520eac1eb88671282142c26988a282070004066848f001201fc02b8e2115920c5c095801701c3001c6c38d1f065235bc17688cf023d015e0228007002e0334000800900fe0424094901d0a722b14564821d1b42038402b80e9054a123c01ace1f09de138c01a4057800e005c066804501c2002403f8109203a37145c98ac71a2e336400085390d7620c402b82a5079a13d4274866b04960c2c570820b0832039c5de83d7081a111c31240e18172347a02bc12900120004066807f0a72123c70f901d158a36dc5638d17002e01146c48a0f14220eac1eb860f09a61a8435385bf00ae05542f080a919d62cec46f8260808b000453380010a7a038440e812b019a002403f8e21158a087413e8b971592396418b8017015e361c00381030216347c2d88d6f023e11dc24181250a4201bc1068b5516b62b7c5f181cb0b2601142fa41259b0e347c5228d09187a217404d411f8002002403f8e1f0656137461b410b94b60002081c0e100020334004807f1c422b2418b812b002e02bc6c3853d000e123c70f84dd1a3e0cac07bcd6f186d038600b80af0002299c08440cd802e029a01ac0350d11006e004807d02ce2b1c68b80011c3e28442e68749003500d60de81bb02c900b61e684f50b35005e0008a7b001200d403f8001005a38845858c5315920c5c00b80e9004e148400980070fd634e4152848f019a3c943b38e8904ae0442066c00701c100b60008a7b002e03a401385210026001c069800110621fac05c8d3912c221c443589b119be27cc4f88d23019a15c420d845f0e6a00b2066c8310fd626c466f89f11a4627cc6a4810313ba10ec44f825f019a03dc0a58964806b000453d8034820f13042804065837a265a01ac0070026005c07480270085005e0008a7b00ca0004004807f02de2c2c6298027002e37145c98ac9062e2b146db821d002600d429c80c9126a041a064c0010a7204a4004807f204225d41dc83bb08b610cc19a82f305e230b45708ae316b2131c0644107800e02e4418877f001201fc0008923125206bc194832b0afa1374216810710e634e47aa84e10fd5041e3bf81d11e0a21c201ac007002e1dfc0098065001201fc0b78b0b18a6009c5648e59158e345c01a810702161f8c663900b1b16356c6ac81d1094a27d2085c45b025600242ea80070efe01fc43087fd20161bbc4b985ba820f00242ea802700fe001c4ba892d01b6164408387b3198e1c5c2e641078efe2184416900b0ef236cc10180ff93ba28ec0e340358efe259c05c80f50572331c01a40f58efe3524257898f0d2100d605c8967106235944358b711aaa27cc3d48d38802f000453d80010012019403f816f15920c5c187848f1616314c6e28b931b422b1410e801301ea04a429c89250afa10b407f8035002e0a043a480ed1d421e2c7448c3081ff002403f800112e60cd207ac013000e009c04487eb0a4234e4070cd4712c60aca06dc009018708041f040c18566351a059c833174a07c458b818b05ad01ce4f8842a80cb000453d8013000e009c0218009002602cc013806519da2c2c62980070002320405c8e8908b62b147128129126a03f40e285391b6e0cc44f788db1b8a2e4c5648e59043a2b1c68b8cd900e603041be857d0852105410686268183000429c81290776002426e84e114521ecc1e488a306a2134c59b898117ed01ce0048ced158a3894094893501fa07146db8ac71a2e000429c807306d2167c1e488a3082e105425f816a817327bc4ad883108d63e1c2888cc70fc9019600380651902230c4f7895d1bc2036a059c0070026009c0218089856a0002033cbf7185a2cdc5ac8351037a082c13b4065809a16cc6a4404d9062259c29240438a420262013ca710001004e532800181120a4400080eb0012002c03e806500ce05bc6f98007004e010c5638e71063e371460f8ac91cb20c5c6d08cd900261d44246903910a629fc6458c89191e2f7c4c28641016610fc6168e61009a0c942e3837b20ad02ce00080eb0012002c03e806500ce05bc6e28df3000e009c0218ac71ce20c7c3a88ac91b4240e40098c1f091a29fc6458bdf130a19044298d1707561e445b2871f0099009e0338089000e010c0008009001601f420f80270c362c2c62982e312e9019e044800100ce0022044c013001601943a8800700860004075800900fa009420f85f70c362b1c5648dc51616345c6d083171cb2307c62980890a3202cc573864712ea0a5c0268923029e16fc68d80b90f6603844f989f112d2))) (q (q (ReplayFast.packedGroup 6 0x314c6e28b931592396418b8ac71a2e39c466c8007005e1dfc0228001083e004c4ba82a509e214a41c4838704aa23a404c809d125a036c3ad849910d2164c5ff8be10afa091423b90de8133248c0d7894711260ca2031c007005e1dfc0228001002e002425b8d2b083e0a9427880131902236c846806313ba175409585631b162b145858cc7043a314c43089750ffa402c49686ef0132087c06640998012000400b8563158a389410e8ac71a2e39c466c80eb09e204ac57a852f0a6a008405f85570a160484316889480c7001c0228d2b0026320484689ef12ce3e1c595402f800e01140008017001201f40148ac7159237145858cd91ce2368418b8b9318a600bc24780630afa14ac297853d0a6a02240e4836281130004075841f08220e1c1948975067e1822031c02f000e011400b800109ba13c426f87eb00c602240b490a91a8d02260318045002e000427887eb09ba001c0c94063808a005c00084f10fd61374003801302e227cc4f8856b145500be0038d2b0112018c0048017000200a45648e59158a08745638d171ce201f402280eb000e107c1c38a65153e04ac04c8579005e131c1a3827704fa06ec0df8813074e0f8433781e90be500be0048017000200a45638e7100c602642bc848508f20224003804514ca2a7c075841f070e345c3fd8419166e02440668813103220841df802f07c10336095801701d600045638e71083e0e1c1c48b0b18a62b1410e897504fa24b449380b7017d02660008009002e00a46e28b93158e39c403e806314ca03ac20f838901122b246d08007008a15f4295809908623eec0fc81711aae1cfc28640998002002400b80291b8a2e4c031857d0a6a14bc0448007008a2c2c6298ac71ce201f45328a9f01d6107c5648da11a2e2ffc7178b39181a024414087d30ab218b415d409793de3e1c6634063800e012469540578b263022024c017000213c426e8007008a004c04c4045808a000400b84f30a8203ac004804900fe05bc5638dc519b239c468b8b9309760e1c27c80630afa11dc152801701d60f34274805680c701240228063054902461c383ab0c7600ba031c0010a6a14bc00b80eb001201fc0b78ac71ce213e42a084f3070e12ec68b83cd00af039c1b84049800e00045388d2a808b000400b84f30a8203ac004807d00522b1c5628ac91b8a39c410e8e591726011409485391e3e387c5fe87fb08f2123c11681e90eaa1d2413f806304ed01160008a71000e34ac00080170a8203ac0048029158e39c425d8dc517262b246d08ac51c4a01f4279848f09f21694163857d0a5e14d45ff8deb0832025c5688c5718ee0114048859300923c8c0f881f9037606fc13985ed0c7e19fa024c0090216005c0008029158e31fc68b8cd909e6150407583cd0cd6006c31d89ec808b005c0758009000200a45638e7109f237145c984f3091e15f429a852f1bd6315c5688b5b0a56150425d82c714e201f40858957159239646d08c7f19b2001c35d8d6513be006c17d873f1a460c1c3c486348037001c1e685ef0c9d005e00080070012005c066807f008a006c02b80e1025214e4068901d01d22b145648dc51172148410e8db71cb2307c072810308ee120c0248d1f117625244f787ab14521ba45208ea10f6616c4263821b10a62a3c81341038012033403f8007002e011402b80e1203a37145c98ac9062e2b146db821d01a203a445c80010a7204a400d857d1a3e22ec194832b13de0bbc21687ab0092130475040e58012033403f8007002e011402b80e1203a2b2472c8da1158a087406880e901ca036400085390252006c2478751065e10747be8d2d03763a84401811481a300040038017019a011402b80e10a7204a400d800900fe05bc5628ac91b8a08746db8e59183e040c68f89ef020e11dc24180d1101a047c5208ea10a4216c451487b310a61d3409d84c704363d6209dcb5508322b7c59b81570395034602b8045002e001c68f89ef117604ec29080d0827700040668107090611dc004807f02de371460f8ac71a2e336400d848d1c2e04ec12589890416083409ec62b16b504ee083857b0001041e02b8045002e001c68f89ef129222ec00480cd00fe00040b78dc517262b2418b8ac5043a038429c801b0afa0ca419584dd05de10b45148a250e16272c66f87ab093a041c750411f8012033403f800102de2b147128007002e011402b80e10252006c40684370206371460f8db7043a123470b8b9d10a5040e00480cd00fe00040b78dc5183e2e4c5648e591b422b1410e8ac719b2001c00b804500ae038429c81290036123c3a8832f1efa15f4573842f020614042608ea110061e8c0ec41038ea20004246823309c2214c4018bda81c3361c4ab88ad1a3d015e00d803594e6000200dc045000e005c00d80e9006a1fac7144035803603a401a82a48093036420c8b5b166e266c12b403580360004066800900fe015c7108ac91b422b1410e812b091e040c29c803480370114003801700361dfc0248d1f129227bc0708475023e04964e587792016337a070c049008a005c00380cd0036347c4f7800100ae1dfc0708539001201fc7108ac9062e04ac70f832914fa13741778c8b024a28a2070c045000e005c0708d1f08ea27bc846811f9b56071c4ee404980360004066800900fe015c7108ac91cb22b1c68b8cd9023e) (ReplayFast.packedGroup 6 0x3a46788ac71592371466c8da1062e2e4c0b9857d0082038451885370a6228cc0218749061e0114165818d0b7607c4126812702b101160748001001233c4564831700fe123c5628e251b4205cc02187490652005c5ac8e2f18161b940f8855903162a12021c001091e002403f80e919e22b246d081731cb2191c82590390b7612ac5ac4041800200d400f848f01d200246788dc5172615f45648317158e336400b807f079a296c327824b031a00fe262854f08aa0ca201ac017052613740098d87000e000400f800900fe03a46788ac9062e347c07b830e805f348c3b487d71d5a1f9443840138026005c14c4013803e002400b8013005e00d40c18292806b0004247800900fe005c5648dc51616368418b8b9318a6011c194857d076225d2017c013003e005c1498001091e002403f801701d233c427684e1158e2b245858d171b420c5c72c8c53008e24941464013802e004c1494027802e0a4a009c001003e123c004807f002e03a45388cf1158e2b246e28cd91b420c5c72c8b9302e60ca418782ed004e004c2be883508aa00bc2ea803510c21ecc125824d098a10c42a740358012442400b80070e7e348c0fb82630f123aea017c0170ade20d4003896702a60ae44358eb70d2e331c1c68d38804f0024000807f01d233c45648317061e123c1948e591b422b1c68b801709da13845488749181607c40c582410c8a0b5c6ae8b17163a179c17b860b10d2136401f401f800e34ac00080070026007c5388042803f00040048017005e004c0038027003e0ab40cf402f802e0a6400b8293000e34ac003800109ea13842768009002e0354069807d005e05bc5648e591b422b147128db7158e345c532857b0aee05cc12c845b12e60a24018c0b9190100be00b829307c613740008009002e035427a802f1c1600c2017c00114ca007e00380171186054200bc001000e002400b802f003e02bc022840b006a018c02081190b9e36240468097013b22e404cd0a919bd025e0178009003e005c0008045081603ac04b81190b9e14e46768dc517262b841858c1f158e345c66c848d131211fc2218e170279025e0208063003e02bc0038045006a005c000840b005e002426e84f1117204642e78d89011a025c3c18cde812f22e46c480a1215207d2031c01f002e0004022800900fe03ac6768dc517262b2472c8da10a7200bc3a8848f17fa2b9c197857d0b0e13c424c8f7a803f001c0208063006a007c04b88b916be352428f84af131e277468f876f1a061f9204bc0170082011401780eb001201fc0b78ac9062e018c01a801f012e371460f8b93158e345c66c8001091a262423f84431c2e02642be8ae108ee2d6c5f1862b0e9a33fa04cc01701d60114004807f02de2b1c66c8041005e2b2418b8063006a007c04b848d0496371460f8e17049a110c23f89891ce2000429a826d10a61d346de86e515a238bc5f08529087e300204bc00900fe000400384dd09e215ec45c8b5f1a9212bc4c781a91196112a00fc017008a03ac004807f02de371460f8b93159239646d08ac71ce200bc0008751091e191c0fb81f9037e025c2be852f04e6214c30881470b32152c21f85ab003e25344fe8c2c812f0024022807f0002123c00b80eb02de2b246d0802f0ea2396418b84df09d60b4a01ac035005d018e017804994ce0002022c0a7008300bc53d8000805f012415280970082005c075802f19da37145c98ac71ce2336458580010a7202bc022800709e20c2c5708a7d19162fac0318b54812f001c024877f0082005c075802f19da2c2c6298dc517262b2418b8ac51b6e08740008539015e011420f80c9054a3a2449184f1035e15f2024c02f002e0004020800900fe03ac6768dc517262b2418b8ac51b6e14e409480af008a001c247857d09ba13c426f87eb21561f240d14041800e010469582a50002005c00480eb005e33b46e28b930a722ff45858c53158a36dc5638d171ce204a420f87c9009215f41c38f2908f20d0420c87fb177a3a244ba80390c8a18b43c686248083001c0208d2a80c70d0423f8f1d041a2d8c2ab843f13cd010600b80eb005e33b46e28b93000214e4278857d1616314c5648e59158a36dc10e8ac71a2e39c409480af000e011420f8af51e3a109c0208dd9089a114c1be827f124624d43fe8c8113de2a34092857109963aba020c0eb0002107c78e800900fa0b7a017c02f054a027400b806301d6002403f816f158a08745638cd9005e0004020812b012e105c20a852f08fe08342ab827702ba09f204bc007008a018c04c8041012e027400b80eb001201fc0b78dc51726000405f8ae10afa11dc4b68a7c817f001c02280630132010404b80011a3e22ec4f7908d0e622caa058c00900fe001c53e8c8b1efe2d5204bc12b002e03ac004807f02de2b1410e80010a7a05a440e821e80830264003802f0efe011435d8959008220c45c28861012e03d2020c0990d76027400b806301d6002403f816f1b8a2e4c562821d158e3364003802f0efe0114000853d15c215f423b80b108fe08343d9824510c206243fe8ded1b66096c02080110bd102c6000801701d6002403f816f1b8a2e4c29e857d08ee2b845648e59158a08745638d171ce2336420c8b5b166e0b34091811d016242641cb409d805e005c00084f10549026600b806301d6002403f816f1616)) (q (ReplayFast.packedGroup 6 0xc5c60f824b049a29ec01488531ebe1e5400480030c362b2472c801f000e07642fc871f134500a600980010012005c001811701aa00a403f861b1b8a2e4c278830b14ce007c539808d14f603ac2468ac719b209341258e711be6001c3a0874d170a14ac2be8ae11a3e236c18f8041042a069c68640418012000c03f861b15920c5c00f909b1eaa252a014c0130002299c00f8a73011a29ec00b80070ade2e12001c013002e0004003800914e629ec53380290b9e046400180891172340c68f897901ad000e0008043001201fc0098a67008200a4096816d1592371460f8e59158e336400f80e9091a0e0c023884f0ffe0124126800309060de2001c0130002010c004807f14ce0104014812d02da2b1c66c80e9091a0124126824b008e1ffc6e28c1f07062b2418b80451726007c00b857d0a5a0b9c0018b7f0849012600480430026000403f8a67008200a4096816d15923964023884f0c8e1ffc6e28c1f091a0e0c0748a7b14e60c5c0228ac71a2e13b42708e091c5e2f8c61f859307ae1034470891e808f002400980290002010c03f8a67008204b40b68dc5183e12341c180e9159239645638d1719b2007c023824b049a012c24185790092085426389a31c7e080420640498002010c02584830026002403f8a67008200a4096816d158e3364074848d008e09346e28c1f10a61d34024404b808e004c0008043001201fc5338041005204b40b68dc51726012c2be404780260024000804300fe299c0208029025a05b46e28c1f091a214c3a68ac51c4a10dc1c180e914f629cc5648317008a2b1c68b84ed09c238247178be3187e13242ac8047123d012e00980090002010c03f8a67008200a4096816d1b8a307c24688530e9a03a45648317158e33642bb824d16fe004c0008043001201fc5338041005204b40b68ac719b203a42468577049a14b4024cac9062e011400f801716b6426c57d84d3010d011623b8f8a8053004c0008a67003e29cc0468a7b002e001c5c280278ace42a46f0401f802600040038009004e012c00f80291b8a2e4c02280490086123c205807d14f615f408c88b90b9e3624709407d801201f40098001003e00a45648da10086123c197804b0092396418b8ac51b6e1d4400b84eb062a14cc1778321058a0dbc1d990f915ae368a03dc44d1c71007e000804b004e004c3a8800900fa005c021848f008a29ec02480890f66340c03d871701b2025c096801f140e2b246e28da1062e307c197841d10a61ffc4f082f11cf60c8421887a2812f009c0228013000229ec0248089002e340c420800700c5022600388b90a42005c64a8d3901361de44a7819080f7002403e80130002010c247804b02de2b246d0841d065e371460f8b93062e01240228a7b000e1d4400b88530e4601ec2098431085e06541908ae105e231043ff8eba80f7002403e80130002010c247816f1592368420e87511b8a307c4298723065e39645638d17009201ec3ff87a3081a19bc2f9407b801201f4009800102de1d446e28c1f10a61ff40038a7b004e011402480639172362404c404b804e004c00b80070ade0114024885706c5012600982bf000101160008a730025010e0008e3b0025010600980170002001c42b8a7301c1009e0248013802e004c14c401b8a8212ea009c0270012004c00080291b8a2e4c5648317158e39c403e80eb002e045c27880d5091e15f400d830b0a5a14ec02080b1083e3c942544041920e068a00dc001002613c400480291b8a2e4c00b811701aa123c2be852b1616314c5648317158e39c403e80070112010441a895716e22abc6c589df0036089c6aa81b513e627bc66387a8803700042788009005237145c98017022e0354247857d158e31fc68b8e7119b203ac2a083cd0c520e1c00d824b075602dc2618c5711da2ccc1a94041800200240098029159201f400b811701aa123c2788dc5172615f418b85370a6228cc5188041052e0112020c013000213c400480291b8a2e4c00b811701aa123c2be852b00fa2b1c7388ac9062e2c2c6298089000e31b435d895902a61a9c68f88fb00960ca2009c01700260a6201ac50b19d5004e00b80130525007e004812d140e2b2418b80628027000400f848f006a004c003800901d233c45638ac91b8a33646d08b930082010c2be830b0a5a14ec0e44043802601040008007008601ec0d98c8b14f901ee074801f001233c45648317006a018e03f89248087000427084ed003e123c004807f01d233c45648da102e62b146db8035008604b44a1902106ee0c7455140438086000427084ed0026010400f848f001201fc0748cf1159236840b98317158e345c66c8035000e005c63686bb10c21ecc66387171a3e1d9c492832911b6119c7aa804789ee1032021c035000214ec27084ed09ba0104074801f001233c45648e591b422b146428ac719b2123c003807f0e7e348c664802f0c8e07dc3c487d7046609044468a290136277c4fc8421089a2d645ed8c2d0e461c9c49c8a368083000400f848f001201fc0748cf1159236840b98dc51726396418b8ac51c4a2b1c63f8d1719b200d40038013002e13d41e68a5b0c9e15f418589ff0c520634295852d00f62d647178d891632317c55782d7178a277c1908a19088e3d5201ac0170532005c14980350002007c24780070026005c084800900fe) (ReplayFast.packedGroup 6 0xeac68b8145989625d2064c0af0af2012c0cf800901e613c420f80430aae167c4ba8c4b18aa313466c8e71162a39641c380bf041a0d1c0b28244817f11e424287fb16b61b9440c91090276001a021c47901e613c420f8975189633647388d1708fe0512004c05f02ee00242518cd30a2215941aa89f309b628a40218d691aae1e9411481d48013017c0bb80bf0012032419e8c811b3227bc846860c833f29c40574199849209940f84195800a0374302413d903204f20c9c00501ba09346518604832309b413482a8830f19f413a868082ef017c16d82dd05b202844b1830482cb0784475414d83e6093412481bb01de231a08cc26901f9012e0848119030e02bc248804b0306012403e81150ebe041c03cc0810a7201e208cc109009604640668107015e045424981870306036c024853909e215f45c78b8d19b239c46db810d02722a0c81082b107720eec1a181772132108c0c68143157a1ecc4bf84cf06bd043602f80e910623624086404b80960422037c4910ebe380a025c119015e061c0c180e500de0454083805f202202043af85390922012c03cc0f309e205a42be8b8f171a2e446e18e711b6e368403c816503ee09c472b404b80be404404085390922012c6848139129e000c439888511020534204881309ba15f45c88da1062e1d7c040904b2072044c752406f80be060c037418780be060c0728046830729dc05741818b5a16ac2b4824a82fb05ec13a867c82f7071407e88950c7e1a020bcc20b0262142c5588bd10d0105460c581bd03e1046653680ae80df0394683405f80de017c4918a2f146204645308a6501ca04246848175009202dc0838d3f02d2045208cc0af00df299c5318025014d017e02f817b023202bc53281090a7a20740378151022a03940ba8109020e05a624784f101e615f45c78b8d172239c410e831700f205ac0c04151815e29940bd8d3e80df02bc53280e514b604640bd80491a12347c45d88f111ea37840098521015e2994072804914b604640bd808f091e05d469f8081021214f445d8d091a3e23d44788de1002613742be8b91062e0cac6d08b8d043a017c09c8fb305e60bc446d8003103a04ec037817318e9004e1cf839b00260ba208cc17b015e2994695405f823205440be817914ca041c08a8169023a042427880f3091e14ec2be8b8f171a2e44738821d1b420c5c0b58d3f010205cc03c81811036205402f41818102028c84f4079831601e20bfc081124905f608c817b94c202ba0a8c11902a205e453280b7042d05e608c80ae82a329740a8411994ce297c531811882ef0d041a283431eaa11b4172417580fa40da0b8c5570ab20eaa0b7c51700fe01046f08a29144a3b9c3bc8ffd06fe0d543d284da82db036403e89591a1105ae1a2843f070d05a603e821682cf13b42b9415f89c2134206dc0db02bd059623682c710ea13dc5f4416190c611b4254415f80fa329a007c433001d057681c8a93028502f60798b59025a082c09881270a161a7c5ec80bd0b860d24616412d825a2d6a0accdaf09fd055e269840c82ab063c01e4153975632d20a8c0b701b237fa0a7c1492096028c47784e109da3eda051c12f0145053609c875f0d3e171409d814d16222c3c5ea8e671b42071432481130d99053613e91010ad23d8c2fd814b9cce2bba0a4c13316e9051e0028918828b00841c4414381e6177a09fc0bf0a2e12cc56541278a16049a09ec5c10e9206fc394413b8a16411c09881c0825b001c7b18aef1cce098c3248cea812302441eb83ab166e164c2ac8b66825739ac08a412981be0d0c1c3412782621a0a05dc387075602ec0fe41238bc2082c675400180021c6a090c0010b39047e0008e7e823b0004238408f8002023a08cc001210d045e000901e822b0004157410b8002050a084c0010539041e0008cc081070004041410580020412081c00107f1040600083e681ef000420140f5800205d2075c0010d7903a600086ce81cf000435c40e580021b4a06dc0011ae1036600086be81af00040bb40d580020602068c0011ad503360008178819300043b840bf80020fb205bc001080d02c600083fc815f00040be40a780020a6a050c001027d02660008d52812f00046a7408980020a3a03fc001054d01f600083f480c70004688404b800233da024c0010801011e0008d28808b000461c4043800232aa020c00107e100fe00081448053000414a401f800205fa00bc00102f5004e000810080130004527400780ee01ac67540038e9209aa000c009000e000400980030052173c53d81190082011401f80130002299c53d8a73001200a400180eb003e005c0038e3b0ade255c021807f1172186c2468ac7159237146f98cd91ce2345c5c98c1f1a3e092c126831f0afa2b841c189ef08ee3a141e986ef008e134c162840d13fa172a023cd0d042a426a022c013001200a42e780010232299c53d8a730006001c27888b90082010e009800114ce29ec5398017000e15bc5af403f8026002401485cf0002046453d8003000e00fc020c40b1a5500fe00085790aee14ac0098a6714f629cc004800301d6005c0038e3b16be01fc45c861b091a2b1c5648cd9062e092c1268f5f007d00a600f80130002001c0148a7314f6299c04680628053000400180eb0026005c004811709e2123406a807f0c362b1c5648dc519b2)))) (q (q (ReplayFast.packedGroup 6 0x21cc4418d5f08421c542268189036202fc00885390272019c09d8fb308662d42019c05f009602bc0038a7100ca274c01080331b2a2dc44ef89ef1d4e21c41d28873110a040402187b3198e287c38b8e7d0736034c08f833f0076038c21980c909c213b407f8577004503fe27684e10102123c5d88bb919b2345c4be8b3102e60cac19480b305ee3574233815680471c5c07184330102015c07f81790bea16542698569074e378c675881316b22c6c088879d05ee008a07fc7170b7e170c44a873d0b96204c10781b917ba2c3413d40c980be1c5c6bc848f01fe15f429a811917fe108c0b384211606118c72c8d3b0b7e032208cc5350102123c61685c302f203246f18bb11772062c66c897d033103fe040848f171e2e4407e8cd91b420c5c2e1815f02ce0cac059832881c725d474a86128087017c02580af000e29c4032803313a62dc46ca89ef074a04044388885110621cc4ec89f100423a9c04089df091e2184021809b1abe0354288839d089a118c19f80bf0dda1c5c69d85bf0bca00ec071843301fa15f40648bb117722ebc66c897d1c4a05cc07f80ef03162c8207fc63f02f90326040848f00ae17d42d684d302f203246f1818d17fd03f65c78b9119b239640c085f481c7020424786db12ea31546248c4d12fa389472c81730bea134c31f8186817f020424786ef0e2a06240d8801100ce10cc05f857d01922ee45d7897d1c4a07c40dd826f02f503260409109019204c413a826904de04d454c81f10c7e1b944be855716ed032604080c917a6071444a86810b2a17d2064c0811b420c5c0f88329037605ec63d8bd1130233642d58198817f02045c68b911c4a368418b8e5903e20ca488481bb040a05ec63d82712059019e040848f0db625d462a8c49189a25f45988e251cb207c4194910904de09cc102868280cb017c025802100ca20b4805877901fd019602f804b004201943de80330a22010a032c05f198e362c6b489bd13b9010e003804b10c234e446980e88067017c4d8889b16e1008602f8d23003a1f5c4f88a290e263652003c109009634ac083804b19ea00cc05784f1083e032429c82e10066032420f80f3000e3c747388144800f02bc01980c9083e010c08a8479090a03cc27887fb16b62f0c003812f026633ac269802119b239c468b905f02d60f842ab86248043107c0a2400780be02bc01980c9083e010c08a87fb182e11e42428b5b01e613c429c8975189631546268cd91ce2345c4be8b151cb204a41c480070042015c2ab86e50b461d240df83c0808702bc01980c9022a107c09c80670086155c2cf806480cf03cc78e855f0561019629c8e890cb202fa019c04b19ea012c06480af033e00c401980648063017c0184065811e14e409c806508b610cc0338417082a13842be8b8f171a33640d48e2503563e92033c0650866116c09c808f0a72038c27680fd17b22f4c5ea8b1515560ee41dd806705fa225c5ac8deb1c5e04f459c8c5706a2261409d864110261b9207ec43308b604e404780fd0232051c2e186810b2a06445a58e590be217d43aa807700d618fa0c8c3b9034a0eea0a3cc2d0321046609c8b0d16920ee41dd81a500cd038e09c85390afa2e3c5c68b9119b208746db8e251b420ee41dd81c501fa038c2e182ff0d02165c2ba884881c710cc22d811100ce2f945f18413163e1d540a3830080cb14e403284e105c1019609c808f0a72051468b8e8918aa312458a8aab1b8638941dc83bb0afa071407e84ed02320694030806507ae0f842cf835b01c5019607780dd046e019413b41a585fa170c5ac86811672038a08cc4d504320d3c2e283a7023106460d38c5b13090466207824307c100ce02f819f009600c4057804b011e03240cf811908b610cc0c8813908f2121429c820d006633640d485c303561a045ec8bd3162a2aac72c910104ee0eec69a8819102606920d5c5970aea057a0d4c05f027233f46168c5b18ce26144d581a717b22f4c5ea8b15027a190462c9100834f33f40e280fd0c7a01843aa859f0e0100ce09c8b0d16922ec45e8803304ee0eec69a81c501fa06960dd81e5074e26020c8c05f0272023c24285390ff631f462f886913d226142e18191034a155c2cf85970a0602fa0d2c48508f22d6459c8b5b027214e40d28bd917a62f545558e590c820ee405f80e3102616da0d2c1c501fa1a045f185950eaa1c020c8cb4917a20c341dc4119815e15ec0648139015e012c0478479090a14e47448c4b18aa31246268cd9162a2aac7128e590776071407e8119017e1b941068d35153609dc0dd81e5074e094208cc7550b3e063c13186491d2500ce5868b4904ee0ee419d81bb069a00ca064c1070232032408a4119809633d2064c05f0192012c0cf8009015e13c420f8119009a14ac1704177989e25d208cc4f1083e02442cf8975189631546248e711a2e370c712857d00a604640bb826d04d2170c342405389e203cc1c384c307122194167862d17fe014c60941778322046607984f116122d141228389031a062c8398bfe812303cc278841f025625d46258c55189233647388d171b8638941258091023215f2095c0f309e214bc23f8b3f0af9032609580c9022904ae09580ae8193017c025819f00120324418804d01d600fc4b386a71a92183c4c781770f6602646918e790c5e08e20bbc0f3083e) (q (ReplayFast.packedGroup 6 0x20c40578523006200b401084f101e6107c01b8cd91ce2345c82f8143071219142aa4037883e03cc3cd853909e22e3c5d8857d08f21fec01c84f70c8a10f45e682d116123d3c126844900d607bc0c2402d80be067c00480310a4602bc07588310006248c01f80d1009a1a9c2df852b0c1e006c010c7b301320084691401b89e203cc20f83ab179a2f1c5848dc31cb209342be81ef03d617e2004c19f000624d4493892d015e002420f80f309e200b42ab859f19ea012c66c8e711a2e0e1c00d852f00a61d6c0fe8bff041600da00dc4f101e6006c5c68b91043a3964028807700d6065c12281df0cf5014688480610185006e27880f30afa2ff423c801b00ee01ac0f590d6803713c4079801b0ff60774028401b81e608341a3824503de05944c8801a80a3017c23c87fb00a231ac3728baf13561d24736404b80be000c49a8927125a067c0578009005a33d42cf855709e203cc20f89231762012c295852f0a6a14943fe805100ee01ac03284f700ce1d240f6406797c618fc5ad862d059e2f345a2838880cb017c496892706c21d6c44a8be318ce1d240df89ab16d901468848be300c233f45ad85f5059e19c41c48f2d0c59012e5c78b0d09e215f45fe8479009601dc03581e5118e19ea025cbb1161a442400d8be300c207a45ad85f5041a010e33c827a805b33d402f8003033e24d4057800909e2107c49689271246010c5868b8f1762014429585790a5e14d4292804b0ffa1b7c371802d22110146278857d17fa11e40258749037e20643248263118e09ea025c0f30892328c2e6404381e6107c66c8e711a2e11fc32280ba805b01ac03b8aeb161a010c54c802d005d010e10581310326077c13c402f87d2195c096402d8e921b92011c52704c613dc028402180be32044e889fb19bd006e88480c68007000c0844007847a07c2001c11500be02bc02580030046008429c883101ca007c08384f101e6001c247857d171e2e4466c8da1062e006c291808102d205fc0b9802b10c21ecc6638717089100ae02f873f1a4607dc3c481bf1861006e27880f3091e14e42be8b8f1ce205ac5c68db719b22e442a083cd0cd6006c27c8f1f0b4a412412682c716a2063c72b83e9026600b467582e519fa269c5ab402180be03940104023822a012c00180e5003e02bc08384f101e6001c2478d3f02ea020429c81390afa2e3c5c68b911ce236dc18b816b0562068a010c07d1ba9007e02f80491ba9000e08a805f000e02bc0258003020e007c20f84f114e21b6c29585391aca259c4f882b91a46331c04c401f80be000c0758831000e02bc247804b14e2148c05c8081002602646638717003e116c21980210a72008c27084ed1eaa0ca47d98b27165e04bc0998db715e20ed41a88b37083205445f840238a720204247857d17220c5c792876702220c2407e402180be012c0098099198e362c05c80eb1062001c06889671a96011400e889f08360c4a00fc081091e25d462a8c4d16623964195832905da007429c8f25124a1d9c36d81b3174e175c2fa84d309ee357200ec05f020200fc4b38ec90d4e0d5c310401380be348c42d80728007041c00380af091e012c001841f01e613c400987fd12ea312c62a8c491ce2370c71283870a5215f405584c317fe14e400f8b3912263492009c05f002602bc003800314e2012c00e8539003e03a42458860803f14e429a852f09e203cc20f8a71091e0204789809112ea155c2cf8c4d039e260a00ec0af000e000c278841f0db5004e057800309e203cc20f8007091e012c39f8d230ef61e2404086db1e2601e402a852f0a6a024405e8b5b0b3e20645f1400380be02bc0038a710096000c295801d002635e422f8a4d13a612e42b884230872040400f89df13de290c69280210f66331c38b839b1cfa0cfc069811f0076038c22d8433019203fc27080228043001c02580af14e2000c009845f013612e200fc05f13a643c46bb8d5a8027017c00e8003015e29c402580132016290c3bc80208027017c00e8003015e001c538804b002627cc4f789f1143a34944fa89dd11a6263c3bc889f08421bb4234873c8027017c00e80030a5602bc0038a71091e012c010898b131e272c0928d491afa04e446d8cc311ea03a44308a210026007c1d082bd0582004401585bf005e25d422d8033164e2e34191857d09c213b47aa40339b6e38941dd86810a162d42017c139091e31546248aab1b8638942f090210afa1a0401a8e088043017c4ee8d8b038d007602f80af14e2012c691801d004227444f8889b19bd008602f800700961dec04080af14e2348c4f887d7000614ac247802f1446026c26e897f1a921b6c2be813908b610cc5c78b8d1f66389417981a68007017c057800714e2123c025802100ca35e44ec80330ffa20b48058cc70dde43c44ef89ef147e34940408043111a2284033845b0866044404d8a2b17ca108426e8b1f089a02fc2be853902020cdc08d80030552172c5f18bd1041e155c5ee40bf971a2e44712831705520ca409c81350605019e02f80810ffa123c4ba8c5518922cc47128329024e019c29a85390202351408d80a10d0a00446ee4067810225d46268e592212123c62a8b3106522c543fe86db09c213b4033873b0ece2494076823701c5019e02f87fd020220cc6a2811b04fd010e69280810dde29c424788710136) (ReplayFast.packedGroup 6 0x1ac301402b8006200c079848d083e0f5c1d585930c863c344ba83c70885008e0018bcd1a2e2c24625902f0cb625d2010c8db1901007602f80f7007e259c3c28ee28027000c02f8005000e03dc03f80f3091a12cc20f8751101a214c60d8c2519b2345c58a814307ae134c009904d00b214ac010401380061234002841f01e61d4440688531836345c1d5850b07ae134c2c984c919b211fc60f8e67184a25f4537800709ba3dd422682631e9e00ba002c003000a25540018a75000b000c02f8013000a1d4400e80250092375408e8d3f01c2123c40680810a7204e401181050a4239f485582c10f66018c6128c1f12fa2c545988dc317aa399c0fc873b064215f421b8647085e13047aa4023800614e43a8848d10a630944be8b151b86053c2be401d8006004c0028751000e01fc246801d024220344298c1b184a307c66c897d162a2aac5ea8c4f004604e402e843722021a140e281271d12116c015807500d217f2015c003091a004c002875120722b9c7b18159021e07840a640238006017c28b80b11a363ff44f9816e803b017c0018007016201fc0098517000a1d44040801d004601740168c25183e25f45988c4f1cce25d43238433018a311c23a8615005500b6001805f000a004c00380b100fe12343a888530ffa00b430a8c46805b017c00180b10a2e00ac24f89690b0627cc045402b80be1aac2c7402380be145c0588d1b007e259c79b8ffc803b000c02f80050102001c03f848d0ea220344298c1b184a307c66c897d162a399c81c8ae70c920ef4463801d0a56346c010c13902b5007600180050ea22b9c058807f2072123400985171ffa163c25e847502b23d8c06e824a8027000c009870e8037000c3a8806907b9004e5398002800b000c0028009004a29d402f80130a2e040c1b58db9131e0b64204401380be0e4c09f40099c76000a003ca7b000500160018a6b1a5629bc001c109022a041c02f800501ca004c0238021003a02bc001800700123e5c066810c801303cc278848f0a7215f45c78e7102d62e4418b8da119b201bc04081bd037e3af400d85570891001e02f800300420074057800501ca004c023848f0a7213c42be8b911b4234fc0048169010205cc015400380be00740798021015e13c400280e5008e123c29c857d171e39c40b58b8d043a000c4a08139000e169429483890952056c16381bd0cf233f40918276800f017c00e8021015e00140728047091e14e4278857d172600c400180231a7e25040798b8f1ce205ac5c883171b422e3410e846d19fa001c0168cea806304e407983430416142c559402d80ea03e2011c94101e613c424785390afa2e3c738816b1722368468b8169010219cc40c881302e618b47464013820e017c00e80af09e615040108539000603cc1e680230f360ccc016848f0afa2e3c5c68b9119b239c410e866b02860934221816b070e0e240c783e907520eb4163827f0e4230c438f8b5700262d6a016c3cd0a8213f419980f30272250449d8539091e15f45c78b8d19b239c410e866b028609342218387071212a40ad818f07d20ea41638721157d008e00280e50006248c05b8d08804300140728003124601f4684401d800a0394001892300923422002c115000a042200dc1130a35004e126824b0316048a003c495026a01a40dd81131192316413f40058306041c0cf8005000e004c004c05f015e000c4918099198e362c15c8f8713e626f42b8845f13b9001e02f819f000a148c05780eb106200240018923007e0344353860f000e006c3d980991a4635543178e79139a08e200dc05f09e203cc20f85bf091e248c095801b075614ac29a8bcd16e2008401d819c800f017c01f80eb1062000c49180b90026040404c8cc7003a0ae402283cf0de5001602f80030012067c49a80af000e13c4079841f00220014245860080432c245a2844302860b92008c20f0aae05c4651824a800f017c0018935033e001c3bd8d250c0227bc42a8547198d001e02f8009033e000c49a80af091e24b44938923000e1ecc2ab8021000a13740604005891e0204016892d124e24d40028d1712e6123c040802d002201445c88bb90afa25f4598852f0a6a22240a08be28043155c040802d01de037411f83e903e22bbc5968e6706564424010401181020c5c72c832b2212014406e8020800b02042478b29171e2ec4194832b0afa4424010853517c6001424d400792e6017c49a8101002213b4270848f124e008c68b80071026083c2ac8bdd081e27a427b875b18f1001e040802d125a249c49a8031177225f4598809f065219144198006804713b42708081091e24b4493893515d62c345948bb106520cac05988330aee13dc0f885f50466010a008c081091e24b44938935124625cc0088cd91a2e008c29785350096065401b404b80be3364409820f0ab209245ee818d137627a201bc02d00622ee44be81991ec606343a48aa2806344240308201081d00b60b9814b00ad008e493892d12e60204247857d171a2e4410e8da1062e39640b9832b2212173407780dd0042204c1078559049209ec0f18022804301845058c74802302042478aeb16522e3c5d88bd102e60ca42be910905da14ac29785350d2e046c0508011004217345e68b0902ce309c125402181ba37742fa85af00c2204c33f400980be067c00189230012))) (q (q (ReplayFast.packedGroup 6 0x25042d38087081a14b433786750afa00cc5c6401781e600242478081002e306c6128e711662370c0b5857d0a5a068a00bc003001212343a8808102ba03cc247800120622a840078cd91ce240bc125816b0dca2f8c57e84e708da225475e85f906b22cba002c00300be29cc0038001004e006c0038d3f000a007c00b801c800b000c0048081091e1d4460d8c25183e33644be8b311b862f54733904b207215f418586470a5a2d6458c82d706420ec41d78004803b000c0048a73000e34fc040801f0092006c247801d01aa008200ec003091a2a843a89031001202042478001003a1054296857d1722368418b8e59209605cc0fb86471d761b941788b1d00e10076001848d0ea2214c3fe8aa1206200240408001003a063481c8aeb15d233640b38249135a03bc06e820915f2378c14582f1026e06e47ef401d8012123c0078b5b19b20072010c44d05de0c2c2888b9117da39f200ec003091a000457d8be3031e26b200dc00300be29cc003848d0012123c00087510ade255c06d80e1010203cc278815d00361ff44298c1b184a33644be8dc3049607dc2be84c5019d006e02f8013a1523a12004c0010012029a002c003091a00047178b5b00261ffc402800480271a1434185c50069003e00180010ea22bac5c7857d0a5a14cc5aa8e2f15be05543724005804602b2000c0030002009453c800300be00040128005002600b46c4801b0a82347c45d89ef001e1ff46d687ab08d6272c2b884cb1449003e001805f000200b46c480050036150468f89ef1f0e34fc0078025002614e401c81690f6622e451180a5071d006e0008d3f0006017c01087fd000200b46c48025000a007400d84f10139006e001800f010200844048803000200942478005002614e43a8857d171e2e447388da11cb204a400d80fa804300040178d21000606fc01c854b091a0004012800f091e0014009853900621074010812f02662bbc6d08b2d17222ff42be84df044237c457b82c508320bbc190402f8006017c00080390942152c24685990f660094002894d17c600bc03d8586805f000c0008025001e123c00280130a7200ba01cc00300020094007848f006e02043a88853184a25f40fc80130a7200140b48dc317fa2b9c2be858709323c8c73440378a26000a016c001005a34fa017c57d005e2e3410e8148805f15f45c78e71025216946f1402d8006004c09c880d00020094007848f000a14e43a88081005e16642a5802d00622f8c66885870afa2e3c5c88e71062e05ac75e403180060004012800f091e004c29c8751037e3df457681f6805f000c0078081002604e44068001004a123c00285390ea2214c60d8c25183e345c4be8b151662370c5ea8e67003607e413e8f7d17fa15f421b864702c6184c26f837b1eaa0c82016c0030a96166409c8001004a001406f80f10b520fa45208b1117aa19fc2e281a080270004007801d1a7e05b40ba80130f6600ae02f90ac8043000c3a881f715da09ea009c00301020004012848f000a1d440318c25183e25f45988e6700362b9c3238013087e0ca42fc889918f50076001800114e60092009c00301020004012848f000a1d444068853184a307c30e897d1662399c06f80f115ce0254194400f9a5600060018a75000e01fc0018001000a004c003841f0ea21234049800f003a214a007c003000a004c000841f091a03cc3cd800701260084401880912ea312c62a8cd91ce2345c4be8aab07ae0eac007802b00d2187c10580b50a8a2f6a015c0031012200c00280f3091a1d443ef8ad50047063c372400f800600142468143101203cc3cd886710ca0d1426c835d070a003c133831b04da0ed2007c0031012200c406875115ce1f7c5ad8bad0dca174c258850519d50006001805f0042004c0038005083e010403f848d01e6008c60d8d170756183c007800101ce00fc4b38ee30d4e1a9441b85dd0bb62364189849f1f35003e001805f000e01fc2468005083e03cc0118c1b1a2e0eac66c847f0286307c6278c25162a25f47388d1b0082004c406800f14de25d4491892d0cee00ac31b8255067e137447e88a48057000c00280f3091a107c3a88869017638bc23e81bd0fe23672011c00300be001c03f848d1a3601043a8885314de1ff44068743007e008c77140218026001c010807f000602043a8800519a2001c20f848d01e6015404986030f3625d42c98b5b18a6369c4298e1718050086001805f002602040028007083e1d440208d1b00fe12340798a6f0c0613dc010803f12ce3b8c01187fd10a6306c60f8d17189e399c1d589750bf2239c0cd402380be3a1404289f31eea3ff2010c003000a03cc246841f0ea2203430e88528027004c67a401d82ee307a009c00314de001400380f700fe03cc24684b3083e004c00e879b0046306c6128c1f19b239c468b8b15189e0f5c32284d306ea4134295802b10120084016402b800a107c0518149153200e44ba40238006001400384b314de004c00e80f700fe03cc246841f0ea2214c70b88030042008c26e904d0a5600b45e68bc700562c2472c886309ee192465a8603174e2eb40358b65046a2a62016c003100603cc246841f07ae0eac2c986431e1a25d411880b480572f1c68b8e59189625d44978fe30c86054a011c00310060014079848d083e1d440158bcd00462c2427b84430d0e) (ReplayFast.packedGroup 5 0x672000c00900be000c000808c8057002402f81f4805300043db402780be00247c340258012017c6c4402380021292010c05f1959007e0008082803b0004103401b8012017c74c40198012036200bc05f13e50056004862e800b001453c800280270024318401180121a9a007c0071a7d00260008097000a000c53c80010052000c002800909e2001c00780151a55003e00180050016002407984f1091a001c69f8d2b002204ac0098423001e306c6128c1919b239c468b8dc30496110c31d857d0a6a09a41328bff16720d4c31b8381185a426417c806c801f001400180010016004c2118009000e34ac2468011025634fc40680f309e2385c429874d001e347c29a88db0afa2e3c66c8e7104960934221898918020b14715401380be000c00389571a922d7c6c58999084227cc742802b0f3e2112008c0050002000c00480071a5634fc07984f1091a120c23b80190022306c60f8cd91ce2345c733824d0886004a008c00300be00140008011000e002c69f80091a5615e423b848308ea2034079848d1c2e214c39f874d001e12f4106815f15fe347c10e89ef211a09ec51281b908820db2008c0050002000c0038d3f001234ac00c8477090603cc278848d010602a40088c1b183e33647388d171cce0934009c15f0c762d645ad8b3909320d4c1c082c517c21d3472040118006000402f8007001605d406b80831a5611d44ab807d101a1234429873f1a3e22bc846836513ba013c764400f800a000c02f800901e613c45ad8e2f17c631f42ac8011151210fc4f4400b800629cc0024009800a000c0008a79011d001e0018a7b000b002c000c001014e0004044800314f2000c002800709e229ec08e400780be000c0028001000e362406c81170216210c74c85bf0012123c3a88a73006e0204006852b0afa30d45c8400d80be3a145b88a8d13e2067400685fe800b000c53c80070012006c69f8081001e3094598892500060014004848f000e34fc0408751001e30944be81f9047a307c733864703ee412c5ea8b311836345c27684e1003612340008b591aba0c8417982f118163d541ed8607100a170446e867c801f000c02f8a73000e0014278848d00021d4442987fd1176009c02f894f002500160018009003612342478001000a03cc00b800f1836309466c8e711b86417c0a1902f0afa0c2c2968b5b17422bec04381610b4d003e00180f30012123424780010ea240c4550801d15d62e3c007830b031a050c161815d007a2c1403a806915c62d0485c401d8006123455087512062214c00b80f30012123c0008cd91ce2345c82f902f02d6178c3728be3129a11b457e8cfd168e)) (q (ReplayFast.packedGroup 2 0x347a001c007004a006468480cd001a001c0128019000a003c00580010036004468f8009002a23dc02d8029000600aa006c007004a002c00080050046005c0164009800a001c01280190016000400d800f0022002468f801511ee00a4013802b003a1bb44e5870d00410026004800c805b017c065400380be) (ReplayFast.packedGroup 0 0xc0028007004a00640058d090002007c07a80110026)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  intro h16 h24 h40 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2385,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z602 80),(R Z3154 u121 121),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1243,Z3737,Z1243,Z1243⟩,(R u116 Z1852 116)⟩,⟨⟨Z161,(R u116 (R u113 Z2550 113) 116),Z161,Z161⟩,⟨(R u80 Z752 80),(R u64 Z3287 64),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1404,Z3875,Z1404,Z1404⟩,(R Z2000 u40 40)⟩,⟨⟨Z285,Z2737,Z285,Z285⟩,⟨(R Z960 u17 17),Z3452,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1525,Z2143⟩,⟨⟨(R u80 Z394 80),Z2960,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1116 u24 24),Z3603,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u80 Z1635 80),Z2269⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2405,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z643 u9 9),Z3203,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3762,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1891⟩,⟨⟨Z190,(R u116 (R u113 Z2605 113) 116),Z190,Z190⟩,⟨(R u80 Z814 80),Z3332,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1428,Z3903,Z1428,Z1428⟩,Z2024⟩,⟨⟨Z304,Z2759,Z304,Z304⟩,⟨(R Z1010 u24 24),Z3503,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1546,(R u41 Z2182 41)⟩,⟨⟨(R Z481 u9 9),Z2999,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1146 u118 118),Z3639,(R Z1146 u118 118),(R Z1146 u118 118)⟩,Z1730,(R u105 Z2307 105)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2427,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z690,Z3252,Z690,Z690⟩,⟨(R u89 Z1320 89),Z3820,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1933⟩,⟨⟨(R u65 Z225 65),(R u116 Z2668 116),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z883,Z3372,Z883,Z883⟩,(R u25 Z1453 25),Z2067⟩,⟨⟨Z333,Z2806,Z333,Z333⟩,⟨Z1044,Z3531,Z1044,Z1044⟩,Z1568,Z2228⟩,⟨⟨Z520,(R Z3051 u121 121),Z520,Z520⟩,⟨Z1176,Z3668,Z1176,Z1176⟩,Z1770,Z2341⟩⟩,⟨⟨⟨Z141,(R Z2482 u128 128),Z141,Z141⟩,⟨Z724,(R u64 Z3271 64),Z724,Z724⟩,⟨(R u89 Z1369 89),Z3852,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R Z1971 u118 118)⟩,⟨⟨Z258,(R u49 Z2687 49),Z258,Z258⟩,⟨Z926,Z3425,Z926,Z926⟩,Z1503,(R u41 Z2086 41)⟩,⟨⟨Z353,Z2830,Z353,Z353⟩,⟨Z1082,Z3566,Z1082,Z1082⟩,Z1589,Z2244⟩,⟨⟨Z568,Z3108,Z568,Z568⟩,⟨Z1200,Z3703,Z1200,Z1200⟩,Z1809,Z2366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2389,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z618,(R u64 Z3162 64),Z618,Z618⟩,⟨Z1247,Z3745,Z1247,Z1247⟩,(R u116 Z1856 116)⟩,⟨⟨Z175,(R u113 Z2557 113),Z175,Z175⟩,⟨Z768,Z3319,Z768,Z768⟩,⟨Z1408,Z3887,Z1408,Z1408⟩,Z2005⟩,⟨⟨Z289,Z2744,Z289,Z289⟩,⟨Z969,Z3458,Z969,Z969⟩,Z1534,(R u105 Z2148 105)⟩,⟨⟨Z459,(R Z2971 u57 57),Z459,Z459⟩,⟨(R Z1121 u24 24),Z3612,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u80 Z1644 80),Z2276⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2412,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z666 u73 73),(R (R Z3208 u118 118) u128 128),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u25 Z1291 25),Z3767,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1900⟩,⟨⟨Z194,(R u113 Z2615 113),Z194,Z194⟩,⟨(R u80 Z818 80),Z3338,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1432,Z3909,Z1432,Z1432⟩,Z2028⟩,⟨⟨Z308,Z2791,Z308,Z308⟩,⟨(R (R Z1014 u24 24) u52 52),Z3509,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1551,Z2195⟩,⟨⟨Z497,(R Z3020 u57 57),Z497,Z497⟩,⟨Z1161,Z3647,Z1161,Z1161⟩,(R Z1737 u33 33),(R u105 Z2314 105)⟩⟩,⟨⟨⟨Z113,Z2434,Z113,Z113⟩,⟨(R Z694 u16 16),(R Z3258 u128 128),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u89 Z1324 89),Z3826,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1943⟩,⟨⟨(R u65 Z233 65),(R u116 Z2672 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z897,Z3394,Z897,Z897⟩,Z1471,Z2071⟩,⟨⟨Z341,Z2815,Z341,Z341⟩,⟨Z1052,Z3538,Z1052,Z1052⟩,Z1572,Z2232⟩,⟨⟨Z531,(R Z3076 u52 52),Z531,Z531⟩,⟨Z1181,Z3675,Z1181,Z1181⟩,Z1774,Z2345⟩⟩,⟨⟨⟨Z149,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z149,Z149⟩,⟨Z738,(R u64 Z3275 64),Z738,Z738⟩,⟨(R u89 Z1379 89),Z3856,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R Z1975 u118 118)⟩,⟨⟨Z262,(R u49 Z2694 49),Z262,Z262⟩,⟨(R Z933 u81 81),Z3432,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1510,(R u105 Z2102 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z2834,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1093 u81 81),Z3572,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1596,Z2255⟩,⟨⟨Z575,(R Z3127 u57 57),Z575,Z575⟩,⟨Z1231,Z3710,Z1231,Z1231⟩,(R Z1817 u97 97),Z2370⟩⟩⟩,⟨⟨⟨⟨Z35,Z2396,Z35,Z35⟩,⟨Z626,(R u64 Z3174 64),Z626,Z626⟩,⟨Z1253,Z3753,Z1253,Z1253⟩,Z1873⟩,⟨⟨Z179,(R u49 Z2587 49),Z179,Z179⟩,⟨(R u80 Z806 80),Z3323,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1412,Z3891,Z1412,Z1412⟩,Z2012⟩,⟨⟨Z293,Z2748,Z293,Z293⟩,⟨(R Z985 u81 81),Z3464,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1538,(R u105 Z2152 105)⟩,⟨⟨Z473,Z2987,Z473,Z473⟩,⟨Z1126,Z3616,Z1126,Z1126⟩,Z1712,(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2416,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z676,(R u64 Z3220 64),Z676,Z676⟩,⟨(R u25 Z1296 25),Z3774,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1913⟩,⟨⟨(R u1 Z201 1),(R u116 Z2660 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u80 Z822 80),Z3343,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1437,Z3915,Z1437,Z1437⟩,Z2059⟩,⟨⟨Z315,Z2795,Z315,Z315⟩,⟨(R u116 Z1024 116),Z3515,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1557,(R u105 Z2200 105)⟩,⟨⟨(R Z506 u73 73),Z3030,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1166,Z3653,Z1166,Z1166⟩,Z1752,Z2326⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z2447 64),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u80 Z701 80),(R Z3262 u128 128),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u25 Z1343 25),Z3830,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R Z1948 u40 40)⟩,⟨⟨Z244,(R u116 Z2676 116),Z244,Z244⟩,⟨Z902,Z3412,Z902,Z902⟩,(R u89 Z1484 89),Z2075⟩,⟨⟨Z345,Z2819,Z345,Z345⟩,⟨(R Z1067 u17 17),Z3543,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1581,Z2236⟩,⟨⟨Z548,(R u116 Z3086 116),Z548,Z548⟩,⟨Z1187,Z3682,Z1187,Z1187⟩,Z1784,Z2350⟩⟩,⟨⟨⟨Z153,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z153,Z153⟩,⟨Z742,(R u64 Z3279 64),Z742,Z742⟩,⟨(R u89 Z1383 89),Z3866,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1989⟩,⟨⟨Z266,(R u113 Z2718 113),Z266,Z266⟩,⟨Z942,Z3437,Z942,Z942⟩,Z1514,(R u41 Z2118 41)⟩,⟨⟨(R u80 Z381 80),Z2840,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1101,Z3582,Z1101,Z1101⟩,Z1600,Z2260⟩,⟨⟨(R Z586 u16 16),Z3134,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1235,Z3719,Z1235,Z1235⟩,(R (R Z1839 u40 40) u52 52),Z2374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2400,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z633,Z3183,Z633,Z633⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3758,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1880⟩,⟨⟨Z183,(R u49 Z2591 49),Z183,Z183⟩,⟨(R u80 Z810 80),Z3327,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1418,Z3897,Z1418,Z1418⟩,Z2018⟩,⟨⟨Z299,Z2752,Z299,Z299⟩,⟨Z991,Z3493,Z991,Z991⟩,Z1542,(R u41 Z2171 41)⟩,⟨⟨Z477,Z2991,Z477,Z477⟩,⟨Z1142,Z3620,Z1142,Z1142⟩,Z1726,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2423,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z680,Z3248,Z680,Z680⟩,⟨(R u89 Z1316 89),Z3803,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1924⟩,⟨⟨(R u1 Z212 1),(R u116 Z2664 116),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u80 Z826 80),Z3363,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1441,Z2063⟩,⟨⟨Z320,Z2802,Z320,Z320⟩,⟨(R u116 Z1031 116),Z3522,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1561,(R u105 Z2210 105)⟩,⟨⟨Z512,Z3042,Z512,Z512⟩,⟨(R Z1172 u24 24),Z3660,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1761 u97 97),Z2333⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u80 Z2470 80),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 Z711 80),(R u64 Z3267 64),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u25 Z1355 25),Z3843,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1957⟩,⟨⟨Z251,(R u116 Z2680 116),Z251,Z251⟩,⟨Z920,Z3418,Z920,Z920⟩,(R u89 Z1492 89),Z2080⟩,⟨⟨Z349,Z2823,Z349,Z349⟩,⟨Z1072,Z3559,Z1072,Z1072⟩,Z1585,Z2240⟩,⟨⟨(R Z562 u73 73),(R u116 Z3093 116),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1196,Z3688,Z1196,Z1196⟩,Z1796,Z2359⟩⟩,⟨⟨⟨Z157,(R u49 Z2529 49),Z157,Z157⟩,⟨(R Z746 u16 16),(R u64 Z3283 64),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1400,Z3870,Z1400,Z1400⟩,Z1994⟩,⟨⟨Z277,(R u113 Z2725 113),Z277,Z277⟩,⟨Z946,Z3446,Z946,Z946⟩,Z1518,(R u41 Z2123 41)⟩,⟨⟨(R u80 Z387 80),(R u116 Z2873 116),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1105,Z3595,Z1105,Z1105⟩,(R u64 Z1613 64),Z2265⟩,⟨⟨(R Z591 u16 16),Z3141,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1239,Z3730,Z1239,Z1239⟩,(R (R Z1843 u40 40) u52 52),Z2379⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2386,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z603 80),(R Z3156 u121 121),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1244,Z3738,Z1244,Z1244⟩,Z1853⟩,⟨⟨Z172,(R u116 (R u113 Z2551 113) 116),Z172,Z172⟩,⟨(R u80 Z755 80),(R u64 Z3288 64),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1405,Z3878,Z1405,Z1405⟩,(R Z2001 u40 40)⟩,⟨⟨Z286,Z2738,Z286,Z286⟩,⟨(R Z962 u17 17),Z3454,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1528,(R u105 Z2144 105)⟩,⟨⟨(R u80 Z396 80),(R Z2967 u57 57),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1117 u24 24),Z3604,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u80 Z1638 80),Z2271⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2408,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z644 u9 9),(R (R Z3205 u118 118) u128 128),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1288,Z3763,Z1288,Z1288⟩,(R Z1896 u33 33)⟩,⟨⟨Z191,(R u113 Z2612 113),Z191,Z191⟩,⟨(R u80 Z815 80),Z3333,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1429,Z3904,Z1429,Z1429⟩,Z2025⟩,⟨⟨Z305,Z2787,Z305,Z305⟩,⟨(R (R Z1011 u24 24) u52 52),Z3505,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1547,(R u41 Z2183 41)⟩,⟨⟨(R Z483 u9 9),Z3004,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1147 u118 118),Z3641,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z1731,(R u105 Z2308 105)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2428,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z691,Z3253,Z691,Z691⟩,⟨(R u89 Z1321 89),Z3821,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1934⟩,⟨⟨(R u65 Z226 65),(R u116 Z2669 116),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z894,Z3375,Z894,Z894⟩,(R u25 Z1458 25),Z2068⟩,⟨⟨Z335,Z2807,Z335,Z335⟩,⟨Z1045,Z3533,Z1045,Z1045⟩,Z1569,Z2229⟩,⟨⟨Z521,Z3052,Z521,Z521⟩,⟨Z1177,Z3670,Z1177,Z1177⟩,Z1771,Z2342⟩⟩,⟨⟨⟨Z146,(R u49 Z2490 49),Z146,Z146⟩,⟨Z735,(R u64 Z3272 64),Z735,Z735⟩,⟨(R u89 Z1370 89),Z3853,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1972⟩,⟨⟨Z259,(R u49 Z2688 49),Z259,Z259⟩,⟨Z927,Z3427,Z927,Z927⟩,Z1504,(R u41 Z2090 41)⟩,⟨⟨Z354,Z2831,Z354,Z354⟩,⟨Z1083,Z3568,Z1083,Z1083⟩,Z1593,Z2246⟩,⟨⟨Z569,Z3109,Z569,Z569⟩,⟨Z1228,Z3704,Z1228,Z1228⟩,Z1810,Z2367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2390,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z620,Z3167,Z620,Z620⟩,⟨Z1248,Z3747,Z1248,Z1248⟩,(R u116 Z1860 116)⟩,⟨⟨Z176,(R u113 Z2558 113),Z176,Z176⟩,⟨Z776,Z3320,Z776,Z776⟩,⟨Z1409,Z3888,Z1409,Z1409⟩,Z2006⟩,⟨⟨Z290,Z2745,Z290,Z290⟩,⟨Z979,Z3460,Z979,Z979⟩,Z1535,(R u105 Z2149 105)⟩,⟨⟨Z470,Z2983,Z470,Z470⟩,⟨Z1122,Z3613,Z1122,Z1122⟩,(R u80 Z1646 80),(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2413,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z669 u73 73),(R (R Z3210 u118 118) u128 128),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u25 Z1292 25),Z3769,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1901⟩,⟨⟨(R u1 Z195 1),(R u113 Z2616 113),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z819 80),Z3339,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1433,Z3910,Z1433,Z1433⟩,Z2029⟩,⟨⟨Z309,Z2792,Z309,Z309⟩,⟨(R (R Z1015 u24 24) u52 52),Z3510,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1553,(R u105 Z2197 105)⟩,⟨⟨Z498,(R Z3021 u57 57),Z498,Z498⟩,⟨Z1163,Z3649,Z1163,Z1163⟩,Z1749,(R u105 Z2319 105)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2435,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z695 u16 16),(R Z3259 u128 128),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1340,Z3827,Z1340,Z1340⟩,(R Z1945 u40 40)⟩,⟨⟨(R u65 Z237 65),(R u116 Z2673 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z898,Z3395,Z898,Z898⟩,(R u89 Z1474 89),Z2072⟩,⟨⟨Z342,Z2816,Z342,Z342⟩,⟨Z1056,Z3539,Z1056,Z1056⟩,Z1573,Z2233⟩,⟨⟨(R Z536 u9 9),(R u116 Z3080 116),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1182,Z3677,Z1182,Z1182⟩,Z1775,Z2347⟩⟩,⟨⟨⟨Z150,(R u113 Z2506 113),Z150,Z150⟩,⟨Z739,(R u64 Z3276 64),Z739,Z739⟩,⟨(R u89 Z1380 89),Z3857,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1976 u118 118)⟩,⟨⟨Z263,(R u49 Z2698 49),Z263,Z263⟩,⟨(R Z934 u81 81),Z3433,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1511,(R u105 Z2106 105)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z2835,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1094 u81 81),Z3575,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1597,Z2256⟩,⟨⟨Z579,(R Z3130 u57 57),Z579,Z579⟩,⟨Z1232,Z3712,Z1232,Z1232⟩,Z1818,Z2371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2397,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z627,Z3175,Z627,Z627⟩,⟨(R u25 Z1256 25),Z3755,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1874⟩,⟨⟨Z180,(R u49 Z2588 49),Z180,Z180⟩,⟨(R u80 Z807 80),Z3324,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1413,Z3892,Z1413,Z1413⟩,Z2015⟩,⟨⟨Z294,Z2749,Z294,Z294⟩,⟨(R Z986 u81 81),Z3465,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1539,(R u105 Z2153 105)⟩,⟨⟨Z474,Z2988,Z474,Z474⟩,⟨Z1127,Z3617,Z1127,Z1127⟩,Z1723,(R u41 Z2288 41)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2417,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z677,(R u64 Z3221 64),Z677,Z677⟩,⟨(R u25 Z1298 25),Z3776,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1919 u97 97)⟩,⟨⟨(R u1 Z206 1),(R u116 Z2661 116),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u80 Z823 80),Z3347,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1438,Z3916,Z1438,Z1438⟩,Z2060⟩,⟨⟨Z317,Z2796,Z317,Z317⟩,⟨(R u116 Z1025 116),Z3517,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1558,(R u105 Z2207 105)⟩,⟨⟨(R Z507 u73 73),Z3031,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R Z1169 u24 24),Z3654,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1755,Z2329⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2457 u16 16) u40 40),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u80 Z708 80),Z3263,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u25 Z1344 25),Z3831,(R u25 Z1344 25),(R u25 Z1344 25)⟩,(R Z1950 u40 40)⟩,⟨⟨Z247,(R u116 Z2677 116),Z247,Z247⟩,⟨Z903,Z3413,Z903,Z903⟩,(R u89 Z1486 89),Z2076⟩,⟨⟨Z346,Z2820,Z346,Z346⟩,⟨(R Z1068 u17 17),Z3553,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1582,Z2237⟩,⟨⟨Z557,(R u116 Z3087 116),Z557,Z557⟩,⟨Z1190,Z3683,Z1190,Z1190⟩,(R Z1786 u33 33),Z2352⟩⟩,⟨⟨⟨Z154,Z2522,Z154,Z154⟩,⟨Z743,(R u64 Z3280 64),Z743,Z743⟩,⟨Z1392,Z3867,Z1392,Z1392⟩,Z1991⟩,⟨⟨Z267,(R u113 Z2719 113),Z267,Z267⟩,⟨Z943,Z3439,Z943,Z943⟩,Z1515,(R u41 Z2119 41)⟩,⟨⟨(R u80 Z384 80),(R u64 Z2842 64),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1102,Z3589,Z1102,Z1102⟩,Z1605,Z2261⟩,⟨⟨(R Z587 u16 16),Z3135,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1236,Z3725,Z1236,Z1236⟩,(R Z1840 u40 40),Z2375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2401,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z634,Z3190,Z634,Z634⟩,⟨(R u89 Z1272 89),Z3759,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1881⟩,⟨⟨Z184,(R u116 (R u113 Z2602 113) 116),Z184,Z184⟩,⟨(R u80 Z811 80),Z3328,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1425,Z3898,Z1425,Z1425⟩,Z2019⟩,⟨⟨Z300,Z2753,Z300,Z300⟩,⟨Z992,Z3495,Z992,Z992⟩,Z1543,(R u41 Z2172 41)⟩,⟨⟨Z478,(R Z2994 u121 121),Z478,Z478⟩,⟨(R Z1143 u118 118),Z3632,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1727,(R u41 Z2295 41)⟩⟩,⟨⟨⟨Z88,Z2424,Z88,Z88⟩,⟨Z681,Z3249,Z681,Z681⟩,⟨(R u89 Z1317 89),Z3810,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1930⟩,⟨⟨(R u1 Z213 1),(R u116 Z2665 116),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u80 Z827 80),Z3366,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1444,Z2064⟩,⟨⟨Z329,Z2803,Z329,Z329⟩,⟨(R u116 Z1034 116),Z3524,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1562,(R u105 Z2212 105)⟩,⟨⟨Z517,Z3043,Z517,Z517⟩,⟨(R Z1173 u24 24),Z3661,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z1762 u97 97),Z2338⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u80 Z2474 80),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u80 Z712 80),(R u64 Z3268 64),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u25 Z1357 25),Z3847,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1959⟩,⟨⟨Z255,Z2681,Z255,Z255⟩,⟨Z921,Z3420,Z921,Z921⟩,Z1497,Z2081⟩,⟨⟨Z350,Z2827,Z350,Z350⟩,⟨Z1076,Z3560,Z1076,Z1076⟩,Z1586,Z2241⟩,⟨⟨(R Z564 u73 73),(R u116 Z3098 116),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1197,Z3697,Z1197,Z1197⟩,Z1797,Z2363⟩⟩,⟨⟨⟨Z158,(R u49 Z2531 49),Z158,Z158⟩,⟨(R Z747 u16 16),(R u64 Z3284 64),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1401,Z3871,Z1401,Z1401⟩,Z1997⟩,⟨⟨Z281,(R u113 Z2726 113),Z281,Z281⟩,⟨Z953,Z3447,Z953,Z953⟩,Z1519,(R u41 Z2124 41)⟩,⟨⟨(R u80 Z388 80),(R u116 Z2885 116),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1113,Z3598,Z1113,Z1113⟩,(R u64 Z1619 64),Z2266⟩,⟨⟨(R u80 Z592 80),Z3145,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1240,Z3732,Z1240,Z1240⟩,(R (R Z1844 u40 40) u52 52),Z2381⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2387,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z604 80),(R Z3157 u121 121),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1245,Z3741,Z1245,Z1245⟩,(R u116 Z1854 116)⟩,⟨⟨Z173,(R u116 (R u113 Z2552 113) 116),Z173,Z173⟩,⟨(R u80 Z758 80),Z3317,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1406,Z3880,Z1406,Z1406⟩,(R Z2002 u40 40)⟩,⟨⟨Z287,Z2742,Z287,Z287⟩,⟨Z967,Z3455,Z967,Z967⟩,Z1529,(R u105 Z2145 105)⟩,⟨⟨(R u80 Z399 80),(R Z2968 u57 57),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1118 u24 24),Z3608,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u80 Z1640 80),Z2272⟩⟩,⟨⟨⟨Z61,Z2410,Z61,Z61⟩,⟨Z658,(R (R Z3206 u118 118) u128 128),Z658,Z658⟩,⟨(R u25 Z1289 25),Z3764,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R Z1897 u33 33)⟩,⟨⟨Z192,(R u113 Z2613 113),Z192,Z192⟩,⟨(R u80 Z816 80),Z3335,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1430,Z3907,Z1430,Z1430⟩,Z2026⟩,⟨⟨Z306,Z2789,Z306,Z306⟩,⟨(R (R Z1012 u24 24) u52 52),Z3506,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1548,(R u41 Z2185 41)⟩,⟨⟨(R Z484 u9 9),Z3007,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1148,Z3642,Z1148,Z1148⟩,(R Z1733 u33 33),(R u105 Z2309 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2430,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z692 u16 16),Z3254,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u89 Z1322 89),Z3823,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1941⟩,⟨⟨(R u65 Z227 65),(R u116 Z2670 116),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z895,Z3392,Z895,Z895⟩,(R u25 Z1459 25),Z2069⟩,⟨⟨Z336,Z2809,Z336,Z336⟩,⟨Z1046,Z3534,Z1046,Z1046⟩,Z1570,Z2230⟩,⟨⟨Z529,Z3068,Z529,Z529⟩,⟨Z1178,Z3672,Z1178,Z1178⟩,Z1772,Z2343⟩⟩,⟨⟨⟨Z147,(R u49 Z2491 49),Z147,Z147⟩,⟨Z736,(R u64 Z3273 64),Z736,Z736⟩,⟨(R u89 Z1371 89),Z3854,(R u89 Z1371 89),(R u89 Z1371 89)⟩,(R Z1973 u118 118)⟩,⟨⟨Z260,(R u49 Z2692 49),Z260,Z260⟩,⟨(R Z931 u81 81),Z3428,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1508,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z2832,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1084,Z3569,Z1084,Z1084⟩,Z1594,Z2247⟩,⟨⟨Z573,Z3125,Z573,Z573⟩,⟨Z1229,Z3706,Z1229,Z1229⟩,(R Z1814 u97 97),Z2368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2391,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z621,(R u64 Z3172 64),Z621,Z621⟩,⟨Z1250,Z3749,Z1250,Z1250⟩,Z1866⟩,⟨⟨Z177,Z2575,Z177,Z177⟩,⟨(R u80 Z804 80),Z3321,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1410,Z3889,Z1410,Z1410⟩,Z2007⟩,⟨⟨Z291,Z2746,Z291,Z291⟩,⟨Z980,Z3462,Z980,Z980⟩,Z1536,(R u105 Z2150 105)⟩,⟨⟨Z471,Z2984,Z471,Z471⟩,⟨Z1123,Z3614,Z1123,Z1123⟩,(R u80 Z1649 80),(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2414,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z670 u73 73),Z3211,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u25 Z1293 25),Z3771,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1905⟩,⟨⟨(R u1 Z199 1),(R u113 Z2617 113),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z820 80),Z3340,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1435,Z3911,Z1435,Z1435⟩,Z2057⟩,⟨⟨Z310,Z2793,Z310,Z310⟩,⟨Z1017,Z3512,Z1017,Z1017⟩,Z1555,(R u105 Z2198 105)⟩,⟨⟨Z499,(R Z3023 u57 57),Z499,Z499⟩,⟨Z1164,Z3651,Z1164,Z1164⟩,Z1750,(R u105 Z2320 105)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z2438 64),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z697 u16 16),(R Z3260 u128 128),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1341,Z3828,Z1341,Z1341⟩,(R Z1946 u40 40)⟩,⟨⟨(R u65 Z238 65),(R u116 Z2674 116),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z899,Z3397,Z899,Z899⟩,(R u89 Z1478 89),Z2073⟩,⟨⟨Z343,Z2817,Z343,Z343⟩,⟨Z1057,Z3540,Z1057,Z1057⟩,Z1575,Z2234⟩,⟨⟨(R Z538 u9 9),Z3081,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1184,Z3679,Z1184,Z1184⟩,Z1782,Z2348⟩⟩,⟨⟨⟨Z151,(R u113 Z2507 113),Z151,Z151⟩,⟨Z740,(R u64 Z3277 64),Z740,Z740⟩,⟨(R u89 Z1381 89),Z3860,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z1977⟩,⟨⟨Z264,(R u49 Z2700 49),Z264,Z264⟩,⟨Z936,Z3434,Z936,Z936⟩,Z1512,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z2836,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1095,Z3577,Z1095,Z1095⟩,Z1598,Z2257⟩,⟨⟨Z580,(R Z3131 u57 57),Z580,Z580⟩,⟨Z1233,Z3716,Z1233,Z1233⟩,Z1820,Z2372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2398,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z628,Z3176,Z628,Z628⟩,⟨(R u25 Z1257 25),Z3756,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1875⟩,⟨⟨Z181,(R u49 Z2589 49),Z181,Z181⟩,⟨(R u80 Z808 80),Z3325,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1414,Z3893,Z1414,Z1414⟩,Z2016⟩,⟨⟨Z295,Z2750,Z295,Z295⟩,⟨(R Z988 u81 81),Z3467,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1540,Z2169⟩,⟨⟨Z475,Z2989,Z475,Z475⟩,⟨Z1129,Z3618,Z1129,Z1129⟩,Z1724,(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z678,Z3226,Z678,Z678⟩,⟨Z1314,Z3778,Z1314,Z1314⟩,(R Z1922 u97 97)⟩,⟨⟨(R u1 Z207 1),(R u116 Z2662 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u80 Z824 80),Z3349,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1439,Z2061⟩,⟨⟨Z318,Z2797,Z318,Z318⟩,⟨(R u116 Z1028 116),Z3519,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1559,(R u105 Z2208 105)⟩,⟨⟨(R Z509 u73 73),Z3032,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R Z1170 u24 24),Z3656,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1756,Z2331⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u80 Z2465 80),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u80 Z709 80),(R u64 Z3265 64),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u25 Z1352 25),Z3832,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z1952⟩,⟨⟨Z249,(R u116 Z2678 116),Z249,Z249⟩,⟨(R Z907 u17 17),Z3415,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u89 Z1490 89),Z2078⟩,⟨⟨Z347,Z2821,Z347,Z347⟩,⟨Z1070,Z3555,Z1070,Z1070⟩,Z1583,Z2238⟩,⟨⟨(R Z559 u73 73),Z3088,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1193,Z3684,Z1193,Z1193⟩,(R Z1789 u33 33),Z2357⟩⟩,⟨⟨⟨Z155,(R u49 Z2527 49),Z155,Z155⟩,⟨Z744,(R u64 Z3281 64),Z744,Z744⟩,⟨Z1394,Z3868,Z1394,Z1394⟩,Z1992⟩,⟨⟨Z272,(R u113 Z2720 113),Z272,Z272⟩,⟨Z944,Z3441,Z944,Z944⟩,Z1516,(R u41 Z2121 41)⟩,⟨⟨Z385,(R (R (R Z2863 u24 24) u40 40) u52 52),Z385,Z385⟩,⟨Z1103,Z3591,Z1103,Z1103⟩,Z1606,Z2262⟩,⟨⟨(R Z588 u16 16),Z3139,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1237,Z3726,Z1237,Z1237⟩,(R (R Z1841 u40 40) u52 52),Z2377⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2402,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z639 u9 9),Z3191,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 Z1273 89),Z3760,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1886⟩,⟨⟨Z188,(R u116 (R u113 Z2603 113) 116),Z188,Z188⟩,⟨(R u80 Z812 80),Z3330,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1426,Z3901,Z1426,Z1426⟩,Z2020⟩,⟨⟨Z302,Z2754,Z302,Z302⟩,⟨Z997,Z3496,Z997,Z997⟩,Z1544,(R u41 Z2174 41)⟩,⟨⟨Z479,(R Z2996 u121 121),Z479,Z479⟩,⟨(R Z1144 u118 118),Z3633,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1728,Z2300⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2425,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z688,Z3250,Z688,Z688⟩,⟨(R u89 Z1318 89),Z3813,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1931⟩,⟨⟨Z218,(R u116 Z2666 116),Z218,Z218⟩,⟨(R u80 Z828 80),Z3368,(R u80 Z828 80),(R u80 Z828 80)⟩,Z1447,Z2065⟩,⟨⟨Z330,Z2804,Z330,Z330⟩,⟨Z1036,Z3525,Z1036,Z1036⟩,Z1563,Z2221⟩,⟨⟨Z518,Z3044,Z518,Z518⟩,⟨Z1174,Z3665,Z1174,Z1174⟩,(R Z1763 u97 97),Z2339⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u80 Z2476 80),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z713 80),(R u64 Z3269 64),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1366,Z3848,Z1366,Z1366⟩,Z1965⟩,⟨⟨Z256,(R u49 Z2682 49),Z256,Z256⟩,⟨Z922,Z3422,Z922,Z922⟩,Z1500,Z2082⟩,⟨⟨Z351,Z2828,Z351,Z351⟩,⟨Z1077,Z3561,Z1077,Z1077⟩,Z1587,Z2242⟩,⟨⟨Z565,(R Z3101 u128 128),Z565,Z565⟩,⟨Z1198,Z3699,Z1198,Z1198⟩,Z1798,Z2364⟩⟩,⟨⟨⟨Z159,(R u49 Z2532 49),Z159,Z159⟩,⟨(R Z748 u16 16),(R u64 Z3285 64),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1402,Z3872,Z1402,Z1402⟩,(R Z1998 u40 40)⟩,⟨⟨Z282,(R Z2731 u118 118),Z282,Z282⟩,⟨Z954,Z3449,Z954,Z954⟩,Z1520,(R u41 Z2126 41)⟩,⟨⟨(R u80 Z390 80),(R (R Z2890 u118 118) u128 128),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1114,Z3601,Z1114,Z1114⟩,(R (R Z1627 u16 16) u24 24),Z2267⟩,⟨⟨(R u80 Z596 80),Z3146,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1241,Z3733,Z1241,Z1241⟩,(R u116 Z1847 116),Z2382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2388,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z615,Z3158,Z615,Z615⟩,⟨Z1246,Z3742,Z1246,Z1246⟩,Z1855⟩,⟨⟨Z174,(R u113 Z2556 113),Z174,Z174⟩,⟨(R u80 Z759 80),Z3318,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1407,Z3881,Z1407,Z1407⟩,Z2003⟩,⟨⟨Z288,Z2743,Z288,Z288⟩,⟨Z968,Z3456,Z968,Z968⟩,Z1530,(R u105 Z2146 105)⟩,⟨⟨Z402,(R Z2970 u57 57),Z402,Z402⟩,⟨(R Z1119 u24 24),Z3609,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1643,Z2273⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2411,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z665 u73 73),(R Z3207 u128 128),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u25 Z1290 25),Z3765,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1899⟩,⟨⟨Z193,(R u113 Z2614 113),Z193,Z193⟩,⟨(R u80 Z817 80),Z3337,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1431,Z3908,Z1431,Z1431⟩,Z2027⟩,⟨⟨Z307,Z2790,Z307,Z307⟩,⟨(R Z1013 u52 52),Z3508,(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1549,(R u41 Z2186 41)⟩,⟨⟨Z496,Z3019,Z496,Z496⟩,⟨Z1159,Z3644,Z1159,Z1159⟩,(R Z1736 u33 33),(R u105 Z2313 105)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2431,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z693 u16 16),Z3256,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u89 Z1323 89),Z3825,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1942⟩,⟨⟨(R u65 Z232 65),(R u116 Z2671 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z896,Z3393,Z896,Z896⟩,(R u25 Z1464 25),Z2070⟩,⟨⟨Z340,Z2813,Z340,Z340⟩,⟨Z1050,Z3536,Z1050,Z1050⟩,Z1571,Z2231⟩,⟨⟨Z530,(R u64 Z3071 64),Z530,Z530⟩,⟨Z1180,Z3674,Z1180,Z1180⟩,Z1773,Z2344⟩⟩,⟨⟨⟨Z148,(R u49 Z2495 49),Z148,Z148⟩,⟨Z737,(R u64 Z3274 64),Z737,Z737⟩,⟨(R u89 Z1378 89),Z3855,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R Z1974 u118 118)⟩,⟨⟨Z261,(R u49 Z2693 49),Z261,Z261⟩,⟨(R Z932 u81 81),Z3430,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1509,(R u105 Z2101 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z2833,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1089 u81 81),Z3570,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1595,Z2254⟩,⟨⟨Z574,(R Z3126 u57 57),Z574,Z574⟩,⟨Z1230,Z3708,Z1230,Z1230⟩,(R Z1815 u97 97),Z2369⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2392,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z622,(R u64 Z3173 64),Z622,Z622⟩,⟨Z1252,Z3752,Z1252,Z1252⟩,Z1871⟩,⟨⟨Z178,(R u49 Z2586 49),Z178,Z178⟩,⟨(R u80 Z805 80),Z3322,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1411,Z3890,Z1411,Z1411⟩,Z2009⟩,⟨⟨Z292,Z2747,Z292,Z292⟩,⟨Z981,Z3463,Z981,Z981⟩,Z1537,(R u105 Z2151 105)⟩,⟨⟨Z472,Z2985,Z472,Z472⟩,⟨Z1124,Z3615,Z1124,Z1124⟩,(R Z1654 u128 128),(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2415,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z671,(R u64 Z3219 64),Z671,Z671⟩,⟨(R u25 Z1294 25),Z3773,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1911⟩,⟨⟨(R u1 Z200 1),(R u116 Z2659 116),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z821 80),Z3341,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1436,Z3914,Z1436,Z1436⟩,Z2058⟩,⟨⟨Z314,Z2794,Z314,Z314⟩,⟨(R u116 Z1019 116),Z3514,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1556,(R u105 Z2199 105)⟩,⟨⟨Z501,(R Z3025 u57 57),Z501,Z501⟩,⟨Z1165,Z3652,Z1165,Z1165⟩,Z1751,(R u105 Z2321 105)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z2441 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u80 Z699 80),(R Z3261 u128 128),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u25 Z1342 25),Z3829,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R Z1947 u40 40)⟩,⟨⟨(R u65 Z239 65),(R u116 Z2675 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z901,Z3399,Z901,Z901⟩,(R u89 Z1480 89),Z2074⟩,⟨⟨Z344,Z2818,Z344,Z344⟩,⟨Z1058,Z3542,Z1058,Z1058⟩,Z1579,Z2235⟩,⟨⟨Z544,Z3082,Z544,Z544⟩,⟨Z1185,Z3680,Z1185,Z1185⟩,Z1783,Z2349⟩⟩,⟨⟨⟨Z152,(R u113 Z2511 113),Z152,Z152⟩,⟨Z741,(R u64 Z3278 64),Z741,Z741⟩,⟨(R u89 Z1382 89),Z3861,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z1988⟩,⟨⟨Z265,Z2705,Z265,Z265⟩,⟨Z941,Z3436,Z941,Z941⟩,Z1513,Z2117⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z2839,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1100,Z3581,Z1100,Z1100⟩,Z1599,Z2259⟩,⟨⟨Z581,Z3133,Z581,Z581⟩,⟨Z1234,Z3718,Z1234,Z1234⟩,Z1822,Z2373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2399,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z632,Z3177,Z632,Z632⟩,⟨(R u25 Z1261 25),Z3757,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1879⟩,⟨⟨Z182,(R u49 Z2590 49),Z182,Z182⟩,⟨(R u80 Z809 80),Z3326,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1416,Z3896,Z1416,Z1416⟩,Z2017⟩,⟨⟨Z297,Z2751,Z297,Z297⟩,⟨Z989,Z3488,Z989,Z989⟩,Z1541,Z2170⟩,⟨⟨Z476,Z2990,Z476,Z476⟩,⟨Z1135,Z3619,Z1135,Z1135⟩,Z1725,(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z679,Z3237,Z679,Z679⟩,⟨(R u89 Z1315 89),Z3783,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z1923 u97 97)⟩,⟨⟨(R u1 Z211 1),(R u116 Z2663 116),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u80 Z825 80),Z3361,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1440,Z2062⟩,⟨⟨Z319,Z2801,Z319,Z319⟩,⟨(R u116 Z1030 116),Z3521,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1560,(R u105 Z2209 105)⟩,⟨⟨(R Z510 u73 73),Z3035,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R Z1171 u24 24),Z3658,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1757,Z2332⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2466,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u80 Z710 80),(R u64 Z3266 64),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u25 Z1353 25),Z3842,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z1955⟩,⟨⟨Z250,(R u116 Z2679 116),Z250,Z250⟩,⟨(R Z908 u17 17),Z3417,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u89 Z1491 89),Z2079⟩,⟨⟨Z348,Z2822,Z348,Z348⟩,⟨Z1071,Z3557,Z1071,Z1071⟩,Z1584,Z2239⟩,⟨⟨(R Z560 u73 73),(R u116 Z3092 116),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1195,Z3686,Z1195,Z1195⟩,(R Z1791 u33 33),Z2358⟩⟩,⟨⟨⟨Z156,(R u49 Z2528 49),Z156,Z156⟩,⟨(R Z745 u16 16),(R u64 Z3282 64),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1399,Z3869,Z1399,Z1399⟩,Z1993⟩,⟨⟨Z276,(R u113 Z2724 113),Z276,Z276⟩,⟨Z945,Z3445,Z945,Z945⟩,Z1517,(R u41 Z2122 41)⟩,⟨⟨Z386,(R u116 Z2872 116),Z386,Z386⟩,⟨Z1104,Z3594,Z1104,Z1104⟩,(R u64 Z1610 64),Z2263⟩,⟨⟨(R Z590 u16 16),Z3140,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1238,Z3727,Z1238,Z1238⟩,(R Z1842 u52 52),Z2378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2403,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z640 u9 9),Z3194,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1277 89),Z3761,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1887⟩,⟨⟨Z189,(R u116 (R u113 Z2604 113) 116),Z189,Z189⟩,⟨(R u80 Z813 80),Z3331,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1427,Z3902,Z1427,Z1427⟩,Z2023⟩,⟨⟨Z303,Z2756,Z303,Z303⟩,⟨Z1003,Z3500,Z1003,Z1003⟩,Z1545,(R u41 Z2181 41)⟩,⟨⟨(R Z480 u9 9),(R Z2997 u121 121),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1145 u118 118),Z3637,(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z1729,(R u105 Z2303 105)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z689,Z3251,Z689,Z689⟩,⟨(R u89 Z1319 89),Z3817,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1932⟩,⟨⟨(R u65 Z221 65),(R u116 Z2667 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u80 Z829 80),Z3370,(R u80 Z829 80),(R u80 Z829 80)⟩,(R u25 Z1452 25),Z2066⟩,⟨⟨Z332,Z2805,Z332,Z332⟩,⟨Z1042,Z3528,Z1042,Z1042⟩,Z1567,Z2223⟩,⟨⟨Z519,(R Z3049 u121 121),Z519,Z519⟩,⟨Z1175,Z3666,Z1175,Z1175⟩,Z1765,Z2340⟩⟩,⟨⟨⟨Z139,(R u80 Z2479 80),Z139,Z139⟩,⟨Z722,(R u64 Z3270 64),Z722,Z722⟩,⟨(R u89 Z1368 89),Z3849,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1968⟩,⟨⟨Z257,(R u49 Z2686 49),Z257,Z257⟩,⟨Z924,Z3424,Z924,Z924⟩,Z1502,(R u41 Z2085 41)⟩,⟨⟨Z352,Z2829,Z352,Z352⟩,⟨Z1078,Z3564,Z1078,Z1078⟩,Z1588,Z2243⟩,⟨⟨Z567,Z3105,Z567,Z567⟩,⟨Z1199,Z3701,Z1199,Z1199⟩,Z1808,Z2365⟩⟩,⟨⟨⟨Z160,(R Z2548 u52 52),Z160,Z160⟩,⟨(R Z749 u16 16),(R u64 Z3286 64),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1403,Z3874,Z1403,Z1403⟩,(R Z1999 u40 40)⟩,⟨⟨Z283,Z2736,Z283,Z283⟩,⟨Z955,Z3451,Z955,Z955⟩,Z1522,(R u41 Z2127 41)⟩,⟨⟨(R u80 Z393 80),Z2946,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1115,Z3602,Z1115,Z1115⟩,Z1634,Z2268⟩,⟨⟨(R u80 Z598 80),Z3147,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨Z1242,Z3735,Z1242,Z1242⟩,Z1848,Z2384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700168 ok700168)
