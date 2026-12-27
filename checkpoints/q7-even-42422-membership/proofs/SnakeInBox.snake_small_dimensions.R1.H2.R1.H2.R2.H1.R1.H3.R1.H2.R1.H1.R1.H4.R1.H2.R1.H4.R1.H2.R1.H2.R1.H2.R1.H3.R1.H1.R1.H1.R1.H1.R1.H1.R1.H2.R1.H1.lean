import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114718439) (lf 57349) (lf 57349)) (node (lf 12684845205) (lf 3522863) (lf 12684845205) (lf 12684845205)) (lf 66524279136281) (lf 8855446076609772716176)) (node (node (lf 79791760533807327459983364) (lf 1693419988264583224) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 3318163) (lf 100617059377319) (lf 100617059377319)) (lf 12953559227) (lf 6107521051)) (node (node (lf 9731940485) (lf 14093884496544902398014) (lf 9731940485) (lf 9731940485)) (node (lf 97318390292621) (lf 3383707) (lf 97318390292621) (lf 97318390292621)) (lf 106115691389105) (lf 140202699579551)) (node (node (lf 1243039680132481045) (lf 3211529) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 8855301943827497320616) (lf 15772262603) (lf 16712081609))) (node (node (node (lf 4630814725) (lf 17248952529) (lf 4630814725) (lf 4630814725)) (node (lf 52228882915351) (lf 3277113) (lf 52228882915351) (lf 52228882915351)) (lf 101717107875993) (lf 16443482325)) (node (node (lf 110512261177481) (lf 69827243630683) (lf 110512261177481) (lf 110512261177481)) (node (lf 1333096278779002888) (lf 3539301) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 1564735) (lf 68725718605901)) (node (node (lf 25840603766799) (lf 9445881518900173848766) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 1966192) (lf 34637770711055) (lf 34637770711055)) (lf 46734412128261) (lf 876647)) (node (node (lf 47830836387863) (lf 3227925) (lf 47830836387863) (lf 47830836387863)) (lf 3825639445) (lf 121509793849541) (lf 8255266891))) (node (node (node (lf 2617319431) (lf 139104933028053) (lf 2617319431) (lf 2617319431)) (node (lf 122608365592727) (lf 3195205) (lf 122608365592727) (lf 122608365592727)) (lf 4228358203) (lf 16577716439)) (node (node (lf 2885902347) (lf 68727732084845) (lf 2885902347) (lf 2885902347)) (node (lf 25841543503883) (lf 3178869) (lf 25841543503883) (lf 25841543503883)) (lf 69823216607263) (lf 15101305037)) (node (node (lf 10671480971) (lf 141304224686273) (lf 10671480971) (lf 10671480971)) (lf 105015105904807) (lf 1026937276964839556) (lf 16443547845)) (node (node (lf 963870386419851398) (lf 3473695) (lf 963870386419851398) (lf 963870386419851398)) (lf 12148056213) (lf 14966939847) (lf 59930564993069))) (node (node (node (lf 7305658333200028598407) (lf 13798732086115580952630) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119098552453) (lf 3539277) (lf 95119098552453) (lf 95119098552453)) (lf 12550758555) (lf 5704851481)) (node (node (lf 24740152582155) (lf 1153060609606975708) (lf 24740152582155) (lf 24740152582155)) (node (lf 1053937981860438154) (lf 3473785) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 140200551768223) (lf 12913153249393756520478)) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (lf 97318524493969) (lf 1477220814650114056) (lf 16040911015)) (node (node (lf 101165338624136) (lf 3506473) (lf 101165338624136) (lf 101165338624136)) (lf 12416639143) (lf 15101206729) (lf 69826572574767)))) (node (node (node (node (lf 1106053) (lf 9372026984762366017710) (lf 1106053) (lf 1106053)) (node (lf 14832607387) (lf 3277107) (lf 14832607387) (lf 14832607387)) (lf 31339638497305) (lf 1761493)) (node (node (lf 110510650499207) (lf 141303956299961) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005875364007) (lf 3473761) (lf 127005875364007) (lf 127005875364007)) (lf 16980091067) (lf 16846135515)) (node (node (lf 13758505101) (lf 141304358985967) (lf 13758505101) (lf 13758505101)) (node (lf 103915460010125) (lf 3506559) (lf 103915460010125) (lf 103915460010125)) (lf 141300197728433) (lf 6510338141)) (node (node (lf 14295441557) (lf 3178765) (lf 14295441557) (lf 14295441557)) (lf 8855301943827363070096) (lf 15772377291) (lf 1117024664420122824))) (node (node (node (lf 11074084997) (lf 1153054011731607728) (lf 11074084997) (lf 11074084997)) (node (lf 52231030431759) (lf 3178813) (lf 52231030431759) (lf 52231030431759)) (lf 106115288703129) (lf 16443416725)) (node (node (lf 7379454313395251101828) (lf 140204713140443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222823) (lf 3506535) (lf 101716705222823) (lf 101716705222823)) (lf 35738356211759) (lf 68725718556749)) (node (node (lf 9961448974183116652550) (lf 141304359002337) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 11142112669538808283150) (lf 11953940565911115702276) (lf 1925351)) (node (node (lf 10256777044239291965446) (lf 3277079) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 7852236853) (lf 8117504253868195217548) (lf 16846282987))) (node (node (node (lf 4765048839) (lf 139104664330421) (lf 4765048839) (lf 4765048839)) (node (lf 999903581552459918) (lf 3211591) (lf 999903581552459918) (lf 999903581552459918)) (lf 4228341787) (lf 16577650839)) (node (node (lf 9597722763) (lf 68726792364093) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380184383498) (lf 3309941) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 106115691372719) (lf 16980353237)) (node (node (lf 11745222791) (lf 141303956119745) (lf 11745222791) (lf 11745222791)) (lf 131404458746023) (lf 14430052551) (lf 7986864231)) (node (node (lf 3825410069) (lf 3260709) (lf 3825410069) (lf 3825410069)) (lf 1499191) (lf 14966939791) (lf 68727060930637))) (node (node (node (lf 40133315338247) (lf 136905775308983) (lf 40133315338247) (lf 40133315338247)) (node (lf 1026915284316102788) (lf 3277139) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1548349) (lf 8120967193)) (node (node (lf 42332338626565) (lf 1139548161054572732) (lf 42332338626565) (lf 42332338626565)) (node (lf 24741897609229) (lf 3219847) (lf 24741897609229) (lf 24741897609229)) (lf 9371810785588751483038) (lf 123710025195679)) (node (node (lf 114910844559501) (lf 3318163) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849681) (lf 13490512009) (lf 16712081639)) (node (node (lf 1270046982769172490) (lf 3309867) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 12819292311) (lf 15101206673) (lf 140203907735787)))) (node (node (node (node (lf 1089541) (lf 202317723713644) (lf 1089541) (lf 1089541)) (node (lf 103364428988556) (lf 3473717) (lf 103364428988556) (lf 103364428988556)) (lf 66524816023593) (lf 1744981)) (node (node (lf 84122371432581) (lf 17249018041) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981531652230) (lf 3162467) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12953559213) (lf 14967070875)) (node (node (lf 112711552835717) (lf 141304358887615) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580123788) (lf 1294366) (lf 846773498580123788) (lf 846773498580123788)) (lf 1153027620231151800) (lf 141302345474257)) (node (node (lf 12147925125) (lf 3293455) (lf 12147925125) (lf 12147925125)) (lf 168229171806260) (lf 1679437) (lf 1117024664419893416))) (node (node (node (lf 13221601413) (lf 68727597867061) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613777399822) (lf 3375425) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 136901614280857) (lf 974935)) (node (node (lf 1138699) (lf 139105067032763) (lf 1138699) (lf 1138699)) (node (lf 97318121808009) (lf 3342703) (lf 97318121808009) (lf 97318121808009)) (lf 69823350956079) (lf 15101305051)) (node (node (lf 9731956875) (lf 141304358969537) (lf 9731956875) (lf 9731956875)) (lf 11142328850567594819598) (lf 125908377215173) (lf 7315693605)) (node (node (lf 100615582834823) (lf 3522841) (lf 100615582834823) (lf 100615582834823)) (lf 93091568025198314593222676) (lf 990906280989720716) (lf 16846250155))) (node (node (node (lf 11208302727) (lf 2023543) (lf 11208302727) (lf 11208302727)) (node (lf 24741763391493) (lf 3244363) (lf 24741763391493) (lf 24741763391493)) (lf 94905178124558541550600218) (lf 6510272537)) (node (node (lf 10403045515) (lf 14020088513050138345532) (lf 10403045515) (lf 10403045515)) (node (lf 129204361732267) (lf 3252619) (lf 129204361732267) (lf 129204361732267)) (lf 140200686117039) (lf 69825498701915)) (node (node (lf 9346855575561) (lf 9482770506747171569856) (lf 9346855575561) (lf 9346855575561)) (lf 8781505959783715651726) (lf 14430036103) (lf 7986798631)) (node (node (lf 101715094462613) (lf 3227943) (lf 101715094462613) (lf 101715094462613)) (lf 7986421815) (lf 1071971074081079438) (lf 68726792429613))) (node (node (node (lf 22541129293829) (lf 1144050661371723990) (lf 22541129293829) (lf 22541129293829)) (node (lf 30239724216359) (lf 3211609) (lf 30239724216359) (lf 30239724216359)) (lf 35738221977645) (lf 1794139)) (node (node (lf 9887797105876965343236) (lf 69827243728959) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 59926403915789) (lf 3342715) (lf 59926403915789) (lf 59926403915789)) (lf 1441187619047702584) (lf 17114603743)) (node (node (lf 7674638247921714299016) (lf 3424517) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 14027399305) (lf 16711999657)) (node (node (lf 12550660251) (lf 3440941) (lf 12550660251) (lf 12550660251)) (lf 16577388695) (lf 114912724066449) (lf 16175194343)))) (node (node (node (node (lf 1409392645) (lf 17248952559) (lf 1409392645) (lf 1409392645)) (node (lf 990895282450497676) (lf 3473719) (lf 990895282450497676) (lf 990895282450497676)) (lf 94300641405253634983526424) (lf 696341)) (node (node (lf 110511187370117) (lf 69827377979483) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920724715757726105608) (lf 3309923) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 139100905971885) (lf 9224371956933029609626)) (node (node (lf 17043571204107) (lf 9445881521099734106334) (lf 17043571204107) (lf 17043571204107)) (node (lf 25841409253391) (lf 1572928) (lf 25841409253391) (lf 25841409253391)) (lf 1613893) (lf 140752589668560)) (node (node (lf 954862087250813060) (lf 3457297) (lf 954862087250813060) (lf 954862087250813060)) (lf 12483739828) (lf 12249052438445024641036) (lf 8255283307))) (node (node (node (lf 7231862348606289805445) (lf 13724936103172250435636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105014032031895) (lf 3506497) (lf 105014032031895) (lf 105014032031895)) (lf 136901614182553) (lf 6376054807)) (node (node (lf 5033271307) (lf 1144052860663316666) (lf 5033271307) (lf 5033271307)) (node (lf 11879653513) (lf 3457393) (lf 11879653513) (lf 11879653513)) (lf 69823216705567) (lf 123709890928845)) (node (node (lf 96217938927759) (lf 141304224751857) (lf 96217938927759) (lf 96217938927759)) (lf 131403519221931) (lf 117111747289221) (lf 13134604257418382180388)) (node (node (lf 118208171532423) (lf 3277083) (lf 118208171532423) (lf 118208171532423)) (lf 16443187381) (lf 14027415695) (lf 62129722712141))) (node (node (node (lf 13355835527) (lf 69826975162423) (lf 13355835527) (lf 13355835527)) (node (lf 10773132750418941878276) (lf 3391821) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 16845873339) (lf 6510256201)) (node (node (lf 13624369291) (lf 139105067245789) (lf 13624369291) (lf 13624369291)) (node (lf 102816082649227) (lf 3375481) (lf 102816082649227) (lf 102816082649227)) (lf 140200551866527) (lf 69825498701855)) (node (node (lf 149534722342924) (lf 3187075) (lf 149534722342924) (lf 149534722342924)) (lf 106114751783085) (lf 4899528773) (lf 2023655)) (node (node (lf 84122707067016) (lf 3375401) (lf 84122707067016) (lf 84122707067016)) (lf 7986405415) (lf 14027432137) (lf 69826572574827))) (node (node (node (lf 22541666230281) (lf 2039929) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540203047) (lf 3277149) (lf 56628540203047) (lf 56628540203047)) (lf 11658630518499585720364) (lf 6376087627)) (node (node (lf 112709673787531) (lf 69826975227967) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532857727317475340) (lf 3441021) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 175926223028280) (lf 14967070879)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 50032947060747) (lf 16175112361)) (node (node (lf 14698373275) (lf 3359023) (lf 14698373275) (lf 14698373275)) (lf 35737953558553) (lf 132506252353737) (lf 16175194287))))) (node (node (node (node (node (lf 90117) (lf 140203773452463) (lf 90117) (lf 90117)) (node (lf 14832328853) (lf 3162419) (lf 14832328853) (lf 14832328853)) (lf 35737953542185) (lf 745557)) (node (node (lf 79791760605869319544422404) (lf 16712130805) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218610196615) (lf 3375457) (lf 96218610196615) (lf 96218610196615)) (lf 139101174472891) (lf 8255135771)) (node (node (lf 95117487743109) (lf 14093884496544365527102) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059301) (lf 3408255) (lf 103915460059301) (lf 103915460059301)) (lf 141300197744825) (lf 17114587295)) (node (node (lf 1243039680132456452) (lf 3260681) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 8855234388183685070992) (lf 13758980235) (lf 16712081577))) (node (node (node (lf 78582687194285503361908741) (lf 17248952497) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 52228882915343) (lf 3309881) (lf 52228882915343) (lf 52228882915343)) (lf 136901614297257) (lf 14832803989)) (node (node (lf 110512261243017) (lf 13946297033705294348346) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 3359079) (lf 97318121824421) (lf 97318121824421)) (lf 35738356244527) (lf 53332555767885)) (node (node (lf 25840603750411) (lf 9408965512754617893054) (lf 25840603750411) (lf 25840603750411)) (node (lf 61027123585063) (lf 2031736) (lf 61027123585063) (lf 61027123585063)) (lf 55530505150469) (lf 194620672491620)) (node (node (lf 30238650327047) (lf 3277077) (lf 30238650327047) (lf 30238650327047)) (lf 7852204085) (lf 112713566560397) (lf 8255266859))) (node (node (node (lf 2617368583) (lf 139104933028021) (lf 2617368583) (lf 2617368583)) (node (lf 855771350710796430) (lf 3260741) (lf 855771350710796430) (lf 855771350710796430)) (lf 4094124075) (lf 14967038103)) (node (node (lf 5033385995) (lf 68727732019293) (lf 5033385995) (lf 5033385995)) (node (lf 58827026571307) (lf 3195253) (lf 58827026571307) (lf 58827026571307)) (lf 106115691405487) (lf 16980386013)) (node (node (lf 11745222795) (lf 141304224555201) (lf 11745222795) (lf 11745222795)) (lf 96218744414351) (lf 1630279) (lf 16443547813)) (node (node (lf 1253401) (lf 3490079) (lf 1253401) (lf 1253401)) (lf 16443154597) (lf 16040681671) (lf 68727060930661))) (node (node (node (lf 1122313) (lf 140204444672231) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 3162451) (lf 125905692598437) (lf 125905692598437)) (lf 16845856939) (lf 8120868889)) (node (node (lf 42332338626571) (lf 1153060609606975676) (lf 42332338626571) (lf 42332338626571)) (node (lf 1053944578930204810) (lf 3539321) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 7084410014100092207262) (lf 12913288357382577635358)) (node (node (lf 114910844559503) (lf 3260675) (lf 114910844559503) (lf 114910844559503)) (lf 132503030849705) (lf 13490512069) (lf 16577781959)) (node (node (lf 1269787) (lf 3522857) (lf 1269787) (lf 1269787)) (lf 12416639127) (lf 16174948553) (lf 69826438324271)))) (node (node (node (node (lf 1138821) (lf 1974385) (lf 1138821) (lf 1138821)) (node (lf 12684796045) (lf 3309875) (lf 12684796045) (lf 12684796045)) (lf 66524279119913) (lf 1794261)) (node (node (lf 92919001325703) (lf 16712130745) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035927981531660455) (lf 3490145) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115557138605) (lf 14832853147)) (node (node (lf 112711552868493) (lf 141304358985951) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 3539327) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 141300197695665) (lf 193520556818524)) (node (node (lf 99516071190661) (lf 3244301) (lf 99516071190661) (lf 99516071190661)) (lf 450613) (lf 14698504331) (lf 1117024664420122792))) (node (node (node (lf 13221568645) (lf 2007157) (lf 13221568645) (lf 13221568645)) (node (lf 10551816850382935736334) (lf 3244349) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 136902151184565) (lf 1098999269653250196)) (node (node (lf 7379454317793297612932) (lf 140204713140411) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653543) (lf 3391851) (lf 11879653543) (lf 11879653543)) (lf 35738356211743) (lf 12839492372788973043788)) (node (node (lf 9961448981879698046982) (lf 141304359002305) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 11142328850567594852390) (lf 117111747322053) (lf 15705358564)) (node (node (lf 87421443301511) (lf 3293463) (lf 87421443301511) (lf 87421443301511)) (lf 3557072917) (lf 936861435992506508) (lf 16040943819))) (node (node (node (lf 79187223900077411688054791) (lf 1135043461982748852) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 999903581552427150) (lf 3293511) (lf 999903581552427150) (lf 999903581552427150)) (lf 3959775259) (lf 1108007568553853078)) (node (node (lf 10403029131) (lf 14020088513050675347548) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380318601226) (lf 3342709) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 106115691372703) (lf 16980353229)) (node (node (lf 11745353871) (lf 141303419248833) (lf 11745353871) (lf 11745353871)) (lf 7010555477762724118670) (lf 15503794375) (lf 7449927751)) (node (node (lf 3825410057) (lf 3309861) (lf 3825410057) (lf 3825410057)) (lf 4228325431) (lf 16040681615) (lf 68727060930605))) (node (node (node (lf 22541666164743) (lf 140204310323415) (lf 22541666164743) (lf 22541666164743)) (node (lf 1026919682362613892) (lf 3293523) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738222026797) (lf 8120770585)) (node (node (lf 42334217707533) (lf 1153060609204125884) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124898317) (lf 3244411) (lf 33538124898317) (lf 33538124898317)) (lf 9371806279240076607646) (lf 15101321431)) (node (node (lf 114910844559497) (lf 3326211) (lf 114910844559497) (lf 114910844559497)) (lf 106114751766697) (lf 14027399365) (lf 16175128777)) (node (node (lf 1270064574955216906) (lf 3326251) (lf 1270064574955216906) (lf 1270064574955216906)) (lf 16577454263) (lf 16174948497) (lf 16175194347)))) (node (node (node (node (lf 872488965) (lf 202317723713644) (lf 872488965) (lf 872488965)) (node (lf 120956615032972) (lf 3522869) (lf 120956615032972) (lf 120956615032972)) (lf 66524816023577) (lf 761941)) (node (node (lf 92918464454789) (lf 1153058410315284664) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 3195235) (lf 1384489) (lf 1384489)) (lf 139101174472877) (lf 16846119115)) (node (node (lf 13758734477) (lf 140204578889951) (lf 13758734477) (lf 13758734477)) (node (lf 846771849111306380) (lf 1376296) (lf 846771849111306380) (lf 846771849111306380)) (lf 1153027620231151792) (lf 1153045214564942032)) (node (node (lf 14295408773) (lf 3375377) (lf 14295408773) (lf 14295408773)) (lf 1499317) (lf 51132458688525) (lf 1117024664285675688))) (node (node (node (lf 11074183301) (lf 66528306045013) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777367054) (lf 3408193) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115288604825) (lf 712727)) (node (node (lf 1006739467) (lf 140204578791611) (lf 1006739467) (lf 1006739467)) (node (lf 12416524453) (lf 3375473) (lf 12416524453) (lf 12416524453)) (lf 69823350956063) (lf 139103053766861)) (node (node (lf 87420906365063) (lf 141304358904033) (lf 87420906365063) (lf 87420906365063)) (lf 97318524510375) (lf 117111478853765) (lf 7852564549)) (node (node (lf 118207768879239) (lf 3162395) (lf 118207768879239) (lf 118207768879239)) (lf 12685090997) (lf 14027415751) (lf 15772246187))) (node (node (node (lf 13355786375) (lf 69827109511271) (lf 13355786375) (lf 13355786375)) (node (lf 55528357437477) (lf 3293515) (lf 55528357437477) (lf 55528357437477)) (lf 12819341499) (lf 8120885321)) (node (node (lf 11476787339) (lf 114852565098911132447113276) (lf 11476787339) (lf 11476787339)) (node (lf 102815948431499) (lf 3277175) (lf 102815948431499) (lf 102815948431499)) (lf 140200686117023) (lf 53332690034719)) (node (node (lf 1224988445433233416) (lf 9482770506746634698944) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 8781505959783715618958) (lf 15503777927) (lf 6912794663)) (node (node (lf 101715094462601) (lf 3260711) (lf 101715094462601) (lf 101715094462601)) (lf 4228309031) (lf 1071978771065159822) (lf 59930162339885))) (node (node (node (lf 40133315338245) (lf 1144050661371723958) (lf 40133315338245) (lf 40133315338245)) (node (lf 25841275035655) (lf 3277145) (lf 25841275035655) (lf 25841275035655)) (lf 68723839311925) (lf 6241869899)) (node (node (lf 9887797121270128132100) (lf 69827243663455) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59927477723149) (lf 3375485) (lf 59927477723149) (lf 59927477723149)) (lf 1441187619047702584) (lf 15101321375)) (node (node (lf 936845489248256140) (lf 3449251) (lf 936845489248256140) (lf 936845489248256140)) (lf 132504104607917) (lf 936859236700815496) (lf 15503794345)) (node (node (lf 14698143899) (lf 3457325) (lf 14698143899) (lf 14698143899)) (lf 9076653869361651826838) (lf 132506252353741) (lf 132507192058031)))) (node (node (node (node (lf 2483134469) (lf 16175194321) (lf 2483134469) (lf 2483134469)) (node (lf 120958896734348) (lf 3522871) (lf 120958896734348) (lf 120958896734348)) (lf 106115288719529) (lf 6241820741)) (node (node (lf 110512261111941) (lf 69827377979451) (lf 110512261111941) (lf 110512261111941)) (node (lf 1333096278779019300) (lf 3342691) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 16980091061) (lf 1810525)) (node (node (lf 25839664226315) (lf 9445881521099734106302) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026049810471) (lf 1638472) (lf 61026049810471) (lf 61026049810471)) (lf 46734412161093) (lf 140752589652176)) (node (node (lf 1237015) (lf 3490065) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 12249124496039062568972) (lf 8255299691))) (node (node (node (lf 1105927) (lf 13724918087123332661300) (lf 1105927) (lf 1105927)) (node (lf 122606218076311) (lf 3522881) (lf 122606218076311) (lf 122606218076311)) (lf 9150449853405433594024) (lf 7986667591)) (node (node (lf 1812062219) (lf 1135045110511911098) (lf 1812062219) (lf 1812062219)) (node (lf 6789194545579406164104) (lf 3482023) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 34638307647519) (lf 139103322218709)) (node (node (lf 10671497359) (lf 141304224751841) (lf 10671497359) (lf 10671497359)) (lf 97318524477583) (lf 125907840311429) (lf 2007269)) (node (node (lf 118209782210711) (lf 3293467) (lf 118209782210711) (lf 118209782210711)) (lf 12685058213) (lf 16040845521) (lf 62129722712109))) (node (node (node (lf 11208417415) (lf 69826975031351) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927599102173188) (lf 3440973) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12819325099) (lf 8120967253)) (node (node (lf 13624500363) (lf 139105067049149) (lf 13624500363) (lf 13624500363)) (node (lf 129205167055019) (lf 3408249) (lf 129205167055019) (lf 129205167055019)) (lf 105015642808479) (lf 69825364451359)) (node (node (lf 149534722342920) (lf 3195139) (lf 149534722342920) (lf 149534722342920)) (lf 97318524526737) (lf 40136939708425) (lf 1892551)) (node (node (lf 101165338640532) (lf 3408169) (lf 101165338640532) (lf 101165338640532)) (lf 7986405399) (lf 15101206733) (lf 62129856929839))) (node (node (node (lf 40133852274697) (lf 8121147509) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628003266567) (lf 3211615) (lf 56628003266567) (lf 56628003266567)) (lf 11658900736126696767540) (lf 8255168603)) (node (node (lf 11610988683) (lf 69826438225983) (lf 11610988683) (lf 11610988683)) (node (lf 11068532865973856059404) (lf 3473789) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 175926223011896) (lf 140202699612319)) (node (node (lf 46732801155093) (lf 3358983) (lf 46732801155093) (lf 46732801155093)) (lf 132503030800529) (lf 58829040082955) (lf 16711983305)) (node (node (lf 102815008776331) (lf 3440943) (lf 102815008776331) (lf 102815008776331)) (lf 66524816023607) (lf 123709085524113) (lf 17114718443))))) (node (node (node (node (node (lf 90119) (lf 16040911023) (lf 90119) (lf 90119)) (node (lf 12684845197) (lf 3195187) (lf 12684845197) (lf 12684845197)) (lf 35737953542169) (lf 745559)) (node (node (lf 84122371432583) (lf 136905775554745) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338443943) (lf 3408225) (lf 127005338443943) (lf 127005338443943)) (lf 12685107373) (lf 14967087323)) (node (node (lf 112709673787525) (lf 14093884494345342271550) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119232770189) (lf 3441023) (lf 95119232770189) (lf 95119232770189)) (lf 141300197744817) (lf 9371954918371161194654)) (node (node (lf 10268876933) (lf 3293449) (lf 10268876933) (lf 10268876933)) (lf 8855301943827497320592) (lf 120410282221707) (lf 16174882985))) (node (node (node (lf 9463472261) (lf 16174948529) (lf 9463472261) (lf 9463472261)) (node (lf 52231030431771) (lf 3326265) (lf 52231030431771) (lf 52231030431771)) (lf 136901614297241) (lf 16443416773)) (node (node (lf 6198790635083801870468) (lf 13946306040904549089338) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 3408231) (lf 92919941079177) (lf 92919941079177)) (lf 35738356244511) (lf 68725987057749)) (node (node (lf 25840603750407) (lf 141304359002361) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 2064508) (lf 61026049777679) (lf 61026049777679)) (lf 55531042021381) (lf 1892581)) (node (node (lf 47832447049751) (lf 3293461) (lf 47832447049751) (lf 47832447049751)) (lf 4094074917) (lf 121509793800333) (lf 7181262891))) (node (node (node (lf 4764852231) (lf 136905641074869) (lf 4764852231) (lf 4764852231)) (node (lf 999886538786652302) (lf 3293509) (lf 999886538786652302) (lf 999886538786652302)) (lf 4094124059) (lf 16577650887)) (node (node (lf 5033517067) (lf 68727732019261) (lf 5033517067) (lf 5033517067)) (node (lf 58827831877675) (lf 3228021) (lf 58827831877675) (lf 58827831877675)) (lf 106115691405471) (lf 139103053717709)) (node (node (lf 96217938911367) (lf 141303956250849) (lf 96217938911367) (lf 96217938911367)) (lf 131403384971431) (lf 1468229559387750471) (lf 15369543845)) (node (node (lf 3825410071) (lf 3522847) (lf 3825410071) (lf 3825410071)) (lf 16443154581) (lf 13624729743) (lf 62129722662989))) (node (node (node (lf 13745036271623) (lf 140204444672215) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517413499013) (lf 3195219) (lf 99517413499013) (lf 99517413499013)) (lf 16845856923) (lf 8120967241)) (node (node (lf 42334217674763) (lf 9445872513900345000124) (lf 42334217674763) (lf 42334217674763)) (node (lf 1053944579064422538) (lf 3162491) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 9371810785588751548590) (lf 15101321435)) (node (node (lf 97316510998665) (lf 3285391) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783057) (lf 110514274869385) (lf 16577781927)) (node (node (lf 50029859659787) (lf 3244331) (lf 50029859659787) (lf 50029859659787)) (lf 16577405111) (lf 14027399313) (lf 69826438291503)))) (node (node (node (node (lf 1138823) (lf 202317723713644) (lf 1138823) (lf 1138823)) (node (lf 14832279693) (lf 3326259) (lf 14832279693) (lf 14832279693)) (lf 66524279119897) (lf 1794263)) (node (node (lf 110511187370119) (lf 17249018101) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035923583082487942) (lf 3514795) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12953559221) (lf 14967070923)) (node (node (lf 11610988677) (lf 141304358985919) (lf 11610988677) (lf 11610988677)) (node (lf 846773498580123812) (lf 1179664) (lf 846773498580123812) (lf 846773498580123812)) (lf 869299194305118384) (lf 141302345490653)) (node (node (lf 117108257235077) (lf 3326221) (lf 117108257235077) (lf 117108257235077)) (lf 483381) (lf 15772246155) (lf 1080990369708572840))) (node (node (node (lf 10000375941) (lf 68727597867109) (lf 10000375941) (lf 10000375941)) (node (lf 10551960965571011592206) (lf 3309885) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 101716973658265) (lf 1761367)) (node (node (lf 7379454317793767399558) (lf 139105067163867) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342766217) (lf 3244399) (lf 11342766217) (lf 11342766217)) (lf 69823350956087) (lf 123709890977997)) (node (node (lf 87420906365067) (lf 141304358969585) (lf 87420906365067) (lf 87420906365067)) (lf 11142328842320922066958) (lf 125907840344261) (lf 1876069)) (node (node (lf 100615985504407) (lf 3326231) (lf 100615985504407) (lf 100615985504407)) (lf 7852171301) (lf 990906280989769868) (lf 16040943787))) (node (node (node (lf 9597689991) (lf 1117027413064843444) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 3342663) (lf 1351717) (lf 1351717)) (lf 8254873643) (lf 6510272585)) (node (node (lf 11476770955) (lf 14020088513050675347516) (lf 11476770955) (lf 11476770955)) (node (lf 102816082665643) (lf 3162487) (lf 102816082665643) (lf 102816082665643)) (lf 140200686117047) (lf 9298167940976811344076)) (node (node (lf 6420178585566483398790) (lf 9482770506747171700960) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8781505959783715651750) (lf 13490512007) (lf 7449927719)) (node (node (lf 10330428896601853558792) (lf 3326245) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825655847) (lf 1071978771065159878) (lf 62129722466349))) (node (node (node (lf 40134925950983) (lf 140204310323383) (lf 40134925950983) (lf 40134925950983)) (node (lf 1026919682631049348) (lf 3342675) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 68723839311931) (lf 12691792315561036808216)) (node (node (lf 42334217674757) (lf 2089087) (lf 42334217674757) (lf 42334217674757)) (node (lf 59926403964941) (lf 3277179) (lf 59926403964941) (lf 59926403964941)) (lf 1581121) (lf 140202833862871)) (node (node (lf 792713258540826760) (lf 3350935) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318390276241) (lf 114912455598217) (lf 16175128745)) (node (node (lf 1270064576834265098) (lf 3375405) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 12282290327) (lf 123709085556937) (lf 132507192090799)))) (node (node (node (node (lf 2483101701) (lf 24696987758) (lf 2483101701) (lf 2483101701)) (node (lf 120958896783508) (lf 3359031) (lf 120958896783508) (lf 120958896783508)) (lf 66524279021593) (lf 696389)) (node (node (lf 110510650499205) (lf 2056315) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833174537) (lf 3228003) (lf 31338833174537) (lf 31338833174537)) (lf 16980123837) (lf 14698504347)) (node (node (lf 7527046280383705464964) (lf 140204578889919) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580074636) (lf 1409068) (lf 846773498580074636) (lf 846773498580074636)) (lf 1153027620231119024) (lf 123709958095056)) (node (node (lf 14295670933) (lf 3408145) (lf 14295670933) (lf 14295670933)) (lf 1532085) (lf 59929625468941) (lf 1925227))) (node (node (node (lf 13221666949) (lf 68727329300565) (lf 13221666949) (lf 13221666949)) (node (lf 86441664369572064459407374) (lf 3440961) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 136902151184553) (lf 6376054855)) (node (node (lf 1812045835) (lf 140204578660539) (lf 1812045835) (lf 1812045835)) (node (lf 11342749833) (lf 3408241) (lf 11342749833) (lf 11342749833)) (lf 34638576082975) (lf 14832853197)) (node (node (lf 96216999387271) (lf 141304358904001) (lf 96216999387271) (lf 96216999387271)) (lf 105015240155307) (lf 125907571875973) (lf 7852564517)) (node (node (lf 118209782161559) (lf 3195163) (lf 118209782161559) (lf 118209782161559)) (lf 12416622757) (lf 14966989003) (lf 1126030764498567338))) (node (node (node (lf 10134610055) (lf 69827109511255) (lf 10134610055) (lf 10134610055)) (node (lf 55528894308389) (lf 3342667) (lf 55528894308389) (lf 55528894308389)) (lf 12685107371) (lf 5839069209)) (node (node (lf 13624270987) (lf 14020088509751603462204) (lf 13624270987) (lf 13624270987)) (node (lf 129205167038635) (lf 3309943) (lf 129205167038635) (lf 129205167038635)) (lf 105015911243935) (lf 69825498701911)) (node (node (lf 1224988445433233416) (lf 9482770504547611443392) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 8781505959233624260750) (lf 1035945575462789254) (lf 13208400242012120989734)) (node (node (lf 101715094446217) (lf 3309863) (lf 101715094446217) (lf 101715094446217)) (lf 4228309015) (lf 1071978771065127054) (lf 68726792233005))) (node (node (node (lf 22541666164741) (lf 1117028512710705334) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628003282983) (lf 3342681) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311917) (lf 8255152219)) (node (node (lf 9731940491) (lf 69827243663423) (lf 9731940491) (lf 9731940491)) (node (lf 11068316684945203691532) (lf 3391869) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1441187619047702584) (lf 140202833862815)) (node (node (lf 936845489248256136) (lf 3482023) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030833297) (lf 1663051) (lf 16712081637)) (node (node (lf 12550627467) (lf 3506477) (lf 12550627467) (lf 12550627467)) (lf 1515577) (lf 123709085556881) (lf 17114734831)))) (node (node (node (node (lf 4630618117) (lf 16175194289) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 3178809) (lf 1302559) (lf 1302559)) (lf 106115288719513) (lf 7852433429)) (node (node (lf 92919001391241) (lf 68727732002907) (lf 92919001391241) (lf 92919001391241)) (node (lf 1333088032240467976) (lf 3391845) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 16980091053) (lf 53332555817037)) (node (node (lf 17043571204103) (lf 9445881521099733975230) (lf 17043571204103) (lf 17043571204103)) (node (lf 34637770743823) (lf 1671244) (lf 34637770743823) (lf 34637770743823)) (lf 55530505183301) (lf 843877)) (node (node (lf 17044108140551) (lf 3522833) (lf 17044108140551) (lf 17044108140551)) (lf 4094107701) (lf 12249124504285601153036) (lf 7449960523))) (node (node (node (lf 1006706695) (lf 13724936101521842143284) (lf 1006706695) (lf 1006706695)) (node (lf 122606218076303) (lf 3547567) (lf 122606218076303) (lf 122606218076303)) (lf 9150418326558640242840) (lf 7986667543)) (node (node (lf 2885804043) (lf 1144052309766652090) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 3506545) (lf 1400875) (lf 1400875)) (lf 69823216672815) (lf 15101305045)) (node (node (lf 11745239183) (lf 141304224751809) (lf 11745239183) (lf 11745239183)) (lf 105015240155279) (lf 1026932878649892996) (lf 1876165)) (node (node (lf 963857191877664902) (lf 3326235) (lf 963857191877664902) (lf 963857191877664902)) (lf 12685058197) (lf 14966988943) (lf 68726792478797))) (node (node (node (lf 13355901063) (lf 13798732086666477748310) (lf 13355901063) (lf 13355901063)) (node (lf 10773348927599370608644) (lf 3457357) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 12819325083) (lf 6510256153)) (node (node (lf 7453250302387237781643) (lf 141304224522429) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204361715851) (lf 3424633) (lf 129204361715851) (lf 129204361715851)) (lf 140200551833775) (lf 69825364418591)) (node (node (lf 149534722326536) (lf 3219847) (lf 149534722326536) (lf 149534722326536)) (lf 132503030849709) (lf 4899528713) (lf 1892519)) (node (node (lf 828746454143238280) (lf 3424553) (lf 828746454143238280) (lf 828746454143238280)) (lf 93696104730989123407757334) (lf 16174948557) (lf 69826572574823))) (node (node (node (lf 40134926016521) (lf 8121147449) (lf 40134926016521) (lf 40134926016521)) (node (lf 10847144912192706764806) (lf 3244383) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 11658900734477227950124) (lf 6376087579)) (node (node (lf 13758472331) (lf 14093884496544902529118) (lf 13758472331) (lf 13758472331)) (node (lf 11068532865973856010252) (lf 3539325) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 106115691421873) (lf 17114587351)) (node (node (lf 1243022086067363844) (lf 3383707) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 132504104607889) (lf 1486246157188947978) (lf 16711983273)) (node (node (lf 981886983952621706) (lf 3457327) (lf 981886983952621706) (lf 981886983952621706)) (lf 31339772715033) (lf 132505178546321) (lf 140203773485231))))) (node (node (node (node (node (lf 141837671120900) (lf 17114718383) (lf 141837671120900) (lf 141837671120900)) (node (lf 14832328845) (lf 3227955) (lf 14832328845) (lf 14832328845)) (lf 66524816023605) (lf 185823505596500)) (node (node (lf 92918464454791) (lf 17249018103) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617059360903) (lf 3440993) (lf 100617059360903) (lf 100617059360903)) (lf 139100906021037) (lf 14832853195)) (node (node (lf 11611021453) (lf 141304358985975) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059277) (lf 3473791) (lf 103915460059277) (lf 103915460059277)) (lf 141300197728441) (lf 1843297)) (node (node (lf 12147957909) (lf 3358987) (lf 12147957909) (lf 12147957909)) (lf 8855301943827497287824) (lf 129206375243915) (lf 16711753897))) (node (node (node (lf 10000343173) (lf 141303419117745) (lf 10000343173) (lf 10000343173)) (node (lf 52228882882575) (lf 3391803) (lf 52228882882575) (lf 52228882882575)) (lf 106115288703145) (lf 14295802005)) (node (node (lf 7379382255801213173892) (lf 140204713140459) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766245) (lf 3424615) (lf 11342766245) (lf 11342766245)) (lf 69823350956091) (lf 68725987057741)) (node (node (lf 9961376916589078724614) (lf 141304359002353) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 61027123585039) (lf 2080894) (lf 61027123585039) (lf 61027123585039)) (lf 11953940565910847266820) (lf 1925349)) (node (node (lf 10256777044238889312262) (lf 3211543) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 4094074901) (lf 990906280989769924) (lf 109412288176133265261412394))) (node (node (node (lf 2617434119) (lf 139104664461493) (lf 2617434119) (lf 2617434119)) (node (lf 999903581552459926) (lf 3342661) (lf 999903581552459926) (lf 999903581552459926)) (lf 8254890043) (lf 14430036119)) (node (node (lf 80396297311661228071944203) (lf 68727731888189) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 32438747488267) (lf 3277173) (lf 32438747488267) (lf 32438747488267)) (lf 140200686117051) (lf 14832804045)) (node (node (lf 10671480967) (lf 141303956250817) (lf 10671480967) (lf 10671480967)) (lf 105015105872015) (lf 1468229559387742214) (lf 1892455)) (node (node (lf 1677893641) (lf 3178789) (lf 1677893641) (lf 1677893641)) (lf 9002857885867424645268) (lf 16040845515) (lf 62129722662957))) (node (node (node (lf 22541129293831) (lf 140204444672183) (lf 22541129293831) (lf 22541129293831)) (node (lf 125905692565637) (lf 3227987) (lf 125905692565637) (lf 125905692565637)) (lf 9224227824150619963546) (lf 6510157849)) (node (node (lf 24740152582149) (lf 1153060609606779068) (lf 24740152582149) (lf 24740152582149)) (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (lf 9371810785588751548574) (lf 140202833862875)) (node (node (lf 114908697043081) (lf 3293443) (lf 114908697043081) (lf 114908697043081)) (lf 132504104607919) (lf 14027399367) (lf 15503777959)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (lf 12819292327) (lf 16175079633) (lf 13503584176538450182190)))) (node (node (node (node (lf 9262121092) (lf 202317723713644) (lf 9262121092) (lf 9262121092)) (node (lf 14832607381) (lf 3391797) (lf 14832607381) (lf 14832607381)) (lf 35737953443865) (lf 14631485652)) (node (node (lf 110512261111943) (lf 16712114361) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035927981128999046) (lf 3539297) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 139101174472885) (lf 16846151899)) (node (node (lf 13758472325) (lf 141304358887647) (lf 13758472325) (lf 13758472325)) (node (lf 792728653582860428) (lf 1245208) (lf 792728653582860428) (lf 792728653582860428)) (lf 9445602264933595545776) (lf 141302345490641)) (node (node (lf 117110136316053) (lf 3211535) (lf 117110136316053) (lf 117110136316053)) (lf 483383) (lf 1053962173263995018) (lf 1117019166727536808))) (node (node (node (lf 11074117765) (lf 68727597867093) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399830) (lf 3350935) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 136901614280873) (lf 778327)) (node (node (lf 7379454317793767399556) (lf 139105067163835) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716705222821) (lf 3285391) (lf 101716705222821) (lf 101716705222821)) (lf 35738356146207) (lf 139103322218715)) (node (node (lf 96216999387275) (lf 141304358969569) (lf 96216999387275) (lf 96216999387275)) (lf 11142328850567594852366) (lf 112713432342661) (lf 7852630117)) (node (node (lf 118208171548823) (lf 3424537) (lf 118208171548823) (lf 118208171548823)) (lf 7852171285) (lf 990904631520952460) (lf 16846250187))) (node (node (node (lf 10134560903) (lf 1135041811574325428) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 3424585) (lf 29140078370853) (lf 29140078370853)) (lf 8254873627) (lf 8120967255)) (node (node (lf 13624254603) (lf 14020088513050675216444) (lf 13624254603) (lf 13624254603)) (node (lf 96218878664843) (lf 3211639) (lf 96218878664843) (lf 96218878664843)) (lf 106115691307167) (lf 1826911)) (node (node (lf 1187857) (lf 9482770506747171700928) (lf 1187857) (lf 1187857)) (lf 8781442908838841073806) (lf 15503909063) (lf 7986798663)) (node (node (lf 84122774184073) (lf 3211559) (lf 84122774184073) (lf 84122774184073)) (lf 3825655831) (lf 999913480043151502) (lf 68726792429645))) (node (node (node (lf 13745036271621) (lf 140204310192311) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 3178841) (lf 1368103) (lf 1368103)) (lf 68723570860077) (lf 12691900401952093700120)) (node (node (lf 9887652990688889487364) (lf 69827243728991) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 3309947) (lf 33538124849165) (lf 33538124849165)) (lf 35738356260921) (lf 123710025162911)) (node (node (lf 936828446616682632) (lf 3416479) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030833321) (lf 13490495625) (lf 16711999689)) (node (node (lf 10671579275) (lf 3391789) (lf 10671579275) (lf 10671579275)) (lf 16577388711) (lf 132505178579145) (lf 140203907735783)))) (node (node (node (node (lf 4630585349) (lf 24696987756) (lf 4630585349) (lf 4630585349)) (node (lf 120958896783500) (lf 3424567) (lf 120958896783500) (lf 120958896783500)) (lf 94300641436780481776877592) (lf 958549)) (node (node (lf 92919001325701) (lf 69827377979499) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833158153) (lf 3260771) (lf 31338833158153) (lf 31338833158153)) (lf 12685058221) (lf 16846119067)) (node (node (lf 1171471) (lf 140204578693311) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1425454) (lf 1433647) (lf 1433647)) (lf 1153027620096901296) (lf 140752589668572)) (node (node (lf 117110136283269) (lf 3440913) (lf 117110136283269) (lf 117110136283269)) (lf 1532087) (lf 12249124504285601153092) (lf 7449976939))) (node (node (node (lf 13221798021) (lf 68727329169461) (lf 13221798021) (lf 13221798021)) (node (lf 87421577519247) (lf 3473729) (lf 87421577519247) (lf 87421577519247)) (lf 136902151184537) (lf 7986733143)) (node (node (lf 2885787659) (lf 1144052860663447770) (lf 2885787659) (lf 2885787659)) (node (lf 12416589993) (lf 3441009) (lf 12416589993) (lf 12416589993)) (lf 69823216705583) (lf 16980353243)) (node (node (lf 9731956871) (lf 141304358772929) (lf 9731956871) (lf 9731956871)) (lf 97318524510351) (lf 125908377247941) (lf 6778560549)) (node (node (lf 100615985488007) (lf 3244315) (lf 100615985488007) (lf 100615985488007)) (lf 12416622741) (lf 16040730827) (lf 68727060930667))) (node (node (node (lf 11208351879) (lf 69827109511223) (lf 11208351879) (lf 11208351879)) (node (lf 55528088969221) (lf 3375437) (lf 55528088969221) (lf 55528088969221)) (lf 12685107355) (lf 8120885273)) (node (node (lf 11476885643) (lf 141304224768245) (lf 11476885643) (lf 11476885643)) (node (lf 129204227498123) (lf 3342711) (lf 129204227498123) (lf 129204227498123)) (lf 140200551866543) (lf 53332690001951)) (node (node (lf 1224988445433233416) (lf 3162371) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 97318524526761) (lf 1646665) (lf 1958119)) (node (node (lf 828746454143238280) (lf 3326247) (lf 828746454143238280) (lf 828746454143238280)) (lf 3691307031) (lf 1071978770662473870) (lf 1957999))) (node (node (node (lf 40134925950981) (lf 1144050110474928310) (lf 40134925950981) (lf 40134925950981)) (node (lf 30239321546759) (lf 3244381) (lf 30239321546759) (lf 30239321546759)) (lf 68723570810925) (lf 6241869851)) (node (node (lf 95117487743115) (lf 69827243532351) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856059428) (lf 3416479) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 175926223028284) (lf 17114587355)) (node (node (lf 936845489248239752) (lf 3514795) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751733905) (lf 58829979623499) (lf 16175112393)) (node (node (lf 14698111115) (lf 3522861) (lf 14698111115) (lf 14698111115)) (lf 35737953558569) (lf 132505178579089) (lf 140203907735727)))) (node (node (node (node (lf 2483200005) (lf 141303419363505) (lf 2483200005) (lf 2483200005)) (node (lf 34636696870935) (lf 3211577) (lf 34636696870935) (lf 34636696870935)) (lf 136902151184567) (lf 14832804037)) (node (node (lf 110511187435657) (lf 68727731871803) (lf 110511187435657) (lf 110511187435657)) (node (lf 1333096278779019272) (lf 3424613) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 9298023808194401697964) (lf 68725987057755)) (node (node (lf 25839664226311) (lf 9445881521099197104318) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026049810447) (lf 1835104) (lf 61026049810447) (lf 61026049810447)) (lf 42336097181701) (lf 876645)) (node (node (lf 30238650343447) (lf 3178773) (lf 30238650343447) (lf 30238650343447)) (lf 3825639461) (lf 12249124504285601103884) (lf 7449960491))) (node (node (node (lf 1543577607) (lf 139104933028069) (lf 1543577607) (lf 1543577607)) (node (lf 105014031999119) (lf 3178821) (lf 105014031999119) (lf 105014031999119)) (lf 1531963) (lf 14967038151)) (node (node (lf 5033287691) (lf 2072701) (lf 5033287691) (lf 5033287691)) (node (lf 32438747504683) (lf 3539313) (lf 32438747504683) (lf 32438747504683)) (lf 69823216672799) (lf 139103322218701)) (node (node (lf 96217938911371) (lf 141304224686305) (lf 96217938911371) (lf 96217938911371)) (lf 131404458762415) (lf 1026937276696404100) (lf 1876133)) (node (node (lf 963870386017198214) (lf 3359007) (lf 963870386017198214) (lf 963870386017198214)) (lf 16443220149) (lf 16040730767) (lf 68726792478765))) (node (node (node (lf 13356032135) (lf 13798705064517816729654) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 3490125) (lf 99517413531813) (lf 99517413531813)) (lf 16845889723) (lf 8120868937)) (node (node (lf 1155085) (lf 139104664395965) (lf 1155085) (lf 1155085)) (node (lf 1053944579064430763) (lf 3449251) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551833759) (lf 12913288357932669026390)) (node (node (lf 97316511015049) (lf 3227907) (lf 97316511015049) (lf 97316511015049)) (lf 106114751783081) (lf 4899512329) (lf 16577847527)) (node (node (lf 101165338640520) (lf 3457321) (lf 101165338640520) (lf 101165338640520)) (lf 12819308727) (lf 14027432081) (lf 62129856897071))) (node (node (node (lf 40134926082057) (lf 8121131065) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144912193109417990) (lf 3277151) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 106115557187757) (lf 8255135819)) (node (node (lf 112711552835723) (lf 14093884496544902529086) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511147) (lf 3359103) (lf 103915728511147) (lf 103915728511147)) (lf 141300197744829) (lf 14967038111)) (node (node (lf 1243039678253408260) (lf 3178761) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 7084346957107568115856) (lf 14698520779) (lf 15369576617)) (node (node (lf 10403094669) (lf 3506479) (lf 10403094669) (lf 10403094669)) (lf 66524279136297) (lf 132506252353681) (lf 16040943791))))))
set_option maxRecDepth 524288 in
private def p700642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c545b88b2504261a6c05a801918061f2c6004c0397fa2c545b88b2508d22fe46014bfb931625844d0898912b226cc0f481eb071a180c0c14be382f2037c0f1821117fa2c5458f8b71164a2c3410980b500322fec0e18b97180a1124255822517c6183c33881ed136e25845038a67072205ec328860697c71a6c3638b1d0faa19a45918be3164230363858c0b976a205a604cabb157130160bc81e30426084458f8c050c1e1ad458e8bfd162a11a45f64c078db22c9c3fa891e980b05e40f182130d3608442348b71164a2ff458a86c7163a1f545fc8bff18072fbc600cbe316412ffe3348b2297371fd45904b9797fa2c545b88b2508d21a6c0f18b1117361a1430786110d8e2c745cb87d5089207a44d98959133e060c1d083af16b7235457a896f16b52ff624b848507312e6e1238249026606fa5cbc4690d361b1c5cd8b1d07420ebc3ea8b9697f705e406f81e304222dc459280b500322c3c5df8ba317e308745f84bf987420ebc5cbc4f5172e23525f8c1db03c2013c0e0492d925a2c8a5f7c7cb09ee28cc4b78af511a223542278b898d062e225f0c17901be078c108845307320e6c2508b1916e22c9423482130d3602d400c8be10c121834366859101e226244c5895912c226cc4d081830c0618740f6844f17bf2f7c4674be182f2037c0f1821108a60e6424b8b150736128458f8b1916e22c9423482130d3602d400c8be117de183c33886b5163a1f545f88bed8cd22fb45914bf7951625dc51c84f697eb28e45f9ca8d15152fc60be899f12b226cc0f6844f17be23425f7c21d02f2037c0f1821108a60e6424b8b15073612845b88b2508d2084c34d80b5003218443638183163a267c3ea895912ae26cc003803b0382076c5878bed1646104c27a8a3312de2bd4468844f0d0607b25f6cbe316422fae5948be989ee2f9e55c8be5957628da5f1c7810cce2c6a4d7cadf135d2f860bc80df03c608442298399092e2c541cd84a116e22c94586846904261a6c05a80191736183c33886b503d62c744d987d512b2267c0c1861d11aa2f7e57a896f146613da5cdc4690d3605e430886c703062c744cf87d512b226cc5cd81e9089e234457a896f1466072427a4bdd8dda247449087a911752f6e5ea8b2297b32afc14f89e392f2278a5ebc97915f92f564348bac97a710740da81da97a32c0457f4bcf91361a0c0f689b712c2281c533839102f6181a5e3c17903c608442468481073210740ed817903c6084c1088469092a124458a848d09020e6458f841d07e22f1c5e58b22979b25d455c8816979719940f08bc9813e2c6a5e3cb250faa1a6c5d6894712622c845e2cb27102e2e2c5e1cab517832bdc57a4bbf9312262c4ac8961136626845dec17d02fe0e345ddc60303d92ee635886bd0c1e06ec3778246970f2e1c0f44bb7812a2c6a5dacab915762a225d9c91d164d2ec61f8813b04852ebe367813b04912eb644986210e76213a5d5c1ad083a076a5d3c1ad174e02140ec4ba98122003a5d3c1ad03b607641ef8091048604b40074ba590d210944494ba3961a05e406f81e30422084c05a801901e203bc5cd8959133e18640bf4ba18fd22e7e3ba872a97371f54173859116222c3c58f88bf09da11a434d895713662b3400381e903d600ec1c7843f089e112430286710cfa127c46886cd07260ecc1df8af315ea18240f0897d12de024404f8aff156a003c58d812d102e19945908b23173624b45938b9d9202240c3a4885e973700ec44987690eea155443b872b0fd21c0c2f585d4973312c458b4b9795ea2bdc5194b95946613ca5c9c3df07312e4604e8b12971f233c468872f10752e363e488169717234446a889b11320ebc5c4c61d03da2e1e0c18b8593662b9c4cf4b83894212cc588813904952e0644987570e761caa5bfc6bd0c1d2df62898517098a132c215839896f71c6437786af0e352de63788807027a17a42ea430b86162c525bac7d7027a0d425b9c47509f52db6433886510c60e643078b750e5513764208843107e183c1cc88030dda219426e89208d7723944218b7309af135c5b646af8d761abc3074b7790ca24725b9c83f16e6200c432891a96eb0ef439e862a96e7210441f860f10061b9c48f4b71893612241cc41d783ae2c3a3fec7fd114e246a5b7c919124222ac5b6c4dd07312dae41f88ea96d3147c28d8b45800e2d143034b678eb61552390c8650c9504d609a812f001d089e1c88a05140e25744b089cf13ca1c84195832f04fa089c3a889048e430b2439087a304fa240c113833096cb01e403d8b1b16c71e145894b618eae16b42d887ab0e7a1caa5accb5916252d7e1bd876d10521fa43bc872a96bb1dec3b7872a90071ff4401872a96b728cc27d4b598f062c8a4f9cabb13e513462688b1696af2bdc52c4b558eee1caa5a9c82916412d463b5872a969f0af417d4b4d95321c8a3c3c78716351ab6356860e969704840ac4b4993962d1e003896912cd2d165348963955e258a5a1c919164d2d0620d842707312cfe3f68b16967b20a43bc876d0fd61caa217c2bf05ed108e217842307312cee2c085ac96730fc40d78874966f18a41e2884c850b2c4c1428b16966b176429785cd1667160c00745b38b5e16cc2d84b3196262c541318314965f16c42dc85ae965b0c4c18a833705c92cae2e685d501aa163a594c7cd102d) (q (ReplayFast.packedGroup 6 0x2eac0dd8b0f048e090c3678701022e2c9c5e7870b150a2a244b7897515ea266446783af0c3a056c3fac18300ca268c30cc963000d08964bb89c283d71bf43fa85cc83932c7c0bc80df03c6084c108817b163207ac30c84690d3607240e384fb044a28e41118c128c3307ac58f8b1902f2037c0f18213042211a434d80b50032308c58e86c70d6a183c5c2862d147225dc545861896a31ddc5a846198e161864369817f0c0e267c5738a62984707ac58f8b1902f2037c0f18213042205ec234869b016a00640758b1517fa2c3c0bc8b85147225dc545870b0446308c613c1d907c607825c2cb8509f613dc30181e707420f2c0bf8391133e30965738a029847018c1124c218fe61fb43954b8589f613dc1d0844917092e8e0518b12844b056c4cc8975146e2a2427b82250e1507ae58f817901be078c109821102f62ec40f58bff163e2c640bc80df03c6084c108817b17622c940f58019016a11a434d8879184107a627d84f707f210142248ba303d1308632e81c909f628cc4b78af518460e341d781e9119e26dc341896114ce3082611c183133e26944ac896913662b240f4844f171d3086328865d0c0d306625083e91832091260fcbc509ed307627d8bed97ce205a5d8c49d0d962c540758b1c91bf2a2c4bb8a3909f507ae00c80b517f62c4458c817b02f2037c0f1821108d2084c34d8b1f161e07ac46f83f507662fb458e80f30d6a0b9c307849f09f606bc5d84bed8b2203ac3668b150d0a2ff40d68bec91bf2c7c0bd81eb161e2c440bc80df03c6084c46f8b1d0d6a183c60dc1af03b5306608b8c1789ee30565e2815a91bf05ec5878b1102f2037c0f1821101d62c5446f8bfc83d72c3c588817901be078c108846904261a6c05a80190c221b1c0bf8b1d133e03ac4ac8b1513662ff40f481eb035a112433e81db0e160fd45478c07931613d2602c683075e233a5f6c3df048d2f965448bcb957626625e4c15b178f13ec5e2cbe513312ec651c845312ee091c5458b738d9e1c2a4c5c9791475237e0d681da82f705e406f81e3042205ec240848d092a2c341098b1f016a006446f898b16e61834366859101e22efc5d88bff02f2078c1088491162a1254592846904261a6c4d0c94712622c8459387cb13412ec61cc8ba517fd277e55d89de974b21a420f8bac96e7262c0bc81e30422124458a8495164a11a4109869b163e183c35a8b1d0faa2dcc2838bb1164619a45d88b2302f22f2c5874b8583da2e140be4b7382f2078c1088495164a124458a82131316183c35a8b1d0faa1204246839908d22c7c5b98b0f17fe2f1420f8ba4978b0f7c1f5866917432eb45914b7382f2078c109860f0d6a2f1c58e498b82f2078c1088491162a1254592848d090211a4109869b163e1b1c58e87d516e62e844c58bff176324c459389a18db226824c5c39913162e9628a837d16422ffc592869b175a219c5e24ba182f2078c10986c7163a2f1c5874b9992b2298c3034b73892a1204246839902f20fa41ef84ff07d6076c5d68bff161d237e06f817b161a02d400c8bfb01e205e40f18211092a2c942488b150faa084c240848d07322c445d58b0f099611a434d8b1f1316237c5ff81e312622c9c5d789a1980a2e2a4c5c41f17fd237e0bc81e317562c3c2658b1f17fe2ec45d6417b961a05e406f81e3042211a4109869b163e02d400c8b1916e60e4c1cb83c913162c94364849d0d96237435b88db11be2c5458e860f02f6268425084b3044a12bc5938b1710de246c3eb87f716421f344098bb50e152b363f78ba0936b1fa439549a182f2078c108846916322fb40bc8b0f036a2e945918665179207624aec6cf180e2c820bdc1e3162206ec0bd84a1048e090c380813917322c9a0bdc17903c62c445d38b0f0c5a0f2456689b5136e25744b08acf140e299c4d08391074205ec27a8607147219f4609c97715161c2a4d0c17903c62e9c58781bb0c5a113c60989a10d9e04ec1224acd82f2078c5888ba7161e06ec31681e903d60e3422786030cfa060c4cf8959159a2684609c6ff048d2f8658089f893430f2426f84db164e2c5c27b8a3112fa2bfc48089030fca19a442f498b963205e406f81e3042211a4109869b016a006445f849f05ce03bc4c4898b177e2fec4ac89611366280c4d08be09823304427a4c0f8126003a5f0cbe10892303a04ac095001d2f865f0865d03052f861c683a103da13d43698b9794761c2c4bc8a8e96e72c640bc80df03c6084423482130d3602d400c8b71164a2ff45f083f50766127c21f8453172e2dcc304860d0d9a16440788989131625644b089b3134207b43018683030613ec1d78c1194762f5c4674b7382f2037c0f1821116e22ff41d9849f087e0fd458a8b25163211a4109869b016a00645b987d518032c7436386b50c1d2dce5c484ab16e625bc57a88d111aa1a0c1d781ed17470e444db8ad1140d2dce5198b72971313d45fc8a3312de2bd44688b8911a92e5e0bc80df03c608445b88b25161a084c05a801917f603c45d1859103862e5c5f1c6090c1a1b325f0cb1f163205e406f81e304222dc4592846904261a6c05a801917c22f8c304860d0d9a1644078898912b226cc5018bfb180211242558c0f844a07b41c88683075e233c602caf512de300e542870a980302d400c859101e22efc3348b2302f2037c0f1821117fa) (ReplayFast.packedGroup 6 0x137c38081bb048d1fd648e891f0ebe2ce230ecab5102d0726198881302fb27e45808ab282f705cc0bb812d175102560bc80df03c605ec0be821304221ac436086bd092230d43078b1d162a2f4c0758b0f161a07244a485090e222c8c0b98177009a19ac098809516350ebe1b2837d162e2c840f4c7e1101d07260bc81e304261ac43618211091a30d435e860f174a2c8c5e98b0f0dd6313a0bec95f02f2078c0bd8b1902fa07a40e48b2316ca02d400c80df0426084434d86b10d861b0435e8469164a2c7430780eb0c5a2c545fe83c9075e26844da8b2712662c843e48b5a875f05e406f81e3042205f40bd82130d822c740758b1517fa0f2435886bd0c1e18b43618b2508d207a4386869b12be2c640e48b2316ca02d400c8b1103762ee412284a109be045c27a8b2714662f3c4b78af5119e0ebc30e87f51881257e0bc81e302f62c640be81c916462d9405a801901be2c3c4af80070426084435886c10d7a11a458e860f01d62c545fe81b5184e076c03183df17722c4427d811d18292d9606f83f508262c3c10982110d621b0435e8b1d0c1e076c07581b507432ff458a41c982fa2c640bd81e9128a2c844978b2712762c9405a81e3003205e406f821304221a6c3608469163a03ac3e48b1517162ff457a83c912de28cc27d84f70742072251dc769173d26ee0ad832f17c2264a4d9ca81137521be4b68aca83d32d9458881e902fa2c640bd80b503c600640bc80df0426084434d86b10d861b0435e84690c1e2c9458e862d01d62c5424b8bfd079226844378b27136a0fd45ed486f82f2037c0f1821102fa05ec10986c1163a03ac58a8bfd092e1af4358860f0c5a1b0c59284690d362d9458881e9163202d400c8c4d10de2f7459184a109ae104c58b8a3b02421f244d98c4096cb07a40be8b1902f602d40f1801902f2037c10982110d361ac436186c10d7a11a43078b25163a1bbc0758b1517fa2ee425084df164e13dc519896f15ea2e2c3e48c1913672d9459049598bf22c6a0f4c17d163205ec05a81e3003205e406f8b0f12be001c10982110d621b0c36086bd08d2183c58e80eb162a2ff40da8c2703b6018c1fa83e507be2ee45ee8b11164e04742598c4082fb2c640bd80b503c600640bc80df0426084434d86b10d861af4234860f164a18b45c4817d03d22e1459384b312b20fe44d08bcf17bd25660bd817901be078c10986bd0d62183c31686c1163a1b0c592821108d21a6c05a8019147613d43ea8a33162a03bc4b78bfd13122bd41e48959186226ca5c2c17903c6084c35e86b10c1e18b43608b1d0d862c9410884690d3624bc4998b231642104c3e48a3b095626845ad41e982f605e406f81e304261b0458e86c3164a0844234869b016a00645fd80ef0faa2e1457a896f146607a25c2c8d511a20ebc30e844f170d05f60bc80df03c605ec58682130e1a1af4358860f0d822c743618b25042211a434d80b500322c3c5df80ef0faa2e9c588817d164e2e2c57a896f14662e120bec7d5003202d40bd88ed12662c845c28a3312de2bd40be8bf917dd2e9e5d381af03b6091c1d9845307312e260bd817901be078c10986c1163a1b0c592821108d21a6c58c80b5003231146258b210f922e245938b8b15ea25bc5198bd7096613da5edc41317b52f5e05a81e8971305ec0bc80df03c62c3410986c30d7a1ac430782110dda31346278b22947713d45c48a3b17ae30c2627c66b0e3217ec58d4c4d90ca2eb45ee8b938766114c5c94c4b82f62c3406f8c4a97bb1bb448e845917b9312e2ff817903c6084c35e86b10c1e1bac38c4bad975a0efc4494c499462311e58089be988b05ec0bc80df03c62c3410986c1163a1b0c59286bd0d62183c10884690d362c6405a8019161e2efc07782e70faa311438c85ff1642311c5888b85146625bc57a88d5075e2fbc5c5817c988f06bc0ec8161048931165928469163205e437786ed0c862c4459381db09660fd41d98b89087e127a5eac1ed17aa181a608cb1305022c5a5decb71093630424b0c2730651257e4ab895f12b225844cf89b71779310e4af80069883056c5e284f0987f131c2668398987b2c4c12f831498771fe44144c31871e30c261cc00703da2eee5dd895e986f1fac3f8872a96ab2c8458d88290fd61fc45aa4c35890212341cc49bd92da26f2619c9b703d93016514847c940729dc355444995a2299a0bec449095626cc4ac899f02fa05fc1d7860311aa233c0f687bd137a22944b68af0936726cc50181ed180a0e42618c44f1342233a617c7f709ae0d32616c2d118571de43b6872a985326fc1194c238afe16b2608c86716dd2ffe333866917632ec458d49b589662f3c60847ef8fde26d25facb151626098418a4bd594ce2eee56889b697631e045914ae595ce2b92545c98901e1298e3858bf509f1270e5468a388bfb17f458d47878f0e2c4a4bbca030721072622483911406281c4ac8961133e26dc5dd818282f72c7c0bd8977039126861d7861d0306267c4ac8a0314c60e440f3860692ef006405a817901be078c10982111762124458a8481091a0e640758b1d12ee2c4423486c70d6a183c4e18bff0d362c9436386b50c1e107c4d08bd4938705e45e98b0e92ef05e406f81e3042608442488b1501d62c7436386b50c1e18b4240848d07320f245d88b2508d21a6c05a80190996))) (q (ReplayFast.packedGroup 6 0x25d44cc815c996f20ac3154cb5983e0572659c35d02b932c644b889916c90d3e60f815485a30b441a74c9d98e23272657c5e7167932a625784f6993b31ec63c4c71883631c2629c4cb18f52fbe3e78a978a3a167a4cec413193d255e472841d085231ec61f851291cb145c28a848b187d212e4728b248fe711a427b4785882213ea2d8c5b116391e0e250835386a62c5a3c0c957000d02ae005800d01551db6005800d0151028e0518c9c8bf32c5c26a8c528a63144c58c40a7884a10c41cc40a3814e1e04051820b1952029c051820b004a044c3c08a96815b2f140aa40a38146029c012800f02261e040568189011a2a5a1aec979133902b64998b2712962c6405180a7004a003c02980510226037c298884b161a182c0318b0f195e02b42fc81950de62c4425984f9146e25d44cc815302422c5c1ae87f9069e1744168858e815b14c44258b0d161e251459180a3014e0094007805101be018c0568783162e30b41b7834f0fda1fcc5f7830c89b7136c58b40a78bce029a04dc09b011e003a15ac34f162d029e05385310c122cf41b78779056a1db43c288190e560c3c3d985d100a62d9a59ec36f167932be4a589451632104c59141958b9e17543d5858e814f14c442580a3014e06240c98195015a003c02987770ed609ac3958c370ba21ecc18788230e352ff64cc84af195d0d561aa8b16814f028c3058c89014d2d265a4825c9097041c425453181461e04026800f0056009c31540a78426086c24281fc814703ec05181311095028e07d80a30a62029a5ddcbbb000d207e41688d48a63062410940a7801a002c29880a6814703ec0fa80a317fa0e640ca821a814703ec06c881f014532a62b7862a903f17cc2d640a3872603ec068884b001a002c65480a30a631e1405240a38bf2036406880d701f6002c3c0818901461c6c31585310aca09ac2e8881f061d32a6006800b0f02029c0c48a97986218aa425c5ff06ea05ca3c0c5e70f0218a410d871b128a212a4b2c965152d02be5df8230815b02bc00480ac90971cec42549d7835225ce30389a715d229924b3c72312ce001a414c6cf0e291e0603180df004a03ec083800f161a25cc58789d706021e045918ca9015e1cec3b6872b0f5a0b4458b87830bce20a23c1c94b12662c6459384130f0532a603185f9011e2c4c39d876b082a1cac3d682d110522c5c4a5893316322c9c3c1c4b1193d1e063c18781015d275e4b98025020e32a410289d707861d0c15a826a93af275c05785f90e36208c1864ca992e600940838629195202bc39d878110960852657c975146e13e2656cb27164a229c4734cab878609aa654c2b513af0dbc39d8783061a212e1df849d109525b64b689d6994f281457489a6994b240c48288971132328e42a885316c93286166834a993f270c0ae4973804a03ec0078107161a037c31480630116076c1dc83f51626003c01d882b193a252c4a2893316322c8c21d8b27079225ca64ec5e70e35326e2578230993322043a8827e992f0e441648a0715a2279264ac35d164125ce0ae8997133225cc4ba89dd15ba28dc14f82a1110213e427d87510962129c1d28c9384fe32461c889cf15d228120edc1db03c2013c647c025001d32360458097001d322e0ed8b0e99131bcc38a4b658c0e1c8c5b28a68990f247c593488b911e1cec3c7487391160f943ac88729387266c4e184f8990b037c0758315862a2c52641c7d508ee0bf2640c271097a0cc263fc2bf096e0cba63ec2c1065d31ee23f848b073131e628b8513098a2d0254bca970e4531de265841f0a292a5654a872298eb10a41cc4c73898a07c41234c7189961452637c483098a1442612c76d0ef23092636c6c50d66183a635c6d9096608c24d2c08d0132003a4b4c969134931a63e5881698cf151c0038a4915d2256a632c1e1161d308e2ec8c229837176460d4c63908612644754c6180fa056a61dc5dd18752836506860712da29b2504ca090721317e1cc8b71108623aa62ec0070256256c574898e966716c42d6802b16652b365668b2698b72484593496392c60e425fdcb2117f62c6a62cc2ed1025315e0fd8466826704b40994c558ffe2c5a4e2c979138925ae003896d12d520064008b2698a7136c1cc4c5187221c8c5048b65955e2a5a078cb8701e121be437839093f32d944fc486f941a21bc41d4c4f89c21c0c1254963800e258c504435186a22c5a625c3f1037d31260f78212813b02741b081389237246c5934a998bbe30624b3c96715022a62622c8410c5530c639e853c96772cec58e4bdf97be2c5a612cb3b0e55306e59d8b5c983304ec0b74139827205b2527cadf149d303e0f789a103c12fee3c28781162610445914b77894212bc2588b7716212fe61ab835306a20a04166839897df098c395486590ca2c9a5efc76d0ef21cac1b787ed05a20d34153830e97bb10641c88c2514392f6e0ad8bd797ca1c2a5e7c5dd0b0216aa5dfcc4713252ee60148ba98c420f1a5d3c4f7189208aa5bbcb270e022dda5cfc7230a522a445738a3e97170e444b68a0c83bb190c0ee4acd959a20a25c4c43f07312e1e003898915ce255a4dfc9bf12fa2e16541870a96cb2c045184b5b908612644714af5976a204a0bdc17b010a05da4dac2d1162d26860428ba892df306c58741338266003a4afc087181d24763be872a8377) (q (ReplayFast.packedGroup 6 0x2c642668b268a03140458c44fd89fa2c62273c4ed11da087427344c79632131c5934347868e2c5a19ec33d162d130e58b84c31631132658c84c9162d13a618b821d11da13b4274424184822c42488c911164d08fe11f8b108a0b141458c45038a062c62272c31709da23b427244e3862e13b410e84e289c32c9c58884e1162d136e26d8b1089b32c9c26c8b1089ab2c4426a8b1689a72c6458884d3164d134658c84d1164d133e58c8b11099e2c5a265cb1909962c42262cb19098a2c425b5cb1f164e2c345bc8b168a7714ec58e452d963a14b458d4b35963a2cd458d45378a6e2c72295cb1d0a562c6a29cc539163914be58e852f163514d629a8b1a8ac7158c58d456d8ada2c6a4a6c8bf10f21c1c476880b1299255643c880b0e0e23b42768954965b2c345ba8b169127224c59141df83be2c3a286c50d1631145628a8b1895bb2cb458a430d861a2c52189c313162923ae4758b2491cf239c592431186222c524a9cb2316d62c9228bc517163114462888b188a1f143c58c47918aae21e440582930f211e4e14988790aae202c3c946018e0e202c2ab8591029e1802187c30f162915962b28b1a811f2c6c0478b1281432c6c58680a11625059e0b38b0c82c3058458640999636026458741d583aa2c3a04fcb1b161a027c5874951976e2c32048cb0d01222c3a04bcb13012e2c3a0b2c16516190ac61588b12903f207c58d40939626024c5864087961a021c589416b82d62c32052c2930386053c0524383862e202c0a7829305ce0e0a1c0c29309da0c5c173880b070109ae149826a84d30a4c17382688f1f21e42ab82930f1d1e2e149887910161e2a2d0c5a11639168e2d18b1c8b0f161c58e458f8b22163a2c2c5851639160e2c18b1c8153053c2ab8293015106f60e1821d037904561738591029e04520a6c317043a053c0a6416d82da2c32124c2491621092e1258b1082df05bc586417582ea2c322a0c5910a8106660e181988a7f155c29f41b983722c420d7cb11035e2c3a180c3011629124658c84911629125e24b8b14893b2c5424e8b2489272c9458c849316290bfe17f8b14821b043458a410b963a2c340858b14860f0c1c58a436d962a2c4c1b68b0c86af2c5c58a835716250dce58a8b1906e62c821b8cb19161a0dc458a4359962a2c641ac8b1682232c540888b1c82072c340818b1486b72c54586835b162d0e1618b880b09da053c173838486ff0c5c2768293029e0b9c1bf4387862e0a4c0a7880b09da0e1a0b9c173161905c60b88b0c82ef05dc586494f96462c445be8b18821f043c58e45df963a177c58645db963a176c58f40ff963a03fc58a40f9963a03e45864105963a041458645f196362c342f88b1c8beb2c7458f85f5161917be5908b1b0bde2c722f9cb1d164217cc58f45f796422c342fb8b1c8b4b169458e46c98d922c92361cb250d862c7a357cb250d5e2c7a359cb1d0d662c92363c6c716391b1658e86c516491ae658e86b9163d1c363868b1e8e231c4458f46bf963a2c7c35f8b248d6f1adc59246b58d6a2c72360cb1d0d822c7a366c8bf0e0e164436648dd91ba2c9237ec6fd164d1bae3758b1e8ddb2c9c3768b1e8e032c9c3808b108dcf2c9c3738b1e8e0b1c1c476821d0e091be637c8b108dff1bfc5884703964e1c0c58846fb964e1bec58846f5963e2c9c37a8b108de71bcc58f46ef96221bbc58f46e996221ba458f471b8e362c7a38ac715163d1c4e3898b1e8e331c6458f449f89da22fc173849e929322fc38384ed101623b44a94931917e21e427688ed1016253a490c8bf11da13b4383887912a1247e5888b2516f62c7a1b3cb1716320d9c590435f86be2c621b2cb19161a0d9458b480596462c9c4988b188fff2c645918949163d0de658c8b2106f22c4a1becb21161a0df458c45338ffe20143954107961a041c58a41d98936061c1ca860b0d92212410a821b0c56032c29989a5001e07f40d581d8923b2b7c56e4919923e0fac48c46cb8f961f3435dcb250d962c72211c6c30de2201c5de86bb115622a421184dd1126245448e435f96260d7c58b491d923e24844538863123933ee45387fb123d33e62f0871899ef178467ac7190e361bac35746458c8a1bdc37e860e8c8b17542e989210c8a15fc3074cf38d7e1c6a678c68f117933be215841f07310a060d6828108420fca0f0c42d030e0782676c82f105a328a675c30f0a120c4a674c27504e6259a500c5830b9d25e64bc8a008ee71dfc3b94ce78b02173a672c5490b9d338e0ec8b0e99c320540ac8cdf957a266e546899a99bb234446a889b1132336e41788311419323e0648c8e8d5b1ae43564cd98e4e1ca43c54cd78bda1c62121ccd300b6090a66ac177020a04cc0ba4a0d941a0e42669c2430492190c0df4cd1824213044dd4ccf8d4e1c2a666c2cd09860d32665c04d01a6003a3b9c7730e55332617d82fd057e0b0c127825318a1331e2d385650ba1331620884f89987104464f4c75883a31d2660c4a1095e32fe1218b10997b0c4423082109977097c1e34ca199422c5a289c8e5168211fc263851298a7145c6298514936325e44d84c29883e31ea534ca690c0d25f64be8c2899730ed41354245848a2c42123c24716212e8e4a5871881471af405146f38de62c4240fcba3161d1fb63e7881e85a31fb4168417b82f62c424bac4fb146e) (ReplayFast.packedGroup 6 0x219c59341b7836e2c4224dc49b1649210e5918843164921264248b24908b2114591448d891a2c6210ec8bf11da22e20fec21d03f906360c68b0e830b0614587418983122c3a0c3c187161d063e0c78b0e8317062c58741b5836a2c3a59ccb0f162221e459c41ab961e06ac58841cf839e2c3a0d6cb0f035a2c42210cb1308422c3a2a5c54b163521964328b2291532c9c4548b24900f2c5c4038b2689bb2c8c5938b17163e13745924917922e2c9a455cb2711562c9226fcb2709be2c4220ecb19083a2c3a219cb0f163210cc5894425964610945874429961e10a458c442d961e10b45894431964610c4587443996462c4c21c8b0e83a7074c587442b964610ac58c441f9646107c58c41d183a22c3a21bcb23161e10dc58c4b6196c22c723bdcb230ef62c6a3b7cb1b0ede2c8a3bfcb1b0efe2c4a3b8cb230ee22c4a447c88f16451dd6590877516451dde590877716351da6590876916451dae590876b1635206e40d8b2089332c9424c8b1489172c542458b18891f2c942478b1896e32dc45924495964a125458c48db91b62c92242c485162912262448b248903120458c456f8ade2c6a2b4c56916352dd65d88b2084cf099c58a4263962a098c58942b385662c4a153c2a716250c0e1818b1484cb099458a42af855e2c4a2b9c57316351df6589877d16451e1e3c38b2285770aec589425f9626097c58a4261962a098458944279626109c58c441b9632106c5894b4196262d0458c4b63961e2e44586443596462c4c21a8b188ef32c843bc8b1296b32d645904b5f96362d8c5904b3796422c9c5868b5f162516ae2d58b1c8b5f16bc58e41b183622c3a0d9c1b3161d022658d80891619023658d808d161d022e587808b162502165878085161907ee0fd8b1083df07bc588423d847a2c42097cb17025e2c32597cb2f163904de09b8b0c826304c4586414982922c5a0a1c143162d04b6586812d162104fe58b813f1621051658b81451621051e0a38b108283050458846bd8d7a2c7a420cb2310822c92378cb1f0de22c9a2a4c549163516062c08b1c8b6716cc58e454d8a9a2c6a09ecb17027a2c323f8c7f1164125665cd8b268ff32c843fc8b1682972c5c0a58b1082772c3409d8b108fef2c9c58b87f71641058e0b18b0c867f0cfc58b42b985722c4a0afc15f16190ade15b8b1286c32c5c589836116190dd658a8b0d06ea2c821b5cb1516320dac589494b962a325458b4825904a2c8240ec81d16410d8e58b8b2106c62c4a1bdcb2116260dec5864369962e2c841b48b0c86ef2c64586837716250dbe58a8b2106de2c4a285c50b163114262848b188d631ac458f457f8afe2c7237bc6f7164d1b963728b1e8b5b16b458e45a78b4e2c722d4c5a916391c865918721164d1c5e38b8b1e82272c740898b1482132c740848b0c860b0c1458a430986122c5207dc0fb162903de58a80f7161905a60b48b0c8203040458640f581ea2c3207ec0fd1639159e2b38b1a8ad715ac58d45718ae22c6a2f2cb1b0bca2c322f0cb1f0bc22c6a2eccb1d0bb22c6a2f6cb1d163e17b458d45fb963e2c6c2fd8b0c928f2c7c4ac8b208bc72c842f18b1a8bbb2c842ee8b1c8bcf2c842f38b1e8bff2c8458f85ff161917a658f85e9161917f659085fd161917ae59085eb1619209e4138b209217242c593490d921a2c9a446c88d1645221e4438b2289ff13fc58c470f8e1e2c7a410c8211641141e2838b1891232244591490992122c9a487c90f164d206640c8b20925b2c844968b26925f2c8c58f892f164d24ee5918b2512762c7a494cb27163e24a4592494596462c844a38b1892872c845918945163d24e65908b2312722c92492cb2716462494592493d96462c9449e8b1892572c64593892b1649249e5908b27124e2c92444c889164525065908b2512822c6249acb21164e24d458c493396422c9c4998b1e927f2c8458f893f164924de58c8b2512862c7a43bcb19163e252c590487196322c7c49b8b269047208c590478990f22cda276c87911da21c2173c55710f2202c3c4426d85ce09b209acb17026a2c321c4c2e70526053c40584ed0711202647688768f1b155c40582930f1915562ab8554862f0c5c40588ed1011200e5938803162d213e45f884e8a7b16442ab853c909b21e4426434d869a2c5a5aecb2316ba2c6a595c59116552db65918b6d164d22ee45f88ba916f22fc47688b6917b23b445e492392462c9a5b7cb25164e2dbc58b47fd962e2c943fe8b2685b70b6c58b42e385ce0b8a16fc31705ce0b7a16ac2d5162926d64da8b1486730ce458b4335866a2c5a19bc337162d0b5e16b8b14859f2c541678b1685b30b6458b42dd85ba2c5a169c2d316290b8618b82e705c10b9618b82e491d323a459248e391c62c92470c8e116490d261a48b1686870d0c58b4345868a2c5a1a0c341162d0ab61568b12854b0a94589433386662c5a141cb1705062c4a147c293051d0a8e1518b1285570aac589433b86762c5a148c31705210a261448b16850f0a1c58b428d862e0a4c14642a985522c4a275c317043a23b4275428b85260c5c145487590f221d20e0c21d038106fe0e181be89af2c9c26b8b16887b21e414981c3087910ee43c829309da10ea243cb25090e2c5223fcb1508fe2c62166cb17059a2c52241cb2509062c6245ac8b5164d22c64588b24899b)))) (q (q (ReplayFast.packedGroup 6 0x35e6089831085672504249830d0566145a6bbc68d0ba135ce2618d729aeb17542e8868d0b1d35ce26483989ae30ad41a9845b05c535be3d8846305c935b634b81fc9ad726d41884d699ac6003a6b3c0fb021a003a6b2c2cd060a2d0415d4d6381f635525fac10d17e9323e0268c8e9ac324543d8834c9abf1ec42c84d5d8c4a14fa6adcb410992143a6acc8ed117a1a4c2eb4d5781fe355616783109aa704445fa4d518e860a4a6a7c26b0782086a4b9c973034d3536325860e9a97189c2d84d49856616443d985ad1042145a6a3c19b1955332e1a68ccb06a5351602783f29a8718340fe4d4180f2077a69fc07d16e934f62ed8d3b8f92204a661c07d19851d863b0828e9a73057469bccdf102934d649288e31a67229c5ae4b2d8fc22cb2698c7d70ba12b364968acc9a5f1f8440a4d2d92b21752695c89911a134a65f188e09a4f1c0c2e94d25896213da691c66716e9348603f82a1102a347e4ee8adf156d347633486670f0d346e5448ab995762ae440a4d198aa61caa68bcaf713dd345639f82689a270b046744d1192722d4a687c8e90432343634b88bc9a17190c3574d09835e091a683c1ef042133d628c859e982b30546624cd399a633d2682c1e30461340e087800e9a0316042e64cff835632aa4cec063133a207a67ec979161533d667a8b5899f71994334881e99f3086c065821499ef07bc10a4ca18d0a328267acccd19dd33ce35f8cf196c22d4a677c7790bce30ac5a94ceb9796056265ec25f1979339e36486b70c1d33965a9877918553366332893e99af1b3c36c813b0ba5335636785d499a724fc49c8ccd8cca2d7a663c0f50202003a65ec9b5061932ee1d983bb057532e612f830c995f10b4655c18703ad329e0f7824899431bf43074c9d83fa1bdc34a85d6992b0b3c07b830a991b20244494c89936a1dca610cb53164f1ddc6104b258a9a175252cca8515122bdc55d8a5915721ee4406879d0b39297655d8a5c9647238c4758689117928165748a0507212c7e0d38b1b994e0e4258bc5d10ba618fc5b34b138fde24623c9c0df01d61aec10b47918f261c943c84b0f8a62145c2618b408a6714cc58b41d996362c3c0ec8b24923324645934423964e2c8c5928b1f1626108c58b4c7b964a33ec5934c79963e33e458d4b51964a2c6c67b8b1e963b2c9467a8b1e8c8b2c743228b2696332c745928cf3163d23b64768cf096232c8c6778b1885032c3c5898b1705022c420f0cb0f03c22c4a58acb1519d62c62500ca0116392c865908b5116351dce58d877316250a4e1498caa98530a4c65c488b96322c546148b2290e723b443945578526155c44540a396422c540518b1e98432c846108b16814f2c3c0538b2298ef2c8c5888c7716312e8e5908b1917462c7a04dcb1b01362c4a414c829163d31ce58c8c73162131d66728b1a986f2c6c6638b1c985730dc5904591964230ac58941958b2206523f7cb270fde2c820edc1db161d31c665e8b148387070c6698b108487070c1218b108bf317e45884c6f962632ec58a4c5798ae2c42636cb171632333458a4c6399422c5262fcb1918f62c52289cb19164e2c4c2898b1498a72c5458c8b11193a2c4a59ecb2116262cf458a4c4f96422c545898caf163d239658a8b1911ca2c9a168cb21162a0b4458b4c4d962a2c646298b1098972c645888c711625312658c8b1118f22c4a4d2cb1b134a2c3a622cb19164a31bc5884b0d96222c7466a8b0c987f2c3c63a8b18987b2c3c6468b1292af2c5458c8b2712ae2c3a43ccb1f19122c42405cce716391ab658e86ad163d1db6405887905263362055c2930aae070c055414f8526155c0a7876c98772c7458f8cd71635303e5878b11181e2c325d2cc3d162922fe5918b19117e2e9261acb23188a2c925fccb15162e2fe45894c3196462c946318b1494772c8451d8b2297bf2c845898bdf162930be5938b17189e2c42599cb331639257e586895f1625268658689a1161d07760ee8b0e98472c6c6118b1c98372c7458d8c1b164530965908b13184a2c72616cc49162106ee58881bb164d309e5918c5f16492dde5bb8b228feb2c9c43c8b0f0fea2c425b3c55716cd2f3e5908bcf163930665908b1718762c720bdcb0f02f62c325ffc1c3189502765878b1716262c3404e8b1097e32c3460c8b1082732c3458b813916212a6658e8b0d15322c424b7c96f16212d6e5918b2516b62c521d7cb19075e2c325f1cb1d18da2c925e9c5910aae30c2099cb0d02662c42566cb21159a2c8a5bfcb7f163d2ef65f88b0e83d72c840f58b2697572c445878bab16312ede5908b15162e30b45894bb1963230fc5934baf964622fc5938c4d163d2eb661a8b189743309c5874b9b961e2f4c58c4b9197fe2c825c1c8bf17412e0645f8bad16452df65c08b2296f72c5c5c18b0c96f32c345d78b10967f2c8458b8c2f164d1c1e3838591117e2f8a3fdc7fb164d245659f8b208fd71fac59047e9964e1fa459048b391662c9a456c8ad164922be4578b24914f2c944538b2690d721ac593491392262c9a483c915164d21b64368b2690c72c9c4318b2291b3241c59341f183e22c420f9c1f31621220e4418b22910b22145914847908e2c9241fcb23107e2c9246bc8d9164922e646b8b24846f08dc588423b84762c4211cc23916210d2e1a58b1690d321a459148679646) (q (ReplayFast.packedGroup 6 0x2d4a636c35918d939ce497871a85a3252c1684b37924e2cda64ac35b192939c607a8c2c97ff19245ff4e6f899e0d42736c5d10ba61bfc2aa4e61883a132c7304d098e023422735ce69175a107426585149cd314c428b84c5187d141e28384ff1cc22eb2733c145001d39960a3800e9a0703f46814e638312183a730c1ad07e5397e0c282129cbb06b41254e5b8436085c0c281ef001d39660a0800e9caf323c2e84e558b061742729c6850c1d38d62508bb10462061c71a4e5190fe0a82727c271053d393638d86ad0dd61c62217c46f085d392e338860e9c9314ac3074e2f83d638ba723c8ab1095391612882f89c870afc5054e4186a6034c1714e3f849e0a82247ce2d1c76123c5d84e3d884e123c2418bb116821452713ce27084d38ee2988515090630fa71cc19b046538de1ef8217043611741db83989c6b078c10a4e338866145a20dcdd5161e106c5d64e31891e120c1cc4e2f8b9a1bdc3074e2d8a2e14c42148bb09c4b10747124e2b8cca1c62714c57319c606242a044278a2e14c42138bb09c4f2eb420d8e25899a1452711c7190d7a1ac4376860e9c4304bc08280f9026a387e4d08174825f05dc0b9812f1341387636c8bd69c37375461f84c3090214c270cc4c9098630fc1cc848f0a2d385e0a1800e9c2b1a9c709c70b17ca0562708c82d04a60bf439c89f115be2a7a707c469042d383616188970fc6240c67e832e9c17160c4d24e0990aa25ca703c27504e231426eac5171baa1452521caaf148536c608e8db10af9381603c815c9c0712040fe4e01991e08426dec6e91b7937f60ba8dfd02ed37fe04489510266003c07b81729bfb040c0994df19bf226840ba8df102ed37ee081800e9bf303dc09881729bef2a0432f8a6b94d6181a6fac6f10ba937ce07b8df1820604dc0074def82ea05cc07b895e9bdb313461f847f098a14c26f5c2cd062137a60c282109bb7376461f847f1bb5379e3838bbc9bcb045c2e84de396820a146364de1989a222c4a74ddf8afa225c4654ddd9bb22c444458ddb898614c26ecc5170a2a132462f4dd7899e14526eac4c91759374e6458bbd1ba319244494dcf80f2054a6e6ca6113ef28f44fb4dcb80ae0a3a6e4c2fb1b8f345c4ca4dc59b6e130c2648b11175a145a6e1c25313dd370613a829e93df27bc17e4d139a260cba6dfc71b0e321af43588dbd8dde183a6ddc71b0e321af435886eb0c1d36e66db84cd17622eb421585169b6f1454298841f175936d63408679045936ce23782bf05f5320e1278c829417282c1c84db192d6295263bc51718ee2eb25ebc0eb17ae2d2a6d7cbd71b4535060318d409b5b07cc1234dab976236a64338bad0a21369e3428691042936960c38c8a9b4703ac0ae4da19686316c22f88ba9b3f085c10a802d033136760fc82169b3718a45de49ef854227bc57b89da9b330ff414f497795ce25da3c0cae70f01365e36b84498afa181c2248a509b2b0b0c2be4d1386620b0c6894d9383be009c6454d918dca183a6c3c4c51b0d362e24a8516988b145c63b8c45091e0e626c3c4cb073135fe36c84c1024208c26a4c91b1a1f210c5d849dd8f62118c16f4999854214f651a82b395be2772149cd4913321a6c159849d0a7a0a4c5ba877716421ec416b88e711d220843c48669134a15cc10d854d1acd0a4e6a4849d13321a6c14980cd1ade361c4734293893a0c5439f8d7f1b1616441358293072a0f044758d0f124d362e39f849d0f62239c47489391b131e2410d4d7f893a0c5439f800b00662fd46b7821911ce118449c82e519871ca43c7453d893a1cf4661853d021a00dc18a4cc38e7a12745ba8b210f6223a4312884d0a820f0c0868314856735244cc82b30d36330c2f78b5f16ea1ddc5908bfb0f621eb416b87b316a616b42d3892701be044418385630a5615bc2588c9f001e23a42e88079109a1e2402a83b903ad330e6a4899905661a6c6bf8d8b1b12208449c89270b62169c25880df0f66330c2c84d8b88aa0c1c6c585ae9b13239c6b780cd1b1135fe6a489990d3617746bf8455060e16b46c5c7b301b60b926bfc73d1afe0444066853f1ade18944744d7f8b5a0c543d980db006e16446b78d5111d135264cc869b0d4e35246c58d890bba2cec2d68b211afe036c6c7c45505c93636313821a9b171c9c39e85af01b60b942308455042d35fe18a8d7f006e0b9429f84610c4e0862612c7450a7d2aee59d8b2093fb2aec4fe49999332309424e4d878cca24e2612cd870d361a9c6a485dd1849361e4cc869b1b0e1a9c6a48497061e360c01b8d898bba16c26c3c49d1331360606f82a1049a0c3a57fc5810f692666159869b061a0c44126802f01be35246be8d5111d623a449c8927112a104425884f9146228d451b8b0115be2aec57f89dd1332360440c82a1053601f459087af02b2361608b83250ba61b3c4814d838e7e09aa6c0ccc30bc535f66668b589a9f104c03d8c9e85671a6c6a78941092623ac6be830d062200bc6a882b29afb1a6c6a784931282239c47582b31ade002c0668d510629353e34d86a71a9212441888315056635f46bf82e50e4e1ecc2d780371a9d35fe00580db01ae16b42d782190bde1d14313853e9afb12446afc461042d3526353811285671a6c1598d491282124c6af88e69a930acc34d86a70922044c6a4831485670acc3538d7b8922) (ReplayFast.packedGroup 6 0x1c1279cc11702b13cde08c8f3581c20562799c5830ba53cc64f98a368f33240c3cc8904961b2c3404489511d8604cc0b94f2f8ba216045904f2d93a626a2795c46105c52c8e2628b229e5329c43374d2b8d3e34aa781c3d7034d3be644d89028f33328c3d187988bef17dc7818eff1df13c9e16188a29df317dc7818ef89ceb39d43f58b209e073c0c2fb8f2712863c12790c6bf1e4133c63608cf09e4f17dc3358f23020a3b0c75a8f249e3f1cf439d8f1e9e4b02140ba4cf3927e33ca791c17702e6024475a4f2191c23b4c2d34f1f91c2169c47586931e3b116445e47998f320bea781c1091e053446688891514753c6e18889b514753c0e2fb8f0302e53c6630487049e2f2a6c78ac58114753c4e22781ec9e23304415d4f0f881e13e2786cb3b14753c2e01a85b09e131cf42d54f07928a3c165a9877518553c0e2fb81310cce26840bb4f01858202d417d4b2592b21c0c5924eff820a3b0c0448efd9d6a05d277dc25105f93be65908177011225442b7800f0b0f161c2d54ef788d20c4418a86c70f662b442d54ef597162b5c4304ef3895e33126c7c30f1b1e0c52778c98b09f53bbe23a86ba9ddb14bc5e74eeb8b062c5a774cb530fd22c82773c25105413b9635686ed0e313b8e4ac8b529dc31bb4373860e9dbf01f469c4edd94a627a276dc49311d53b66268880306a53b5e02b805507e535160288d449dab01ec03c87729d33013474c4ed3908220fc29f4ed18a9215ca767cb410a193b363ef87db16993b2e45588e69d93176429685a69d8f1cfc15d4ec5829202342ec854d15cd3b0e08280f9001d3b060a4828306a53afe3be8ebb12363af64538bae9d7720043fd872a9d7329ac56a885e9d6f018c0bb4e878f8e094c7434eb5826e04c40074eb39a361c2a758cb4712d62d34450860691db1c4c37586f10c1e210447088eb08b223b2556c7e7151a2ab2724c6d90e152d862ed85ad0b062d8457b809b1c922c02757c5d915561732362c5d90d8a2f8c756cc230c1d1b163628ae89d57219437e8b429d531f6c4094ea782ba056c07080e7023a1862752c49106293a8e40285129b3b06cc0d8860f175a36741cc4ea1975a086c10b818703ea0e62701c21b1c06084a74fc7ff1c993a76372857f0b9d3a6e09b81310b563a66015800e9d2f05cc0bb813702623a564a8800e9d27187c29f4e9182e605dc098895e9d1f048440a8cdf02b53a362b987571d171cf43c54c258dd6171c6124e898f8620b4743c80f142e2ada742c7ab0ee53a0e3d58b5c9d031ffc38c4e7f849a00cc1508d5b87ea3192557cd5b155e39242e685490d5a16b42d380c90062003a724caaf0b8a2cd42b94aaf80b201545574d5b8dd6172437286ad0c1e310e29585a6955f17342bf85810ae61cf4295872b155e183a067cae70a9a152c2a486ad1886033c2bf85810b46003c307872b005a1cec3154c438d5a174c612c5a70dca39225d7c77d0ee21caa12bca6b14d22d3412b861896331ab430785390b612c0657b85d50ba615342a48583001e1ab429785b095ef1bac37286ad0c1e2ba629585b095cf174456fc5a30ae5044607f8111001d2b4601b8c24958b0aec561c73f04d92abe3ac864a955716043b94aa98a5615ca553c1370a9a1744552c58116b915962d585650ba1222e28a888b0a612a8e0ae8aa193362af440b4a9f89162e9254ec583153716b42e985d10c7e300254ac491062a30fc614818518e122fe1c988be952724bc5d74a91926e2c62540c35f1ab528be24e8e7e944b28bc512498d945e26324e6ca2f139927ae51789ea935b28bc4d64a6b950229aa529ca8114a5292e5408a4a948b2a045224991950226424c2ca81130926ae54089aa93932abc4e44983955e260a4f3caaf13cd274e55789d2951b2b4454a4a1195a228421c8cad1072129b65688c4294cf2b4456249d195a2274250acae91429283e5748a0e800f2ba40034a4195d22b0a51ecae91481284e5738a1287bb28f41ee43b1947a0ec252fca8d14bd299656f8a64942f2b7c50b498795be261a011cadf00451e9e57b87a68e732bdc39c445195ee11424b8caf712e1289e5808a2692f72c044bd40c79602031a025cb0100951e9e55587a68eab2aa43aa4a65954e1d52513caa30ea9286e55287548e732a7439c4a1995421ce250bca9f0e711c8e54d8722942b2a4c3914a1395221c8a303ca6d0c0d28465338606941f29943034451944e11421eeca1b07b9281e50c83dc930f285c1ee497b942a0f721d8ca13076125c650783b092b728441d84391940e0e42063c987018d012e4bd804a804725c4011400792b6001a6fec17b01ee26846fe42278982089a71ace3509a536161908d849c231f447084c378bb230da26ec92509b9108e4978422975f18345d74d3d9a7a179a607c201181d386670c8e3a9b6302fc6d84dff9bfe37f26f1c3571bc5365e33c8d96988b24f46224b198bda2c625bcc6d916f132f61ab8cbc9ab70e5c6ad4e7f9296358a5bdc4b116f5326e0908c9a9cfb24dc58e4e7b8bb6393273cc5e11b75123e495848e9c7b24ac71e441b86be106a587c35f161d37be1b68dee9bb70d646ed4ddd86b237726ecc3591bb137163ff8dc49b7320146dc4b558bc62d52289c36b0a2539de49d891e96a324dc5a8428189b60a02629c36b18a52a660848a98985f052c6174e758bde))) (q (ReplayFast.packedGroup 6 0x1a6c4638b3b01be285c5e8890110ae215457ccb8b1eb5285e4c9815885d72c842c08777185617bc47885d10b9a383c260846f08ee1b3c7e48b7516be3f3450b80e101ce0bac3348b850982311c5f08bd104660ca44b082711aad285e3f284c116ea2c843ca8b5f1d92018c03880671faa193c2b985191fb220b43e882531432285c4fb8af905f23f2c4654fd992ca2d347e98a09168e2c2c13882c112f20ca27ebc9651fa606945044fd58cb62dd2764c7e502a626544c989971a2e2f44159864f0cb63f4c3e882531d920be27e9c9651962282442b89009f9b23045c24e0f828e3d9c11e8d030d8e383a67ecd1319fa3292460cbe11f990bb637c8b210b021ddc61585ef0bee2dd473a892111e2173436785d11f921e545af88c10fca23d406f80e101ce16ac59d852b0d3630047b3862d0982196c176870a9f9f0a8414f8e9984a633a2176ca85151e2f044bc8fc319d232c419482ed11a123d63f28b210b021ddc61585ef11e217347e48b750f2a2d7c47a869b0d4a1a7c2d385191c2225946e7c64f14d123d63f28dcf1f86259432d8e99096e12f447a8a091062233a74ccdcf1f862d344b286cf1d32054c031807100ce2aa45a38f670c9e32c453488cf03ca21ec6bf89011f8f08945844e9993262f44327865b19623f4c4804dcf95fa27141ae815300c601c4033864f0cb615cc55485191ece38446bf89fd92ca2d3453481e5168d230636785811182037c07385ab167614ac34d8f6709823f3c7e189fc91831604460869b0d4a2cec2d38d030a32051c70884c1194a2c2c4bc835d1a2635e60388152918316046bc84a1098212dc25e81471182340c6e78e9891e33f1c59048c1932a264c4cb8bc117a22474327865b19ba3f5447888991182181c440840b17153f5647e8fd390f6233a7e8c65b14d13b2618d829c9af33f3c7e18ec902a601c44fecd1313fa2c1c6bc4ec993263b245e8889912053f3e57e8af312f23f365e8832f12063f2e15e88950f693f2659085810eee30ac2f781170ba23f1e2a685631a062f3a7e2c251049e258a609cc1316113f0e41687d111a93eee08b81211ece17527cac33113fa2702764c9951326345c5e8865b0f313a16385864f1eb535e632d8ca4983306ac14848218dfe31d240dce851d911be637c86650bba2b323c1c81b15991d1625184f68df319943a28fbb0e8a30647ca85f70e8a1e0c332882116b228ec40c807d136a35e42348e6d0b022bfc0a584590ba61be410e4d798f061d143328a3b136a35e27e0c5f917f13efe7da847308da282c7dec3f71f4b12b427c4fa19f42086a7cac6650e8a1e0c4a28ddc9def0c4428782cd16211d162fb8783052619942ee8fa509623e8c03e8745147616046c784f702263bda6c7ca3714722f2c5f9815b0e16045c36785d28e8b17dc7d1807d0bba1e0c3eb8c2b0fd6199c7ca84690226363c18a831118021d1415e85ab19a2160c2e385cb035e3d2c1724f958fd619947d284b10bee1e0c14984f7196a28dc51c80df17962fcc0ad870b022e04843678d8f180206bc12281ef03e2082417283109b1f1fac61585dd0b6216b43a285831b1d1e0e3328f950f063eee49c8c189f73210c44184d70ff93e9e6818e5a9e7b13ec27b840307ee3c5e2538a0a9b971da451d892d0fee316c64388670f6235846e583508f073e9c23a85f71f2a3e8c03e86650bba1fe45668a3b0f0639b625984f7196a28dc06f8bcb1e7a056a3c1ca3b0b021da43fc85dd0bee052c7368f170ba2037c02f878319693ede5e0898b1a56181c7dac4f709f612b4253840317153ece129829c9f63239c7d7c8a714750c8e191829e9f5b269c0d34e4392e629ac72189609f5728ec40d88a71686220c4704f958bee3e8c03e8f951f4d3ea63268f5a9f4f19947d2c5dd1e0d3e8e3328b589f4325bc6004f9f8cb2181a7cbc4a71f2d3e760c382109f3730f40078f99830a31927cbc40514153e562fb86650bba2b3478284b1127211d46928cb5146e28e407080e717962fcc0ad811f12d6186432686591eb629a47c9c6d10e152f7e2fc8bde9f23097c5db830e9f1f26ac0d34d57800e2d1c4d38a0b034e226c42a89009aa7354c6ab800e9f1b0fec25484f89f17136426f83989f13097c15d4b87970e03ca796c27d1e5a069a7c3c2a10566265a7c2c3fb1f0712ac27c4f8189f613dc20383fb1eff12945044f7d8a1a08440f88c3e9ef708cc6a383989ef3045c0aa4f7780fa10444ba4f75858625927b9c73f06293dc6250850c99871c9c6614e999d3206bc0d6823718022eb410b4e998282051c00781851ee23a6429c81d71ece31cc61f4f718b5616c42e4824718e608247b24f6f835e1bfc1254f6d8a76003a7b5c249049607bc7b4c1ab001d3d9e37c86ff0c1d3d9661f850c9eb306ac65f4e699c7639a42658e30962b034c06a8f5916293d8e28c85aa9ec3226c44b8c509ebf345c17e4f5d83de30f27adc6a50d3e181a7acc5ab0b5a187c5684f578356077a7aac7bf0f4d0bbe4f1898b05420bbc27d4f5385a216427a8c1ff04893d3e141814506a53d360f883989e97092c7a4c45d04893d1e0708b469e8b0fd427d4e938b563a4c2d64ef788d23bdc18887b30b59372608d80e1058237240ac4f4389ee13ec1e584a3080e282a7a0c007139d3cfe0c383989e7b045c2c08b3b0ba6174431f8f3b8d0a) (q (ReplayFast.packedGroup 6 0xd8c77180df08ea39b43fb882514762dd403e8e3902ba12844cb8a4f029219142c086c71fe7169c2e885191fe3150c2b04af98c9a2be2736c1dd11ea0d9c4a584751fd603f4681836301be20744128a3b16ea01f471c8fdd12ea39b425083f51fdf06ac0a28fed997e07fc0ed4b4f969e0d527f5c8f50cca3bb27f4c1ff03ad23d60ee88f502260dfc7d188f503ba3c540894f61912a239a78fc8a911cd17be2f78f1f03b93c561bf8b5e9c9f239c47588ab1152210c42083990c1e219c3808c5a91eb23d433388f50cd22dd2679c3ff1c9d23d647a8cf30bba23d477186650d76043c24a88eb1da63c52679c5dd1dc63d546798b210eee2dd42c08b851cae3d842e88aa90192053402a86bb092a23ac0ef83b910993d8637f8f6717c6310a7aac81d03b933ce2ee8b210b022e142e648f599e6199c47a4f159e2a169a790ce350a2133ce0ee88f50bba207479086650eea28ec21b85811eaa002400681db031208346794f55962e03240a64f2183ba20742ee8665147610dc2c08d030356051c2e8805303bd36b6380860e91eb23d45ba4a178df607cc6d6805504911f4641687d1199123d63348d030a9a00ec79085ef01be0774046881d0ae638bc0d2c5ef164216042b9851903ba20742e686cf02420de41b984c1142e23d417586a50d3e06940ac4a179642230450b4e578ad2395a7a0cce317420702797c6fb1b593c8668185ef03ba051c2a68f1f903a3cba056c475015a1e12775c5f9197d3b8e41181dc9c7301f465a470d8e1a282a708cca51c1b1f945a64e0994d62bbc4514d018356338a664c2530e71312603986189187199c67147bf85861efc17d47a78fc61e9a3cccfc5053906962608e0d132a264c68b8c4717a208cc0d288c71202215c70441a5898238443cc8ca30fca240465888c3034a332260ac7e512cd2c6612982fc8e1b0b045a345f78d7e23aa0eec1dd0bee39ea37cc07d182917de2fb81dd128619ac38645f78bee31240ee85f31632003436085ad0afe1c54375860f03121be258cc5f703ba17cc36085ad0afe160c00787150dd62c62557c97704ee1e02386c5f70e1a2aba679c53f0b4d330e09087788bef17dc0894c4b85063d4a55dc1f304252abe0ee85f315750b1e00382c714091c360ee870d0d5a17cc40c8aae989307742f986c110f12abe2a48d0116411e3e6258bad189117de0ee85f7126617cc77145f78bee1e3c0ee85f319c91de660f81588bef3d040ee893f08ea250c3c785f7155e17cc40c85910ef216047f48cc300c601ec6798e390292050c00786c11e3e16b271ccb170ba2174c31f805d0dca398c6714cf3896234945188c470f561b042d685a7006214fc31388790e2a338c3678e3899e3191c6714cc3998633c408b814b02a612cc60f4cf1962e17442e980530c7e017438686e50b4e183c313866b19c5330e6928a371796054c3d5c11702421bcc2e947a785861efc44b87a68f1f2abc0ee85f3198624fc35f8cf316a61d5c3c787aa9987330c67881dd0be63c12678ccc3155e17dc7a0807d082211d4678897499872abc0ee89430bee3d0403e841108ea1e1451a82b3053e09bc51b8bcb14622f445f08a330be620647908cc30d823bac08b815301be16b42e487149dd735c40068eea9e430a84129824f053e09d41388f611e411be610d86f904253c86150825304a212c479081531a2603843f18fce9e430a84128829f02360c641928d851f9e15d47aa47ab8d7e17cc51d87a90f563c8478fc0310b4d1e3e3c78cc31e3d3f9644b88d09e83077443b85f31c9939d604689a51bcb340c6164b019e8209f2557cfe503ba39d449f8475128617dc2f98b5f164220643c28581146e2f2c7f480cf00c615a46f28152819f2abc0678b009fd3037c7f3c6c1167536463758d909fcb077443b8e7499e307742f980df19e13f2e61d86ef0d5a1c6a774c26f053536066c089748df3115c0fe41dd8df207747764d278296349a0eec5f703ba1be42f78ee9126a249c5668819164217bc2c08fe31c5e3f2c5af84750f0a28dc5e58fe49c5f2c842c085ef0a56158c7174fe5964217bc5e780df02a6018c47885729fc7045c0908d2694fb1b8c5088a7c85bb003416e80c9056a0d447f0c3e7051d3f7e34d8eef11bf237c385405786a2015c1a640a5801600340524e178a5e052470b4ef1881e3bc27eec40f00f225d2439c87303bd3f6e2468429030e0f1a7ecc19b03bd3f3644c88fc83bb077437c8eed964216043fc85ef11e217440a481431a063bb400742ed8d9e1b640a585d283bb1be459081dd05da17bc08986bb1675114644d845083bb1be459085810bde0bb473a88191f96158c2e6856f0a5e2dd44908b5f0eee044c7528b3b04d60f046148c010cd207727e5c5810bde2f3c764c1110a9a174464785729c1f102c14b8a0905ea30ae160861896370b0419649fd89822412176c6f916ea2c843bb8b5f0bee17bc73a8c2b0b020bb44a084b117f633145188e0f170a17442e686cf11821f9436784b1198a28dc5e58a35056628c46238a331a2e1e5432786690cb61aec59d80df1a06054c01d814700e2326c11989fd04a60a6c18d827105ea069c238846b16352e162a48b849c1f045c09085d110422e162b18be30b4d0bb637c8b210b021ddc61585ef16ea17dc7e488f10ba2173436782ed08ee11bc70784c105d6) (ReplayFast.packedGroup 6 0x277c50345c188ee320c4f9895a8a432c843ca8b5f034a03ac3ea85c10c9e196c29087e5169a259452285270b3e298452b89f717a2320c50484bd1fa514863ea8cfd097a25c444c8af311fa2c0c68b8b571906167c2908a0a95e71f54429887b12ca232c5048afd143727dc641497199462e645358cdb133e2d34505817f04ea286c23b824f12e1289e0758157132a265c5ab82b30b3e148481d45c181d61b4436a865b02b2328c5358993169a09d43f28a26864b2c843ca8b5f104606944a087d510321a6c08b811b023e3df47ff86cf1ece184430f862317562eb410882410a1a32fc1fa8c3f033606ac0e9843f0ae617048228325105a094c4658afd15e6278c5e88d8505350c9608f811b01d61f54192807112d61c2c39187e51ca14116590889511321ed4066864f001e29a400886188483140c1208c8a9fff09242ea85031b0e15a472cc18718c92c1667990008a43291429343258faa2c143f28325063e2d345a382510a420be420589f105660a62582c7d50c9e2c1425e8fc51cb211dc2904b05994a2c0c5828d17130e320c7e285209ca32a0c8228bd11f8a215c47e45218faa1484192831f05f227c4159829c8a431f54327852106420c7417c89f113ee0acc7ff82988a431f543278ca50a422c0c58588991782278c72888caa08b2a145418d1717a20be418e8ca4a08736cc50443dd84e20f72820cd67042140965d6850c930f0ffc1388857130d3df61038209040607c47be8c3f0472322a290c52107fe09c442b8f17940e277c67945218faa39642378a0b1f8a2d1c53585210b3e29844fb89e305f20c6414e4e5999ba2bf44fb82fd1b663f12717c40f05412f3e2a48b348c8b015400745f3968e12b478b42ed8cd6069a0d2c1a50be507760a38e58834b409417686c718024094717877514760774412881d104606943228581179e3aac0f5853f1166191c333802b006a029c0eb503f82de40f60c28eb4a0770a7c150827504a62d3281cc8630e5540de26c80a6a06b11c45045033892a3d245d8903191ce3d564558f54a0331c0480c9022a05f09c4195433d8dee15fc62d833d0ba540b67c58c5aa057029c6454e9588b23a52814c1f11621409e070896aa04b1994717502395fe05ba810c1af0489407e32c8a6aa03b06ac123501b90ca2df280cc1af1f753f5e04f816e9f931aec4734f9d934a338a0ddc1af0376091c1d08f9d1f153c360f08f8b048d3bb66438641123538be0d289590c8a38bc5e78b209dc73ef45044d1987ee100c5ce84a7141106960d28ee30d7634620d2cfc9034a0bb22eec1f1014d0bb62ee86451e1906960d287f90bba07744a5836706c60da47768fc908ea19141764fc98cca3bb60d28eec9f77057c66b81329edb11ac5054f55987e14427a4c187091a086a78ec1f108cd3a560f882169b1f315c1cc4d198bba19142d885ad167615fc68c87410c4a363c4268a3a9b1f34641ca83bf117a239a68cc8e11e3a23aa0d2c1a50bba191478681a50bba191459d88f18cca2c82461c069023e056a460c6ff0276029c0d78f491edd069647881a5118207741be83751dde17743228f55147616044614aff835e268454dc1ef048923c60d28665118317743228f5516422f3c2c0852f1d6a2a6a2f7c0891d29069635d81a516ea17743228f5514761dd45e785810c3e14fc004800b0056300458b814d1ece1734323866719ad079e74185aa834b199434d85dd0c8a07740d284b116be0dfc6628a3314622f046238be117a23d545908777179e16042b1861f0a5e3eec2e686cf0d0a3d9c64d82330c9e19a432d85ef057a0ca44b0827112e6069c44c81e7134e2404502887b08e6233a2f7caff043a0e5424282eb84d60c4a0d2c69b0bba19147aa8b2111e2300435a8bcf0b02173429786ff0bde003c01d8669098217740ee837311e22c842c085cd0d9e19145e7856f0f2a0bac0d280e101ce1c2c5a38a8515062f045e88fc30cb638422f7c5dd03ba0dcc47885ef164216042e686cf05d63f240698aff112a087421f870b09821e545428a8f15062f044e28bd111823f0c46782330fca196c4188fd68aa3039c4b345379eda183c29c85371a32003a176c07d0d360bb434385830cce300436385510e162f6c5478117131613dc25084b31edd154636786d919aa052c30785510c8e3dbc122800f08ba029c6c942ed8d3616ac1768d8f0c3e2f6c27b811709663d9c2e94e178b56385c54d50178292003a80acb971a49404e0cd8ce299af061467148c38962335c2d58a9b022e057c09d8eb5195200d45188c470466066c4614a9d82622a72808c6d10c0d403e0d582131916086c806c457014d402e36c812117b540261d0821099ab1b640a58cd4a00f050c72a4f6d8a9e15447b6872aa00b04cc0d5824488a312dc15f846f08a1400e44d889914193be625b8ef89fff0ffc585865b10fa3ffc25b8904a0030a8414f82731f893ffe205887d171623f444c86069ffb21043074ffb908223aa7fcc86518b530ee38d8c3b0dda1ab27fbc85310ae09fa322c6450be717cc7718e4c9dcb3b947394ff580e62d1a7f9c24f08160a827f5c11f1cdb046c30c46458c8a0422359c6b31152238247ac8a71f722382322c6450d763fac68181dd11ea0d8c06f8b7500fa05744cb8a4f103a209451d81490b023fca322cfeb1a06077447a83671296))))) (q (q (q (ReplayFast.packedGroup 6 0x11145058b8b13562d1c57880b50176079406182330b3a069c31e890512021e5c46288a2a0cf2344832c9f315f5418e0ef8c6520c306cc0da905aa0bf26ac53581a70da608ba82ec6d912b1416e0c3818520b30e64007843f0162258a82bc7a50afa3b7416550558db2193c385869d0c0d41364938eca87c733dc0ed420581be11a45b88489040a082c24a849d209a0f8c5d08c8b03b6018c647819b07d206b41f683f1019a03f40ae8bc713262f2c4cd8c47146e2af482a892712b20d5462d8121095e1b3c11950558f9a32a440987d706a941463788716a09f0d744c5815d02b23e0403480731983046430c4bc7896632d21f1c0df07ea0f841f1842107be330408b8bc702b1330606f8cbf209e33042788a3717962d2a827d04f20a20334007802519c5414e49387fca0a30d541a583890ff1413e004800d022a06941c4834b06a61eb4171504d96e2082c07a8cc7134206c4671504b98122ca2824c6f70b7a1bf4600860f0a7216a27f6c30f0b7726d45d74197892a065a21ec14b04910cce3578716848720ac4404197832e133c49b8511048616ec1af86c31fda0ccc1f1843d077223aa7f7c6f304950cce0cb84cf0de60cca7f6c4cf187e3c760f88fec832f090c33484cf032e144461f81f11e3a3fb610a8e6183a2398278ec1f10d921adc30781af1cc3052c65f433ba08a1c8a142c06303bd065e2dd850b050a0d941218669099e065c36486b70c1e06bc19d820319150cee0d78cbf028a04fc6c9800e832f133c19d8e61032e08540168189022a04fc7b38248832f07c40f781f303fe0454012802f03ae06bc0d6860f032e0e62730c33b099e03f47f78d028f2706ac7f6433b899e085c0f881f31cb6086c7a48145035606241cc824b0c1e0a1c3208e608667052c12542438b76133c49e879306760ccc7ff85111622107c2328242866716ec3c98333099e24f478e50458f8e205a78ec5111e3a2c427e9c6f304913e1e37987168f273e1c267893d1ffe16ec1b2835f050a3f4c8228b11111e118c23290490f2638144cd8abd0cce20443e685f6a0931f5c0a58354a08f1f643dd8810a08b133c81dc93d0a213ffe21b85109fa7133c49e88e3111e14427c3c93d099e2d742888b11111e22bc4714f7d8c8219241254f598df636b2795c83f11c539b62a6800e832f21240cb83c68acf174c2b385d69ca31dfc2994de380ca01bc5a345bb899e39442868531127a378c0a58e6d0b76092c1f18669187e06ac230834b0ec239ba767c9af132d16ee736814b1bc6133c298893d0a1a39442678669187e1074230834b1cde1d84332805100be16ec7464e6d899e14c449e8e511cda19a47b24e6d899e052c1248cbf0a1a0f8c6f18531127a0e5421e81d11c3b3d9c36482149bc7133c298893d1ca21434334843298df035c795428582960d646378e6f0fae133c142834b102a2afc4f1826f092614341fa829b049a0c326c7c2b3049a0a62637c2cd06b2133c2498e1d0a1a14c461f8669126d0a160a583590926133c14282cd1d9d0a1663783590926133c1a58e6f18220a14141800f1aca1cac3d48cbd1b1d3596131830c98df0d642498261061a133c1308e6d004a35946088de3005a124c16689b5068a0e64395884718dd35961ac8d65069539b61ac84930629378e142835905761d5c6f14e6780f2056a728c9370a613876588893d0a1d31be7e08b4118dd36162598cc48307198c0c14c93833e06746494cfd8d0e163a5d5c66504812c7e36c81211afe08cc2228b1e95e7230c0758da308d605640398e6d14112a566b38a27828e3d6246ec491048e40740e8904090e71b4436a8a6a848319a4439892111ba090454a894b144d2a6e0388962952b069434d87f916be1ddc35b86c90c1e152466a870b1b5e2a3c031898b0ae633142a084b3035e335a439c66910e5295e7028b5e90e709041b388730922358c4d2881916be2c843bb89b506220c346b3810d041a30a40eb805b00aa0ad2513cd63134a2d7c5908777136a0c441868d67021a08340a48c2903ae016c16848739282090443949df827e399a4adc117049121ce0d280eb0faa1c1c1b3869b0ff22d7c590879510e61b643858daf1c2a2a14038811716ae16742ba8db10ba619c438248738296133c73782db064a3d92120c24112421a6c258866912b628e45f9870b0d9e1b6435b86c90c1e15240d7864b12e22694439497182822a6a4adccc516bd141e10880c903b50c965d6820f175509060d289410d3619a412086d902423874260870b06e6124454789c516be1ddc11881e31c2a037c6428211030a061c135424184820dcc5af876b0eee3df41468a95083a359c145854d028e02340d58060851b12442868d87030e084407d81da848306944a088190d3603ac4118b5f064a0a347b386110c3e188c5d58241175a14341fa8c3f087e1484283882d04a6193c4ad827110ae0a6c44089df15c1256e07587d512e1148603882511f0e055a283cb210f2a2d7c0d287d5144e018c2b985430a410a360d289410e0e1dac2768b5f104603ac3ea869b1efa3ffc0a38141051a269400785070022061466b821118ca066c01883f5187e15cc21f85430a4220b4129864f0cb6256c4b8c9711132232c57e89f713c6320c17c82a114160b04503c067168d25c65cc8a6b133e282c0bf85c092b709c442b84bd0536) (q (ReplayFast.packedGroup 6 0x19944a2455b8bd637c2196c7d5214d049e09d817481e3058c2fa868d052a0a5c03e806d00ee03c484a855b06e241dc55a8abf1566345c5e0897917a2049c49588050f960ffc20590a70bbd049e3f081271516102c386832b065a12dc5048619016642cc2ef4a8b8fc2049c49e90b10f962a2c17b832b065a0e7422080b312c52a2e38682c1214a1e043538a8a8ab742540b1807d0d1a0a5403190b502da045c85b90990ab62014260813aa16f1a342fa8163212a1f843328804a16b01f408380df212a03c40b185f50d1a0a5414b807d00da01dc83b8ab5157e2acc68b897917a2199485850b38f9a0be2858c93d100a1f2c3f0812705f20bf41ce870ca15f04f40b6509587ea018c03f807d0d1a0a5c0789095215d427684e8134a15f0d94083816d1f3204d284ac36500c60fd42ef87cd027a205c0b68ab501be345c17e84690a1a13242618eb79cb20e62707c55f0b3d03c603e868d00c603c41b2813d02e903c603f807d0d1a42440b1807f00fa1a3414b806d00ee018c1fa80f1125620143e583ff0816205c55a8d17214e4252078c1630bea01f4346829500da01dc03187e1102a2ad455f8ab31a2e25e45e8812701e224f4205870d06560cb425b8117072205bc51580df08f6383a078c07700da01f414a85f502c61f8440a8abf12f22acc5e88127156a2f0468b82970f96253475b839d214a0bdc17e86a701e13ade346829700fe105c75b8a1f08de2812093c3cb07a2049a856c64d14d142a63e38b4ca13b062c632453b9d76172c29d85aaa12f2f8c475455b8cca17d20b1c07d07ea058c03f80630ab642560848dd48ab701f434683f5212a0dc41b290970bea0a5414b806d00ee1f3484e8511215a1a9c40b8ab5156e345c5ab8bc1214a429c1e483d12152037c17c859f05820b0c28e855b168e2d347668a6499ff33fc66350ad8d1a0fd403f807d212e058c84a837106ca427428884a10f9a17d414b806d00ee018c85681d7195606145d88d871d6a1f8436c816f102e037c55a8ab31a2e2f4417e82f9120a0e741e8870ca15b0fa46ea8cc703663194673818721570e6484fc45f11cd37560b7848b9f323ad20b1c07d0d1a0fd40b183651ba9058e1fa807d0d1a01fc84f848b212e018c2ef87cd213a144428b83e902d2058c8548e590732117422d8817042e084455a869b19ce06145ab81b30abe003c2cb857501b942a625087cd0bea01fc03e868d052a0a5c036807707ea1a9c40b8ab5157e2acc68b8bc112f22f4485290a707a2379c3f081279902241419580bd0db2049a6f3c4d31762061c6f38f48a14f1c3417b82f908de03944b150a587460e7446a509d8f9a17d4346829700da01dc5d683c9102e2ad468b8bc1213903c616080f0a147125435d8511042e3d241f4845d073142862888f491761427e03f806307ea077a093c007131e049a83bd077102d2f0e5e18816a13b11a43e682f70e1a12541d1909b8d4e235284cc33102fb05f440a509780fa1a341fa837d212b01fc28b806303be422c849c3bd18c917d603f806307ea17d40ef509186e237c2847c3651c313ade03e806d00ee0bf417b80df0e1a0d9475b448b86e2145c245908b8a2e1454229906187d20e622fac07f00c60fd463281850be9394e3ac88088beb01fc03e868d00c60fd463290610bea102c3ff85e90e361c6431186431ca5418603e868d07fe1ffc82dc5e91b7517d603f806307ea31940c385f49447145c28884eb06c917d603f807d0d1a018c1fa8c6500da01dc0c490610c1e1ac483786e70bea125449b82170e3605a46c546e78dce21c438b45f580fe018c03b806d00fa0a5c34683f518ca0624830860f20de1ac4845905b0362331c00785f5042e02c43e48469168e205c5118a0b156a105c44d8bc1211b21fc466505b975a416c1cc821700b6015421f80df0212041c50587c9168e205c55a8d1705f20af4160836509860d2a845c07d0bfe0df443b8eb7041a1c6a844c5e90e35421606f816ea0b306b40d59058a10706bc3074f319e620bf283ac5e90e310cce49d8332a0e3297c55e4d0b92761c6c68587189dcb24bc772468d80fe01f41fa907100c610440ef8c65030e061403b806d07ee100c8318ecb0c1e41bc358908521060a5c83a868ca0df07dc0fc906ea0eb066c06f8109198e041c83a81b10f9a2ad455f83991a2e271421f82fd05f2282c277906d168e02f411550858bfe250c38d468d8bea1ac410b8671210917d635885f50e2a1a342d65085a10a1f343e4906aa10b11a440b8ab51a2e2d5c5e0908520d60e841f881b1001e02c45a3896b0f022b245058a55131203bc843892f1136234446686a910761c7c28e857d0b35421e449873b109d42163e6846905fa0bdc07282bd0e1a2d1c09a8a0b087e0e6424f83f107d20fb449d835511261cec3ab878ca10706b40d5905aa103193480f507f86b604e26fdc0f71bf541f65fb870aa0f708440d683a0a0f3331c08090048e1b0afc386507187ea018c03f807700da0fdc20190631d96183c3389070a0ef1f342ef50718c9a41c283ac1091652041a839cc010f921ada765c18918c9309e4928c2716e23b2a838c65903be31943038187030a25ac5c580b1087e41be00781b1073141b622580c112c541ae083849d042d41a630c865914d1231625986d90e162a145478a8316ae27144c58bd109ee) (ReplayFast.packedGroup 6 0x5ba50fc6590c9a400c5ce8b8f14822b3a502c1070621156e167858e80b3208c02c4557813e15342a48f41198e40fa094ceb502dd01662ad855700b102ee05d81288ab7069449c892d0d4e1b645cb892d034612cc49c855709f213dc207847506ea156a462cd631341155e0d181a50aae24e449686a709661b643858a8f06ba27144c5842709f213dc1fb8403081e11b45048cc118d62f6c03388c48aaf06940d184110aae249c25986d909f228c451b8a39188e2f2c5f984270e161a8c34e864f14d2181c660823302b2056c01f80e312d5155e0d18411034a155c36986d7140a08a427c8a371796109c6608fd0940b06940d1865b14d6181c5028a37179605640ad80e300ce109c4b54a05998a1e1425584a512e711cc5054557834a1a9c0d1870b151e0d744c58cc50f0a12ac2528473141628242138cc117b60564033852181c62d1a213c07101d205720d1c1a5217a068c09083670ff2109c29084a109a213246b986d9175a155c2f18b211e0e2d4c4a085031756333c54789c50cd21ca40c38f49042a0b740f189a51a8e08ba2abca8b217a068c090836712e5148621390bd034604843fc8367022e06941a983510a42250424a8b530a1e178c3ae83e10aae0a3c47588e3001a017c35b8ce708c61ec46ac858f0dfa175a290d0bd034604841b387f9022e0d440d285210faa26d45908a8b12e7199c70d4521a17a068c09087f906ce045c1a88973136a148447889448a4342f40d181210a4125ce85e81a302420d9c3fc89731c362d4c33385e292e742f40d280eb034604841b387f9022e0d4415e8935128a1b6466786650cd22a1468b82fb164211a416d8f64884f109c6668944884f068c85e812106ce431470d41a39afa058c21381a30a411a0651d90d920a514861b38b911c35068e85e81a5128224d436c81a2884f058c1b390bd034a018c03c8e1b128224d435386d90e162a3c4e28e1501be03ac2488311059a30fc28684a109923dea0d1c6a717b5058e0b1866702c642f40d281a301d60dcc2f186691e0d087e03c868c82c742f40d281a301d6124406f83730622058c11089450cca087a110c5310a2e0f7c868421f82c61b6485e90df09220dcc2f18b551e0e2eac10b870b03c62a3c4e28d7e8347087c0d18cd10cba069449a90bd02c62d2c4ca8b570d46185432d859f0faa088210fc64d21a9068e66890bd043e2e440b18b4b1326311c5f081a30a0e109c15f84b512c208c411586d312e5141e49a83791c4d109e0d185070cca42f45c88cd102c62d2c5e58a89132e0acc4c98be1188e265468b821f0a421284213452182c624d40d285210e161a6c35390b3206114860d286cf0da6181c5c58b21190631ea213c23104561b4c7218973007e3fca0d1d0bd172233440b18b4b13262f84623821f079212ec5d682310456109c36981a3079e0f5c53483290a4230aa283c1a5217a2e4466881631696265c1598993188e26545ab8d17043e24d41108b590d4e1f546418db30b3a2dd403e8507097609c411583cf053d141e5c58a050c0e287c2bc84172001087e668821f172224d485e81a51b72058c86389951a2e2d5c11086a70faa36cc2ce80c30d022f52110c437092a43642888d0f1125087e10f81e319a224d485e81a50cd219940b18b4b132a264c5e58d1716ae311c54485071c5a088461f850117ae22ac8268ce712b23bb25ebc1a50d4e1f542ce870b01862c843ca8d968a0f11a485984950f7e1f542ce8f011b2e1c2a110c9350a2212842668bb10466061c3678507177a178c2a48d2c843f334485e81a50442087c70990db0cd22f5c0b150dd8a22061c5d850db99a243740cd89351722322c0c38bb10a2212545d6886721294366433886519ce309a709c935034a1a6c353869d2166056430390e3132626b45f0832907ae011c0d386691f61334685e86d9098243646be8159132a264c5e58d17188e2a246bf82330336436c70986690c9e1c2c1428cd09c27436c36c90bd098206946be81591326311c119819b1afe265468b90d9128a3504709869b0d4e42cc66888e711d618b4420860f115a28ea871c0c108962f52668d0bd034a1a745348607137a437c668844b018207b2668ccd10fc61f944b290e184a61f4c17c50df86e60a4a86dc4c121b242f40ac8993188e35fc86d90dd9a4610da86dc6d9217a06940ac8993188e08cc5e58a8917a219a4327841d187e1c2c82a8e15175a10fc34d869d137a250447381ed112a0014480885712e543660d286a31c271b6470990bca1af19645ba4cc1823a3302794ca0f1e5143563278b7484d31dd413483c6a1a71f945b250d188b613aa861d0c31641433e62f82cf061943360348154a0af031482b50cb8a8e14742b050c98da61c2a863cb4b06cd43163348b58884f0de449a8426a18726d41a850c182ee42fe0ba864598ca077c064802d0c8942f62fa837d00b142ee0ba81730112331a85cce97198e022409b8174a16f1f8c65250b582e603d470f40598cd2199404f85fd02ee01640ba50b38d4e1252858c69b092a23aa02cc6650bfa027c0d28cc70202016402a87771c51429e3f289fc8f9f1f3c3de8722a12b322c0c490869ba310dc28b8c8b18ca013c84583e903820efc6e85077886e14522fac37d0be91a36090815a8beb17ac783416386e624d44ab40f18d1a17d40b180f11517))) (q (ReplayFast.packedGroup 6 0x451e2348f44a28b1c9c394878ca287101427d514197ce204a4bfc78112fe020a89fc77306ae26d4187825f054e44f626b834ca27717b40674af78bda2bda89cc4a50956282289bc5610ca6151a76bc35721f233441cc8c1108420aea436c4d710062fe41ab8057136a0b34395839910da108476b5135902a205c3e18ecca2670c0c1a6875705cd1006200840d141544c657d912f9812204a896c851112544ae197833105922794546827b14d944a636e81a1224f24147e38232a24b019430c51238c5a3372890c8671766316c3d48b7c9abb09bc15d40378d7e24dc2498d5d006d447e29785a8987717b461d511d8bda069474680cea237195c5344ff78566247414f8ff71101446639191178fba205288ac52f013215ca889c25d139a1c8a57bcaf70e2944463ff8e7aa21f0994007510d942633a44e390f0a2171edc4b34cdb8ffe3772540ccdb110100de54080368a7f0d6477b40378a7e00da7cacf95045544263bf8ebaa20f2a840ad510580d23a3a881c45b062144061ac843304be35cc28650ff86d60c4287ec32906621e7c16450fb86b20c4239ac73504b93b6e0d287e110e239ea54fc36b153d14fe35f89371db6239c231839907862124423831506b235bc00580db0b5a16bc29f85ec9abb3b6c47380371ade002c06d85ad0b5e17b43a08d5c806f24dc35f8edb06220c4c01b836a95030d6435f8937062a3b6c54080379aa200dc2ed85b0937f26fc64d4c6b98d608bc660863314d143e612f8499062943de2968eba9fcb1edc7f250f586ae0a0c6088c5f1aa50f5611883d5045943ce13082bb06860c3a878c29f053a0e7c12e50ef9d9a281c34650ed8f86205a875c40309f5405e2e89007202d43a662a8b5ca1cf04740338bdaa1cb121c1cc50df89ee436e55c8a36a1ab0484403506d80ce056a741c77b1d75319e2ec852d0b56160c2e18e83166b19a44d28572831b1d4c0248c66829b1b643678fad0afe160c2c0906d134a1dcc0a68b350a9a15242a5800f0c1e06343954b358bb217542b98149166941b63678fad0cd22a927d6c5d90b9a152460085ac829b06942bf85830b0226945ae814d0a9a15242a5800f0c1e1e2c0c6c18d04cd05362c189a50afe16042ec85d5155215cc0a6860f0a5a06cc395886b0c950b1e198832f04e209cc83682c71f5a08aa5e7c5d921aa183c2a481b3179e15ca86ac60d0afe070402e85cc96331f1c58c50d18dea1c5a863c75d0f19431636c8806a107092412581f3210542f611c8ce70429419e44d846f20ce36ca736c5d30baa1634736507b9ece174c2ea858920bb15243074d75801a15346ba5053839e0f8a826c6a70faa167a81fc09f024d40266638172964b051c5924ca78282329a7bdc1cf20f53db637286b10e2918e642a8639120914d611b900884cf14d413380389ecb103c27d4f078012359c673849d042e086c0f981930c1d3c062388f6c9cbf104c27c4e43801225446638bf0998712bc6614e2794d62bba6e5cd770e2a1ac43074d778d7a1c5255dc6b1157502b607580ac9ab71a5410c4c2b9aee1752589c0e312c50b565eb905d0dae1b4c36780110346069416a80eb162613e464f8a33146e01f45ab8bcb0bc6056408b8cc10ba629a42ba86a30c2a1662589c1a505aa03ac5eb86d70da6068c1fb841108062c4c71c8b749627068c2358a0b14d619645fd42d5972206945eb86d70da600440d182d51296048458984f9146e2f2c0ad8d4700fa3f545344b138242068c1fb841108062dd403e868d13262f2c6238be1146e13dc7cf89ad17161114221822b12c2069a16ac05903462d5403e866505aa037c012802d1ab6327a16ac05917ae2d5403e86cf17aa068c51d877505aa11a427b8a371796125c34684d71b950b560058311062a3c6c6b782d504ca2c4c1cc4bd78022068c5eb8a8f138a262c61584f909ee33141fa83f7080611a45cb8d5919820484504846b021a350e4a58f1a98572f5c547898b1e1e068a5ebcb91034601645ea8c2b1462311c0058009034a1c2c34d86a30d3a06145eb8cc7134237ac7a0821b08ae350a5ebc0111ab22f5c6608dce9ab3068c0d282311ab208ca615c1a509ee3314234870b0d361a9c7d84bd583462f546238a311e1e068c02c86d917aa311c5188a8313822f2c008800b034a06147138cc509f213dc667870b18560fdc20184690d3605646a380df1412086421f8d6d11cd389e0c28009198e1c2c34d87f3043538561ba8b549c271e6c4514bd5834a068c00886d917aa31ac1198d591c2613e41fa840f172d384e0f186d914722fcc385869b172237ae0048cc71cbd35f634e8a689ab33564547835d1316351c27c84f707ee100c2228a089ab31c2c31986a30d3a29ac5348d47179628dc27c84f707ee100c2228a0a9a8f05640ad80e300ce1862687c1a50346331451b8a3917962fcc0ac815b01c6019c32d896b20a92f5636c81a3002206945c88bd51a1e331408e8119147225ac5f990550d461c2a687c117001600244d086650bfa29025eacb910db2068c5ea8c2a99a3121c6f54c2b8db2002c00481a5199e1c2c34d86a30d3a06145eb89a1198e086c5d08b7097af00446608a690c9a2dd25eac011151e2a0c4c58bd109f213dc1fa83f708062e5c6608ad314121114223822f120218f45ce4b97830a002c4d08c6495171a2c0fe4a41998e) (q (ReplayFast.packedGroup 6 0xf6616487a311fe240c31b83d90db6069c0f6822a974f13dc27c8f8508860e7450541bd81d61f2436181bc917f089c3f084c1024205f445f90db1cbd05f60be832e97371ee45a648bf857a03ac06f87e1092234dc10f90fe844f089c6978abf06ba087c346807b0f0d1b9603c878688c7149c2cc42af9082364214ac393031e2ef2113c8bd0d2e1f8426081210dca2e9c15786c10d621f243078813157e0d744bc898b06620a543ff8227117e2eb214ac15b09ee13e4031804108e60fd41e69062844f089c0c384c102421f8434b82af0d821b943e48813157e25e41978ab317a20d7455a8b57174e1ac4307869b117a1ffc21b88bf210e144427588510c9210fc48288ff03be1b6c3d180631cf2055c07580e311b244ac28e8596844f1a5c15786c10dca1f843e48813157e0d7409081590fc204842608697055e1b0437287c910262afc4bc833115662f444c589c506ba2e9c358860f01be03ac071821103c6118c0ad84f709f208ac020847308da0a541e6822688c71ffc21b8b9b0a22117427542af8982048423182af0436037c65242af88c6130434b86e5174e22f43f08187055e1ffc21b8717210e14443208d0d87d6394a157cd0d055e357e3e58475228232a2686c185030e0484518899309f2056434683f501be018c0ef8217066b41bc307833503660e640fa800e855f04846238be1065e0cc415e82af10262afc1ae898b02b21a3427c84f7016e01041ce83cd08da258a157c1210f92044c10b83110626078c1c382af04560ac47ec44638d2e13043728ba7117a1f8409084691a1a061c23184f70ef2305c5188a3717c230241978331102602dc02087c90f962e1a231c7ff086e124438b90870f961b3c4288463102534360908d5f086e12346458d0d18c9357e2348779182e037c0318213201a31925d3c1210c121af40c48d5f01be086c109846903c6115c0538c8b1d962ef40cd8393174e34363ff8d0d0921357e0c486bd0242329423487790ffe10dc248848d19163b2c686d08b1a0b0e0c15c4ca5843608540f180cb03b60fd421b84f9146228dc6238bcb0456054c0cd806319c51b9634b86c312761c6c38b86cf0bb61b94375860f031230d464e8ca5092a2f4c018821a994b130409081590ef2264c2348c471a0a085264ec0df01d6127410d4bd38d861c6c73c85db0dca1bac307818917a630d2648c81320e2167a635c6db03d92efe42888fe965f324413e4af78e2a3644308882919492b468978b06921b1b043e5811315ed242e42a912892130f341eb81cc91b31e941648edd0af922f63f088d88c7b18f40d346978fc222f434b88d99a6e004e090815900261a3245ec6d90fc2130409080af065e27fc4cd822502b202d46bf40af816e030405781588d2f048426087e10db21d0c29f869704e6001c4d38815157e0d744e2821f046621d631981a68e871f84260812121311a5e36c87e109820484274853f16020104023868d0b672efc119453f87b20f5c89344e98ea22054231c90507cb2f4455943398db212cc63542a388c2035c0fe4289902e1f1476641bd8512127406f821704360f042d9803311d623a423287051ada1a5c1cc831101b203440de83390332183c0da82a304d61c9c686890b121219942a485d6867319a40c442a386d60abc151895511b224341f941bd88ca35b400683c107321a5c019893712523434393872904d60abc1ab82b1054613a419a8609031206f427683f2866b066445e860e851300dc24e80df190a0c4c29f84610e0a035c47388e90f6207f441586710d22086c1e2878907321cb439382e506b20d5c19c833508220f9449484b3198a28d451b891d1812220414488150bc21f6432f8ca287cb255449183e507e219a41e1c665066f26940ef428986720cdc2e94037893a037c35d803707860a246af831285131aec24e8463051223a23a0c875124516ce3a1878887870f0c35d80df0b661d040fe80d90ad522f60da81de8e830f0c35d80df0d2a15aa2d9c6bb0a7f127406f8216878700dc35d849d01be14fc3a085af15a20f0c47588e90f5e1a4c45e8909165e16cc2c18c9d042d2b4606f86bb0e8216bc29f849d0626036c3d8821687870f0c3a1884d0f12182c10c80d903f91ec634a81fc8e8300dc35d849d01be1ec43a08d888f631aec24e80df0f620c4c6c68ad08f631aec24e88e90a7e037c10b870581ae35b229fc0df0d76127410b80370d76127406f846508c223a418982898e86362201bc6bb093a037c8a88037051214fc44688e88c4f002c06c914a8a7f037c8a88037051224ec35d849d0f6235bc39487af115a1ea429f85af0c12189c38282191ada003406885550bad35be06f8d0d042d1ec606f84638d761274232821685131aec24e8c3112a6239c47588410a7e0a242318bae8a7f1ebc3d885af15a20c4a231c46308ca0c4c8a6821885131aec47588e71a1a22f410c86930b5e00d47694037806e1aec24e80df184e4364492839312a6239c47588a711522104395860f1d7a14fc26b88030512316c447864307e514fe1c38315062209ac0058d6e806f454435d849d01be00dc49e8c3111ce225477b853f0cce40ca29fc6d90a7e1f848a94ef786b235cc77b515392062ae458351518d76453e06f8c1a8a7f1284260853e8ad716b42b585aea29b00cc135514b9da616ba8a4c5db1dc9) (ReplayFast.packedGroup 6 0x38e464f86590c9a1a7423883f7141914fe2f388eb108211366c8871288970d9c5a940c78a3e146c6898a6b089502b609084c1012a02b4057807d018e22fc4a186f910ed03065a3896b169a293486540af815e02547d180ac815f02b4060806900f601cc04a81a5098204843e784690d0602bc36e86db117e250c49f847508da11cc46c844d02b2038c30c890b137214fa226cbcb146e3e346fb8a0a815f025405680c100f61f3c234868300d201cc0d284c1024222fc4a1893f08ea11b423988d90466242c05780e3089a05643f2899317962f8451b83291f1a2cba485cb4713d2282c1eb8f8d13f243f246cc9c1188e2f2c51881591f1a2c4a226c121015e038c226832e8f9f030404a87cf117f179c6dd47cf815a01a403d8073012a06942608121128624fc43b877909ee038c0758a33146218645e08c4717c22f443e786dd0db629a4354882f0fda235446787bd11e6226c89547cf8c3226e44d48b4713d2130411882330f9e43f40f683d70c0a069a3e7c38f071a355a341c87706f238ca225c7e31c190d3e06288d8863714743e9859a85db0de467740c1812a03045ac4259880a11c427841e58cc229aa063c095034a02b4090815b179628dc4c98c470982068c36c900b1afe13e427b82330cb2193434e8445073a0f3c50640c1815a199406080010d061f943f18095015a048426085e71b7606940ad8bcb146e0d7449f887709f213dc7c2834f080e11b45c58a090e461f3c4e4851d105a096450c40c1812a04840ad8bcb146e264c5f08c470982031c19481e505da02bc16080c10db21b74627822b121621da176c0c703ca04842608095015a056c4c98be106521a0c3f18bcb146e0c6c36786d9089621dc176844309ed112e2f38e2a8637079409084c1012a02b40ad899317c20ca434187e3179628dc62382310cca112c2f38dbb05db069449f887709f20d3c2038c9683cb0254056812102b62f2c51b86650bce36ec7c68876818f1a0c3f28095034a02b4090815b1326311c26080c705da0e3c1eb81e50a7e03a45dd42ed8ca622fc13e86db13aa08cc4d582ec818f0c6c3f28095034a02b4090815b1326038c06381e50ca622fa0f2c0950242056c4c98c4709820f5c1e682330db2179c64f887706f23392063c57903ca031a341c095034a02b4090815b179628dc4cb8a4f13262f445f08c47098226ec1988683000a02bc16080c10db21b74627822b10ee0f5c485cba71cbe3e3a341c6830dba1b6c485822b0cbe438a485c04716d21d4c1eb88bf84fa273c32f8a0e8d0708c4119844b117e26dc0f68683120522fe02383d713a229b413e851f0ea71d4c2b04743968e27a2056c0950982048405681a30db21d0c34b88bf02b21de44c98bcb188e28dc6ac823309f200041e7863308062c7a45fc743015a02540d284c1024203a46878b74917b1a7450640ad812a251c0d284c10242198c73c8943127e1d0c6628a33146228dc68b8c4717c22f2c590877710461e54056868d00c601e47b688bd117e0e845d08189041e09e245fc311062a0a8c16b82110802061461448bd9ace03ec086854d1c52066c02a82330d9e0652056c0eb0faa11d405682fb05fa019c03882c104a630546894743812a2d7a38ec54d0a9206f234bc21f081e270a1a7c0eb08ea0d3a331c8771cf118e634d86c10f921672200c1df18ca06240c2860f0366003a1ecc4331f36077c63281b31cc505f642a86dd1209025626081210fc202540be427b8d8217b455482799b221c520decf6d01e7398c7a0409587b206f445e87e1024209e415f8095220a20543c08abf13120d740798158812b09e4221844b071a02541ec81bd117a1a5c3f084c1024209ec2008ab31462203c27b890d1521102e0318c64880313046238be104621b74163427b8242207c13d868d13262f2c6238a37045613dc0cd843303bd09ee4bf8041007e3e5213cc7e10982048484c809507b2089c45e87e109820484747804114da001c4db89a7102a2afc55989c517a214fc31c8f02844b09cc1388ce9168e186450489e9081609e4164409587b2089c45e87e1044a0b0c3a1809500f2105467482799f9e1f1c1598ab7101d02563a1822505860afc1ec82270fc21304090827900ca011c13d80951366100455f89c50a7f08ac6358232880309e43f09105007608940de8697101e1f2c35f8d0316c102562008b4d0f8e203c55f835d1362271404a815284f31d0c09084c10fc2089c1ec88bd168e14fc33582788a7f25ac4858b010a7e1b6c331860684f32bbc3a1822505860afc0de82270d2e1f84090871d0ea209e445f806315c22c2c583835d181231640a94ae18982329213cc7cb04f2203c6048ae0917f2bbc3f084c1117e2f44652d0a711fe1b6c45148bf8d7e17b45188e5f126e033c6128712844b08945f08ab31a5d08961ec88bd117e1a5c0de812109821f841988d6f1336089465281589adf2af46974ce18922085a652c0df0d8212445c38217008e27fe0f1822a917f13041138e5f0c6f28dc6048d2e812b08ac04a81cc889b27fc4cd815884f310045a682790ea2282c418888087b3048405b87e119c106f63f0812119c2089c45e86970fc2130409080e301d622fc0de8813157e2acc1ae89c512f22f44346833100822d1c536800713d226dc4d3832f07b20e3c226844b11fe240c1158637034d)))) (q (q (ReplayFast.packedGroup 6 0x328c48287dd208a2d32651d047208a328a6d4d0470cb61b6433a8677120624043ee8857102e417c8544d9b9ab2302482384b307f621f440b88150f8e1f745a689ab14d6069c33a867712023f1c1174d5989662c1c6ac4d8d8966264c5e58bd11ab328dc7c284f709f211ac238887d1ab2282a6bec4b30db2057464f8cb513262f2c1fd840708d62f445448a0b1c92193c32d887d1ab329ac3cfc67512010f963e68aa30f9a0f940388817157e2af41ae8bf302b239243278cc10cb635f21f2c7cd0cd21b646ac83e5157e2ca21f2c4b3015a0d744fb898b02b23e1427b803d023211ac238897f141200544f382f905961e7c3d1904707ca240a6c4c98b1cbd35e675785d30a9a340c6bc4989834626220aac11d00ca05526bfc15902ba01bc6604d798bb2050c2e2911f001d35be03d8aa29ab334740574d5796962f2c4cd8a89157a273c327865b14d644d23a0c60d0dee1d02687c72310ae2e2a614c8a9190e1a144734c15997a2eba549c1170695124e4338913061338c447140af88660c240578493182a20145498b4b13362af461486f70dfa183c14a8d0f176236a44494d0f8c1e10cc67086291c4a0ae46324ce19b36183a614c0af100a10cc614848f175e229c6708bb109fa210c4714ce1900a14448908e30985331a40d14a93861202bc60a880518521c5c36186e7100a10cc3048a9310ca38b415c908711260f146324c29861202bc3784c15861202bc2838309015e124c5a5899b157a305440a8b291db530561848121015e124c21981a31696264c5e5899b188e2a2455e864f0cb62e9c36989cf0e1624ac34d84951e412e9e53588170f8e2c4e7668814939f1a7c86444938922144c4388ea306d610cc2868bb1099a097c67d81df07830aec02d875d05210c261af83c1061230f416784928613273c21983c11bb227b41af8309162630a460882a718be0d042864b1387820d7c5d789b509271244880830c86131e1c2198dd906be0c24286910106820aea184c35f18be124c608894d0576098c1848803227d273e5d38433078237644f6835f182a2c4c4e74cb98fae0d32589c4331bb224dc1af8c2921ea30443e48c5f162644041a0c341061930a61af84330576097c13191011ae644ca5d3c433078237641af8c3d059e30a42868c5f18222e9a614cc3d059e0d7c6b984ff19712c3e5258b470a3e44da4f6c1a310ed0f061af83c1034621dc67743c186be10cc587851513da24dc1e08d17156a31a2587c9ed0782345c55a8c29161e31a449b4c29886635cc2648e31077a1f2c62c8c64982b1ffc28b85151ba20ef46b949ed8782345c55a89f517e6266c4f68c4706be057460a8c69127a386260ac06306be10cc634848f1c921b64823865b0c9e077c0cd88170f8e20543ee8b4d14d619dc11784951ee10f061af84330782134460a8e3c87830d7c21983c10a1a14542348c29126e1f2c17e824d19c230448124ce18866316415d4c2986be10cc1e085150a1a30a4652c94d092930a61af8515127a30563e58c5918292e1662a8bae87830d7c2198d7318521f343e58e19126e24f467d8b8505060aec1e08c64970b33ec63283c103160aec00783490cca160c2ec8b85200d325e551806303c131ae5c285d0985330a462cc063154530a60f08d72982b0d7c286902508d2304417e824d05752eee36085db1e9235cc7b687151b220624701821301ae2e9e0a1834a965f3644593c5db0e292c7e1ac84910866440428684c91ae607848678c3c9627376c43b83590a1a0fd42198c3f00fa0b3440b8abf06ba278c0ab829f022e09bc1a54b0186b212445804b0b86b2124436081131603085c7a48d730a1a30fc230831095c3045463481a4952314442638bb103fa061c50cc1db042127e643889d19c461c6a4e7c43318ca06143bf83d8936703a46bc43d986be10cc0f08d73134e40941368f1084f717841ec871d04f50f6648585e1131226cc1ec89c3037a05242a68e8d0eda35d24e1c5e10dd61524746876d165526ce2f0800b001a06f430485490ae61cf42a0498990ee26220fac1f50421269e24883590a1909e62f08278921717847b648d981be03ac67046e78d622dfa341c6b10dcd113e63a860e858b0b1422787cd01d62a840ac84271b46381408c811d00fa25ac40b8ab5157a2d5c5f988d90d0601f403180eb0bc2242c2cf85190ae63b442a681bc92171a6c38a8f6d0dd636440de81890012003408a8e0291b32d4449e8e490d464152341c6d9199d186e2cd859d0c36149a227c7cd01d612cc19c844f08e211ac23a893b121613e41fb8a09102e2afc1ae8159084e3302227c4b317d50ce65f68cc4858b03ac056833900b2250c49f88770bce104423a87d5096613c464f8779146628c403880670232345c5e08bd114da0bec17e89e5058a3f1416588570f3e225c47f42c58faa226c16288d1119a1a6c3508ced0e2a1b3c4804339815a1fe419c81a30bce112a19cc0eb096622fc36c868308d61de427b8e39178e3f7408c811d146228e4038800712d6311c5e88bf314e21c2c351869d20aa0ce4337844f0c622402341c4b3117e1a0c46c4989928e2c9c225402384a2147c01148d991b2242e36c80eb146228dc51c8c4717962fcc0ac84270e16046466086a30d3a26e40f6833891b333145ba47cf87ee282a341c07d01d6068c36c8daf0966) (q (ReplayFast.packedGroup 6 0x10dc24a8b970a2212841f484e90d36339c35d862d03661924663800f11261cec42183991762117422d8211039e1f8436c881315662f444818abf12f22ad45ab80b11d6a375406e85e50aea1e3432c859d0b2e1d1c275c0ed0a3a344c0928eb089d310dc07784950a220fa401990ab030e3d240b28c64878b03bc2f48b1c8253224c31490868217177c09440ef80660df4085881715662f4455a8bc101de0d9421b84e909d6182c1e28893170620ac314862519c2319464583e902d6059428885b108d2426a1e2c437078913ae21b9087078b0f1436c8daa878b21441e28daa89d31824843885110ca1b641e2c4c10fc22412085c0ef006610dc0858609210e192432081df02d61c62085c033086e1b9c38d816b02d2077c76590871b3a0fc40e040ef886e0e4c0778511077e0ef46e940ef87260e54019836506fa0ddc21b84eb01de05ac0b2809f1342042c6f38ea10d8e1ad41ca860f228a21945be88bb11262d0c1e286431915042e21b871b0e321bb434282950c1d031e2ba85ce8067031c01980ef886e3962063c0331f8e0e4c1ca84371342031c3ff8805204a061c07a8ea109d62ef4383826c818f10dc01990770a2e0ef46e84033909e27b449e80330f961f2408580c7013e268407785df02e503be08581611629031e2ef8176806710dc01980c716c603bc09b81311f3503be0b681df204a06c466340c7909e1ffc0638437006614342348805127a27b4077826d0d4e124440b8ab51a2e2f046958fe511a2226c812864d0cb20f24535900313d2093c64182f7016e0b2a136c5df1c4103be42787ff018e10dc019850d08d2201449e89ed09821f8440a8ab5157e2acc68b8bc113c62f448128491079203bc79186d9120a34ac35388d5143e193432c83ad07463ae4274829a81df1b6406f810919061a9c50f40c7886e031a019c4370066031e04f85e5217e3a5a019c84f100a27b46b984a10ffe24f421b80330db21f8440a8abd17e62e5c5598bd11206225c44c8905157e25e455a8b571a2e09b475a89a1216a02c42ef86a70f92193432c860714222634528857d0b3a165c00e851d16d203bc09280c684db09b45cb8eb5216a05b42ef80df0d4e320c5f7864d0cb2400c42c8cb084db1b646f88ccf0bbd00ce6b9843716c6077c63283e920160aec3be803304da3ad4083816ca017016c3b882909fb318340e08009026e016c0b682bb1586041a791c5df1e45213e83b8d73086e145c2298bb109d60fac6e888930e7618a44278d8a9f8f0e4c1ca8437091e38c449e8a229b9b0bf46e6859e9f2b06240c38f8b21053bd613882751de93e3e6c1831291bf11d435388de9ee3262c5304f6983ee03d410b4f2188e2093c27d853d05313b761fb8beb895213c2184c867124a2fac1844d298f4a365a5f5c9250bee219c25088e308d2114c1cc849917d628ea5b6cbed09ed1ace1fc8a088bef249435985f710ca241c69445f78d663b744558b6d124a224c5c980a716ba199c2fb4edd8d6624944498b9311c52db63598925114e3b744718be310ca2e4c44946b3924a2db435988ed16b93c463678eb28d6724945b688931e22029c33386b291db229c3fd891a8d67249435986bf1dba249435f85db11d93906720834c9e2324945b6889307ea22ac5d986cf11563c4449288e311c2121c7ef86be96db24944328be31dba1acc47588e111562db2788c9251e423c4445388e309063d3658888929e233c445ae4f479156131c48d4f119e4206944928f1111262c448a288ab0906131c795891b0eae1caa790c92510ce219471890969e23249421a889310ca2ebc5f18edd914e2382716c6f5205918de3ae82ba88b3116403d80630c6e32de71c81f31c7918de22c807b00fa10847a645b78c6e13e222cc06300f63c443738edd0b6e1bcc03e8dcb0e2e176c78181ad0732116412484531c5607447164459835606b40a081dd047e16e47cd818507ea10cc21c821504262dc41d08459006224c459489230d322adc428860f123a32dc4404f118de63c4276ec6f300f6018c76e8f11835e3c0e1228ef799ae077276ec5e70de6372a76dc3790a2938b6379807b00c638e43738e3d1cca06140d681ab001e3a3c1cc45b780f601f40318e2d0b6d3b4e0d681de9d47176c2d44e8f8282162c74782488b6f38e437986e71c7a07cc73281ad03560e640f986f310f23e6c2db8ca71d1f117c34c4e6583ae394e4b88245030a399271ececb0c1d38e60d781de9c5b01f403d806308420e6471685bf03ba335c3798e33835e372a716c6f300f63d2c0e8807b0de6018c67181af03e209242298e2b8dce0852714c4b11c472054706cbe709f138165b385d706920cfc15d4df798ca077c0c58f689bb307846d4c5f9049609240d68f4c9b370fec7d24d8d9892039c30c4c4982b2057401e8c489afb061c0c485f9194b3d9c8414ca38db202b45478a8906ba30248239117208a2d34651811d1ab2056c25084b300ce0194219835f0a1a329470d4ca39946039c7a34d59938a0d7408e815b007e08ca651c669194605640ae80af007a04640388b46994702b42598d7d19462a145478a891a2e0d744c58c0902b23e1427b9047023211ac2388a091716279c66082cb002a0be43e39118994735f425986690db23924327865b1b1a35640ac8c09007a411c6cd84f91462311c5e88da914d6) (ReplayFast.packedGroup 6 0x1ab4443864a803f0a7c15082750756007c8894dd3819e374433380849ba3374c6e885831bab1a2c4d04dd39d86177c3608b329ba33b0c03185df0b5a374436080cf034a177c76185ad0d361f5c6e98f110b9d374e0d287d7102a2adc52785431ec615826e8c5df1d863a6a68dc83f0bed1a2e33380ce889f113c345852f0a5a003c39587ad01b933c6560883a97b310545ec880e98bf1e8c4524c23938a08ba553c39706e2317c169830a820b0a3c1aa40f98fb61f7c62840cf820a177c0678aa5154e3b0c2d5852f0ac63ad42e840cf820a177c6788c2301f2033a611c15f184533c62ef8eff0bbe3a5a07cc66901f1308e08285df0bde15a472a42ab8d4a23544658447114904162ef82ab1d6a172c08285c58a5e16aa155c5df0b8a1cf41558c230b56160c2f7816e9847177c76180890ae5171608485c495cf2e2c57845c58eae1cac2c085df0b5614bc2b7810a8557177c2b4854d0ac63b0c3c540f99a3603e40848c2281f3346c2e2809f0bbe06946e8852d0a56183c2a48cf11d8603e42d18ae70366208463a8c251d76018405d8e8d0556387a6e8cd1b013e177c2b9854d1d8616c268dc09f0bbe33c476185a50a9a15ca678c5c50bbe3f5a3c5c5ab0b8615ca227c52b0b42113a2e2c5df1d6a445475a852f020a177c2e285aa8ebb2aa42ea85d11856183c32181a5154a160c007854d00c215cc3ae852d0f15118608386d30dae11841b68cf10bca05bc75a8137030a2e847a083a10e0e086a230c1070da61b5c0bb816d0bca3ad40c28cf104c23194210842d07420e641088461061533c63e48817157e262c4c68f9e99c30d6c8574b7d8f921b4c36b809116c6027c4d08eb5102e2afc4c586590c0e263425084af06b60b3c8628350931b13e44c684f68a77268407a8b63012202ec365853b162b249486c8ce7093a27fc6a888d706260b4c16b80a720363aaa4ffc92511c6224c4c8c8ab014d231605388929013200c48d453b8f9209b608480bb01de177c13684af101205bc0bb810b022e04c40c2853b0afe10045d08ce307ea10e40cd84f9070228c41d08c4713fe084229dc53b030a16b48248c0119e21732404c5df0212268454e85831e123aea136c5df021204f4403816f153a268205dc809017604f40b3c1670bbe0424136816f06b602143658b3282cf1f243e6835b020e1274462816c817720240b380bb025e0d6c1b086d901de12cc09e816f013e205c32c864d157e2acc55e898b17a22fcc27b84f91c920e7423583f714162e2c5358ad70cea2e7205dc16710121b6407784b301ea04040838cc7134204d401d817506c2205c55f89c5131613dc27c839d08d60fd41fb8a0b03be26440cd8233017608ba0b3c0ef0bca177c58a816902ce2fb408384b309ee13e41ce846b18160fd466380f51c92184c34e864d14d610040ed81df1416061c0d883f71fb12c5640486d901de12cc09e85e515ea205c55f8ab3157a193432c898b17a22fcc27b84f91c920e741fb869d141e29ac5678a0b088e2e7257ac36116c605b255ccc0b1c9128963268eb892fb1b64759480989d62d8c21c87e10db203bc259880912fa077c0cd8a2510262afc5598abd138a262c5e88bf3045e13dc27c89051c9219dc222839d0c620f443098a0c944b1f8436c84b31a36392434d8a2515722702512c22f03c6177c3e6906a92fb13ac5b1877101dd20262758b6301de25f43b8c94908723b2c0f081df210e19241f88771101125f6275843916c63b2c36c80ef09661e1c0ef819b12fa18340d981b5080229046638b71022e034410b82330d36311c5418e4892fb2d8c632818503be066c0f087e10db212cc3078ce720de41ac5128469040a13dc0b78a31022e25f2512cb6303c231940c281df20de19c40cd8f69042e3e6c08481b10f9a0e64409843f157e196432689c50c0e08cc11789bd024607b250fc27504e2217a4c6c46d08e6228245dc79516b914f61fb827109f214f414d44eb8fc21b6407784b309d634bc55f8ab313162f447da84f912060e7422388a187ee2e2a42cc443065513ae3f080ef0966205453a87e10db22acc55e8bd117e6240c72484eb120a184c318866e89d73acc3098675082f193430340ef80660dc41bb837d06ca03bc3ff893d100a1b643e584c10fc213ac40a8ab5157e2acc68b89c513c625e45e88ef9120a240c44c8627082e18f63268f9e882f289431e812312d6094403b829d054209c418c841708ee0bda31ec9bd135a1304640832f058207b431e82348c4f0494139909889d710dc5cb809f1d96179475a816f148204242a685730ef61502274caf5199d0f1606f811702dd03be019837d01de0dc43e587cd086e12543658109078a144447388eb042e077c22f8d6d0c4e027a1e2c10921450c261c7885b1c110b7e1f3828a81df03bc24a803306ee0df421b84e903be027c4d0815f02ca322c1e280ef06ca0dc428884a106121b643f08813156a2acc5ab8bd113fa240c44a8f2b228a1e343a384eb072e0f2416f88e70d36339c35d82030c5a037432c885f0aea3ae45698597114214744b244eb8fc21b6428884a110262acc5e88903157e25e455a8b5701623a84511869b19ce1aec101845b0c5a196406e85750b3a13ac2cb43099762210c8a28893120e0c22427c893120e212a314c7e11d6513a61e280ef00660d941be837706e2))) (q (q (ReplayFast.packedGroup 6 0x14ee0d8809f1d620a4444389a101ee02440278eb516fa14ec40b8abd17e62c5c3678b15124a12744a982171d7603642e9453b852212740d8809f110e268407b80910a761c1258bc925093a06c40488eb5134203dc042809f0e161a6c4a982171d76036458b4b7d8f921a9c5be8c0c9d73226444b857c9d630dc40198dfc9d530d6c09741f58362268407b80a703aa12140fa4ea3826632fa749c76106a106c60d88e929d3f12c45314e9b8966298a749c375052217ac5c48dfd1d2301644a1484b925e36fa0d8c84b0bd206c44488dba9cbb12c486d84f29c1b383440b484b820e212a2dbc4b10b6d39562f28bf092372254232845f16f2240a425c1b1014e212c2438437084a0fd4670891b102a2afc4c5891703e22304673821692371f5c3f0892511563aac67384931c6e221448d4bc38f723aa2425c84b0362029c21b8abf1316121408383f5009e338448b81f10422085c0e886230d9a1a147814917895e13e2425c84b102d1d6e5e188d48e43229c45488ab16ba1cac3078399218e1d6c0da8721122e0fca723c86714452e261ba85eb1e09212e3e4804e8e771cec449448b924a212a230c60f031e319222bc4b10fc2437a19ac7031f1639747c5839908ae09220c5c18b03ad0bfe604913483633e6424581071d6a0cd41d082ff1da63b2c0ef81b50362003c30781f701e6162c06e4335820e3ad40b7833508c22e247ab8e5a97133b2c343cc6503be061c10181ab035e06b4007860f07321a1c16980dc866b3b2c0ef8c65030e0cd410b86c30dce1c443248b82866b31940c3833488c3122c1b8835b095e041c75a816f06ea0a4405d804f0bca391c40b8abf157a262c5f984f907ee100c5c487050d4e11843854b898d361c2c32684610da619646738c6503be181c0c381b517122e2a723c7c90e0a1adc58a84008e0b249410b89531862239c13588ab0e0a0c4a245c107091605b2182cd83061d0a46083829116c60db475a816c85230c1421c8b6306da0024130863705760a441f684391b2521b612f886c860b10e45b1836d060a05b48798134860b10e45b1836d01ee040c007813505060aec5d7830518aa0ad2622c0331889323647388eb115a3ff254bc7c5152d2ed61f382a7061a114c24c8398964724e44704a2391c62d6c2428398915f013c3e6893d1c8e288c6468e31115e205c55e8bf31caa2c8a511c93d16222e4c261845f098a1f8442588130d362ed472448af9c8e24f4471893d1c8e22bc5888a23191b0fac4494a23915e2c443d7893d14461ca409d894f06ee45142f288211919395649e90b11c91391e421893d07ba013c3e68e47094235cc6c387e10db2204c5598abd17a22fcc4818e49112a1a6c85988e69c8f24f44478dd5892a1442489c6d9117b1f8456889fc87bb0f746a588bd108620fc5d88a9c917b22f46998d4b07ba22f46ea88671c62244a6eace831ba9352e45e877b07ba22f46a589251d762a746ea886510ce241c249cce7092537564928d331685352e4928843107e210454e8f8b16df43642a74a9d9d76249462d8c7b2071244e49288e2917b0f7449288bd108620fc4208ebb21b2316c5d88f8b0a9f3aec62d8b4316de229c45488ab09c61cac30783e90a9d22f6492804f12262a7445e804f07ba244c54e8d4b124a22ac4498667014d352e4928b431e563aea54ec92510ca219c3078ce716e222a44254913a1b2249436488eb124a22f6234849516522afc4c58f4511250f7602786cf0e061bf437b860f0c2221041ee8ce70bbe22f2476c4891c8d22f6492889316522afc55e88ed07ea262c5f98b5d09f213ec385864d0956129423888bc91db229c4768b931095177e492891310ce124e5b8884a87bb1c0c0858e830dfa1bdc3078841124a124c067404b80d604940ce8273009509b625d83fd033e0f72067c9251e8e3d32027c109019e2a742ef804f04da199c0488bf084db2a740d280cf0cca199c136454f8a9e192a443c665110d17de42185f696771bf47fc410b8cca199c077404f809e0034085463f8dfa1bdc7fe85f6809f3ad4067804f0bbe003c2c18b3b0ba218fc2aa87251d25042e0858dd5153b1b042ef88790d8204242ef85ad0bbe1b0454e8eb5026204247858e90953b1b04084804f0bbe05bc54e8b3b0ba617547488053004e003a54ec5df021205bc02786c11b222a7472a8d4b1d23086c10984570f6139562e88ea300a614e40074a9d8bbe04240278a9c9c131bc47044e4d87ce0fbc62d4e218e4e1ca41734e1f827a0d840ba4e0992521afc3894dd3896237463f0831697d30b6c15a4b3b809e177c0988f3295332cec5d7497d908217da027c757009d1ae64398b4c8c770ddc7484635834a1b2c2d843178f9611d45f4880e809301242a386350c762412024c049008a0cc2027c04f062e2a62345c43703bd0c5e35c83168b970cc419782751ee90c5e18b85df1d3e0c5c34580ee862f172c35c80cf034a0c5c40388878cce02ea18bc5cb021206943eb85df110e0c5c59d869b12f9221e25785cb0d7204240d287d71d76346c40a8abf131613dc27c846908ea09b4207826306da0c5235cc5cb0cca033a0b8c13d06b605c22e5c04f0bbe0424360816f0b9616b22e3c92916390eae13f896d0e45013e2ef8dd3009e171c6c886b9021216b2027cdd1010a033c33585df1ba6014c02787151c9a) (ReplayFast.packedGroup 6 0x1f545138247203a06bc7a08d6719ce3a527a3cd3718c13d060f887d5098a289c123901d08fe32e46b382111d2a062434486cc997306bc6008cb889d31f242744d0b9ace3a82513c35906e6289c34d8d0a9e43359c6f44a27944e1f546b38e94944f07c42628a268fab11fc0f884c508ce0c0416987d50a16085c1088185001e06ac80e8cbf0d0a013420047d583e2131423f846706021f5434d82168fab11fc26283730a220d646858f208f971f543e581a49e670e0c0cb4f23934a3192790cc3f03e22372788c3a514153c2637989371db71b0c38b4dad87c6086a3a1c743059534fe43b8eda9a4730f465b4cb9835a06ac5d68fa694df19b45cc8a6e985309bc65c49999b2217843894161842a33e40b0448b9686122c445c6f71ff91fbe15f84a3065d0b760d781ad0356339c5b88cc71cb5058e5c482dd07361fbc056816306e62ec4445416384aa058c16e8697189d058e16e812104aa058c34b8b588fdf09546918f0284ab095445f429397420e6212ac2dd16b20a4c1b98403006634fc12a90eb09f211a423984a1096243644ff8841107e1fbc62d8c291b5909560198b5916ea01f416e829306e6100c69f81a504aa3c2451d87951331095651b8bcb084e01f40ad8feb14722fcc5198bc108e61a9c385864d0cb229a433d88d10f7a0952784c4a109621c0c6f6d0d912b2316a69fc917146e2f2c5e2cd3f0d191e0e48b8bc50d190a4e01982dd052637b405681a30fe50a4e01982dd16b206942018f0905261e0c2588e9f09f21b543688a3716aa2f2c03e84271e17056c32c8ed39fd629a23c1c7831da53c26769895905ba00cc782c0ad1e07179c6df4ed380660b745ac81a514762dd43ca807d1da602b46f684b11333100c12a84f9074a2662769ced30fe6068c6f64ed394762dd40198b5900fa1e5416e81a504aa11a42398e57114e3aac6734255880613ec4ba8a3501d2038c159829f054209546744e4d8dce36f438b4b53890a07c40c48ce3042206ac6b342dd85ba252c51d89150ed3179c5a942dd92960e6c5ac8a3b0ed226d448a8b531d7e0b741878d831c9a128426b8bd50bf13936004834d06a20a3c0a585bd1c9a3c0c0d142dd9296245416e810d1da53c0e2598bd49da724544da894b001e052402b83a107ce0b4275fc9b51ad60c340178d82889f113c2e94bcf839e2f3a68cc4111a312bce2388af28557180c1554d798bb235e25e9c93b17a539fe0148e7e9a8f100c79049b39366351a758c4291cb13a764959030867b201c19e4e97a03205ea5d5cbab1289393e4928e4e80ef249475f402380ee008a31cc6390d8530a64928c288d2f12bc34b490d8f9224320ddc7010375395e4968fb09b3b3d246ce4e43902e21da612c5db184931c62428c70852b182414a4e3781d642124c3c4bd130d38262b88e569aa70d5c6a94d7d924a3ee216ec72905b935b62ed88789aa311d43c24aa78bb6382207bc0f7154d349e0a58d7c889727b42254645991e1912599c5e521712c962f28e42961b179481f4037806e06924abc00920091fce43889568f63201c693453b8bda3f2a275c5e316490c162ed8e9c85af179474b42918be22c32146cb931c6d06c6306907281b303643d8416188ca35b2019c1b100660dd44d080f70122058414841f583de35420b0c1f502c20c120fac0c702c30b5c51d40d78bf2031e5998310806700cc275853b0362031c0b0816b03ea268407b804f01ae1fcc0f7828c96fb25e44f1829d065609344a4c2bd06151fce4a4870303de3b4a06bc53b09d606c45be80ee806714ec27581b1018e05ac0198eb1036213ac29d89a1018e05ac01987f3059e035c0b080f71da6013c3538d0a9da73dec1224d0b8d9e3acc3f08702806700cc6f647f3836207d4063853b09d61fcc0b0816b134203dc59983a11a163ac65be804e9a1706b462283eb212931160d681ef197d2cce1dd830e8f1b1d643c647f382d6268407b831089d713ac0d880c702d60a444d080f701222cca275c53b0362031c0b581f5188a0a440b089a1059e0b4c06b8d0b124a13ac75884e507261fca758c9a101ee35467bd8cbe8fe706c4063816b03ea311414889a1059e342c49284b10fc2205455f898b0fe603dc0488d830629342e0d889a101ae0b4c1678291018e07d429d81611a160e646a8889310ce0fac1f884eb197d35460d889a1018e05ac07b809105223544754c49d0629342e0d889a1018e05ac0fa8291013e03dc24c884311261d647b9878c96670c1424c83108ec3092c1a8834b035a1d8229dc5e9018f06c414881f5134203dc0428eb11d5214ec76980c703ee03640688f031916342c59986e70c86191c2e74b33895e39cc38a8cf90fc21b3c32184690742205430783c916662afc55986110f92262c5e888bd09e6240c201863120053c0e0c482030c1e1bac38a40c79d6206c44d080f705223aa40fa853b1da612bc04f80911dfe3ad40634eff9916084410983a1036a1b9a063c0b100c606240e78d910e321c54497893b0d361b9c36087e10c5a1f2440a8627156a2acc55b8b5717a2293c77f86db16d215842cb8543018d3bfe3e4862d0fc222f448188511132192c5b48ff09da7268407b8091026607bc7bd8c8b048a3b0e0c48dbc8a7707d40d889a101ee024429d813303de3dec6458b17848a2c560c48f668e0b0e8410781ad1915)) (q (ReplayFast.packedGroup 6 0x331c10840cb806230fc2a180cb035e06b40d58399198e061c10881f303de268423040cb8196062c34540cb81961a6442480cb047a04b40188c3f0df614444a68133035a3ada099c1d71e5e06240c2860f02661c0484146fb825a150e0188c3f0fea2eb2065c12d104e032c0968031187e1bec2848cb70a851bee0188c3f019638e40968511196e1b9c3b18bac8197021437d81af0bd2032c0b28dbf0a1205ee3738e5a819717a40488133134204b40bd80cb1fa51bee0488133025a3fba0c5c0910df62682096c12d031605ac6c38031187e3962096c031187e361c43d812d19fe05b243dc18b0d3217a20c5c18b006230fc6c3812d0d3233fc0b7418b831614146df418b806230fc6c390b5025b04b44d0818a90930df409d85eb2169209e0188c3f0a1a40943fac325181e1d8e0d68deb1d451bbe05f8c7c8aef1b4433f8902847b3c242bb893d047a1a640188c3f0dde1d8c7848577127a08f434c8031187e077a3b1c1ad1bee0e62377c5771e1224f411e8699025a1bbc07a87558bca05ba37dc1ef1d451bbe2bb893d0cca3c2234cc665013d08f611e81ad1c6200c41cc81ab035e061c2de8ce70c1e33dc72d8849001e00bc7ed423d847a361c0188c3f1b491a160ee8147021e396a11ec23d049600c461f8d9303b908f63428691047a00c461f81ef0d1f322c0ef8d930312061c007860f07323df46a24685997e045c2bb8941032e24ac3f08031187e34dc142815a8aef00c461f85771ba917263f08813156a2afc55e8b5706ba2fcc2cf815d02b21c2c00b86150daa3b4a2dec1f3030e1adc10a45779cd213f46c38031187e061c645823f835e42f2012c0250229062e11f818b026503762c580dd13ba1a62262c24d062900c601884c5072e2eb40f8847f18e609240d786e71c56085c0e8864488ff36f4377847e8a8709040998ea3049206bc6de847f831238aa018c4c5072e00c45d681f1048204cc751824903560b746638685197109060808de883f704cc00781fb049105fe16188a4820b342437d8c0111ba183a018c03103e2131465c8247197e1bfc7b385c90b7a051c0ee8c010a72340c2d4403188fe07c4262843f072e2eb451386a7020a0924123901d0336052c65381dd0022061410a85770d1e0fd421b80311cd605fc49a854300fa178c120417f822e1f2c075843f102e2ad455f8d1717820d744bc8c8302ae019c03e876d05c2119c44a88cb105e20b447e8a3f148a25dc3c08ecd04e22c6a018ca27098a11fc1cb8bad03e20414124814b03ba061410a901d048e329c1088c8f0aee1a3c21b83f50062142c1c1882502960e0c0ee819b02fe25643fa8c5b116a22cc59c8763165505fe1c18011087e150c32d817e8a87150c3aa887a8d1f14342888383104e2eac49a457788663e6a16dc8250ae5041623f8105098a07c41cb8bad144e1bfc342868f1b4e085438182db0aee39ac4a686651cd61c0c2f18baa90f703ac45b4577898a11fc1cb8bad144e1b3c0f886850dfe1a3c10a81050e06369c16d84550aee0fd4307861f0c2203ac21f838310f60454008802519c6066c0bf85430eaa22de14f8ff320020a8408d825302ae381c4ca857b0f4d1d5607589db13c2345c4cd8c8302ae17067f58a088a8709c442b84bd1e2d05fe00886a70f9603ac033807d0bc615cc59085430f2a05fc160811b116e27643aa82710b8127663e58477190625ee83288d48eab1a9c3e58a090eaa438432789f320062bec46547559486381c3aa48b7906220b470385c11412290c3aac9650a4e214c3f2859f14be1d522e0c4bd130e27ec194417f8f9618644b589a3148e05fc2e08831105a2824293898714b6167a2e0c5c104e2215c25e888112f62b622e0ca091f8a170243dc6a70f9603ac21f8395001602c406480cd197e119c44a88b70f2a199443d806700e225ac5a38a4711fa2b6c58189d91102232c42b8afd143641624ecc831105a416425e8e1091fb2d5c5e0859f119620b4293487b8f962c144ed89d913c22f045e8899b1196055c43d8901064e23f2478ce07053d15de28685110706208a22ac4330a1a14444a6837885b70e5c5d6860f098a10dc7658fff0a1a34144a24105872e2eb40f884c508fe289c34286ff0d1e369c0a58703197e06ac16d84370a1a076c1af80cd08ce22dc39487a902090b6e23f86cf144e1c0c16d84c503e2052c65f81ab072e2eb437f86850d1e369c30786110d4e1f2c075843f08aa205c55a8ab30c9e199468b8b5717a2320c2cf859d11e20a3c2bb82bd08ce0d5462a88b68aef0be487082510a4e28fc4bb8b9910ae15dc33f88fd0fba284a478c7cb0e8e1ca445b8467057a0be487082510a4e28fc5cc857714250b6e2628397175a0d9c3ea850d05b623c421b468f8312061430781150d1e03342334a27898a07c423f8397175a243c5138e1c952b1bfc6734a27962a243e1248247035e339c10a8217030a032408a48dd8312085222ac433098a0d7c6eb850d129a11544878e6e8fab052c3fc8e6e88ff07c423f8a27034a13143ea85311282143446e8a950d0b085c10886850e0e398a54ac4c503e22a52513c4c508fe1f54298850d086e07c4513894d0e062372513c1f1098a0e5c5138cbf035e06ac6738f071a16003a513c4c508fe1f5428681f108660e545138211030a360c7524a27828e359a3eac1f1098a) (ReplayFast.packedGroup 6 0x10dc3058031047a068c294802b100a36e425c838309a2144424683d88973124408990a0805700c421b860d015a00ac143c4c9009a35ca015c031047a02b40d185290d6a10dc338860b134e1f2c0158511091a2eb44c3908707e235046c981df129e0a1c4d28585102e2afc1ae815b022e17642b242878f9602a4551803b0c9a03840739068805710dc306803100560e4c026c187177900ae01880ad086e269c3e5823d034614a435a802b0a120a1c10b821b03ee1a543488185001e41bc6a081df129e014c02685d6850f02b406f8d03050e1f5c4098abf06ba0574031807d1a82017429985d90a5a15ca143cd0301be02b440b8abf06ba057403e8ec4805700c40568437134e1f2c11e81a30a521ad4812850d130e00ac14383ed1a82364c0ef894f001e02a42c29107022e30da015c50d130e11a48128397006202b44d387cb047a1b640d186b50ce2182c0158c6503be06140cd8d9d001e02c44ec87d7129e204c0388067156a2afc5368d1706ba27144db89db02a208cc11684b903d9276e17d8159057a2a4a4ecc35301a60d324c3c0fd0416076a015c063015a253c1a68e4119961ecc01585ae929f1f2c33887d710262afc55e835d17e63a9c72486a50afe29a42d6864d0bb114a6018823d03461ad421b8671015e037c7a48529015a0d7c5808d730f964094608827b00c6025c40f8ccb0fae204c55f86590c9a0d744a0cea714d114a635a8f49086e182c40283d99b56421a11ec031047a02bc1ec80ad10e2144c0758e7a87b300c411e80af01be09ec61e83d909923a8436080eb163d0f66018823d015e0d7c06f8433204a269c60880eb177509ee1af843318ca07840c28d7307b240946088ec6847b08f413d82b190e21bc463c427b806208f405682b10ffe09ec04689a50a520b1424883591ace3552294c5e10d82340c2c18279089714ac2d442b19cf208f6018823d015a0ac44f6844a856300c411e80ad00fa0ac44a085291bb624d60758aa28a5300c411e80ad05622504294811700fa0b147218aa306b22afc06f89e3126a0fd42818c3f053e09bc6314935806208f40568b010d62269c6b984c3030e3bfc632814f03f90ac601885290232047411e80ad00fa2c2c73d9111126e1f2c551881701ce2ad455f8ab70f022d1c5e089e3149e28fc7f982b107fe282c237889b21190ac6329829f0542197c0c68253056114a6018823d015a01f4630899713360acc55e893501be253c58586c11e9235cc4c387cb05e224dc24a85290541261e7218e7a929f00c4630823d015a25045504935806231844cd8abd047a02b403e8935154625063e487cd126e0d6470c4935806208f40568b0b1cf624dc3e58e4291bb1f345514763892a134474e47199c0e0a72294c3f50a21112e1b38e1a856314a42b0423d80fa00c411e868d13362af44388e7b0de21c5c38c85e7171a1b0a11ec8711cf601f40188ddb100e03ac0ae899b157a2ca42f3844a825b29542be40cb8f2a1dca018c0cb025a1d8c11e87cb006230fc34c8063056212842698d87099e1f842468187191606bc65c823901d608541088e2b10261a6c0128ab5157e2acc0588d1716ae2f041ae89e317a2167c2ce81570aee047c46e824d00423f6c4b5882b14aa377a46ec06305f20b0c18c857d14a229b428f829d103d0ac60188c3f0d321d8c0658935035e06b40d58cb9039e0e645d69025128223740058cf90c423f6c68a82b091bb1d8c0658025001e396c01488dc819307bc10880c90491250630781f31b4e084484180c9004924d60188c3f0d32322c0c48f670f27322c12582470c8a013410082031cb505ee0d781ab02f51d8e3b18031187e1a643c9800d03560134347c68f03e632fa3c9c031187e1d8c3c98699126a003c0ee81f4926b00c461f87630f26124472d86991e42364c01481f3035e06b4307839911bb18847ed487b8d3200340d58a17009a1a3a3c9c0fb1ace19143c94763892200c461f8762825b00c461f812d06e6124428687639b0e061c345cc8b064b06ac11c9040825b0c940a5832506ce00c461f84cf0a1a2eb40d68dd710ee04b465f8c45040219947914325834a032c11e8031187e1a2c26989350a2214541bc83250d4e1d8c246846901d61f2c1cc83c910f6055c4ca8d1716ae2f046d98c830f7e16744688b8b0cfe2bc4452487b822e0cd23b1c031187e1d8a192c68b126a1bd40188c3f09a6144419287168d171a2c1bc887b10ee39aa45bc3bd077632ec31b8c1903ad22ce08f90cc90f71a2c0968031187e33ec34c47f5a16e3842345c3bf0d16032c0d28031187e1fd436787631b5d21262c685d08feb08f406581a5025a1a2c1df8031187e193c32d866501d61f2c83387f50e161b444398a69109226544cb8d170d32320c4d28a0b12e2066c4c3484982b2209e2138fea8feb03ac547835d02ba1d8e03186988df702640ee8e6c8d3331940ef8187035a0e62345c1a5047a1a9c1dfc8771e0504b63458d87030e25140188c3f0d16134c6c3812d129e0de40658c8b18ca08e410881db029e2dd2096c3bd077e25bc096468b8d1600c461f89450a2a0de428880cb073206b464581df1b26080465f804d01522dd2345c945006230fc2a1c48d0a21062e7d9883a82670f44482412d9a1a224a065c031187e032c6c38187091a04b465589a101ea341a096c1ab0472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ef47018213072e053c06c852b0b5d053606e802d086e269c07581a701be00ac01888050a2236ac5c0908702521cec7658e031006002c0a7835303810376018823d034600b421b80dd029a201426883010a22069c2468dab1546421c0318eca829b00c411e81a301ba00b421b814d1796266c5448abd009a35cc63481a7892a40ea0a6c03101ba00ac016843702ba05640318d4100fa045c765840118ca183c0c38549036a190c6b98bad0a220b142ec8a0081bb00b421b833d134e35cc0c3804d18ca2a3c0318cb2805b00b406e8491029a134419e8359187e0b340d38d67100e015a0d3c2cd21f5053606e8491005a00c411e81a303620f0c0a680af01be0f620a6c121102e2afc55e835d138a2fcc5a5868d0026318432789cf00ce05344d98fd0829b037c3278121170e02d40a68e85045a0f544d681a6878706c4018823d03460374248802d00561f2408983d9078619940a6870b07e21a6c7a4414d82420f940a643f182261c2c34d821704360a8c0c28f8e87cb1f5c75d8f470a5a17643c58e0b0b550f66219836b153e2ec428643c3951e0d74009868d16962a2460489c50f92044c3e1812118c2019c40a8b870fae3b3405a814d135608b41ea864f034d06c6018823d03460374016848f06d606c45478a8906ba30245a58013102e205401b80e30f8a43ba0fbc92b00623a7447388eb176205844238788836300c411e81a30c9e0374016848f06d60484332865b0362264c4cd8c47157a205c40a87d703ee1b4c5358ecd0f8a044c0a641f781ba1244016823d0e161a6c71a8e9c836304845a58037136629a4369869d0e150376016823d0062068c06e865b0c9e0c0440b8abf157a0d745f981b1091e0e0c1e141b1939e181c53481b1198207dc75343c3805a1344018823d034603741808817157a2fcc24a892b0a2230fc45587630d36339c38590c51dd90c06018823d03461f2c3658495091e3a741c184d081bb037467d823c81bb00c405780eb086608f4016802b18ca077c0c4860f036a190c32386650bb22f3c87b8572805b08f401881a3005602b401680dd19f609ea06ec30119461994724869b015a03742ec8353222a07047468e0b0b590d4e2ec85490a9a183c079852b134a160c2d443018cca0d4a0e0c5d9200e269400781490eb9037633280ad01be0f94681808d038100b60168031015a08f40d18491134e0d6461f8433059a037455f8abd06ba2fcc724869b0c262c0406f8d670226056401d842720aa04644b540dd902a1f5c18880571acd00b601880ad047a068c0158d73098610a4246804d19460d64016404d830e1234214823d0062392434d8f4919f2076a016c187015a358c0fe8a18805700c430680dd015a00ac6b984c908520132015c03101ba02b411e81a3005619c40168c3f134e328c724864f0c2619943038a1114d229dc180894d0d560d4e07583e48603068c4d38511083612540d887cb102e330455f835d02b607de0f68158805b00c411e80dd0db202b401581a3090207e4016894d1bb6328c7248ccf0d36085c10a84550a22199468181d50383153476285d91d1906c63e588170cb62afc534807106ba3a9a016c1f9015a19c435b88b1042e085423380cd005a0b3408a8ca31c92193c3098a1114050376015803101ba30fc20e84c7116a06c408b812121aa1bdc4918741190e1c943b2850b1db106c606e8c3f116a131c24081f908ce00c411e81a3005610cc0d88217042a037c01681c1019a05644cd8abd15c23a720e0c0df006208f40d182cd0602355c24741b18ce206c435a88170cb6193c55f8a6906ba26ca06ec23d0062037449581c109220cf409081f7015e0dac06f850d099a2ec46f386b51e910cf626889a683ef12440158031047a068c19e87c90362044c7a48217043607dc0c2906f07850cf640b8565157e0d74327815901be19c432d8c6503be29a40c38185136641bc35a821683830374495823d0062068c01586710f96070440b865b0c9e12e455f41c18382134406e892b0f9600c411e81a306be4094608833d0aca09ea19ec11721aa0d4a0e0c031047a068c338802b01ba24ac19e80af01d61ad407380e101be1f2c09085650cb6193c534861900763d24306803118ca077c7cd8185038207dc1f682170a122b1219ec1210f96205c32d864f157e181c1ae868d02b2004c0f6c067204d037606e84950d6e3c7a06ec23d0062068c3068287099a389428884910f9603741ec80eb07062a8c03186f7100e14a206ec60d050e133428884910f96389411e8031034600ac33880dd0706199440b865b0c9e2afc534835d1d4e018c2ec81df07e20cf206ec60d050e133428889870d6a12443e5823d0062068c01586710c1602bc20d80e101ce04842b28c6503be08040cd8d9d07e23e6c06e865b0c9e29a45d386070c322afc4de8d59138a12d40f6822c81bb1b3c2bf8c5b01ba16fc2d6456580c6441a294c1df07e2316a25cc35d0c0e29a4753807100ce330479a896a87b312e4018402b80560f6225cc0af01d6144a1ecc805086e182c3068287072613344338511210e1252143c031175a43745de402b8056183411e80310db20a1c6678a8918122e340d14287806202b421b8495127a0a1c288402b886e183401886b50056125449e851107b202b42648d73030e210c0b0849287b317dc5d8402b8d6a) (q (ReplayFast.packedGroup 6 0x42c04f80d1102e2ad45ab85570ae6075428c817d0aea165a0eace8b0ae505f604f88010a9617342e886fd0dee04dc07940f780564244008802b06e21fcc01880ef0cca1792008c05b006200ac077801116c603dc70f85e9129a106a07bc02b00222d8c1bb843300b6013c3e4803109821f844098abf12f205a431d8175022e3ad4198802f1ab90046015801102d24242008c031005603bc02d804f0f92205c55a8ab317a205a407b84c10fc205f400881d50d361a9c35486a114d602040fbc8290fe9020628e87d08023013c3e4881715662f443f084c102fa2afc4bc8ab51a2e027c04080111c6e1b6432d89131906240c42b900283ab13043f086270f92205c5598bd102fa2adc48e8abf12f22ad45e08b5703aa1b6c0fb88cb11aa23bc23b865f11020ffc80141f7905a20bc53485cb02462da430c80ed0b3d075626087e10f92205c5598bd102fa2ad45e089fd1206215c66e84770cbe400a0b4c02b0062179408585e881ef00ac09e83652169020602787c9013e13043f0880f156a2afc5598d1713c625e45e8801102de38dc6418db301a60494091808106560be41388fc48103013c68b8c83013e0c6407b80070e1a26040408cf281ef094414e829b002e0fd43e88c65041a2bda069c7c90fc2203c55f8979156a0cbc1988c81015e09cc703870d0a461f42008c7e1022e3ad41978331015e31fc00882c104e60894003898101010346015843306ee430202dc169006200ac07781d506fa03dc06887e106e2130402780d30f9a1b6440988bd0c4e2ad455f8ab310aa214c68b897917a2240c02d865b14d207dc0918c7c83ef1f340fb86190f4603b472241f78f9a07dc15f844705f60cac17b80ed1d31016e01581d506e203dc068837d0fc200c4069804f0f9a204c5598bd1156a2d5c02d8b971d6a130434e85770b3a042c06f809f0ea907de4518aeb14da2a3450888330a4a3a1a0eac03100b600ac6c5893702162cca0b4c0d302d200ac0d9c377166505a6018802b021503de015836500b612542868d7301ee027c84e85e502e903de0158031211e042c49b405b805630fc219841d00b602444d0808501ee0d94261813505b23a4c1a540f78056016c4d080b1006203bc2198063187e10fc1fa80d102d21f8440a8abf13c62c14150824d01ed05a60b48030836327ac57841698346034e01585e91cf9016e015805b19ce034c663820d0366338a069c03100b61b0c0d1802b01a61b2c40b8ab317a22afc4bc89c501a21b640858c3f09060b5c1b2850109821f8448d8169022e1d520b4c32f057a119c0f1820303ed034e015805b0d6e30fc2418371020e05b406982411d69034e0158371090600c4151831080b730fc241802b0062034c0b482a30362142c5028031036227b4015850b126e016c3e6810902ee042c2f8405b806206c44f6893701a605a401580d1187e1174285843301de120c21f83f500b600ac10d903d02d9016e1518b2d03c6037c663810103fe00ec0ea81350696016c67141d5902a2afc4f189c5156a345c36c84c11226215c0ea81f7a02608d20eac1231f8a0a6c18c82f8836330fc0b484650906239a0b4cc3f090605a4281909e82d300ac61f8483042e042483580d1006206c40ea8e3b211e0df40b484c10fc21f3438d8ad1123507562198031005603bc4f6850b0f222cca0d8c02b187e120c10b810901be41ac21f843307ea034401880ef11ce119c4f68937057a1f3440b8ab5156e345c48e82f921c20bec127847b1456299c1c8885702d7220432d883c81a730fc241843f08660344018802b01de19c445881f9042e41ac06f810911ce27b449b85030f9a1b642338817057a2ad45598d1717a20be417d824f08f628ac514839115ca12fc42b89011c262412068c0d10d6e06c2068c02b091e07dc24a836506e224ac0d88ce701a2061c1018bb10a2230fc0ea88ab08ce3bb43d682e1001a034c52080310056042c2f240d18056123c1be803101de0ddc1b881b10d96205c55f89e306ca03446718c8b00c626841fa8c3f016210fc58240d18362339c24a892b0056190c32481b3198e08440688f551765034601581b119ce191c321848f0062131c5d881fd01b23ac4068816b0b9d06c6018802b036203ba0fbc495125600ac24786c30d0627e438b81690dda398c10d41b1892a07da0a6cabf157a0d745f980a9009903763d785cc815f0b0c3ed832e815305640ae807119810136327870b0da63f42016c11d02322d1a015c031047a068c015802d086e013405688051b7202bc2668bb109fa0a1c0c38a9110ca3194005800d19f2224c15c80a910860e0c5ae85710ade1c1c07d8586815f00b421b8031009a02b44028db9047a068c0d38511092212341c18dab05723b2c843404d805a10dc11e80310346037420d835f04f624f44028063187a207c02689a70a1a40943e58469182227643eb88130cb2193455a8abf17820d746958940809b00c411e802d086e037420d88050db202bc06f84a11ae613fc02640dd81ba037c0168437047a00c40a684a109a235cc36c848d009b061c0268c8b04222a3c0cd81e31845053606e802d086e00ac018823d0346269c0d380e101ce06c4307862d036a20142a1814c836b1f2c55c86a51eb61a7c4b58a69102e019c66f8ea6836303740168437134e03ac06f802b006218240c486c71d96) (ReplayFast.packedGroup 6 0x36e4067819706b20d943e583af00f2201c59d81f905c3037c55141f99802306a0cbc669003210d45c881f905c1033e33480190cce3a0c067410b910a219424940cf962222ac2158bb1083e033c77688850925015e1668c6d06a2015c13781171ace056c1858d8f132d006600c8669100a042c248827b032e34745c8833d11ca0b861b8821f1796266c5448abd071509ee269851082172e440cb8d1d0f96205c55e8bf3157e0d7433480190cce2d7432e865102161c2c353869f14d200ac03c826d1d4e17642c087b082172e440cb8d1d0f96205c55e8bf3157e0d7400c86670cba194433486cf0216273c0158a6900f23a9a00ccb91032e199c3348b5d1a3a00ac03c801918aa0b842c083dd0f962a8c06f827a87bb17640898e1685c3006468e8667005601e45c881970cd21dbc3bd83af06020b8213dcc550bb2160470b40199a3a199c01580791722065c32e86510fc2025469c8815157e0d7400c827b04da29a41edc69f0da23aca00cc079157e0d740ad811f0236278c25e84b70642006414e84090036258a0cbc3dd172219a468e866716ba0f6c24a893d005601e41f281970db20fc41ff841d1f910ffe49e8b5b06b23afa1f8c02b092a24f45ae88ad0f5e0fc4421884111ae35cc307850f0a920d641ff841d81d623721ffc5d9183617440a48d0287e32d743d788eb11261a6c6738bdb0c82045c2b343e5927a1f8404a88151baa31dc55984a11b0e3ccc5e8884316b6224c44a8bbe87bb19a45c886670ef62d741ed8495127a1ea44718843005614cc04a8d871ba90f6e49e88a707b2224c4218bb11ba90f6643388651106124a067c93d1a92033a1eacbdb1d66045c69843c3891a36aa1d8c3ed06a9042e40284d302150ebe3e58079126907e65c88667005607e410f8be5071743b44e78353847a2c4a13dcb910fc201e4333865d0ca219a41d7838b0812006440983c30f9221cc0898352803319743288abf157a0d744d88bf302ba056c13d811f0c0e29a44d68feb035200621d7cb910fc201e432e86510cd20ebc384887313d228b45648ad507620f0e40990ed222e1edc5a643b1956a2afc5598bc106ba25e45e8815d02b602cc1d888ff171e287c42c84788763226c44b9003059240ba1d7c0790fc2199c32e86510cd213a40898353157e2acc55e835d13622f445f9815d02b6240c482870b0166047c8018f5b12d60ff41ed8019803207321a9c4e921da445c6588c1b12061a6c60943018db21a9c66790e709d22f6c5478a890fba1f6418042e186b21cac29989b505c10c6626789a6860304641ae8c09084e43b44b342e1829639ba16cc7270a66050c2c685d684f71a7c7c9426d83fa038407382359fd6089630c806502b507f60ae815900de3faa0fcc65d0ca22afc55e835d17e607e44e78a6883f32d2c753801301c24492018c0ef054200c414f41b18cf229f20d1c247048a2e4c70040d380d23fd203acc49141100ae0d981b1009e0044599836506fa1f3406981c703fa07e411286a7045a08d44098ab5157e2af45ae8d1717822fcc3ca89cf0cba194411e8a6915de2b2403a802b02fe068c41d8a0b04a610ba11ac22d04da27d44f98bf315f6273c11a426d8fbe1f6c136827b15f63024822823d169909b63ef87db045a1f3430289cf151e2a245418c09208a25945a68ad3149621742a2826d00960a1c6419042850f03b40728b4684f708b411ac23d046905fe1c6817e847b19743288a6a846b1f6c35387cd15de3b340159045106a1ccc55a8abd16ae2fcc2cf85970e1603946cb410b8a2244845d6407595aa2bbc4bc89e300220fd4588843f02fe282c13884bb04da0cc40858125024601d430c417f849e11dc468817f05ed08b63f086d909d1089606981c703f207f4599837d009e06c43e68365092a0f7445785110fc2204c55e8bf31c921a6c106c88f11d507e60fe8b3306fa034c0e381b1027607e424a83dd115e375458881f104923d9c3648ffa83f32c9409d8b3306fa034c0e3804f03621f34353820d102e2ad45ab81f8841b003c10684d304471c0c653420d83de331c02786a706fa1f341b280110fc2204c55e8bf30e161b3c5bc8971099613f40df8707042d07f6599837d01a6071c02781b10f9a0d9440285050a1224f43f086a710262ad455e8b5717e6392409d8b2503f2331c00781ef194e085c10886231ecd07e62f2804f011215340b7857301be33d20e3c7ff1cf1034e02781b116660df43e683650366004420a81d51cf22d4443887e1075e2ad455f8ab313c625e45e881f9098208340fe811718fe0cc41978c8101a609cc1608fc51fe620c423b81c7076107f626087e10bca3db40fe420d89821f8403185ef05420a7c6798ee70162094c1398fc51a263be4111845083fb1794027816f1386331c373854d15ee15cc12985191d1107e65998e790a0a1794027813b0de62c947e98ca703e6003c2a6819483ab19a400841b186e2040a0d1c38f04da22940bec851119620ac449410385ae17946fc81030bde3bf20b4c40f0ca219745358815157e26c44c584f909f612a42518a0b074e0e940e68299008e245c4eb410b943e0a7a07bc871187503be2048e3e81a30664108403184a6381a008c031002227b40d188be80b706c4165402b8f96232c46a846f114900460b4801113f2016c015804f0d4e03dc3e5803101de))) (q (ReplayFast.packedGroup 6 0x1e404483af0256040c0b48a8f03521c2c353869d124a08f41d3d117169906a61d788170f92249488b86b882070ebc2a6803b001a1e543dc8bc3102605243eb879d0fb21e6c49286a7074e1c2c36785d70b1e19c430381a914c2262c08184f8835306a42ce80e912d504ae3348667007604ac45d8320874f2a145478b5717820d742ce88d11196109c07184730f0233c2190c009003219a40cb807901120ebc20781cb02d22a3c385869b0d4e1a7424e823d12a62d343a39117195a1caa0b4c3af06ba278c0ae842705c2038c4b3412b832e199c00c8009007602241d78079081e1974328870902d228cc51a8a3716ae0acc5e581a905c2056c2138619000e25ac534898f0e461b4c5e1812a82d31c2436781970cd2199c00c80090076022403c840f0a9a00347b284f90942040c54781690292205c3e483a7218a392464385d718f60c821d3c8170f9211a440a84a10d9e1f5c47d85d707ba393a190c6930b1d06a61d7800301c605744cb82b305c206a43dc857b0b390b8614f874d102906a64b28a1314d228fc33c846282d300640cb86670012103c03c808909f2040c5308f6508821c241d7865d0ca21a5c2548353178619e40b88a1302d228fc00180e308c505c63ef881482d301e44b28723135228244b581a9074e109c76781cc82070ebc1ae89e302b6057421380b30452001c4b5898f025637045e187228113002403c8019081e065c32e8651157e2af41ae89e313162fcc0ad815d084e3d9427c80b30c3211040038a69131e1a7438586d3025612a41908a09074a0a62004c1cb0cd2199c00c81970bca05a4004800d0112153409b85730f0e2dd43bd8b5d0a82103c305861f0c4a0654367810302e22afc55e898b17e63d9438584690d4e23aa0b8c817102a1f243eb88e10f5e1742081c6cf0bca05c440b88150f9224943f0835b020505c655f8abd13162fcc27c870b0d4e249408384b102e105a6333866916ea19a433381cb0f0e37ec2f2816905c205c45f88019081e065c257891714c628dc3698c0906a60ebe3e2881685c305a433380190cd21e1c20785e512a23ad417083af07fe15a42ea43ff803219a4333878705c20ffc3eb8019081e388a1ffc4b11d050ebe3678a631d3e12bc38142e18cce254475a85ef02d200640e586690f0e17940cb865d06b60b3c17084691eca28dc51c8c0917e61c2c36783230fae201c2998813222e21cc3968b9a86470d4415a85d50ece3f82170cdfb05c105a633381cb1bf619a43c381970d4e1a7424e83af07fe018c2f782e10032103c40b8abf13c6262c0b4832309f10ffe1d781cb032e1a9c24e8667003237ec3348787081e17940b88817157e262c27c891707fe12c438143af832e1a7411e81cb0d4e127433380191bf619a43c3840f0bca1f1421981711d9a388c25784b10e060eba219c1970d3a08f43dc87c5169a072c353849d0cce37ec334878700c617bc1708019081e0d4c68f8dc0885f210c41f8f8b15390ffe27c83af894212c469a883f15390b861ad8d548397072c1708cc70cce0b842f2819717221f3433480190396037c044854d0ae61e1c28c8b29081e0ebc55a8d4b16ae0ffc2cf42e185c2065c20e8b9087ff065c34e823d0f9a0ffc00c442987f23e920e5c1cb172234740cb87cd003219743288669081e0ebc20e8d4b07fe29ac439869d0e16412c54443ff902e2afc4c584fb09f211ac23884ad14150fc63bd8b5d0a6621221f2c0ed1df50f7663d8cfc87ab11d435384fb1ee2167a0e5c6670cd20b845ba86670bca072c0318197003219a43e68787075e352c1c1813d02dd0ebe3e6801908ea0e2e5f68f64870712c43f0914109f10b8633386690dc9083605f81f98cf22d120cbc6690cce065c2a68d03038715240fc41b5809e069475d82270a65065e0cb8019009e199c2ec86690f0e1dec5ae86970b0214cc80385d10292340c2e2800e832f065c00c86670bb219a43c3877b16ba103c2c081b50d9e3d9c7ef8c42836b16040d2880b0b9a052c3eb8e291d7506667b385ce832f199c0cb852f0a5a00640d2804f0bb219a43c38b5d0ac601e42c0811318361a6c1ea86cf10163eb40ee86970a65065e00c81a5009e199c2ec86690f0e2d740c9840f00f216042d585a701be044434d8d39193e153447d83d4832717643bd8b5d1d76160476485aa819f0ea441d40198032033c3348890819f19a400c841f175a2c44215843507ea033c6c381f1032e01e40c9869b036a08341088179033200240e1811702b6265c5e589af151207340cd8b7318e508360c9869b0cd2006421a819700f210ac0678d871b6e2c440f88b9101be05745e58a890e161b3c124814b03ba0e0c08641b5832619a400c8435032e01e40678b1103e2107c5d68b910d8e1b2431187c905c208420c9c669003210d40cb80790856033c6c38b1103e2107c5d683f51b3e085410b81790326037c0ae8997135e07340cd81dd197d042e4558ce702161c045d941978cce00aa067c6670056033c36c8669003210d403c8197036a083419ec69b1b5e1aea106c41f175a08320dac0cf0cd200642158b91044e35cc21a8079083e2eb458883f50cce0d648748056832f19a400c8b91044e10d403c8b110602065c16683591af5065e3348019086a01e45c886510f962a8c07080e70369033e3348019085610d45c886671762) (q (ReplayFast.packedGroup 6 0x2d6425f86f3073609b420284c9080e12fc1fa840316c6077c0d68399006631943e484ff073e0e740fd82fd1a2e27cc55a8afb098d07ee06f817b030a114c0fd44c984da1f241fa8405080612fc27f839b0992037c0758f9b0a0207bc2658eff09fa204c55a8bc1214a1a6c27444fd8fc205047ca44c984da1f2425f8407080a0e7c1d1839d073613f417e8d17156a204c37984c889fb140427e44c7a14a131c4094501897e1bca27ec26d0f920fd42028403080e12fc27f83a3073a0e6c2648813156a2f04852869b09f913fe0458f5689fb3e6c6b384e99cb60e840d68970899736a420dc145083513263e4875b098f1a6c38b892f0fc212e225fc3a3073a1a9c20687c90eb5106e09f8f9a881b09b4201840716b1102635387cb01d625ec17e426d873e0e8c1ce838d07360fd4008840d0812106c25e8d870ffe14546298d3f06be0ddc3e580eb05fa27d468b89f31336297c55a8afb03d21ffc37a826d09771a6c38b426d81d61f2c008859d11a61e8433f88a504da2bb220dc011081210341cd83f5097a1ffc20d8d7306be145220dc011081210345ac83f50022103425e87ff081212ec1bb851507362ec41ce839f08361f243f09131214912f6004801089770e741cf8011081a102405688050242144c3e580eb05fa371c0ac441b8d361a9c3ff841b097602b42838787002201ec3e480950d1a144c4ca80eb1ebd12ee3ff90888973052c3798da8896f147439c44b59b3601dc24ac4f709f6129c247c407171512362fc8f1c8907293c15987530539008e07680228903240c3a4890088f73cf423684731dc511e61fb84f888cb19944908b5488c71a9c3e5847501d6056401e845514c22a3c826859d199e185400b862f0419115601e89f713160bf417d84fb09ee0e7c00a80bd0be510de08b8159027910ce43284a116ee20221ffcce711d507e62148f0103f10ec62fe836921750e4e074852086a7400c5ce4235880a0fe45c5422587f23e0a0e5cef1157d033e26b8bf880ef11b42398b8a8013065c5c880770f92205c328865d019e29a41a9819700ee1a9c0048abf157a0d745f9870b14fa35fc07480e319820892067c19700ee1a9c5c887c9019e19ec60640cf832e01dc5c887c91816072c564819700ee1a9c5c887c90cd219743858679171a2ad45e08437019d072e0cb80770d4e2e443e480090cce19743288a4514d6072c4098ab5157a2d5c5f9870b0cf219ec2ce8597086e0e4a0e5c65d0ca229ac3388a4506a6065c03b86a708662e440e587d707621c2c4e786cf0cf219ec11a83ff09c2052c1ab83510bae26d42ad43ff832e01dc3538b910f920ffc30e843796ae2f042cb873311950ffe0cb80770d4e2e443e480090cce1974328881708ca2ad4032806f16ae149c0954235832e01dc5c887c904690ec63e48c0a872703a42934353832e01dc5c887c9003219741a9829910e6302c66743538f922fb214cc42903f208f6236897280ef19a433380770f0d07e621484f71f2e13ea081c35717ea35a2044c357166214ca03bc1030ca2197403b8a69047a00640048b91032e103c03c81f90f721f644098abf01120d744f1898b136610a47b284f90086129c788829883f3040c328865d00ee29a45c8819708c6445c1d78964820701dc5c886690cce065c3c3877b16ba0ffc23183af06a6229c233843680ef199c334876f001219a433380771a661b940e581970d3a00640048b91020619a433386d107261c2c5ed8a8f1ace127408b89e316ba35ac0fc83570942103c53141f9936a31546b5835506260d5c137824d081e0a6203bc6690cce07e43bd8076864325dc60241f986422e4433481970726249447181f91a390e4e34e86d10c5101de39581cb064219a42998393124a238c5ad8a2303f2135c4338076872719a43338019039626d43da810308aa0c840cb869d08661b443858a8f1316298c27d84a1096611a40a588e906aa0a3c1d88ce6851f0e4c1478cbc88ab103c3c343b18c123d9c0a585f90baa0d545fc828f10d20ec2190c3210cd2199c3b743218cd220fc0cb869d0e561e5422a88a711721b443858a8f06ba278c00c80091722199c33483210f0d1156334883f0e561e5433888410c1e065c34e801900122e4433384670da21c2c547835d13c61e1c4468321881e01e422a8320876316e42da864b07d20ec2233cebb124a3aaa11acb9108c6205a0fec1fd01d2038c11a44338cd2199c219878688cb205c55a8abf157a2d5c1ae8bf302b6057408d811f01d225ac52386070a4e1a74095443387fe00645c8843300120e1c3338549086f07e400480790032103c5c881cb0cd2199c0cb8b5d136a118c40b8313049a0a841598815086e28d427c4463801201e400c840f157e02241ae89e308ab056c228c043053d10de3e48313049a0a844f0899b17e605742ca8ce70e16323447d8924886700640048b91039619a4333878716ba103c03c81f907fe0c54188824d136a0a844f082b313362adc51a815b102a0c9c27c43ff8206072c6b342a580c60b3c15a8351054a1284187830d01be11a465a43dd8b1e33f46ad41f9839611a424e819717221f241c580188353050c15a40cf9196033c46841038cce19a45ba86670cd2040c3c3412b82561c2a0b4c533056904ae2cf859701d2038c0fc41038032002401d86690cce065c32e8651081e) (ReplayFast.packedGroup 6 0x77a006c1a50a8a163c177800d08ae169e2fb8f8b03c90036177858f034a15141c3800d0d7611a4238846b0b0e1a140c48f6721063e5425087e11c4620547a383f7157e047c08d8a0906ba3632006c6bb093a044c18a85871cb6085c1888187030a00340f882e50e4e09aa2ccc93b1cf5163e17786bb0296349c2c38b71091210940d684db0b13311434745878436085468181f1035640aa022cffb1b790006000807d0a8a305c27b8043008a28d41598a4f053a158439b8615173d16163ee8a0913a6145413f873105390bbe177804e8af7420c6d484311d9515de05e80b305f5031605c80c505f50bbe17785658d8235b229cc92f21a10bbe03e81a50a8a14e42b287cb102e2a8c55f82ef01ce0d744c583f70806056c16485c08acb15140d285650ae3044c2b880a7090a07c40ddc1bb1802085a2b8c1130ade07746c98185035e08dc60082128adf044c3818f951f42125c19a45658cb219343f084b1102a388c55f8ab307ee100c4c58bd12006263480889028a731594381814b09c201f40d2855b0f962a8c7ca82230ac636a484180df201e003c42285390c55159e1598a4f21e20a7401085608acb06942a2864d0cb2156c3e58475102e2ad47db8abe8ab7156c2b1c14b0d8e349c6008f6712de10c46d4455b8226349c109900f185a086c0f8800f0742029c0d68d928aab039c0164545802219ac287c4bd2221015e28783f500ae2c422a1c2711b3114ee06f8d388a53413c292cabf102d148e1ab8fec8a43104c60e42278bb2013c3c38b5d0b0216ac29785630382174411381dc8677411c88b833a8a2b1f643ee8964855b218c4328554851f201c1ab828f187a0b3c15682b4851f201c067843906ae141c1478bae8a17359c24b8314851f0d5c12f86370576424c1474507850616ec15a450390e623dc30b88ce8a032e147e041e58c7e346c54e406b84e601ac14f41a1846208ac0d086de8097012c4b586550af20792277c6f120e913a600883f5082a201428844d98ffe14ea25fd0ed02e21c8c249c7db1029116e4c590eb06ba262c0ac815d1dba0b2408d811f1535063e208840f07ea249422d88a91156119439d883f0e7e1cf443288670c1e0e640c7862b11b60f1a22dc411124a0fd4755848b10c6219c249883f1082210c395860f07321bdc2c48c8708b61ed2249c41107ea122c43389251d56124a245c9251d56224c4458b4288cb229c3958759124a224c39d884110861c82206c9251d5610261ec8ce709150f2e27784ad094e0a841d28a08866724fc48f433192760cc473b896f18ca183c35788410c56224c2b6873d0f190cc630686e906650b4e0d280eb02ba2fec03e8fa28193069407587cb0d4e11d413680091b9203240ac815d007a0b4c20488d5002a0a5c57d897f14ba383a169c87f16b201f45fd40c988ea1f2c4ca8bcb1a2e2f0451b8a891b66235446884f70e16185c33d83cb0c5e2832020c00900821034008404180820cc400886a704da0fd42328a8f0e161b3c5ac83f7097e128425184af069e265c15980c881f719f430340c9a24203ec1d080c903e206ec1238217042206ac0c2818905a6003a064d12110f60e6434c8e5b030e018c38380c90422003c0f98e7f1752183a25fc3f500821a9c0088465151e2d643858afd04da12fc21f846d059228dc5e58427178a18bc34c806302b63fac5ba8a7f158e1964371867b171d12fe00883f500821a9c2328a8f16b20fdc38586cf04da0d3c4cb8bcb056628dc27b8469097e03ec2748ecb18ca077c34c8185035606bc26c800f1cb60b4e30782d30d12315a274c3f50d4e004438586cf07ee12fc07d84690c5e018c5fd814f0a0219c4013896f1916084410d860f035606b40f88621001e0e6473f83c6804f009c265c1dd1f2912fe31789cf0a0103ee32280fb1f2a076a232c01104da0d744c582c90a0e0d3e5048bdd084e3fac4d942c988da1d12020c331002209b405684b1059211b41a78a8f06ba0104008826d16ea0e3c3e78b58871f230c1c9815902ba046c069404186ba10441fd836f141628244f3804102363fac5aa80e918910d3e008850308220dbc23242c9802212c419886a704da13dc5198a3114722d5c5e08be117a22fcc385862f0da20b241a790030cb23f521a7c3f5119e142c415887f22590cc600886a704da132c274870b0c5e12fc25889210da213dc5198a3116ae2f045f08bd105922dd432c887320062b245c742c98c5e0e3c1e683d10a16225c47983310656046c08f834f059227945088a6d0c2a03a42cc450b919e234447f86170e5e1ef486944e9802209b4547835d131613dc25184a914162824274815b02b2038c0698bfa89d3004408d8feb01d231245fd44cb8022132c136846d09de13a44968503151e0d742858a0b12ee282450e89e70832209c020450b802213a4283c3f716b1140e00884690d4e0fd4385862f0d9e1b4428083f709fe359c72d8f9b001607bc4b8814104223dec0c486868a03004403b90d70c0d13a600884cb07ea10441fd80770cb6193c67d81df0d32181c0d78b531c95132e05684bf881a24b2020c35d12f2056c0ac80e901c62d1c02090fc881b19945fd426d897e09b209ac13515e909b6136840d0f92101c0fd839d07360fd426584c9125d132e3e484c7099312cc5b644c78de21c5c3738865170507ee1368403080e)))) (q (q (ReplayFast.packedGroup 6 0x1df400d81b50bb60d5c28381110d822a62152c009034a006c15285870f96000440b805b8f9611d455a8abf157a345c5e0898b17e613ec27b89cf095612945ee839f07460bdc17e88cd18be03843d1805a8b0f1f2c23a84c8854b00241524585822605240a1800f04c2148a152c0010efa0d5c00d81b50b0a30f40a182a48b0b00042c28439051e05240a18f9a8b0b00043b881a48037006c02743c58f961fbc1e28db28ae30fec5f545638a2a282226dc4db10251516403814b019d13b624c8c1489b72afc232c35d08aa05621dec66b1b89006e2a2801b0ac90cd637a8421035a137c1238793196d006e00486650035009e0d684df03be322c2c287928037009c0008439066a006c0d284570e0615c41c283bd194e30f47659083028e3e6a1dec4390ac6137c7c5818708ca22da19ac3350ac90eee37a8f9484630eec61e8c2d027e0ef40c48230877732dc71c82130312393219ac0090cca0eea140c14b0742125c14084db066a3f047be875f09d90eee1dd80268ac73004107896e877700046938563077611960458de518790eee00084391a4e25bc0a58ecb03ae3d9c30781ab1b5215ec2bf83bb1c09009e2b280090b0e069401386bb003600047d3808b035632bc22b8f8b08c9161e01386bb00020024280cfa7011606ac65782f103e206ee2b78698804f15943328009034a006c0dd87cb0b5e16e400084390e061404600896f004e16ea280c5010b0d16ee27f81df1a06396c0d78c008b7334943f091408b5f19940048d270ac6161a0ddc1bb0ac9143e10b81ef187a16ba0ddc0090cca06ea280c7030d0a3e520ddc001087206ec28081a50036115a280c6650002044c287814b0a01143e1ab8ba48037006c28785b58cd60042287c50f0037006c2b245af842e16a42108cb68b5b10e427f42f3979630240ae82f3102d006e332801a8b53085c10d81f11e7d15be210842d07310bc62fc8145197d06ee0dd81ef1a4506ee08981ba803711a4000801b001210e4178401b88d2000423a801b0012044c21c8fa10ade156e0c281dc803711d400d8009034a16dc2ad401b8cca006a23ec7db0fbe1c8a00dc009003511361fc839d12ee1134514904708f911361fc839d046a25dc3918a290f8e11f200dc01b00020fd423482f18d7613fc7d3401b873a11a4000847508da002408983f5034a2f747d083c90312061c0c283991ece07740f88f4b1f2a3dec3b84001809e16a4226801b0a8a000420881a500fa3ddc27d8037146a28dc1598c0905420bc440b45a9809e113400d8545000210440d2807d08f22afc40a88170f2e09fc0ae8c9f132e12ac25282b305420b841d2873118a116160c48f588aa31f8472e44658e061aec342824b1f2a06ac681821a889b006c2268464890724a486844658d7e35b2226c6650001006e02785450002069400d846908ea1994089866b0d82120a059cfcd1501006e03e84111eee1e1451a8a3705662f2c60482a1053e318440b90ed05c2006c02180b3221509de10d8e5b0312061c0a282319b7a36a2000c001009d00364c884648003003403e8545046209dc55f8001024212bc60b4277846209dc0068545131613dc25084b303c900061188277001a0eac0d28545102a205c3cb807d09662f1c3ee8c17006e000408c90450aa108c613b800d00fa06942a28479157e205440b87d704fe05745e58a3704621f84257818f09f108c62a2800d00fa09dc23c8abf08d208c435f893b11d621042ed844c88f30d744c5815d06a600dc238846b1d4e2822118c277001a01f40d28545102a205c13f815d1326265c5e58c4717a20acc51b8a8904620eae2fb84d703c908c61a9807d09661b6472484f90012193432c8403075608c408e858520be111c56a8b9c8757111433b8a0c86a712ac23c427f85e600da13bc1a50a8a003403e82770b520eac13f8fdd1eca28d451b82b3179630247178c61102e006c08c811d0f962e1a13fc1a50a8a003403e82770b520d4c36083ab08da11cc504827f0b5a2afc1ae89e318c20574717801b198116b60d290ed0a2a176c73945a98d1a0484257899b182e2af403b84be8757151400683530b520eac55f898b0b5a13da1d5c5a906a6151400683ab0b5b12cc8a445a986a61b042a2846908ea044c241c21b03122cba1a9c1a50a8a00341a985a9090620522d4c277157e2af41ae898b17e6318487584f70452129457c870a890706942a2827700fa205c87687cb0f6e0eac2528483080643ac4ba8a35146e0acc5e582a105c2318400d8567805a2d32241c07d14122e2c4e489650e9a1d2c2b38a87139e18f21d5c1a50a8a205c3db87cb21da09dc03e8c1709ee32d408c811d146a2e1c159801b003a0a7424183aa86a709dc236847306a628242d4827f93a601f440a8edf157e2adc1ae89e304fe318213bc07d09560fdc27c8c9f146a28dc1598bcb18120a8414f8c61102e43b4170801b04ee046488545a988e611b423a807d00ee28245058ab113a627242d48abf156e0d744f18c6102ba09fe08e8cc10036007414e848304fd16a603e881721da1edc3f3874d0e96159c54389cf21010d4e25986d90b520fdc03b83531f523aca2d4c4f914c628dc4648bcc86a71f643ee847300ee2b5c39190ed1566193432c8bd106a5003600680090ac90036006804e8b1f3f1438c42ef9cb6085c04281f1014e) (q (ReplayFast.packedGroup 6 0x1cac00785b10c4615a413344c9834a013c00085d91f5a16ac295852f1ece025480b8f670002152479d8eac897f4424000854d011e176475786f70dfa11de554860e88b714ac2d5444f8b9e00042a6808f0bb2013c2b987730a5631540568f66889705240568146860f00042ec804f0ad616ac295852f0a5a14cc0568f6703ba173c2a5854d089d06660008199221206640c98113060700042ec8fad03cf1bdc37e8c010896183a0ccc04f034a066404a81930226079c00085d91c2d066600481988503104c2db41e7800239420e1c4971749066608980010326066438191091f5906660cc81b58002207c00881a508ae16dc23483f50b7506660c980010bb2039c0a5828110423004280419380022aaa073c307097a039c0274027884a009a073c1e7033206d40c981a50386079c09084af08ea1f2c6548cc3182e372451b80e718120c0c25f806712d50c1e00085d903323b920c9c307033200045ae81930ff6160429585a519423eb2183c0010226306a0f3c0010bb20664772819903ce1c0c00085d916ba1fec2c085cd044f152460041e78332169c0f387cb08ea0c0c0d281c308ee037c22d852483cf002400085d909b1066602781990022070c0568019060d066602781c3015a12c40d284c90fc200042ec81990d5a1afc3798aa518ea051c0ee8317022217120ccc1c3015a069426481991dde115a0ccc0090002176426481a50332044411381e70a5614bc2d08f6703ba003c500854b089d132602784c900220c0c03c81c3034a1f8429d84768993070c25884c9015a000418184db1836340c0ccc0010331136e0008079081e453c64f44d9983604440ccc147011a15345528aa90331132600085d888ef000460d41c38002070c2f68b5d0b02315489d8e091fcd113623b846f1415070e00481c287af0d4c27b90eb1efd070e00090e9000202dc000830303860eae00085d9222a0702183c00109b10c0e000878685ff335c0c281ad0a69079e00085d903cd06a623a87cb09b502de7628d0280eb21c4289400180ea02dc00085b4816f000488840b59d82040a03ac4bd00030004027401b9ad62eba000c1a50036000404a81a88003069405a8001003601d417980b705fd0bce25982f280eb000405b81a5016a006c13f8abf102e01d417fc665154d09fe235847106ba262c7c28a0914163a9c79b80d280eb00042358471016e069405a801b04fe1f1c3dd82ff157e0d744c581591f0a046403a42ff896611ac238833b074e2e2c7c283fb146e327c5e58073006f00b40ac4001816a19ac05b801b006e00041ab81a5016a0bfc2348499090e413c1cc856f157e304440a87d70756135c1a689d9060630f41838ed6875711a41ab84b3178e1de4031811705760c0c15a42ff800206940b48d52854b10b47c4416985060d5c0a482a50ade0b346b28168854b0524045828306ae3b1c15d8e210a661cac12f8ec1056a154c166906100c102de05b81a983521bc40f2c6c1164d06a633280b4816f02d40d289310cca39ea05ac1a5003606a404a80b5016e06d649285f71a3625f431f8b6e816f12bc090847509ee305c51b858505fd02d600d81a9034a025405a897d1a3617dc49280370c7e079466184690a9e2494432890717c6239a05ac01b035212bc09081a5016a01ec60b815b08da2f2c4cd8a37157a13e411a84be816b006c0d484af0242069404a8001036a330c27b8c17229228c40348073188e2f845c380b7016a0cbc1948c9b04561f7c36b83d71e5906d600d81a9095e04840d28095000211b42399149036a056c4c98bcb188e2f8451b8a89122e273c5ee83cd079e0ca4119822b0dae196487141f9925e36ea0dac47308da06a40d281f9157e06d440b41f980e601a400d81a9095e0484000835d12f2262c0ac8917170e2f741e680b7065106d60d2801b03f22d2c5e58a89139e19340da41f9919201cc034801b034a2e1c05a89bf0da61b5c0dad01f226906a600d82a5075612cc0d481a5036a01ec0fc8abf208e11342648bc7182e1f1c07384ec83f30d744c5815b02ba15540fc444d88d601ec00d84b3034a205c40a827f0fba113464f4587805a056a0dac1a9034a006c25981b505e713dc2648a370f8e1eec6048587074d06d61528599035211ac238801b09660a9436c81b505e62afc5598abd06ba262c5e88bf31d4e13e47248a7914120f4432c879f0d550bce0da81a9054a069400d800105e6266c0ae827f102d0bce82386d908d611c42598b09147213e45ee83d1079e241448088170db21f1c28a82f315da270454488a3045e19dc72441b580361b640d4846b08e212cc0008073036a2afc5598abd138a262c5e88bf309f239245ee83d1079e193432c8901046619d46608a68836b069440b81a50352411c039801b0db211ac23882a5000209fc3e381b51336148e0ac84ed805a0e9a0dac4b3161228e427c8bdd07a20f3c48287dd169a00b42d9815883530a9400084ed06ae006c3be81b50a0e04446a98cd1073230442918261060606a4007450786ae0e7e0a48506854b0a940d2801b073e11d43e584c92291161e2c28bc70aaa305a2c2c07301a600b407087788747129427b401d896601ec40b8aa3157e2acc55b835d13162f44527815b044a0a6427b811d005a292c239801d0ac21954330854720061f743a788fe873f0a9400085850002) (ReplayFast.packedGroup 6 0x16d45ac40b38002023c07580fd016604fc0d2841d1652018c03d8abf02a60d740ac8117041639642fc41a5800202cc07e808f16522afc1ae80d702a607b209fc001016603f40478b29157e0d7406b81530cca07b2059c00101fa023c07580f71652054c55a8b57016604fc15c80fd011e03dc0a986651c7232dc3738e3d0426069437481851262277c7ca413f800203f40478b29156a2d5c07b815301d606a4059c0b3209a157c20e40b38b5a02cc2fc813e83531994000808f01fa2ca455f898b156a2f0407b815308ea1f340d484a109c213cc49881e48353023c07e80f702a606a411881a51262201a07ec36301fa334a128c363127e33ba07ecb590cca00045ac8363011e164433580fd08ea24540758231094217e465a818700c62aec71c846084633d3c09f42278002104c075847501c1082e0f38227041606da113c6cf19ce0cf40d78284836f396c2d481b70116077a105cb71091206b42c441ed8d86143c24d85f909fe04fa0f3c2491eba15ea059c5ad030e3e6c4b780b283cb06941fd869b22461b9a0e0c6f3087904fe0d48f9b027e07bc6168ec3049106d662c8159196e256a0d4c6bd1b7a106c84141a58462143a0c9c0010f9a03ac232841c82f325bc67341538002023c2b784d516522afc4c58f4508d2044e0f88112822311c408841139cc20842087c93b0d863e1a084cb2900010416361821681fb000404784750f9603ac2b784d51e8a28cc51b8d1717960bec15e80fd0ff20d4207ec001011e03ac79c40f78f96039e55080d681c301ec4ba40d7800201ec6d140b38dce30b2047c08f06ae43e4754826304c2277c2998fc0811f023c06b82cd16820c62047c001011e1f241ab80b30eae035c4da8baf0e56038459840d786ae0c3c13082a713be035c1a540e1902e2afc4c5914708d21d5c1ab852105ce098c18782cf068a30f415d40b386ae02cc18a825f04c2277c7e040b3892e000404787c9102e2afc4c5914708d20d5c7e089df027e09841d0830f182226d415d8baf0a4230f2047cbdf06ae3e42046c26f06a901564298d0e809f2334418825a8003015436080010bda1c54612808d034a039c00080550bda023c681854d0212038407b844b060a1b043b68d6d0e2a013c367911d00a22d444868e79002201e420a80fd0226037c6b885050a120d5415e82a305c6085421f8179021e203c5ec8abf15662adc4d88bd1123a041432b89090ea202ca087c0790fb21f7408289f1132e0be40a9825304a2159a082c9af0566073414f80ef192503860d2808d011e044c084838901ce0004681854d01fa0154360911d191e014408286f3009e1db46128d70811f041402a86c1000217b45748d90811b000404680e11a06023c00080550bda36442a68aa8809f015402780ad0de10236046800101c20424681854d021e3abc0569108821f000402a85ed0a9a05240c985ce820b01540f240e180aa1b0402a800116c102362b280558012013c0d2801101c22afc40a88170fae023402a40b7815229a202ac0550f9600042ec80b7021e04140e0408d834a039c02a80b701c22afc40a9045011a3bcc23e8a3717962d2c00981ed0d19043e000852f021e18d2070c0e7016e1044046805506ba262c1a98cc509f63544252847108f2282c504807100ce2d1c07080a8820b00042a4854d1a061b12046c009034a004407380b7082206d42db80010bb21c0c0828d030a9a051c04683ab0b9d041600085d90022069402a80b701ce06a40ee852f030a18d408288170d762afc4c58d508353069400880e7016e10440da85b70e0606a47ca8104836b052c00085d9016e349c0d48e75020a340c0d58ec50a9a01841a48aa9194906a600881a500aa02dc0738c010d963dbc2508338820b004407380011cea30b410d8f2317420ecc21d40b7809e002408280b70022064c00080ad035206d425f8d02836b1aec0da41a981ce196c3278055034a11d46548a37147230245f989cf174d02de0048193000206a4403820b016e079a105cd79044e3aba0f3c0010bb2079a0d4c193000217640828055034a039c6518e490d3606d46818ec50a9a05242274105801206a41488001103e340c0d58caf1f16338c0ff820b020a3c32148c1a90e06064c00091090002176475785d30a920774600911e836b00042b541a9836a06a4000836105210c0e6cd849484cf08ec67141a98002064c13380df0bb2052c41087b1034a015400883031a7206a45f183070002206c29943078296064c00085d918d50c0e13380010fae02da133c0010bb21ec40a583070ba6116c7b341999f0a01dc088819780ee0e8c5c54111880e13ea07fc357227901560d280e7000217640cc8055022203fc2a68197011a0eac74680010a9a099c18143ab8002176456f4303800217642e685d10dee1bf4647847684cf00042a6804f0bb2112c2e885a304ce15ca02ac199000201541818c671d750c0e0d280e70002176418385830b863a34133c00109b5015618182670b0615fc2c083ab09b200042ec852b0a5e14b4307800f0e561bf443585d500aa192a26cc30304ce160c07380010bb22cd2264c74915590c0e18183ab833213242c18267034a013c26c809500120eaa26cc0010bb213642b984db8012269226cc0010bb214ac2978f6703ba1752133c5830afe160400085d90a92152c2a685370c1e))) (q (ReplayFast.packedGroup 6 0x9e430480f31c7a0a0c2b78773056e31545f445c189662f2c51b84f907ea31942ddc18904f116e625984131cbe327c51b806f179630240ac9117005a16ce40b85b188660eac5a645af86d6070c6c345ab892a29a22d3c4bd16a116960ae8aa31a72265c4cd843307560acc55e82e11559168e36c8e9a8b43252c5aa459f8bc221e22cec41109660ce46628c9f1c4610cc1d58a3700e21f745e580371699166e4b585948b331abc43c434586ae0d122cbcb8b0b2b205440b843308f912661ab84a109ae267472f84990683097c1a082a4868b30441a28d65093243921a0c3570681164e49b85918bc236fa2c4c7a505950006648800084db09b400041fb83f60002020c04100010ebe1d7800088c7118c000422d845a00021c9c39300010a1e1438000869f0d3c000438f871e00021eec3dd0001008e0118000896f12dc00043d587aa0002025c04b000102060408000883b107400043e587ca0002180c3010001161654b8000804b0094000458391fa00022c0c5c9000115fe5c680008af334ec000456b921e00022b4d0e100010c6e18d80008183030400045658c3600022aacdcd0001154e58780008a9f2364000454b91be0002162c2c5000115064e180008a7735d40004427884e000229bce37000114d664e80008a5f2fbc000452d93660002295cccf00010cb619680008a43320c000451f9b46000228ecdaf0001146e52c80008a1f180400045098d9a000208ac115000106560ca80008a0b321400045018fda0002075c0eb000113f62ca800089b7164c00044d98d52000225fc51b00011256351800088f31a8400044778d3a0002072c0e5000111962bc800081c7038c000445b8a3a0002076c0ed000103a60748000889f147c000443d8d4e000221ac7d3000110ce3e2800088371ef400043c38f8200021d5c7b900010e8e3e6800086f3165c000436f8b3600021aac59f00010d2e2ce800086932da4000433d8a82000219ac7c9000108c643e8900819b033449f83350dea179c1184335819a1b0c49f808f01be0cd42588d4f06321c5a19ac0cd06c6334a18cc6c31b7a08140c4847f05220f8a066c0cd03fb24cc45f40cd819a023c06f84b11a9e07f403181e108b107f604780df019a12c46a781b708ea1f2c2f381fd0632045c103c6f310f2372c1039020863312c40ab899517962f0451b88d510fe13ca0fec69b10f106de04780df0962353c0868d6703561bcc0d281dd027f3d2c2b740cd827e089c06685f9085a052c3fc86f30bce06942ea81ab035e2d9a066c13f044e0d8c04781b702961fe47a78351019a3e6a0dbc13f044e10b425c413f811e04346b389df1895023e05180110032023a095c7ff0e2d023e00080a3002201ec04780b1025610d43ff8c530f9a368c4cd86f3157a204c3eb87e109a609ec1e18c5a8257028c2da40b186f221dc3c740a38162023c05181fd060e2a2409f846902560fd418c870b00121b3c0db84ff19ce3e6c0d78970863304fc09583f5014611a434d8009036d04ae058808f014607f41838a37151204fc332846909f212c40048439036e1a6c18c40b18002023c05181fd060e2a2409f866508d21f24353870b0012193432c86cf087213fc0db8f9b016207bc10884fd0312204c3668ab5157e19c45ab835d11862da4095413f8002023c05181fd060e2a2451b8665059a13dc27d84b109460fd418c813f093a2dc43e6802722860b9a18cc92509421c2c00486cf2242082c5d7877d114e10ca09fc001011e07f41838a3709f60fd427b84a30d3606dc03d8405046a0b9c3e28595027d0c1e0008bcb18122f341c787c516250b3600087c9059a2db2182c00108d611c45798bcb146e13e40048bdc83fb07f45ac420b96e2339c2d441fd8cca028a0bdc00100f6327c11a82e70f8a04fe23e8d388147000410580a3011e05ec25084b10952128c08787c9060a11d4239813f03fa2822182c0a30416023c0bd82cd894612a400087c9179a28dc27d81fb05ce2f720bdc0010146082c1668469021e11b423987c9011e2f3451b84f907ea0b9c0bd81a485cf1acc0fec001154207f2166c20b021e000405187c916d9082e04782cd09620b9c335820a85cf000404782cd094612a405187c9102e2afc1ae82e708e60e3c50542e78002028c0478817157e0d7455a8d17059a12a425884a10a4204fc07582fb11660c740ab807308b20e6c386413f81fa15bc09f42e38002262c1ae838f1e850a2600084f91c4628dc5e58c09071e0a22166c0a3011e0b34361866b0a1e2dc421081ad03490b3600086f30f92205c55a8abf1a2e262c72f82cd08d205ec0d289710ade30f477b8f4a859b000427983f5034a06bc0d681a90dce03ac1c282fd049a0f0461e81cf18590a460f8856e827f0cd40d4813f1b4a3e2a051c0a3050b179c19942318d861c4a105c6c30a1e0cd45b840a381462d620f6c9431e05028e05181e592663c0a051c0010146089c23a80eb011e12c42f386f31c6606941fa856f085a13cc7a58459146e2f2c7bc40a38cd6028a0a9c0010a3a146c5b240a38352028c0a981a4835306b41d0817a834b1bcc4b88c3d196e3992051c0fd0ade04fc0d686990f26028c6de415386de15bc5c99102827f03f41d0839902f6369207ec48503e205ec23f8246816724cc627408f811e02cc00080fd0f9a00440758d6e81fb) (q (ReplayFast.packedGroup 6 0x193c114865b0e162d7c23b80b6807f03ac00185a70b8204445058327151e0d740548b5e802f000c4a386c3002724fc38d40038b4e0584001808901062ad455f8d1716ae0d744e2898b1f1a03e472f84f9198a13dc1fa8407103e11a400b8321088a08ec090822b16961a34009803f01c625fa07cc5a702c2000c0418abf13163e341ae8ab516ae345c04484a1095e03e4004845481f303ac1d18159063a0bec23880168107022400181610b4e090c07c8009091e28cc51b8a391a2e2f2c5f983270e060ea4041849d08aa0c944b88f9c8107090c4c280eb0746147c0ac8813067200f4041831f002a0be2247c5a702c2000c12180f9001202247c684f9198a13dc1fa8407103e11a405a8321088a123c11dc3a904761152247c121064e2a3c1ae89c516961a34115803f07250c9e327865b14d611dc86440b5874611ac82280b481f3022400181610b4e1284257800908aa03ac1d180f9102628dc1938cea88ab127422a40f9894612a41d1904501f2204c27d848f08f9115611189a50752099c67383e7835e338a1d4c703030a132a121c81708662c4a07cc4a309520e8c8228471016b03e4409408980061f8486d8003015a169c0b084b100123e3427c8cc509ee0fd4203881f1a5e2ad455f8d1716ae0d741d4801781d60e8c235851f02b2282c504811b14a63fac00b801506aa0dbc17c84771b29000e044800309c215bc1814003800602240b085a70012090c05a8abf1316366c27c8cc509ee0fd4203881f07530c8421f86988677052c6d440b58486169c0b080890006002424e85b3016a104469382670d36298c32d887284cf33dc10d89a51a02359a05ac81f016a07842fc42438112169c0b080030012255424e84a104ce28d451b891d181202d4208814b1ede205467388f9048623aa133c5a7095a129c250808902c2000c004849d016a104427d814b1a4e3dbc1908ce7073633dc10a8da9134a099a11dc32503ad02d672880b48007000c118ca3718120422001c3a301d602242d382311cbe0ce427c84f707f6101c2358a091716260c11d8abf06ba05640ae803d0006020a11dc33b09c20c0a118c0eb0112169c250856f0b3605640ae811700c608c41a386c903b206246718ba11b522dc411d8214868f3d648414231807a0e8c6cd84a704622ad455f8d1716ae11542388a091416260c521800301062d1c05e80bf0ad21592001c0030b110c0e381814b210607646d442319b36129c19d8303029b11c45c5408982c2053407482311982022451c8bf30683193c2d540898462045c1d4814d01d6127406f856f0b4e33142eb881f011210fc1f342318752053407580e901c615bc0b085a70462056c1a38a3917e60d0419c852d0b950d0624e8340868f0ea40a680eb093a03a4071856f0b4e33141a0c97f0076040a118c3a9029a03ac24e80df0ade05842d3899317962f4451b84f9198a13dc2eb881f06ae111c59882311006172426b8341068e0a921d4c14d01d205841d48a3917e6193c2648cc10b5513261d48a3917e628dc60485a702c2053407584c9096612842e4852d102e172e27e804c8753169c25284ab096612840a680eb01d2173408e8cc1005a172489c8f8113aa10442e783a9074a172a2e6c5a7029a03ac26484a5095612cc250815b0b921044296806709f644e41c983a9074a27542e685cb957e2adc4f1891d19320a6a264c4a5095612cc25089971796266c48e8a37157a132224cc4fd102d05362b781610b4e12640ac815d022e018c0a685cb0bb613e466285d707ea10fc1a283e787ce0d021a2c3570a660d1476343e786ae02d427383e719120ad22edc5a702c215bc24c815902ba05342e58063022e28e45f9864f0bb243541a080a90b57013423b85aa868312741ab85c90682033a2ecca3917e6193c51b8c091c9216cc32d847714d5175e7c284f909ee101c19045cb823204741d1833912fe005c00a85cb08d63cc427b45cb8746172c2e08a331a2e2d5c17c836f06aa11dc82b45c19f0a40d47c0414d8b4e058424c815902ba128425984ab094a43542e080b5082202a42139139005a053440b88150b621d343a485cf146a0acc48e829b075a22022e7cf81074a17320a6c14d08ee12546e745cd8822132440b881515c616c44f1874d0535170611484a50b96170451c8bf30c9e1c2c32d847714d1172e08c8cc10b13005c00a85888b8344e42388f808b130e8c4f38109156a345c5ab82f90b120dba24cc1610b4e264c5e5899b17a228dc55e8f850b8213e466284f7080e04241908447046212642e4c807016908c636c82308b83169c5e58a371f0a266c55e8997123a128425984a50b36132640380b508220ebc27d8815102e0c841d483ab099222022cdc99b157a04222b7c00902c102d61ab849d01690586361859f0ade1b0c2d380951252019438b8ee1031214d40b08cc280cb12bc72f8a37179630245a5868d0026038c032859a88ff36f423f818904cd15be2b785ba82c311a40b088e68adf169c2b785c10b3b1044259859d198a0ce471180e9146e10cc1d587dd17962d341c9802d20d915be2b785bb925239e22b7c56f0b8203a407186c30b4e17142dd85348b8b12cc72f8a37179630242d985879bc6161a2d9d1170b6515be2b785c08b87445c2d888128b831b0c2cf456f8d86169c259899d0b7217040ac81171216) (ReplayFast.packedGroup 6 0x207c04480df01d606ec1cb81f1090a2d4c2d48211030a3d9c0ee8f4b03a21a1a044c01700ce207c0018335011217842cf86f30d36205c55a8b5706aa14640ec85728113005c0088003066a10f432d8817156a2afc55e8b5713162fcc044834a814b1bcc2f088211b95019e00b8003066a205c55f89e300ce105403c82a1049a0d74052821f084e10740ae820f01be07520f5c83104b9029603380090bc201e400b8003066a205c55f835d0de6372c7b685490a8202940ca811702b5019e0338003002e0044074820f01d6037c0fa8003002e004403380e9041e037c07581eb041a0cd440b8abd17e62afc4c58ab516ae10f43858cc506f21b3c250851900aa02640c28ba118ca00e41da843a83d7184432d8dbd04f217847b681a903d61b9a107c335102e2afc4c5835d06721e142399139198214b2106c06709b603ac06f8011002e000c19a8817157a2fcc55f898b011207d62f08f6d0de606a46e581eb92e226942a040898e16193c33c8607096a29f2033c01700060cd440b8ab516ae019c00881eb0b3e1a6c1a583550c2a02220f5c335102e2afc4c5835d01520ce402687848113000c00b80670022104419a8817157e278c55a8b570b3e1a6c1aa808903d618b437341eb94de19b433f8a71147a160a033c335102e2af45f98abf06ba2ad45ab843d0cb61c2c213815d02b20d2c3278067041907561ac8ea4833f0cd4008819d80f22a8a06ac39308da11cc1e98a0a811301c401082a0802f005c04480d5015a262206ac4bd0bc61bcc5d1408981122d7a027c02d139627a4165871f112e013a044c0d5011206740cf8017058a22fa0cfcb210ff2251c379814b0ba617543d9854d0646208c6df419d8822000c06a87cb08ea03ac0448947002e02b425886f309e628cc51a8d1705661efc1f282fb05823f3c031807902d6167c6e5820f07cd03565af8017033a02b406a8089000610443c28a350566067c03c894b164226d46c0419f8ff2252c4a381f51eda0e842428b21043a26d43da8d810b1a018c2008b9307c20d320cecb5f002e02240f584b1128e36fc06a841109e62c844118819146a0acc0ce80791b022f243d987aa833b1bcc2cf819d1b9608241078705074206bc0d18ba081ab2d7c00b81d5096602b4001847308da11a42088cc5146a28dc4d78bcb084e07d403c8c9f02b6038c66081831346067c06a41f592962c844da8ebf1ac60c340c383b51e45075604481eb03aa2d7a0f5c6f3128e1fe40a585d503b315246e541d5882202244a38dbf08d2005c2588b21104620640ce80791cbe327c51a850505660934717419d8de605ac6bb809903ba41ea0c1ca0912ee18644cf819d01a905ae23f8dcb0e2a06bc71c8ce3030e080c21d83df048d03560c181cc8113005c00180d508ea1f2c04480f988c6147a06ac017000624842d080170006248421e8041096213e45318a370da21b545e585e3167a196c2138a691fd614b200bc01703aa198a00bc017010724cc4a389d0802f000c00b808316be03ac23a87cb0112056420880f90452152a041c01701d6000c23a87cb0112056408b851f00c6020c3fb843d0bc61c0c2e98575069600245308da9131635440f04089887a26545e58bc1146e235443f84fa81071f2c23a80eb087a032427d8a33146e2d5c5e5834b02b215d42f189591fc5005e00b85a1010601645af408389c2020a026c473227100fe04c89a513be07d200bc003087a010400b8121122e28dc51c8bcb17e601342968b5e802f005c2758d67104619a41d4803f1f16125c28583b50d1500fe38183a900aa31c404c8ba107420e641328314802f2c843b587e90bc61c0c33483a90df6338c5d08b3907420c9462d4003802e1274001803f124e178c5908777114e239c47186c90d861adc673884d0772152437e81eb1a5a035433489a50801005e01f85a7002e000c4938f1516a900fe0448003002e02b401f85e316421fac00480b720f6050422581dd134a359c17f40b7893a1b240c482668113000c00b80ad007e169c25880eb0bc602dc2088cc506fe002464f8a3700c62f2c0ac811716aa2c8440c907b031207645d0808882c32dc410a40bd89f228c45e88a6312061a6c7b0405583ba3daa01fc93f128e36fa00bc055093a000c01f80170b4e02dc2088cc5146a0acc4a585a1164201644da814b061a0b441268ee880ab00fc00185a700aa05842708bfb09f228dc5e580bc82c3000c075803f002e169c5af80f9998a28dc51c8bcb17e602a41a040b780062d7a02ac05501d600fc00b80030b4e178c3fc8b5f0822002464f8d2700c603e436481d9016e3194244848c81f3052c7b38da90baa126c2de905c816f0764149405581d600fc00b80030b4e2d7c2088cc50b4628dc327865b08ee2f2c05b403f8006128401f80550107252c3fc814b2185015601f84a10006020c51b8bcb00aa02f60758a57060501560418a37179628d448e8a3316ae345c00185a7094e12b45af80170a3e03ac0ac803d0b4e1044213805508e2093c17e82f5078602f43a1405594122e2c5218619159602f405f85690aca0f0c02a816a811310ec6324083807e052c25080170006169c5af841109f611a40048d271ede339c67c8215134a07cc791860f1742076421d403f802e000c2d384b3124e16842d384a50956000c075803f146e28e45e58bf302b2))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc73c407986ba262c0c84057806a000c40380dd00ae002404c40578006002c01a804d100e015c19a80e901c601e40898aa103230d4c296815b07ae01c411e411386a600b4660823d07ad01e619a8bec80af03ac0088491100a0d64268807900ad037649786f10bc21c4c37386b10a92219475580dd1b4100d6001803516e900de2128431014e0e842fc8112806b000c19a8037006a02b43f084b110262afc1ae898b009a060e78784f9059207ec1fb834e806b00d4065800b01d6037c00180091a4e060c26a85f9014e125c34541839a4e052c01f8c650af6060c0534035809a000c2f08191006a1bcc04a8dca806b002c2f08dbb000600dc074819900c61c74448877b0ae6319476580350679066619a852506ba262c0ad802d198211ea0c8c5e1000600dc005819102961bcc4858dcb0a920fc40ca4191866a053629280e901c60d744c58587053100de00880090006071a005c00316ea01340ce8191006e002c0018009037a07440fa8703075206645e5899b146e2af427c84fb075e05c424984a1088212a4391814d08a907d65fe8b4a83a33a0c0c741bd900e074467381bc83ab339c49286f70c1e210447685df118907464928eab0ef600320dec92511ea2d7201bc003006e2dd2038c071140d067e218848d014d00f679e8fbd1e0100de0cf80370016000c01e899b157a002469781618296349c03389a503de06f4645896f035a339c0b041bd8862074c77540679a4e31946718ba10862029c0d78b7119ce123201ec04d00ce00dc005800302b20574213803d00c601e40de87e10962046c5a385c3157e262c27c83f507ee100c34c843f069d06f603181bd1a4e31920dec117084a10c40538b711b522a5424641bb8c1e339c74741b192761b0c38b8dbd1b7e06241988c35084a15b45b8847e833f002c001893b006e1642054c5150756204a033c011003200dc0058592806f000c0c886d9033a12cc0268009006e264c5e5899b188e2f4451b8a89157a13e427b83531c920ebc201849508ee3ca43198631045e24142228562806f06440ce804d001212cc36c800302b202a401b8119137229cc0cf83f7080628240d885b1222e2afc559806717a2111c24041b187ee100c5048ad309661b6440b8abf156627140338bd1088a111c11786331a31067e25986d90b4613e424a8477146219bc6238bd10c6618c41178f131201067625e81918016000c49d8e78806f109c01b400b8006002c5ba415588ea1f2c21e83550aaa0f545308297196501d623a82fc801701d419a8003001610f4004815503221c0c1d48199132a2f2c5ab8a8906aa0d2c38586150c5e06c20ccc15902ba045c0318c650862029c7c581f104910266381814b09c2015404c857a832310f40048335154206443f083db0b010646693814b01f205740318c650862029c6d4818396a63d9a0aac075009a002c21e8009066a000c07f8a61151e0d5438589cf0c2a1b5c79440ff86ba262c03380a906a6036623684731411032e21e83351571002e0268335000617840ce8dbb1eda002c3798dcb0a9206bc4b8864b134a222420040958972349c218896e8017000c2f08335009a06746dd8f6d00de018c38e857311221dec2008ecb00160cf2044c92f0de22cec373871280eb067c026406f866a2a8a033c35d131602a41eb40659076232a026c0030f0d005e4b58a4714aa03642be400380ea019c00b804d00ca02541af800301be03ac2488d6b0ee5000e03280750112000c00b833503a205546bf815902ba04640378de314da1e042d98a51147e2ad45ab80cb0e3e03642be834b09b2446a06cc60308f222642c140cb80ce032c03a8017011207440aa815d00de056408c8781147e01946f185b3156a2d5c00183350aca2d346d881bd08f21f74000409b8286112c0074065809a022400482b0809b01d40448017009a16e407180e90b8901360018017011201d4026866900ca019c075835701be201c04d80d9022e050c0a4815b001e09840c18ed5136a070c07f418386ae30441a183a10615036637885e106ae201c2e985d5019e15242a6839504be125c37380d9061608641678191001d026e07480e30826265c5e589af146e3e1472f84fb094a11cc5058de303050136044801700ea000c19a81bb1afe2fb420984fb009a397a03ac19901d6037c0448067002e000c0ea836b0922314c03a894d0b5e17843798ca70a1a026c5a081f10a9e092410886e703ba00d47684075801201d20eac0890006005c0ea8931001239e20eac19901d6037c03381d503a2005c106815b0332047c1c981f517ce090a106c0890332038c0018017066a378c5f681f58332022420980eb01be019c00184fb08da11cc5058f8d03ab0d5c0e1854483a3000c0dd80168333000c0cc80890006005c19a8817156a2afc5ab835d069605640048575022e02920dec6150a4d066634d843d0b3d04b66b381a88113004400b800301121a6c21e85e11b761c5449886f08113022400b801100ce000c19a81bd0c0620bc30a8817156a2afc5ab8bc113160d541bc88cb0332038c3d0812c837b207c008833503a2178440b8abf156e262c48e819914ea19b4316863103aa21fc27c84fb094212bc259847506ae201c76081bc83ab22041fa890b1c79074619a864f102e2afc55e898b17e606644e7860683770cd4550408980ce) (q (ReplayFast.packedGroup 6 0x3b8464d818903c638aa03cc04f015a011c059404f809e000c023866503f9013e04c801100f21044001807d009e03ac07484b31b0a1be451a811d005a0acc4ea89cb05423fdc1d6873480f3011c02780eb1296026403c809b0742125c6088bb7167d026e075894b01d61414081826310d901e604c8047009e03ac04d404f8006199404c8011009e000c03e815d179628dc6c2804700f2249c45f4079808e0264008804f000601f40ae8bcb146e36142088a890f0a3e1403c847314160c9c0fe40d3889e0972027c0030cca013c0238250809f000c332804703fa026400884b301b2011c1b180030ff2026c3e5904f09ee32d43bc8afd146601cc08b81191a2e01d417d82bd009e0d4415a843f1822139a04dc7f906c6034c1d0842118222edc15a809b012e3e6206cc099008e0044234847501a7040c14181491ea5023e3fc876880f3129423684f4808f01e402380df01d61274038808f01a6037436181050132086c13b81ef03e206140c3838706220b94393826b0629034e038808f008e01e404c859d01ba1b0c29a81891dc2034a047c071008e03ac06f80790006028c04780ad095e0c1c51b89c109ee175c2228c9b0d9e1994069c6c312521c5a047c00300f2011c04c80eb01a5011e03880470822000c03e8f771546057464f84330756265c4cd844105662af4170829f05421c8c1e983a51715022e09f81a4808f03640018047011e05a469c841d0fc2359c08687030132022c0d5819c82d3000c06c8047011e018c03d816913362af408488151ace04343f081ab0e0606766578f8b00a905a6023807101b2000c03d8063060e28dc7c6808f071e3d0c7808d67035632bc3328458808f0364038800319862d2c09084af060e264c4cd828913822f8455e83fb080e20542ca87df12da2e2c222844304560ca4023827c81b3067400180d9011e01c403c8d39083a1f5c1ab849d1ace3d3c2508d4f02d1067600180d9011e01e4031807b033a042440a83571ace1f5c1418145054a3f020cec00300f6018c0478abf06ba056408b86650632376206cc0030cca03620c9ca6906ba02fa06cc09900f2000c06c841d01a5036604c8079000603640ac899b157a0424069c49d01a5036603c86c301b224a482840d9800601cc016809900e216cc55f904f08d209fc069c169020501e6001833500f2034c0388817157e2adc4f1891d01b2037c07480eb014601f4208829f0542064c6e08cf304e60e4c4e58ad50ca62184440882d03d5064e06e80d901be03ac0698099035201e461740d980060cd40388817157e262c1ae80d905c60e3c1648f8d12e503660018335102e2afc1ae8159022e2a8c03e80b701a601e406e86f509c236a421681b481a70cd404c8011102e2afc4c58f8501b2038c07480d3220e00b4660819281a73e14001806901a618640c9c23d1f01036604c801100060cd440b8abf13163e141ae8529017e036205bc0b7000501e60018079126216d20c6c4790afa0dba03cc335000602640088817157e2adc1ae89e3149e064c03e8411053e063404c801101ba067403c8d271f0e06c664581af0dcd064e04c8011033a000c04780dd066a205c55f8079034a06ac6b38475032506760018335102e2afc4c5835d0966015c7c284f704da11b45048a0b017e038c07480d31982441a05fc00302b2046462440b7866a35ba03cc079126201c203cc07907ea0cd400180990022205c55f8ab706ba278c527865301ba02dc03e829f017e06362a88dc119e609cc23684731416154c1c9811b02ad02fe00883350006205c55f89e300fa0fd4150829f156e293c4c5835d156a2d5c25c839b1f0e1b9c0a58f6f094213cc2368475017e038c074818d155e15844e3817188b6097205fc69b0006055c31c8355008602fc2278c5c81bb199400140b780f2000c04c842d07ea0cd40088817157e262c25c84b109e611d40db40998cd6000a03cc33507ea015c038c5b50005015e2598e0c807f321c5a18b93110a238a01ac6c311cd002e17d90570695000e0018b75001603ac01a849d000600fc699877b009b24942338ebb081100fe026800b01d600d424e80e301be00fc3f08057001200441c384b106220af403c8abf0b860e4c038811f137501e600580eb006a1274026803f00ae002400180df015a01e40c2818700220e1c18882bd096202dc3f080e912f2262c197832b09f23d9c08f827107ea100c82c8971066d015e00580eb006a12740018056807f002c0758035093a037c001809901ba02dc01b8079030a061c4ef85f9007e077c34381ab1cb5037606e8011009a00d400580eb01d2038c36c84b302e206461fb840303222a3c55f84991c91064600889c51316356427b8619064226a42228875045d05c600884b301ba1b6400580e90006168c27c849509fa11dc5188a371e52311c6048633222e0ebc40982330fb2159a06ec003009a002c0758035093a037c49d86c30362254c38b8535042e06140c3869105460baa04cc009001603ac01a849d000624ec3618ffb1331015e361893b015a01160228716806b00d40018b74806b00d400580eb01be000c04c800900ae009c1d083a900f308440f781f1014e3c8a02bc0570132002c02684bd001210f419a803501c6000c0908079151e2afc57e89cf0e1643b424981710dae3ca44b2861715da0aaa04cc0350006) (ReplayFast.packedGroup 6 0x5240a18c3d001e2ebc6be8261114e26d472382bb176a1ff205bc05700360cd405b8aa1169502de023828f154210da02bc00900ad023e5d788a70819015e00d8057008e023c21c801b125e0cd464b84c6811f006c05b8057808e007624e86c3125e3af4473401b800e000c259801d0db2023c07180e9003601f400483010322001c02b84fd0b45006e04780df015a011c1ab801b01960072047c01d000602a403e808e8153000c0ae801f1796266c5448abd1c92125423b864d14d629a405483a6811f007436c806b001202b4031849d008e10e41a28507020501e60018e49150a2a3c544851b16ae0d7460485850a4501ae19a8c0b0a55007600380470006007403e806501d20664361893b00d61c5c29a81891b2101ae00384b31e1e103c51b80571796302421983ab09da399a032c00300fa001c023806f178e24ec23486c311d60abc38b401d815a011c1ab801d00ca037c00dc49d00350196023801d12760194034c4390d861c5c6c88bd3012e3b2a032c047003a24ec0568357000e000c03d8bc708d21b0c4a98533073e040a00fc433154500760568357000e12cc0238335003a037c00f8057102e09b455f89c5131613dc234846d17ba0f3c0329107022e2ebc4da8c55062a0a9c15a406581d2038c00384b3000601a40a8823304561b6c61c401f866a0534003401d866a001c2598047003a007c26c847900ae205c1368abf15660d744c58bd1017e13dc5108a69118e106436e885b1201007e19a8aa3066a001c023800300d201cc02b881704da2ad455f8b5717820d741aa834b017e056425f8ac7023225ac52a8eb90a5e019200ec335000e0074001400780220024023801f00d6001c2f38e7680d7011c00f806b0d86309c266841f034d01ae0238007003e24f40568367011d001e00180070022012e03d841c803f0044004801e8093316c43286e70a71007e0238049003e179c3788e80809312f4023801f128a3c141b38dc4803f001c00887cb01ce000a003c4bd0022011c3ff80d3003e336c6f0837309220124025800707ea07ec1fe85110942000c3f0833510222acc5e88abf06ba2ad45e080470ffe1bcc1c78a0b0256226c34d817d11fd012e00f8047021d012637987ff1b7e0044269827b009610ac58881470b7e31cc5ff8e2c800f011c3ff801f1bc20dcc19a80030922034c66d801100f61f844088d21156a2afc5598ab71782278c4bc8bd1149e150c6e0806b00f2038c0748393000e272c52480c30942361c024839b02e21582061c0e301d2186400180470ffe1bcc008807b0a22012c20f8b11028e10fc0f88c73037e28242a7862d074a1a6c7f280c080f3000c02387ff003e37841b98cdb066a1f844088abf06ba2ad45ab86f30922004403d8157022e046c0258d87073612ec001858506aa113c5a4404b8ffe14448148fd2803f034c02387ff002201e405684911b720dcc00f83f509d212845d8804b0d86210c427404b8006087c4cd8abd132e0acc4c98c47132a2d5c09080ad00f60cd440887df0fb61bc425d804b01c603a4886845b06f2198432a81c51b6a1122025c003043e266c55e88110fb61f7c4cb82b31326311c4ca8b57024202b403d858506960d5450a844f14f6443406184650341007e00180d300f202b40238db906e6004410f8997056626bc3ff807b053e09bc0258433066a0eac86c801f0d860734613819b099a107c1f9404b8006087c4cb82b300d601ec6e0899b157a293c40887db0096038c07486550181012e0568003043e266c55e86f1102226545ab89930e2e1a6c31c858506aa3b3423e844f0ab2012a069c0470ffe01e462980ad0a2503360238b5880f3011c3ff80471bb901de367833a808f000c332804680e313847a7404f8d86120a023c04703fa01e403880eb000601f40238077009e10442588099127e22fa04cc7cb08ea27bc6e184f3049e28cc51a8d1705661efc6d988f0809f013c02383be80ef011c03b804f050901de02780710f9601e40758003008e1fe40a586f30bce174c2ba80770822089c23a88791aee1a6c06e834b0942301c53040778ff2179c379814b0ba60d9c26787d51fa61ecc637407180e2011c0fe4071809e000c03c807d00e2104406684b1008e1bcc2f380d901be038c0748099020a0ccc4b880d3022e07740c2887905fe364c34d8029034607c41048add06261e5415e807709e628cc51a8bc1056614046e0910c80ef12c4239846d00ee27ec4b08329072609c450540d9808e179c027800300f201f40388411019a12c46a781050666034c08b8157132e2f2c03b80d881a71bcc1258f4b048a13941ef8c8b040621e203bc46d08e61044001807d0566293c150829f19e63704329827300ee282452689c90a8e158422d80d2820b06ac09640dd9b7a420a06cca3709e5033603c80710822000c03e804f019a3ddc5e484fb01c603a451a8c5d05661142066c099009e01c403c8047000611a43fc814b0de6349c2f385d302d6081c0a783dd0167252c6b540b19296023a03cc04f008e000c066804f008e02c2027c04f000601e403e868d179628dc779807080f3000c33280b3009e01e40758b4b179628dc654804f015a011c49982ec8167000c33280b301d601e2059c0030cca11a40278121015a011c4998099002205644c98c4700f211d436187170137004405686cf0dda))) (q (ReplayFast.packedGroup 6 0x2a66b08b22808b00340238007003a000c06b8bcb146e023c04d86c3127611a4022409b88ea3d92047c01d008e000c01a804901ee108a01ac01d01d6011c01a802d16b100d600e804716b2001c238846b0006035c4cd8abd179628dc03d80eb006900c63df8030803b0034023801d03d901c600384b11e1d0126006804712861bd43fb84e1009101be06f8d4280b7136423c8606803b01c4023805b001a00740828079011201bc06f808f004e3e2c07e8398811f15fc55f898b06ba001c00680470962060a044c047001a043a037c00300fa01ba03cc4311b4901c602d800d020a01a6023800d1a4e12e42188c8a80b7007400680470086043c00381cb0afd010e0068047021e001c207800300fa0cd42bf910715462afc4f1898b053e3c3c02180d4803b001c001800d014600740238068803b011c5ac8007000601ec02d800d0146037c023815d13362af4016892f1ace36fc00e8d3d196a0b343eb84a106ae3d3a016c007000601ec0ae899b157a2f2c51b8cb501c2007c25384050059016e0038003001a028c023805b00d316b46b3405b808e2d6400680070006028c06f805b008e043c003800300f605745e58a37059211cc003800300f605744cd8abd02f612a42cb405b88d2001c001800d0146011c1ab8d67028a033402d893b0d86254c2998c311f81016e0038003001a028c06f807b02ba266c55e8bcb146e0cd4239846d1026007c3eb802d00e100d600f802d800e10a450485151029006e86c8faf16850036003800d005a00d402d80eb00362d2c5e58a37015a011c48b83f5009743644ac8faf091500d60238b59005b006c00680eb00d1006e01a805b00960034075800300fa00b400d8059000e011c03c8cb5094243640444079806a01e402d804b005a006c02c800d008e11a486c80890942135c16a84311086061c13440898ffa28ea03cc0090035016e00680eb000601f40ae899516ae345c00d80070f9611d421e815505f614741a584bf018a34a2025c00d01d6000c03e815d17962a2451b801b000e1b645e383530e1611ac238864d0cb211dc5064035819a00b60068003005a01f420e402d805a00d4023804b124a10e45d788a71afa0f64449404b805a00d400d8007001a011c02d8108806b006c00680eb000602a4039864d0cb2042403c8abf08ee064a00dc00d01d6011c00d893b006a02b45a58993188e012c36190d90e2e026c7708b711082109444940698b362d2a025c035001a001c025800300fa03ac5a58bcb146e265c159899317c212bc09080ad0036011c20784f108d211ac3618e57015e00c2025c01b008e2d640258007001a000c075803516962f2c51b84af04b2266c55e899317c226545ab8d1702420e8c057806909e20bec6e483f9057e0e4411a8a51102211f42c2831b0ce615f2034c007001a000c075803516962f2c51b84af04b211ac0bd4035808e006c49d88bf001a00d4075800300fa166c0ae4035803600d4025c047127601a201ac0470036001c006800300f6035c4ca89971796266c68b82b3146e2af4025840f006a13c425084b30d02019600380eb07460e2417d829f10220af46144035806a006c3618469008e24ec29f40358036003436184690096011c49d80eb00ca00d445588a909ba23aa025c04716b200b6001804b0019006e016800d01d6000c03e815d13362af42bf8047003624bc45f402d808e00b4003800d08ea000c21c8b5905e61074497806303c2131a016c007001a11d43e580eb000601ec06b89951326345c623802d024212bc6d98c41046a07143308655046603ec115402d8006003407b804716b20034001800701ae2f2c51b8475081e13c425080f700f6006c3fb80470bce022200dc007001a11d40758bc6801b006c016800d008e28ec4538775093a013200dc08f005a011c006801b1d22001c001807d0162037c00480b300821e0a059c047129628ec3ba89b50166031c59f830f07420f841f6826b10ce04a401481d68163011c006801b1d22023c0038163000601f40ae80ff17962a3c51b89cf0c9a0d4c32c81970c0d023e006802d03f9015e21880a7090e3afa016c00d015a252c023801b1d2202c401680df01d2015c24e8f1a80af1b64003800300fa10f42958bdb011e2a3a016c047001a006c74880ad01621b64003894b000601f40ae8bc7179611a4544852b0e161a6c51d8c311d7d006e066800d80ae03a401680bf093a006c0678009017e011c86c89ff107e003402640cf80ae03a401680bf0036011c061c9250de23b6a05fc00300fa001c19a857f220e2afc047c98b022500b6016805701c6037c00d8047017e030c067849d011d033e0038003060e28dc48b8a89138212bc0908047066a2db42368473139e19345ee8659079e2844619822a818710e41ab828f0292050c0078c3d21e502fe004802d808e006c497805701be00740168439098e078415c81c2805b000c03d8007066a00b409084af060e305c51b846d08e60b9c27c402d800e000c03d805701d2006c403857f157e0d744c5815b044a045c0168cc1047a033c27b839b2271015e02b8003000e3b7c3eb807d02ba266c55e857f003602dc0c781f4816f001c001807d1dbe1f5c0ae899b157a15fc0c785a480af006c0038047016e015c6618469011f2ebc3fd808e80af006c05b805706ae011c4928439051e) (q (ReplayFast.packedGroup 6 0x11d41058ce7033e0f8a017c047005a10e40068007003e03ac02083a9005e00c42058cb480630034016804708720ea44b78703003e001c2348475124a10bc1ff402f805a003402083a9008e009c38180310872001c00180a3003e128402a8097005e075c1e0838516b101060188007003e03ac00e80030962010424a847700921b54534804f196a1de40398fea809f0074020849508ee012436a8a690062001c2588047003e000c18280cd000e12c400f80eb00060e8c3f0838310260f3455f81c906ba046c6244049803a010423b84950062001c258801f01d6000c0248cb50ef201cc7f590ac809300c400384b1008e007c00e8003060a2d6400384b1003e000c1d183070fc20e0c5838132808300c400e80070962010436880cd003e03ac00e83a30b010106003801f003a000c3858a63151e2a241ae830705a500c6023802d0872001c001800d014600746938045008200c434d843d16e20f8a020c00d029600b4023870309c2079a018c00d005a011c21c8d2712de052c02280070006028c01886cf03ce128401a803796e2339c1f14035800e007c00e8475183e03e2018c00d029600b46938045000e007c00e851d0e16018c5478ecb03ae0d747b3908301f22dc411f401f805a003402380350e06009c1d0801f085e00b402390d913fd007e01a802d001a011c01383a10752007400f80df0422086c0f981ef03e214240538399108a322c1e381ab221d007e01a8037003a10f400f80070062000c03e802d001a011c0ae8995132e2f2c4cd8b57056628dc55e852f059215fc3268659125a010453e82550cf20d2c20d88f0806f007421e801f000e00c4001807d005a0034023870b17b62a3c544835d13160c1c2138183059224b47f584a904aa282201ac02d001a00dc24e806701be00d43678057009e0e5c0244057801a00b402380a7084a01260f8820b042206bc729403580ce03a407180df006a011c016803712720954018849d003e001c258800300fa0074034806b07ee015c0ad8bdb13262f2c34d8bd11512239c44a804880af00b40068feb00ae28240c4843f1ece013a035c0070962000c03e801d09f202f451a8a370c9a1f8c3f28a4f1796230c0604069805a00740068007008e0fd42128e9f0d3616a2033c031006e00d4023802d1272095400f80070962000c03e815d196a327c4c98bcb07ea0fdc5e88a89064210fc223804f0d9e0122027c49d001a00b401880030d32053c027806503ba051c6c982371e410196006802d0d32015c0c28189030e073c00780550732091402983eb03e6353202bc00d005a01144b7820a809f00340168d6703b619140d58f508093007402380030e162404240849508ee289201bc035003e001c2588031000601f400e843d0082327c27c8e9f01d228dc36a86d117963c2a01ac031003e001c258800300fa00740238387060e00d43f084571a5e16dc583849d1e8e3b7c55f840307ee046c08f80df01d20c845a38b7d088e2b5413a890311fe1b5442f401f805a0034023814b1a4e01141d0801f09c21c0c6178055068e15ec6d481d3005221141e3401f805a00340238d27008a0e84018801f129600dc5178a3b00ae076c6b54045801a00b402381ad084a322a01bc02d001a349c0a58031008e000c01b86cf00ee0e5421880790d3206ac192814f1ace396c0078bb9210500de023801d003e00c4001807d0a562a3c1ae806f02b9007e016800d1a4e001c018800300fa0074023850f006a1274033803702ba3b7c00f8bcb0fae1f643ee8a370e4601240228fb480930034016801d008e01dc66a843100a625bc0244037801a00b402380df0a6a00dc0bc404580060034016800700fa00740ae8edf003e265c5e58515056628dc54483cb0e1613e434d83f51b5900d60018007003a15fc0358abf0c9a1964368898b10e63efc3034031808e00b421c80070006003405184ff1acd00b6004801c804b1f2c03a401d801a011c0f68003008a00741d1807d000e03ac40b8ab5157e022468b835d13c6262c23a852102ae2c642bb80251b661efc4598edd0b1d0096016800d008e00c40038003008a007401a802d011211d41d18817156a345c075807d157e0d740ab811705f60af41c48047001a013c3878da91a4e01a41ca843103561a643b0814f04720094109404f801a21e2022c047005a00340038003014610e432280450dea14e47ca81b0808b011c5ac8007008a003401680470872007400180a30b5a3e6c07583a3070a02243f08813156a1bcc0d28ca71a2e06bc0d680750dce1394126845320a60f02022c00d005a011c21c85ad1f3600d4022870f012a012416c8bae80932d9c0014045800e003401680470006028c21c8645040d010e11884f2806b011c016800d1f0e00c604a86e6805b00740068047005a00d4021892f0dea36fc02280310d863eaa018c007081e000c06b89970566265468b807b01d61f2c23a8db300610116021800d0006007407b804e808700d40168003003a035c5e58a3700e100d60238b59008e00d400e800301ee030a016c003003a001c06b899b157a265c15989951a2e01ec006808f081e00b4270804900860192016c007011e103c0068003003a035c5e58a3701d6011c04d893b0d8639dc022802d09e2128438b8dbd108223ac5b880ad112628ec41283ef015102b61f08a3b104a) (ReplayFast.packedGroup 6 0x2afc4c584f30942013c65381c103e606543238dca80b71bcc05f809b01fe3db46e585490baa065419f8ca680a3009404d8011003e19ac3ff8dbe804b026c0018007004a11d4259805b001a019c20884f3146628c451a8bc117a20144040865f0ca601d434d847914d607da03ac6530cbe0acc00387cb11a2235466e8897113232c4676827119e61f942ae8a6480cf026c4a18dba80a339e401dc82301fd005e00387cb1782234444b80031a2e0f945ab80df013a0bec1a5803b0582005a006c09b00e601943fc8131001a011c04e805100a60ad46b887b30ba1016e01284b3000e374401284b3000e11d4001809b00b600744988109156a2afc68b8b571782262c27983f508060fdc033802b0d361c546c886eb03123b2c14a8bbd016e0e5c24f8cf88057001c23a87cb11a223547f288991136282c4bb8a531582002c072802a80cf026c7b68065013e04ac1f8840080b70094003847500061f2c1c540258022007c01280110006007c03f80070f96205c55a8abf1566345c5ab8bc113c625e45e880ef00ce13043f085430c4e016c1f2870d065a0bec195825301ca33a43d384db1fc9016e3f084c1000e1f2c237844d17160004463805b0dba240a000c28706960004377844f168d019e00880670779009633580d480070094001807100fa047a001c0070052374c012808901fe000c3328009012610e4020c4ff013900960018029015a12cc36c8bf70a550086141809c800700a405680070f96026c03a86f3020e12c408f802100fa07a43f08ab5157e345c5ab89791316000c279402181460244043808f008207bc653897107d213940df839508a61824068400384da0fd405f87cb00f6000c06f809d004a1efc17d803b09fe0b041fc82350e1a2954010818d0001047e05f8131010e040a03ac09b023e01f40988087011e027403a8076826300bc01a80c10139047e0038029020e12cc6e8410781360224006811f010e0272056c00708ea00a600880290032026a014c0ad020e011c04e808f018200d2003c007005204760048032800f00a400389430239001e0038029006602cc04d80c9001e1f8419a84b122823c3a064c0b10192023c017400380060f12097c00309dd04b600181b28257000c2ab412980060bba093c0030269048600183b0823f000c70f411d80062e22019c0030065046e00182408233000c443411580060b72089c00315e9043e0018ce0821b000c0b34107800618ea05dc0030175040e00190088203000c85d40ff80062cca07ec0030bdd03ee0018a4081f3000c5cb40f780062c3207ac003024d03ae00188c081d3000c57f40e78006408a071c0031d2d0386001895681bb000c83f40d980063eea06bc00320f1035600185f481a7000c84440cf80063ad2066c0031e4903260018df8818f000c6f840c5800604ba061c0031bf903060018136817f000c09d40858006021205ec003020102de00189a08167000c08340b180060db2057c00306b502b60018376810f000c043409f8006027a050c003014102a6001815e8147000c0b2409d8006331a04dc0030bd1025e00185e4812b000c5b5409380060272048c00316c5023e001895e8113000c1b0407d80060dea03dc00302dd01de001817280eb000c098407380060da2038c0030bd501be001837480d7000c1be406980062cda033c00306c90196001813c80af000c09c404f80062dea024c0031ce1011e00180f4808b000c04840418006024a01bc00302d900d60018174805f000c0bb402b8afa0de422d84bf107500a6001802b020e00bc01440318006027c72a402f8006199472a8665000619a404f402b8052001c3328003124238540018107045a0d6c16b4029800600a42ff8375005637c2016c003140900ae335800300520dd45994029800e24c400ec00320b5003e001810706b60032003c0110032000c1b880110922041c00e800f000e00b4018802b10ee10543f0802e803b000c2488371005221dc5028221003900a6001810709220dc4014800c8063000c0838371189a14c46c383b5062900be2628d208053000c3f0810706e213042f4881502ee05cc55f81171d6a25e41978029129100b600183710ffe3782015c0030bd237bc6f9863a803f000c015400f80060dc4007401d8006041c1b885170a6235cc261828d076e0ed41088c951515003e083800d800604f42f48172800f000c2fd8dfe8007007c016800d000e011c00787030752000c2348475006a40dc02040038062011c007801d0006007c003802f00fa147c4cd8abd01d625d408483f50192012a01ac00d005a007c003804708d211d42b585dd008100c6016800d001e0ea402380270e060074001801f005e01f428f8995178203ac0a580b709c2201c4968f6f18b6321c01890d9112a10f43e588d0801f000c00f8007005e01f428f8bcb146e003401680eb006e12c46928035193e11a41fa8041030a06240ee8f6700aa003c27281ad12e20454032400f801a3d9c0ee802d03e23d2c0d581af0376003a020c00d005a25bc6738dac806f000c017807d001a00b4003801f01d6349c0228037193e32d41fa896f006100de006814b005a349c0228007003e00bc001807d0a3e2f2c51b803d01d612847b7803112ea0fd40208037041501065e58a89132a2f0400e843d0a0614aa018c00d005a007c003804708d2)))) (q (q (ReplayFast.packedGroup 6 0x19ac6a88031020a030c3888012806300042ad83ba804b003c01240038006003e0008019003a24cc00784af12520c5c0008019003a24cc00784af12520cd44068abf1316397c010400f800200744948933066a00644068abf1316041c6a8800e805b362455f40298efe0cf42b940258136047a00cc001001b21c4097400b822a01e2000c0490032003401880250002002c05f801f1a4a28e45f980230e161b3c08a8f4b12e2029c05b8698804702fc34d811500a6004c1008b16803f11a408a805719ce014a005c019009212c4006803100660094016801f00021b6400587e30fca008c5198a3114722f445f9870b0c9a196423b8a6914222e64507815312ca2bac5608acf086a094c664853d107201445ce40238092002c3f287e3004a1b6400f8019001a00c4019802d000232a401e835308e211ac504897712ca2b0421a82530c9a1964535883908ee12dc601400b804a1b6400c80490962007c0068031006600b400080231952002c518849508ee2f845e88905120619345358aef15aa287c19582bf1e4d008e01286d900320124258801f001a00c4019802d000211c42358023146228e45f08bd117e62414481870b0c9a196423b8a6b00522b541618a1f0655008e00c800d006200cc2358471004a1b6402484b1003e00b448b803d06a603c44b48b8b15ae193432c8a6b030211dc3858a8f15062a1c4e289e312f22f440118905058e287c09181250f31015e05f80eb0dfe03a40ef40538252004c04e81ff03123d9c0704049803200340188033005a0094000802f021204640298abf131613e41fa8d2712de0122029c019000200c425984a100ca3dbc024c1151a4e00ee6738012805f01c40398d10805b00b40068b74805b00ec01680250032007c0188381005e03da01dc025001a00045ba803101760582018c009004900b6012800d023900960068024803300340088001003224f4015c09b16390036006802b00e200b405f8049003e000401d809f0062045407d854d00c2014c16f828b197e0f847f4405380e21ca43f8853a805700ac00f84110b6e0126024800d8cca0032024c02d0296012403985e30076027c01a4049805a00ac00f803b013e013c05980dc80770024006402d801a199400f802b001a12cc0168bd500b2002404f85e3019e2d5409582db103a1ddc2ea8c2b1e320cf2016c00d005612cc00f85d91989004e6718049016d003600680010059003600086c3001a179c009400d801a1f8401d400d801e0034015800f003e12cc1d18338808f178403d8047013901461c688a2808f1db429d403b803e00ac25984111c4500ae0088019002219ac0008b50803f007c5ac801f199a007c000803a8053228c1848ae680071784001401f8052000400f802b012210e408a81de803f011c014801f000204543328041812202fc07b803100820274154854d00c1011e014801f017e0004379809b0b3202440d7813f1c7100b6379809b0d861c5200fc01f050219ac096402980522d64016802900fa00040388cd919c900ee49f807d19dd00b65af8029803e00b4014802b005e0004361803b0d9e026c38a403b805200b400f87e1074600ac4098abf131634942358383073a22f41e8887d17b900be1d180bb122621f41c1402d8056024400f87e10982000405880b3093a00dc08b8815157e25e419782bd005900ae014801f00120a04012c0010d8624ec06940218136031a00bc0910112049c5618016803f007c044800119a5007e000801f020e0024044809100ae045404e8041195e0a44178401f820e022400f80090175007e33280fe802f008415d400785ee03b412d400581ca0b0417d4003820205040ee80fd017a00ba000c003000e1f2c00f843d000200ec23a8009000a002c00b802508060fdc0158bc111a2193432c90028057001c23a8a331a49009601d80010006007c21e800708ea00240058017096202fc00280710f9613cc5198d1716ae2f0469588d1112e00ac3268024805711d43e584f31466345c1f28a35056602640728fce804b018c036853705f60d541608348802f01c403980c501ea011c05b400b8db212cc83e400580022dd40038003003e10f4000803b08ea00140048031017e04842588411002e2e52002c6d9202a01940904001803e10f400180070f96009401d84750012013c40b8ab5157e2d5c5e089e312f2262c69588d11fca226c00587e10aa23b74258840301e22e2c505800114aa0014139857d053a0cac174834a8017000c00f803b000e0094004804f0f96205c23a8ab5178234ac21e866511a2226c46a8d1707ca2afc4c58b570016039402984f300a212b4036802b12d620dc20b40538006007c01d8007004a002402787cb102e2ad45e0843d0cca2d5c68b840307ee00aa028c003003e00ec00380250012013c3e5881708ea2ad45e0843d0cca2afc4c589e316ae345c15084f3049e12b4015404f817e025c07f83811a4e027c68080fa807712f400f40258196007e0018007004a013c0068067003e11d4258841109e628cc5188a3517822f4401d865f0ca6020403a8479141e29ac53d86e10fe900ee04d803b1b7d007e37980bf0136004400f806b1eda04c408180ab00a60652027c0250de602fc04d804f1b96081c073404f800e014423a8003081e15440018051081e001c23a80250de602fc04d87cb102e) (q (ReplayFast.packedGroup 6 0xfa00cc3c9014e039c03c808b073200f4795804c801700740058018803b00cc010801e80170074019800b018e02445ba400b801600cc0118109157e262c07283a3156a345c00283e513c62f045ab806100a6234446a804501aa2e64012896b158209cc036818a808b0184019889d0cfe227c1bc855f08b63f3c022886e804702fc04d80710146029400585d30106008c04980850b16163407680ac804702fc04d80d301f6017404740098012008a00fc009003d01060048040801f003c004804e816b02d40074001801200040ea403f800200fa026c0010099012e000804a81eb3c0400740f38222003a02ac00900a9000e193800281e3002400081bc81df00242d440ed80020ab2075c00f0002063a074c0090255039e1a9800e81cb3b7400740e3800237b2070c00121b1037e0048f7a8067002401940dd922e003a06dc00902350366004832481af002408640d59f3e000a069c00100123e52068cbd7000503367c2800e80b3016400140cb8012420a064c00901f1031e00480f6818b002410240c39f1a003a060c00109d502f67a1800e817732a400740b980023aea05bcef3001d02be00480c4815b00046d040ab9b2e000a054c0010df9029e0008924814b000449640a380022562050c001100d027e00481aa8137000438140998002137a04ac95d0005021600480848127002405b40918702003a047c00919c502360048c64811700240f040898012027a043c0011685020e0008d2c8103000448c407f89c6003a03cc009012101a6000806880eb3314007406b8c9e000a033c471001d018e00088a680c31964001405f892a000a02dc4770005015e235800e80a719340014051894a003a024c0090309011e00481ac808b100c00740438da6000a01ec001115500ee21e8002806313ec007402d89ee003a015c4f9001d00a6257800e804f1c2c001402188ea003a005c001124a002a00ec007001b002421c809100223192003c00f001200cc00c8ca9146e3024006800716ea006e007838101fd001e004800f0006000400c8033195228dc604800d146a0acc5188be11466345c326865902121c2c4ac892d0d9e1b4c303801d000e1f2c00d401d801e12bc092806d04e625846a3829f057e2282006c009001a00ca00cc0190002002438184e100aa011401040198002000c004880700ca00cc38586cf0da61b5c00b8019003a025c09585d4803b000c32c8a6b0462007200cc00100e2006200ec00f09f60d4c00e40178012019401980910872044c0f080bd002d004e3328002801700240008011004e002c08a8f8b0732004c0858c8a804b00043e5817f106e389a008c0090312004200ac009022a00540088ce28043000400484e1029615ea00ec4f7080612945054015801206243048115007500460048001030a3d64265400f80120042006c10916b100260048002800f0f94002896a800700040fe800d0022000c007809b017e001c00a8381019a040a00ac001000602fc04d86f5001a024404581ab01f5001e000800d0136000c37a80b301c6372a001c00d0022003c257809b0042005423a801d00061044021400380020034001800f003a026c0108011002a11d437884af02122ad455f8d171782262c2798571080e001c7e1869b0e29001e19a847d139a2e2c15f80071b65008600085c6802b000c0068021016200cc3eb8015013e00a4023401580020cd400680330006003c01080b10022104404d86f1095e1f6c3ef8817156a2afc55b8b571782278c4c5891d09e6197c2368473002a116c4168653110212dc38a8ef50d360a7c2978379119601b433f80b904ad00563ed847d1c0e273414f829b002a0972007c001001e000400e8107001a0044208802508ea0e8c00187d702122ad455f8d1713c6262c27984a10de2026c032803d0129009600680af0041003600080030fae003405f809b1bea1bd40ec800d0cd6000404d884a801b00040068001004a0074001809b0de21f5c33580ff0e2a3db437385490a8202a46fa4025820e026c01583a3003a12bc012402b81660322012c02d102d00660398acc800700040018018803b000400cc09b03f1000e0008003001f24a401540038002003c0f28001004a003c37a8019003a000c024866b070200c40828ce301b2004c07486e68093000400786f5003a13840a5824b049207bc0f9866b068e36a40d781ad035602dc35e8461013a0ecc2d44025801e006400e800300fa02c419a8475101e2afc4c5866b01223d1400080310dea38e465b86e701ae084a007c00103fa003c00c8025000500f62e9803d00c602dc14f80db011900f607d853700be2d3a00ec001003a16ea014c0010bc22744499809f1eda03042a080f2804b15e455f898b0049007600085e1005236fc49980030032007402d8381016615e455f898b082200f427984a1000202fc11180fd00f500f600084690bc236fc37a80bf014a01ec07e822303de25c42c58911042e2dfc3238df48053000400e80190006009451b8c090af2020a012cef31aa202ba00ec003003a0adc00080a10bc2077c6328189030a3b8438a86e70c8e00a200ec00300fa0cd48a0800f0032104c00180b108ea028427984a1017e00042f086f500f6092c04e81b91b95003e00c8003016201f46af80888007000400c801d125224cc19a800f0006203455f898b004a) (ReplayFast.packedGroup 4 0x4c013809701121b3c2ea854d01f5007e5448c0900ca035c40b401d800a001c038807300262d7c02c8c20802f01cc0388065006a005c0574005800e00a40028a8f1512262c60480b700f20034058802b07ea02cc06480cf006d006e0098006801b02dc07980bb0186008405a807100d10016014800700260014006800304862afc4c58075016203fa006c06f16be01645aa4005800e002c00980ff00fa016405b8a331a2e2d5c5e0800d00361f2c46a8005105e001c00980ff0112025c07482db0a322c843ca802701560de200dc0070033004c0448b2100c61ddc07f807d00b2025c01480e905b6006406880cf067a01ec3648625018a23aa00cc0a30d9e0254041808100fe11740678b7101b50036044846900421ddc590806311c6239c3108789109a0ee4046400b8006090c55f898b017a030c07a4007800e2a3c4c58a891812002c019800d0032003c5ba401980660424011400b8066002c032810900e201cc03b8035002f021404e400b806602ec06e802107ea042402540078066002c003802100ae019c00c802f002e009c1d180f10c5e010c40b80610c0e2afc5c5898b01cd0066019801916ea006c3c340198066002c0038021014e019c02b846900a6018401386cf0086181c5c583c9003228dc60481090146038c025807f08be))) (q (q (ReplayFast.packedGroup 3 0x5c001800b001a02cc24e80cf0092086a001c01d0036005c00f800300d6181c00c8231019a03cc07a8b8b00a200b200cc0b3021d003600b80190017002c5478a89131630240064019816601ec0098096802f004400c8016803b017c002401b80b60012008c03b0009003e34d8004800f018c51d4005800a02fc00380110036003a008c011003a008404c83a101b2023a011c0b9010d008600e80b30022026c05f82490196015412581f1008e0e841cc80ef04ca187c01c401d8166026c04981ef01be25c2007c0970112003c07d809f0081001e0028007002601c405f8089018203ea002c007000a0194050801d003e) (ReplayFast.packedGroup 2 0x39c01880f500a629aa006c00b000a001c0088109157e262c07580dc80030034004800100061df401180110006018c5d7400d8022000c07040078002004400180090146038400380868003000c00880a9000100260018011014d0016001800500220022005c0330007000c00980888007004400a800f0022)) (q (ReplayFast.packedGroup 1 0x40088003107d001e55f8006800302e4000400b81420002003c00b0212001a000c001000e001400d801d00160044001800d01e204240758abf1316) (ReplayFast.packedGroup 0 0xc007800100120044475400388d2000c00580bb0009000e4c580068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700642 : (runProg 6 (evenMask 217) (s700642,get4 s700642 0) p700642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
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
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  intro h14 h16 h24 h39 h40 h44 h64 h80 h116 h118
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u108 := (R u44 Z2223 44)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u78 := (R Z3897 u14 14)
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u103 Z2830 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z703 78),Z3543,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1404,Z2082⟩,⟨⟨Z163,(R (R Z3074 u52 52) u64 64),Z163,Z163⟩,⟨Z967,Z3756,Z967,Z967⟩,(R u78 Z1529 78),(R u41 Z2294 41)⟩,⟨⟨(R u78 Z284 78),(R Z3234 u64 64),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1124,Z3881,Z1124,Z1124⟩,Z1637,Z2427⟩,⟨⟨(R (R Z482 u9 9) u14 14),Z3352,(R (R Z482 u9 9) u14 14),(R (R Z482 u9 9) u14 14)⟩,Z1249,(R u103 Z1900 103),(R u116 Z2671 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u116 Z2883 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z737,Z3585,Z737,Z737⟩,Z1428,(R u105 Z2149 105)⟩,⟨⟨Z186,Z3119,Z186,Z186⟩,⟨(R (R Z1015 u24 24) u52 52),Z3783,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1553,Z2337⟩,⟨⟨Z308,Z3262,Z308,Z308⟩,⟨Z1165,Z3911,Z1165,Z1165⟩,Z1730,(R u49 Z2495 49)⟩,⟨⟨Z519,Z3415,Z519,Z519⟩,(R u25 Z1291 25),Z1955,(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z769,Z3633,Z769,Z769⟩,(R u25 Z1448 25),(R u105 Z2208 105)⟩,⟨⟨(R u1 Z211 1),Z3163,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1045,Z3842,Z1045,Z1045⟩,Z1573,(R u78 Z2370 78)⟩,⟨⟨(R u103 Z341 103),Z3305,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1185,(R Z1763 u97 97),(R u113 Z2556 113)⟩,⟨⟨(R Z564 u73 73),Z3464,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1322 89),(R u103 Z2014 103),Z2744⟩⟩,⟨⟨⟨Z139,(R Z3025 u57 57),Z139,Z139⟩,⟨Z921,Z3679,Z921,Z921⟩,(R u89 Z1490 89),(R u44 Z2238 44)⟩,⟨⟨Z250,(R Z3205 u118 118),Z250,Z250⟩,⟨(R Z1091 u81 81),Z3862,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1599,(R Z2404 u39 39)⟩,⟨⟨Z386,Z3322,Z386,Z386⟩,Z1233,(R (R Z1841 u40 40) u52 52),(R u113 Z2614 113)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3514,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u89 Z1369 89),(R u103 Z2061 103),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2835,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z707 78),Z3559,(R u78 Z707 78),(R u78 Z707 78)⟩,Z1408,(R u105 Z2101 105)⟩,⟨⟨Z174,Z3085,Z174,Z174⟩,⟨Z980,Z3761,Z980,Z980⟩,(R u78 Z1536 78),(R u105 Z2308 105)⟩,⟨⟨(R u78 Z288 78),Z3239,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1138,Z3885,Z1138,Z1138⟩,Z1647,(R u44 Z2436 44)⟩,⟨⟨(R u78 Z498 78),Z3372,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1253,(R u103 Z1911 103),(R u116 Z2675 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2890 u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z744,Z3598,Z744,Z744⟩,Z1432,(R u105 Z2153 105)⟩,⟨⟨Z190,Z3134,Z190,Z190⟩,⟨Z1020,Z3791,Z1020,Z1020⟩,Z1558,Z2346⟩,⟨⟨(R Z323 u39 39),Z3293,(R Z323 u39 39),(R Z323 u39 39)⟩,(R Z1169 u24 24),(R Z1737 u33 33),(R u113 Z2511 113)⟩,⟨⟨(R Z538 u9 9),Z3427,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1295 25),Z1972,(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2991,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z774 u80 80),Z3644,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u25 Z1459 25),(R u105 Z2212 105)⟩,⟨⟨(R u65 Z221 65),Z3178,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1067 u17 17),Z3848,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1584,(R u78 Z2374 78)⟩,⟨⟨(R u103 Z345 103),Z3309,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1192,(R u103 Z1796 103),(R u49 Z2586 49)⟩,⟨⟨(R u44 Z581 44),Z3493,(R u44 Z581 44),(R u44 Z581 44)⟩,Z1341,(R u103 Z2018 103),Z2748⟩⟩,⟨⟨⟨Z148,Z3035,Z148,Z148⟩,⟨(R Z932 u81 81),Z3703,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1500,(R u44 Z2242 44)⟩,⟨⟨Z260,(R Z3209 u118 118),Z260,Z260⟩,⟨Z1101,Z3868,Z1101,Z1101⟩,Z1603,Z2412⟩,⟨⟨Z395,Z3326,Z395,Z395⟩,Z1237,(R u116 Z1854 116),(R u116 Z2659 116)⟩,⟨⟨(R (R Z639 u9 9) u14 14),Z3524,(R (R Z639 u9 9) u14 14),(R (R Z639 u9 9) u14 14)⟩,(R u89 Z1379 89),(R u103 Z2065 103),Z2815⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z2863 u24 24) u40 40) u52 52),Z35,Z35⟩,⟨(R (R u78 Z718 78) u80 80),Z3568,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,Z1412,Z2117⟩,⟨⟨Z178,(R u116 Z3096 116),Z178,Z178⟩,⟨(R Z988 u81 81),Z3765,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u78 Z1540 78),(R u105 Z2315 105)⟩,⟨⟨Z292,Z3246,Z292,Z292⟩,⟨(R Z1145 u118 118),Z3898,(R Z1145 u118 118),(R Z1145 u118 118)⟩,(R Z1655 u80 80),Z2475⟩,⟨⟨(R u78 Z502 78),Z3388,(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1924,(R u116 Z2679 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2959,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z748 u16 16),Z3614,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1436,(R u44 (R u41 Z2173 41) 44)⟩,⟨⟨Z194,Z3141,Z194,Z194⟩,⟨Z1027,Z3825,Z1027,Z1027⟩,Z1562,(R u78 Z2359 78)⟩,⟨⟨(R u103 Z330 103),Z3297,(R u103 Z330 103),(R u103 Z330 103)⟩,(R Z1173 u24 24),Z1752,(R u49 Z2529 49)⟩,⟨⟨Z546,Z3439,Z546,Z546⟩,Z1314,(R Z1976 u118 118),(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2999,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z895,Z3665,Z895,Z895⟩,Z1471,(R u44 Z2230 44)⟩,⟨⟨(R u65 Z231 65),(R Z3182 u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1072,Z3854,Z1072,Z1072⟩,Z1588,Z2385⟩,⟨⟨Z354,Z3313,Z354,Z354⟩,Z1198,(R u103 Z1809 103),(R u49 Z2590 49)⟩,⟨⟨Z594,Z3501,Z594,Z594⟩,(R u25 Z1345 25),(R u103 Z2026 103),Z2752⟩⟩,⟨⟨⟨Z153,(R Z3046 u121 121),Z153,Z153⟩,⟨Z941,Z3726,Z941,Z941⟩,Z1511,Z2276⟩,⟨⟨(R Z269 u14 14),Z3224,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1114,Z3872,Z1114,Z1114⟩,(R (R Z1627 u16 16) u24 24),(R u103 Z2416 103)⟩,⟨⟨Z402,Z3332,Z402,Z402⟩,Z1241,(R u116 Z1863 116),(R u116 Z2663 116)⟩,⟨⟨(R u78 Z647 78),Z3530,(R u78 Z647 78),(R u78 Z647 78)⟩,(R u89 Z1383 89),Z2069,(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u116 Z2871 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u78 Z722 78),Z3577,(R u78 Z722 78),(R u78 Z722 78)⟩,Z1418,(R u44 (R u41 Z2121 41) 44)⟩,⟨⟨Z182,Z3108,Z182,Z182⟩,⟨(R Z1010 u24 24),Z3773,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1544,Z2326⟩,⟨⟨Z302,Z3258,Z302,Z302⟩,⟨Z1160,Z3904,Z1160,Z1160⟩,Z1712,(R (R Z2486 u80 80) u108 108)⟩,⟨⟨(R Z509 u73 73),Z3395,(R Z509 u73 73),(R Z509 u73 73)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1946 u40 40),(R u49 Z2686 49)⟩⟩,⟨⟨⟨Z87,(R Z2969 u57 57),Z87,Z87⟩,⟨Z762,Z3618,Z762,Z762⟩,Z1440,(R u41 Z2183 41)⟩,⟨⟨(R u1 Z201 1),(R Z3154 u121 121),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u116 Z1034 116),Z3829,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1569,Z2366⟩,⟨⟨Z334,Z3301,Z334,Z334⟩,Z1178,Z1756,(R Z2548 u52 52)⟩,⟨⟨Z556,Z3446,Z556,Z556⟩,(R u89 Z1318 89),(R u103 Z2007 103),Z2737⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3017,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z904 u17 17),Z3672,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u89 Z1480 89),(R u44 Z2234 44)⟩,⟨⟨(R u65 Z238 65),Z3190,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1082,Z3858,Z1082,Z1082⟩,Z1595,Z2392⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3318,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1229,(R u44 Z1820 44),(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3508,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u25 Z1356 25),(R u103 Z2057 103),Z2789⟩⟩,⟨⟨⟨Z158,Z3052,Z158,Z158⟩,⟨Z954,Z3746,Z954,Z954⟩,(R Z1521 u14 14),(R u41 Z2287 41)⟩,⟨⟨Z277,Z3229,Z277,Z277⟩,⟨(R Z1118 u24 24),Z3876,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u103 Z2423 103)⟩,⟨⟨Z459,Z3339,Z459,Z459⟩,Z1245,Z1880,(R u116 Z2667 116)⟩,⟨⟨(R u78 Z654 78),Z3536,(R u78 Z654 78),(R u78 Z654 78)⟩,Z1400,Z2073,(R u103 Z2823 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2831,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z704 78),Z3553,(R u78 Z704 78),(R u78 Z704 78)⟩,Z1405,(R u41 Z2086 41)⟩,⟨⟨Z165,(R u116 Z3080 116),Z165,Z165⟩,⟨Z968,Z3758,Z968,Z968⟩,Z1530,(R u41 Z2295 41)⟩,⟨⟨Z285,(R Z3235 u64 64),Z285,Z285⟩,⟨Z1126,Z3882,Z1126,Z1126⟩,Z1639,(R u103 Z2428 103)⟩,⟨⟨(R (R Z484 u9 9) u14 14),Z3355,(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,Z1250,(R u103 Z1901 103),(R u116 Z2672 116)⟩⟩,⟨⟨⟨Z61,(R u116 Z2884 116),Z61,Z61⟩,⟨Z739,Z3586,Z739,Z739⟩,Z1429,(R u105 Z2150 105)⟩,⟨⟨Z187,(R Z3130 u57 57),Z187,Z187⟩,⟨Z1016,Z3784,Z1016,Z1016⟩,Z1555,Z2340⟩,⟨⟨Z314,Z3263,Z314,Z314⟩,⟨Z1166,Z3914,Z1166,Z1166⟩,Z1731,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z529,Z3417,Z529,Z529⟩,(R u25 Z1292 25),Z1957,(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2985,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z771 u80 80),Z3637,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u25 Z1452 25),(R u105 Z2209 105)⟩,⟨⟨(R u1 Z212 1),Z3166,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1046,Z3843,Z1046,Z1046⟩,Z1581,(R u78 Z2371 78)⟩,⟨⟨(R u103 Z342 103),Z3306,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1186,Z1765,(R u113 Z2557 113)⟩,⟨⟨Z565,Z3465,Z565,Z565⟩,(R u89 Z1323 89),(R u103 Z2015 103),Z2745⟩⟩,⟨⟨⟨Z141,Z3030,Z141,Z141⟩,⟨Z922,Z3697,Z922,Z922⟩,(R u89 Z1491 89),(R u44 Z2239 44)⟩,⟨⟨Z251,(R Z3206 u118 118),Z251,Z251⟩,⟨(R Z1093 u81 81),Z3864,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1600,(R Z2408 u39 39)⟩,⟨⟨Z389,Z3323,Z389,Z389⟩,Z1234,(R u116 Z1847 116),(R u113 Z2615 113)⟩,⟨⟨Z618,Z3515,Z618,Z618⟩,(R u89 Z1370 89),(R u103 Z2062 103),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z714 78),Z3560,(R u78 Z714 78),(R u78 Z714 78)⟩,Z1409,(R u105 Z2102 105)⟩,⟨⟨Z175,(R u116 Z3087 116),Z175,Z175⟩,⟨(R Z984 u81 81),Z3762,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1537,(R u105 Z2309 105)⟩,⟨⟨Z289,Z3240,Z289,Z289⟩,⟨Z1142,Z3886,Z1142,Z1142⟩,Z1650,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z499,Z3375,Z499,Z499⟩,(R u25 Z1256 25),(R u103 Z1912 103),(R u116 Z2676 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2946,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z745 u16 16),Z3601,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1433,(R Z2169 u108 108)⟩,⟨⟨Z191,Z3135,Z191,Z191⟩,⟨(R u116 Z1022 116),Z3803,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1559,(R Z2354 u14 14)⟩,⟨⟨(R Z326 u39 39),Z3294,(R Z326 u39 39),(R Z326 u39 39)⟩,(R Z1170 u24 24),Z1749,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z543,Z3428,Z543,Z543⟩,(R u25 Z1296 25),(R Z1973 u118 118),(R u113 Z2719 113)⟩⟩,⟨⟨⟨Z113,(R Z2994 u121 121),Z113,Z113⟩,⟨(R Z775 u80 80),Z3649,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u25 Z1464 25),(R Z2221 u108 108)⟩,⟨⟨(R u65 Z225 65),(R Z3179 u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1068 u17 17),Z3849,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1585,(R u78 Z2375 78)⟩,⟨⟨(R u103 Z346 103),Z3310,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1195,(R u103 Z1797 103),(R u49 Z2587 49)⟩,⟨⟨(R u44 Z585 44),Z3495,(R u44 Z585 44),(R u44 Z585 44)⟩,(R u25 Z1342 25),(R u103 Z2019 103),Z2749⟩⟩,⟨⟨⟨Z149,Z3042,Z149,Z149⟩,⟨(R Z933 u81 81),Z3704,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1502,(R u44 Z2243 44)⟩,⟨⟨Z263,(R Z3210 u118 118),Z263,Z263⟩,⟨Z1103,Z3869,Z1103,Z1103⟩,Z1605,(R u103 Z2413 103)⟩,⟨⟨Z398,Z3327,Z398,Z398⟩,Z1238,(R u116 Z1856 116),(R u116 Z2660 116)⟩,⟨⟨(R (R Z640 u9 9) u14 14),Z3525,(R (R Z640 u9 9) u14 14),(R (R Z640 u9 9) u14 14)⟩,(R u89 Z1380 89),(R u103 Z2066 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u78 Z719 78) u80 80),Z3570,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,Z1413,(R u44 (R u41 Z2118 41) 44)⟩,⟨⟨Z179,(R Z3101 u108 108),Z179,Z179⟩,⟨Z989,Z3767,Z989,Z989⟩,Z1541,(R u105 Z2319 105)⟩,⟨⟨(R u78 Z293 78),Z3249,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1146 u118 118),Z3901,(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R Z1656 u80 80),(R Z2482 u108 108)⟩,⟨⟨(R u78 Z503 78),Z3392,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u89 Z1272 89),Z1933,(R u116 Z2680 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2960,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z749 u16 16),Z3615,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1437,(R u44 (R u41 Z2174 41) 44)⟩,⟨⟨(R u1 Z195 1),Z3146,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u116 Z1030 116),Z3826,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1563,Z2363⟩,⟨⟨Z331,Z3298,Z331,Z331⟩,Z1175,Z1753,(R u49 Z2530 49)⟩,⟨⟨Z547,Z3441,Z547,Z547⟩,(R u89 Z1315 89),(R u103 Z2004 103),(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3004,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z896,Z3668,Z896,Z896⟩,(R u89 Z1474 89),(R u44 Z2231 44)⟩,⟨⟨(R u65 Z232 65),Z3183,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1076,Z3855,Z1076,Z1076⟩,Z1589,Z2386⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3314,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1199,(R u103 Z1810 103),(R u49 Z2591 49)⟩,⟨⟨Z599,Z3503,Z599,Z599⟩,(R u25 Z1352 25),(R u103 Z2027 103),Z2753⟩⟩,⟨⟨⟨Z154,(R Z3047 u121 121),Z154,Z154⟩,⟨Z942,Z3729,Z942,Z942⟩,Z1513,(R u41 Z2281 41)⟩,⟨⟨(R Z272 u14 14),Z3225,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1115,Z3873,Z1115,Z1115⟩,(R (R Z1628 u24 24) u64 64),(R u103 Z2417 103)⟩,⟨⟨(R Z403 u80 80),Z3333,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1242,(R Z1866 u108 108),(R u116 Z2664 116)⟩,⟨⟨(R u78 Z648 78),Z3531,(R u78 Z648 78),(R u78 Z648 78)⟩,Z1392,Z2070,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u116 Z2872 116),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u78 Z723 78) u80 80),Z3579,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,Z1425,(R u41 Z2122 41)⟩,⟨⟨Z183,Z3109,Z183,Z183⟩,⟨(R (R Z1011 u24 24) u52 52),Z3774,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R u78 Z1545 78),Z2329⟩,⟨⟨Z303,Z3259,Z303,Z303⟩,⟨Z1161,Z3907,Z1161,Z1161⟩,Z1723,(R (R Z2487 u80 80) u108 108)⟩,⟨⟨Z512,Z3397,Z512,Z512⟩,Z1288,(R Z1947 u40 40),(R u49 Z2692 49)⟩⟩,⟨⟨⟨Z88,(R Z2970 u57 57),Z88,Z88⟩,⟨Z763,Z3619,Z763,Z763⟩,Z1442,(R u41 Z2184 41)⟩,⟨⟨(R u1 Z205 1),(R Z3156 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1036,Z3830,Z1036,Z1036⟩,Z1570,Z2367⟩,⟨⟨(R u103 Z335 103),Z3302,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1180,Z1757,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z557,Z3447,Z557,Z557⟩,(R u89 Z1319 89),(R u103 Z2011 103),Z2738⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3018,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z907 u17 17),Z3674,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u89 Z1484 89),(R u44 Z2235 44)⟩,⟨⟨(R u65 Z239 65),Z3194,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1083,Z3859,Z1083,Z1083⟩,Z1596,Z2398⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3319,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1230,Z1822,(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3509,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u25 Z1357 25),(R u103 Z2058 103),Z2791⟩⟩,⟨⟨⟨Z159,(R u44 Z3055 44),Z159,Z159⟩,⟨Z955,Z3752,Z955,Z955⟩,(R Z1523 u14 14),(R u41 Z2288 41)⟩,⟨⟨(R u78 Z281 78),Z3231,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1119 u24 24),Z3877,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2424⟩,⟨⟨Z475,Z3340,Z475,Z475⟩,Z1246,Z1881,(R u116 Z2668 116)⟩,⟨⟨Z658,Z3539,Z658,Z658⟩,Z1401,Z2074,(R u103 Z2827 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u103 Z2832 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u78 Z705 78),Z3555,(R u78 Z705 78),(R u78 Z705 78)⟩,Z1406,(R u41 Z2090 41)⟩,⟨⟨Z172,Z3082,Z172,Z172⟩,⟨Z969,Z3759,Z969,Z969⟩,(R u78 Z1534 78),(R u105 Z2303 105)⟩,⟨⟨Z286,(R Z3236 u64 64),Z286,Z286⟩,⟨Z1127,Z3883,Z1127,Z1127⟩,Z1641,Z2431⟩,⟨⟨(R u78 Z496 78),Z3357,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1251,Z1906,(R u116 Z2673 116)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u116 Z2885 116),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z740,Z3587,Z740,Z740⟩,Z1430,(R u105 Z2151 105)⟩,⟨⟨Z188,(R Z3131 u57 57),Z188,Z188⟩,⟨Z1018,Z3786,Z1018,Z1018⟩,Z1556,Z2341⟩,⟨⟨Z317,Z3291,Z317,Z317⟩,⟨Z1167,Z3915,Z1167,Z1167⟩,Z1732,(R u113 Z2506 113)⟩,⟨⟨Z531,Z3418,Z531,Z531⟩,(R u25 Z1293 25),Z1968,(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2988,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z772 u80 80),Z3639,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u25 Z1453 25),(R u105 Z2210 105)⟩,⟨⟨(R u1 Z213 1),Z3167,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1051,Z3845,Z1051,Z1051⟩,Z1582,Z2372⟩,⟨⟨Z343,Z3307,Z343,Z343⟩,Z1187,(R (R Z1786 u33 33) u39 39),(R u113 Z2558 113)⟩,⟨⟨(R u44 Z575 44),Z3467,(R u44 Z575 44),(R u44 Z575 44)⟩,(R u89 Z1324 89),(R u103 Z2016 103),Z2746⟩⟩,⟨⟨⟨Z146,Z3031,Z146,Z146⟩,⟨Z926,Z3699,Z926,Z926⟩,(R u89 Z1492 89),(R u44 Z2240 44)⟩,⟨⟨Z257,Z3207,Z257,Z257⟩,⟨(R Z1094 u81 81),Z3865,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1601,(R u103 Z2410 103)⟩,⟨⟨Z391,Z3324,Z391,Z391⟩,Z1235,Z1848,(R u113 Z2616 113)⟩,⟨⟨Z633,Z3521,Z633,Z633⟩,(R u89 Z1371 89),(R u103 Z2063 103),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2861 u40 40) u52 52) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z715 78),Z3561,(R u78 Z715 78),(R u78 Z715 78)⟩,Z1410,(R u105 Z2106 105)⟩,⟨⟨Z176,(R u116 Z3089 116),Z176,Z176⟩,⟨(R Z985 u81 81),Z3763,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u78 Z1538 78),(R u105 Z2313 105)⟩,⟨⟨(R u78 Z290 78),Z3241,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1143 u118 118),Z3893,(R Z1143 u118 118),(R Z1143 u118 118)⟩,(R Z1653 u80 80),Z2464⟩,⟨⟨Z500,Z3380,Z500,Z500⟩,(R u25 Z1257 25),(R u103 Z1913 103),(R u116 Z2677 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2957,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z746 u16 16),Z3603,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1434,Z2170⟩,⟨⟨Z192,Z3139,Z192,Z192⟩,⟨(R u116 Z1025 116),Z3821,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1560,Z2357⟩,⟨⟨Z328,Z3295,Z328,Z328⟩,(R Z1171 u24 24),Z1750,Z2522⟩,⟨⟨Z544,Z3430,Z544,Z544⟩,(R u25 Z1297 25),(R Z1974 u118 118),(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2996 u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z3651,Z883,Z883⟩,(R u25 Z1465 25),(R u44 Z2228 44)⟩,⟨⟨(R u65 Z226 65),(R Z3180 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1070,Z3850,Z1070,Z1070⟩,Z1586,Z2376⟩,⟨⟨Z347,Z3311,Z347,Z347⟩,Z1196,(R u103 Z1798 103),(R u49 Z2588 49)⟩,⟨⟨(R Z586 u16 16),Z3496,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1343 25),(R u103 Z2024 103),Z2750⟩⟩,⟨⟨⟨Z151,Z3043,Z151,Z151⟩,⟨(R Z934 u81 81),Z3706,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1504,(R u44 Z2245 44)⟩,⟨⟨Z266,Z3211,Z266,Z266⟩,⟨Z1105,Z3870,Z1105,Z1105⟩,Z1606,Z2414⟩,⟨⟨(R Z400 u80 80),Z3328,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1239,Z1857,(R u116 Z2661 116)⟩,⟨⟨(R (R Z643 u9 9) u14 14),Z3527,(R (R Z643 u9 9) u14 14),(R (R Z643 u9 9) u14 14)⟩,(R u89 Z1381 89),Z2067,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u78 Z720 78) u80 80),Z3572,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,Z1414,(R u44 (R u41 Z2119 41) 44)⟩,⟨⟨Z180,Z3105,Z180,Z180⟩,⟨Z997,Z3769,Z997,Z997⟩,(R u78 Z1542 78),(R u105 Z2320 105)⟩,⟨⟨Z296,Z3250,Z296,Z296⟩,⟨(R Z1147 u118 118),Z3902,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R Z1657 u80 80),(R (R Z2483 u80 80) u108 108)⟩,⟨⟨(R u78 Z504 78),Z3393,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u89 Z1273 89),Z1944,Z2681⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2963,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z750,Z3616,Z750,Z750⟩,Z1438,(R u41 Z2181 41)⟩,⟨⟨(R u1 Z199 1),Z3147,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u116 Z1031 116),Z3827,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1567,(R u78 Z2364 78)⟩,⟨⟨Z332,Z3299,Z332,Z332⟩,Z1176,Z1754,(R u49 Z2531 49)⟩,⟨⟨Z548,Z3443,Z548,Z548⟩,(R u89 Z1316 89),(R u103 Z2005 103),(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3005,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z898,Z3670,Z898,Z898⟩,(R u89 Z1478 89),(R u44 Z2232 44)⟩,⟨⟨(R u65 Z233 65),(R Z3184 u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1077,Z3856,Z1077,Z1077⟩,Z1593,Z2388⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3315,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1200,(R Z1815 u97 97),(R Z2600 u52 52)⟩,⟨⟨Z605,Z3505,Z605,Z605⟩,(R u25 Z1353 25),(R u103 Z2028 103),Z2754⟩⟩,⟨⟨⟨Z155,(R Z3049 u121 121),Z155,Z155⟩,⟨Z943,Z3732,Z943,Z943⟩,Z1515,(R u41 Z2282 41)⟩,⟨⟨(R u78 Z275 78),Z3226,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1116 u24 24),Z3874,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R (R Z1629 u16 16) u64 64),Z2418⟩,⟨⟨(R Z404 u80 80),Z3335,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1243,Z1871,(R u116 Z2665 116)⟩,⟨⟨(R u78 Z652 78),Z3533,(R u78 Z652 78),(R u78 Z652 78)⟩,Z1394,Z2071,(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u116 Z2873 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,Z3581,Z724,Z724⟩,Z1426,(R u41 Z2127 41)⟩,⟨⟨Z184,Z3113,Z184,Z184⟩,⟨(R (R Z1012 u24 24) u52 52),Z3776,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R u78 Z1546 78),Z2331⟩,⟨⟨Z305,Z3260,Z305,Z305⟩,⟨Z1162,Z3908,Z1162,Z1162⟩,Z1724,(R u49 Z2490 49)⟩,⟨⟨Z517,Z3399,Z517,Z517⟩,(R u25 Z1289 25),(R Z1948 u40 40),(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2971 u57 57),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z765,Z3620,Z765,Z765⟩,Z1444,(R u41 Z2186 41)⟩,⟨⟨(R u1 Z206 1),(R Z3157 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,Z3831,Z1042,Z1042⟩,Z1571,(R u78 Z2368 78)⟩,⟨⟨(R u103 Z336 103),Z3303,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1182,(R Z1761 u97 97),(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨(R Z560 u73 73),Z3449,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u89 Z1320 89),(R u103 Z2012 103),Z2742⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3020 u57 57),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z908 u17 17),Z3675,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u89 Z1485 89),(R u44 Z2236 44)⟩,⟨⟨Z244,Z3200,Z244,Z244⟩,⟨Z1084,Z3860,Z1084,Z1084⟩,Z1597,Z2401⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3320,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1231,(R u44 Z1827 44),(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨(R Z615 u108 108),Z3510,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1366,(R u103 Z2059 103),Z2792⟩⟩,⟨⟨⟨Z160,(R u44 Z3062 44),Z160,Z160⟩,⟨(R Z960 u17 17),Z3753,(R Z960 u17 17),(R Z960 u17 17)⟩,(R Z1525 u14 14),(R u41 Z2289 41)⟩,⟨⟨(R u78 Z282 78),(R Z3232 u64 64),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1121 u24 24),Z3879,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1634,(R u103 Z2425 103)⟩,⟨⟨(R (R Z480 u9 9) u14 14),Z3341,(R (R Z480 u9 9) u14 14),(R (R Z480 u9 9) u14 14)⟩,Z1247,(R (R Z1897 u33 33) u39 39),(R u116 Z2669 116)⟩,⟨⟨(R Z670 u73 73),Z3540,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1402,Z2075,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u103 Z2833 103),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u78 Z706 78),Z3557,(R u78 Z706 78),(R u78 Z706 78)⟩,Z1407,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z173,(R u116 Z3083 116),Z173,Z173⟩,⟨Z979,Z3760,Z979,Z979⟩,Z1535,(R u105 Z2307 105)⟩,⟨⟨(R u78 Z287 78),Z3238,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1129,Z3884,Z1129,Z1129⟩,Z1645,Z2435⟩,⟨⟨(R u78 Z497 78),Z3361,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1252,Z1907,(R u116 Z2674 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z742,Z3591,Z742,Z742⟩,Z1431,(R u105 Z2152 105)⟩,⟨⟨Z189,Z3133,Z189,Z189⟩,⟨(R u116 Z1019 116),Z3787,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1557,Z2343⟩,⟨⟨(R Z322 u39 39),Z3292,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1168,Z3916,Z1168,Z1168⟩,(R Z1736 u33 33),(R u113 Z2507 113)⟩,⟨⟨(R Z536 u9 9),Z3424,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1294 25),(R Z1971 u118 118),Z2705⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2990,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z773 u80 80),Z3641,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u25 Z1454 25),(R u105 Z2211 105)⟩,⟨⟨Z218,Z3168,Z218,Z218⟩,⟨Z1056,Z3847,Z1056,Z1056⟩,Z1583,(R u78 Z2373 78)⟩,⟨⟨(R u103 Z344 103),Z3308,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1191,(R (R Z1791 u33 33) u39 39),Z2575⟩,⟨⟨(R u44 Z580 44),Z3488,(R u44 Z580 44),(R u44 Z580 44)⟩,Z1340,(R u103 Z2017 103),Z2747⟩⟩,⟨⟨⟨Z147,Z3032,Z147,Z147⟩,⟨Z928,Z3701,Z928,Z928⟩,Z1497,(R u44 Z2241 44)⟩,⟨⟨Z259,(R Z3208 u118 118),Z259,Z259⟩,⟨Z1095,Z3866,Z1095,Z1095⟩,Z1602,Z2411⟩,⟨⟨Z392,Z3325,Z392,Z392⟩,Z1236,(R u116 Z1850 116),(R u113 Z2617 113)⟩,⟨⟨Z634,Z3522,Z634,Z634⟩,(R u89 Z1378 89),(R u103 Z2064 103),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R Z2862 u24 24) u52 52) u64 64),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u78 Z716 78),Z3564,(R u78 Z716 78),(R u78 Z716 78)⟩,Z1411,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z177,(R u116 Z3093 116),Z177,Z177⟩,⟨(R Z986 u81 81),Z3764,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1539,(R u105 Z2314 105)⟩,⟨⟨(R u78 Z291 78),Z3245,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1144 u118 118),Z3896,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1654,Z2469⟩,⟨⟨Z501,Z3384,Z501,Z501⟩,(R u25 Z1261 25),(R Z1922 u97 97),(R u116 Z2678 116)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2958,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z747 u16 16),Z3613,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1435,(R u44 (R u41 Z2171 41) 44)⟩,⟨⟨Z193,Z3140,Z193,Z193⟩,⟨Z1026,Z3823,Z1026,Z1026⟩,Z1561,Z2358⟩,⟨⟨Z329,Z3296,Z329,Z329⟩,(R Z1172 u24 24),Z1751,(R u49 Z2527 49)⟩,⟨⟨Z545,Z3434,Z545,Z545⟩,(R u25 Z1298 25),(R Z1975 u118 118),(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2997 u121 121),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,Z3654,Z894,Z894⟩,(R u25 Z1466 25),(R u44 Z2229 44)⟩,⟨⟨(R u65 Z227 65),(R Z3181 u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1071,Z3852,Z1071,Z1071⟩,Z1587,Z2382⟩,⟨⟨Z353,Z3312,Z353,Z353⟩,Z1197,(R u103 Z1808 103),(R u49 Z2589 49)⟩,⟨⟨Z593,Z3500,Z593,Z593⟩,(R u25 Z1344 25),(R u103 Z2025 103),Z2751⟩⟩,⟨⟨⟨Z152,Z3044,Z152,Z152⟩,⟨Z936,Z3725,Z936,Z936⟩,Z1509,(R u44 Z2247 44)⟩,⟨⟨(R Z268 u14 14),Z3223,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1112,Z3871,Z1112,Z1112⟩,Z1607,Z2415⟩,⟨⟨(R Z401 u80 80),Z3331,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1240,(R u116 Z1860 116),(R u116 Z2662 116)⟩,⟨⟨(R u78 Z646 78),Z3528,(R u78 Z646 78),(R u78 Z646 78)⟩,(R u89 Z1382 89),Z2068,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u78 Z721 78) u80 80),Z3575,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,Z1417,(R u44 (R u41 Z2120 41) 44)⟩,⟨⟨Z181,Z3107,Z181,Z181⟩,⟨Z1003,Z3771,Z1003,Z1003⟩,(R u78 Z1543 78),(R u105 Z2321 105)⟩,⟨⟨Z300,Z3253,Z300,Z300⟩,⟨Z1148,Z3903,Z1148,Z1148⟩,(R Z1658 u80 80),(R (R Z2484 u80 80) u108 108)⟩,⟨⟨Z505,Z3394,Z505,Z505⟩,(R u89 Z1277 89),(R Z1945 u40 40),(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2965,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z761,Z3617,Z761,Z761⟩,Z1439,(R u41 Z2182 41)⟩,⟨⟨(R u1 Z200 1),(R Z3152 u121 121),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u116 Z1033 116),Z3828,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1568,(R u78 Z2365 78)⟩,⟨⟨(R u103 Z333 103),Z3300,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1177,Z1755,(R u49 Z2532 49)⟩,⟨⟨Z555,Z3445,Z555,Z555⟩,(R u89 Z1317 89),(R u103 Z2006 103),Z2736⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3006,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z899,Z3671,Z899,Z899⟩,(R u89 Z1479 89),(R u44 Z2233 44)⟩,⟨⟨(R u65 Z237 65),Z3185,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1078,Z3857,Z1078,Z1078⟩,Z1594,Z2389⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3317,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1228,Z1818,(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨(R Z612 u80 80),Z3506,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1355 25),(R u103 Z2029 103),Z2787⟩⟩,⟨⟨⟨Z157,(R Z3051 u121 121),Z157,Z157⟩,⟨Z944,Z3745,Z944,Z944⟩,Z1518,(R u41 Z2283 41)⟩,⟨⟨Z276,Z3227,Z276,Z276⟩,⟨(R Z1117 u24 24),Z3875,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u103 Z2422 103)⟩,⟨⟨(R Z405 u80 80),Z3337,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1244,Z1879,(R u116 Z2666 116)⟩,⟨⟨(R u78 Z653 78),Z3534,(R u78 Z653 78),(R u78 Z653 78)⟩,Z1399,Z2072,Z2822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z736,Z3582,Z736,Z736⟩,Z1427,(R u105 Z2148 105)⟩,⟨⟨Z185,Z3115,Z185,Z185⟩,⟨(R (R Z1014 u24 24) u52 52),Z3778,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1548,Z2332⟩,⟨⟨Z306,Z3261,Z306,Z306⟩,⟨Z1164,Z3910,Z1164,Z1164⟩,Z1725,(R u49 Z2491 49)⟩,⟨⟨Z518,Z3412,Z518,Z518⟩,(R u25 Z1290 25),(R Z1950 u40 40),(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2983,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z767,Z3632,Z767,Z767⟩,Z1447,(R u105 Z2207 105)⟩,⟨⟨(R u1 Z207 1),Z3158,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1044,Z3832,Z1044,Z1044⟩,Z1572,Z2369⟩,⟨⟨Z340,Z3304,Z340,Z340⟩,Z1183,(R Z1762 u97 97),(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨(R Z562 u73 73),Z3460,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1321 89),(R u103 Z2013 103),Z2743⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3023 u57 57),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,Z3677,Z920,Z920⟩,(R u89 Z1486 89),(R u44 Z2237 44)⟩,⟨⟨Z247,Z3203,Z247,Z247⟩,⟨(R Z1090 u81 81),Z3861,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1598,(R Z2403 u39 39)⟩,⟨⟨Z385,Z3321,Z385,Z385⟩,Z1232,(R u44 Z1833 44),(R u113 Z2612 113)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3512,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u89 Z1368 89),(R u103 Z2060 103),Z2794⟩⟩,⟨⟨⟨Z161,(R u44 Z3068 44),Z161,Z161⟩,⟨(R Z962 u17 17),Z3754,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1528,(R u41 Z2293 41)⟩,⟨⟨Z283,(R Z3233 u64 64),Z283,Z283⟩,⟨Z1123,Z3880,Z1123,Z1123⟩,Z1636,(R u103 Z2426 103)⟩,⟨⟨(R (R Z481 u9 9) u14 14),Z3351,(R (R Z481 u9 9) u14 14),(R (R Z481 u9 9) u14 14)⟩,Z1248,(R u103 Z1899 103),(R u116 Z2670 116)⟩,⟨⟨(R u78 Z702 78),Z3542,(R u78 Z702 78),(R u78 Z702 78)⟩,Z1403,Z2076,(R u103 Z2829 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700642 ok700642)
