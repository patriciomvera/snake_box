import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153060609606975708) (lf 57349) (lf 57349)) (node (lf 17044376608779) (lf 3416479) (lf 17044376608779) (lf 17044376608779)) (lf 12148056213) (lf 1126021967398912154)) (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (lf 88521357598865) (lf 33539064438813) (lf 7852597349)) (node (node (lf 95118293049483) (lf 3309867) (lf 95118293049483) (lf 95118293049483)) (lf 57728185999399) (lf 112713432342661) (lf 15772246187)) (node (node (lf 114910844559501) (lf 3490127) (lf 114910844559501) (lf 114910844559501)) (lf 11142112669538808283150) (lf 1504262754990080014) (lf 68727597867093))) (node (node (node (lf 78582687194285503361908741) (lf 141304358887647) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 33537051025429) (lf 1425454) (lf 33537051025429) (lf 33537051025429)) (lf 12416639127) (lf 16980353229)) (node (node (lf 110511187435657) (lf 3522833) (lf 110511187435657) (lf 110511187435657)) (lf 8264866511433774596240) (lf 69823216672799) (lf 7986815079)) (node (node (lf 7527046286980976582794) (lf 3227955) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 828759099802157192) (lf 127007083520135) (lf 68726792233005)) (node (node (lf 46730922074117) (lf 3490145) (lf 46730922074117) (lf 46730922074117)) (lf 131403384971407) (lf 1080987069898621072) (lf 69826975031351))) (node (node (node (lf 4764803079) (lf 141304358969585) (lf 4764803079) (lf 4764803079)) (lf 121506840682637) (lf 11511308765289750364184) (lf 6376054815)) (node (node (lf 5033517067) (lf 3162395) (lf 5033517067) (lf 5033517067)) (lf 125905692598437) (lf 140200551833775) (lf 66528037642343)) (node (node (lf 25840603750407) (lf 3277117) (lf 25840603750407) (lf 25840603750407)) (lf 102816082649227) (lf 58829040082955) (lf 7449927727)) (node (node (lf 47830836387863) (lf 3359083) (lf 47830836387863) (lf 47830836387863)) (lf 11879686313) (lf 6376054807) (lf 136905775554745))) (node (node (node (lf 13356032135) (lf 9482770506747171700960) (lf 13356032135) (lf 13356032135)) (lf 122606352326799) (lf 4094124075) (lf 1153045214564942032)) (node (node (lf 42333143932939) (lf 3178789) (lf 42333143932939) (lf 42333143932939)) (lf 56628003266567) (lf 1153025970560958624) (lf 7449976939)) (node (node (lf 1187857) (lf 3293511) (lf 1187857) (lf 1187857)) (lf 11068532865973856010252) (lf 121510062301325) (lf 1657386792662171752)) (node (node (lf 3825410071) (lf 3252619) (lf 3825410071) (lf 3825410071)) (lf 1532087) (lf 8120967241) (lf 17114816747)))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 1106053) (lf 1106053)) (node (lf 87421711769739) (lf 3359103) (lf 87421711769739) (lf 87421711769739)) (lf 1499191) (lf 53332555767837)) (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (lf 123705863954577) (lf 68723570810925) (lf 7315693637)) (node (node (lf 95117487743109) (lf 3440941) (lf 95117487743109) (lf 95117487743109)) (lf 10920940888539839889416) (lf 125357748953220) (lf 68726792478797)) (node (node (lf 114910844690577) (lf 3227987) (lf 114910844690577) (lf 114910844690577)) (lf 11142328850567594819598) (lf 114912724066449) (lf 139104933028069))) (node (node (node (lf 13221568645) (lf 140204310257855) (lf 13221568645) (lf 13221568645)) (node (lf 33537050976269) (lf 1966192) (lf 33537050976269) (lf 33537050976269)) (lf 12282290327) (lf 123709890863261)) (node (node (lf 7379382255801213173892) (lf 3326229) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 55528357437477) (lf 12819325103) (lf 7449927751)) (node (node (lf 17043571204107) (lf 3391797) (lf 17043571204107) (lf 17043571204107)) (lf 58827026571307) (lf 7047028807) (lf 62129856929839)) (node (node (lf 46732801122309) (lf 3195235) (lf 46732801122309) (lf 46732801122309)) (lf 8781505959783715651726) (lf 696389) (lf 140204444672231))) (node (node (node (lf 4764917767) (lf 17249067249) (lf 4764917767) (lf 4764917767)) (lf 990878240020267148) (lf 101717107875993) (lf 15101321375)) (node (node (lf 11476770955) (lf 3326235) (lf 11476770955) (lf 11476770955)) (lf 125905692565637) (lf 17248542905) (lf 57731273269289)) (node (node (lf 87420906365067) (lf 3277119) (lf 87420906365067) (lf 87420906365067)) (lf 1053944578930204810) (lf 13758980235) (lf 140203907735783)) (node (node (lf 10256777044239291965446) (lf 3408241) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 16174686381) (lf 6510272585) (lf 140754200477880))) (node (node (node (lf 22541129293831) (lf 3219847) (lf 22541129293831) (lf 22541129293831)) (lf 122606218043535) (lf 8254906427) (lf 1153045214564843680)) (node (node (lf 42332338626565) (lf 3326245) (lf 42332338626565) (lf 42332338626565)) (lf 100617059377319) (lf 55530505183301) (lf 8255299691)) (node (node (lf 1224988445433233416) (lf 3244363) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 792728653582860428) (lf 990906280989769868) (lf 202317723697256)) (node (node (lf 101715094462613) (lf 3424633) (lf 101715094462613) (lf 101715094462613)) (lf 3825639461) (lf 12691792315561036808216) (lf 68727732084829)))) (node (node (node (node (lf 1089541) (lf 69826438225983) (lf 1089541) (lf 1089541)) (node (lf 10537361547) (lf 3506559) (lf 10537361547) (lf 10537361547)) (lf 4228309015) (lf 68725718556749)) (node (node (lf 110512261111943) (lf 3358987) (lf 110512261111943) (lf 110512261111943)) (lf 123705863938201) (lf 11658900734477227950124) (lf 6778560549)) (node (node (lf 112711552868493) (lf 3359023) (lf 112711552868493) (lf 112711552868493)) (lf 92919941079177) (lf 6912811079) (lf 62129722662989)) (node (node (lf 7674638256168252850316) (lf 3178841) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 131403519221931) (lf 132506252353737) (lf 138555110105268))) (node (node (node (lf 11074183301) (lf 9445881521099733975230) (lf 11074183301) (lf 11074183301)) (lf 10478164998020038606868) (lf 1515577) (lf 1826911)) (node (node (lf 1006739467) (lf 3293463) (lf 1006739467) (lf 1006739467)) (lf 55528894341157) (lf 12819292319) (lf 6912794663)) (node (node (lf 25839664226311) (lf 3424567) (lf 25839664226311) (lf 25839664226311)) (lf 10994736881380184383498) (lf 114362699792580) (lf 8523751535)) (node (node (lf 99516339658901) (lf 3342691) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 7852433477) (lf 136356019617974))) (node (node (node (lf 10134560903) (lf 17249050873) (lf 10134560903) (lf 10134560903)) (lf 52228882915343) (lf 101716973658265) (lf 1843297)) (node (node (lf 11476885643) (lf 3490077) (lf 11476885643) (lf 11476885643)) (lf 30239724216359) (lf 12416589985) (lf 66527500738601)) (node (node (lf 96217938927759) (lf 3178821) (lf 96217938927759) (lf 96217938927759)) (lf 59926403964941) (lf 51132458688525) (lf 140203773452463)) (node (node (lf 100615985488007) (lf 3506545) (lf 100615985488007) (lf 100615985488007)) (lf 16174686353) (lf 5839069209) (lf 69827377979451))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (lf 8191210140627843104918) (lf 94905178124558541550600218) (lf 876647)) (node (node (lf 24740957888517) (lf 3309863) (lf 24740957888517) (lf 24740957888517)) (lf 127005875314855) (lf 55531042086981) (lf 8255266859)) (node (node (lf 88520417992841) (lf 3375437) (lf 88520417992841) (lf 88520417992841)) (lf 96768634421388) (lf 5033746447) (lf 141303419117745)) (node (node (lf 101715094446217) (lf 3162491) (lf 101715094446217) (lf 101715094446217)) (lf 7852236853) (lf 2056413) (lf 68727329366109)))) (node (node (node (node (lf 1409392645) (lf 14093884496544365527102) (lf 1409392645) (lf 1409392645)) (node (lf 12550660251) (lf 1277980) (lf 12550660251) (lf 12550660251)) (lf 7986405399) (lf 12839492372788570325020)) (node (node (lf 92919001325701) (lf 3408145) (lf 92919001325701) (lf 92919001325701)) (lf 10805780625) (lf 69823216705583) (lf 15369543845)) (node (node (lf 112711552966797) (lf 3506479) (lf 112711552966797) (lf 112711552966797)) (lf 828759099802173604) (lf 6912925767) (lf 62129722466349)) (node (node (lf 15944596496389) (lf 3375457) (lf 15944596496389) (lf 15944596496389)) (lf 105015105904807) (lf 1080987069898653896) (lf 69827109511271))) (node (node (node (lf 1105927) (lf 141304359002361) (lf 1105927) (lf 1105927)) (lf 121506840682651) (lf 31339638497305) (lf 8523620447)) (node (node (lf 2885804043) (lf 3424537) (lf 2885804043) (lf 2885804043)) (lf 10773348927599102173188) (lf 17114325151) (lf 16040911015)) (node (node (lf 3154255887) (lf 3326265) (lf 3154255887) (lf 3154255887)) (lf 129204361732267) (lf 114362699776136) (lf 69826438324271)) (node (node (lf 98966516703364) (lf 3539301) (lf 98966516703364) (lf 98966516703364)) (lf 132503030849705) (lf 712775) (lf 8121147497))) (node (node (node (lf 11208351879) (lf 141303956250849) (lf 11208351879) (lf 11208351879)) (lf 10551960982613777399822) (lf 136901614182553) (lf 141302345490641)) (node (node (lf 15944059559947) (lf 3440927) (lf 15944059559947) (lf 15944059559947)) (lf 56628540153895) (lf 104465954111648) (lf 62129453998121)) (node (node (lf 783705509597364358) (lf 3342661) (lf 783705509597364358) (lf 783705509597364358)) (lf 11068316684945203691532) (lf 12249124496039062568972) (lf 1144046262788341934)) (node (node (lf 1253401) (lf 3277173) (lf 1253401) (lf 1253401)) (lf 483383) (lf 6510256153) (lf 140204713140411))) (node (node (node (lf 40134925950981) (lf 3350935) (lf 40134925950981) (lf 40134925950981)) (lf 88521357631641) (lf 12550758555) (lf 1925351)) (node (node (lf 81000834017453136196747268) (lf 3457321) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1035927981128999046) (lf 11953868503918762827780) (lf 16040943819)) (node (node (lf 97316510998665) (lf 3539277) (lf 97316510998665) (lf 97316510998665)) (lf 34637770743823) (lf 1504262754990112838) (lf 1153054011731607728)) (node (node (lf 828746454143238280) (lf 3277179) (lf 828746454143238280) (lf 828746454143238280)) (lf 93091568025198314593222676) (lf 1826971) (lf 14020088513050675216444))))) (node (node (node (node (node (lf 90117) (lf 140754468946140) (lf 90117) (lf 90117)) (node (lf 32437673631771) (lf 3473789) (lf 32437673631771) (lf 32437673631771)) (lf 16443154597) (lf 1810525)) (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10805829785) (lf 68723570860077) (lf 7047258181)) (node (node (lf 112710479093899) (lf 3326251) (lf 112710479093899) (lf 112710479093899)) (lf 57727112241161) (lf 125907571875973) (lf 68727060930667)) (node (node (lf 97317584773257) (lf 3539279) (lf 97317584773257) (lf 97317584773257)) (lf 11142328850567594852390) (lf 12322920488879004368910) (lf 68727597867061))) (node (node (node (lf 9463472261) (lf 140204578889919) (lf 9463472261) (lf 9463472261)) (node (lf 33537051025421) (lf 1638472) (lf 33537051025421) (lf 33537051025421)) (lf 12819292327) (lf 14832738461)) (node (node (lf 110512261177481) (lf 3178773) (lf 110512261177481) (lf 110512261177481)) (lf 1351717) (lf 69823216607263) (lf 7047274567)) (node (node (lf 7527046286980775231620) (lf 3277107) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1400875) (lf 15436669062) (lf 1957999)) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (lf 131404458746023) (lf 712789) (lf 13798732086666477748310))) (node (node (node (lf 1543626759) (lf 141304358969569) (lf 1543626759) (lf 1543626759)) (lf 720662262378037388) (lf 12416639145) (lf 69825364418591)) (node (node (lf 80396297311661228071944203) (lf 3244315) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 125906229469349) (lf 140200551768223) (lf 62129454243913)) (node (node (lf 2080497671) (lf 3309885) (lf 2080497671) (lf 2080497671)) (lf 129205167055019) (lf 7181262859) (lf 8523735087)) (node (node (lf 30238650327047) (lf 3391851) (lf 30238650327047) (lf 30238650327047)) (lf 97318390276241) (lf 7986667591) (lf 140754200477940))) (node (node (node (lf 7305658333200028598407) (lf 3162371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 105014032031895) (lf 4094124059) (lf 1013431976714698912)) (node (node (lf 42334217674763) (lf 3227941) (lf 42334217674763) (lf 42334217674763)) (lf 56628540137479) (lf 140749837828256) (lf 8255283307)) (node (node (lf 9346855575561) (lf 3342663) (lf 9346855575561) (lf 9346855575561)) (lf 97318390292645) (lf 990906280989769924) (lf 1657386792662171752)) (node (node (lf 3825410069) (lf 3277175) (lf 3825410069) (lf 3825410069)) (lf 12483739828) (lf 6510157849) (lf 17114816699)))) (node (node (node (node (lf 1138821) (lf 69827243728959) (lf 1138821) (lf 1138821)) (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 3825655847) (lf 68725987057741)) (node (node (lf 110510650499207) (lf 3424519) (lf 110510650499207) (lf 110510650499207)) (lf 15100813471) (lf 68723570810909) (lf 7315693605)) (node (node (lf 112709673787525) (lf 3457325) (lf 112709673787525) (lf 112709673787525)) (lf 10920940896786378440712) (lf 125358017388676) (lf 68726792478765)) (node (node (lf 6493974569610265067656) (lf 3277139) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91277957943849737030778894) (lf 132506252353741) (lf 139104933028021))) (node (node (node (lf 10000375941) (lf 140203773386943) (lf 10000375941) (lf 10000375941)) (node (lf 51129237020685) (lf 2031736) (lf 51129237020685) (lf 51129237020685)) (lf 16577388711) (lf 139103322218653)) (node (node (lf 7379454313395251101828) (lf 3211543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 29139809902597) (lf 12819325087) (lf 7449927719)) (node (node (lf 25839664226315) (lf 3473717) (lf 25839664226315) (lf 25839664226315)) (lf 32438747488267) (lf 4899528713) (lf 69826572574823)) (node (node (lf 10182981059645284720644) (lf 3228003) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 8781505959783715618958) (lf 958549) (lf 140204444672183))) (node (node (node (lf 4765048839) (lf 17249067233) (lf 4765048839) (lf 4765048839)) (lf 990879889489035404) (lf 12416622761) (lf 140202833862815)) (node (node (lf 13624254603) (lf 3375389) (lf 13624254603) (lf 13624254603)) (lf 1026919682362613892) (lf 12819243169) (lf 66528037642341)) (node (node (lf 96216999387275) (lf 3326271) (lf 96216999387275) (lf 96216999387275)) (lf 1053944579064422538) (lf 15772246155) (lf 132507192058031)) (node (node (lf 87421443301511) (lf 3441009) (lf 87421443301511) (lf 87421443301511)) (lf 132503030833297) (lf 8120967255) (lf 140754200461496))) (node (node (node (lf 40133315338247) (lf 3227907) (lf 40133315338247) (lf 40133315338247)) (lf 122608365592727) (lf 3959775259) (lf 1153045214430625952)) (node (node (lf 24740957921293) (lf 3211559) (lf 24740957921293) (lf 24740957921293)) (lf 96218610196615) (lf 42336097181701) (lf 7449960523)) (node (node (lf 149534722342924) (lf 3260747) (lf 149534722342924) (lf 149534722342924)) (lf 96768634470564) (lf 990904631520952460) (lf 141303419363537)) (node (node (lf 101715094462601) (lf 3449251) (lf 101715094462601) (lf 101715094462601)) (lf 3825639445) (lf 12691900401952093700120) (lf 68727732019293)))) (node (node (node (node (lf 872488965) (lf 14093884496544902529118) (lf 872488965) (lf 872488965)) (node (lf 12550643867) (lf 3539327) (lf 12550643867) (lf 12550643867)) (lf 7986470967) (lf 51132995575837)) (node (node (lf 84122371432581) (lf 3391755) (lf 84122371432581) (lf 84122371432581)) (lf 10805813393) (lf 11658900734477227950108) (lf 107598678076773038304034852)) (node (node (lf 95118293049477) (lf 3408175) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 4899528711) (lf 62129722662957)) (node (node (lf 7674638256168252850312) (lf 3211609) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524477583) (lf 123709085524113) (lf 136355885383860))) (node (node (node (lf 13221666949) (lf 9445881521099197104318) (lf 13221666949) (lf 13221666949)) (lf 10478164998020038606860) (lf 31339772715033) (lf 6510338135)) (node (node (lf 1812045835) (lf 3326231) (lf 1812045835) (lf 1812045835)) (lf 55528894275589) (lf 17114325175) (lf 108203214782563847118569510)) (node (node (lf 1140973575) (lf 3473719) (lf 1140973575) (lf 1140973575)) (lf 10994736881380318601226) (lf 936859236700815496) (lf 69826572574767)) (node (node (lf 99516071190661) (lf 3391845) (lf 99516071190661) (lf 99516071190661)) (lf 97318524526737) (lf 5704818709) (lf 139654554501302))) (node (node (node (lf 11208302727) (lf 141304224686305) (lf 11208302727) (lf 11208302727)) (lf 10551816850382935736334) (lf 12416524441) (lf 6510338141)) (node (node (lf 13624500363) (lf 3522845) (lf 13624500363) (lf 13624500363)) (lf 25841275035655) (lf 17248493745) (lf 57731139051561)) (node (node (lf 96217938911371) (lf 3227973) (lf 96217938911371) (lf 96217938911371)) (lf 33538124849165) (lf 59929625468997) (lf 1144046262788374758)) (node (node (lf 100066162573463) (lf 3539313) (lf 100066162573463) (lf 100066162573463)) (lf 8855234388183685070992) (lf 8120885273) (lf 1702428837122228282))) (node (node (node (lf 22541129293829) (lf 3293443) (lf 22541129293829) (lf 22541129293829)) (lf 8191210140627843104910) (lf 12819325099) (lf 194620672491620)) (node (node (lf 42333143932933) (lf 3326247) (lf 42333143932933) (lf 42333143932933)) (lf 127004935774343) (lf 46734412128261) (lf 7181262891)) (node (node (lf 97316511015049) (lf 3391821) (lf 97316511015049) (lf 97316511015049)) (lf 1433647) (lf 7449862219) (lf 140753663541456)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557072917) (lf 1810587) (lf 68727329235005)))) (node (node (node (node (lf 2483200005) (lf 14093884494345342271550) (lf 2483200005) (lf 2483200005)) (node (lf 12550627467) (lf 1294366) (lf 12550627467) (lf 12550627467)) (lf 93696104730989123407757334) (lf 15101305037)) (node (node (lf 110511187370117) (lf 3440913) (lf 110511187370117) (lf 110511187370117)) (lf 123705863905425) (lf 69823216705567) (lf 134155788124324)) (node (node (lf 6346382602072256233604) (lf 3522863) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 792726454291169416) (lf 5839052807) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 3408225) (lf 29139004497941) (lf 29139004497941)) (lf 96218744414351) (lf 1008921229187940496) (lf 69827109511255))) (node (node (node (lf 1006706695) (lf 141304359002353) (lf 1006706695) (lf 1006706695)) (lf 86322065875085) (lf 66524279119913) (lf 6510338079)) (node (node (lf 5033287691) (lf 3473689) (lf 5033287691) (lf 5033287691)) (lf 10773348927599370608644) (lf 105015911243935) (lf 16577781927)) (node (node (lf 25840603750411) (lf 3506491) (lf 25840603750411) (lf 25840603750411)) (lf 102815948431499) (lf 1663051) (lf 7449960495)) (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (lf 11879702673) (lf 974935) (lf 8121131113))) (node (node (node (lf 13355835527) (lf 17249018097) (lf 13355835527) (lf 13355835527)) (lf 10551960982613777367054) (lf 9150418326558640242840) (lf 141302345474257)) (node (node (lf 24740152582155) (lf 3473695) (lf 24740152582155) (lf 24740152582155)) (lf 56627600613383) (lf 140750240546992) (lf 66527500509225)) (node (node (lf 783713206245908618) (lf 3211591) (lf 783713206245908618) (lf 783713206245908618)) (lf 11068532865973856059428) (lf 12249124504285601153036) (lf 1144045712696983726)) (node (node (lf 31337759301653) (lf 3309941) (lf 31337759301653) (lf 31337759301653)) (lf 168229171806260) (lf 8120868937) (lf 16980599019))) (node (node (node (lf 22541666230281) (lf 3391749) (lf 22541666230281) (lf 22541666230281)) (lf 88521357631633) (lf 16845856939) (lf 15705358564)) (node (node (lf 86321394720907) (lf 3522857) (lf 86321394720907) (lf 86321394720907)) (lf 1035927981531652230) (lf 11953940565910847266820) (lf 16040943787)) (node (node (lf 114908697043081) (lf 3359055) (lf 114908697043081) (lf 114908697043081)) (lf 61027123585067) (lf 1504253957554880526) (lf 140753663295664)) (node (node (lf 828750302635278472) (lf 3309947) (lf 828750302635278472) (lf 828750302635278472)) (lf 12416622757) (lf 2056395) (lf 14020088513050138345532))))) (node (node (node (node (node (lf 90119) (lf 139105000128732) (lf 90119) (lf 90119)) (node (lf 1270046982634954762) (lf 3506557) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 16443154581) (lf 53332555767885)) (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 123705863954585) (lf 68723570860061) (lf 7047258149)) (node (node (lf 112711552835723) (lf 3375405) (lf 112711552835723) (lf 112711552835723)) (lf 10920724715757726105608) (lf 125907840311429) (lf 62129722712141)) (node (node (lf 114909770817673) (lf 3162451) (lf 114909770817673) (lf 114909770817673)) (lf 11142328842320922066958) (lf 123709085556937) (lf 66528306045013))) (node (node (node (lf 10000343173) (lf 140204310388959) (lf 10000343173) (lf 10000343173)) (node (lf 51129237069837) (lf 1671244) (lf 51129237069837) (lf 51129237069837)) (lf 12819292311) (lf 16980353181)) (node (node (lf 110512261243017) (lf 3277077) (lf 110512261243017) (lf 110512261243017)) (lf 29140078370853) (lf 11732696719070832541742) (lf 7047274535)) (node (node (lf 7527046286980976582788) (lf 3309875) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 32438747504683) (lf 1646665) (lf 69826572574827)) (node (node (lf 46731190509573) (lf 3539297) (lf 46731190509573) (lf 46731190509573)) (lf 7010555477762724118670) (lf 22683500628) (lf 13798705064517816729654))) (node (node (node (lf 4764852231) (lf 17249067257) (lf 4764852231) (lf 4764852231)) (lf 990879889489084564) (lf 12416639129) (lf 8523603999)) (node (node (lf 9597722763) (lf 3277083) (lf 9597722763) (lf 9597722763)) (lf 99517413499013) (lf 9371806279240076607646) (lf 62129454243881)) (node (node (lf 3154239495) (lf 3211583) (lf 3154239495) (lf 3154239495)) (lf 1053944579064430763) (lf 1486246156249423882) (lf 140203907735787)) (node (node (lf 47830836371463) (lf 3285391) (lf 47830836371463) (lf 47830836371463)) (lf 132503030833321) (lf 5839052823) (lf 1153058410315284664))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 105014032031887) (lf 8254890043) (lf 1153045214564941984)) (node (node (lf 15944059559941) (lf 3260709) (lf 15944059559941) (lf 15944059559941)) (lf 10847144912192706764806) (lf 1613893) (lf 7315742795)) (node (node (lf 1224988445433233416) (lf 3424585) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 97318390292621) (lf 8117504253868195217548) (lf 202317723713644)) (node (node (lf 10330428896601853558792) (lf 3309943) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1482805) (lf 8120967193) (lf 2072701)))) (node (node (node (node (lf 1138823) (lf 69827243532351) (lf 1138823) (lf 1138823)) (node (lf 10671595675) (lf 3408255) (lf 10671595675) (lf 10671595675)) (lf 7986421815) (lf 53332555702301)) (node (node (lf 92919001325703) (lf 3178761) (lf 92919001325703) (lf 92919001325703)) (lf 88521223381137) (lf 68723570745373) (lf 7852564549)) (node (node (lf 95118293082253) (lf 3506477) (lf 95118293082253) (lf 95118293082253)) (lf 10920940896786378424328) (lf 1630279) (lf 59930564993069)) (node (node (lf 7674566190327676371080) (lf 3293523) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524510375) (lf 123709085556881) (lf 136905641205941))) (node (node (node (lf 11074117765) (lf 9445881521099734106334) (lf 11074117765) (lf 11074117765)) (node (lf 10478020865789331144716) (lf 2064508) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 16577388695) (lf 139103053652125)) (node (node (lf 7379454317793297612932) (lf 3227927) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 55528894308389) (lf 17114325179) (lf 7986798663)) (node (node (lf 1140973579) (lf 3506485) (lf 1140973579) (lf 1140973579)) (lf 58827831894059) (lf 7047028805) (lf 7584211047)) (node (node (lf 10182981059645553156100) (lf 3260771) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 8781505959233624260750) (lf 696341) (lf 136905775440055))) (node (node (node (lf 79187223900077411688054791) (lf 141304224751857) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1302559) (lf 12416622745) (lf 17114587295)) (node (node (lf 10403045515) (lf 3391773) (lf 10403045515) (lf 10403045515)) (lf 1026919682631049348) (lf 17248542897) (lf 62129454227529)) (node (node (lf 87420906365063) (lf 3350935) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 128656552321162) (lf 140203907735727)) (node (node (lf 100615985504407) (lf 3457393) (lf 100615985504407) (lf 100615985504407)) (lf 11879653521) (lf 6510272537) (lf 2056315))) (node (node (node (lf 22541666164743) (lf 3252619) (lf 22541666164743) (lf 22541666164743)) (lf 7010483411371519295630) (lf 8254873643) (lf 843877)) (node (node (lf 42333143965709) (lf 3227943) (lf 42333143965709) (lf 42333143965709)) (lf 127005338443943) (lf 55531042054213) (lf 7449960491)) (node (node (lf 149534722342920) (lf 3293515) (lf 149534722342920) (lf 149534722342920)) (lf 96768634470540) (lf 990906280989720716) (lf 141303419363505)) (node (node (lf 88520954912905) (lf 3506553) (lf 88520954912905) (lf 88520954912905)) (lf 7852204085) (lf 1827037) (lf 68727732019261)))) (node (node (node (node (lf 2483101701) (lf 14093884496544902529086) (lf 2483101701) (lf 2483101701)) (node (lf 102815008776331) (lf 1179664) (lf 102815008776331) (lf 102815008776331)) (lf 3691307031) (lf 68725718556701)) (node (node (lf 92918464454789) (lf 3178765) (lf 92918464454789) (lf 92918464454789)) (lf 123705863938193) (lf 1564735) (lf 16443547845)) (node (node (lf 112710479093893) (lf 3440943) (lf 112710479093893) (lf 112710479093893)) (lf 101716168319113) (lf 56630687899719) (lf 68727060930637)) (node (node (lf 7674638256168252833928) (lf 3244381) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 131403519221927) (lf 132505178546321) (lf 138554908639412))) (node (node (node (lf 13221798021) (lf 9445881518900173848766) (lf 13221798021) (lf 13221798021)) (lf 85837127663780156267462668) (lf 66524279136297) (lf 69825498701911)) (node (node (lf 2885787659) (lf 3375385) (lf 2885787659) (lf 2885787659)) (lf 10773132750418941878276) (lf 12819226783) (lf 16577847527)) (node (node (lf 25840603766799) (lf 3506487) (lf 25840603766799) (lf 25840603766799)) (lf 102816082665643) (lf 110514207752328) (lf 7584210991)) (node (node (lf 85772108734596) (lf 3424613) (lf 85772108734596) (lf 85772108734596)) (lf 11879702697) (lf 7852433429) (lf 2039929))) (node (node (node (lf 13355786375) (lf 17249050865) (lf 13355786375) (lf 13355786375)) (lf 10551960965571011592206) (lf 16711622825) (lf 193520556818524)) (node (node (lf 7453250302387237781643) (lf 3359007) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 56628003282983) (lf 17248493729) (lf 66528037642313)) (node (node (lf 96217938911367) (lf 3260741) (lf 96217938911367) (lf 96217938911367)) (lf 59927477723173) (lf 12249124504285601153092) (lf 1080995317913796782)) (node (node (lf 100065759912070) (lf 3178869) (lf 100065759912070) (lf 100065759912070)) (lf 450613) (lf 6510256201) (lf 1702429936633856058))) (node (node (node (lf 40133315338245) (lf 3318163) (lf 40133315338245) (lf 40133315338245)) (lf 8191210140627843072142) (lf 12819325083) (lf 1892581)) (node (node (lf 42334217674757) (lf 3408169) (lf 42334217674757) (lf 42334217674757)) (lf 127005875364007) (lf 55530505150469) (lf 109412288176133265261412394)) (node (node (lf 114908697059465) (lf 3457357) (lf 114908697059465) (lf 114908697059465)) (lf 34637770743847) (lf 6375956495) (lf 140753663541424)) (node (node (lf 720660063086346376) (lf 3219847) (lf 720660063086346376) (lf 720660063086346376)) (lf 7852171301) (lf 1827019) (lf 14020088513050675347548)))) (node (node (node (node (lf 4630683653) (lf 115457101795695841518534718) (lf 4630683653) (lf 4630683653)) (node (lf 1286173) (lf 1376296) (lf 1286173) (lf 1286173)) (lf 12819308727) (lf 16980386013)) (node (node (lf 110512261111941) (lf 3457297) (lf 110512261111941) (lf 110512261111941)) (lf 15100813465) (lf 34638307647519) (lf 1892455)) (node (node (lf 7526974222789667537028) (lf 3162419) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 828755251310133384) (lf 6912794631) (lf 68726792429613)) (node (node (lf 46731190542357) (lf 3440993) (lf 46731190542357) (lf 46731190542357)) (lf 131403384971431) (lf 1080978823225868432) (lf 69827109511223))) (node (node (node (lf 1543577607) (lf 141304359002337) (lf 1543577607) (lf 1543577607)) (lf 121506572230805) (lf 66524279119897) (lf 69825498701855)) (node (node (lf 2885902347) (lf 3490073) (lf 2885902347) (lf 2885902347)) (lf 99517413531813) (lf 140200551866543) (lf 15503777959)) (node (node (lf 2080497675) (lf 3178813) (lf 2080497675) (lf 2080497675)) (lf 129205167038635) (lf 7181279307) (lf 8523735143)) (node (node (lf 17044108140551) (lf 3424615) (lf 17044108140551) (lf 17044108140551)) (lf 16174686383) (lf 712727) (lf 8121131065))) (node (node (node (lf 11208417415) (lf 17249018081) (lf 11208417415) (lf 11208417415)) (lf 86441664369572064459407374) (lf 1531963) (lf 123709890896033)) (node (node (lf 42332338626571) (lf 3490079) (lf 42332338626571) (lf 42332338626571)) (lf 30239724199943) (lf 140750240546976) (lf 108807751456828358694338600)) (node (node (lf 783713206245908614) (lf 3227975) (lf 783713206245908614) (lf 783713206245908614)) (lf 11068532857727317475340) (lf 12249124504285601103884) (lf 1974385)) (node (node (lf 1677910037) (lf 3211639) (lf 1677910037) (lf 1677910037)) (lf 1499317) (lf 5704851481) (lf 139105067163835))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (lf 10805829789) (lf 16845856923) (lf 1876069)) (node (node (lf 95117487743115) (lf 3244331) (lf 95117487743115) (lf 95117487743115)) (lf 1384489) (lf 11953940565911115702276) (lf 16846250187)) (node (node (lf 97317584773261) (lf 3408207) (lf 97317584773261) (lf 97317584773261)) (lf 61026049810447) (lf 1504262753647902734) (lf 2007157)) (node (node (lf 828750302635262088) (lf 3342715) (lf 828750302635262088) (lf 828750302635262088)) (lf 12416622741) (lf 1663131) (lf 14020088509751603462204))))) (node (node (node (node (node (lf 141837671120900) (lf 140754468896988) (lf 141837671120900) (lf 141837671120900)) (node (lf 1270046982769172490) (lf 3539325) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 1098979476296204436) (lf 68725987057749)) (node (node (lf 84122371432583) (lf 3358983) (lf 84122371432583) (lf 84122371432583)) (lf 10805829777) (lf 33538661785629) (lf 7852630117)) (node (node (lf 86321394720901) (lf 3391789) (lf 86321394720901) (lf 86321394720901)) (lf 10920940896786378440740) (lf 112163609419908) (lf 62129722712109)) (node (node (lf 114910844559497) (lf 3195219) (lf 114910844559497) (lf 114910844559497)) (lf 11142328850567594852366) (lf 132505178579145) (lf 13724918087123332661300))) (node (node (node (lf 11074084997) (lf 140204310388927) (lf 11074084997) (lf 11074084997)) (node (lf 51131384569883) (lf 1835104) (lf 51131384569883) (lf 51131384569883)) (lf 16577454263) (lf 139103322218701)) (node (node (lf 6198790635083801870468) (lf 3293461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 24741763391493) (lf 11732696719070832541726) (lf 7986864231)) (node (node (lf 1171471) (lf 3326259) (lf 1171471) (lf 1171471)) (lf 25841543503883) (lf 4899528773) (lf 7584211051)) (node (node (lf 46732801187861) (lf 3162467) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715651750) (lf 761941) (lf 13798732086115580952630))) (node (node (node (lf 2617434119) (lf 141304358904033) (lf 2617434119) (lf 2617434119)) (lf 990879889489084556) (lf 16711622839) (lf 17114603743)) (node (node (lf 10403029131) (lf 3293467) (lf 10403029131) (lf 10403029131)) (lf 125906229502117) (lf 12819308705) (lf 66527500754985)) (node (node (lf 3154370575) (lf 3244351) (lf 3154370575) (lf 3154370575)) (lf 1053937981860438154) (lf 15772262603) (lf 132507192090799)) (node (node (lf 10256777044238889312262) (lf 3375473) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 11879686289) (lf 7986667543) (lf 136905708437688))) (node (node (node (lf 13745036271623) (lf 3195139) (lf 13745036271623) (lf 13745036271623)) (lf 105014031999119) (lf 4228341787) (lf 9445746397716005126304)) (node (node (lf 24740152582149) (lf 3309861) (lf 24740152582149) (lf 24740152582149)) (lf 10847144912193109417990) (lf 46734412161093) (lf 7315742763)) (node (node (lf 1224988445433233416) (lf 3195211) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 95119232770189) (lf 936861435992506508) (lf 202317723713640)) (node (node (lf 84122774184073) (lf 3342711) (lf 84122774184073) (lf 84122774184073)) (lf 4094107701) (lf 8120770585) (lf 68727732084845)))) (node (node (node (node (lf 9262121092) (lf 69826975096895) (lf 9262121092) (lf 9262121092)) (node (lf 102814874558603) (lf 3473791) (lf 102814874558603) (lf 102814874558603)) (lf 4228309031) (lf 68725987057693)) (node (node (lf 110511187370119) (lf 3293449) (lf 110511187370119) (lf 110511187370119)) (lf 10805813401) (lf 11658617006051033448476) (lf 7852564517)) (node (node (lf 112710479126669) (lf 3522861) (lf 112710479126669) (lf 112710479126669)) (lf 101716168335525) (lf 5839069255) (lf 68727060930661)) (node (node (lf 7674638247921714299016) (lf 3342675) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524510351) (lf 132505178579089) (lf 139104664461493))) (node (node (node (lf 13221601413) (lf 9445881521099734106302) (lf 13221601413) (lf 13221601413)) (node (lf 10478164980977407000588) (lf 2080894) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 9076653869361651826838) (lf 1135030266232406172)) (node (node (lf 1138699) (lf 3277079) (lf 1138699) (lf 1138699)) (lf 55528088969221) (lf 12819292335) (lf 7986798631)) (node (node (lf 17043571204103) (lf 3522869) (lf 17043571204103) (lf 17043571204103)) (lf 10994736874783114616842) (lf 12101532526851584983048) (lf 62129856897071)) (node (node (lf 86321931657349) (lf 3309923) (lf 86321931657349) (lf 86321931657349)) (lf 97318524526761) (lf 6241820741) (lf 140204310323383))) (node (node (node (lf 9597689991) (lf 141304224751841) (lf 9597689991) (lf 9597689991)) (lf 52228882915351) (lf 16711622837) (lf 139653010940062)) (node (node (lf 11476787339) (lf 3473693) (lf 11476787339) (lf 11476787339)) (lf 1368103) (lf 17248542881) (lf 62129454227497)) (node (node (lf 96216999387271) (lf 3547567) (lf 96216999387271) (lf 96216999387271)) (lf 59926403964965) (lf 1679437) (lf 140203773485231)) (node (node (lf 100615582834823) (lf 3482023) (lf 100615582834823) (lf 100615582834823)) (lf 16174686377) (lf 8120885321) (lf 69827377979499))) (node (node (node (lf 40134925950983) (lf 3260675) (lf 40134925950983) (lf 40134925950983)) (lf 8191075032088930599054) (lf 8254873627) (lf 876645)) (node (node (lf 42334217707533) (lf 3260711) (lf 42334217707533) (lf 42334217707533)) (lf 100616656707719) (lf 55530236715013) (lf 8255266891)) (node (node (lf 149534722326536) (lf 3342667) (lf 149534722326536) (lf 149534722326536)) (lf 95119165653132) (lf 7449698375) (lf 132507191877809)) (node (node (lf 101715631349909) (lf 3539321) (lf 101715631349909) (lf 101715631349909)) (lf 4094074901) (lf 1810635) (lf 68727731888189)))) (node (node (node (node (lf 4630585349) (lf 14093884496544902398014) (lf 4630585349) (lf 4630585349)) (node (lf 10671579275) (lf 1245208) (lf 10671579275) (lf 10671579275)) (lf 7986405415) (lf 68725718491165)) (node (node (lf 110510650499205) (lf 3375377) (lf 110510650499205) (lf 110510650499205)) (lf 15100813469) (lf 34638576082975) (lf 16443547813)) (node (node (lf 112711552835717) (lf 3457327) (lf 112711552835717) (lf 112711552835717)) (lf 6789194545579406164104) (lf 47833655336967) (lf 68727060930605)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (lf 131403519221903) (lf 132506252353681) (lf 2023543))) (node (node (node (lf 7231862348606289805445) (lf 9408965512754617893054) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10478164998020038557708) (lf 66524279136281) (lf 53332690001951)) (node (node (lf 5033271307) (lf 3408153) (lf 5033271307) (lf 5033271307)) (lf 10773348923201055662084) (lf 17114325167) (lf 16040911047)) (node (node (lf 2080514063) (lf 3211577) (lf 2080514063) (lf 2080514063)) (lf 96218878664843) (lf 114362699792520) (lf 8523735147)) (node (node (lf 98966248267908) (lf 3506533) (lf 98966248267908) (lf 98966248267908)) (lf 97318524493969) (lf 778327) (lf 66528440393785))) (node (node (node (lf 10134610055) (lf 17249050849) (lf 10134610055) (lf 10134610055)) (lf 10551960982613777399830) (lf 16711622809) (lf 123710025212113)) (node (node (lf 1155085) (lf 3408159) (lf 1155085) (lf 1155085)) (lf 30239321546759) (lf 17248428193) (lf 66528037642281)) (node (node (lf 711647915559436422) (lf 3293509) (lf 711647915559436422) (lf 711647915559436422)) (lf 59926403915789) (lf 12249052438445024641036) (lf 1144046262788374702)) (node (node (lf 100066162565254) (lf 3195253) (lf 100066162565254) (lf 100066162565254)) (lf 483381) (lf 8120967253) (lf 17114833147))) (node (node (node (lf 22541666164741) (lf 3326211) (lf 22541666164741) (lf 22541666164741)) (lf 8191210140077751713934) (lf 16845889723) (lf 1925349)) (node (node (lf 42334217805837) (lf 3424553) (lf 42334217805837) (lf 42334217805837)) (lf 127005338427527) (lf 55531042021381) (lf 16846282987)) (node (node (lf 114910844559503) (lf 3490125) (lf 114910844559503) (lf 114910844559503)) (lf 25841409253391) (lf 7449698319) (lf 132507124760752)) (node (node (lf 828750302635278484) (lf 3244411) (lf 828750302635278484) (lf 828750302635278484)) (lf 7852171285) (lf 2056415) (lf 14020088513050675347516)))) (node (node (node (node (lf 4630814725) (lf 141304358985951) (lf 4630814725) (lf 4630814725)) (node (lf 15944730714125) (lf 1409068) (lf 15944730714125) (lf 15944730714125)) (lf 12416639143) (lf 15101304989)) (node (node (lf 92919001391241) (lf 3490065) (lf 92919001391241) (lf 92919001391241)) (lf 15100813457) (lf 69823216672815) (lf 7449944167)) (node (node (lf 7527046280383705464964) (lf 3195187) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 828759099802173576) (lf 12027736550504451858438) (lf 59930162339885)) (node (node (lf 29138736029701) (lf 3473761) (lf 29138736029701) (lf 29138736029701)) (lf 131404458746027) (lf 1080987069898653840) (lf 66528440279095))) (node (node (node (lf 2617319431) (lf 17249067261) (lf 2617319431) (lf 2617319431)) (lf 121506572230797) (lf 66524279021593) (lf 8523604055)) (node (node (lf 5033385995) (lf 3522841) (lf 5033385995) (lf 5033385995)) (lf 95119098552453) (lf 105015642808479) (lf 1108016365720617126)) (node (node (lf 3154239499) (lf 3244349) (lf 3154239499) (lf 3154239499)) (lf 129204227498123) (lf 5167996939) (lf 69826438291503)) (node (node (lf 30238650343447) (lf 3211625) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849681) (lf 7986733143) (lf 13872496543863466164280))) (node (node (node (lf 13355901063) (lf 17248952545) (lf 13355901063) (lf 13355901063)) (lf 88521357615247) (lf 4228358203) (lf 141302345375905)) (node (node (lf 24740957888523) (lf 3522847) (lf 24740957888523) (lf 24740957888523)) (lf 56628540203047) (lf 140750240481440) (lf 1925227)) (node (node (lf 783713206178758790) (lf 3260743) (lf 783713206178758790) (lf 783713206178758790)) (lf 11068532865973856059404) (lf 114912724033677) (lf 1657386792662171752)) (node (node (lf 1677910025) (lf 3228023) (lf 1677910025) (lf 1677910025)) (lf 1532085) (lf 8120868889) (lf 16980598971))) (node (node (node (lf 40134926016521) (lf 3424517) (lf 40134926016521) (lf 40134926016521)) (lf 123705863954589) (lf 1126004372998013082) (lf 7315726437)) (node (node (lf 112709673787531) (lf 3260715) (lf 112709673787531) (lf 112709673787531)) (lf 57727112241189) (lf 125907840344261) (lf 16846250155)) (node (node (lf 114909770817677) (lf 3457359) (lf 114909770817677) (lf 114909770817677)) (lf 61027123585063) (lf 1504262754990112782) (lf 68727597867109)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 16443187381) (lf 2056347) (lf 140754468946164))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2902437c1c110dd262e4c585a496c70fec165426f84de286a138c27114352d8642f828b0cd102960528a16935b1c6c4d64ac19582286a5afc8a102dd232646482068153002c0544b5d92ea273c5014b5b8f9e2bba53fc3db14fe081a5acc71b16af13a42ae40a9801a02a2437c5a5131627140de886f000d2d56288850f16662c9c4be8a4d0ab52d4e1008a58966715fc599858096a321f44ff87fc875709a413583aa969f138c2268a9b09bd20064008a2c969b013c0ab456d8ada28925a5c3ab1441218e4318006815b002c00680ac9693002c00680aa897f288425d84be968f284c5a2c169114322144504b43813a02440074b418f9628aa1d6c3ad144123264648006935b1dfc3fe48318c96211c418487190e226b259fcad904b12cf62d288ab167727d44c348738ce621cc0034b39826e191444448f388060b2a43cc87911e52cde48f89f511552cd640c881b0f9e25ee3cd879915dd22260b38897111225ec2c0857f0a222cce2878b2696630cd41d24b2f8afe2cb60b48ab7956e25ea0fbc1f703fa0144595c023001d02660468099001d2ca60fb8a16964f14f4577c5a50ce62bbc4c54b2585161382591c7350ec52c864198a2e963f035c077837186e2287a58ec72109120d8258dc2d1093e0e2258cc32509320e1a58bc4e309be12ac51e49ad935a19ca4d5c9ab0ce52c562878580962711341f14b118956082c1384b0f8a7e2962586c4ab09b92c2e0c8819502920252584c7650ed21ff43fd869f0dd21a0456548a7811e026c007487590ea229a583c3e316032c045164b05945a28bc3eb8802960701fc0b64927924e169443c898e9247248c1ed4b018f16201a554c3b915512bfe56c825295fb2b640b64afb827205b241ac835145d290652083da95f30af42034ae9876e2ba21bec37d0ec92bde10a847e958f052456348df910a237a43bc00710f221da57ac1d504d921a6434895a95e71ae433d44bf897e0f8a578c3db0ce6248c577c9c513592b2e3c3867315962752520c0071482248a1d4c3a9144126be39a8766905f20bc517487390e6265c4d7424b84962862576c8db12ff273c4bf4aeb85022ba60a8818a95830a04560496593d62592573c5ad0ef50ba61d783ab07520ba419a83e295cb1c8c3b24ae3826605b2312c62514312b8631c881a95bf05b456eca930ca92b6e3628766914b22940d54ad991aa225a56bc3db10f2249a54bc5ad0b961dee54b81aa8b2b16543bd4ad5941625ea569c007112a27cc43147c983ee29dc21687c895a31e2c3ff4acf94e61d92440c881139a1da2566c7310ecd2b06560808703290ce619c8a20959727cc4d34a6f810e29ba564c7330ec92b1e0a6800e812b022404a4a37906220cc35a8a36958b0e243b28ac39222282c4e34ac1832206540a48a6e957f0eec1e883cd144228a450e8733157b1b5c3b0486582da0e1c5408896843f219410f8a1903fe065c06b861f04912aee3bd8a288ee71dcc51448bd934622f244ec881113a05b2463c997118d2ae609b816c8b23164451148d59416235255bc889112d2a9616082bd15492ad64ee87a49567081454eca9d0b492ac650e82e914412abe3408786955b0b4c1c04aab885a0752435c86b000d2aa63a68774954f1c8c2bf4aa59536136c22a8a3d0f261f643ff4a9b895a12cc1f14a95857a0dc2547c8550ef52616003820511932a6c4354865843e2864547828f142e289c059801910c921b643c88c890cb261443288a30bb22a540d6898907ae21b2551c9950c312a864f0898895071d245414a63943e298c50e4a9f952a081454ec9891537278446149f193e627c254cc5951445247648e83da90db21b44618204947728ec3fe4985930a2a52547c21f143207fc0cb8a8e914b229446eca41000d220e44188dc952f169445189f313091d1e3a587470cf523064f988c0814b029450e4a958b9a17642d24a93933e2a464e7889c951f035c1214a8d917623e64e788f895171f245154a8990ca26142d24a878e322a163b28a730ca92a0e3a2867a9503282c4884095812a003a53fc8c313c2248253ec65514e61da253dc9cf139929e61388273029a075253bc1f703fa01440eb4841908228aa4d0c9a3134122e64f588b891f7221447d4a099416282253aca0113fd025e04b8a2294e727344e7899e94e320c45174a3b947627fa537c093001d1a9e40b88190d4e1e9204fc09f14391a1e3fc87fb0d0e1e1a536c8c113e6228a535c6d90ed129a6280853894cf137c27184ab0962113c1f14a658c9218743334a63857e0dc21b4c369143d130614d81fa897b12f42604a5f8fae297a530c4bd0fb220c252fc647106507ce0f98a16898313041f14a5d8f12201a52dc199033a290a52cc4eb09ce290e0038a430b49295e323866694ab053c0a5800e94a7191412c4751865604ec1c3474f8e9e1d4433d4a51919e242e4e7890a8a4314e429b84ff0a0219ec290800e896f12dc5104a4f8aba266c526ca0112e51de63bc8a28949726bc3394a49864a0e1a523c6870d1e0d82522c00710ea21ca521c98b148327144374a3f905a28ba51ec44308960f8a51dca011335233650088cc8f5b1f2c3e4878b0f5a0f8a51cc5470ad10a261448a148313062450a4a37885a1ec251ac4050f250bb650e82ed14410c7618e8a1c9467287450f82c106e128c62c484ff0ad9) (ReplayFast.packedGroup 6 0x1486511852114491d6e1b988090eb51d5e1b988090eba1d5a41bc837145d09261248a18848b091450c424384862862123c24714310d0e1a18a2086930d341a4434586e60d341a2433d867a287a19cc339143d0e861d08a2087230e44510436386c6287a1cfc39f14410e3e1c78a20867f0cfc50f4337943e0cdc51043418682288219dc33b143d0d1e1b9834d068d0d2e1b9834a900b201451647ff8ffe28b21d1c3a314410e6e1cd8a20873b0e74510439987322882187c30f14390c461888a1c871b0e3451042eb94420bac50e42f985fa0be21c9c39314410bde17b8a20872b0e5451042f385e6287217dc37305f50bd617a8a2085e30bc450e42ef85de2872189c313143913161b9824d101213123d8c7b50f61075e12681d683a7076412681d283ab07640ea44bd945e12f451047918fca1ed43c8445b8f6a0bf40ec845a866b288419a8a1e94c328bc5168a6114411f8e3f18a2e8fbf1f7c51642138426286210cc219143512ce2598a2e895b12b451744a989522882257c4af144109ae1358a1a84cf099c50d426584ca286a261ca2f1436130c51044bb943612ec51044b9943612e451744b7896e28ba25aca1b096a2882258c4b1143512ae2558a1a8a0b141451244ff944a13fc511455f8abe2892280ca250a02288a281c5031445141e2a785250a0d21863f287b50ca220243ae886086430c8450e41fd83fa285a0fcc1f9142d07ee0fd8a168983285c51384c114291f1e3e38a2a8f8b1f1451547c38f8628aa29ac53514451eb651587ad145914ce2998a228a7314e451145378a6e288a298c53114450dae1b58a1e86df0dbc50f4807900e28b2401c80314590db61b68a1e94bb28ac52e8a2c8b3b1d74292854f02c216722ccc6510a9e1d7429285988b4319440b0875d0a4a16822cdc65102c2153c292859a8123288c0488a1c8147288c50a80a3143905ee0bd8a1482eb05d450a4315862a287204dca230136285a0f8c1f1142d02865118a150142285a04bc0971429024e50a8093142d0276511809d143905e60bc8a1482e305c450a40a5814a288a044ca15011228720c1c1831429061e0c38a14814f0bf40ec8161014d0f4e1b9875d02c20bf41a683d285970bf4165454d8a9e15322a4c5491449151e2a38a248157058429282fd0155048e1a6821d0a9e048a08dc21d069a058408d411f869a153c0b0811e82af0584126815682b30dcc0b0815882b70dcc126816102b5062e0c58a1484e709cc50d427784ee286a13ac275143506360c68a148327064c50a450b8a9e142a0dcc21d037106de0ec81b6836b08740ec81b48a131494284436586ca287a089ca1f02262862086c10d143104465128a150222287a1e1ca1f143a0f0c50a43af9442287c1d78a1c8793287c1e48a28878f28541e38a1e8763287c1d88a20822f287c08b8a24821328540848a1e8767287c50a83b31441057e1b9824d02bd05761b9824d02c205720c8c1911429063e0c78a14832b065450a4a659456299c50d4115944a045450c4105944a041450f40ff944a03fc50a410b944a042c50a4589944628542c48a248b1b2894513858d1429161e5148a230b0e28922c5ca251452162c513458f945228542c78a248c5b18b450c462b943228b43158a268c3b28b430e8a268c4328943108a2c8c37289430d8a268cb7196c51345618ac22892120c2411431189e5128a270c4e28b2312c6251459188e5128623143118a65128a190c52289a317c7e5043a19442a7862e8c8f28bc3238a268caf195c513464f8ca22024126864e8c9b28bc3268a1a84c3098450d426984d2286a325ca27145e192c50d464994361924513466b8cd6289a331c663144d19863308a268cd319a451347778eee28a23bac775145127a650d8a2d14ca289a1deca21077a28a21ddca1507762882145ca1b0516289a422ca2b108a28ba42eca2b10ba289a1e7ca29079e28721e8ca2907a2285214fca15053e289a136c2750bf209b2086ca15021a287a3e5c8390f161f2a419c9eb13d120b6419842710592ece38b87190c5b28b43168a24976305bc0b5807b026a0ed25d7c16f02d601ec09c83b5943a0ed45104bad80fa05ba5d5c61d0cd52ea61f981aa974f189c14e866a974b04dc0b54ba382722c62596cb2d0b012e86227844707c52e7e09b81391436288425a83b109b12e763cd87991677147c2d28b3b12b52e6e22881b103f92e663c0877f12f5224609480d90402059406188971416224248dc2d505a621ca43ec76110fa274c58d8885910a246a5cbc1370c8a096a0fac1f5142d2e563b38b9382d62e464e8889f9346227a4ffcb8b0f7e10f42ef892690fb1d844e4887d13fe2e3e3fd87fd171b1f445c5c7810f06249a595c0c516552e262c2861b0ccd2e1e57a805d04d92e160ca810b158e064a5c1c233045e122c0ce8927924e0f6a5c0c135094621925bfc60b0ca92df61f1847306760c8c26c84db063e02545a18099142a288c5be8a2710be0a2c42e884b1452286c5158a2f0daa04d425187330ece2b0c1c34b7d8bc6285a5bdc33509520e9a5bcc04f16ef033c0074b75863e0c6401382cc96e70d7c1b0832506520a941548af096e32b740b74b13888a2c4a5b7c26d14352db61b6847904852dae23983e296d3008c08e4b31966228825b3c4e3147a12b426f48bf910a22fa5b2c2030402)) (q (ReplayFast.packedGroup 6 0x25d2588c7ff0be2201a48fc9f5123e0f6a517c1c7166e0f6a516c401064128ae2ae855b09d22c9a514c54f0ee9289e35a8754944b10140db4a2381ae03bc075862d048d286e26f84e3095228d2136c26d14351f2e5158a2d0f9628ba416c82d145d28665d98a18944328b45d58a26942f28945168a27174e285a50fcba1145528765cf8a1e91e7286450b8b9b14390bf617e88f28e8f0bf45b1454f94521d1c51045259452286c5b08a26843b288c5a18a1c83b328645888a1a82c308740b0854f16d102a60ec81610a4a02a2541ca2f150628a20fbc1f7142d2d2650f8b6d143120c65178a27145220c450d4af583b22bd450d4b3183b22e1c50d44bf897e286a57cca1d15f2287a57bcaf714352c965108b7b143d2c5e5988a1e962728bc5b38a1c961b28745be8a1e8757286c1d58a209617286c58b8a1c914f288c4538a16869b0d345ba8a1c960f2c3450d4b01944e2c9450d4a15943628945c28a1495d72c4c50b4099942e026450e4ae9945e2d3c50b40ad85fa14940ec80ac95a30bf42928161169109360b0824d16992b1e5128a271712288a54aca1f152a2872174ca1f14420ba450e4ac1960228aa04aca15012a2872537ca1514de285a55fca15143a2c2c50d4a37960e28aa3daca2f0f6a28da555ca1715822852554c1d915552a965148a21145e2aa450e4595945228542ca8a22953728745108a1515d2286a54cca17142a28845758a1a8f9328ac12687c9142d2a3e5158ad1145929e655f8a1494ef28545638a1a94d3285c1268a7694cf28bc5168a1d154a287a52bca2514d2288a52aca9b145d28f65148a8f145928e650a81d914f2286a3a4ca290e9228ba3a5ca290e9628823a2ca2f0e8a28a23f0c7e1145d1f6e3ed8a2c8fbb1f74516423d847a2862412c825145d209e4138a2e9047208c51747af8f5e28ba3d4ca2f0f5228aa105ca190416286a106ca19041a286a3e0c7c114551e363c68a2a8f1f1e3c516478994561e24516426384c6286a1d2c3a514411eae51587ab145d07460e88a1a8f1728ac3c58a2c835f285c0d78a18836328640d88a16836706cc50b41cb942e072c50d41e783ce285a0e6ca17039a286a224ca1d0892285a3ebca2f0fae28b2415c82b145d20a64148a2e8fb328bc3ec8a2c888b111450b4453942e114c50e444d889a285a228ca1708a2287222cca2b143a116450b41eb83d6285a227c44f1455111e2238a2a83d307a450b44579456115c50b42c98592287a160ca1f05822872163c2c7143d0b0e1618a1c858b0b1450f43198632287218dc31b14390c5e18b8a1c857b287415e8a1e857f287c15f8a1c863f0c7c50e444b88962872221c443143928d651e8a1c813f285c04f8a1488ab28ac22a8a1c8acf159c512456b8ad628920e7c1cf142d022e511808b1429023e511808f142d023650b808d1439021e50b80871429083e1078a18842b085450d4217842e286a104ca190412286a1cbc3971441052e510814b1429053e510814f1429052650a81491435054e51081531435055651081551435053650a814d1435097e12f8a1a82a3286c510815114291d365178a210e9a28a20bbc177142905ce0b98a14876f288450e83b714290f2e50f8a15079628a21e0ca1f078228721dcca2114520ee450e476d8eda28a21dfca2114520efc50a43cd942a0f3450e43c5943e28a41e28a1c8c3f289c30f8a18946328e45124211842228622b4c5691449158e2b18a248acb1594512485f944628545188a248ee328bc52b8a268ccb199451346678cce289a08cca19144a046450f410f943228940878a1486cf0d9c50f4101943e040450c40fd943e03f450a423f847e28620c0c181142908ee11d8a18820f28640838a1482fb05f450a40fb943203ec50a4103944a040c50c476f8ede28a22c2ca25144e16145114593944e288c2c98a148b23289c2c88a288b2f28a4513859714291d765148a99142919463b88a288b3f19440b0854f0eba167a13eca1b04fa2862143ca1b050e2852141ca1b0506285a142ca1b142e0a145134281943628541408a1684ff286c50c827f144d09ee50c8a1b04f6285213cca19143609e450b42398472286214bca19052e289a147ca19051e285a149ca190526285214cca150532285a14eca17053a289a144ca270512286a0f7c1ef142d07b60f68a168523286450b8291144d0a3650c8a17051a285214dca27142e0a6c50a4295944e286414a8a1482ff05fc50a465d8cba289a0c2c1851429207e40f8a2e8cb31964513476b8ed628a2410c821145d21065148841145d210e5158a27108628ba427ca2b145a213c513483d945e289c41e8a2c90b728ac42d8a2890b328a45158859144d21365148a2b109a28b241cca2f145620e4516485194562144516483f945e20fc516483b945228bc41d8a2c90ab28a442a8a2c909328a44248a2e908f28a45178847144d214e5148a2710a628b232fc65f144d215e5168857144d212e513885f14512026513884b145d1f963da8a34859b0d341664125869a08740b0854f0249047610e854f02c204723d9ca2114aa2852090c21d069a153c0b081208543087432881d9049a058415047538eba20243a9475590121eca1b9c3730eba1d523acc37310121d743ac474f945e1d3c51047958fca1e523c9c7b50f25297e5168a2f14be289a1d3c3a71441) (ReplayFast.packedGroup 6 0x226444b8a011416241c4888ccb96362dca664c07b02dd330e0c98cc30329331e045809714ee003c07e8190998b2afc65c8cc3821229da660c109001d26364c685a4997f1e0c3fe4cbd94aa136a65dc331070132e60c9819101fa025265bc283196b138c57584ab09bd32ce61784d899630cd41b64caf835e090a656c33515d532ae31d86549953187c1224c9389c6324c5754c0787920a3c27184df15d612a42398135180e05aa653c453063d32962f98242994709f426f4ca1841628d264fca3505da2c9264ec28714c9326e2ad855d0a7a14fc27484eb10e530a63488c28993309f45324c97852e138a64ac7971515324e25484de99230bb45dd4c8f8eaa1f12646c8cd1131322e1498c7c991309f425a84de990f01ec0b2490f929e243a642c35f19072f3c44c4c818c86096a63fc29718fb137c63dc4a9143e138a63cc2d5061531de0ca8193018a048c004815e98eb013c0af48f591ea0d8261fcc3f070d31ce324866698e3187c3354c6f89be295422784e298db14fc5594c6b8b6600740d64c69817e2a7a633c48318cb0c941af4b1d854a2c72492c92507b50156298853900aa148a631c0ef15ba3102630cadd18b12fb60328bec98bf08341384c5d94aa137262dc5ed0bf2091262cc0ef02dd315e311821318ab091c122802b036d314e109824698a3066c0ce878696ab2d542c04c4f8046048a626c4b9164123d61868907140223d2625c433061524764f9891c98930514431c9f310c5311e29d8600954316945508968988b1f544f888a298872d7c4d24c41826a05aa61fc38906522f3261ecb29037230ee0fd8025165130e614e866a986f06e40fc4c2f895630ba61ac29309c530ce14384e2986318944004c2f89620f8a616c27d041a308a613c531184e14da615c55b0aba2c9c1548c298d060c32613c0290a15309631e84a3026a0962611c247048a00ac5124c1f905e30163c58a548dff161c55d43458dfe11ec1a248f793d623da5fbc89702d5273e0328536922f273c48b4bf58afe2f0629d856896c70b045e04af390822d8a224c2a306d10cfe3ef83e285e720ec5b142ef80ca01f4224831e83a7180c5fa8855100e0cfc1b5836d005a0bf41798af306d6180c42a880706da00b417e880308060f8c51a84db05de108c306831f1656074a177ca3507c6215408c8105001e0bbc602433f8c062fd442a8803100e0cfc609800b01920bf41b84bf58c06182c3078a6306da0dc419f8bf5183e0d2c33b87010ad215ac2c3803517ed307e00580d30ad215ac2c38c098d3214225fac3df08f2091c1248b0d851e00c40db4af387be0cfc301836b06da0b045318855100e200c23b84db0f261152531c60b0c1e046219fc2f30c061bec531860b0c1e0464579876b0ad2034c1a5847917ea0cfa579c2f30df6298c305860f02320dc4160867b0d72180c55d858715e628d41a58b0d063d2bce55d85870c060cfc2f0845494c7180c42a8a3d100e200c609800b0192034c60f83710c1a0b0460442f395e6308c301860b0c1e298c08c8371057a0bca611caf30c16183c610c11906d92bce42a877483a70dac1608855182a1bdc51e8af303a5307e60980d1020209241238a25051d074e1b5836d05820404607867b0d6e166c10e831f00c6110c0e98452983b0ce41758335073e28d418c82bd05820f8c5f8867a983712a425783e2983328d426d4c17819e0db260ac27d1615304e37f847b0695304619c836c981f0404089800e981b0bac6064367866a0d9c51a8316981b28d418f4bfd82022ff2531c11314c52cae0278b2a869b0d3434b8318981703141d2494b929a252a604c56b0a12161a603c0d706d9301626d84e3063e11dc04683e3054212c2601ca35095e136a600c1b903e52ffe0828bfd866e0db25fdc11714c50bf634b82fc97f31a5c17e80350bf615aa5fbc2cb080209242fe8bf8967b2cf40e34a339466153a19fc3df02320dc41b682bf08e611e426c8249036e0a3a179c2c117ee0bcc1f1833f0eee2fec2c3433f85de0bc4007833f0cf52fee18f8b0d06961c045fcc5090ad52c3606880a9051e091a179c3e106760cf4007867b05e62c325fbca3508f21dd45fac4d5048d2fce0dd8b6c96f30e9c5bc8b4a97e31ad418f8051085d2fbe09b857e97db01ec0fd4beb8e2a1d925f4c6b905f12f9e03d8be58dae2f8e0b78be197221d9a5efc44f0f1621445a04bdd97b229725edc99f17792f662f887fe8d1b1c6c34687fc97af210455d4bd58a1614ca5e9c7150e2e04425e8c0810db20c343b388f713d6272a5e7ca01120d2f36193891a9797178429c4bc9853619aa5e3c20904852f16272855c971319d45c44bc38bf620125e0c4ff0d35045608a800e977f049c31c8ade977b18e432a4bbb857a0c625dcc88514252ede2f085e501492ed612580c704892ece02e82fa8a0f00a42834bab827205aa5c2c2bd17092e9e1908ba180a60bea5cfc7230ee90ffe1ff840306312e6e2f08536971319dc3ad4b8781f6041c0074b8586720daa5bec3ff08060c5a5bdc2bd06d52dd6326827488a311445b6c1b103e52da612185f304952d9e1ff8b1096c72a0c3ba4b6186360fec18f4b4f82121eca5a6c2bd06412cde3a68774939b143c2bc49739336267c50089cf12e6273459b4a2b8aba139c5154b438a1a018a59bc7050ebe1bac2ad4975939e))) (q (q (ReplayFast.packedGroup 6 0x1b8c1af4d798bc235e26bdc0090016057a6bcc85b157535de14c8a6f032933f6153836096c32d8467e4d758c96199a4b0c96113c935ce2f280a1179535c62f785669adf13fc5414d6d8dd21fea0a5c1950322052c04a4d6b854e0c326b4c1f5089a06e26b3c7170ec9359640482971625358e32386609ac3202414e87709abf01fc5f14d5d826e035c08c8ba5112e23545408ad504b20e1c5f780bf04061bcc198854512da24026adc4a9162d25be43b896f0a8935664c3851d10d5355e32a85e30c1e347a6aac5e308ae2d026a9c4b70e9e0ea26a8c7ab1515353e36b8acc9a9b2d2c4c783a49a9717d433345478a8e14826a4c3a507521ae43a94d478f1214226a2c72f0e52292a661c83f1985350e3ec8802991b20fc6464d418c12169269fc453011934f6004800d023534ee08580ff001d34e63b18b731a6f243c4e94d35931227943d24d3386ba0d6c06f8481148134c612c825b0402080c0df8a409a5f0a646914d2790a2349c40187d9143d34b61c4830b1a5723dc48a492d8e260aa44964d298caa29cc3b34d2790a2136c602880699cb18f432a4cc390061f6451a4c8d896e136a60ec70718131ca43b24c0388aa21445458bdf1682282c3c4842b0d760bec5d08009059a0c825a4c16f02da036c073812f11b9299e4228d16942f0a3c0e78c5307c5083e147824b048e06c410783e294170d345a04a018c3619aa4fac097001d27ce09a89eb8ece2e440b649e190ba19824efcb8b13fe26244f78925087a122c0cd83f893af1c3c3bf892d8ec224b44e549c5991a08da4e1c6d50db2270622a832088e3126c23849bd90ba1b543b44471840612143e88470855f26244c58a4b055e23724ddc61b0ad126e6280856c936f041408b800e806b00d460449b589fe14ca4d9c29919c926a611b87fd033616d458449a39352268a4d8c4571357211426d49a98c1e1c5c075848d02de226444f8a7513a21ff43dd8768934f2a5417449a38c1e1c5c075848d02de226444f88cd14ea274411b87fd0b5a0fdc58442c385861e3420342f7851e0dc45758747035e2d2217ac2f705ea003c16283e2932f0f04533498f876230724c6c857142d25361da8c029273253449c48a9929a22a2474c94d11d1240e4a68902916725344594989932e26324b6c99712d925864cb896092af265c4ab488f932e223a458c997116125ae4e2896a92bf27144af48e5938a239247fc9c511fd23be4e288ee930f27844d5492193c224821edc9e107b521ae4f0886a930327844ef495d93c225724a9c9e112a5238e4f088e291db2784476492b93ea24aa449c9f51125001e4fa800692cf27d44eb494f93ea259a494c9f312510fe64a783f891a7253c4694977934625da49dc9a3130123464d188d08d6727ac359492d93d624b2443c9eb110d01364f5804c848327ac12046f594021bd2349ca010d2521fe500887e8187280406140219402008249aca0b126924ce5058932878b282c1e246f593861bd249ac9c10de91ace4de86b2926726ec359469393661a4a498c9b70d2524be4dc8692925b26d43494673936219ca495c9a90ce524a64d386728b4b263c2d2492193121692449c9870b4911c649d8470883724d420d488b9266106a443c93108350fe649783f890ff24a41fc487b925a0fe2433c92b07f10f6e49083da8187224c061404d911601321e2c8870099008643d8020848321fc010400790ce001a0bfc3c5152a0af41b580c907be0d2c33c83dd10aa2aec60988030ac228d4271817f04820474004816105f60c5a0aecaab01fa0a045378cc282b70574006815a99f333e425c4a67907e299a66dc63b19b5242638e890898af0f7c62b4bf19072200a178c2f117e12e8e3a18ba299b30ed466c4cc7998e330a64fc3af193d32461d78c909a4b09f42714c3390a230ca177c07f05dd285e2c28a16970b0ebc5c24bdd8f122f721a6c3ff0699300e1f08c02952f179454b4751892e1d42691c83f15d1348641f8b1294370ed450d4d1f851e324a662c3c3198932e61e18cb89a3b0ec46494c7d876231f2645c3bb191531fe42e8c7e9a3709fc6384d19908a31ba68bc3c1162527a642789e89a2b0f045854b2587622c92689c8430ee1076613e81d894bf20f452f4a318c4228c21dcc3b9157534461e48a3c9753006c5d441b5806606d2687c4b50751343655580ff14dd32d613e8cb49a17229c2904d0982aa003a08ac1030229341e1258247035e08240074d058362092a67cc28f092a295412c81b119f1340e3de830c9a030b441854c658902319267fc2a5061918de0e0863704b533f6166831a99f71074123824b08ea0ff41f14cf983fe091267bc31f00ca059a67ac45309c533ce27d87d513e22542678c5230a6533be2f2866a91eb01dc15388f4919708cc12c88d5119533b612285ff100133ae0cc823699d306dc1214b0f8ab62c3c2ae4ce799c6042c07f87b319cb29bc0c94ce3832a06440a58a6e99c318f46314cdf826e18ec66b4cdd8a8a071c4b488ad93c222b266dc0eb0c1e2b745d24cd988a60294176831e811b0234175831e99af182c66ac65515272a4c0b549098efe0aa436883610d2624244f589b499a70ca43e7873910322ee41c348698ce6147c43489a899a3147c1728961132e23c2667c2d505a22bc2666c50d0a65255625b83a6922327144aa4907990e) (ReplayFast.packedGroup 6 0x38fc09381371c7a368c6bc8b3508ce232271ec4b50c1e03ac24686551336233411981ff05062dbc0e58e3c9c7f059c2c080651999232609b8133025a232271ec60f01d619544d288a102de01946784e3992f61efa3a2c17f0b0e35a431c874503a6195471c87770df62694450874506da35a409c8e3b81ae05aa71cc74502fe161c3bb8d69027218e40e9875b0d6e273c56f4e1f8c7204e456f451b8a361e6c70f896e9c6f1b942a24e35814a329a719c4a3103538c661f8bb9166938be4418a109147247445181aa9c5b175c4c54e2b854e0a945204acb8efe1c743fe468f81d6183c1af8361046e1ff419483f50d1e16d456547458e8a05fc37f4a9d953a081a714c209048d1d160bf858715761d1442a4e25871236fe48b88da8e8b05fc2c387770e4635a46df87449967229c0818209048606c40f88cb29b7f18e409c8e1b1c420194034807b00e6388c0b580db10ee389c4cf8e2512fe128c6df4e278caa172c6e14e2581b6237406b86390272386c147899b134a267c442897f17462c6c6df8923092a12243c182a5087621fc0cb8de69c47225c56a85810a1a2e6a710c16d0bca2b7c44b860315aa16042bf850d0a762e6c2b4808f0229355e0f585388e8b05fc2c387771ad21d1409c86391aae386e075860f19a9355e03285e508a3114c1478321063e136435c84230eb60bec33b800900ba1144166474582fe161c3bb8d690bca0294229831f0d721d6c37c81390c722b7c301860f173615a40308114869b09bc267827682ff05fc2f08841166e05fc2f088410eea0d340bf85e110822a0c3a28e1b1aae0dc270dc1051aae0dac1a5847309b6178c22b4d578d2e3552531c45509b50ba625f82e88ac3035c5318b7082ff05fc1a685e11aae216c55d87750a9e38742b08a5c9aaf35a42f0834d02fe216c3ba863910b6355c4d288a1074601fc70d813702ce035c70e4e1f8f9e204a70ec36d073e37d270dc5e3196d37d61b684db066a287a0bfcd691bea01fc0bf4df58e8618e46b4834d1bea178c6e784a31aba2e04177c32306d905fe1a685e11bea21343ba87430c7235a422a817f09b612546178d5d06e20db416083230df611cc33d8b81098a1ae41774d97910a365a70cc6fb06d937d62f0885b0c7235a409c834d03a6195456f89a5133e266403e807511be22844bf8a09196e37d46034e17822a341a707c62d100d363e6c78544944f14442898a4b05520c34184840b05cd0d366b485e1069a289c707885b0eea153c70ac7891c2718844034e0f90b601fc7078b369c230aa41844e0f8c72355c4d288a102de05b407581371911373645581c685e729741794a279ad20d3403f85e11b9a383c075816f1522267c2f18e0f0272115c513863b19b62b7c3018d269c1f34642f1828e9b9b35a42f0813910b60d3403f86390e86178c22b8dcd01d605bc5968b2f15be225c28785d50c1e23544c58dcf184a25ac5c0820106521512706c4bf02a60ea2705c5d50b4938263c48b409c0f026400781af03f9381628983c4974f282c33a8a8b174e2d02647c5c90baa262a1a6c5e11ad2216c22a87750e460d34032807d06420c7c35c8dcd1c0a2a942a78ab10d2e323a702c0eb00fa04e40b5889715222b544cf8a270c7614ac2c04dcd851e138a1a6c5e1069a0e8e42d87750a9e11544a684db09520e8c1f1831908020b0a1a6c5e110b61dd46b4813906992e9e34b87ab174d2a865508544944f0a0c6e78dcd0c1e2ef21a6c72308aa136c24a816d112e2a041c482cf069a1f144138427144d380e19b80989c032c5c1f14dff85460dc26fecbfb17fe003a606cbfb17fe0db40078335181937d66fa8201184937ee450816c95a72b4c07c4df98e86206a6fbcb9f0b0137d609b863b0e86128c5f785811032144c3e7896e91df23bc0e34df3861a37c647b889a9bdf23a44ac4d0784f2341a6f6c20d04e537ae0eb81f29bd306bc6f3c4d90486082c5754dbf8c72334c6df4bf384b62fcc1f14de588a613626f1cb3d04aa096c10184a49ba712d40e58dd29bc326946efc8a1174937766a18aea9bb70ca44384dd9839609b26ebc623048d37560e5800e9ba705545b7820b1ba32bac26c4dcf90aa32da6e6c849097213826e5c53b0acd3726450813902cd371e3c187d10f9e2bc26e2cbcf06c1370e30385a49b8321545854dbf90d625a431c87430a8a15fa6dec849162536ee1758155169536e606d8a448dfb1bf46dbc7e5100936d649188e50571321609580db064e32140b54d719ae215b26d9c00711d536c619a847e9b5f28cc3bb4dad8a1e2bba6d5c08d001d36a606d816a9afb20646be881a9b4f285404580971a7629dc0c84da58c3631ca477c8ef115d368e0788cea84f709ec0c84da188f20d22686c2811a1a28526bcc19d0c1208da6b4cd791ad21bfe42d86fe9ad3163c6b48d8a9b3f10540e34d9d8fa220626bec97b0de235f26cdc1950322366604b87b29ad335e42c78d99021e042c07f8d3b0116179414c89b300ae35a40fd4d999af2163c2f28299014206526cbc36d06460e1a6cac2050a3e257c4624d938536338a6c8c13d1b1f080412c4d7f8c4e35fa6c6c1c70f4a22cc4f34d799af2163c6c5c84b1575362659e825a9b0f067430a82369b0b0c9c06f835e9b071e0430a87fc9b0308cc11b820114b535e62c78d789aff20046a385629afb)) (q (ReplayFast.packedGroup 6 0x2b5c1a78301034a21fa73dc1310256237273cc7890c421f5c4004e7785aa34d273ac6031005009601283d1019539ce0e5815504d939ae6e186549c87161c3b94025819600941de4e218baa249a70ac7e30bee0f8c3d588349a63396470a8a82990f1f34401495f84b606f46984025804a178c4af4c2d8c9a2c824afc95f1cb2390c31688030fae257c721862d1cb2201c40187cd022a00e42c380d7004a032c1e78139190e225c5048ad5150223543a186391636160471087730dee1d6c34e8c2d0946096c0e0881d12c3147c4b087a49c4318e47104e43804a032c1e783c91cb234f40538e430b0e39ac3b94e4381960f3c01283c91a7a029c2c380d70272321c44b8ad50e8618e42c0850d0a6d33766168806804b257c06583cf079239640128cdd1c6f18845824d8d8f122a0c4174d01886a34026b7c45709b9337609c80d700fe05a444b8a09150223543a18639165a2c6c288850f0a263374316828f1006201c3e685e108ae1e2c26e8c2f092a2e5c6c6881c99bb04e406b807f02d2225c56a8a8111aa34f45ba8e610bc20a0c22b8b070c422b045a1c283185e0f8c0e6826c82b739643b98b891c8500964af8e59004a18b440187d712be00943168e59100e0454047813901ae1d0c31c8cdd02b63104251889711aa2a0456a8b97071216040dd82cf16853376047828f039639bc2c3877317121f943c9844d03e5009609c895f01960f3c1e48e5901ae05ac44b88d515022b54012863b16ea161c3b98a83154e13fc29d86210ac52dd631d81390e86128c6128bef163616045cb838704021714024832919b9009606583c91a7a398472c802509720a0c2c38773150613fc5ba82831aae1372012c0cb0272035c0b58a91133e225c56a8a8111322f3c2c3895f079e0f2472c87430c722e8c2c0857f1636143471b8d6f0a6e2f7c01281b89c6f14ec06b86550b96175c30189891316158c492896b0a020a94243811b06c202bc71b4e478c06201a4afc95f0bc6391a736c4331249391e06583cf12be01fc1e48e5901ae04e40b48899112e23345e78a8115aa391c2f084571cca045401c8e6d051e18ec06b8169112e235456f860319f21372736c07f027205a444b8a8111aa1d0c2518b1b0b92175459e8b969ccb18ec246860f0e1608dc2e485d50b4a262c454896b175239a41b0871d10e1391e03f80d7027205a444b8a0915aa2a042f0845719b6125425c8c2f0e8618e45d183e51636160440d891f0a22143c55a4cdb850613724afc58701960f3c1e48e5901ae1dcc3918cdb026a18ec620889715aa16042bf850d0a76391c08a80391cda257c54184ff1cc939b604785369c8f161c70d8e471505336e66d8e590b0e1dcc39180cb079e0f2406b81391cda09f408a80391cde257c25c864d041a317c02b827292bf01ec09c816b113623dc44b8a810c722e8c58d8b2d15be17642e68dc313162b5c4af8439054a147c738c2d5060939be22b81cb011e07ea736c0cb01ae05ac44c88cd1cb2161c3b983cf0792123469e860f046e065c6b780a71c3639ae541874909fe33c270dc6391c3535be2c387730506115c5458b290d6a073402a87551add398e13b84cb04dd336e06583c91cc604d431d8cdb1c4139a63a082d50afe0e1406085449c43161c72c80d70ee61c8c7104e658c46158a731c5e50272398c7324e678c9a317a732c587022a072c13e8e5901ae1dcc3918e210c6218e425c8c5e9cc7032c1e480d7091a34f430781391c3605ac3188639113212e4466823303fe179414182731cc303140ac4e59819639641de4e5f8b7a071a053c023014d39762e58d409cb3032c1e48e591095008603a80209ca7394c4924e59819639641e84e5b931227ec3e94e5990aa216c2f081390196194406b88490c721d0c70d8e209caf1b44711c2a90d253886710816b00ca388a385c3290e160d7a72ac2a906c1394e1938a449ca30a7468e4e4f853a2ba2726c0a50a6d392e48e82d710c50ffe1ff87908657001c195891e9c931f3c37387fa9c8f13fc2984e458b163692721c563005e1422720c2cf063538fe0cb8b289c7b1f3c3fd4285850a374e32486629b9700242914db39b660b92065c0cb0b16362a6b4c07b1967186c61c4a2f8946191409c8165112e226c46a8a81141223dc5cb8ba307122c6c1c3881b0b8e011c1938e2b061a10ec21f8a2e97970a2c3248ac68e8b175c2d2417f8ac205fc034807310ed158606d812d02d505fe0b7816d01b6039c0998876819705fc2c380cb10922aea065c17f0196161c51e40cb82fe161c3a28d6901961ddc31c854f09fe2f2c6b880650ac12f2e27f8538899f133c5e546ff875201641d340cb82fe032c37f4bcb892a132412d81bb03f523261478dd2819705fc2c387770c7205fc2c387450a9e13fc46486550bca180c5e585630ada032c45348c982fe1d142a784ff0b0e1c8c46486391ad2267c4bf8e3d1966049c0aa857f022a372a659c17f0b0e1d14464854f09fe35a431c87231c7a32cc4d288a11c7e332406b8d709c7f09f43a284b502fe153c27f85871ae205fc3a2854f09fe161c08a80910a66017c1364e3d933e25fc4d288a1026e2fbc29d856701ae38fa659c28f196614e2464cd6902fe161c3a287770c1e123431c8655133629d456580eb119a08cc4cc8a09133e25fc4d288a10b0e1c8c2a7874b09fe) (q (ReplayFast.packedGroup 6 0x34046bf4da592ae13ea4e7c23d0412229c0fe4887981e090a2c5c43505a21e74443423f84fa08fc11e820b1bce2bac1318b288a0b2b542bf40cb85123692012c5050b16032c42c89cf004a1984753c5f50ad133ae0728cea9d4b199c74ec5f9048d242606f82010465032e065890907a13a2e1728205118e23c2743c2910cd5399602b800e8b87170c6ca4e458bbe390e2e9898a9c6f304c1b74d758e461dca484c5050b16273c4848d610bce14142c58025109615b42b480cb1cfa13fc26586470bf62a0c5904a2f851635d2484c9cf0a0a212c2c580250ad2242414b8d4a921314142c58025139e38dc2b684e50ad214ec06583bd079e212c1e48e8b01d6128c32281390e8635a47438165091a242444b8cd3145e2a0456a8a090d8e1fac2c1881b0b8621a271bc50510960a2c72249cf8a0a186a2c7c13715bd161e185830d05aa0aa4525456790762c12293cc2909f914162938505107638da2a4c8030fb2273a282c5870a4e14142a4858f0ee6178442045498b0e1414293802501960f2442483cf077a178c2a48566989b036c43b45678bc2115c2b3828f156f341462e4567827201fc0b685e108ae225c56a8a8111322f3c46680eb1cca12e466d45498bc6188c09c807f02da225c56a8a8111322f3c46680eb0bda39942f88c4c8a0b032c1e885870bc6161c06583cf00fe149c3a6813915061dbc3b68723004a390c22b85670ad215b429d86950a0a1f142a485f50bfa209c00785ef0c762fbc55b816c8bdf0a0c0e582708acf17bc2b386951aa9390e2f08586947f17d451f4e2385aa0e2270dca7701420a040c64d7181b235c251fc5fb147d35c643b87448b0f149c4248587004a1dcc54184ff1ae1149e06585270779351e13c8c43841a091a5bac13314852806301862d0caa03ac62147eb828a0b4c1c446f985520c1a293c0cb07a2032c1e786f907921fac2938a01004a386c2f18743027218e403f816d112e2b542bf853b0ad62dd41478807049606bc6a34b7588ae01fc09c816d112e2b5454088d516ea0a0c5838d5517be351c1f181cd18751be609c87430c72280401285871c861be470dc5270c412fd60cd89268fd717843f549cf95d613723f5c5870a4e04e43a186391402009406583c9079e1fac03d89ce952717ec2b449cf939e15b42b484ff0a7615fc4c188a102d603ac6828793100d273e301862d0caa03ac54947eb8b0e04e43a18639004a2fd2293ce9d1402032c1e483cf139e01fc2f1845702721d0c31c816d15be226444b86070b92355456a8a0915161df42c087970a22149c40987eb1c462d6a682c28f1a092fd60b68adf112e180c56a8bf4939f032c09c83c91c361d0c31c8a01004a161c72186230df315a429d86f90afe1d6c4c186b71142273c0b64e9f8f2a2d0274ec5e10b0e04e43a18639004a032c1e483cf1d3a15a429d857f13062b5445089991d3d3a8e105847e9d43082c1234e9f82fe389a74ec0cb079204e470d862295ef2bdc1f14e9b8a1a160274cc2a9061927d604589f49d0325b45254e238da6388a72cc63d026a2b7a5cdc5e501422e6a500c0cb004a1944500856909ae0ef41e88855079204e470d85fd048d280650086229caf1f44493471d8efe1c7472b4bb98e862e8c5dc8d9d893236726bfc30d06160b4c7154d318876249a500c0cb077a0f4442a83c90272386a483c203092e09623f8c48d0e162bba180c5111659056e3cc879d05cd0096012858b1cb21dcc7408301004a162c72c80cb0fe2241c0be8d311d023964012858b0602032c3f889070c4e1c8c06b83cf077a0a2c03f81390c8a2cbc29d815a920f189c6a586670ac600bc2fb8d7e8fe328040658e810e461fc418080250b163964268861b0cc2209454547f1819605f401280d707920f3c1de8297053a1fc409c848d0cda1c744834e9790e2278a74ac61b1a251fc61e7829705160a7403f848d094604d40b28899112e2a444668bcf15021c2c58c8b1b071230fc16a82a70332368c48386730fe22b5c21c88669d030c04012858b1cb2032c5008e810ee53a4e100896e9d0305f41e7829d09a23a0454580a70d6a3a4629185369d13189c5824301860228040128e88940300942c58e5914010c06012858b1cb20c043b94e7d8c8e2b1a180c301004a39640658647158e05f40128e590b160c043a48a8309fe191c56380cb079e0a747408e7c86033964012858b0602189c40185f70cc13a3e31386671d1b17dc4014e8b8cd63a262f3829c9d0f04e44c68bcb1ad210fc32284a302ca225c44d88d515022b5447b8b9704b20e1c5d18b1b0712174c0de80bd06520b54715830d0da2261c43489690a8a160a180c0250b1639643b980cb07a20c0474480cb004a162c72c8e8707913a260128e8101953a1e69e8e858c5219aa740c3c91a7a0a5a180c723004a035c06589b7022a123418083cf077a3a0403f86db145e0a2a740c0d701960f3c1de807f0db604e40b48899112e226c5e78a8111ee1c2c5d18b1b1d022cb42888ccb0e3a21c44918e83854a10ec1864e81804a39643228e44860304544db8723060139fe2ef85a48603009472c8bcb0c8a0c0273ec0a719e10c0624680250b16396406b80cb079e0ef45e58d690272128c517816519a61b1c3688899112e19cc5e788d5150228245cb8ba316360e1c1c48ccb187e2cd440d85c71716) (ReplayFast.packedGroup 6 0x214425a805f143e137412f827707761084545405f8fbe214425a805f06ce397426e436790a209dc1dd83b504be12d413e8283051603ac6648a91133e0d9c1c8ce0d18590d9e1c88261843211fa02fc85104ee017c2688a8a80bf214402f82608687086413942618c9a298202fc27710a212d426e845707c209845fe83ad08fe2bd45b783430722017c1b343ad90a212d426e845704ee0eec1da807b07c2097c23c8c27175e0eb444f89d114012ff642886bf8c920eae30e866484c3098410c83aa84c309dc1dd8397024e21441da825f096a287c26e82830516098403d8a8b08422c8431c8e7515bd10863e6828304fa03ac5d7889714120a2c3cb87d70e6218e440943ab84ee0e3c25a8eac86cf1f0c35f87890cf509de12f84b517fa01441b3827d050603ac21083ab10a22ee45318cc91522267c13b82611d5a11ec1d08e0d16413ab63ef847e84ef12d41d58bb910a2298c1b3828304be014413e80eb17fa3324548899f09b6108413b8d0f08f638344178e5d8f821ffa706c6391cea19526f4c6310ca909de0758cc9113e274403d8e0d1bd211fc1d2805d0bee09da706c0eb1992227c4e8807b07c22fa41d28de988f6379e5008da18e9e1e243ff4a018e461d9438c88030c722802698c3e107be00340a983411c1a2fa41d24af994e22c8435a87b095ef1ec4417445b8c42200a1d5c4b507562ff2210c4b517fa08645dc83ab95f20d9e25a8bfd09b2137c42883670756116c57b82750842179457581cb08f20e945f48d0e984f035c07580ef041618b41f183fd04952bde2fc845b896a137c4288bfd08b61794684445b896a0eac1398b6f09b21084028825f06ce137c41f885117fa0f7c22d81e90c621b5c6a7873113a6316c35cc8a102fe397469443ab896a137c42883670dae20fc12f805117fa049c0aa81530c72353c398800f0bca274c4e38c2711422b542c0850d0756082c0d78de7022a288c595802f0b3e05a403f8532875703ac5ca4367896a137c42884d917fa0d262f2845280a312d412f8151050e136426f883f069209b42218453146a0a1c0a884b500a211e41d282eb03a901460a8827315ea2cc41d5800900a20e9437d87530cea2d821a4c4b5050e137c41f885109b205445fe825f0d720d9c5a586fb15ee2dbc2108d31069234240068af49a63108425a815116961bec14383df0682116c4d98a6f0396062c0078753021600bc35b85990a690d9e35c84b5050e137c428825f09b205445fe841f06ce0be433c86bd15ee2bd45b78aeb03d60d040c5800f005e178429a4af781a2368235cc4b5050e13640a883a51a1e107c35c82f906cf0174136425f896a0ec412f83671a620e9468786b915ee0a1c26c84df083e20fc17c80091a9219dc3a3836a97fb215c5fe4af784be0ec46988d0f0e4612d41b383a51bd2214436b876713a623ec167836d01ae2bdc26c8431060e38c6151836a9bd30b3c65b84db00f610c41b680d702de226c1b58dcb91ee0a8c1824d31876212d419a8bb91a1234c41d88bb90bca215a57cc5e505052bde141828700f61b5c5f1828686cf097c1d884b506ce2bdc19b800f131e36ea57bc367076212d41d28d0f15620bb4175800f073a19ec37b8b8515ed0e76160836a86cf0ec415f836b096a0afc1cd802306ce2ac46e5802b066a0ce41ce83e30cf61e3c57c436787620d9c1d2439b87620dc212fc15502a6003c12f839a9b970bb41d8831a87370afc1d8837106d6008c1cd836684bf054409383b1096a097c5dc8c270e6220fc65b8d3189be1794145425f82a2054c0aa800f024e0ec425a83351a6209f4141828b04be338423f88971522227c3e687d915aa28244cf89d10e6218e42c086551a9e1d9c40c88130d4618242e684131a6934c61f083df0022136426f885110ae20fc36b845b159a274c4508d3102da05ac03485cb1ae134c66078de8984f2ee461389d311423384684c2831ba1338603d816c98bf215c26f4c278dae1d9a5fec28b09bd2ee650f885109b52be61748a3515f1219e3918a5e8a17372c28541f18bc207c23bbc28f04e217bc0f488868e9718d44c44699873a0c6a281c02d023907c62f281f0847f04dc0b341f1804a215431781f10a060ef4147863917fa229c30187770e461d2c2a7823f026e19544cf897f0b021434299869906d60cd41cf8dd08a0721540f8802501de18bc1de87770e96153c66f823f896a0a3c11f80551d5e140c17bc1531a1107c6012860310aa18bc22881f107921ddc5c485e505ed07c62f281f088a31d0c09c8639094619544d2899f1332237c4bf8a09172e09645f785811b3a206c2e280490a7e1e646ca42f78c5e0a3c11f8ead0992114c17b8eaf181e044c595805b17a907c601288550c5e180c67081f110ce0f3c05284510eed07c601288550c5e0a3c26984c90eee08fc7578b89139e090c0d781f10a1614e24e7c0c51cc2002408f48678c72180c09c874301de175c5dc8ce10c5e0a3c4e788671c6219f461381af0362142c61785ed18be079c29c4c27851e03bc31c81fd00ca2cb42868c2690cf175c2e5862f092a127c6988eaf1d62065c2d28b8b15ae0a944334eb1848603140fb4eaf8bda09ca718cb351c62284c0398b449d5b09f426c8c2f0362090c08081f69be701cc1538df302d13aae0348a4490cf122458e890b10cd36966d289249d53))))) (q (q (q (ReplayFast.packedGroup 6 0x23546128b3d0c7a096c22b81bf0c6e216c548899f14121954301860b1006224c3e689dd0d4d2cf631e871b004a05ac44b88d504b62a444cf8a091e1e17942e58aeb0caa3ad466b845d0c0621b442a8803040a1f3400288170f3a2cf21a4ccd5094618f438d8f33112e2a4446a8a8115aa267c612825b1e6a0d2422a4f35879e128c79a8f370bc2216c513872307120b3c5054f37837618f4787871b1e6e17941478f309e6f009442d8a270e462c645f785810b8a31b279ac3cf0c7a1c6c0e986549e67310438d4cd5804a181431e8cd50e353cc605281fa9e5f183466a4f2d8f1228a2782c4a11e0939ce0978e729e57143429a4a29877a28a2794c12f00d22b7a647c8dd191d3c9e26d84a9095e2f7c1f14f2588e613125b8c0ed0c1a2dc211fc065047d2d4e19b836a804308040768b531316008446e4f2380d6059a790c40103713c7e32786009e3b136c5c2894d09520f8a78dc06506412e9e1e78849144e2bcc5d3874c988b2c142f68b20904f31145d444cb9092295441384050eea132c5344f199166071c56b8f178406094a718c3231c613c461e488490eea2a2c41384da9e1f1c6c09b802501da18340b58a91133e32aa240c2030901399662083bc9b7b0f3c6de471b9e1e179438d4cf18ffe28f6201875b8d2e1e4a2cac3d10b291c6e38d88551e1e33c41e8829909be138c42a875a8e373c3c31d8a3d0e3537e6390848d1b8d311e0ff8c4696cf0f442f285e1053202843ae819503262ba60fe81fb018a00ac7324a3d9412178451e471b9e1e18ec5748cf116ce3c5c012860d07a217942e585e10bae0a6405081950326035c32a899b149a29d4788855b164e009438d877f135a1fd4246848b1cae04243ce84a11bf21eca78bc5e10eb92d9e78783d105262d9a5bbc08d1bd5009e0ca8191009e009c5bb4f15832606440458b8693670a4c0c880fb13652d9e2f28b669b8f26b43fd8dc70ff92d9e2f080a10eba065478c81928eb710745b383d107c612a423b87ff0f2619dc33a875b0ee93aee24a8ebb096d33c678783d1109217842ca4ae99e2a0a6478783d119e21e645744cf19e2a0a641e88ae91e2a0a6434e8f0f07a21784050875d0326065451e8a091e2e1ecc0a7802f19e128f61e8875d147a26645bf80249e3317843ae8b8700b62e6a78bc73f1c653c562f28f0f87a2216c78785949e271c6c38486729e231c6c3848aee988f1f346234f0f8bc63c3614c845709c5120624082329e170a6422b84e09e13125426d4ee384663b8c11b4f07826a05b2782c49b12493c0e1e48aba9e03165c6c54eff87922ba64248ae894831c8452084831246237429f80e30ab529063908a409dfb1d0c6ce892311ba04fc29f857e9df7129c1ed89469df30a6426c4ef786460daa779c7b3029e3bca77ac5e110a13bce0d98dea9de3137452a878b1c253bbe712825a9db31c6476c4eed970e072c5b64eeb8c4a091a774ca551dcf06c46528d0487db0fb41f387fc9dcb12e426e4edf85323b7a771c3eb16c93b861c48ac30ecd3b7e1dd8c929dbb19241394edb9da230e276cc0f7164634dc1b04ed78b9e2c3a76ac4e309ba13141dd4ed38c8e20243324ed18bda19a24bbc97713a13b3e4278a20839f084410981ce9d9b2e1c1214a4186c20d6c3fd80e308da2902765c7311a513b263108ec790722c12762c19703f9330607e8cc09ca70c947294ec38f122002760c6230e2a18926a1c8391a8628da0e7c00f039e0f8a75fc46b017a290275ec10d048d3aee0a382589d731fec4858a029d6f18944014eb58b96169241dc83b1a8539ce09488dc9bcf1c643b24d4793922f3c1af4c278bfe20125a1cb930ed1289e1e787748f6b12dc1da84da8d7f12d41dd828709c11ae62e88989072f23c4513405f80be0a2c42b86be8727192413a438d8c4a091212fc1af03d20bdc5b741d582a6003a02fc25f04ee0ed41dd805f0bca0a0c25a838d09ba2bac0ea86d7072e082c31282450a9207a41c98b6e872f017c2f28283096a0e3426e8aeb072e180c210c7df10050e5e12f8277076a0eec02f85e5050612d41c684dd15d61b5c21087d9072e18c469486550e5a1c9c4d2899f114229ec0bf8eaf0ce50e5e59087b5072e09d21c6c25f04ee0eec1da805f107e0e34210c6d71a9e1cc431c86b913a50e5603281fa8727049c3988b94871b09dc12f83bb00be17943128283096a351c1c6820d048a00ac0d8811f02a603241398b430bee11fa1c6cd47050612d4739811483ab03ac106842080bf09dc1dd83b504be12d4428836700be0e4c1ca81d5071a09f4758828a871b0d9c26e8a1f088e11f459841d5872a09dc02f838d07260ed41dd84b510a20d9c12f8de7184e3ac414584dd04ea111c02e81d49d6303ac03d8cc9113e274473a8eaf1d623ace7068a4a9d631cac3628be29d5f1c4c751c6cf0ed139d639287070ec938362e685d91311309e25a885106ce09dc1dd805f071a379c12f80eb072a19246138bae9bcf09f426e8ea3143d309e548899f1c1929862158a018d761d521cac27700be0e5425a88510fae30b2210c0eb04fa288a1d6c6490cc90e4639287070ec50d9e22b8cda80bf0d9c42884b500be287c26e828304be09dc1da83bb04fa03ac1458cc91522267c1c88851096a287c26e828304be09dc1da83bb04fa03ac1458cc9113e274403d8de686cf) (ReplayFast.packedGroup 6 0x3d147a38f431e9201a470e8655133e25fc53d8f390ec9387601280d70c06214470e88030dee1d5a70ec3b11c393d26075863b01ae05b456f8897044a235461282590762214424a8df49e8f183c32a8d29133e1b143678a7b0eca1c0c3398f2910ed3d1639180ed004a18ec07280d9026e3d1430786551a522b7c4cf86c50d9e01a453d88770eca1c0c3394f4581b2039407680250c761c8c7a18ec89cf320e473c4f438dae1d9c69489d30b9635044508877025e3d06034816c8f871e243e14f3f938e2b542c08f3d8b72147a79dc6f306613ce62bf8f378dca25ba79ac2590822071a799c8e512451a2e0b6889b113e23dc4e8830906161da41f4868b057526c625b83b113612ab609a816d10ca225c39488d515022ab465d4ebf87822a5265dc86b000e23f44558cbb16ca071c1294cbb87b20b4465d4dcd87120e1c16882d31d7e0cac6e6825299f312e425b87350c761b5c25b8a5507ca12e424a87671a523b844e985cb0c060b4416988df19f23c646a04f2d896e0ec426f4f25846e08cc10082031316069c0d28923123612741c44ec38e6219142c0477b8b6600743bd4ebb8e0e1c9c3b14e558e26395275cc64b0cc936b62888dac9373042c2c489b89ccb09e46f64e2d84c60e326e2c7d109063ae46334d8d8f021692224c323089133560f382428b831e6c2e0881a98db08341214c638012303c3128c42980b262c48884fa97e726244fd4b899b0a31941034b81854637125b4c77d0d3528fe10384fb12a6230a416c5fb147e20b43d8484d909a3b0a298c84b0ee500a629b80290a612cf62ff8802966f1ba43e94ab582d605b406e8aa780d2237254fc1af00122e1c1468b6892cf06fc0e0891f15691a9e2ea85c91cae1a9c343896713b91ce6086836c859719dc19c8c1106d604241654605840626244fd87d4883b24947158a4501ea0d821d1ce731c590d2606e8a44859301cc074816e83a71c6c09b81d2849f0ef43ba41d383a60ef41278f0f05920e8c42a85e51a3d0b2678781d3049e0ef41648c1b06920a3c6f2434983a6093c1de85e507450b260e983bd049e0e8c2f281d3077a093c787844b004a0a3c0d88dbd09b218f45bf8495134a237c12d81bb1651093e12781d31e1e1c6c1a482c9083a18f4265c3bd166d10761de8d1f004a107458f81671522267c2f286550c063cb4403441d96fe26944508b1f02cd0b2638d802510aa212431e82c88693074c1de8f0f0e360094032807b1a3e2154424860b0c7a19544d288df0691093e0e983bd1e1e1c6c012863b049e21545bf89a511be0b24032807b0693335c14780d701de0db419a8aeb09b212542578bf28593182c56f424f8e36074c1de8f0f1a3e01ec31d802514521dd434b85e5049e059c548899f16fe2c42127c0d701de38720e9c41d0bc6107438d8025049e03bc06b83c906da0dc406e80e903a60f242ec85cd0bca2bcc78882c9143e0cec00780391485074e20e871b004a093c07780d707920db419181d30e860d242f2877517121bec33d86b51516115403d8b8088a301ec783441d8e36009412780ef1e1e035c1e4836d03a60a3c77f837f10aa216c2f0845086ff137c271841d1e490d26787871b004a2154228885a849f0dfc12783490bb200944248f0f0e360a3c77f8c411132293430285a90bae15743908c0486ff0d244248f0f0b9a172c147845715162d043d584cb09b9093e38d837f06923104548899f112e23541278a9f092a1ce254fcf0f051e2124012863b0caa180c30585488e7309643298caa86ff093c1a488491e1e1c6c01285e50c76310444c889711362f3c46a8ad511ee096412a8ebb093a125c0ef81e10b4a2b5c1bf83c90eea2bcc5318723154e19f42c08b270d4631e21bfc849004a0dfc22a8a1f163a1cfc3ec8d8d0f850dfe4248025174e2a2c39f8b1d124d093e1a488491e1e1c6c012824f0e722cf431d8c41112e226c46a8ad518c623dc12d8a270eea1274233807b079231b42bd8bef0d520dfc39d8af1086210e45458ad70e7e370c54f4af186160c1434282a515e1318e01288d515aa096c553846718d92a7e01283c917621c8444c8bcf149a2a7a59ec8491e1e1c6c012828f1a323bfc7328899179e2934602860b1679301622b828f10771cfc26e8c050f891ce61a48f0f0bca1ce441d871b19be009239ccf0f051e212426e84b314aa1a260d88a68849f0d24787871b004a093c39c86890bca0a3c6318efe90772bac312883a8d131c6c78783490e72093c0128cd508aa287c22b807b1e0e11740de85e31132225c6368a4d15aa156c2ab857b17de1b8434486a910d133560dd884919aa0a3c59481b118b93356424802503be059c5458f1111322f3c526873f167b1c8454fcc6718da156a39fc7ab0c4a350a39cc849004a180c3058b0486933c3c38d863d094633541a4816b1132225c5488bcf11aa267c612825b03762cf439c85e50b960a3c32a83950e7d1ce659e863d0e36128c012834902d6225c46a825b03763c3c54f828f17da216c6128a8111322f3c66a85bd09c60f245598aad07021ce416888af038d2ace05e846b15652a7e38d816b112e23546128a8109463c3c3a1838708d602f454f473f9e1e1c6c012898b0b4a21b40e9873908d602f4102473997021ce439f887105521c7c1ae41d38792074a59ec4a319aa1c6c012816b112e)) (q (ReplayFast.packedGroup 6 0x94c24b849d07b62474491893f11c212442898631004a161469586e1164534ae01286d71a17186c4f04c0d858a035c07680eb01ca0e84111868b037a019c097803904520f04606816d112e226c46a88b904a6079424a84a308623d52606c3c11bf9294e0b6891597221da2345c0390d160f046fe829d0782114c271885d09b200e40128aff0fda24544ddc06b13e5245605281fb084a075a3f6c0250daa38d42c2842305f61af4726468b853a04bc01280690d16347439a82d31e0e225c44d8a8111ee0e2424a84dd0862115c36b830a8d1701a4097802510ae2174404848509161b5c0e1891d124623844a8868b06461fb446d89bb15fe0b4c1c28885122a274c47b86e10ec126ee404829d07620cd457584d9092a294a3f6c069004a2a4453d88f91606161437087610e660cdc19c8d0a8dc31c3c3818f4d05b621c2345c02510ba1b5c404885700d204bc34588db0fda23e4387836d1e9a0b4c1d8468b8d16202425186e08d1704bc42e80250dae01a412980470d151fb601286d711ae236c5488a7b16061d84392872b0e6621c41d8877f06d20a8c34985a909f1070e0e182d7086a12843ce841b058f220c12942c584460e8407680e501d6036406b886b148a23f41628bf9090a269c4dd82c70dc11bb61d88453057a3d1a163c29d17f204d424e8aff0dda24645408917113e220c4e38a0f04a6387420c863116d62c0c1638ac70fda205440446ed893a0a74376838705a2105420b83310782114c12986f109c6220c4048a11102926ee06c80e5148a035c07680eb07420b145fc89a7090a21ac47e8223037e26ec09a849d04a6236c48b86ed05a22dae1e0836c957b1cd43b246ed87020e243768330951b04d439a8bef1e760e1a4ddc0d701d60b14370c3b106d90b1606b80ed01d60e8406c80e5148a303443b82290446348416289a6858f00945818ac7157a2172162cd21004a0b146958a8d13760ec419c83351ca20dc41f1885d05460af416386d5086a01fc33d830d0d3a23dc4e58f4b0ece1da43708672937700941918135093a2bfc432807f07822a545b589ba95ff1cd40124a8d80fa06fc5468135093a2bfc7834a8d80fa0ec419a837107c60a8c15e86d908660c3454681e49a5710c4695807d037e079445d8a911e0e0ec419a837107f60f8a695c45315d6115c36c807f066a3c1c6f88d00858b3d3c19182c507c60cd42398135093a34ac1b883c105a20e0448c888304a638740dd81bf0c620a744538ac709a607ea695c49d064600941518363137610c47ab845308ae0b4436b83811a560c1a7abc49d004a06fc12988db122e3d4e39a83869377127426d84d910120a7439981bf070e36fc12942c587be3afc4dd83b106e20b1420083fb001e3d5c7a98f5900f610cc0f288b511aa04dc1294f59811e0a740fe4f57892a12847aac80909b53d4e0dd81bf011e07e24ddc58506961c044dd4f4f86460cdc069833b026a12741f18ebf05a20e0448c889f160616144dd4d218c4e215c403880308f60f8c201878f06e20ec4609800b01a615a42b585090b09303620489a70c4e215c4c78bfb900e200c5fc8c130016034c2b4856b0b0a1a542844bf990ae189c401880706da0dbc5fc83c0934f12142458924931f0f7460d83b107c2189c42b8bb906e21d6c40346e3875e37f41b6898f17f50e861d0813501da009407589a70dc618ec06b83c1152a0db41918c0d1a42295441f82a108a6136a606c73309460e1c48c8883134209641128ce497f70ebc54a8eab181a2fec5bccc1b16f1269e371863b01da03ac06b8f4f1ea60094387860f0caa267c53d876515be1c8c0938135075e269c54a8c1a9ea703b40128f4f0e1e18ec3078655133e29ec4d288df133629d407280d902c61da434087f50ffa1194111848b04aa3874492803d14893d3e07680250c76183c32a899f14f6269446f88a1133629d407280d9074204d4483816d1e9e1d943998d450e521cbc5228871007a27e412a82231ea31f543fd4f4f81da036407280250c760e8409a860f0caa2694450816d0e6a0094381860f0caa267c4bf8d290b023ce6351804110e50e8607686e301d6035c1d08f39146a3aac5924f39875e3ce41508a951e8f306c26c4f39875e2a547558c1b074e0cdc04c8c0c87431b8c07580ed01ae0ebc1d08e3d996228d21d0c3af152a306c75583a106d935363818e3c87430ebc1d083371e720afc6a6800e9e730ebc18c4eab875e0bac6fe49a7875e269a70ec259082209526b6c6e11ad926c61d78a948dc718ec076802501ca03ac06c8e1d0dc6183c7a38655134a267c45088fb14f63d2c7558f2910c621dc47089b10e4a1cac33949b1804a3d2c79c807b13621b5c3b486e11e7f1cb43394f39896e0ec40b6812716960b3c7a686d7108a3ce479f4f4d86160c241f482ba9d5735147558f069e971b3c38787689e9321147a2c4b71e870ec426d4f3f9e0e26c279cc2a108a231f2371c0d901ca03b4012863b0dc63d0c07580d7026e1cc439a85e5107e33e41d88cb115d6136a371c0ed1d9203b4012873101da009431d80e501b204dc7a4807f00d221dc37187671a52274c1128d4111be16f412a46e381ca0364003895b10ee04dc07680250c761b143678f3f0ce61d943718f3915aa25fc4cc8a0f19ca204c2dd8d409c3b04dc07680eb01b20394012863b0e46) (q (ReplayFast.packedGroup 6 0x298a293c0d701da03ac1d0822902c6009407280d9131e1a2c2938733094604d43228811135e3b8401f89d3138e21ac46f888515aa23f44838a8c8fcf0e1c1c4833111fa261c170886a8f5f27bc509898912f6239c40a82b70fce1f444ef84370f7d149e29382c507822a5452a87ae8d1703b41d080d701d608a40b185270d161fb4162c64705891fb606b80ed01d60e8411481630a4e1a2c57f898f0fda12543d7c3c1152a191c4168a0d0f5e1ad41f188f9164128362c28a710c362a4a416c025105a38641b9482d8c3620b247cc47b06d920b62c2882d0ad11fb6076802501ae03ac1d0822902c60f044c7868b1c9e036407287ed004a04d41e088f90ec91fb636586c115591a2e4c780d701da036407580e5074208a40b18527004a0f042518733141a1c3c381868b0d82261c33988fd10ee00e4553829d08a61fb4270468b804a1ccc251813508aa0b9c54587970d16206c5098a0f110a29ec1c486a5158d283607680250e66128c06b80eb074208a44c780d901ca070c0b185270b0a04d45fd845505ce2a2c5a087970efa283440d86311a1528365068a1314ea237c57e87fc9967190c0e08ca7903638bc12d4bfb81da009439984a301ae03ac1d082290386329c5fd8d83181a280a653c0ed004a1ccc640ca0f181b29ec3b24bfb804a1b2c3228b3497c3019c46e4afd844a18544378252931f263c07680250742202439984a310ba035c06c80eb01ca08a409a8afd06460e1c48c889f127626bc7618ab90eca1b2c3818f3895fb03b41d080d701d608a40b18b6a958f1d94556c703130e19cc47e8877154f04d403381bd02da219444b833111aa3c5a4c7c0ed004a0e844048733094604d407580d70452058c1e088f99b2e274a293c135004a0f04293885d10121b5425187331dc21d9c16789d311423c1c032807d194d149e01283c10e6a1ba45b583230a4d23a63818764901f1b544d746e9853a33d2293c13500fa219424a85e714c508a6313885717f6263a0b1c0ed004a0e8407280eb01b208a436b81630a4e1ba4474880f11f127b60de895583360792407c07b0ece11447a5872f113623dc40748f9804a1b5c374843f00f60ec425b8ab9113623dc18582cf0ece3d2c391872d0ce625545a58877066e00e40ab48e980f622064e988a115711ba64048025053a394409b87350dd21d9a293c3a102c62024076802504521b5c07587030a4e10fc14e8e51026e2c8c374c9d311422c0c73e452781da009438182290dae149c4408a028a4f070c11480ed004a1c0c6c1867102c61b5c29383d50f061fdc3748761139620cc3df85bb131227943d3452781da0094381866f0742058c11486d701ca03ac30d85270ec2274c45088fb11f235842c287b780fe2ae2293c7270049058e076802504521b5c0e180e501d6036429389c913a6271c53a88df11f628240b1866f0e061f3c3928d830fee1e0c474879b0f6e262c55389ec91d3204c40a864311d127b6185830d0576238472588631512126c0978047190123e603d843f1c8a0c3447282ba82c7149c4e988a11572149c4e38ad501da039406c816300d223e4322896f0afd23e6398802482b723dc419830b02b61efa293c0ed0a4e08a2474c9891e09227615d88e90ce5149e6a78024845303b401283a101ae08a429386d900fe20463988be11571149e2c28d0b0b0a186c75342e78b0a217465942298742039407580d901da035c1148647058a04dc0128b030db201fc44d889f11ee2744173843108ae287c185830d08ba0a8c19682d305a2149c52288dd12461d8c1568d44865b0ec419a836885cf0cb401281371606227c4e8889715aa1b64173480f9252246c4708f4c8a4f1c3c381891b06163d3421984391e650b9e0128aff0b022c8c28985110e1e1c0c43942298742217407681c301ca03ac06c863105ce203c3188431058a04dc03d84330872149c4928a45037a08a444d881105a60cb2408c5130099149e2188631026e080c19684970a4e2c0c16245279132225c46688d504a606f40e081db10ee2042196c85d1e890b9e07680eb074204dc42e80e501b2149c22e8203143e0cb417381bd0452225c46a8253092a125c7a142e790ba18c409b832d00f60f5c1ec802510c6001c47088eb058a2c0c36c889b11ee0c2c18682bb0cda0b9c03d8b030db2226c44f88f713a20c3415d870f164520462d2861504610cb61eb8631004a0a747288ac70c822bfc24b8b030db201fc5568d2d112e0cb416988d5150232ea293c0ed074218c442e8527101f0a7430d86648a4f03b41d080e501b2149c43b8631058a16dc370c5dd0b49149e03d80ed004a0e8407280d9037a08a444d88b911ee25940f2819d03361a2c36c830b0096392c29789510a4d1a2e31882c58b0a342a114c12f19c1070e1d080ed01ca03ac06b822304520b14097868b00ce06f46068d2b0762070c25b880909b610c40f2889d1175070e695898f090a122c01281bd00ce04bc407885d0dae10fc0e181e5123a248c45d88b511c229ec47c88d50dc2094c12a88110ec1203e695898f076200940de8067025e2bf41298255092a126c2508643101e136c21881e5117a27b46fa8bf98dae2e2c3df498f931e2fe257ec067025e2bf25fccd2117f137c671282529a570b4c0de8067025e114444b889b113e23541e288b911ee274412a81e507ce) (ReplayFast.packedGroup 6 0x34a408c62b0f27161414b866a8837151c39984a3026a1e4c1c38919113e05ac06e80db083520363228d5c8fdb1ccc3b346dd833a2fd233fc92b137e1b722a3c4270ada0d2c39981350ece1d9433f87150e061c5c3a8862902321fb444b816b1e0e019403e80670b0a2b4c2b480af0a8d1fb62b68733094604d446a8a81070e0e2435286730f261eba3dcc41504a51ebe1c4838710ee1f9c023846b04a51e4e25181350c8a17ea3a8c7330eca1c5c38187670cfe15b4251813502c605ac44c8897119a2354540838707121a945258ac70bf61d4405e864304a608ac20a8b82884f1ccc09a842702c605ac44f89d10f5e2fac1a58135084e058c0b5889708ae0a7446a8bdf0f2630f23d7c4a3026a1ccc213816302d6225c5408387113e274456a834b0f5e1ee23edc47110051ee62b6834b094604d44c686451d86070c2fd85130de625ba3d7c85d053a115c27182e70ece1d9436c871707811e4e25181bb172d109e1a5861f06960a443d7834b0f260a440d8885d08ae2a2c26e84270eaa19d474f47af84960914063845703ed1e4e1a582910c56213c74686648eb71d94380cb9102d11bf63b289770ab91a8610282528d171e6c659456d8c8a1ccc09a84a30026225c5408389070e227c4e88a0911aa000c26bc4d704b1149e2e381c68a13035c2ad44d788d620643b3876509ae1bc433f8871130e27e447e87d30e2e0cc21a5c733094604d431e834b0ada135c284868b0a4e004c44b889f11aa28244e8825b10361d9c2de85a70f7234d2009c13502d6004c783468b8c7a1ccc25181350bf60e1c48c889f110605ac0598c248bf702d405e8b3f02d5149e09a84a30e6618f42b6850909ae149c169800710ee22ac2fd83870d161d9c4e988a111be114472f825a8d170c0c3678f070ce6227c37389d10ec917ee48c8a81113e271c78383030ecd15b61a5863d0e66128c09a8ee10712246448b8883141e096c40d85bd0b4e1ee435084191a69149e31e8733094604d426b85091b6600fc0238f0715b2096a284c417082a329a26bc6a50d5e1d9c40d8a09138d0d2e31e8733094604d46728e591a5226944cc88a111be2214504816b184a096c1c4881b002602cc01e83030d4a105c6d940d381a62cf4068885081a7034442880d2849304dc76140d381ae058c124824701a22b0452e8803100e034c0f7847081a72894293800b006238da068c0d102c6035c069834b0491034e0b180d301a21004586434b8bfe15b2069c0d102c6035c123824b0a12309a068c0d302c6035c58f836f0bf611e42ff80d11006201426b824b0fca19dc1a5465f8bc2229c0fd45fb82c6034c58f80d706de091c12485fb1006201c14783b10d1628922fdc0d702c6091c06984d7163d168649d85808adb28f440245098d2e1f92069c0d30836058c31680d70bfe17f440188050ad61a543f287930496100c28440d381a6106c0b1862d01ae091c124856d0a0213fc3f2880709ae0a3c1b88401036d15b60b1862d0836035c2b582470bf6200c4028a3d0a1111f633b86fc81a7106c0b1862d01ae15b42b580d3147a2f0a069c0d702c618b42b6856b08fa0dbc1b880d30e020d2e1a583b08adb106c0b1862d01ae15b434a87e5006a092c12483710bfe135c401456d82c618b4402880701ae17fc12380350a13135c1b8447d82c618b406b847d049215b401980350a120dbc34a847b100915b606b81630c5a11f41248247083615b42d08e0f100a11ec26b836c8b431f9434b836f08f6200c2d0865e88fb0f7c20d81630c5a035c23e8479100a1d6c1b7468b8016304a293c3b1183637d220dc1630c5a035c20d81370e62191442888030f9a149c24a84a3076237d2293c8191426283c45088df12fe29ec0b6825904b6070c3b28013016600f479b44f98bfe091a238c4710fb619ea238c7df0f59106e3168ec6874335441f1432f8dce21ca0e1c73103850b1e7408544810b218c4468084838719145f74163874203b407580d70452058c2938eab03860a7422983c10dda0da47018316856f176c2e78988856b1b5471a422b8c2a26220e1c68b0ba61a2c2ef822b056a0e8423888090d16149c06b80ed01d608a40b181c3004a039406c886f1312262c73988dd00ce13e415b8a0711a622fc11881e5040610da15bc98b11ba262448088e710de353419782c7086e079445e841b09423c145c78b8b0e1e0adc43d44f9843e066c7828252886f10dc21e8924883722fc45e8d4d09f22e3c3fe87fb0f3a10dc20d877f05c62d6a27cc70f14961cac36087ae84570ad41d08471101203b401280d701d608a434581630386039406c8225045621bc4c4898b11ce39cc46e8afd04aa019c250880d09363c145c5843d03ca22dc53a887f0fee1c3c15b42b5874211c440480ed004a035c07582290d16149c0b181c301ca036446b88d914ea22e42ef84f910de262c15a88dd0e061f3c6a680670fee08ac3de81e489f304bc52142b591b222e443789891512262c480895111ba0cbc03382c7056a249421e8954856b239c441802507aa12843ce843708360b8c15a8a4b0bce1c3c3bf86cb09f224c2238c0d701da03ac1d0822902c6149c1e08e3d0a4e03ac1d080ed01ae08a40b187ec858f126c10182c708e11fb61e084db1d7e306a345c52701d60e8406b80ed0452058c42e84551d560f0418c82bd1836)))) (q (q (ReplayFast.packedGroup 6 0x143c2888bcf149a2a0456a8a5917462c6c71583d90da61c7c6658a2b125e1056301877d0fe6201a1eccc3f166619cc12081a915ad01ae06881d300d50ace5a087890fb501d609a85fb01ba1abc1c3406b856600842518135082a19143a1807502d6225c46a8a8104b201ac05e838680eb0acc10f802100fa034401280dd01de01ac46d8a91180d01ae10f806b00ea237446288af0e86191403e84a3026a2e5c12c820507b211ac0e383870a1e168448c441581a2212a159c21f004201ac03a84a3026a058c0b5889711aa2a0456a864504b2096c1008a4511e21d0c2c083890a2210541724021826a0acc0b6889711aa008432289068b8f184c0ce822e804304d425182b301a2087c0b6889711aa2a043228743172e09641c48021082a087c09a816d112e2b5454088d5094619143a18b970b020e24024851105ca143c47742b185620fd471c456d90960f3c374454781a2074a279c25308d61a82159c0d1004a087c09a816d112e2b5454088d5094619143a18b9717de160412c8865071214fc289851108d610547454021804a058c0b3889715aa16042878513040222640df8a5b0bba2224010886f13120acc49244d7948a240221bc59105b90d4630b87210ff50d2e30b8df885c3121c1b0421f8c8a04d4251821f02c605ac44b88d514122a0444c8bcf113603441708591004a096412d890704020d441a582dd0e862c6c1c3838910360ca416a85c7086e332c3d2871f1d2d10de58d83891036011c16a8e2b19961c7c48d897b00e6069427982408697034410f82e106950d46068821f05c2212c2c88f03043e04d40b1816b112e23544838a0915020b84068848d090e164425182dd0e862c6c1c3881915ae0ca44fe87d28697212c2c88f0285c3058c0688025026a18f4797421f81a2074c0688591043e0b7642583cf1575087e3a1864501a2164425182dd00f6212c10f42dd826a3c1c43288970bf623545408ad504b2096c3f583890b0211ac16a85c51b29087e30f8e8683471e6c321881a81a3128c09a873301a20e1c54089c7123224ec44f80d30ada26bc0e18ec30eca3c1c0b586cb016e1b9479c40f98d961c4c3b040d181a2034c1a58135034603e436a86d70b0a3934286821f1e0e225c56a8ec2843f034c07c86d503461b5c2a3856d0e66128c09a8085007e00f41c4891911062e5a07cc54701a215b43998135043e0c9416e89bb0ece218c4e98895114205ac0b180f885bb087c23583d70346151c2b6834b0e66128c09a82dd05c2271c4d742e18946235454082590c86373216ec135014a0b74783889711aa094c0dd829d08a607ea16ec085007e00f46f8421f8e66128c09a8ee10346151c069856d0e66128c09a89f3007e21ac00388c311561d9c4e989c71142237c504816b02c61a842e08d9e8347151c3a8832506520d4410f813509461ccc069868b0ada1b0436584d7149619cc4638a4500ce0b7456b81a3117622d454888d5086d068e21e81e50346262210fc3510ea20ca4192854701a61ccc25181350f5e019c02382e1043e231c4d789d31142237c21bc16504a6058c102421f886e292c389876113a6228445f88df043e05923d7c13509461ccc06985470ada21dc3458e7e86a31d4419483250a8e034c2b68733094604d41c489191502245c44f89c7141e1ebc3b0871706a21c4c0b28067148a27ec52587d30f3220523d7c733026a128c1c489191106034c2b686c10d96292c52281bd172d1d4619180d10f5e1ee403d83c10fce2a044e387508fcf151c2b6834b01a204d4251873307121f9c44f8883101a05aa3f3c7b900f60f0406887af064627443a8c75118411ee63d7854701a2034c2b6834b0e66128c09a87b913a2284448c8645159a1d946ce86cb0e061f9a3dcc89f1106059406b81630c520a5c5698247037a1ee2408c5df1311203606b81630c520a5c5698247008e1ee60ff8252843f094c10f81e48f5f03441a582290e66128c40646af9232227c0b54547816a04d42a38bf68b7f10dc52582df0d5e24943c187be8a8f030456a81c2884f189c42b880681a3034c2b68733094604d4068816b112e227c46a8a8113a20e1c1c487670eca1b0436b86cb0e0a1c64495867311d61ebc00280bd0f720b92068c0d30ada0d2c39984a3026a058c06e80ef084e03443b289d3138e228446f888514123c1c1c4803f148a21ac0038901118622ac1c3854707b211b423588151032094c2df81c68a8f0cc43788815103216fc20b81c70d41034607781630e2a18ac068442781ba034c2b68733094604d4213838710ca2a0403389c7148a1d9c3b286c10d961c145254427864603bc06e80d701a615b439984a3026a151c2138897113e235454089d104a61d9c3b2846b0d961c143f3454781de037406b8135084e225c44f8a8113a20e243b387650e0a135a213c45116d5034e2138547037e06f439981350946034c4e9888507120e1c4e38ad5114215b40b580b508a236cc3588ec28a8f1ccc09a84a301a6274c442838711be2284213856d04a611ac05e813502d63c1c0b180671309135e35281bd037e29146d9841b8d9e292a069c733026a128c069816b112e2a041c483871412235420d864509ad034e2a38733094604d4408889715020e1c06983510ec9034e1a581630c56034a408c34b0a8e058c315884f084e3c1c03e881101de) (ReplayFast.packedGroup 6 0x172c2eb898911f21c3c3818d45122a292a046c08d0782114c10d808d07822d4a046c6af053a07b404685e119b1023616086af053a01ac0f681d30cf60afc1e08453011a003c19c82bd18360b041e084db10c2354c0628c1084370264190406b84360f04357828f053a114c46b86030c1a263c035883f09b6200c52a82bd1d7e0dac0828c12931f086c357829d051e235c30683c11a7e37f246bc6af053a114c46b89311bc23392498c83f0f69235e10d83c10d5e0a740f6845300d620fc26d8a550bc20af446b421b8d5e0a740e981ed043624c41da43818c1224ba161c79d15ad08fe19989030ce5086e357829d03a607b42e585d71312086c09b8731174a2e5444f86cb0d82274473a8a4a84371abc14e81d303da175c2e584530436323444f89d1125d086e2298c41191907b6357829d03a60a3c22981ed0436087c1da823f0c7a1c5c4d1848d11ce01944cd8b81064108fe10d821f076a07b42298851129a136c60d878b0f8a2804505421b83da1abc14e81d308a6211411f82c30f6a310444c8bcf0f961f5c422845314aa1a3c1c0809915162d043d487ab0f120f8c33d821b0def1bec23f468f8fae31121c0c7d707022fc453885f30c421eac38c83e30c5f11fc191831d05460d721c0c7d7062717b440142c3908a1abc14e81d303da0a3c22987b51882226444f88cd179e29d44e8868e847f211422987b5047e21140f686af053a074c1478c411132227c4668bcf14ea2744161868f151d0b0e3e687d70c1e1c5c24687fa847f2114357829d03a607b4147845314aa2e94548889f133e27443da84db062608fc3eb8e150e2e2b9211fc23f0c6217b44738802847f29c43d487ab05f6002402e8c3683db114c1e081ed108a08fc09a8c41112e2a041618cbd059e21141e08453057a136c24a8ef70701152e004800d02390b0e1e084531776211465e423f908a114c3da41ed87821abc14e828f08a6087c31e81ed11ce2694450854b058619ec160823f0641152e10f86af131e306c19c829d051e07b41e0845318220dac0168dab067204142a580c5018e18bc1d486f71e3d263e10f8b8483db0f04229885109b6306c78e81ec928321441da8f26858704dc1768cf683db0ed422982bd19220c8433d81ed0585239e30786548d1f1c5c246868f0e5e1d9245bc2010a891abe22988b700d6239c4a086af03a6310444f89d10e6a359c4aa498d896613724aac84517be3172357c8b700d6250442288e708a6310444c88cd12aa1994301861d0f921abc30f4955916e01ac3234941916e01ac6de88b700d6239c620889f13a225044aa49858c3a2c124bbc61d1da5255639a8d670ece1d9436a87191319250645b806b11ce074c498cc41113e27442e585d7125f30744c5898911f21c4c6a28871122b1b043b348f98ed21d943658d4491df123430787bb0ff9239e68b880914ce0f0422984d914aa0af45db8320916f22dc22983b511751bb622983b50dda0c8245bc453116e1d4404c8337076a2dec60d48db83a6212a45bc8b703a615b246cc85d09c522de45b890d113e0ed4229816f00ca22ee18f808d156222ec7a348b7876a114c45b84b709b122de1da845309b20ed422984af183622dc38b8c9310ae21445db808d117522de60d84af076a114c45b8c9310a2023445d8065014a1b5445e48bb864210046f548b7876a114c45b848d06c20a8c78d83b508a6268c45d88d7814a0c8245ec91502dd22ee0b7889f13a226f427148b79836286c0d888b700ca029404c8bb502de180c548889f133e274467289bc916f306c0d884af076a114c5bb48b5876a1362456c1370e022b32455c3b108a61bb426c8c1b11e62d4c04c48898762222244ac3b10c520464444c2471a0a306c26c8aeb08f20db243dc11f004a1c5c3b4482d800e256c79e480d81d201cc0b447e78e6219143cc851910361254250849b0ea210c45fc47db81de05a458e807300d2001c522895b1e0a068c40d87990a3d1ee61da845311e63d1a3d7c84b0b411d461d884d88e7b212c39bc7310ec91ba606b82468dcb187c76946d397221d92357c197091a08da350c7691cea3abc321c6c514950f66548889f133e27443b486d710ba214431e8b7e860315642ad85af09f5069618081d3026e03bc10f83bd0b4201fc0b48899112e22845e78a4d15aa10541ec8643149606943908c9b0c22185c4c485cf18fd0696077821f03a6168409b807f02d2228444c8bcf149a105444b8ad50c86292c1ec83bd0c8a06941538a450a7e2e7c5f741a581de04dc03f8169114222645e78a4d082a0ef45cf898711fa21c44a08a4b01de04dc03f8169112e2b5444c8bcf11362ccc5f7853f066629141ac824107de069424946438c8a1cdc29e8bee882b1b4c27482a90e3e24bc2ae841506c10c060e98645026e03bc10f873d0b4201fc18045a1877a151a1ecc1d3026e03bc10f806902d2225c1de83d90a8f164455d43d9877a2b5432285131bed0ab616b83c484830a9c2758240843f034401281350946087c0358547109601d432283d8834310e4156830c80eb087c035807f01a2009409a816d112e2b5454088d51136128c3228743172e1fac5f7858104b2219403a8b1b0a7a143c2358a59066223f4456892107b621ac0e381a1055603a412043d98e8601fc0778169165e2cb444c88971136228429f853d0a26)) (q (ReplayFast.packedGroup 6 0x1b1433941238e360f1c1e683d10776048c42e8851108a18f438b84a30e66106427c86d9167e27244e989c7179e237c47d888515aa28246ce881b0b8604ec70585a30f422cf209dc9390a4e04ec43b82a700f20c2418682d106ee1104244835a8a4f21b445984a316360e1c19382050a4e09722e1c14105a63b8227cc71b0246115c20c83d1078e214438b884510ba0eec1e68299014207ec0dd8733094618f40a385c30eca2b0c58c44c1959e2dfa20cc71b07760f4409188450e660f1c428871710ba18f45c041238e360f441e381230e2e1c6427c84190b1a130227cc71b07a2048c1e387170e320a6450c810f09f2200a20cc71b07a2285c31e83cd0776048c1e387170e321ccc251870708ae0a645b987671a522eec4e3860903762b5450481fb1036028420c8b3c96e71b642c480a117262dca5ddc63d0ece34a44e989c70c12237c50482571036206410185bb1cb52e4e5ef8a570371285e38d83d1078e048c38b871908ae0a647784829990e2062091c71b07a2115c14c882902460eec4aa863d0e661d944e38a09192a38ca46ccacf19c920a6091871b0776115c14c84c1030e06040fd88d9085a18740eb866509ba20a426283df1726285a46cc4571515130630e8c388247115c46c8bbb15162f4c22b8299014207ec545842d03ae015c00680090e360f1c260859305ce048c0c64bd397762dcc22b8299014207ec46c842d03ae00240dc845717760a6405081fb085a23641f1845d0e360f440dd83bb079a317431e84a30b852f1637983270a892eee38d83cd07a21b645dd8769138e282446c83bb0532115c5458bc50c7a31725e2c79718ba128c399881a977723645dd84c0978707ec0c3866889831c6c22b82990c3e19ac0c3818109822a2c50b842d03ad2eee46c845705322a2c61e842d17270a6461e8b93037200240eb4b93853229a246cc4570532236426e4b7388ae0a6405081fc91b30f741ef871b07760f441e683c7053213145b9818702f2028476d8ee9091a183c46c4b7388ae0a640fe8b0d880a2d0246cc6d90ed2272453a87fd0efa355238dc4570532138c22b829909b2211446c871b16e62c341ee83df08ae0a642628ef303162f4c5b9884510ba18f438d8b0d17262e7e473899f14f61cda5c9c8d916e6115c14c8b83836207f246cc71b16e62c341ee83df08ae0a6404f80a114de2e0c36c8f0d10ba211431e876913a2268447381b101f60844121440d881a0c2a38dc45705321c6c46c4b8397061c6c42584e297071c5c38a84d909c62ffc262884496e7115c14c8b7309b12dde4b689e496e73c34422885110ba236c22b8299092a306c5b980a103f606ec21283e308ba11cc5bb8b83170b1c5c38a811106d92e0e399863d0b862e063b28a7311cd2dde5bb8e348b87051c399876513a6271c46f888515aa282412e83890fd63b0c2bf881b017e0b542e14b7b8e2e1c546104b739e1a211446d8c1b0e66125442e863d16e62cfc4e989c7110a2b54504881b028e2c6c2ea8b3c96e7115c14c809f03f610945b94b7780ba075a5b9c1d700ba0c7a59fc6d90ecd2cf636c81470c6639dc7704b338a762c7e0a3857e961b0f741ef84570532348c4288ed495ff17444c443a18f960e8257ec01d07e61a446da45c588aa1ed22dec60d0b79077607b860d03ba125c787871915fa16f62d68237119e25d42d4855c83bb074c30680f70c76051c465820104061c6439a85bd05a20e244898919119a293444182370aba096c2d981dc8b7b1cd438c814701ee16f446a8a8115aa096c3f5838915ca160471582d50b8a3b6436c86cf10d12bf60a3863b01ee127478787190e6a16f456a857f0b0216e42d28ad7054a3b64482c6cf0d8a2c9a2dec905138e2dcc3628b2283bb03dc3068913119a2f3c11b85bd03ba16944548ba91e1e1c641b04ae58a7a1cec2bf4ad9842203ec123437b86f60de42bf4ad385a60e120d3c2370466081c53f88c3034e2482563c2a3069e2f1434d4aad8406249a319c7350a1e18cc2c04aa79ca634ca549c7d9095a20ba546c8391c250ac61f482b094b70f3c2704a3d81da05aa512c3c109b1280642b8b0693e707f40fd81b31ba900f631e821f134a267c4508a7b1cea24544ef8a4b13e62804075812f007a05b424a806900ce114c506c3b5051e1362500c9f301ce36e248ac72b122900f646f88a1025e05b401e825a93e717940b5816f00d600ec0948073148927be395876693bf1c4c3658768937f24941d1c5cb0bae26220f6c21f0e320e8c45e86d703d90e8e38c89bf0dae01cc3b489d3114205ac2e583a2937f087c0f649bd826e1cc44ddcb931acd1ebe0e987ae8d5f3a4c12a468590261e643cd851e8bf704bc033816683db01ac6f081ed0e2e1abc31e8ce50c0e1734490898b131223f44dd8899113e2f3c4e88e750eca1da439588710d0a0d841ae848309120ccc78281290bf526ee0b5816f00e239ca357c3b5096e1abc498c84514c51abe2f2806a84a31b5403e88bc83db07b42f2845483db17944a0408d88aa24c2035c6af053a0a3c0e981ed00d6183c10d808d0e2e1234128899b134a23345e78a75114208cc11b83611b0605ac10083f3003604bc4524251891a268c38b860f11ce172c2eb898b11ae05ac7398251002a08cc4c7ca5106c1235e38b8899113e29d44e888ef0ed1086e620889f13a2) (q (ReplayFast.packedGroup 6 0x164439a829d08a607ec5a681fd0be6192430d861d0e42187c2468603032e072c4e489d3119a2f3c52688a1110a08d45d28d850aba05a45c48691010a230c01f88e307120ae424a83e504e606e451fc00b02b11496229829d03fa19245a6861b0c3a1c8430f848d0c06065c292866910ba1cf44e488cd179e293453a8235174a0d7c2ae855b1b0626b405f846b003e28fa5a6c45307822d325d2c29d08a607ec0e5871706c2123430f88f3041a341c3248ac7985e2ba413949c5896a0ed42298b0090cb1b5c6b545e98b3a17a454489908edb09f426e474981d6120411b874911322f3c1b082e1054e228a3a4c0eb17491b7624086dd046d159e14e8c9288cf04dc03e8b3902ce06744e2445f8bfe0912192c1cb0c4a2e1c68340c3804a2a0c33e87490e9a1db43b7872307a20f240e983cf1b2e23345e78a4d1b3e225c44d8a81117223dc6bc80c309720a0c2a4836709ba2bac22287d90bda1ec4538419f85aa1b1c18540c38e9a00940e98a830e46030c3018566818701ec5268bcf027203bc33e85cd1b56067c1928865070a117c23382d305aa0d6433982a710ee14fc061419f80f619f40cf83851b4e10e4563419f85a60b541688ccf149619cc21c88b11296072425381e5033e30fa6d5c70d0a7a156a6d3c389070a2b1c2198efa958f01ec0778305158e17943c44d79950204e407787210c16319c58e855d0ab614f429f8ccf0712369c03d8d790b9a10442ec85a498d710c426e441191522b5c6358433082207926bcc48d046635e410388c30b9a24826d3c60b01de1c842ae84e5097201546d1c5e106cd367e01280ef1755365e01280ef11322eaa6cac51300de0f126c9c3d1024630bc7854d7382de2f6e5488bda99330f2464c4d6982da1754690ce7b131533565488a3c9743283c570475986320c842158ba08eaf0cd41b546a784fe37b21f7c5e10d4d0496117819d04660fbc49341218242002c09246798eb219e43ab487d8dae21f25d3c6711cd110564bc8414969b0a0c5a648ab851e22aa55ac3e11a411ee614787b89073203455a4549907e15220f8c1f110b509e613c8cd4848301e4120473d8e7a2022347c8390d1d0b2e22a8ba684bf0ecc16541ef83de097a6adc5851ad121062c28e8e85e721041794d55907e37724ebc6cb13ad225613c8d94897b1cd425e4291852222521a8c48d06a12226147888896a70ec45a942b58dae0ad22c5c49f0b1501461dd8050973717845cd42858b0a0a12698c5e11ae5329e30d87709903058c5d24bc987923252500c28b14011b9614b86e496e703f45b94a93907e2a4a16ec1d305b914c60e9853095d32cac57444bb897634c2065c58d019528be2c98bc8944f202451749cd9012393a38dc2831cdd0ede1d88d5a82970edc0a544498b12369a21bc1d3086d0a0642d8a26806300c479041858246061465341f9896a1d420c2c1230e360a040508d930b3235546408185030e07e422b8a6f01fa02bc03286d9108a1cc43b389d3138e2b54504863909b2125461784b510320f946ce83830f9e0b444928ad712da382c2a289cc8707221447d830908920e0a699c6311a6536560e6820916dd3206140871b030e115c6404d9390ba35526aec27507520e940e68be89aab1c6c1408457030a061c2714d3f9086354225ec7230e6212f269ac6310cca191442144bd897a0ea2699c7351a5134b638a861a874320e41d0471b878e1c6c0ae4d2b94ee2dba690cb171a172fa41d4428188ae0a0267bc36b05fa1ffa67ac71514d50a6e1d9829b1b262d3e5a7819299c32cfc2c94cd99cba29c265dc639103130263828c089967295c70d4c8d8e0635b43b2428182460a02643c6c50e5a1d9a600c6470cd10f2e1e5859703290a364e48a75190e1ff2140c28d0502323453b8cbb1802072c659800e99971c543af4cbb991a29dc14089f3196703f41e3818a994f0f2c64ac85b196d32460d981f2991b042414083c703fa00c41b840b3846e08c4059820688b31cd459f428d878e0a34086818b08b2015c0fd4459953e0a34086818b001e033c39c43c38f2e1f1a0fcc3c3013e116418f8321057e07e4086828d0316016460b800e83f30f0c04f845906420af415f81f9050229dc0c58c0101fa3752214c597157507e604f845907860c7c19082bf057a06e40fc805d0851321e3be8b40885310a40eb4b4d89b22d346174c818e3630ca63cc29f09c52d5e3888b56988b18f461ec733190238ca49cc49d05a224e44454a1789d2139c50b4a5198ca2944240414180da05040de82d3078930e6243819b046d30de61484fa85c30a94170488b893a10cc0df82d11115309e41c8a93143e1f12612c78b1519304e2f085e302450c76167831c8d3b292c34e867a8a4f1b342934c078f8e2a2c3ca885097f7115418f4bf78c4e215c3334045809601141c44bf5878e0a7c0c84bef87120e1c16a8dda913b0c2c18682d507e6006c44e4acf8e2e2b3a47fc98913b6262c47f87d10f9e2d6c36283330ec227245e78a7506b61ff41fa878697a71b3c5ddc6c515dd2e4e3628c7896e70f1c19d8368954f03c42438aa6967b0a4c1254ac3908a295459040f99caa34dc07c48f581e223d24c7c2a701e2263c6d14a179312351249cc91707051e860f98deb08520c5a293c6c3149513e61e1819488330b5416887a482771d943b38f4b0e06) (ReplayFast.packedGroup 6 0x1f341a842b1891a1c6430686550b7a266c4cf88cd179e29d453d823706c20fcc584408f806e09dc077821909560a0c04788d71756114c2558283116909de306803701de12ac14182b104ee08641418dcf09560ef40058009175605645488273133e37a2158c60d006e03bc10c84ab08ba0a0c1588dcf132221541e783bd09ba10c43bb85030e3e1c34363812717b605aa363c60d04e62dbc31881bb03961954630800f134a26740348073015e23ec2c58877123638ac33986c7060d1dde25582b110aa373c3ec80c31859140e25582b11b9e0ef41e78991006e03bc22e8bab0c1a22644668bcf149a0b842ae855b0b96175c490877b118608bc29f8206856312ac141827784ee114c1e784d880371c5c2468899113623345e78a75106608dc1af836111de39246c182b100362a5a13bc0370e2e123430680ef043212ac22e8283011e115c42d84e1077a32145d58899119a2f3c526823704662c741b0855d054e16cc0d58a6d040d023e38b848d0c1a03bc0478b1d06c20a9c13b8899119a2a5c11b4277891a03bc38b836105520a9c1af860d02de05ac034807f024e02e413988770c62256471385bd09f6293a047c60d121a242c44f88d114060b2411b87fd07ee2a5a01bc21909560a0c01b84df04ee009442a8eff0c16023c07685030eee20341b647778a961dda281c02501da002c281880d866a18e456e8baa8eef003c19d80c508fe1af62fb8272811f0a0c10c8277004a12ac01b84df10aa13643bb8a3d181e072c5b7805b024e232401c80d70c62182c77f845708a634cc36d86d10d8e023c3a18d71101a1af26b8c89715aa160457285cb10d134ce2558283006e136410c87770c62137c13b88551dfe115c229843108ba035c6078039039623245b781271656016c3a18d33112e226c5408ad510662c6c2c085cb0bc2175c5c58b9d0f7d34ce3a180250c1620340b4807f0d7b00942e585d70a6a13941d385570afe15ae56a8970874f14fc521427789560a0c01b84df09b2115c10c827710c20e9c3268776874f12ac141803709b2115c26f827710c2114c36b82190c1e1af413984ab050600dc26c821909be114c22b86d704ee218430786bd04e207ac0938c630bc20e9c3b38b910ad5318e076871516851af640f8d331b610e9e39184ab0506136422983e10bde1cd40a98335074e003c17c86bd0a0214d22b5c12702d605b403980690c1e1b5c69485b71ae109de2558283006e136422b84530dae137c10c8d2304ee1ccc3b389d3114215ac52d82730bde049c0b580d706da0cec0ac4a5b8dae1d9c4e988a11a6635e430485cb01b203946cb456b843212ac1f082830ad62dbc0e5862518c614e4007456b89560a0c01b84d904321ddc318845708a61b5c13b8d230e661d9c4e38a0915aa274c44288a108ba049c2b5847f06460e141698eeb024e035c08c8169101a01fc2c0857f15ca14fc435800713ee256c3e986848ad7049c2558283006e136422b84530dae09dc69187330ece274c450847b06da308406b8c0f165605a402d807f0b3e14da01bc0370ad61f7a4c8c85106cd1a565818b91167d15ae01b83c9076215ac39987e28ad7086401b84ab050615ac2f7869504e6049c1e487cd07620f0422e830313221c3c3818a5b13a61d9c36b83670c72211252dc8a1110a05b40b5806900e6036448d886b070a23f419849918606183c3b289c913a629d445088fb0ff61fd40b68b0302d6122c2d5806900e603642db886311ba23844c889230bd60b4421a86d70efe0aec18348f381da1c5438dc6d302d51a561418c0f0be23a82197c62311e50c0e30788e71a522b7c4d2899f0d8a1b3c0348073060622844428a7b02d60e143b280d9065d15ae2fb803689831c542604539981e083a1b1cc0f195d00de1d883c107920864255847f06ca0cec01b84d306c6086425582830a7217b434a4539843212ac1418a5b0db21b5c453871b03fa003c01985391b3e17d42cf856a9b3f05641394a5b850634cc34a4363843212ac1418603048e183c3068851100a1b5c1b1869584e617bc0ac436390a20a0c62388a703fa1f9434a85f50ad500de10c84ab08fe0d9414180370c06324c12340378956086423f833b06c60d9401b4a3d8bda091a01bc3c906ce0f0436b828309ba0ec4699872104e609c42f78a5b0ece049c0f581e9001e368c4e98037114228f42804d97931639ec7a088dc8e431c8c3998b208e2f1c8438b80249af30a0c30786091a46215413b873317c61d9c03989d3114205ac73d8d6b8b96262a17ec11705f9140e012836d0a060daa649c6030c1e200a623cd330c1e3bd25d2c3d300bd2d16027815894b72bac10587768e0337244e94085853a2d14042884b14b50216032829d174a202442e865904e609c409380850e02353a5d2c29d14b62d16324827094b70a740f584dc89af135c19949c59096296a042c0a500ca0a742298a250b3a186c04287170e7a271439a8ac782721d6a39ec6590e7a09cc4e98127168923ce0e58e16807f00fc142829d08a607ec01f808503fa065c5a681cb0c92199442588090e62359c4e488cd149a29d429288f3041a2b1c68345258e42123430b8351046a311c2ad408590ae199413584dc807f2d3430e861b0e42149432d8591138a1cd409c87651392274c01f8bcf11422e9400a8168807f149432d89c50272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29dc76e403789560a0c01b803b0416014453b8d2b04e6072c5c38a3c80a3041c657403b806e12ac1ef828300760f4404784d90bc202843ae8193155629dc015802f1aae07d201dc0370956117414180510076115c0c281f10746136424687170c1e1ccc1e687651392274c5e78a75110a35343fd87fd0f9a16ac041832304c1020e6c2835f06b603c41fa82a90f0e333c4ea8c49070901062558283068500ee02884ab006e1174141803b079a0f1c36b87350ece27244e989c70bae172c2f08bcf149a23ec56a80a1010607ac13b80410626085413a81f5024e29dc01986391d3614ca10ac45d014209dc02081cb042a295c30680f70e3215742728d568627178405081fd03f6072c10a80331a6109de22e8276842b29dc007821504e507ae01d8037079a172c2eb845d03d609de21d8435124d07ae01b80510e6a1784050803b079a1b5c3b389d311f627245268bcf0b96175c1e3845d07be0a0c02081eb09a607f40fd8269031a00ac0dc4041808216220f5c1eb0fbe0c4a041c1eb09560f8441f87d90c9a2be2020c6d70c1a03dc38c855b05c2157429f898915123aa44928951002e0b4437c84fa807707ac02884ab006e11741418d2f09b21ccc21884530dae1d9c4e489d3138e2f3c47d888515aa00ec39986d70ece271c5048ad50bae178431c804105a60ddc1ba8581173a2b82020c5e10dae1d9c4e38ad513a6221447d830b060e005402087eb1dc2020c05c841280830de41bd8581008209da01dc40f070a0c2c183803b002a1784041813f0827218c446440f85a60b444df840f0bc202840c580d71bb23304152848706b1103e0938a77002218e42bf82778bae172c2f083a7089107ae02884ab006e117414181eb024e29dc008873507e6136426f843108a6218436b89af13a6272c442883304ee0e1c1c2840f05aa129c4a28947123e26043c187bf0b961e9a13bc6d7135e274c47d89c914ea2334008860f06462e1413b810906d20a8c186830705a60b4420989a7111e178404144138ffa1fec3c1877f0de2333a13bc48d04ed0fce39a83c71ace12344e488cd14ea09da0f5c051006e11740f583cd078e1b5c2468717135e27244668bcf14ea0fcc191835f01e209da1f9c60f095600dc0f583c70e2e123402883cd0dae26bc4e48a750ff61f3413041eb8c1e0144255803708ba0a0c26c84df0862114c43086d7135e27244e988cd179e29d447d81eb170a104c2468acb1b0a0fcc3fe87fb1b063aa419487830f9a0194667847f03160c1c0ff80d7104e08d2209c36d198204240e582191a550fce2468d8506be3aa406b8065031507ae191847916de07ac0e5818b1982035c246871706bd01462558037050605441dd805109b2137c229845710c21b5c25d8a6f1532035c1f98323066a123438b835f1a6e1da21f9c4ab07c20a0c68783a510422fa40e5827484ef1c5c30787fd0f06360c2e58921152e230c05941eb812607ac695410381ee1c5c1af8d830e8635f424f837917160d2c28c8580811f216c6c94037806e040c0758277011e009425583f300be07c409c87350dae2e521f9c71703de0e8c46b817f0b961d121d1c84506cd07be31c8b9e820709dc0478025006e08642558283065e09c45b781030c9a07bc430845709b20ac41e981af05ed07be141832f16de009426e8cb707a605540f781150485040e2558283065e2dbc09382710c62009422e805f174a18b451181f10e6a13646918245048e1b5c2188d4f020604546f989c913a6271c01c8bcf1142221456a8a0902d22c6c2c0857f00fe0e8c23f87cd10261a143cc895b123e001c15283270a860d74389892a874711ec1f94277811e00dc10c84ab0506114c13b832f09b22dbc1da82b1074618b40f8824702061f7c23f83f3868e19dc6db43a384ee0a0c10c8453011e0cbc2558b6f004a13641da873504e200dc38b876513922f3c1d185ed048e035c08a85f700b218ba1d1c6310e6a049c38b8765138e2b542c08a0913a6228422984dd00ca02640528169015e033c31985130a22039c23f88dd0f9a207c4f1881310320fcc1c0c4130f490ac61218b2b03e509de229808f004a00dc1ef82830562268c13b80651d890ac601b80eb08a6023c012828300be2c1c0f88bab107e2a4444f86390b96267c4e883810ca909de075848d0e2e183c11b88cf1522242c53d8bab02d60d7c3b283b5024e0c8c25e41f189562642047c21909560a0c15885ef04e6023c01b81f108a613641da89cf02b2091c06783a283e3086425582b10bde0a0c1388273011e00dc13b81af03d2003c26c84dd15d2054c1e98651109207c412343a38be211fa13bc08f04320a0c121803709560ac413980c5023e00bc00885ef1cc22cac13881bb024e09dc305871701de2ba421884570ad60e8c2eb850302d2226444b889b149a23dc2ae855b0b9630a459383a705b614741e245038c72182c38b80ef00d201fc2e583a71e56140a2b5c0ef0dae2d0a158c08f006e08642558283147a0ac462d45038ab615ac2bd43f388a6136426e8861079d0e8e1de884919690ac60d7811f0bee032423f4277850612ac10c8037011e0e340d78eeb023e0324756408f806e03bc25582770e32023c02f89911756227c4e883a311f1023e01b827701de086425583df0506023c158863104e6049c0b588f311321c8c3988a751586) (ReplayFast.packedGroup 6 0x8d44608b8883e3002c01b8aeb10c22d9a005c03715d60a0c142831310a207c41ba81fb00160a14189885500be20fc39982ef04de1c643b289c7141227245268bcf03e2214401b81cd064a0f8c07b860d07ca31942ad846313ee0f6c3ce8ae088c732ec209c6ef0fa5002e142831310a207c41ba803715d60a0c00583e1050a0c4c42881f106ea00dc575828303f50f860e689f307c50de60d7820d1a55002e189883f10aa017c24f8499092a0a1442881f104de0bbc39987190eca27245268bcf0506002c1bc83cd07c20c94202c2091a550f8607b860d05c2157456b85a91d690de601b8d0886eb178405042ef84de07c41898855050a00dc5758283078e1364617815d05de0d9c0c580fd13e50bbe2cc80a084df0c4c14288510bc207c401b8aeb050602842c481fb039634ec65941f18626215402f883f0e6621441428037050609bc0e681cb07c60bbc266837507c206cc00780af080a24543b386d70d9607c40758379183a292c4b68545081f18e409c8bab0a0a225a202c26f006e07341f183e1039606cc00784050802065c142837506260bbc26683e50376215402f883f10a20a0c4e988a1081e07c40758baa881f272446689cb015e017c5d2858b081e1834076822f046e118c53f440f842e1884082836f100a033c35e43e18626215402f883f0e66214401b8aeb050607f403283ab0ece0e564e988a115f50e3610b827286eb073401b837507c50bbe13781cd006e0f8c575828309b20bbc0d88e2c85df0a0c01b8aeb09b21254189885500be20fc399838d02720bba1c7c0e51cf50e3613781cd050600dc57583e30626215402f883f0e6621444e987670dae1b540528321080207f2137c31310aa017c41f873310a200dc5758283071a125461784cd071e0e54137812705de274c3b386d507c10bbe450888502d60e1c06b80eb05dd0f8636b83e0872b0a141c78313071a1334617885500be20fc3998851006e2bac141839514b60f860528a2d03e509be1c68c2f006e2bac1418b29080a09ba1d5c6d70daa0292137c26f0bfe17cc402438f871a30bc1bac28306e90d361a685ed04890ac613282b0871b0a0c1c7838d04e90e3e2fc838e872b1b54623438f85062dbc1c6c1270626215402f883f0e662144142803715d60a0c1c6839502d90e3644f89d10ece178436b8f30862700dc5758283062613721bcc05f0e320de2189cc2f062610141c6880686f318340768378871b30bc189840517b10de639987651392274c4e88a4d114226842ae816f02d6195400b85a90c6a3482189ccb706260a141bc8603096a12e401b8aeb05060dee0fe80651c3d0de61428cb706260a0c6178375096a12e401b8aeb03fa01941bb8bb70bae172c4c583790e661b5c5f1876701ca274c73d8dfa86f300943068e1e86ef2b046174375841a06c41c640238046047a1a1c16f1522267c32a86351126264c5f285ea862700dc575828309ba00dc57586bf07a212e43998285078e0c4c30186250c421c6407b876513922f3c632834286cf099c6488a7686870f1c1e8871909721afc3998765139229342ae8dab07a21ccc1e387190eca271c50484950c722b8440c87d30b7616a45f94313806e2bac35f83d109721ccc1428c2f092a0f34141831301422cfc4e38a090e6618e4414431383fa101440342858c920a1201fc0a5007d0ac60d882b0850b215c14183aa84ef00dc5758cda842b186c14240518c2e1c542ad853f11ba291449189a7197d010619a8ab4806f00dc3248041043201420acc6030c2e05620f8c453144907a630d81598b1a198a047ca7b0d41014601b864900a1021629d856480a3049c028803709560a0c13881bb011e07a4332884b1012217442b8731010a05440a48a6f03fa198c2298ce10b2616344e585cf0c2e1c542c5887d0bb626244d34085806e0a0c25581e90cca212c404873110ae217404785ef024e014404284d90862114c36b86630ece27244e989c7149a228447d8ad503e2035c07580ed0b0a01fc18682a306d20cb4067815883e305a403f85850c2e1c542ae85a90bd207ae2dc863f0b01021601b84ab0506014426981fd0cc6021407580ed144a0ec42c28ad1168907a604784ab050617bc0938051006e117430e861b03d603b40f881e909ba0d9c21884530cd208542c883c9077a1b6c03f815902d202bc44d88f71d510856229805103eb1b5c63141e98c3618740938283109620240f487150e6201943ad41f1806e12ac14182710c36014404781eb01da1874301812709b2137c22984571096202432d86d70e2a1cc43b389c913a62934450855d02d2139403f8d5683d700dc30d861d0c06049c02884ab08ba0a0c0a8814914de07ac26c84df08a6115c404865b1556057406b884b0207123438a87350eca27244e38bcf14ea2b54504887d01f21ff431f810283d705dc33481e989a607f2047c4ab050609c42f78051006e0f7c0f484d909ba2804425880910ba023c30d8715037217c4005847f06460e3c0ac83c714f2123407b8d46811f12ac141827103d2137426c803709560a0c138866302ee212c404873103d228040cb85ef00a20f7c0dc800b011e16140ac83b1076a03ac38b807f0e79023e0bb805101da1c543b289c9119a293453a852502b20ec2028c03709560a0c105864903b209cc30f8ca9048e07a4574403b80a2)) (q (ReplayFast.packedGroup 6 0x2b5458e855d16b22c6c2738b55124a18fc4c4404380660094077800b0506180c30586170c22212c68d86650b2204e43a1863100fe05a45978b2d1132228429e8bcf082a36b201dc03b185e216c01b8aeb161a216c141803715d600ec25c8bc9006612d424a802501de002c59481fd1682098c032877d008632a454587430f2e04e45a38ae0808700940778717091a185c0b78b51113100ee42d8276806700dc57582830066010c01d83d110b6138201dc03b02e6010c0058033030a1c5c56483a2807700cc0c2817300f2010c005803b091a1c5c01b8aeb050627244e989c700de2f3c5268a75110a28240508d8503f607341f183e513e6085c0a484dd074609cc42e87330c6217d43078d9d0ffa35342d580830646035406b80ff06c21574523801f035501e6021803715d60a0c1e684d880df00cc0c281730076002c38b848d13922f3c6c28043006e2bac14184dd10ba07a403c806f191d07a636c89d311f6272453a8033030a05cc005803b091a1c5c42e88450c1e35343fe85d50b92224c5448989126e27542c383ed0882102c708878682e7010c01b8aeb05060eec26c415d8ef61572021c033006e2bac0ae8b410076002c0f4860f097200cc0b981cb050600dc5758c2f064a12d40c2871710b6133439981f11a7618e4021818a82bb00ec00581e90c1e12e401984b5030a123438b877d0ffa05745018733181907a6019817304d60a0c01b8aeb096a12e40c2800b0076123438b831310ba1ccc3b28159051905ce01b8aeb050607a426681730c922f0a0b9c4b9006e2bac141817283d300cc25c803715d60a0c65b885d02e718e402181fa82bb00cc1e88c94808712d425c87430076002c3078c2f07ca12540198185091a1c5c03280a1013e010c36c8b231392274c4e38a7511f6282457083ef05a21032021c03b0016183c25c84b50066061438b802507a207c201dc03715d60a0c01d8c2f0362010c5b68a6f01f62f1a021c1cb04c63b3201dc0370506010c01b8aeb05060d2a019c033001600ec137871502ba00dc575828309ba136443083cd078e0eec36b89af13922f3c53a8173091a03dc6c1835118ca1c2c3ea89f70b9624820b9c26f0076002c0ae8283006e2bac26e88611cce010e0e681cb07c62e1c0d88c6c8077057401b8aeb05061364137800b00661c540ae8283079a0f1c1dd8173101229e439989c913a6271c4e588cd179e29d44428a090076185c07b848d1b0a31946c182e106c20a9c0f4858b093e2c6c2e08043148507a653f88a3046900ee106803a82e700dc575815d19b500ce0ae828305be1634686803302e60e4c13782df0b1a34341e686d700160eec39a83c70e2e1d844e988fb006601946808e830142271c50489c914ea0a0c197861b091a360c0f48d610c62173c6ce892680670b7c2c6815d006e2bac141861b05de063401982690cc500ce2c6818d14ee186c0f98649006609c42fe856485bf057401b8aeb05060b7c197834b86960de40f9434b8126101453742df82ba0a0c177837505bd0bbe69d81cb029a09b216fc28305be057417742df8016183c1378283079a0f1c1dd86d70e2e123439a875f1392274c53a88850ff62b2c1a5818d024e29dc00883f308d230fa0aec15d05be16341a5c5e10b110b7e16f83c702ba12d413784b90e66002c6b389c71412272453a8bcf0e2e06041e6849506960d9c07b848d01f21c2c6c1897b15c10d9e61782831dcd0d2e16f83c702ba12d413784b90e66002c6b389c71412274c44289c914ea29344e583cd0dae060461784950b261fac1a5861f1a090d2e38b80f70c2e0d2c58785c10b150b7e0ae8283006e2bac617832507ca12d413784b90e66125400583830316035c77684630e2a185c1b385930daa1d7c4e489c713962934504855b0aba2d5c29e84e712f62cd46d688150c7e2d6c72b82df0d65118e2c685e108910e0e0ae8c2f07ca12d413784b90e66125400580650142027c1d58b3f13a6271c47d8a091a020e0c2c6863915c236743cd8e20870709bc1d5809f00ca12d425c87330016028459f89d311f634044e48a75139605740bd8c2f06ce0e0c1a58cb50cb634121c1c09f096a09bc25c8733092a002c0508b3f13a622140ae83670fd61c541d5806511f634044e48a75149a29bc057817b010e12c401b8aeb0506138c32c865b070614e40ac82d51936371c0798a45134d0d9e25c800b04de218465b415d850600dc5758c2f064a0d9c0ae819286cf0d9c61783e5096a09bc25c8733092a002c1e38d67138e282431c8ae110321e6c3ce85d71cad0d9e141803715d630bc192836703261924266866886cf12d413784b90e66002c14180650142027c1d58b3f1392274c4e58a7511f634040ae84cd078e31cc30f861b0697123438b861706ce0d2a0aec26f0756027c03284b509721ccc00580a1167e274c47d8d01139229d44e58283006e2bac61783251a1a05744d987150696185c2468367971e1e6416a85150d650c960a48a6f06cd09be1378313806e2bac42583d118f10bbe01b8dd0850b027c190803103e509be01b8aeb16cd07c60f88cb6835703dc24688cd14ea1ff43c389d513b6230443a8207035608d20f8c03715d60a0c26c80f70016123401b8aeb185e0f940f8885b0eca27244668bcf149a29d41b0855d0ffa0a8c348877d0b62101c3c3819713aa) (q (ReplayFast.packedGroup 6 0x1fc0b18167113e274444d88f7053a080c100803b0862115c36d880f1d523bfa01dc809053a137201bc0251dfe1c5c58e815c8067180c005813700fe058c0b3889f13a22264466829d095a12cc57580331dfe123411b819714d100ce36c8d2d1645008e129822f037638fa00dc61d10050056404829d1add002e141803715d600ec00584b910121372005c03b003600cc00a8023001600dc5758283009e1ccc037806500fe01cc03481fb014a073405783e310ee29141f2813b0c92085c4e489d3149a29d444282150e2a03b430b855b0aba02ac0938b1b00f2126449240ab8e6609cc24a80798c2e04e429e83891636246c4d3868c80df006c019804f0e66005403c8033009e04e401d801b0066013c399800b0046085438a80ed0eb5013e01d803715d60a0c25a806f00ca013c3a8406f814a054c10b8edc809f002c38b804f0e6e006a027c033004603ac01fcb5f13a500ee0558023006600fc07280d90036002c00a803b00de013c093873501aa0e8c2db86d70bae262c4d788dd13a601a46fd404f850602ac00580330036008c00a803f01b2039401d806f02e60e3402741738c621cd406a406f8156013c0068033004600fc075801505060ec468e833702a6343c4108d5c807702ac0118033007e03ac00a801b001600dc5758283007601bc3a840d58606239c098899f10ee29ec09d40ab8066008c01f80eb0016006c00a84b9096a00ec037c1390c720c0a027c0230016183c00d8015006600dc5758283014a019445386d9009e12e40d984b4809f00cc011803f01d60a0c01b8aeb014a229c2f0801500361b64032800b0c1e0e8c26c81b3076100fe01180330016006c00a803715d60a0c01f89a302de227c4e8806f015e029445386d90bc2357c01d84b9009d02961f081fa80df002c011860f006600fc0b78a91133e19542db8899119a02ac242848b014a01bc0008ae7045d02ae00d800b0046183c0198015007e05bc548899f0caa16dc44f89d11e96226c47b889914ea233411b8233191a16b403785a5131626241eb846f115221c44ed87f917521b146818686814b008c019801b002a00fc0b7889f13a22264466800b0c1e00dc5758283090a122c037822f032e16b40fe8b29114a072c00880ab014a1d9c1a186d70355029600d800b004600cc01f89a3006e2bac141803b0972136439a83b080df006c00580230c1e00cc00a803f02de2a444cf86550b6e227c4e88f4b134600dc5758207118621b446389210bae04ec01d8d451e9100fe01180330016183c00a803715d60a0c032807300d207ec0fe81cd032e0f8c4f980af10d6230c01f816b1132233411b822f090a081a01fc033002a01a4039828300ca00dc57581fb039a0f8c4f980af10ee07f40cb80230016183c00d803f046e233c4688a7b140a3d2c64680d515b619ca01fc033050600dc57580230016123450e403b803600dc57582830e6607e200ac0330036008c0b98283002a345401d8065014a00fc533885d0016183c0d987330baa01bc0b78a91113e267c4e886550eca1d2c381852683671ccc694876717c618d44e980e5114235a201fc03b176e00fc037c0d7002a01bc0c2cebf185d00fe00d8173002a0f044e6873300760194019803f0daa1c043b3406f802a01ba01dcb4d002b00cc00d81730046002c01b8aeb05061c5c24680eb030a07ec0fe81cd032e0f8c4f980af03ce00fc0d9880f027227244e98bcf14ea22841b08d8302d200ec00a88770b9e16920f3c033004603ac005848d0e2e006c3078237119e2a444858a7b02d60df41af41b3850600cc01180eb003600fc324885d0cca19a42ce861a830b00cc01180eb00161c5c00d817300ca06143998ac6830b06140d5c4b90745061601980230036002c03280eb0e2e05cc1d587010ed105ce01b8aeb0506040625a88b481ab21dc79f40838e6a01e609c869480df00dc57582831449013e141803715d6006c51284d907461b643f683b0808716bc3c087fc804700cc00d804300161c5c01b8aeb050601e40328023097230bc25a873303622ca419780ef158d008e141803715d601e40218033009e0cbc0f3820d18b6090c73280c50045013e141803715d601e45948c3b03620f8c0278083001e2254062806e8107020c03c406f8bda341a027cb2904ea09c4574804f047a341a021c043006e2bac141807900de072c041c04f041a2dba037c283006e2bac021806f00f2020c007820904f228f41384083850608341b1406f8202303c57481f7039608ec5b74043806e2bac1418c2f0362010c0378083196e083412285ed1cc5020e141808280370094005803715d60a0c00d83c909c6212c3058eff0066035426c8c2f096a0dec0d9840106d60dc4064811c81ab006c1e48283006e2bac26c8c2f036201bc02184e3010708341a6406f8396098c443404384ce0ac200dc03715d60a0c00d84b5077a136200dc03715d60a0c00d84b91092137200dc043003615b201dc1311e45006e019802501de002c01d803715d60a0c3058083003605bc032806e8107010c01d803715d60a0c5db807880df0094077807900362eaa021c033004a00ec021806f0b96175c5de80ef134a22840b582c91a4101e60fe81fb036207341f1406f8066009400580ef0e2e010c6e28283109604e43a186490cd2164403f81691132225c5e78a4d1502) (ReplayFast.packedGroup 6 0x226446687130e0e21c46a088a90dae1cac355865300d23a0c184830b06aa2ea421a81aa80d3002c00a801d02c601ac304898b0366225c46a8d41129601cc0348e7310ee378c1008e1c836705ac0b780731ce506be44f89d11a9d06ae56b8203045905ce4d288a11901057631d88e6825f087c0b181d3107e086c422408f8e2e023c3038dc3131221dc4c586a100d22e445a4408f8c7a3394794899f148a023a08fc85109b9026e36289ee80ff20fc14785491006201c52a845f0f1e1f9201ec63b0e6a2a1201dcd05176a07da00ec28f001600ec10f801d183612bc2268688803b002c01d821f002a074c00e828f00fe2bac3a8803d19ca172c2d38921132a1374430861901de07b203fc00b002a00ec10f801d051e074c109807f10c2347401e8ce50c06091c06b89bc80ff084c10f86250fbe091c122847f019200ac19a811f007a33942e585a712422a8a01dc00b026e00ec57587e3095a084c23f800b002a074c00e84530dae0a3c03f8247048a035c015809b019205ac44f89d110f6152204dc0d7001600540e9833506ca086c691407f8dae3b0431187690bae172c4e9898b114220e201dc28f001600ec41f807f014a04d404d806b0782035c77484d8814b12dc3a8409b803a0a3c005801503a6026c38a8ec102323414123824b042206bc0e7865e81371b5c3b4809b13a622842e5816b01ae175c0fe81fb131606c40d78839039e375a03fc03b107e005400581d3003a1c5c05286d70ed2175c2e5807f13a5029605284b7141902ae2e5892e814b002c00a81d3003a00ec41f80a500d603bc31180e701b6035c2eb85cb1316237401c828f1c0e084412340a5826a1c5c36b87690bae172c4e985a511423c1c0b5801300d2313204dc0650756294a03fc8a10b4a262c5a4807300d239cc6d48876803b007403f4099908a20ea03fc84508ae00ee147898d051e002c3448c5c803b007422b828f002a002c10f863d007601fc3a880ef026e335a03fc00b043e115c147807e8077002c10f8457051e214403f84dc803b115c147800b0c46007442884dd0076087c60d81b10f1633b201dcc2514a900763118457051e002c00a81d3003a00ec4228d1901360f4c04c409b851e046455b4099896e137201dc00b08ae0a3c10f803b00ff12bc3448c1a8077115c147800b00760f74344403b851e002c10f84570ea21c5c00a81d3003a188c01d8247049606bc0e78bed00f3220439b403b81ae1cdc6ef89d280671c8c4408764803b002c3118457051e01ac06b8d05003a087c1da8f46803b188c6828457051e211462e401580160a7400a845300d6035c0b1801d043e202468b80ef0c522ada00ec00b002a01ac0b180d70f72026400e84af041e18a407788aa803b0a7400a83b51bc9005600e829d002a202473e800b026e00cc01d807903ea16447688d6080f3007403c8aeb0fb21874404880280f3002c14e801d101200cc640889f13a2225c54088d5007604dc00a8e7d09ba125425b8a5507ca01e42c88773105619a203cc6d70e6a2c8c3f583890e221c1416a82d1199e19cc78c8641120d00ee00e8457002a0a74019807903fa34fc0fd88090016075c004803a80f3115c404829d0016026c3e4803b961a06e2019c6e5003b005414e800b043e1ebc00e885710ba04dc39886451a9e27244e989c713962f3c4508ad5141220cc0b6816b038609240398069016e001c4ad86850f9e20b44b787db0fcd00760058015043e1ebc00e80330076002c037c731009f1b4c6404033801600740b18015043e1ebc6ad82e70dae22b200ec015003a16143148e86803b002c00a821f0f5e1cc409b8e51007603bc38d40158016005410f801d0066236c0374033801604dc36c801d0016005410f807f053a2c0c44d889f11ee274401980d7009e0a443148d05183601e438b835710ae31ac18640798e621d8a027c03300162c0c00a821f053a03bc01d83d91a3900ee38a871910ae3942019c6d90066005200ec00b002a087c03f8163003a215c2b38e51077a05bc36c88971136227c46a8ad511ee27441c8803b009e19140e182490a1e144c1cb896d1162151400182011e6a1aba027c6d902c601fc01b403b826e002a01bc719117900760058163002a007436c80338e62357a00ec00b02c6005410f802511b6185c728848d034a04dc32282030936232a00ac07f053a002c02780af0dca058c0198015004a3bfc30b848d02de1c5c44c8897119a2f3c5268481046e2c742ae8037003a16cc45281c5114604bc28b82ac802b01fc00586e502c605bc44f89d11136259444c8bcf119a00cc40480151ca2123438b836106be3954153803a806700cc372404f809e1b92037c3bd1a3d013e0058137101201fc0b181671132226c44f88cd179e25944e880151ca212dc0198717091a0d841af82a705520c8c01d874d077a0ea437f81568077123438b86d91d761d8c3968929130e254447e803b09022424199403b8c2e18546d684fd0a5d00ce00a829d1a460ef440486470cd219942ce8626804720245824015802a0a7476940158c3a180c005813700fe058c0b3889f13a2226452688cd053a00cc011849d002a009477f8717091a15742738748802b203c00a4023801604dc03f816302ce227c4e8889711aa22645268bcf119a0a7401d8259045e008c3208457101e00da01dc00b026e)))) (q (q (ReplayFast.packedGroup 6 0x1e643ce8bcf110a2b54504838707122c642c0857f103201145c6805100ba06a458e84890aa221f2028c2cf064e00c400580150246114c1e6809f062e0b946d982a311d6253c4958bc509ea275a01dc031001600540918299077600ec03f8ce301ae03e40288453013e064c0a787b3005a00ac3d040f9802a0a641dd8ce31366053c5c340518e621c5c36b875f13922f3c58e89c7141229d45268645091a185c6c180f906c215746be8159054e13ec4ab8f04807700541dd80310e2e1cc400586450246071401d8aeb08ba01444308b811a3d014639887170dae1d7c4e38a09139219142c9858d0b9e176c0d78b3502b212842448926807700c40058015024607141dd8299039e218432c85930cb6163402884d9183606c401d41598e621b5c3af89c71412272453a864502b2206c0d18b350f3a075a0acc7310dae1d7c4e48a750c8a126c25081590b46075e3088b8e82b31cc436b875f139620cc4e38a09139229d40ac81d710261fdc3cd8b8a83af1fa440587bf0876173c72b41598e621b5c3af89c914ea173c5c740518e621c5c36b875f139206bc4e38a0915aa29d45268bcf0c8a12340ac80f706a2360c2ae87d11afa2d5427584a1028601420e7c73100621c5c00580150246071436b875f138e28244e48a750776191414c8d1f09c212345c084951b06164c2c681af1669071600a82991436005404f80310e2e1cc4005812310c2164c2c687b90daa03dc30b848d0ebe27244e38a4d14ea173c5158b0f171e14443cc82e3126506be274871c83531c5436b87330ec2274c44289c9070e0e2458d807305a6333c72984f50e39024e00a8299078e04440ca40698dae1cc438b87611392274c4e38ad5141201a203fc01505320eec6734069910a191425181470fd638cc6ce81a31032334c1c38b1b0f322e34193805d0b062e74434882d09ee1c7202ec3271c562f144b7896907b62484244843b03520fe2018c00b002a048c0348093006201741e383d1028e191436b87330946170c3b38ee113a6271c16a888514120e1c0398b190346206419386d70fa627dc435898712421e1427b892c80bb00c4049807f00d2002c00a81230532017427188db10ae1ccc36b863d0ece274c60988df0142051c267405d80fe005477c403180fe005414c83cd09b207140d78015013e0f34049807f00d2002c09182990062193c02e81f3039e13142118e34839f189456c847508ee091c300810f08fa153202ec03100fe00540058a9f079a07140d7809f012601a421284c506420f7c2398739059a38d433a8bb28063002c0e281af002a027c1e6807f05320a142128321006237ac02e8e34838b00541e6807f10ae31e20d7c015010d024e00a8093013e0eec03f82991176002a049c00b00d2005476f885711b60eec03f812305321b5c26c8495183612bc1f28093014206ac779818b01ae2e0c398863d0c1a19544b9899b133e26644668a7b14121d7c57088190e221e643ce867315ae080c23282328127005476f8857010f304c005407f802a2bac229844500fe024c5378087035e0eec25487b30682342c1d241af802a01fc53780af0016048c22980a10db60194575845d086201a40e78733167e274c47d8ea9061a0a8c5b9407f95d6114c03480150532002c03f83c7035e236c0e983cb1dbe137c1bf810908ee33da0d7c07f15d6117422980690016005409186d7035e215c72886450e62128c0a38acd13a6271c4428ad514120e1c2bf88190de2030420983310367240c4fe41af801601a431e81b308a6005409186d700fe2bac2268731035e128c0a385c3159a34a477089d30c12172c16888df1b1106be1e384a9066a0dac1b6825f005a1ecc6a441ab8b12339a03fc1b308a601a4005801502460a640e281cf0dae075c0d7863d037201fc3048c130b9616240d58ce683af114c0e7800b002a048c36b806915d611742188857145e3b7c398814708b2128c4e989c711f6221456a83871d860c9c2958ea8839f002c00a81cd91b6074c0e5c3d10851071600581c503a618720e2c60308a601a4005801502461b5c30e81b98c7a3b2a0d9c62515d6117422980690016005409182990fbe084c1238ebd01ae043c40188db10ae132436b87190c7a11fc3b483231392271c5e78a0906ba0d7c1528493127e24f41ed89f109421e7440b8b37103501a603480150532348c4bb81af802a0f440058123079a1b5c1dd83c71826175c2e581ab0c1a1c6401e41ab8c76051c39a8767025f274c4e3888515aa2484449857f0b0225a44ad8ba7178a2b4c28f407f8c1a1c6453e406980d217b4005801500fe048a034c7d7002a0a6469183bb07a20f3441f80690036002c00a8123028e33e2034c0150532002c091883f14e22c8435a87b1088a137200ec74f0d1d0056034800b002a00740b98caa815704ec1c482d115ad01ce1948729070d01a600a801d0c1e01a442884570c060aca035cec9043e1f7c1d88c1b177101a600a85cb002a007430780690016074c0b1806b0c12180c4c581b300e60ec40d784b7107e355426d4073802a002c00e860f043e04bc3eb8c9280d3002c00a81d3003a058c03586d70c1201cc3b480ab00d101ce4e988a1036635aa034c00b002a074c00e816300d61b5c30485cb131606cc44f89d10ece002c00a801d02c601ac0e986090b96262c0d9889b11ee) (ReplayFast.packedGroup 6 0x12dc0494087808e001400a83bb1a3e202425b803100761c5c00581230c76021c028860b01261b5c3b489c9138e29d456a85cb0bae24844fb809f0e4e14f42bf4087810e014600a8005008e0eec68f80511011021e0058015024600c43c0877f000a011c1dd8d1f101203e425b803b0e2e182c2cc80930dae1da44e48a4d0b962a2404389510ab6155407a84fa812700541dd82991bc9021e00a8005008e0eec68f880901f2166405080310016048c3c0877f0c7600ec38b8b270d821cb43af89d3138e23ec56a85810a3a1ac43de83a70f720a9c1834047806200ec38b80050016005409180470e6a051c3b289c9138e29d456a80930b12164c305863b0bae16042bf85cb15ca24844fb809f0efe2c9c0ac87bb010d056624e84971715027e38b87f50ffa120c3ea4093807600c438b800b002a048c39a8765138e2b544e48a75028e001414c80a5013e127424b8b8b012618c431d88090bb619942d2860315ae12243fe40938016005460980470016051c39a803b00621c5c00a81230eca271c56a85810a2215fc05289c9000a20242c68093035e176c59340a58c822c5204fc03b008e00c438b800b002a048c39a876513a622144e48147000a304c2ed88090b1a262c04981af17dd024e00a8299079a2c4a043c72f0d623b82023c005008e00ec0188717001600540918735028e18ec3b289c715aa16042868b9a80bb1bbc57740478c3e358201dc015078e017401d810d1366027c6bb403b802a002c00283c7139a18ec01888e7133e29ec023803b00ba1cd401880a51996024a02ec005002a0f1c4e6800b00ba304c2c4405d8076017405289af0e6a021a052c015078e0014005812305321b5c2298321057a295426c4087801600ec00a8087028e00141e389cd0c76017401881230532274c4e389d1110a2b544d08ae50b0215fc2e585d702ba1694449810d1206256c0c5809f02be00e402b851f03f61ac4575845d02b20e1204fc015021a0f1c60b4087800a00541e38599139901760028015078e273400580479826028201dc005002a0f1c4e68299008e028453780fd19c6166401d4047810e001400a83c7139a00c40058299008e33040868111029e1c540c9805d0ebe29cc0ae4047802a0f1c14c8195008e062a043c00b002a048c14c86d707561bb2023c03b008e01740188715000a00541e389cd0016048c14c81750c76239c376899f0dae29ec3af4047800a011a02ec005008e005400283c7139a00ec2cc80a1001618ec018860b0e2a0a6402e88e7024e15dc4cd818b149a142202ec00b000a00541e389cd0062239c4ce8833133629d4391803b0c161c5425b812305321664396872701421bb436b805d0efe1fd43e684d908622bac3df833508fe1e5c2fc883680bb002c0028015078e273401888e7134a237c4cd8a75149a182c38a812310e227e44a4805d04061f543fd87f504461e042ad85cb164d017600280310016005409182591c3a129424287fd0ff61e0c3bf88711246080c234825880a3002c14c8c130355011e00a83c70532029465687388077005414c83c70356001404389cc800b00c4005801502460a6401d83c7000a347443080470b1a002c00a812300620a6401d80051a3a21841e380470b261b5432d87310c8a1c543af89c9138e272c5268ad512ca017402880d71982043401c86171dad014600a83c70016048c14c818b024e1ecc2c0857f0022144c287805080bb2934005864500620054091806514de05ec05788890c2e01740a1809f0a5e173c52c409f8286185c52685710a1e29642aa405d8b0215fc289850f161e03cc028c5db074d011e671829b01fa29ba002c03b0e62002c3228031002a048c2518147008a027c0028819141e25fc53d85810a1a011c02887150ebe1b542c98e4c80a300542c68092808f00c40058015024600ec0228453078e0a6443084e2800b002c0a384a30e6219140028a13141e237c4bf857f008e02fc12c40478016005409180310e6200145078a7b00ba19140a3897f0afe160450988850f9e1f44251803b078e011c0ac838b059e1ac415a8a4b0ebe25b40e2404791fa24044c3896d0d46332c2a2400580621f3c3e8800b002a048c01d8045028e128c39886451c66068c3cc879d00a2260c56a88df110a271c02e88710ce622bc43c8903000a071c172825d071602f4198400580621f3c005801502461cc43228e330f32014456a89c700ba19cc4818871118a26644c1888511be1f4401d8045013e051c25183c7053200e40028cc1066206541c582cf008e0ad412e875f040a1c54473858c80a3002c00a81230e6219140188e330f3a1e6425181a30f9e1f4401d8045028e16042bf81b11166012c48c8a811106271c028805d10d2071c52586d504ba25b43af80bf038b1c542a241b18062002c00a81230f9e1cc43228e3317321e6425181a30076011404f8453078e258c33985a50e1e1b2c02e89c913a6237c028851f09da1a4c1518320809721e448181590716012c172415981820cc202ec70f0d961d7a028c00b028e128c322804904b501160a384a30e62191436b85c31dc226bc16a82d113a6271c4428ad514120e1c2c0857f1b3a068c40c86ef01820cc447e895d07b621ac4c3851f055613bc4eb403b8e62002c3228031002a048c38b803b0946051c3b28c3d19a627244e989c70f36)) (q (ReplayFast.packedGroup 6 0x211469380cf095a1f6426d85ed19b1033e693883f177229542f88a8e816b001442284dd143e113c105824315ea00240db40a19222178c2ec89c715aa274c44289c9149a01b403b83a711ba04fc2bf857d0ca6147c33682d509f60e1405a8556812f1d943b38c090e221b1443840858e32262c4c48911010a14f44828586810b156c2aa80f5186d00f6311803c808f162404b8501031a14cc0938e9a807b162408789c715aa0a4c01e818d024e29dc2bf8501010900f6149810f1c5227d200ac293000a051c00a81d30c761cd401585e5007a043c2f18589006234641e385cd0bb201144cf86550c06011c0978764808f0a4c68c83c7021e001438b89b9184a06dc59e404592fe29ec2bf87650a7628642b440318b9a051c31d8735094600c41c3809f0fd60e242f185e5008a1b3c3b385d9008d027e37386f30eca15fc034c93b13a1011616a84a30e6a051c495886913ba3b0c20c897f174100f6002801503a618ec39a802b0bca051c01e84a300620e241c382d500d21b3c31d85d90b9a2c9c2bf8045130501a625187670bb21734023c9d3008b2acc091403d802a074c1498d19078e1c6401e86030c1602642238d4280771e24618402b85260f3401580a3007600540e98735000a18ec2f284c108aa214461a403b821e16240ca40318c76246448b893b1106283c2bf8259103211bc634402b802a178c0024015802a236c0e54015802a0a4c00280a1008a0f1c0c38047006200ac3148771013e00ea023c015008a061c1e380a1008e1cd403281470526001403489d311f622140af86d70c3e06aa022c0a1002a0a4c002804513ea164c04b8f1501f6033412181b707be0f741fe84d918f2131440440a1802a028c1e680a0808f005406780a3008e0282067c047002a0a4c02289f50b263c5407d80cd019e18a412340cf8526011c00a804513ea03ec2c98f15019e0db4057873500ca051c00280871392274c5e788fb110a05d40d081b11a31011600a829302f216340bd80450db2001438c815c82f3005400280ad18ea0a4c0c8810d0056043a023c735002a0a4c1e683c7030e05e4023898313a601a4018802b0c521dc42b48645166501a600a8187078e0f3414980870c5206a40d5806910ae2102043c7351bcd011e00a8187078e0f3439a8065028e0a4c002890f11f622140ba808713ea02bc0d781a1008e06c621f86d71d51068638c81470e6a05d400284a316361fac0398389070e38ac16a86730d9e0684591891d1ca610744e4893d01ea13d42498a4d0d261fcc2ae41af82ea001431481a909462c6c039838905aa19cc3678d7f087e06ae42e866a8353202473e408780623a14015c6d9000a1c642f38b230056011a00ac147000a00542cb858d0b261cd404383cd078e020436c87191646274c4e388fb110a2b5405286e102bf05d40ac815f08662b5a0bac4971491057e186830b05520a9c1688c3f092e2b5a0acc43919fd021e00a85970b2616341498005010e1c640ac86d902bb2c8c01585e71a3105662c980a1800a179c0494087802a165c39a85930b1a051c149810d031635ec0438d650c8a128c04986d50142215c32d8715048e1d7c0ff89d30247237c12c40a1800a325c26f8a35089611d4674409388aa217463c4087821a0a4c022c04510ba34641bf836c808b04341498045192e137c30f8cfa808b165c42b8045101100561498015078e04340ca401585260054043809301ae043c0508147000a1b5c38c8b2313922f3c09188571012319c58e84a30351048e30f8cee81f30aa466740a191b60f4455d4093800a021c2f38092813f1b5c0158acc806300140188808812700541498087032a0f4436b8735028e0014049885710121c5c0348645094629e44e989c7187a170c47d888515aa1e6458c83870b0206a4193882d00ee3a0a049c61f1d49021e42e829318e100ee01d80478c3e344a01dc00500631164015c4a30db2020439a814713a6237c47d888516322c6c1c383271afe10e449288c703c213ca00ac293079a064c0ca8b8700b22fec14983cd032a2e1c01c810f021a359425187430c8a051c00584370e321d9461e89d3138e1e6c3cc879d110a2b541c48cd11d85002e2f38005801600540e68031001600540918299000a00ec38b8047091a00ac39a807f1012021c30b80f717d627244e58bcf149a29d46c2836118ca1c2c2ae8d8306a226b43fe801f0f061f544fb88e312a621ac4c38d5907b60ae427d82d30d861e7c35940878b1a329a03fc63b170100ae00a83bb008e00c401d8717000a002c0918299005601fc3b486d50356164c028899b02b901fe4e489d1134201440ae858c80a329d45268bcf091a1c5c30b80f700a100ae018803b008e123438b800500160054091807f0c2e03dc01586d50ed227245e78a4d14ea01461af855b1b560d44060846d0faa06cc199402b802a0a641dd8ce300fe011c01d80050062002c09180a10326053c3d98011005a00ac02884530f41014607b8617091a1c5c36b876913922f3c5268a751caa0d7c2ae8dab06a2360c2368cf2808f001400a80470776347c40480f9010e166402840878062002c00a812301261b5c01d8717008e1da44e988fb13922934043813d028600141dd8d1f1012049c25b8299014206ac0c5860b0bae035c77c85cb0b4a15742188877002e2192049c005008e) (q (ReplayFast.packedGroup 6 0x4c424c849f0246274400c89a10872249456b874b1cd504c6061873300f617642e6818f07aa10e400c81238eca026c09140198bb217344e988a1117e05bc0b681310b4a262c4598e7b039200620c7c18f018505c601080c3019a178c2ec85cd0bca125425c8c2f07ca2f7c0c7817083431d947a5809b0e06292a0c7c07b031d006600c81e4831f1ccc31c813902da225c44f8a81141227446ce80aa82e330bc5ef84b9078e06c422440cd8bca3d2406185e303421cc431c80fb076200842ec85cd035e06c42c48111019a33944cf897f008e05c40c78bff13e905c62c487b302e2295a023c5890322011c3d940cd82221624301860f052606541238191019a27d20d8c7310c72182c38a81251336267c4cc8a7514f628243af86c50d9e2d6c3fa88130efa0f0a0d7c3b1096a0a1c26c41a18bca3d2407d8021018617642e6807b0341017631e860b19ca3ca42608adf134a267c395872500b9068631c8731034204a40afc60f02be1b1469441a1826e01e40b68123113e274404d417382e6239a0afc12303dd04a625a827d0ea1048e387870315dd04163818eb281f70ec44288f2680bb04a44508a7b05923d2c4394021804201742f180c301f6087419b83c1020a0c6415e8c1b074a2cac1b6410586222d4a07dc07507820c7c75582ed05d6167c7484075878203ec051831f05da0bac33d8cc1182100862f285e300ba061c1e081a10042028c530831e8043068402e802105820af42f285e3030e030c39886390782057c2608075063e1aec21581230cf60f8c030833d0a6e14d42af836c80eb01d4032821d1c3e0414301860f04fa38a20d0c05d00420b0415e85e5180d00862f285e300ba061c1e089c106320194051821d012200840918e1f15161f1c30188510c1e09f41048c22830f0f0442289ab151612dc52a87a9057a1d620bdc9b706d9057e02e83c10bca214426d815f00ea306a02ec5e3030e087405785e500ba05ec0d080c300ca17642e681af034f1c5c0d38736835f21143da41a793a622840b7816d01ce2dd20c3c5e500ba05ec1da818683430ed4051818786420c7c1768ab1030e063620186970f29061e3e38b410eaa21120bdc05d0e2e030c39a876513a226844e988a102f6178c2ec85cd0bca262c0c38287079a112409284b9108a13820c3c18701b6039c73d88dd00ce05b20c3c16f02d601c473d417b82f60172009c5d90b9a004a0bdc0c30e2e17642e6873500fe1d94015801393a6262c4508c411692004c06d8be080bb179406185d90b9a21444a08a8b18060f3402e80d112aa0a8439f405d9282300c1e6885115161e5c5ef8e09185e1db4075805d02f32f7c617885108e22a2c3d483a10cf6086437b868e80bb2eac44f89d1112e282456a8735027218e4207876710261d942c087130d460172061c5e5004a074c42d80c3168206843be8d2502f605e41658187180625020c3c60d0e2e123451d812482f7216c3ba872315161e5c0e980251e22057c092899914123c2457041798bc6179442d859500f6030c0d0802503a63494076816f11322f3c526818d02bf2f7c61784da8187030c2f284550bc6216c2ca81d3004a057c09289a5114205e464c80ef199105e601285e30bca216c2ca80c302be04944d288a108aa01ec076816e82bf057c33e80250186182c2f185e510b6165422a807b086217642e6817b01da061c3ba87230e9a04e45d58899112e226c5e78a4d15022b5447b818d02f21c240d382d505a62c9c434857c834f0c14718838482f315742ad8179164e007c7384187804a178c2f2885b0b2a03b40af867d0186182c22a85d90b9a0f245d78717091a22644c78a4d02f105ee0af867d004a030c30585e5143e11740e985e310b6165422a807b086217642e6827d193234640778cc90e2e0ef444c889b179e293447b8b1d1b5615740bc8ccf003e0c120afc0250186182c2f28a1f08ba074c2278c2f0bc6216c2ca845500f610c42ec85cd145204e40b68899112e226c5488bcf149a2a0445c88f7133e049457983c901de1c5c58e818d0aba30ac0af85a50d4a1d042088388824b18e45bf40c38bca030c42d8bdc8187179450f845d0bc6216c2ca845500f6074c01285d90b9a28a409c816d1132225c4668a81018629943ba8af304fa1c8c30680ed081e2c6c29f8a9d0249030e2f28a1f030e05ec061873f152505ee2f185e510b6165401283c901de061c22a807b027205b444d88f7112e2b5444c8a4d143e117421881d30bb2173431c8ae501f205ec3018cdc8343178c2f2885b0b2a00941e480ef079e332444b8a81113223341de81d30b9a06843a181af17be30bc3b6860d02722e8c2078b1b0a7e04940d3848714fd06be012807b0c16387a0d0c5e50bc6216c2ca8025079203bc1e78cc9113229345e781d30972030c347876d031b18342f185d90b9a1c5c246898f06c20aa40bc41878792009430685e510a2178c2ca80ed175e22645268dab113623dc44b8ad5079e01ec1de813903a62f7c61785d90b9a10c450f845d01f205ec061868e82f718e43a185810afe1a8c615871f164d05e6602855c81f3056418680f90615057e0028c59113623dc0ac8899149a2f3c077827d0e2e182c6d58e0d09be0ef46338e6d0b0d057600284510f5d04fe36b8768825f03d40718a44824710ac35d82fa81f7028c1608320819f) (ReplayFast.packedGroup 6 0x29941dd83c70e6a011c3ec82608093004c2f28019143e1174061860f091a1c5c3b289c91c1a29d44fd8f50808f0d1423c800d068e1bec590882f0c621f043ff803b959e239a018c2870bca00640098455018617642e686390e62057c428805f14ca0f1c0198031068a116a006c00d02922bd2019c60d150d00c62f280c30032287c009844f185e18e439884550b9a17640af82191d59004e2f28019143e111c061801309aa211442884c900660124018820b0bda28e2018c5e30186179400c8455143e004c26a884509a6214401980490c061cc431c803119ca00ec4cf897f14f62fac02340498e6218e4629803b8982043a019c01900261794428884509aa287c2278033041631542f28019143e004c42288510066082c22a807b09aa180c01d824301ae35ca01dc6030bca006422a807b0992211426a8447089e06dc0048bbf15e9004e2f28019088e287c22784550862004c13e8c2f041600ec03d80490c0601741218197036e002457a812702da226c54888b9133e07940dd8de903b1017602486030bca006422a803b00f6113c0098c2f04fa287c10580c301ae05bc548899f0c4a195431881d904e6015c607807f022901262f28019089e004c13e8a1f0416315201dc5e50032113c009827d143e082c62a80c30bca322c2f187350032113c0098c2f04fa137c1e38455086217642e6860314321d944e489d3149a23ec311808501861cd42f2801908aa17642e687651126262c4ad80a08027179400980151915004e009863d0bca006422a807b006600ec024860318c218b2024c421143d00ee00980330bca006422780c301a6306c22a807b143e10c419a83b1029a02ec301836d06d6297408987468067179400c80c301a6115403d8a1f00ba00cc19a83b1184100ce2f2801908aa01ec06185cd0e2e00cc0b7889f13a23834350403381b6039c04740138bca006450f8455018600cc68c803b00260ec41dd807f18ad004e2f2801908aa030c0098131078d00ee2f28019089e295450f84550862030c2f185d90b9a1f640b8803b0e461d3c31d8015028e01ec2288897113623545408ad511ee16040b9847f03fe09540248b93167500ce2f28019089e29542238a1f08aa178c2ec85cd052601ec01987d902e21c8c09b816d0076225c3a78a8115aa18ec2c0817308fe08e46a1417386460e1416a82d3167505c650f87d9007a1f0461840338bca006422a829300f6030c268844f14aa287c21881310066030c2f2801902e21152019c33516f600cc0a6c335164a0ea437f82cf024e303c0b683691b96226a098c451113e2744098412b89721db2091c63d02e500de07780368177214431c867900be322c03d858e807b214460f8c268043051c4e989c711be23ec56a80210afd00a62bc858101761512010c907004209541008aa0804307840ef80f8803b1ccc02f40198042030c2f185e50032007401e885117be05e45458c2f0eda3ac41438c33160e1eb41f1842d04da29dc0a68177005100f601080c30032179438b803d091a183c0f7884516821df43fe8a0314f604aa01ec0c300321c5c00e80210bc6179409186390e621d944e889a102fa049401e417d8e2e1cc43b289d1113e17642e6807b0ac2069a091c27d0245025e42284dc80ff182c38b807b01de316445e8899113e1b143678a4d13a2156c3b280558dd63aca00ec0970bca211402a84b7003a0084061801900fe05c638b807b026e05b444f89d1025738347578765019b1cb43938a4a812f030c00e80190e2e015401085e30bb217342f2863d036207bc398876513a6271c4e888a115aa26846728dc302fe0eec0878293008d007602a80190bca21445ef8e09183611c400e807f8776136a014c523005100762f2801d018621440108eb11d6d007660d801c80ab006401080c30bca004c4288bdf00aa03441e98cbc80ab179401080190026214454587970186178c2ec85cd00aa1ccc31e84a3188a38cc3898a13110a051c5f7898a80ab21445458e0917be255452a87a909b619ec0c4818302fa015429b850b1461004e06187170026005439a807e8027004c09840198042030c2ec85cd0bca033400c8097108a2144399812b01a618f40af82928257030c14380d504f9025e00c8021018603342ec85cd0bca04ac03d817101a209f406a8e0908e2324c70f403f9316025c076803e82e300842f285cd0bb2030c066801902562d0454587ab0f5205c40c786770f1a0f8c32687e306e62b0a0c7c0190186008406685e5151617342ec812b02e205e425c87a9168219ec36f807b0f2a100c32687e11c1a1c8459086fb06de035c5f186c5083505e6704817882e3179422882a1113e274439f81319e9638346a287650ece1c0c321412b96820f1c14382930e6a04ac4d58a550f96100c03f871502220dc2095c7350c762a2c3cb84a315c2057c5088e09134211c46498ce48033008406180cd0bb217342f2801902561ccc31e80d1078e00540af885109c504ae00c8021018603342f2884512aa2a2c5a084e30f520f1c228813509ba225c44f849514aa2a044e8878d1e9619ec70686df1a8a388c5254123908a3b9206ac7330bb2173403d80d50e96262c0d089d3114205bc1c7816c81ab1ccc18188e70256269406a88a101ca05ba00cc021018603342ec85cd0bca05c426c811f09ba0f1c422807b0e66))))) (q (q (q (ReplayFast.packedGroup 6 0x142f3817f022e001442e81890b1a0a7c64581731d2a1234322802501021b6438b87690ba2271c56a89d311f6272453a87310bba19ac4c5860312d6353435c8028831305fc0c48717004a1b643b489d311421eda0c4c00502fe045c0b9829702c600945d6889f13a2020436c85d10bba0a5c0b18025117a3d2c3818c8715dd05fe00285e7022e0a2c0b9871710ba12d4002808102fd060e06d812d02d105fe0128a6b13a6228406586d9117a05b407581270c921a9a0bec2d1189505ee25a80050ea2287c223820b16622c5a0bcc119188505ce42e8c7c817b1c5c4668bcf046602f41af417188660b5c18541658e4a1cac438405380a60be209dc85114c502ae3888719057501b6169806d0615025e03d816302c9021630e8ec680271cd4009403f800a10c421f809680272cfc3b387650dae1c54009803f1e961d943818a4b12da1c543b386d7167e001403d811710ba16145e580d102c604d47838899112e233453a88d515020214301822b0cc207043188b2f04aa02fc2a240859e9600fc3b2870310e21d9c36b813b02be02142458ad7093a02aa042c15f13b227e479282370b461f54042415f890a080c1194013800a004c0a6c85d0c521e4a0a4c85d179504ee7a5803f0ce61ca409d41438c8215fa05ec46b017a29fa098c0c30009044e3228b1e820b0fa41f383e50862001421e8439020a0064617885d05162c0468a89c5076a0f3438b80ef06c22f3c4e48ac910ba0a2c62e4105800a10e421e83e707d60f942188105022e21740898c1b076a138463f829f01da08dc46788d112ea2814098871507d904c61da8c7f01da21740028281086e2a943918b5908cd044e002843d022e10e40898123879a024a08bc0190009044e21883e507ce0fa4002843d087204141f58019043e211409a811301da08dc66a88ce82270a5c68b871701de0d84641816a820b182c30b885d052e286c082821f18b9041642e82970056286a078c28b14c9037e07a824081ab0f4464e40cf8e62379a05dc75d077e3c52059c0e90691028639388e8811f01740b7816b00e204b4522408583361a1a03fc6730e5a04ea030c2bf03a901760338ae280ab1cb439388708093226444f8a7513a21fd43fd876907e22aba01fc6c50e5e1d9a01dc7111d4500c607a8cfc803300c42f2801908aa008403d813902da179400c84550186008401d889f13a23d2c218807b0062226c47b8b930e6a04143b240318bca0064227804914aa21140098031003a11540108a1f0bc60ec419a8c7d054200fc0aa817a807f0cd41d883b7008200fc6a94049807600c400e85e50032115401080130186178c06a8123143e115419a83b106da0dac4db811702aa1d1c1db803f89fe01840298534807b0db417e836a807717944288019143e00743ef845a806300742f2801908aa008403d8013143e113c0618eb11346211452a87d91cf22a343e08a9314e21d3c1e984df0542193200ec5e500321154010807b0186004c2ec85cd00620072019ca4b124a0ca41688384803b214422a80ed02de227c4e88a91133e226c47b860d143e113c218801d007629543ec803319b2209431887c30e9e2e4c09c8b2f164e1b3c3888762807703b40b78a91133e1834672803f00bd0076391803319ca0072019c851143e1f6472e803c8063179400c84550186008403d801301da05bc44f89d11132293430687151e961da42ad87650d8a0152010c0130bca006422a80c30bc617642e680310c76008430788e71336267c5268a7b007600cc38a87651e961cb43938b271252156c2aa895101e613ea01dc013006218ec061802111ce267c53d899b14ea233430785e50bb217342468717007607bc6b687fb161218140cd82308067287c1e380488043179400c8a1f0bc600841e3803300931624088836d067a0cec4fa85208067004c3068021078e179401880c30066033c023c73111b100ce009860d00420f1c2f28019006218ec22a80c30e0a1c4406787311a52383432140218bca00644288a1f089e00cc52a87d90d1e368401085e50032113c018803314aa287c347872308aa18ec009845d028e07742438e0d124a06fc168849d1ddd008602385e50032113c018803314aa1a3c3918455018618ec00985d90b9a39e4546874f0efa051c0108329009225f44c18ad5179e22144e3838505a60b4402e82ff0ec501761ad8aa706b9012619486710062051c2f2801908aa18ec0098a1f08ba10c42f185d90b9a1604706889313ca256c3d1851f12720b4c492838503360a94243887f122500865e980210ec5011e2f2801910a200cc50f87d901861c6422d40338bca00640618851006218ec0098a1f0bc61cc40198589008e1c4c383805d0c0601244018d3b01fe1f74045852080bb030c2f2801908aa00c42ec85cd177606e2024c5e50032214450f85e30c06200c42f8e0d0fba1a72023c0c30e62179400c8455006218ec0098a1f08ba17642e687651392274c4e389d1179e237c50489a119ca3504706898b008e037c078822510de23740a18254808f27ec1708ad71e0a06fc40c82570fa6089c378835e80630a1c00985e50032287c22e80c30bb21734018884514ca0eec1e38735008e183c246871700921d9433789c91c1a16944668a7513b621b40598c510ff9011e2f280c30032111c50f8013089e30bc1438031108a) (ReplayFast.packedGroup 6 0x306c51a8750801309cc0048a3e831f045c3248029022e161413f86290cc5063613f8246830f087c323414d95da15fa034c735027201a201ec03d0052045c162413b80e2019c4b74083878224c2034c9af00d215f201ec13b0c360014041803d0c8a051c251813b0c0600943998029029a339209dc0290276162408b829f035505364d2899f1332237c4bf8a0904b618dc7618e33037e06f43568960827700f410f8082807b045c30d8117005200f42c2864713c1029e22a8186807b045c014814d0106069c0b180050b0a00940c6862713c218c401e81a100f604dc3988b2d0a1a04ec69e80a70a6d04ee00281a7031a00f40d0807b0106045c014814d004a161431389e102c618c40c7403d822e189c42e83b1007a2b0460d813a834f00a408b8585053e186c0d5418d804a045c014814d0106063438b806e8343045c42e8455076a2a2c5308a0a831b045c30d8005031a01ec01281170052053404181630b0a278431881a1136e00e409b873115722cbc4f58b2d00de225c36286cf0e062354525886912da07042a280030d5d068601481170b0a2784318814d0106058c012818f826e1cc45e08b2e831b0ec408b885d08aa3aac5a0818d063101160128a911c7601120c4c8fd066501d622a807482ff1224241892482931f4419941239b320652041c1170105022601485851ba5020e014814880ff01c4073816e80973abc050807e805300142f381170112020c014804b043e048a025c04b1d91022601483b502fe045c044417f8052012c0028083004a01f408b862710ae052c0b1817f0daa22b40c4417f810604dc01481170096215c0a58005004a058c5d6889714122b5446a8627076a063c39886450492144409d8005092a306c12d825907ca1e2c101880112ce1f3440e414f916e08b20a5c297143502262c6829f029634ec0448113829e064a025c0050bce00a402583cd022e024a025c04b0e2e0014041802500fa044c09a8f071132225c44f88cd179e2b544e88b230e6a1b3436180a502fe058c2468d870fe105fe02580250106001403e81131e0e225c09a871702fe1cd444f89d11646045c56a82970c5214a469a858082ff1b54529411382260094025800500fa020c38b8029076a12dc08b8d6502c612340b78899179e0d7c1b083230546001403e816f113e274445e876513861c8c054824d0751044e01280830096001403e871700f1012e0bf81110096045c114404b82fe00940d0808300520444002804b0bce1cd401581470782115404989310c76239c24a8a55134a0af4442836906460c64167838a809705fc01281a1010600a40058645094600140158735028e0f0404988e7134a267c4cc88df110a25fc504825b120e18dc0898ec31032206c0df85110f9e1e9402589e6834305fc08880290dc505fe01480250106001403e817f1e0e227c4e8880f112e2a0409a80d1078224c424a8a551ea60af477b418999861ed20bfc0290782045c0bf8083004a00140148189096e179c4984189826e001403e816302ce225c5048ad511aa1cc476185110bce191409b800510ba298c24a8c1b172e096440d83e50406259a0bfc00500fa020c01483c1004a04dc08b8c7f1aca1b5439889ea82f3043c2c68295029505d62ee8988816f19b46d94083800a00a404183cd003202da0b6cebf185e28920aac7a50fa2205205bc58d0512285455f80891a75020e0128083016e1b544d78005010601f41ca415385161d9c3b4873302a502de0128083000a01f408b828b0052115442e8d1502721cd40b6889f13a21d9438b8627016d020e0028029022e02e401286d500be020c145815513a622845d680eb023d05561458acd0ed2054e40487171a2902e61da84b508aa21745804061875e0ba40308370810700a4012800504fa01f408b815300be215c05c8d150e6604e404186d50ece274c4508169041a288a041c1170c52054c041800482a7045c01480b9004a054c39981170c52001403e827d02f21c5c09c876513a622840b480d71885054e014800b020309f422a81008107213c13f8082812b091c104820b012a28d40c5826509b100361438005096a040454d8a3508860254105800c823f04047558a35076e05540a989b7001e0afc19640b98c5209f425c88090c96137451a827d0956082c0ec824704e6015c08a40b7823e2c1c2588a368163210c75c406b806a15fc05c80b106bd00d605b80c106bd007e47b89651e9a0c2400f852e805300142f38029006a01aa04fc9071b7e05d2035c851022e189c2c6829f0cd500d6012803500522144002806b07a6045c0bf80f080d700a442881170c4e2b04401806b05160eb201ac02910a2001404f83bb1916045c313858d053e352c2b18035036a137c2548c1b143e1e2c203409f8052009402f8005013e045c313803d0312063a0cbc203093609620c7ce790e9e032a0c4c5dd004a1b64040816302de227c4e88ebb113604dc47b889715aa1ae476140cb896e297a01ec851100e0ec4560803d18360cd45dc409f805221440028117052e18b4041c807100617fc6114029800a179c0128029022e1b6442e80830b1a0a7c06580150e6a051c74a86450946116477089d3138e237c4428ad5141209641c380a5022638cc100809f0a8a2ddc20c417f88a2227c4e8845881070094041802882f30a2c31481788053)) (q (ReplayFast.packedGroup 6 0x1d3c64f8af6819303b40688c41113e2744064816102262af20b0c85707822a541b8836d14aa33c423d8c18819303b46208897150204d4068812107821cd44cb836b064603241c2821d1c8102a6054816080471bf40114105820a008a0fdcb71004500ee01d8022815702ac01140b38166008a097c12f0045037e06f8022824b049401140cf819e008a028c051004507e663b8022806f00dc01140318062008a0fbcb57004507d650b802283e70e9c01141f19b56008a0f6c54b00450486090802283d333d401141038206008a0f3cbeb00450776233802283b3318c01141d78982008a0eac5c7004507465728022839f2f5401141cd8602008a0e5c4150045071e1a88022834b069401141c596b2008a0dccefd004506d678980228367290401141b1989e008a0d7cb1d004506a662c8022834f2c3c01141a199be008a08ec11d004505860b08022831f1674011418d9456008a0c1cb39004503b6076802281df03bc01141798aa6008a0b1c6130045054e3088022829f139c01140e381c6008a070c0e10045052629f802281bb0374011413f89e2008a09dc541004504ce29e802281eb03d401140f381e6008a074c0e9004504ae275802281ef03dc01141238c16008a08fc7110045046e386802282331c1401141138e32008a088c5590045043e2ae80228217185c01141018ab6008a07fc715004503ae59686310cc9039e01186110fde16941618814810f143c31f8b2c804b2f7c617401d8046001400e80230516001403e802501ce03b40758bad113e274407f86d510ba021c68a40ff80460a2c01b815310ae3452075c28b079e212c58540e780460a2c002807d004a0364005845510ba345438c8c59113e27443b28733025503661e7884b1829024609c8f5280ff17442d240638c3a1f5c52f884d1505018657f8924804b008c01280ef000a01f4030871900be018c4d182510201018e01180610e32001407782510171018600580230172216c2cd83b8807b0a2c5854029841a18ac0c6400f875e0af415f800f097e0bdc7004025804a0ebc54a8cb107c60dc4007cab1097e0ebc16082bf05ee0ba41d2874f066e0ce43a9800f0d6e0744178831500c5009601183af004a166c6d74025804a0ebc4298028804b00941d78dae8073008c29e87cf12690096011859b075e009442c802994661dd2012c029136200e41d78791007a153c0128774807b0b0434d4025936212fc1d7876b004900e62838022805326c401483af0a9e0b0434c8368805312fc1d780259b760182011c1170072215c0148023053e2102011c0250046045c014803910ae2f2c06881170072215c7444039800a00940118735007200f403f86d7087e024438b848d0ec223d44e489d3179e29d447d8d851b0602be03681148123045c0148091053e161408883c717ea065460b89f48123008c012807f007a1b5c044c0050e6a04e403d89ea80ff022408b861b00fd022601481170b0a022414f80a3079a06540c98d3b0216016c02c89b516c1022601280230e6a00e409c80eb137501fe08b8089053e01fa044c023011200a408b8585004a03444048d628113045c145808880ff00a405181170b0a044427c4023822e00a403f8023053e06a2011c1170122189c03f8022812301fc04884b7000a00e40b18137007a009406c8717091a320444c8897113e2f3c53a88d513a20d7c6c18d67014204fc4ef83230e461cb41da80550dfe0ea4339898b02ae240c0e08641015e0954101833281b3009401e807f0122001401c816300520ec406c8be701ce3aac3a783ff16c503660488025007a001401c81630e46039c36b807b0bbe22f438780551c85024603f8117005220245e5407f8052045c2c280d901fe045c03f8627004a1cc401e80390052161409b8163000a2f9c0488b9500de320436086cb0e0e225c56a81c30a76158c2b48501023602bc1634091876a045c42b86270052109c1148eab136e2534401809116fa0cfa07fc07f00be009203fc029022e161403f80d9853e0eec06c80ff1a7603964fa811281b300a408b85851b3501fe01c80d9091a1c5c0128731007a03ac6b3806f1392274c4e38005179e29d44508a0900ba2f9c1af8d830ac201fc0b5808f096a0ed419188dd024e24044c58d490c7e1e6c36f81491025036606c83b3022200a408b8585053e048c5fa40d981b20014322803902c604dc01e802500de320438787031132225c44f88cd11aa2b544e881c3122a292c438896d1b1e126c25089230916066c0a740d9804a1cc401e8039000a043c03d86d717ce177c4f580e501b204cc08ac8dd1c85043e08b828b023d039e0148eab013b2c9451a83af063e0c6404e82bd16f10116101820109ad00e601481170b0a00f401280450dae039c06b810f0232045401c8005052e10fc03d81a91a9e22b44e989cb1a36228447d885702d2060c43285d3027221dc52288f11b1a056a073c0e7022e18a401485851d4d039e08b86290052161414b8662808b045c0148025031e0a5c0d4804501ae043c08c821f029626f442b4045822e00a414b81a9031e036c02286291d39036e10f8014808b00a408b82970b0a2fdc0d480250e62063c322803d000a05e409b81a11ace26f438b8045138e039c06d8079141e2b540338249038621dc28d813b12c619c428f41a1822e0a5c00289b118ae) (q (ReplayFast.packedGroup 6 0x4e45e7800f000a01ec003800110b6042c06d87431c3e2c6c2c88abb079212340d780bc80670ef455d87750b2204943a6400f800a0004003885b079e2aec0618590800f000402e8007001e001407f810b00f605bc44c889f149a27440808765108a1cd425c80510ae60ec426f81fb0515003e02e800701fe042c000801b0986003c3b28769007200ca007c0ff0036042c4e489d313a2293402888a1134204040b5857511ce003a01cc48d0105001e0038004806700cc34f806880671bac0198d6c800f017407f810b0002001c03d88bd02de1b143678899113e22844668a4d13a2057c080810f0eca1bac494887113aa27e408e87d50b620122003c0ff021600040278137000e320439681d9007207f444c404f81fe013a038c8450b89017602e800480d300e433f810f0d02056a02ec05d01fe0004398801b03ce07bc4e980b900cf2284664405d81fe01ba01cc6830cfd00ce50189750201005e32287990a3200e440940078ce21c9c09b8133020225e44b888a111a62b542fd816702ba050c038851f12b6001c449820103a9003e14588091a2d00060028069000200cc07f800f026e005c03c87310c8a01c403381e713a6271c4e588a115aa2824419808f02d609240e180dd026621dc0b08963105a1a143cc851900731f444ff84a11035005e07f80390036068400b83b50216359201cc0ef01da0f0400c8d64802f04dc07f801b034205ac1da8899113e22846b288cd13a2057c0ec80a10eca1b2c02a89f90f760472007c001001e048c145810b02a6180c01981870e62079c4e988a1000a01a407f805d011e005c0b0803901ae037407480ef0dd202446508128807301740b588bd025a01c408a40178e62079c4e988a1138e03fc36f80390646005c06b80ef16d5005e00d816b076a12d40938d48801f00cc00081870e62079c4e988a1139229d452689c7000a03fc02e808f128606240b0800f01da076445e8023025a01c443b8959016e04fc2e98016816f16a427d400f800200cc0c3873103ce271c4e48a4d14ea00144e988a1011e250c0c4801905160174034819f01ae037407480ef012204a451a832d061e003a048c069078200cc0b089010002061c39881e7139620cc4e98885000a04e40c284d9146a11741988091070a127c05b85be833f00cc0028001030e1cc40f389d31142023c4e389c9149a29d44a1818902c20064145805d139620cc03480ff003622f40118101096a01c445a84310085062639880ff0f9e04cc6a680390fea0404230878301de03b42474187800a01a4000803301fe006414588091a2e03bc00d8a1a802f043c080816f002e07ca047c05d0166023a0aec727026615f20adcb5d0ff9047607f89d3140e1d943fa87310fa901a6019800101fe1b5c3b489d311f6001421f807b061a0a8c08e80d701de0e6c08e80e901ba00cc00080ff0dae1da44e988fb000a10fc03d806d172621dc4b180330bbe174c0f9851f00d10476000803301fe1b5c002807b1179010e2d4814910ee07cc4ac85bb09f61dfc3df403380660f3c02141118516345206dc21f0f5d00ce06d80050066045c42585910b42000410f8d1b0216056a06dc3c90087045c4258546806b1c5c53a80350086025e38b8bcf006a0d840d780310d22369201ac717179e29340d7835f02220f6c01a8133031100ce0008033000a045c2c880ab01b610dc3d78717091a042c0768135012e22644668bcf14ea08cc38581c71b06174c30240db8b2200141458a270972192c2f985f104e609c4418805780ae2aa2055c8491e0502260cd8b6480670004002884901560a5c2c88d1b026e36f43d7815d00f62aec44c83c9179e03bc38b8c67035e00cc3918530806710fc44d88f7033e174c044889715022044019409d823e046452540898da23a62000c0010112047408b88550c560a5c2c88d1b030e199a044c09d0dae022408e409d822e04740008857013a10dc06c409d852e036c04e8d1681b7036c68a809d81de027208ec117023907fe1de8c88823b00140ff807b0002215c14b811d0dae017c55c889f13a2353c25b8f2d0226219c3b141ff800a000400c8857029507f6526810e800302ac000883d1309000600080ab8bca0012000c0ab043e0004076800510ae0a2c5d5889f13a2353c2c88d1102b6180c639415b81da2eac44b8a81174601ec21f889b11ee067c09c87431636226452688cd03e2056c57880f9046e1b440cd8cce82b701ec21f80ed1756226c47b819f02721d0c44b8a811636226452681f11746121c57880f90da2333a055c1170156047642985a08157000436b80ed000a215c02f843f00f62f9c01b816f117a1cac39283b11136047c4958929117223dc47588e1061a0a8c1b58371066e047458880110efa02ac4f6815a80030004002843710aa0f3c58580190515058636086cb1495000608b800081930ebc1cc836a800303b442b80010516017c68a809d8226006e39a86d3175500060008113019201bc42b87b5146a1f6400d400181920ed442b809d09b628d40008cb0813b306c15e83b506d60e641cf809c8003058450d83b5000a03b409b81fd092a306c26383e5057a000478d81668003191409b8731112e235456a8a0912be092440d80010bbe2e720fec3b509b628d419a836b057e0c3c605811c82c325341da84b70f6a28d419a87d9073a) (ReplayFast.packedGroup 6 0x408b803f10ba052c10f8040803f000c38b8001021603bc002807d091a05bc44c8a4d119a08dc5e7835f020208cc23580bf033a007c103886d00fd007e00180ef0e2e00142468029003e012c000807d02de22645e7835f0216293408088cd046611ac05f8237033a06bc01f88451142072c44d898f10de04dc0228067086601a2022c6f308d602fc11f80451b5a0b6c026404b807e0b2c0014029807e007c42d801f0216000c24680050e2e03bc000807d005205bc4c78899113622844668bcf149a23dc0e58233035e0d7c08080bf08d61bcc0d28a7f040e230c4c3886b0d9205c2014c01f00060484000801d043e019200fc10b00061234002871701de000403e803f0352226444f88cd14ea27444d44003822e000401f885d00060a2c53283c9008203b4014803f00060a2c0b9800500022eb444f89d1113623dc45c885d00fa1cd436c876301fe007c21884dd0c3a0dda00fc119023e1b640be8b9300da227404e81e5116217440e44003805200fc0028003043e007c14b8d190792012c218809900021b64228889f13a203fc591404b800200a4001821f003e00fc14b8d1907921b640028451113623dc45c807d06160b3c025811f01fe046439f889d0c5607946a181bb0966111c217404b80021b640278450803f001400080290006114444f89d11136226452688cd043e01f401f80ed009601bc08581c500ce057c21984391246014447286c905aa144400f406f87922f5c42e82f30cba31ba033c00108a2226c45c807d0bba03b444b8899119a04d4085815f00ce01a40cd848b046d01a6030800080cf042c46a81bf093a0b446ca81e504a617441108d80809711640004003807e2174000800500fa0ec402480ed000610c40258067026e059c44b88d509b612540f08b9680cb000400285dd00c9012e0028029000610e42198431007e0124076885d0762000403e8bad1132225c44d889f119a293446a88f713a2012c26d8495096e306c3c58e4701da0014034806f0406078c117406f800a248c48e8e73127a12446754069800203b40fb800500d2080c491891d02ca24f424881dc80d308bc0ed82528097000436c80ed0216071407f815f0202043c3b1892315ae04ac37588e50ce61aac7a64003807e0124076885d18fa0ec40148001000a01f4025813702ce225c46a85dd00ce191400184db092a306c5cb825907ca06fc0e08aac80070ec401f84c70005019e42e84ca80cb0004076800500fa04dc0b38899149a042c0e281830e46093a025c03f009203b40148001000a01f436c8bad113623dc18682a3009603ec1d8803f0eae287a025c00101da2eb444f89d103d100a601f885d0222012c1e0803f10ba115464b8005043e00a40328f108053115442e808314aa1e2c01488230f890196000807d01da04d40b3889f13a22264526810b01fe043c2e8852d03ea1d8a025c03f0782217422a8c97007e31f41e0804b14c5017641a820d0075015e14b8dbc80ab236c1dc405192462b5c43881b50266040201ec8570079013e44f89d11645012e00280011836131c15e8a95019202a418b4041831e346a01fc00b000100ee139805704e100e6002862519b900ce3eb862b17e100a630e8bf0802708dc57e810e8013122c4d38ccf02762912001ca1f196207b402080c502ad000600080090026000c0768038802700ec08b800301da002406b821f005100260098009000603b40e9803e8027002400180ef006616440554009822e00040198843009600ec00180ed000a004c4e988a108a212e40048d1a80970004019800301de029a024c3b118fd00ce00180ed00960124025800301da00ca025c0050032000400180d701de03b401d821f0e66012c07f8765138e282456a89d3110a03a442e8d1b02722c6c0048495185e3d4c1c487eb07ca0cac16a80b303722774492863f02a9002642e80ed04fa001406b84dd089e287c10586e90486195c00481b6809709f422a816c8077000c076800101de0ec408b8c7e807318947634003822e000c01c8001010900e608b80030072164400080db051627a201cc11700710096012876c807300e4001800105162ff201cc1170002034c0018005000e01ec0b7889f13a200e414b80cf02e500e6000800301a6001c002807b02de227c4e8809b0076225c5048ad500de04dc3228731019e046443889f913c603ec50f845d0fa6204c40c81eb0701001e22a89408007001c001803f034200e400386e48073000c00380390093087c01fc00110b6045c2c88d1a8073000c00380338002216c06d81fe80070014019807b00061c0400940038072001c019800500f6045c14b800102e603fc45e816f113e27440f380a10096000c30f80b080071b3c06689571152240c02a800500f605bc44d88b9113229345e7889701fe04dc001803106be0d840e680c105fe15bc43b81bd0789000e0d784b7000a120c01f8923037e07942d681ad00060a9c199835c8073001c0198005022e0a5c0008173019e019c4e9403381fe0004019801b00e100ce0008455000e1cc408b829710ba2d040a58139043e079c4e988a1110a05a403284dd092a30bc1c484030639003e3248668800f003c00080070216001442d807b02de226444b8a91179e293453a8a81133e00cc01c81310b221dcc0558a830e2e12341b0810f0ffa0a8c2728b688073)))) (q (q (ReplayFast.packedGroup 6 0x1afa02bc0010115014e0008a7680a30004083404f80020f32026c0010145012e0008592809300042cb404780020642022c001078d00de000829e80670004143402b80021eca014c00107a1009e00083ba804b00040a84021800205da00fc00103010076000819280370004084400d80020652004c001004e00041e38005053e0024086801b004a007c020800d0056212c21f8733006d006e0008009053e0f1c0028015003a00a2004c00100120f1c780400980020a7c1e380050012007c2f38040801303fc0858009000a006c01480390e66128c01086d901022cfc2e189c913a6233453a88fb0ffa1fec0be87d1006603840798a45124a04141fa8bd08067008c119823702560222010c00100360f1c049401b81fe042c004801b0dae00843998761139229d43fe8783006500860008005053e0f1c00ec5e70002164c01f80fd01ca330200dc001000a0a7c1e385e70b26006c051801c8013000400280210011009e0108004801b0004149810d078e138c26f8c2f07f60dc2004c001078e0a7c004810d001a165c39c802706e10036000800d001200ac086829f078e00143998015003e010421f80379bfe2f4200ac001002900ae000810d053e0f1c0158111198a196c04a40098002002401b804180020a7c1e3885d14c9002600083c70012236c21440098002003425184850916042c14f83c7000a1ccc07f80330126217463c837f086200e404086d9167e2f442e189c913a60a8c52688fb06d205f418580d7038a043c080812b001100e6000885d053e164c768866a8067128c0028039000a179c000829f078e028c2c9801d997206546bd8cc100b6016400080a306360b040e7400d80020f1c002801d021a0a4c0198151096a04a4006827b02f6062c651802510c202ec3b580ad06da0dc45a5833505ea107c029402580020a4c1e38151004a05ea019c01d008a236c019801d00820122022c001052604341e384e309be306c67d83fd1949010600083c7003a043414980050bce00fe00085931b3500760008005003a0084014401d800200740028021000200de14383c7004b00142f3801f8002164c663401d8916042c00e801f004a00dc0144025800a009401c81d2804b00041e3803f11b6165c012877918f2306c1cf83fb06d500fe00280398dae03fc32287310ebe271c504881b1032068c3ce85df1cad00de0e980ff008d007e00f81d3006718f439881d6803f000400283c700520a7c2f3801a803b0004245810b078e125401280ff003a007c023802980020a7c0b9401d80020f1c00e80751826024a012c00103a6236c14f84de803f001421f84a1090a042c07f86d70e621d7c4e489cb14ea20cc2e98bf910162e2c3fa401d8002001401080011e0a0f1c14f82b7003700040518593169e0652009c1530b49001e085815f0025000e4288cdd000900060028019007e007c00d80070006000425c80628007214401c4001807e007c428800701e2000c0778001000a01f400d83bd027205a445083cf11322f3c0e5889b11ee007421c82e1054a121c0cd811b06b20c1406f8bcc803b006c01f801f10a2001c07883bd02720004002807d000603bc3a18087079e05a444b8a8116362e8c0254007807e007c0038033007e007c00d8007003a04d400180ef0002001403e82cb02de22844288899179e072c44d896511ee225c54088cd0052046c01286c905aa05f41858309054e0d541a783850d52050429781791dc500960008005149600940b18afe804b000c0778001000a01f40b78899119a2a442408c39004900a601f801f0036001c00e8135000603bc000800500fa0b2c0b788a110a222645e781cb112e2a04632802906520d74153873b187e0e1424e82d31c5604ec4484029800603bc000800500fa05bc44c8bcf18ca0b8454880250d921774002800301de000403e816f113623dc0be8899179e31941708060804b000401f867310e22b5c4f1888b0ba21e8a00ec74d0195001e01f801b003e214400180ef0002001403e821f008a04dc3228167112e235400381970349006e01f801f10a2000c000801b01e22e9422a801d0242009200dc0030226007c000800500fa06a444f89d10052006c36c87630e461cd4065401b800603bc089803f003e00a400d808c80530004001800500fa06a444f89d1022629ac068801f007e001a00fc005003200dc01f8029108a007c00282971a32010425c864b1a361dbc02e4041807e007c014803700ae011414b8d19108a000c0778001000a01f45d88135113222845e781cb0082180c0a9804f1b5a01343a080ea809f2f3c38b83290e161cec09987ef0de9013657f8a4a8083000c0778029003e00dc02b803f008a001400082971a322ec444c8bcf035e1c5c63388451142072c44b8a4d026a01f4087810103e204ac0a78149199e21bc70285d1034d00de08b803f0052211400f8001008200a400f803f052e3464001871701de00140008bb1113e274453580050002000c0778029003e00fc14b8d191762227c4e8889715aa226452688450e2e052c09a818f0e6a2c8c0528d130d86180c0c64029822e00fc014801f00061c5c0778001000a01f401b804502721d0c0b480871132225c5e78a81035e319c58d804b82ea2492022c3bd18fd00de01f885b0296087c06c402980060004002807d00521b6401b4029803e) (ReplayFast.packedGroup 5 0x1b6404085d102fa056400e87fb002621dc56b84990fd500762e88068801f002438b80070e62079c4e48bcf0022005c012803113a623ec01b80050096003c3018153035610fc36b80ae801f00740258017002200dc011885d001d0096071832706bd008e39880070012079c4e580050dae10fc2e989d311f6272453a87170ff635345c787d101f2077c2c5401d80221cc4003800903ce271c5048645002a051c6ce80f70216040c01c401780221cc4003800903ce274c47d89c9149a271c0028489002e1b6404085d102fa01ec169814500da07846ca40178022002424680150912120c398800703ce272c41989c71412274c47d89c914ea29345e78005009601e436b85d3002e039c009849f15ad005e0028007087e01b400484890906005c1a980f5060e0b440d94017800a001c21f806d00121c5c080810f03e203e403b804280231cc4003800903ce274c47d89c914ea29340028717004e005c00886d9010205642e8800b10ba31fc02c80f70216071c218818d00de0c2a008c017096a009400880270e62001c00481e7139229d45268037000a1c5c025803f00c2007406b810b038e017402b810f0ffa1f4406385b115ea102404b4017800e1cc400481e713922f3c38b8011004e271c56a8a75149a2334002864500d6005c2e8800b18fe03dc08581c7046e07dc3fe85b511fd005e00880270e62001c00481e7139620cc4e38a09139229d45268bcf119a00dc0028717007e018406b810b0072057c6c181f11caa01d401a86d712f6005c16c89328023009c0048037000a12340154007800a006402780070092362a003c07d0e86001c02780050012079c4e48bcf14ea00bc01b804f0e2e0134006805501ae014c0088051005a123408589c106c22b2c01187fd1b060fd415c8def09f501f60038037009e001401280b90bce015203dc717090601ea02ac04b009a0072003c037009e00140038015005701f463f400780fe00ac003804905b9001e0a384a30e86002407b86450e2e079c5628c3d1392105c4668bcf149a001c1b0402b8056012402a402b800a013c015802f8bce019a015c731001203dc03f8717000a042c01b804f0096013401f8039003a049c0158011005e020c4668a4d14ea08dc0878d830ffa2b2c1fb84fb12a2255c5448f050d15020e4be8ccd1d8501fe01b804f000a00242468067002a01f62f3806080f705fc56b812f0026069a030c04b007e0184028802a80f3217468d407586be0404060823e801b012c026800c80e305041008a4480df0b64034c5dd1cad000600080d480cf00040494065800207e2031c001198101860008f1480bb00044fa40598002)) (q (ReplayFast.packedGroup 4 0x64003801d10a20024000800d00be00cc002804113d2044c067804b1392274c04086d9179e23ec2e8817d02b21774007862b0005003e07b8c65124d00260028019000e007400781470e86005401b8645000a0034008809f0036004c01480490011004e07b800d028e128c3a18645003a044c59f8c3d158a272416882d5179e0b8400b4011800e0074007814709461d0c00a80370c8a2144002800d008a138c21880230026004436c8b3f17a2170c77085d1138e0b5456a85dd03a20aba008c04510a20042011c04b1d9d003e01b8851004e31ec007401d800a006400285e70037012c01b800710ae2882006c00d000e0014027801900790036003804f001a007442a801180922aea006c011002a045c02780670022003408980050e66128c0038645028e1d9461e809f158a274c4e387990f3a237c4428a0904b601cc40c81bd0fa60b9447689f6801b001c42b8037000a0044027837f00ce179c1ce804b009a003402a80630036016c0e7401d83a600cc6e04011822e004200bcad713ce17443d24011800e0042009c1491b2204f40a64011806e215c50d400f806e317a003c117000d0026002801500ca02b463a81b1008d001e003884b009200a455d4007800e001400487170e62079c4e489d3179e29d447d88850022005c0188025001e) (q (ReplayFast.packedGroup 3 0x211c6ba40078002000c01b88090e6a0022001c00100160214000800b101200dc0028003008212e400880130e2e001c024804b01021b643b189c913a62f3c47d817d02b217442ee800f1a32008400f80b5088e3542001c005001a01240258017008a009c02780150216020436c87170ec6274c47d815902fa272446689cb138e03dc246800314a234e411986dd124a145403840178002002c01b8d18802700044048037009e2c2a003c0010972001a008c0010972192c4048037000a289c00085f30be200ec538400b801a002c025400980020022006c001101200dc6004009896e001e01384de8007066406f4001800a) (ReplayFast.packedGroup 0 0x50032000400380490006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h32 h39 h40 h44 h64 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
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
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3207 u94 94),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z620,Z3875,Z620,Z620⟩,(R u89 Z1322 89),(R u109 Z2326 109)⟩,⟨⟨Z161,Z3335,Z161,Z161⟩,Z808,Z1508,(R u49 Z2524 49)⟩,⟨⟨Z281,Z3524,Z281,Z281⟩,Z998,Z1751,(R u113 Z2726 113)⟩,⟨⟨Z395,Z3686,Z395,Z395⟩,(R Z1169 u24 24),(R (R u39 Z2002 39) u40 40),Z2958⟩⟩,⟨⟨⟨Z61,Z3245,Z61,Z61⟩,⟨Z677,Z3903,Z677,Z677⟩,(R u89 Z1370 89),(R u109 Z2363 109)⟩,⟨⟨Z185,Z3399,Z185,Z185⟩,Z825,Z1572,(R u49 Z2577 49)⟩,⟨⟨Z297,Z3557,Z297,Z297⟩,(R Z1041 u116 116),Z1801,Z2754⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,Z1190,(R Z2081 u103 103),Z3018⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3295,(R u1 Z92 1),(R u1 Z92 1)⟩,Z712,(R Z1417 u32 32),(R u39 Z2400 39)⟩,⟨⟨(R u1 Z213 1),Z3441,(R u1 Z213 1),(R u1 Z213 1)⟩,Z922,Z1597,Z2633⟩,⟨⟨Z317,Z3602,Z317,Z317⟩,Z1082,Z1881,(R u39 Z2806 39)⟩,⟨⟨Z519,Z3801,Z519,Z519⟩,(R u96 Z1238 96),(R u41 Z2183 41),Z3082⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3311,(R u65 Z130 65),(R u65 Z130 65)⟩,Z759,(R u25 Z1452 25),(R Z2482 u108 108)⟩,⟨⟨Z256,Z3488,Z256,Z256⟩,Z955,(R u96 Z1657 96),(R u49 Z2682 49)⟩,⟨⟨Z353,Z3649,Z353,Z353⟩,(R Z1121 u24 24),Z1965,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u44 Z575 44),Z3854,(R u44 Z575 44),(R u44 Z575 44)⟩,(R u89 Z1277 89),(R u44 Z2240 44),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z646,Z3880,Z646,Z646⟩,Z1341,Z2342⟩,⟨⟨Z173,Z3341,Z173,Z173⟩,Z812,Z1518,(R u49 Z2528 49)⟩,⟨⟨Z285,Z3530,Z285,Z285⟩,(R Z1012 u24 24),(R (R Z1762 u97 97) u106 106),Z2742⟩,⟨⟨Z399,Z3701,Z399,Z399⟩,(R Z1173 u24 24),Z2069,Z2983⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3256,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z688,Z3911,Z688,Z688⟩,(R u89 Z1381 89),Z2370⟩,⟨⟨Z189,Z3420,Z189,Z189⟩,Z896,(R u96 Z1581 96),(R u49 Z2587 49)⟩,⟨⟨Z302,Z3564,Z302,Z302⟩,Z1046,(R u44 Z1826 44),Z2791⟩,⟨⟨Z479,Z3767,Z479,Z479⟩,Z1198,(R u44 (R u41 Z2119 41) 44),Z3030⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z3299 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z722 u94 94),Z1428,(R u109 Z2412 109)⟩,⟨⟨(R u65 Z226 65),Z3449,(R u65 Z226 65),(R u65 Z226 65)⟩,Z928,(R u96 Z1639 96),Z2638⟩,⟨⟨Z328,Z3610,Z328,Z328⟩,(R Z1093 u81 81),(R u109 Z1906 109),Z2818⟩,⟨⟨(R Z538 u9 9),Z3827,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u96 Z1242 96),(R u44 Z2228 44),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨⟨Z147,Z3320,Z147,Z147⟩,Z768,(R u25 Z1460 25),(R Z2486 u108 108)⟩,⟨⟨Z260,Z3496,Z260,Z260⟩,Z967,Z1724,(R u49 Z2692 49)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3665,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R Z1142 u94 94),(R Z1974 u118 118),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z594,Z3860,Z594,Z594⟩,(R u25 Z1290 25),(R u44 Z2245 44),Z3164⟩⟩⟩,⟨⟨⟨⟨Z35,Z3231,Z35,Z35⟩,⟨(R u109 Z653 109),Z3885,(R u109 Z653 109),(R u109 Z653 109)⟩,(R u25 Z1353 25),Z2346⟩,⟨⟨Z177,Z3361,Z177,Z177⟩,Z816,(R Z1522 u32 32),(R u49 Z2532 49)⟩,⟨⟨Z289,Z3536,Z289,Z289⟩,Z1018,(R u39 Z1771 39),Z2746⟩,⟨⟨Z403,Z3725,Z403,Z403⟩,Z1178,Z2073,(R (R Z2995 u106 106) u121 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3260,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z694 u16 16),Z1394,Z2382⟩,⟨⟨(R u1 Z195 1),Z3428,(R u1 Z195 1),(R u1 Z195 1)⟩,Z901,(R u96 Z1585 96),(R u49 Z2591 49)⟩,⟨⟨Z306,Z3575,Z306,Z306⟩,(R Z1067 u17 17),(R (R Z1865 u108 108) u116 116),(R u39 Z2795 39)⟩,⟨⟨Z497,Z3774,Z497,Z497⟩,(R u96 Z1229 96),(R u41 Z2125 41),(R (R Z3049 u107 107) u121 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z3303 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z739,Z1434,Z2435⟩,⟨⟨(R u65 Z237 65),Z3456,(R u65 Z237 65),(R u65 Z237 65)⟩,Z941,(R u96 Z1649 96),Z2643⟩,⟨⟨Z334,Z3632,Z334,Z334⟩,Z1105,Z1933,Z2831⟩,⟨⟨Z555,Z3831,Z555,Z555⟩,(R u96 Z1247 96),(R u44 Z2232 44),Z3109⟩⟩,⟨⟨⟨Z152,Z3324,Z152,Z152⟩,Z773,Z1471,(R u49 Z2495 49)⟩,⟨⟨Z264,Z3505,Z264,Z264⟩,Z971,Z1729,(R u49 Z2699 49)⟩,⟨⟨Z384,Z3671,Z384,Z384⟩,(R (R Z1147 u94 94) u118 118),(R u39 Z1990 39),Z2886⟩,⟨⟨Z605,Z3865,Z605,Z605⟩,(R u25 Z1295 25),(R u109 (R u105 Z2308 105) 109),Z3175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3235 u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u109 Z660 109),Z3897,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u25 Z1357 25),(R Z2354 u45 45)⟩,⟨⟨Z181,Z3393,Z181,Z181⟩,(R u96 Z820 96),Z1568,(R u113 Z2558 113)⟩,⟨⟨Z293,Z3542,Z293,Z293⟩,(R Z1037 u116 116),(R u39 Z1782 39),Z2750⟩,⟨⟨Z470,Z3758,Z470,Z470⟩,Z1185,(R Z2077 u103 103),Z3004⟩⟩,⟨⟨⟨Z88,Z3291,Z88,Z88⟩,Z701,Z1408,(R u39 Z2390 39)⟩,⟨⟨(R u1 Z206 1),Z3434,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z907 u17 17),(R u96 Z1589 96),(R u113 Z2614 113)⟩,⟨⟨(R u39 Z310 39),Z3587,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1072,(R (R Z1870 u108 108) u116 116),Z2802⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3783,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,Z1234,(R u44 (R u41 Z2172 41) 44),(R u44 Z3060 44)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3307,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z748 u16 16),Z1440,Z2469⟩,⟨⟨Z249,Z3463,Z249,Z249⟩,Z945,(R u96 (R Z1653 u94 94) 96),Z2647⟩,⟨⟨(R Z349 u103 103),Z3641,(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1116 u24 24),(R Z1947 u40 40),(R Z2838 u103 103)⟩,⟨⟨Z565,Z3847,Z565,Z565⟩,(R u25 Z1261 25),(R u44 Z2236 44),Z3135⟩⟩,⟨⟨⟨Z157,Z3328,Z157,Z157⟩,Z804,(R u89 Z1490 89),(R u113 Z2511 113)⟩,⟨⟨Z272,Z3512,Z272,Z272⟩,(R Z986 u81 81),(R Z1734 u33 33),(R u113 Z2719 113)⟩,⟨⟨Z391,Z3679,Z391,Z391⟩,Z1162,(R (R u39 Z1998 39) u40 40),(R Z2890 u118 118)⟩,⟨⟨(R Z615 u108 108),Z3870,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1314,(R u109 (R u105 Z2315 105) 109),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3208 u94 94) u118 118),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z621,Z3877,Z621,Z621⟩,(R u89 Z1323 89),Z2329⟩,⟨⟨Z163,Z3337,Z163,Z163⟩,(R u96 Z809 96),Z1509,(R u49 Z2525 49)⟩,⟨⟨Z282,Z3525,Z282,Z282⟩,Z999,Z1754,Z2736⟩,⟨⟨Z396,Z3688,Z396,Z396⟩,(R Z1170 u24 24),(R u39 Z2003 39),Z2959⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3250,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z679,Z3907,Z679,Z679⟩,(R u89 Z1378 89),(R u109 Z2364 109)⟩,⟨⟨Z186,Z3412,Z186,Z186⟩,Z883,Z1573,(R u49 Z2578 49)⟩,⟨⟨Z298,Z3559,Z298,Z298⟩,Z1042,(R (R (R Z1817 u97 97) u103 103) u107 107),Z2787⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,Z1192,(R u41 Z2085 41),(R Z3020 u57 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3296,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z718 u94 94),(R u96 Z1425 96),Z2401⟩,⟨⟨Z218,Z3445,Z218,Z218⟩,Z924,Z1599,Z2634⟩,⟨⟨(R u39 Z318 39),Z3603,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1083,(R u39 Z1887 39),(R u39 Z2807 39)⟩,⟨⟨Z529,Z3803,Z529,Z529⟩,Z1239,(R u41 Z2184 41),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨⟨Z139,Z3317,Z139,Z139⟩,Z762,(R u25 Z1453 25),(R Z2483 u108 108)⟩,⟨⟨Z257,Z3491,Z257,Z257⟩,Z956,(R u96 (R Z1658 u94 94) 96),(R u49 Z2686 49)⟩,⟨⟨Z354,Z3651,Z354,Z354⟩,Z1122,(R Z1971 u118 118),(R (R Z2863 u24 24) u40 40)⟩,⟨⟨(R u44 Z581 44),Z3855,(R u44 Z581 44),(R u44 Z581 44)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u44 Z2241 44),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3224,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z647,Z3881,Z647,Z647⟩,(R u25 Z1343 25),Z2343⟩,⟨⟨Z174,Z3343,Z174,Z174⟩,(R u96 Z813 96),Z1519,(R u49 Z2529 49)⟩,⟨⟨Z286,Z3531,Z286,Z286⟩,(R Z1014 u24 24),(R (R Z1763 u97 97) u106 106),Z2743⟩,⟨⟨Z400,Z3703,Z400,Z400⟩,Z1174,Z2070,Z2985⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3257,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z689,Z3914,Z689,Z689⟩,(R u89 Z1382 89),Z2371⟩,⟨⟨Z190,Z3424,Z190,Z190⟩,Z897,(R u96 Z1582 96),(R u49 Z2588 49)⟩,⟨⟨Z303,Z3568,Z303,Z303⟩,Z1056,(R u44 Z1827 44),Z2792⟩,⟨⟨(R Z483 u9 9),Z3769,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1199,(R u44 (R u41 Z2120 41) 44),Z3032⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z3300 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z723 u94 94),(R u96 Z1431 96),Z2418⟩,⟨⟨(R u65 Z227 65),Z3451,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z933 u81 81),(R u96 Z1640 96),Z2639⟩,⟨⟨Z329,Z3612,Z329,Z329⟩,(R Z1094 u81 81),(R u109 Z1917 109),Z2820⟩,⟨⟨Z543,Z3828,Z543,Z543⟩,Z1243,(R u44 Z2229 44),(R (R Z3104 u108 108) u116 116)⟩⟩,⟨⟨⟨Z148,Z3321,Z148,Z148⟩,Z769,(R u25 Z1464 25),(R Z2487 u108 108)⟩,⟨⟨Z261,Z3500,Z261,Z261⟩,Z968,Z1725,(R u49 Z2693 49)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3666,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R (R Z1143 u94 94) u118 118),(R Z1975 u118 118),Z2874⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,(R u25 Z1291 25),(R u44 Z2247 44),Z3166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3232 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u109 Z654 109),Z3886,(R u109 Z654 109),(R u109 Z654 109)⟩,(R u25 Z1354 25),Z2347⟩,⟨⟨Z178,Z3363,Z178,Z178⟩,(R u96 Z817 96),(R Z1523 u32 32),Z2548⟩,⟨⟨Z290,Z3538,Z290,Z290⟩,Z1021,(R u39 Z1772 39),Z2747⟩,⟨⟨Z404,Z3726,Z404,Z404⟩,Z1180,Z2074,(R (R Z2996 u106 106) u121 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3261,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z695 u16 16),Z1402,(R u39 Z2387 39)⟩,⟨⟨(R u1 Z199 1),Z3430,(R u1 Z199 1),(R u1 Z199 1)⟩,Z903,(R u96 Z1586 96),Z2600⟩,⟨⟨(R u39 Z307 39),Z3577,(R u39 Z307 39),(R u39 Z307 39)⟩,(R Z1068 u17 17),(R Z1867 u116 116),Z2796⟩,⟨⟨Z499,Z3776,Z499,Z499⟩,Z1230,(R u41 Z2126 41),(R (R Z3051 u107 107) u121 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3304,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z745 u16 16),(R u96 Z1437 96),(R u44 Z2436 44)⟩,⟨⟨(R u65 Z239 65),Z3458,(R u65 Z239 65),(R u65 Z239 65)⟩,Z942,(R u96 Z1650 96),Z2644⟩,⟨⟨Z340,Z3635,Z340,Z340⟩,Z1112,Z1941,(R Z2834 u103 103)⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3832,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1250,(R u44 Z2233 44),(R (R Z3130 u45 45) u57 57)⟩⟩,⟨⟨⟨Z153,Z3325,Z153,Z153⟩,Z774,(R u89 Z1484 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z265,Z3506,Z265,Z265⟩,Z972,Z1730,(R u49 Z2700 49)⟩,⟨⟨Z385,Z3672,Z385,Z385⟩,Z1148,(R u39 Z1991 39),(R (R Z2887 u116 116) u118 118)⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,(R u25 Z1296 25),(R u109 (R u105 Z2309 105) 109),Z3177⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3236 u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u109 Z664 109),Z3898,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1366,(R u109 Z2357 109)⟩,⟨⟨Z182,Z3394,Z182,Z182⟩,Z821,Z1569,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z294,Z3543,Z294,Z294⟩,(R Z1038 u116 116),(R u39 Z1783 39),Z2751⟩,⟨⟨Z471,Z3759,Z471,Z471⟩,Z1186,(R Z2078 u103 103),Z3005⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3292,(R u1 Z89 1),(R u1 Z89 1)⟩,Z702,Z1409,(R u39 Z2391 39)⟩,⟨⟨(R u1 Z207 1),Z3436,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z908 u17 17),Z1593,(R u113 Z2616 113)⟩,⟨⟨Z314,Z3595,Z314,Z314⟩,Z1076,Z1871,(R u39 Z2803 39)⟩,⟨⟨Z512,Z3784,Z512,Z512⟩,(R u96 Z1235 96),(R u44 (R u41 Z2173 41) 44),(R u44 Z3066 44)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z3308 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z749 u16 16),Z1444,Z2475⟩,⟨⟨Z250,Z3464,Z250,Z250⟩,Z946,(R u96 (R Z1654 u94 94) 96),Z2648⟩,⟨⟨(R Z350 u103 103),Z3644,(R Z350 u103 103),(R Z350 u103 103)⟩,(R Z1117 u24 24),(R Z1948 u40 40),(R Z2839 u103 103)⟩,⟨⟨Z568,Z3848,Z568,Z568⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u44 Z2237 44),(R u109 Z3139 109)⟩⟩,⟨⟨⟨Z158,Z3330,Z158,Z158⟩,Z805,(R u89 Z1491 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z275,Z3515,Z275,Z275⟩,(R Z988 u81 81),(R Z1736 u33 33),(R u113 Z2720 113)⟩,⟨⟨Z392,Z3680,Z392,Z392⟩,Z1163,(R (R u39 Z1999 39) u40 40),(R (R Z2892 u116 116) u118 118)⟩,⟨⟨(R Z616 u108 108),Z3871,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u89 Z1316 89),(R u109 (R u105 Z2319 105) 109),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3209 u94 94) u118 118),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z643 u9 9) u45 45),Z3878,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,(R u89 Z1324 89),Z2340⟩,⟨⟨Z165,Z3339,Z165,Z165⟩,Z810,Z1510,(R u49 Z2526 49)⟩,⟨⟨Z283,Z3527,Z283,Z283⟩,(R Z1010 u24 24),Z1757,Z2737⟩,⟨⟨Z397,Z3697,Z397,Z397⟩,(R Z1171 u24 24),Z2067,Z2960⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3254,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z680,Z3908,Z680,Z680⟩,(R u89 Z1379 89),(R u109 Z2365 109)⟩,⟨⟨Z187,Z3417,Z187,Z187⟩,Z894,(R Z1575 u32 32),(R u49 Z2579 49)⟩,⟨⟨Z299,Z3560,Z299,Z299⟩,Z1044,Z1818,Z2789⟩,⟨⟨Z477,Z3764,Z477,Z477⟩,Z1195,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),(R Z3023 u57 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z3297 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z720 u94 94),(R u96 Z1426 96),(R u39 Z2402 39)⟩,⟨⟨(R u65 Z221 65),Z3446,(R u65 Z221 65),(R u65 Z221 65)⟩,Z926,Z1605,Z2635⟩,⟨⟨(R u39 Z319 39),Z3608,(R u39 Z319 39),(R u39 Z319 39)⟩,(R Z1090 u81 81),(R (R Z1896 u33 33) u45 45),Z2815⟩,⟨⟨Z530,Z3823,Z530,Z530⟩,Z1240,(R u41 Z2185 41),(R Z3100 u116 116)⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,Z764,(R u25 Z1454 25),(R Z2484 u108 108)⟩,⟨⟨Z258,Z3493,Z258,Z258⟩,(R Z960 u17 17),Z1712,(R u49 Z2687 49)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3654,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1124,Z1972,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R Z586 u16 16),Z3856,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1288,(R u44 Z2242 44),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3227,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 Z648 109),Z3882,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u25 Z1345 25),Z2344⟩,⟨⟨Z175,Z3351,Z175,Z175⟩,Z814,Z1520,(R u49 Z2530 49)⟩,⟨⟨Z287,Z3533,Z287,Z287⟩,(R Z1015 u24 24),Z1765,Z2744⟩,⟨⟨Z401,Z3704,Z401,Z401⟩,Z1175,Z2071,Z2987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3258,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z692 u16 16),Z3915,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u89 Z1383 89),Z2375⟩,⟨⟨Z191,Z3425,Z191,Z191⟩,Z898,(R u96 Z1583 96),(R u49 Z2589 49)⟩,⟨⟨(R u39 Z304 39),Z3569,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1057,(R u44 Z1832 44),(R u39 Z2793 39)⟩,⟨⟨(R Z484 u9 9),Z3771,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1200,(R u44 (R u41 Z2121 41) 44),Z3034⟩⟩,⟨⟨⟨Z113,Z3301,Z113,Z113⟩,Z724,(R u96 Z1432 96),(R u109 Z2424 109)⟩,⟨⟨(R u65 Z231 65),Z3452,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z934 u81 81),(R u96 Z1641 96),Z2640⟩,⟨⟨Z331,Z3613,Z331,Z331⟩,Z1095,(R (R Z1920 u97 97) u103 103),Z2822⟩,⟨⟨Z544,Z3829,Z544,Z544⟩,(R u96 Z1244 96),(R u44 Z2230 44),Z3105⟩⟩,⟨⟨⟨Z149,Z3322,Z149,Z149⟩,Z771,(R u25 Z1465 25),(R u49 Z2490 49)⟩,⟨⟨Z262,Z3501,Z262,Z262⟩,Z969,Z1726,(R u49 Z2694 49)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3668,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R (R Z1145 u94 94) u118 118),(R Z1976 u118 118),Z2875⟩,⟨⟨Z602,Z3863,Z602,Z602⟩,(R u25 Z1292 25),(R u109 (R u105 Z2303 105) 109),Z3167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3233 u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z658,Z3893,Z658,Z658⟩,(R u25 Z1355 25),Z2348⟩,⟨⟨Z179,Z3372,Z179,Z179⟩,Z818,Z1553,(R u113 Z2556 113)⟩,⟨⟨Z291,Z3539,Z291,Z291⟩,Z1029,Z1773,Z2748⟩,⟨⟨Z405,Z3745,Z405,Z405⟩,Z1181,Z2075,(R (R Z2997 u106 106) u121 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3262,(R u65 Z71 65),(R u65 Z71 65)⟩,Z696,Z1403,Z2388⟩,⟨⟨(R u1 Z200 1),Z3432,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z904 u17 17),(R u96 Z1587 96),(R u113 Z2612 113)⟩,⟨⟨Z308,Z3578,Z308,Z308⟩,Z1070,(R (R Z1868 u108 108) u116 116),(R u39 Z2797 39)⟩,⟨⟨(R (R Z507 u73 73) u106 106),Z3778,(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,(R u96 Z1232 96),(R u41 Z2127 41),Z3052⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z3305 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z746 u16 16),(R u96 Z1438 96),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z244,Z3460,Z244,Z244⟩,Z943,(R u96 Z1651 96),Z2645⟩,⟨⟨Z343,Z3637,Z343,Z343⟩,Z1113,(R Z1945 u40 40),(R Z2836 u103 103)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3842,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,(R u25 Z1256 25),(R u44 Z2234 44),(R (R Z3131 u45 45) u57 57)⟩⟩,⟨⟨⟨Z154,Z3326,Z154,Z154⟩,Z775,(R u89 Z1485 89),(R u113 Z2506 113)⟩,⟨⟨Z266,Z3509,Z266,Z266⟩,Z980,Z1731,Z2705⟩,⟨⟨Z386,Z3675,Z386,Z386⟩,Z1159,(R u39 Z1992 39),(R (R Z2888 u116 116) u118 118)⟩,⟨⟨(R Z613 u108 108),Z3868,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u25 Z1297 25),(R u109 (R u105 Z2313 105) 109),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3237,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z671,Z3901,Z671,Z671⟩,(R u89 Z1368 89),(R u109 Z2358 109)⟩,⟨⟨Z183,Z3395,Z183,Z183⟩,(R u96 Z822 96),Z1570,Z2575⟩,⟨⟨Z295,Z3553,Z295,Z295⟩,(R Z1039 u116 116),(R u39 Z1784 39),Z2752⟩,⟨⟨Z472,Z3760,Z472,Z472⟩,Z1187,(R Z2079 u103 103),Z3006⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3293,(R u1 Z90 1),(R u1 Z90 1)⟩,Z704,Z1410,Z2392⟩,⟨⟨(R u1 Z211 1),Z3437,(R u1 Z211 1),(R u1 Z211 1)⟩,Z920,Z1594,(R u113 Z2617 113)⟩,⟨⟨(R u39 Z315 39),Z3598,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1077,(R u39 Z1874 39),(R u39 Z2804 39)⟩,⟨⟨Z517,Z3787,Z517,Z517⟩,(R u96 Z1236 96),(R u44 (R u41 Z2174 41) 44),(R u44 Z3068 44)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z3309 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z750,Z1447,Z2476⟩,⟨⟨Z251,Z3465,Z251,Z251⟩,Z953,(R u96 (R Z1655 u94 94) 96),Z2652⟩,⟨⟨(R Z351 u103 103),Z3645,(R Z351 u103 103),(R Z351 u103 103)⟩,(R Z1118 u24 24),(R Z1950 u40 40),Z2840⟩,⟨⟨(R u44 Z569 44),Z3852,(R u44 Z569 44),(R u44 Z569 44)⟩,(R u89 Z1272 89),(R u44 Z2238 44),Z3140⟩⟩,⟨⟨⟨Z159,Z3331,Z159,Z159⟩,(R u96 Z806 96),(R u89 Z1492 89),Z2522⟩,⟨⟨Z276,Z3521,Z276,Z276⟩,Z989,(R Z1737 u33 33),(R u113 Z2724 113)⟩,⟨⟨Z393,Z3682,Z393,Z393⟩,Z1164,(R (R u39 Z2000 39) u40 40),Z2946⟩,⟨⟨(R Z617 u108 108),Z3872,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u89 Z1317 89),(R u109 (R u105 Z2320 105) 109),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z3210 u94 94) u118 118),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z644 u9 9) u45 45),Z3879,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R Z1340 u94 94),Z2341⟩,⟨⟨Z172,Z3340,Z172,Z172⟩,(R u96 Z811 96),Z1517,(R u49 Z2527 49)⟩,⟨⟨Z284,Z3528,Z284,Z284⟩,(R Z1011 u24 24),(R (R Z1760 u97 97) u106 106),Z2738⟩,⟨⟨Z398,Z3699,Z398,Z398⟩,(R Z1172 u24 24),Z2068,(R Z2970 u57 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3255,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z681,Z3910,Z681,Z681⟩,(R u89 Z1380 89),Z2369⟩,⟨⟨Z188,Z3418,Z188,Z188⟩,Z895,(R Z1576 u32 32),(R u49 Z2586 49)⟩,⟨⟨Z300,Z3561,Z300,Z300⟩,Z1045,(R u44 Z1820 44),(R u39 Z2790 39)⟩,⟨⟨Z478,Z3765,Z478,Z478⟩,Z1196,(R u44 (R u41 Z2118 41) 44),(R Z3025 u57 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3298,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z721 u94 94),(R u96 Z1427 96),(R u109 Z2411 109)⟩,⟨⟨(R u65 Z225 65),Z3447,(R u65 Z225 65),(R u65 Z225 65)⟩,Z927,(R u96 Z1638 96),Z2637⟩,⟨⟨(R u39 Z320 39),Z3609,(R u39 Z320 39),(R u39 Z320 39)⟩,(R Z1091 u81 81),(R u109 Z1905 109),Z2817⟩,⟨⟨(R Z536 u9 9),Z3826,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u96 Z1241 96),(R u41 Z2186 41),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨⟨Z146,Z3319,Z146,Z146⟩,Z767,(R u25 Z1459 25),Z2485⟩,⟨⟨Z259,Z3495,Z259,Z259⟩,(R Z962 u17 17),Z1723,(R u49 Z2688 49)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3663,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1127,(R Z1973 u118 118),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z593,Z3857,Z593,Z593⟩,(R u25 Z1289 25),(R u44 Z2243 44),Z3163⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3230,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z652,Z3884,Z652,Z652⟩,(R u25 Z1352 25),Z2345⟩,⟨⟨Z176,Z3357,Z176,Z176⟩,(R u96 Z815 96),(R Z1521 u32 32),(R u49 Z2531 49)⟩,⟨⟨Z288,Z3534,Z288,Z288⟩,Z1017,(R u39 Z1770 39),Z2745⟩,⟨⟨Z402,Z3706,Z402,Z402⟩,Z1177,Z2072,Z2990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3259,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z693 u16 16),Z3916,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1392,(R Z2381 u106 106)⟩,⟨⟨Z194,Z3427,Z194,Z194⟩,Z899,(R u96 Z1584 96),(R u49 Z2590 49)⟩,⟨⟨Z305,Z3570,Z305,Z305⟩,(R Z1065 u17 17),(R Z1841 u40 40),Z2794⟩,⟨⟨Z496,Z3773,Z496,Z496⟩,Z1228,(R u41 Z2122 41),Z3043⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3302,(R u65 Z115 65),(R u65 Z115 65)⟩,Z737,(R u96 Z1433 96),(R (R Z2433 u103 103) u107 107)⟩,⟨⟨(R u65 Z232 65),Z3455,(R u65 Z232 65),(R u65 Z232 65)⟩,Z936,(R u96 Z1642 96),Z2641⟩,⟨⟨Z332,Z3620,Z332,Z332⟩,Z1102,Z1924,Z2828⟩,⟨⟨Z546,Z3830,Z546,Z546⟩,(R u96 Z1245 96),(R u44 Z2231 44),Z3107⟩⟩,⟨⟨⟨Z151,Z3323,Z151,Z151⟩,Z772,(R u25 Z1466 25),(R u49 Z2491 49)⟩,⟨⟨Z263,Z3503,Z263,Z263⟩,Z970,Z1728,(R u49 Z2698 49)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3670,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R (R Z1146 u94 94) u118 118),(R u39 Z1989 39),Z2876⟩,⟨⟨Z603,Z3864,Z603,Z603⟩,(R u25 Z1294 25),(R u109 (R u105 Z2307 105) 109),Z3168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3234 u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u109 Z659 109),Z3896,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u25 Z1356 25),Z2349⟩,⟨⟨Z180,Z3392,Z180,Z180⟩,(R u96 Z819 96),Z1567,(R u113 Z2557 113)⟩,⟨⟨Z292,Z3540,Z292,Z292⟩,Z1036,Z1774,Z2749⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,Z1184,Z2076,Z2999⟩⟩,⟨⟨⟨Z87,Z3263,Z87,Z87⟩,(R Z697 u16 16),Z1404,Z2389⟩,⟨⟨(R u1 Z201 1),Z3433,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z906 u17 17),(R u96 Z1588 96),(R u113 Z2613 113)⟩,⟨⟨(R u39 Z309 39),Z3582,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1071,(R (R Z1869 u108 108) u116 116),(R u39 Z2801 39)⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3782,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,Z1233,(R u44 (R u41 Z2171 41) 44),Z3056⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z3306 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z747 u16 16),(R u96 Z1439 96),Z2463⟩,⟨⟨Z247,Z3462,Z247,Z247⟩,Z944,(R u96 Z1652 96),Z2646⟩,⟨⟨(R Z348 u103 103),Z3639,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1114,(R Z1946 u40 40),(R Z2837 u103 103)⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3843,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,(R u25 Z1257 25),(R u44 Z2235 44),(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z155,Z3327,Z155,Z155⟩,Z776,(R u89 Z1486 89),(R u113 Z2507 113)⟩,⟨⟨Z267,Z3510,Z267,Z267⟩,Z981,Z1732,(R u113 Z2718 113)⟩,⟨⟨Z389,Z3677,Z389,Z389⟩,Z1160,(R u39 Z1993 39),(R (R Z2889 u116 116) u118 118)⟩,⟨⟨(R Z614 u108 108),Z3869,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u25 Z1298 25),(R u109 (R u105 Z2314 105) 109),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3240,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z676,Z3902,Z676,Z676⟩,(R u89 Z1369 89),(R u109 Z2359 109)⟩,⟨⟨Z184,Z3397,Z184,Z184⟩,(R u96 Z823 96),Z1571,(R u49 Z2576 49)⟩,⟨⟨Z296,Z3555,Z296,Z296⟩,(R Z1040 u116 116),(R Z1789 u33 33),Z2753⟩,⟨⟨Z473,Z3761,Z473,Z473⟩,Z1189,(R Z2080 u103 103),Z3008⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u96 Z3294 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z706,Z1414,(R u39 Z2399 39)⟩,⟨⟨(R u1 Z212 1),Z3439,(R u1 Z212 1),(R u1 Z212 1)⟩,Z921,Z1596,(R Z2626 u116 116)⟩,⟨⟨(R u39 Z316 39),Z3601,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1078,(R u39 Z1875 39),Z2805⟩,⟨⟨Z518,Z3794,Z518,Z518⟩,Z1237,(R u41 Z2182 41),(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z3310 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z752,(R u25 Z1448 25),Z2481⟩,⟨⟨Z255,Z3467,Z255,Z255⟩,Z954,(R u96 (R Z1656 u94 94) 96),Z2681⟩,⟨⟨(R Z352 u103 103),Z3647,(R Z352 u103 103),(R Z352 u103 103)⟩,(R Z1119 u24 24),Z1963,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u44 Z574 44),Z3853,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u89 Z1273 89),(R u44 Z2239 44),(R u109 Z3141 109)⟩⟩,⟨⟨⟨Z160,Z3332,Z160,Z160⟩,Z807,(R Z1497 u94 94),(R u49 Z2523 49)⟩,⟨⟨Z277,Z3522,Z277,Z277⟩,Z993,Z1750,(R u113 Z2725 113)⟩,⟨⟨Z394,Z3684,Z394,Z394⟩,Z1166,(R (R u39 Z2001 39) u40 40),Z2957⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,(R u89 Z1318 89),(R u109 (R u105 Z2321 105) 109),(R (R Z3206 u94 94) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)
