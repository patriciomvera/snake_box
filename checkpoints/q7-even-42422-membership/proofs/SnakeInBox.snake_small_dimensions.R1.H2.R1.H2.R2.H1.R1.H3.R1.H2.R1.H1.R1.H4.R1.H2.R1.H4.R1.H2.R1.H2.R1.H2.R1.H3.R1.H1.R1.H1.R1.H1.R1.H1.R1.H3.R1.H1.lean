import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s691568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13134604257418382180388) (lf 57349) (lf 57349)) (node (lf 84628054252196339615170568) (lf 3211529) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 4094074901) (lf 12249124496039062568972)) (node (node (lf 22541666230281) (lf 1126030764498567338) (lf 22541666230281) (lf 22541666230281)) (node (lf 121506572230797) (lf 3424553) (lf 121506572230797) (lf 121506572230797)) (lf 106115288703129) (lf 14564368581)) (node (node (lf 86321394720907) (lf 66528440279095) (lf 86321394720907) (lf 86321394720907)) (node (lf 56627600613383) (lf 3342667) (lf 56627600613383) (lf 56627600613383)) (lf 1564735) (lf 136903762026697)) (node (node (lf 7674638247921714299016) (lf 139104664395965) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 96768433094796) (lf 3539313) (lf 96768433094796) (lf 96768433094796)) (lf 1026932878649892996) (lf 121510330736797))) (node (node (node (lf 2483200005) (lf 2023655) (lf 2483200005) (lf 2483200005)) (node (lf 972878684850651272) (lf 3490065) (lf 972878684850651272) (lf 972878684850651272)) (lf 9002857885867424645268) (lf 5033746447)) (node (node (lf 92919001325701) (lf 7584210991) (lf 92919001325701) (lf 92919001325701)) (node (lf 52228882915343) (lf 3227955) (lf 52228882915343) (lf 52228882915343)) (lf 4094124059) (lf 6376054855)) (node (node (lf 7526974222789667537028) (lf 1693419988264583256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 22542605918217) (lf 3342675) (lf 22542605918217) (lf 22542605918217)) (lf 12953575607) (lf 8255168603)) (node (node (lf 86321931657349) (lf 1153058960071049406) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015240155307) (lf 3449251) (lf 105015240155307) (lf 105015240155307)) (lf 40136939708425) (lf 6376054815))) (node (node (node (lf 2617319431) (lf 16175112393) (lf 2617319431) (lf 2617319431)) (node (lf 102815008792731) (lf 3490073) (lf 102815008792731) (lf 102815008792731)) (lf 12819292327) (lf 132506252353741)) (node (node (lf 2885787659) (lf 202317723713644) (lf 2885787659) (lf 2885787659)) (node (lf 122606218076303) (lf 3211583) (lf 122606218076303) (lf 122606218076303)) (lf 12550758555) (lf 16577650839)) (node (node (lf 3154239495) (lf 9445854497302812229816) (lf 3154239495) (lf 3154239495)) (node (lf 11342749833) (lf 3293535) (lf 11342749833) (lf 11342749833)) (lf 1441187619047702584) (lf 9224371956933029609626)) (node (node (lf 30238650343447) (lf 141304224751841) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686383) (lf 3539325) (lf 16174686383) (lf 16174686383)) (lf 119310502109321) (lf 193520556818520))) (node (node (node (lf 13355901063) (lf 7449976939) (lf 13355901063) (lf 13355901063)) (node (lf 51129237069837) (lf 3440927) (lf 51129237069837) (lf 51129237069837)) (lf 66524816023605) (lf 1794261)) (node (node (lf 13624369291) (lf 13724918087123332661300) (lf 13624369291) (lf 13624369291)) (node (lf 1315106070263537668) (lf 3293509) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 106115557187741) (lf 53332287234073)) (node (node (lf 1224988445433233416) (lf 1135045110511911098) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 15772115115) (lf 3391845) (lf 15772115115) (lf 15772115115)) (lf 46734412161093) (lf 68725718556701)) (node (node (lf 963857191877664902) (lf 3260675) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607889) (lf 129206375243915) (lf 1153045214430691536)))) (node (node (node (node (lf 1106053) (lf 16443547845) (lf 1106053) (lf 1106053)) (node (lf 101715094462613) (lf 3391755) (lf 101715094462613) (lf 101715094462613)) (lf 7852171285) (lf 114912724082829)) (node (node (lf 79790579942186610048679940) (lf 68727060930661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 121508719730837) (lf 3244331) (lf 121508719730837) (lf 121508719730837)) (lf 136901614280857) (lf 16443482325)) (node (node (lf 112710479093899) (lf 16712130791) (lf 112710479093899) (lf 112710479093899)) (node (lf 10847144912192706764806) (lf 3539277) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 35738356211743) (lf 123709622395033)) (node (node (lf 1220629) (lf 1153060609606779068) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 3277173) (lf 1433647) (lf 1433647)) (lf 5839069255) (lf 8265136760400524181660))) (node (node (node (lf 10000343173) (lf 16040911047) (lf 10000343173) (lf 10000343173)) (node (lf 50029859676187) (lf 3227925) (lf 50029859676187) (lf 50029859676187)) (lf 3825655831) (lf 7449862215)) (node (node (lf 110511187435657) (lf 16175194347) (lf 110511187435657) (lf 110511187435657)) (node (lf 52231030431767) (lf 3391797) (lf 52231030431767) (lf 52231030431767)) (lf 8254906427) (lf 5839052823)) (node (node (lf 1140973579) (lf 1693419988264353848) (lf 1140973579) (lf 1140973579)) (node (lf 1333088032240467976) (lf 3424599) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 105015911243935) (lf 8255135771)) (node (node (lf 117108257235077) (lf 1126035162746568894) (lf 117108257235077) (lf 117108257235077)) (node (lf 96218744414351) (lf 3187075) (lf 96218744414351) (lf 96218744414351)) (lf 12101460469257547055112) (lf 15101321431))) (node (node (node (lf 4764852231) (lf 15369576617) (lf 4764852231) (lf 4764852231)) (node (lf 120409073885339) (lf 3244315) (lf 120409073885339) (lf 120409073885339)) (lf 16577388711) (lf 123709085524113)) (node (node (lf 2885902347) (lf 16175194289) (lf 2885902347) (lf 2885902347)) (node (lf 122608365592719) (lf 3326271) (lf 122608365592719) (lf 122608365592719)) (lf 1548349) (lf 66526963769431)) (node (node (lf 87420906365063) (lf 68727731871803) (lf 87420906365063) (lf 87420906365063)) (node (lf 6789194545579406164104) (lf 3408225) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421873) (lf 53332555816989)) (node (node (lf 47832447049751) (lf 141304224555201) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783057) (lf 1277980) (lf 106114751783057) (lf 106114751783057)) (lf 7969930299079227113608) (lf 123710025179345))) (node (node (node (lf 13745036271623) (lf 8255299691) (lf 13745036271623) (lf 13745036271623)) (node (lf 51131384569877) (lf 3178789) (lf 51131384569877) (lf 51131384569877)) (lf 35737953443865) (lf 6241853525)) (node (node (lf 15944059559947) (lf 139104933028021) (lf 15944059559947) (lf 15944059559947)) (node (lf 99517145063557) (lf 3293511) (lf 99517145063557) (lf 99517145063557)) (lf 139100906021021) (lf 103971162662587912732344344)) (node (node (lf 149534722342920) (lf 68727329366109) (lf 149534722342920) (lf 149534722342920)) (node (lf 129204361715851) (lf 3244397) (lf 129204361715851) (lf 129204361715851)) (lf 55531042086981) (lf 139103322218715)) (node (node (lf 13745439023113) (lf 3326211) (lf 13745439023113) (lf 13745439023113)) (lf 483383) (lf 1679437) (lf 194620672491620)))) (node (node (node (node (lf 1089541) (lf 7986864231) (lf 1089541) (lf 1089541)) (node (lf 119309428007063) (lf 3244301) (lf 119309428007063) (lf 119309428007063)) (lf 12416622741) (lf 990906280989769924)) (node (node (lf 92918464454791) (lf 13429788193594314408036) (lf 92918464454791) (lf 92918464454791)) (node (lf 990895282651873420) (lf 3359023) (lf 990895282651873420) (lf 990895282651873420)) (lf 136901614182553) (lf 16443416725)) (node (node (lf 112709673787525) (lf 136905775308983) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005338443943) (lf 3457359) (lf 127005338443943) (lf 127005338443943)) (lf 11732417495893935570990) (lf 8265118743802991411352)) (node (node (lf 46730922074117) (lf 17249001663) (lf 46730922074117) (lf 46730922074117)) (node (lf 61026049777679) (lf 3211639) (lf 61026049777679) (lf 61026049777679)) (lf 12027736550504451858438) (lf 9298167940976408625308))) (node (node (node (lf 11074117765) (lf 15503777959) (lf 11074117765) (lf 11074117765)) (node (lf 32437673615371) (lf 3162391) (lf 32437673615371) (lf 32437673615371)) (lf 7986470967) (lf 1504262754990112838)) (node (node (lf 7379382255801213173892) (lf 16175194287) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10551960982613777399830) (lf 3211577) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 94905178124558541550600218) (lf 14564384967)) (node (node (lf 25840603766799) (lf 16712130777) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716168335525) (lf 3342681) (lf 101716168335525) (lf 101716168335525)) (lf 12819292335) (lf 16846135515)) (node (node (lf 117110136283269) (lf 17249050817) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959783715651750) (lf 3309947) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477229061188648968) (lf 14967038111))) (node (node (node (lf 79187223900077411688054791) (lf 16711753897) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 981871590655615114) (lf 3375389) (lf 981871590655615114) (lf 981871590655615114)) (lf 35737953558569) (lf 1008921229187940496)) (node (node (lf 9597722763) (lf 16174948529) (lf 9597722763) (lf 9597722763)) (node (lf 999903581552459918) (lf 3440961) (lf 999903581552459918) (lf 999903581552459918)) (lf 35738221977629) (lf 66526426882073)) (node (node (lf 96217938911367) (lf 16980599019) (lf 96217938911367) (lf 96217938911367)) (node (lf 58827026554891) (lf 3514795) (lf 58827026554891) (lf 58827026554891)) (lf 141300197695665) (lf 53332555767885)) (node (node (lf 100615985504407) (lf 141303419248833) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879653521) (lf 1572928) (lf 11879653521) (lf 11879653521)) (lf 5167996939) (lf 141302345474265))) (node (node (node (lf 40133852209159) (lf 7181262891) (lf 40133852209159) (lf 40133852209159)) (node (lf 10478164998020038606868) (lf 3326245) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 94300641405253634983526424) (lf 6241820741)) (node (node (lf 42332338626565) (lf 139104664461493) (lf 42332338626565) (lf 42332338626565)) (node (lf 15369281669) (lf 3424585) (lf 15369281669) (lf 15369281669)) (lf 12953559197) (lf 136904298930391)) (node (node (lf 97316511015049) (lf 14020088513050675347548) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879669901) (lf 3285391) (lf 11879669901) (lf 11879669901)) (lf 11953940565911115702276) (lf 139103053766813)) (node (node (lf 48932092846103) (lf 3482023) (lf 48932092846103) (lf 48932092846103)) (lf 1532087) (lf 51132458688525) (lf 15705358564)))) (node (node (node (node (lf 4630585349) (lf 7986798631) (lf 4630585349) (lf 4630585349)) (node (lf 972861642219094152) (lf 3375377) (lf 972861642219094152) (lf 972861642219094152)) (lf 16443220149) (lf 990904631520952460)) (node (node (lf 110512261111943) (lf 7584211051) (lf 110512261111943) (lf 110512261111943)) (node (lf 17044242358287) (lf 3506479) (lf 17044242358287) (lf 17044242358287)) (lf 9150418326558640242840) (lf 5973401671)) (node (node (lf 10537246853) (lf 1117028512710705334) (lf 10537246853) (lf 10537246853)) (node (lf 127005338427527) (lf 3195219) (lf 127005338427527) (lf 127005338427527)) (lf 106115691405471) (lf 6241869899)) (node (node (lf 10182836931263069331460) (lf 16846282975) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11142328842320922066958) (lf 3309943) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 126457260597382) (lf 6510338135))) (node (node (node (lf 7231862348606289805445) (lf 16711999689) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10404368998033204142090) (lf 3326231) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 12819308727) (lf 1504262754990080014)) (node (node (lf 7379454317793767399556) (lf 1974385) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 87421577519247) (lf 3195197) (lf 87421577519247) (lf 87421577519247)) (lf 16845873339) (lf 16577716439)) (node (node (lf 2080497675) (lf 16712114361) (lf 2080497675) (lf 2080497675)) (node (lf 12416524455) (lf 3539291) (lf 12416524455) (lf 12416524455)) (lf 1581121) (lf 14967070875)) (node (node (lf 954862087250813060) (lf 17248952545) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8781505959233624260750) (lf 3416479) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 114912455614601) (lf 1585320401457348696))) (node (node (node (lf 10134610055) (lf 1117019166727536808) (lf 10134610055) (lf 10134610055)) (node (lf 15944730714125) (lf 3490077) (lf 15944730714125) (lf 15944730714125)) (lf 66524279136297) (lf 745557)) (node (node (lf 10403045515) (lf 68727597867093) (lf 10403045515) (lf 10403045515)) (node (lf 29139809902597) (lf 3547567) (lf 29139809902597) (lf 29139809902597)) (lf 11658900736126696767540) (lf 66526426865737)) (node (node (lf 783713206245908614) (lf 139105067032763) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12550791339) (lf 3228003) (lf 12550791339) (lf 12550791339)) (lf 1153027620231151792) (lf 53332555702301)) (node (node (lf 118209782161559) (lf 3195139) (lf 118209782161559) (lf 118209782161559)) (node (lf 16174686353) (lf 1966192) (lf 16174686353) (lf 16174686353)) (lf 6107521035) (lf 1013431976714764496))) (node (node (node (lf 40133315338245) (lf 16040943787) (lf 40133315338245) (lf 40133315338245)) (node (lf 86322065875085) (lf 3309863) (lf 86322065875085) (lf 86322065875085)) (lf 101717107875993) (lf 5704818709)) (node (node (lf 81000833945388945089052676) (lf 1117027413064843444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 25841275035655) (lf 3162443) (lf 25841275035655) (lf 25841275035655)) (lf 16980091061) (lf 136903762043033)) (node (node (lf 114910844559501) (lf 14020088509751603462204) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685025421) (lf 3441009) (lf 12685025421) (lf 12685025421)) (lf 117111478853765) (lf 139103322218701)) (node (node (lf 48932092846089) (lf 3383707) (lf 48932092846089) (lf 48932092846089)) (lf 3825639461) (lf 59928551661581) (lf 7315693605))))) (node (node (node (node (node (lf 90117) (lf 2007269) (lf 90117) (lf 90117)) (node (lf 10330573028832560988168) (lf 3293449) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 7852236853) (lf 12249124504285601153036)) (node (node (lf 40133852274697) (lf 68727060930667) (lf 40133852274697) (lf 40133852274697)) (node (lf 121508719730843) (lf 3457321) (lf 121508719730843) (lf 121508719730843)) (lf 136902151184565) (lf 16443449557)) (node (node (lf 9731940491) (lf 66528440148023) (lf 9731940491) (lf 9731940491)) (node (lf 56628540203047) (lf 3391821) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244527) (lf 119311307448473)) (node (node (lf 936845489248256140) (lf 1153060609606975708) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103365905563788) (lf 3178869) (lf 103365905563788) (lf 103365905563788)) (lf 1026937276696404100) (lf 139103053717661))) (node (node (node (lf 4630683653) (lf 1892551) (lf 4630683653) (lf 4630683653)) (node (lf 1269787) (lf 3522833) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 7449862219)) (node (node (lf 110511187370117) (lf 7449960495) (lf 110511187370117) (lf 110511187370117)) (node (lf 52231030431771) (lf 3277107) (lf 52231030431771) (lf 52231030431771)) (lf 8254890043) (lf 7986733143)) (node (node (lf 1171471) (lf 1693419988264583224) (lf 1171471) (lf 1171471)) (node (lf 31338833174537) (lf 3391829) (lf 31338833174537) (lf 31338833174537)) (lf 106115691307167) (lf 6376087579)) (node (node (lf 99516339658901) (lf 1153058960070918334) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524510351) (lf 3473785) (lf 97318524510351) (lf 97318524510351)) (lf 48933166964745) (lf 12913153249393756520478))) (node (node (node (lf 4764803079) (lf 16175112361) (lf 4764803079) (lf 4764803079)) (node (lf 120407194837147) (lf 3522841) (lf 120407194837147) (lf 120407194837147)) (lf 12819292311) (lf 123709085556881)) (node (node (lf 5033271307) (lf 24696987758) (lf 5033271307) (lf 5033271307)) (node (lf 122608365592731) (lf 3244351) (lf 122608365592731) (lf 122608365592731)) (lf 16845856939) (lf 9076798002144061472918)) (node (node (lf 3154370575) (lf 2056315) (lf 3154370575) (lf 3154370575)) (node (lf 12416589993) (lf 3318163) (lf 12416589993) (lf 12416589993)) (lf 175926223028284) (lf 1810525)) (node (node (lf 47830836387863) (lf 141304224751809) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 3383707) (lf 106114751783081) (lf 106114751783081)) (lf 13490495625) (lf 193520556802136))) (node (node (node (lf 13356032135) (lf 8255283307) (lf 13356032135) (lf 13356032135)) (node (lf 51131384569883) (lf 3473695) (lf 51131384569883) (lf 51131384569883)) (lf 31339638497305) (lf 1794263)) (node (node (lf 13624500363) (lf 13724936101521842143284) (lf 13624500363) (lf 13624500363)) (node (lf 12148088997) (lf 3342661) (lf 12148088997) (lf 12148088997)) (lf 139101174472891) (lf 66526963769369)) (node (node (lf 1224988445433233416) (lf 2072701) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 15771984011) (lf 3424615) (lf 15771984011) (lf 15771984011)) (lf 55530505183301) (lf 68725718491165)) (node (node (lf 963870386017198214) (lf 3285391) (lf 963870386017198214) (lf 963870386017198214)) (lf 8855301943827497287824) (lf 119860459298954) (lf 843877)))) (node (node (node (node (lf 1138821) (lf 16443547813) (lf 1138821) (lf 1138821)) (node (lf 119307280507029) (lf 3457291) (lf 119307280507029) (lf 119307280507029)) (lf 93091568025198314593222676) (lf 121509793849485)) (node (node (lf 79791760533807327459983364) (lf 62129722662989) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 846763051944411276) (lf 3260715) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115288604825) (lf 14832803989)) (node (node (lf 13758472331) (lf 16712130775) (lf 13758472331) (lf 13758472331)) (node (lf 10847144912193109417990) (lf 3359055) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738356146207) (lf 136904298930329)) (node (node (lf 15944596496389) (lf 1139548161054572732) (lf 15944596496389) (lf 15944596496389)) (node (lf 61027123585067) (lf 3309941) (lf 61027123585067) (lf 61027123585067)) (lf 6912811079) (lf 9298167940976811344028))) (node (node (node (lf 11074084997) (lf 16040911015) (lf 11074084997) (lf 11074084997)) (node (lf 32437539397643) (lf 3277077) (lf 32437539397643) (lf 32437539397643)) (lf 7986421815) (lf 6375923727)) (node (node (lf 110512261177481) (lf 132507192090799) (lf 110512261177481) (lf 110512261177481)) (node (lf 52231030431759) (lf 3473717) (lf 52231030431759) (lf 52231030431759)) (lf 3959775259) (lf 7986667543)) (node (node (lf 17043571204103) (lf 1693419988130136120) (lf 17043571204103) (lf 17043571204103)) (node (lf 10920724715757726105608) (lf 3178841) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12819325103) (lf 104576584825608357357895706)) (node (node (lf 117110136316053) (lf 17249050873) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403384971431) (lf 3219847) (lf 131403384971431) (lf 131403384971431)) (lf 1477220814650114056) (lf 123710025162911))) (node (node (node (lf 2617434119) (lf 16712081609) (lf 2617434119) (lf 2617434119)) (node (lf 102815008776331) (lf 3277083) (lf 102815008776331) (lf 102815008776331)) (lf 16577388695) (lf 132505178546321)) (node (node (lf 5033385995) (lf 141303419363537) (lf 5033385995) (lf 5033385995)) (node (lf 855771350710796430) (lf 3350935) (lf 855771350710796430) (lf 855771350710796430)) (lf 35738222026781) (lf 53332287348761)) (node (node (lf 96216999387271) (lf 67627146502203) (lf 96216999387271) (lf 96216999387271)) (node (lf 1400875) (lf 3440993) (lf 1400875) (lf 1400875)) (lf 106115691389105) (lf 68725718605901)) (node (node (lf 10256777044238889312262) (lf 141303956250849) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 132504104607919) (lf 1294366) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 141302345490649))) (node (node (node (lf 22541129293831) (lf 7449960523) (lf 22541129293831) (lf 22541129293831)) (node (lf 51131384569869) (lf 3195173) (lf 51131384569869) (lf 51131384569869)) (lf 66524816023593) (lf 5973385285)) (node (node (lf 42332338626571) (lf 136905641205973) (lf 42332338626571) (lf 42332338626571)) (node (lf 125906229469349) (lf 3342663) (lf 125906229469349) (lf 125906229469349)) (lf 12953559221) (lf 103972048137830297584173080)) (node (node (lf 149534722326536) (lf 68727329366077) (lf 149534722326536) (lf 149534722326536)) (node (lf 1053944579064422538) (lf 3260781) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 55530505150469) (lf 123709890977949)) (node (node (lf 31337759301653) (lf 3350935) (lf 31337759301653) (lf 31337759301653)) (lf 168229171806260) (lf 59928551710789) (lf 1892581)))) (node (node (node (node (lf 872488965) (lf 7449927751) (lf 872488965) (lf 872488965)) (node (lf 101715094446217) (lf 3260685) (lf 101715094446217) (lf 101715094446217)) (lf 16443187381) (lf 8117504253868195217548)) (node (node (lf 110510650499207) (lf 13429734148749317144652) (lf 110510650499207) (lf 110510650499207)) (node (lf 8117414155484147122316) (lf 3408175) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084382990303170461848) (lf 9003002018649834291348)) (node (node (lf 10537279629) (lf 16577781975) (lf 10537279629) (lf 10537279629)) (node (lf 100616656707719) (lf 3490127) (lf 100616656707719) (lf 100616656707719)) (lf 11732417495893935570974) (lf 9150562459341049888920)) (node (node (lf 46732801155093) (lf 17248936159) (lf 46732801155093) (lf 46732801155093)) (node (lf 61027123585039) (lf 3228023) (lf 61027123585039) (lf 61027123585039)) (lf 127008023060679) (lf 1826911))) (node (node (node (lf 11074183301) (lf 16712081639) (lf 11074183301) (lf 11074183301)) (node (lf 50029859659787) (lf 3211543) (lf 50029859659787) (lf 50029859659787)) (lf 3691307031) (lf 1504253957554880526)) (node (node (lf 7379454313395251101828) (lf 16040943791) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10551960982613777399822) (lf 3309881) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12819341499) (lf 16577667287)) (node (node (lf 2080514063) (lf 16712130745) (lf 2080514063) (lf 2080514063)) (node (lf 92919941079177) (lf 3359067) (lf 92919941079177) (lf 92919941079177)) (lf 12819292319) (lf 14832853147)) (node (node (lf 810733705035423876) (lf 17249018097) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8781442908838841073806) (lf 3342715) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 13490512069) (lf 1008928926708973726))) (node (node (node (lf 9597689991) (lf 1117024664420122824) (lf 9597689991) (lf 9597689991)) (node (lf 981886983818403978) (lf 3391773) (lf 981886983818403978) (lf 981886983818403978)) (lf 35737953558553) (lf 1080978823225868432)) (node (node (lf 10403029131) (lf 1153054011731607728) (lf 10403029131) (lf 10403029131)) (node (lf 999903581552427150) (lf 3473729) (lf 999903581552427150) (lf 999903581552427150)) (lf 68723839311925) (lf 53332287332425)) (node (node (lf 711647915559436422) (lf 16980599003) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1342104577880973322) (lf 3539297) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 869299194305118384) (lf 68725987057749)) (node (node (lf 118208171548823) (lf 9482761497348356702400) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686377) (lf 1638472) (lf 16174686377) (lf 16174686377)) (lf 50032947060747) (lf 141302345474257))) (node (node (node (lf 40134925950983) (lf 109412288176133265261412394) (lf 40134925950983) (lf 40134925950983)) (node (lf 10478164998020038606860) (lf 3162407) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 106115288719529) (lf 7852499029)) (node (node (lf 42333143965709) (lf 139104664330421) (lf 42333143965709) (lf 42333143965709)) (node (lf 1026919682362613892) (lf 3457353) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16980123837) (lf 123709622509721)) (node (node (lf 114908697059465) (lf 14020088513050675347516) (lf 114908697059465) (lf 114908697059465)) (node (lf 12684976293) (lf 3342703) (lf 12684976293) (lf 12684976293)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 31337759285257) (lf 3514795) (lf 31337759285257) (lf 31337759285257)) (lf 12483739828) (lf 59928551710733) (lf 1876069)))) (node (node (node (node (lf 1409392645) (lf 6912794663) (lf 1409392645) (lf 1409392645)) (node (lf 972878684850667668) (lf 3408145) (lf 972878684850667668) (lf 972878684850667668)) (lf 12148056213) (lf 990906280989720716)) (node (node (lf 84122371432581) (lf 62129856929839) (lf 84122371432581) (lf 84122371432581)) (node (lf 34636696870935) (lf 3522863) (lf 34636696870935) (lf 34636696870935)) (lf 1531963) (lf 7986683991)) (node (node (lf 112710479093893) (lf 2039929) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981128999046) (lf 3227987) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12953575611) (lf 8255152219)) (node (node (lf 10182981046451145187332) (lf 16846151871) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11142328850567594852366) (lf 3342711) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 126458200121478) (lf 53332690001951))) (node (node (node (lf 1105927) (lf 16711999657) (lf 1105927) (lf 1105927)) (node (lf 10404369013426366930954) (lf 3375385) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12416639143) (lf 123709085556937)) (node (node (lf 1138699) (lf 202317723713644) (lf 1138699) (lf 1138699)) (node (lf 105014032031895) (lf 3244349) (lf 105014032031895) (lf 105014032031895)) (lf 12819325099) (lf 14967038103)) (node (node (lf 3154239499) (lf 136905641107641) (lf 3154239499) (lf 3154239499)) (node (lf 11342766217) (lf 3178845) (lf 11342766217) (lf 11342766217)) (lf 35738356260921) (lf 16846119115)) (node (node (lf 954862087519248516) (lf 17248952513) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11879702697) (lf 3441021) (lf 11879702697) (lf 11879702697)) (lf 119311039013061) (lf 1585320401457348696))) (node (node (node (lf 11208351879) (lf 1117024664419893416) (lf 11208351879) (lf 11208351879)) (node (lf 33537051025429) (lf 3522845) (lf 33537051025429) (lf 33537051025429)) (lf 66524279136281) (lf 745559)) (node (node (lf 11476787339) (lf 68727597867061) (lf 11476787339) (lf 11476787339)) (node (lf 55528894308389) (lf 3178821) (lf 55528894308389) (lf 55528894308389)) (lf 11658900736126696767516) (lf 48933972287513)) (node (node (lf 783713206178758790) (lf 16846250203) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11745452171) (lf 3260771) (lf 11745452171) (lf 11745452171)) (lf 1153027620231119024) (lf 68725987057693)) (node (node (lf 100615985488007) (lf 3219847) (lf 100615985488007) (lf 100615985488007)) (node (lf 106114751733905) (lf 2031736) (lf 106114751733905) (lf 106114751733905)) (lf 12175328519691929477130) (lf 1153045214564942040))) (node (node (node (lf 22541666164741) (lf 16846250187) (lf 22541666164741) (lf 22541666164741)) (node (lf 103914386186389) (lf 3326247) (lf 103914386186389) (lf 103914386186389)) (lf 136901614297257) (lf 7852433429)) (node (node (lf 9887797105876965343236) (lf 1135041811574325428) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 56628003282983) (lf 3244363) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 123709622493385)) (node (node (lf 114910844559497) (lf 139105067245789) (lf 114910844559497) (lf 114910844559497)) (node (lf 12684927117) (lf 3457393) (lf 12684927117) (lf 12684927117)) (lf 117111747289221) (lf 123709890863261)) (node (node (lf 10330428896601853558792) (lf 3424519) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825639445) (lf 59929625468941) (lf 7852564549))))) (node (node (node (node (node (lf 90119) (lf 1876165) (lf 90119) (lf 90119)) (node (lf 10330573028832560971784) (lf 3326217) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 3557072917) (lf 12249124504285601103884)) (node (node (lf 40134926016521) (lf 62129722712141) (lf 40134926016521) (lf 40134926016521)) (node (lf 103914386137229) (lf 3506473) (lf 103914386137229) (lf 103914386137229)) (lf 101716973658265) (lf 14564368533)) (node (node (lf 112709673787531) (lf 1684412239321022518) (lf 112709673787531) (lf 112709673787531)) (node (lf 56628003266567) (lf 3457357) (lf 56628003266567) (lf 56628003266567)) (lf 35738356244511) (lf 136903762026649)) (node (node (lf 936845489248256136) (lf 1153060609606975676) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 103365502861452) (lf 3195253) (lf 103365502861452) (lf 103365502861452)) (lf 1026937276964839556) (lf 139103053652125))) (node (node (node (lf 4630814725) (lf 1892519) (lf 4630814725) (lf 4630814725)) (node (lf 17044376608779) (lf 3178773) (lf 17044376608779) (lf 17044376608779)) (lf 4228325431) (lf 6375956495)) (node (node (lf 110512261111941) (lf 7449927727) (lf 110512261111941) (lf 110512261111941)) (node (lf 34636696838159) (lf 3309875) (lf 34636696838159) (lf 34636696838159)) (lf 4228341803) (lf 6376054807)) (node (node (lf 17043571204107) (lf 13872496543863466033208) (lf 17043571204107) (lf 17043571204107)) (node (lf 10920724715757726105608) (lf 3473749) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12953575599) (lf 8255135819)) (node (node (lf 117108525703317) (lf 1153058959534047422) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524477583) (lf 3506553) (lf 97318524477583) (lf 97318524477583)) (lf 48933166948361) (lf 15101321435))) (node (node (node (lf 1543626759) (lf 16711983305) (lf 1543626759) (lf 1543626759)) (node (lf 102814874558603) (lf 3162395) (lf 102814874558603) (lf 102814874558603)) (lf 16577454263) (lf 132505178579089)) (node (node (lf 1812062219) (lf 24696987756) (lf 1812062219) (lf 1812062219)) (node (lf 105014031999119) (lf 3277119) (lf 105014031999119) (lf 105014031999119)) (lf 16845856923) (lf 1777753)) (node (node (lf 87420906365067) (lf 68727732002907) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879653513) (lf 3342687) (lf 11879653513) (lf 11879653513)) (lf 175926223028280) (lf 53332555817037)) (node (node (lf 30238650327047) (lf 141304224686305) (lf 30238650327047) (lf 30238650327047)) (node (lf 97318524493969) (lf 1179664) (lf 97318524493969) (lf 97318524493969)) (lf 14564335817) (lf 123710025212113))) (node (node (node (lf 7305658333200028598407) (lf 7315742795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33537050976269) (lf 3490079) (lf 33537050976269) (lf 33537050976269)) (lf 66524279119913) (lf 14631485652)) (node (node (lf 7453250302387237781643) (lf 139104933028069) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11342749829) (lf 3211591) (lf 11342749829) (lf 11342749829)) (lf 12685107357) (lf 66526426767385)) (node (node (lf 1224988445433233416) (lf 68727732084797) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816082649227) (lf 3391851) (lf 102816082649227) (lf 102816082649227)) (lf 42336097181701) (lf 105181121517887267174711324)) (node (node (lf 963870386419851398) (lf 3293443) (lf 963870386419851398) (lf 963870386419851398)) (lf 450613) (lf 128656552321162) (lf 876645)))) (node (node (node (node (lf 1138823) (lf 15369543845) (lf 1138823) (lf 1138823)) (node (lf 101715094462601) (lf 3178765) (lf 101715094462601) (lf 101715094462601)) (lf 12685090997) (lf 114912724033677)) (node (node (lf 79791760605869319544422404) (lf 68727060930637) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 990878240020267148) (lf 3309867) (lf 990878240020267148) (lf 990878240020267148)) (lf 136902151184553) (lf 16443416773)) (node (node (lf 86321394720901) (lf 16712130743) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617059377319) (lf 3408207) (lf 100617059377319) (lf 100617059377319)) (lf 34638576082975) (lf 136903761928345)) (node (node (lf 29139004497941) (lf 1153060609204125884) (lf 29139004497941) (lf 29139004497941)) (node (lf 34637770711055) (lf 3342709) (lf 34637770711055) (lf 34637770711055)) (lf 4899528711) (lf 9298167940976811278492))) (node (node (node (lf 13221568645) (lf 16577781959) (lf 13221568645) (lf 13221568645)) (node (lf 50029725442059) (lf 3293461) (lf 50029725442059) (lf 50029725442059)) (lf 4228309031) (lf 7449665551)) (node (node (lf 110512261243017) (lf 16175194343) (lf 110512261243017) (lf 110512261243017)) (node (lf 10551816850382935736334) (lf 3522869) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 8254873643) (lf 103367511432038939215052822)) (node (node (lf 25839664226311) (lf 16712130805) (lf 25839664226311) (lf 25839664226311)) (node (lf 1333096278779019272) (lf 3211609) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 12819325087) (lf 14967087323)) (node (node (lf 99516339626117) (lf 17249050865) (lf 99516339626117) (lf 99516339626117)) (node (lf 131403384971407) (lf 3244411) (lf 131403384971407) (lf 131403384971407)) (lf 12101460469257547055112) (lf 15101321375))) (node (node (node (lf 4764917767) (lf 16712081577) (lf 4764917767) (lf 4764917767)) (node (lf 120407194820747) (lf 3293467) (lf 120407194820747) (lf 120407194820747)) (lf 9076653869361651826838) (lf 132506252353681)) (node (node (lf 5033517067) (lf 17248952529) (lf 5033517067) (lf 5033517067)) (node (lf 999886538786652302) (lf 3375425) (lf 999886538786652302) (lf 999886538786652302)) (lf 68723839311931) (lf 66526426882121)) (node (node (lf 96217938927759) (lf 1702428837122228282) (lf 96217938927759) (lf 96217938927759)) (node (lf 32438747488267) (lf 3473761) (lf 32438747488267) (lf 32438747488267)) (lf 141300197728441) (lf 51133398229021)) (node (node (lf 10256777044239291965446) (lf 141303956250817) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030849681) (lf 1376296) (lf 132503030849681) (lf 132503030849681)) (lf 6107537483) (lf 141302345490641))) (node (node (node (lf 40133315338247) (lf 7449960491) (lf 40133315338247) (lf 40133315338247)) (node (lf 10478020865789331144716) (lf 3260709) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 66524816023577) (lf 7852466261)) (node (node (lf 42333143932939) (lf 136905641074869) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148056197) (lf 3375433) (lf 12148056197) (lf 12148056197)) (lf 106115557138589) (lf 103972048106303450790821912)) (node (node (lf 79724190736521) (lf 68727329235005) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879669925) (lf 3244399) (lf 11879669925) (lf 11879669925)) (lf 11953868503918762827780) (lf 139103053766861)) (node (node (lf 48929945346069) (lf 3416479) (lf 48929945346069) (lf 48929945346069)) (lf 1499317) (lf 42336231399437) (lf 1925349)))) (node (node (node (node (lf 1409359877) (lf 7449927719) (lf 1409359877) (lf 1409359877)) (node (lf 119307280490633) (lf 3293453) (lf 119307280490633) (lf 119307280490633)) (lf 12685058213) (lf 936861435992506508)) (node (node (lf 92919001325703) (lf 13429788191944845590604) (lf 92919001325703) (lf 92919001325703)) (node (lf 990895282651824268) (lf 3440943) (lf 990895282651824268) (lf 990895282651824268)) (lf 9150449853405433594024) (lf 1761367)) (node (node (lf 112710479126669) (lf 16577781943) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875314855) (lf 3539279) (lf 127005875314855) (lf 127005875314855)) (lf 11732412989545260630046) (lf 1794139)) (node (node (lf 46731190509573) (lf 16846348511) (lf 46731190509573) (lf 46731190509573)) (node (lf 11142112669538808283150) (lf 3252619) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 118210990497927) (lf 6510338139))) (node (node (node (lf 13221666949) (lf 16175128777) (lf 13221666949) (lf 13221666949)) (node (lf 50031738740763) (lf 3277079) (lf 50031738740763) (lf 50031738740763)) (lf 7986405415) (lf 1504262753647902734)) (node (node (lf 7379454317793297612932) (lf 16040911023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10551960982613777367054) (lf 3391803) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12685107371) (lf 14564384919)) (node (node (lf 3154255887) (lf 141303956283609) (lf 3154255887) (lf 3154255887)) (node (lf 11342766245) (lf 3391835) (lf 11342766245) (lf 11342766245)) (lf 12819226783) (lf 14967070923)) (node (node (lf 954848893111279748) (lf 17249018081) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8781505959783715651726) (lf 3375485) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 119311039013063) (lf 1843297))) (node (node (node (lf 10134560903) (lf 1117024664420122792) (lf 10134560903) (lf 10134560903)) (node (lf 981886983952621706) (lf 3440925) (lf 981886983952621706) (lf 981886983952621706)) (lf 66524816023607) (lf 1080987069898621072)) (node (node (lf 11476770955) (lf 2007157) (lf 11476770955) (lf 11476770955)) (node (lf 8191210140077751713934) (lf 3506497) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723839311901) (lf 66526963769429)) (node (node (lf 783705509597364358) (lf 16980598971) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1342130966965370923) (lf 3162467) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 9445602264933595545776) (lf 53332555767837)) (node (node (lf 100615582834823) (lf 3162371) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953460881) (lf 1671244) (lf 12953460881) (lf 12953460881)) (lf 58829040082955) (lf 141302345441489))) (node (node (node (lf 13745036271621) (lf 16846282987) (lf 13745036271621) (lf 13745036271621)) (node (lf 85837127663780156267462668) (lf 3211559) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115288719513) (lf 6241820693)) (node (node (lf 42333143932933) (lf 1135043461982748884) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368103) (lf 3490121) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 136903762043081)) (node (node (lf 114910844559503) (lf 14020088513050675216444) (lf 114910844559503) (lf 114910844559503)) (node (lf 12684976269) (lf 3375473) (lf 12684976269) (lf 12684976269)) (lf 125907840344261) (lf 139103322218709)) (node (node (lf 48929945329673) (lf 3547567) (lf 48929945329673) (lf 48929945329673)) (lf 1482805) (lf 59929625468997) (lf 7852630117)))) (node (node (node (node (lf 2483134469) (lf 13208400242012120989734) (lf 2483134469) (lf 2483134469)) (node (lf 7969822186296669536392) (lf 3440913) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443154597) (lf 6375956551)) (node (node (lf 92918464454789) (lf 7584211047) (lf 92918464454789) (lf 92918464454789)) (node (lf 52228882915351) (lf 3162419) (lf 52228882915351) (lf 52228882915351)) (lf 4228358203) (lf 5973401623)) (node (node (lf 13758472325) (lf 66528440393785) (lf 13758472325) (lf 13758472325)) (node (lf 1035927981531652230) (lf 3277139) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691372719) (lf 6241869851)) (node (node (lf 10182981059645284720644) (lf 16040845503) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11142328850567594819598) (lf 3408249) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1646665) (lf 6510338079))) (node (node (node (lf 1006706695) (lf 15503794345) (lf 1006706695) (lf 1006706695)) (node (lf 10404369013426501148682) (lf 3424537) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 12416639127) (lf 132505178579145)) (node (node (lf 1006739467) (lf 202317723713644) (lf 1006739467) (lf 1006739467)) (node (lf 122606218076311) (lf 3309885) (lf 122606218076311) (lf 122606218076311)) (lf 12819325083) (lf 16577650887)) (node (node (lf 25840603750407) (lf 17249018073) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879653541) (lf 3244381) (lf 11879653541) (lf 11879653541)) (lf 1441187619047702584) (lf 14698504347)) (node (node (lf 1237015) (lf 17248821441) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 3473789) (lf 12953460911) (lf 12953460911)) (lf 14027399365) (lf 1585320401457348696))) (node (node (node (lf 13355835527) (lf 1117024664285675688) (lf 13355835527) (lf 13355835527)) (node (lf 51129237069845) (lf 3359007) (lf 51129237069845) (lf 51129237069845)) (lf 35737953542185) (lf 185823505596500)) (node (node (lf 13624270987) (lf 66528306044981) (lf 13624270987) (lf 13624270987)) (node (lf 55528088969221) (lf 3195205) (lf 55528088969221) (lf 55528088969221)) (lf 11658900734477227950108) (lf 66526426865689)) (node (node (lf 1187857) (lf 16846250171) (lf 1187857) (lf 1187857)) (node (lf 15772016811) (lf 3309923) (lf 15772016811) (lf 15772016811)) (lf 1153027620096901296) (lf 68725718556749)) (node (node (lf 118208171532423) (lf 3227907) (lf 118208171532423) (lf 118208171532423)) (node (lf 132504104607913) (lf 2064508) (lf 132504104607913) (lf 132504104607913)) (lf 129207314784459) (lf 1153045214564942032))) (node (node (node (lf 40133852209157) (lf 16846250155) (lf 40133852209157) (lf 40133852209157)) (node (lf 121506572230805) (lf 3375401) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297241) (lf 102762974726248130400518164)) (node (node (lf 9887797112474035109892) (lf 2023543) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 30239321546759) (lf 3260747) (lf 30239321546759) (lf 30239321546759)) (lf 16980091037) (lf 136904298930389)) (node (node (lf 792713258540826760) (lf 139105067245757) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 846773498378748044) (lf 3482023) (lf 846773498378748044) (lf 846773498378748044)) (lf 125907840311429) (lf 139103322218653)) (node (node (lf 10330573011789929414664) (lf 3457287) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7852204085) (lf 12249124504285601153092) (lf 7852564517))))) (node (node (node (node (node (lf 141837671120900) (lf 1876133) (lf 141837671120900) (lf 141837671120900)) (node (lf 84122774184073) (lf 3358987) (lf 84122774184073) (lf 84122774184073)) (lf 7852171301) (lf 121510062301387)) (node (node (lf 40134926082057) (lf 68726792478797) (lf 40134926082057) (lf 40134926082057)) (node (lf 121506572181645) (lf 3522857) (lf 121506572181645) (lf 121506572181645)) (lf 136901614280873) (lf 14832804037)) (node (node (lf 10537246859) (lf 1684411688424226870) (lf 10537246859) (lf 10537246859)) (node (lf 10847144912193109426215) (lf 3490125) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 35738356211759) (lf 136904298930377)) (node (node (lf 936845489248239752) (lf 9445872513900345000124) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103365905514636) (lf 3228021) (lf 103365905514636) (lf 103365905514636)) (lf 1630279) (lf 9298167940976811344076))) (node (node (node (lf 9463472261) (lf 16577847527) (lf 9463472261) (lf 9463472261)) (node (lf 32437673631771) (lf 3195157) (lf 32437673631771) (lf 32437673631771)) (lf 3825655847) (lf 7449698319)) (node (node (lf 92919001391241) (lf 13503521126143666995246) (lf 92919001391241) (lf 92919001391241)) (node (lf 52228882882575) (lf 3326259) (lf 52228882882575) (lf 52228882882575)) (lf 4228341787) (lf 7986667591)) (node (node (lf 25839664226315) (lf 13872496543863466033208) (lf 25839664226315) (lf 25839664226315)) (node (lf 1333096278779019300) (lf 3359063) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 12953575583) (lf 6107521051)) (node (node (lf 99516071190661) (lf 1153056760510791870) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015105904807) (lf 3539321) (lf 105015105904807) (lf 105015105904807)) (lf 1477229061188665412) (lf 123710025195679))) (node (node (node (lf 2617368583) (lf 16711983273) (lf 2617368583) (lf 2617368583)) (node (lf 120407060603019) (lf 3195163) (lf 120407060603019) (lf 120407060603019)) (lf 12282290327) (lf 132506252353737)) (node (node (lf 5033287691) (lf 16175194321) (lf 5033287691) (lf 5033287691)) (node (lf 122606218043535) (lf 3309887) (lf 122606218043535) (lf 122606218043535)) (lf 9224227824150619963546) (lf 53332287348809)) (node (node (lf 96216999387275) (lf 68727732002875) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416524425) (lf 3375457) (lf 12416524425) (lf 12416524425)) (lf 175926223011896) (lf 68725987057755)) (node (node (lf 47830836371463) (lf 141304224686273) (lf 47830836371463) (lf 47830836371463)) (node (lf 132503030849705) (lf 1245208) (lf 132503030849705) (lf 132503030849705)) (lf 14027399305) (lf 141302345490653))) (node (node (node (lf 1122313) (lf 7315742763) (lf 1122313) (lf 1122313)) (node (lf 51129237020685) (lf 3522847) (lf 51129237020685) (lf 51129237020685)) (lf 66524279119897) (lf 1744981)) (node (node (lf 1155085) (lf 139104933028053) (lf 1155085) (lf 1155085)) (node (lf 15369314469) (lf 3260743) (lf 15369314469) (lf 15369314469)) (lf 16980091067) (lf 103972048137830297584173128)) (node (node (lf 149534722342924) (lf 68727732019261) (lf 149534722342924) (lf 149534722342924)) (node (lf 129205167055019) (lf 3178861) (lf 129205167055019) (lf 129205167055019)) (lf 46734143692805) (lf 123709890977997)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (lf 483381) (lf 128657491845258) (lf 876647)))) (node (node (node (node (lf 9262121092) (lf 1892455) (lf 9262121092) (lf 9262121092)) (node (lf 119307280507017) (lf 3195149) (lf 119307280507017) (lf 119307280507017)) (lf 12416622757) (lf 121510062301325)) (node (node (lf 84122371432583) (lf 68726792429645) (lf 84122371432583) (lf 84122371432583)) (node (lf 990895282651873428) (lf 3326251) (lf 990895282651873428) (lf 990895282651873428)) (lf 136902151184537) (lf 14295802005)) (node (node (lf 9731940485) (lf 136905775440055) (lf 9731940485) (lf 9731940485)) (node (lf 96218610196615) (lf 3440975) (lf 96218610196615) (lf 96218610196615)) (lf 34638307647519) (lf 9150593986187843240136)) (node (node (lf 46731190542357) (lf 17249034463) (lf 46731190542357) (lf 46731190542357)) (node (lf 61027123585063) (lf 3162487) (lf 61027123585063) (lf 61027123585063)) (lf 56629748359175) (lf 9298154428528259072156))) (node (node (node (lf 10000375941) (lf 16577781927) (lf 10000375941) (lf 10000375941)) (node (lf 50031738724379) (lf 3326229) (lf 50031738724379) (lf 50031738724379)) (lf 4228309015) (lf 7449862159)) (node (node (lf 6198790635083801870468) (lf 132507192058031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10551960965571011592206) (lf 3178809) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8254873627) (lf 14967054551)) (node (node (lf 1140973575) (lf 136905775554745) (lf 1140973575) (lf 1140973575)) (node (lf 1333096278779002888) (lf 3277145) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 105015642808479) (lf 14832853195)) (node (node (lf 117108525670533) (lf 17249050849) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010555477762724118670) (lf 3277179) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1477229061188665352) (lf 14967070879))) (node (node (node (lf 4765048839) (lf 16174882985) (lf 4765048839) (lf 4765048839)) (node (lf 120409073901723) (lf 3326235) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 1080987069898653896)) (node (node (lf 80396297311661228071944203) (lf 17248952497) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 999903581552459926) (lf 3408193) (lf 999903581552459926) (lf 999903581552459926)) (lf 68723570860061) (lf 48934106505241)) (node (node (lf 96217938911371) (lf 1702428286225432634) (lf 96217938911371) (lf 96217938911371)) (node (lf 58827831894059) (lf 3490145) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728433) (lf 68725718605853)) (node (node (lf 87421443301511) (lf 141303956119745) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953460905) (lf 1425454) (lf 12953460905) (lf 12953460905)) (lf 7181279307) (lf 123709890961617))) (node (node (node (lf 22541666164743) (lf 8255266859) (lf 22541666164743) (lf 22541666164743)) (node (lf 10478164980977407000588) (lf 3309861) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 66524279021593) (lf 5973385237)) (node (node (lf 15944059559941) (lf 139104664461525) (lf 15944059559941) (lf 15944059559941)) (node (lf 15369412773) (lf 3408201) (lf 15369412773) (lf 15369412773)) (lf 139101174472885) (lf 123709622509769)) (node (node (lf 114908697059469) (lf 68726792364093) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685025451) (lf 3260783) (lf 12685025451) (lf 12685025451)) (lf 11953940565910847266820) (lf 121510733389981)) (node (node (lf 31337759301641) (lf 3449251) (lf 31337759301641) (lf 31337759301641)) (lf 1532085) (lf 59929625469003) (lf 1925351)))) (node (node (node (node (lf 2483101701) (lf 7986798663) (lf 2483101701) (lf 2483101701)) (node (lf 828746454143238280) (lf 3326221) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685058197) (lf 990906280989769868)) (node (node (lf 110511187370119) (lf 1957999) (lf 110511187370119) (lf 110511187370119)) (node (lf 1302559) (lf 3457327) (lf 1302559) (lf 1302559)) (lf 9150449853405433594008) (lf 6376071255)) (node (node (lf 13758505101) (lf 16577650871) (lf 13758505101) (lf 13758505101)) (node (lf 127005875364007) (lf 3162451) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405487) (lf 6376104027)) (node (node (lf 46732801187861) (lf 16846348479) (lf 46732801187861) (lf 46732801187861)) (node (lf 11142328850567594852390) (lf 3277175) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 126458200129735) (lf 53332690034719))) (node (node (node (lf 13221798021) (lf 16175128745) (lf 13221798021) (lf 13221798021)) (node (lf 10404224882845128286218) (lf 3293463) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 7986405399) (lf 1504262754990112782)) (node (node (lf 7379454317793767399558) (lf 1080995317913796782) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 86441664369572064459407374) (lf 3178813) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12685107355) (lf 14967038151)) (node (node (lf 25840603750411) (lf 16712114393) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716168335497) (lf 3440987) (lf 101716168335497) (lf 101716168335497)) (lf 7084410014100092207262) (lf 16846151899)) (node (node (lf 954862087519273109) (lf 17249018049) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8781505959783715618958) (lf 3391869) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14027399367) (lf 53332690051161))) (node (node (node (lf 11208302727) (lf 1080990369708572840) (lf 11208302727) (lf 11208302727)) (node (lf 1286173) (lf 3473693) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 712789)) (node (node (lf 13624254603) (lf 68727597867109) (lf 13624254603) (lf 13624254603)) (node (lf 1351717) (lf 3522881) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 53332287332377)) (node (node (lf 783713206245908618) (lf 139105067163867) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1342130966965346314) (lf 3195235) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 1153027620231151800) (lf 68725987057741)) (node (node (lf 118207768879239) (lf 3187075) (lf 118207768879239) (lf 118207768879239)) (node (lf 16174817457) (lf 1835104) (lf 16174817457) (lf 16174817457)) (lf 7181393995) (lf 9445746397716005191888))) (node (node (node (lf 22541129293829) (lf 16040943819) (lf 22541129293829) (lf 22541129293829)) (node (lf 10478164998020038557708) (lf 3260711) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 136902151184567) (lf 7852433477)) (node (node (lf 9887580933094851559428) (lf 1135043461982748852) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 30239724216359) (lf 3539273) (lf 30239724216359) (lf 30239724216359)) (lf 12685058205) (lf 119311441666201)) (node (node (lf 114908697043081) (lf 14020088513050138345532) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879620749) (lf 3408241) (lf 11879620749) (lf 11879620749)) (lf 112713432342661) (lf 123709890928797)) (node (node (lf 48932092846101) (lf 3358983) (lf 48932092846101) (lf 48932092846101)) (lf 4094107701) (lf 51132458639373) (lf 7315693637)))) (node (node (node (node (lf 4630618117) (lf 1958119) (lf 4630618117) (lf 4630618117)) (node (lf 972878684850667656) (lf 3457297) (lf 972878684850667656) (lf 972878684850667656)) (lf 16443154581) (lf 7449698375)) (node (node (lf 110510650499205) (lf 62129856897071) (lf 110510650499205) (lf 110510650499205)) (node (lf 34636696870927) (lf 3195187) (lf 34636696870927) (lf 34636696870927)) (lf 4094124075) (lf 52232775720983)) (node (node (lf 13758603405) (lf 66528305946681) (lf 13758603405) (lf 13758603405)) (node (lf 1384489) (lf 3293523) (lf 1384489) (lf 1384489)) (lf 106115691372703) (lf 6376087627)) (node (node (lf 10182981059645553156100) (lf 1153058960071049438) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 91277957943849737030778894) (lf 3424633) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 48933166964805) (lf 6376087583))) (node (node (node (lf 1543577607) (lf 16712081637) (lf 1543577607) (lf 1543577607)) (node (lf 87421711769739) (lf 3473689) (lf 87421711769739) (lf 87421711769739)) (lf 16577405111) (lf 114912724066449)) (node (node (lf 1812045835) (lf 202317723713644) (lf 1812045835) (lf 1812045835)) (node (lf 105014032031887) (lf 3326269) (lf 105014032031887) (lf 105014032031887)) (lf 16845889723) (lf 14430036119)) (node (node (lf 2080497671) (lf 17249018041) (lf 2080497671) (lf 2080497671)) (node (lf 12416524453) (lf 3211615) (lf 12416524453) (lf 12416524453)) (lf 1441187619047702584) (lf 16846119067)) (node (node (lf 17044108140551) (lf 141304224751857) (lf 17044108140551) (lf 17044108140551)) (node (lf 11879702673) (lf 3506557) (lf 11879702673) (lf 11879702673)) (lf 14564270277) (lf 193520556818524))) (node (node (node (lf 11208417415) (lf 1925227) (lf 11208417415) (lf 11208417415)) (node (lf 33537051025421) (lf 3408159) (lf 33537051025421) (lf 33537051025421)) (lf 35737953542169) (lf 1761493)) (node (node (lf 11476885643) (lf 13724936103172250566708) (lf 11476885643) (lf 11476885643)) (node (lf 1315106069458231300) (lf 3260741) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 12953559227) (lf 66526963769417)) (node (node (lf 9346855575561) (lf 16846119099) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550758539) (lf 3342691) (lf 12550758539) (lf 12550758539)) (lf 1613893) (lf 51132995575837)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (lf 132503030800529) (lf 120410282221707) (lf 1153045214564909264))) (node (node (node (lf 40134925950981) (lf 15772246187) (lf 40134925950981) (lf 40134925950981)) (node (lf 103914386186381) (lf 3408169) (lf 103914386186381) (lf 103914386186381)) (lf 106115288703145) (lf 14832836821)) (node (node (lf 9887797112474236461060) (lf 66528440279127) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 56628540153895) (lf 3293515) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401697948) (lf 123709622493337)) (node (node (lf 936828446616682632) (lf 139105067049149) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103365905563812) (lf 3506545) (lf 103365905563812) (lf 103365905563812)) (lf 1026937276964864197) (lf 139103053717709)) (node (node (lf 10330573028832560988180) (lf 3178761) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4094074917) (lf 12249052438445024641036) (lf 6778560549))))))
set_option maxRecDepth 524288 in
private def p691568 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c12c8bc904460a2c264828d0e8602fc00d86670cfe066c51289d7148a34b411b823903a2129c391821b0f7e113c5a98d590a8135c621c82ce9adf19ec4ba4d6d8f8635ae0b48d69969a359e5be8a1e9acb05a42a38d0f9a1e287a6b1c01b017e096469c8bcb17a206245e48223178e355c07e4d61969e357e3c987be9aaf039c146828b1aae13243a18bd70bd21e1c3968d2d08fa0744167821b0a021b146aecd210f85356e2a18d5993ea2b5a6abc67f1a5a11f40e8821a983b09645e4818901ce088c14584f11839355603782f90406354e1968a3f15072df45414cc1847633040cc4d5199c62f6a6a7cd350f8535064eb8b170cb930760c480e704b22f24111828b17ae35042118c1d1a9b13f45ee4cd7915a335a6a5c9410d5e20cc41f899f1a9322a43f84d478cf624aa6a2c9f3169e1efa6a1cbc3152130765e8818901ce09645e48223051613241468743017e006c07b8a0d142233bc69c89d713be291454e8a29183934ee04e800e983b30742538d3a983b350c1f5819f095e1b5c33d8975183a1f0a6a1c3e707f608ec2a0879715ae1efc4fa8b529a83062407382591792088c696828a9a7f0fac669ca49172a2a82661c54119a62b3c4f68bb712ee330c4bc4d3d8cbe198c3c34d3b854608ec1f58729081225d45db89ed16921efa69cca1113be28a450689d7148a08dc11c83e70cb2067a69bc7bf1a6b33a44624d3396fa2dea698c2031a5f34245a54c5992f22edc4f68c589a5b13dc27283f29a570b3c168814903c534a6204897899a70fec204854119a625e2693c21b044201540f249b393662f6a661c729198534963628d238f7a34865a789f315aa150a68fc46d0dc634762a08d1b95aa34664f98b4f0f85345e56a8d1596a22d3a689c5431a232dec687cb7d15a534361018d0b95a234265d08a3c9a0f2b3c2a14d058f52268c4d3887512c1340e37e89109a032e0467fc32d150f27d45434cfd93ea2f02488c91119c533ee37e8ce299f31bcc10d4cf793e22dec4624cf58d8a1b7c11080a917a533ce5bb8cf197722eda677ca0d1422275c4ef8a45145206640cd83e70cb208ea676c76b0eee19940ef87ab059d027e04f8bd299d71ee4674cb7b19cf2df45a64c1d983a2eda672cb490f71338e4a08689100623ea670c72d0cfe1abc3324cdd83a23374047814904321abc1664cdd83a2337435782cf059a10e40a2821719bf026c0074cdd83a2086c10c843901360b2c0a2800e99b7113c2358ccb042d3366488847d0df2250266bc8a919ab20fc3f84cd3976e2ee45674cd18b622f4a667c43907e5333622784510442332e0538bcc999325d44bb87f511c1331e44688c4998b16342d44a1393c6284a661c67b0476067c660ca451752289265fc941103e200c3f84cbd89aa150a65dc43f0872268a65cc3ef07e2124a65bc5590aba146428f848307e532d665a87df0fba1da437e4cb58f4e1eac37e8ca70fc132ce1728387069213e418683f2996313241be4ca1921a242c48483f30cca32843f84caf91ce23a4472866507e622d43d4890b0a62269a656c98711d23254641c52b190532ae3d48c7699532f8c2f380e30771324e4a98c92994f1dd43b48664994b1ea4651c90b134532564728c95116a242c4d04ca1882e20143494c9f8992320264ecc7305c22a7464dcba914d1326664b89a3133e14c445a83f311ca25042068984992f14ac4aa89a2992b239c4728665116a324e3d289a4992313ec27483f2991f06f40c481e9191b085c5e34c8b916625444d04c898dfa1f244a989a28dfb1bc437e4c87907220ec642cbd3010a2f32641c53107e53206472898c98ff266c4cc83b698fb062c0c78c2298f7091c1464c798aca1584611c0071846197263bc90b0d8531d63ee87e10d5e1e9437ec6fd0cc931ce26884cb07d531c60a58147001d31be1a68137073531b6040808318d131ae1bf8383130a107408782f29887210c4208c4298d32f4c633c84f1799319640f86170c3621dc40287f098c7315c5e64c6187be317e41b88d31152317642187f098b7211441c87f0916b22cc45a87f098b32b3c2a34c57909a2f6a62acbdb109621346214c5391ae24aa628c9791256313e5db8bb91739313601c800e8a4b14945e74c4b969231265dc8b02988f29645a88bbe988b20dc41a8c43979a021c5e94c4191a62f6261fcbd9187b22c44694c3b906a1fc261cc79d0f7530de5ae87e898131d6c6048bfb162e30d65d48b82986721445e94c318ece1992617c395073629d4616c815061130ae09881669853001c4f389e4984f1e743e04c259812001c611cb1d18432dc44f04c1f88e611fc1f94c1998321f0a60ecbb91691306e4558bce98332d2460bcbb914a530563e08c1394ba2f0c5a34c118a0a1502607c48708f60fca606c5dd0c2d302e37786fb0cc930263a487550cb9301e3ad87c2980b151c5e84c038f861f043aa8bec9803204421b86ab17ff197458c89db1722241a5fec7070e162f4c5e3808704092fee33988e297f3040c1ad838097ef14143cb823505620acc02281ca97eb112c0e9891897e71a4420f88f897e31b7c4904bef979a0c445e74bed8f2a1e6432e4beb8dbe169a5f4cbcd05ce0e1a5f3c63f0aea186a5f2c899113a1fa25f1c0dd0bcd2f861c2838707460daa5efc8c3118a204443087e8885724ac490842b120d) (ReplayFast.packedGroup 6 0x77c1674dfd8f061dc44bf86650f62268a66ecbc919ba2f2a6fdc5011ab933760c4844f05062f1c6968cdd03a214cc10d82cf0cfe1ebc3324df7934626944138bf49beb1be46f2c1d30435363e5bb88c49b170e744608ced95222f0c5ba4c598306061c0a28cde84b30624073822304b22f246c58c589987372448b8de498b306241118259179208dc5e88cc31bea2f6c6fb801b01ce0a3414587430ed61df43bd877709922f745ea86650d2a34b42118ced1b1e26e45ec888d18b133b612c8bc90312039c111828b046e0a346968ced179537e60958d749bef039c227846d178e0a34145876b0eee1f44332821b03b234b26fac237136a330a6f9c32f150227bc50e81689be3206c1844cd5906633526f7c4b9096626826f6c169073637ae6a18a18915f2f644698bcf115e2f326f1c46d1b9936e65d28a4196a2290267ec1c30a822b3456889f913de297451e82b50d2e080a526cb43149933be5178cc913d62e32661c259179206240738223051633bc11b828d0ef62f5469684f70eee1dac33286950efa2f7426487431b722f2c67e8bd1017e006c6f389171bca2f6c2808c8308da2f3c6618131111a31b46e64db9846e09645e482230312039c146828b1a5a33b62998cec98db31b45ec4d398c8e2f4a67ec23704b22f24111818901ce2f1c146828b0ed61df43bb86651a5a076467c843f08723792677cbd1046e096405f801b01ce33f46778d3903122f24111828d0eee1dac33286950ef62f543be8bdd051613243a189b513722f6c5ec846d111a330c2848d8f18b133f65e88cef04b22f2411b818901ce088c5e2828d0ef62f543be8bdd1bc62f6444687770ed6199434a828b09921d0c05f801b0f5234e46f38bdb08da37a466185010a1237946c788fd12f2313c4924cc38a82330c56b8cfd1b7137a636286e50fbe19245e94de78dfa242c6f08de5199f10342598cce9bc708dc5e2825901ce378c5ed846d1a7208dc3268259179206240738223051a1ddc3b586650d2a1dec5ea877d17ba0a2c2648743017e006c3d487df0d8a302c3598bd31bca14042a08acf15a227b44f78bb715e236e466185f907b2061c03385b09bcb1ea44d184b91a0934e612c80bf003634e407b4de38c9a2f240c48223051a1ddc3b586650dfa1ea43ef4de199c610644a04ddf97862972677c259017e006c67780f69bbb27e450c4ddb889a37665e6830d179d375e3dd8b47169627e44f78a5d147a36f26eac8970c6d374e2fc85b09ba319e469fc5b11a7d373e17c839493bb27740034dcd82d2343c29e4dcb93e2287c0b44dc98a3614841f94c2d873630b41ca4dc7979a371617183869b87218c4a74db987d236e26e0c007047636866d089dc9ad735ac3e04dbf89c213b41f94a4f93d6293a6dec1c1056a10941014ab7956e13726ddcb95163536e62578d8f12e936de4588c83076136d61ae8db3908620dc3f84db194ba0ad26c3cd870f361efa6d7cb0b17862bb26c1cd83033d36b664188b1076d36ae37086e31b3f367c5e94da997b2369e236846918c5369604382029a9322b46a44da3979a0b941c34da1972a29226cfc84b17b5367668d85449b371efc6cccd170a89365e5a88ad49b2b192c5e94d93979a33464288cd09b2330cc5e64d8d953a0faa11bcd8d046d363e204867b033e28944eb8a9d162e0fac11a865c9b1b09640c480e71792088c6c5c4f10515362625789749a8b27c450f8c5d826605a260eca2b14cb3084003423993e6299211bcbd70312039c12c8bc904460a341458c1d17a208dc62e84c90e8608e2150c2030536150211cc2a10f862d3c4f98ad50a8e150c0f9829f04710a860fb81f50a8e08e456a82a11a8930ee4208c3a838b14240e282b49b0f1f0c3df866f0f2e066c6bfc65d198328945d48b1698bb08dc5eb8bd104b22f240c480e704460a341458c1d09921d0c05f801b198234b2457c8af11563172660cbc70312330456a89f3169e1f0c3df86c5054235fc6c2c219087a0882660ccc10a8e150c32c823507f610940cd8d8387d628946c0cba9153935fe03382389af322bc45587f09983151c2a183fb094e330259fc0ad179908e60b48a1f13e22b4c5a6854305461efa11bcbd717a209645e4818901ce088c146828b09fa13243a18239046e35e45ed4a4597562cfa11bcbd717a209645e4818901ce088c146828b09fa2f7411c801b017e13243a1891b148a346c11b4d3f90962f4a11bc5470a86114c22f84a71a7e08da522c6d703ee151c56789ed176e29141f38409046e25d4524872913be2c6c6bf4a45833e289451689d713ce29145c58237095e33226bfc6cb0dae19726becd0f0a8535ee2a38d639a22231211ccd63047135e623686e31ae71f0c6b8cb4f13e62b542a34239803602fc12c8d3917962f440c480e71792088c145828d17ae2f1c6b982391ae203f26b0c9f31ac135c62f487870e5a34b40e88d7084732f5c60e8d73178e09645e5818901ce2f24111828b09920a3411c8bd50ede19940e9821b042e1abc03382cf059a14040918d778a8635d6687816884732f5c6b98bc71796062407382591792088c1468743051602fc00d85e90f0e198c38a872d1a5a08e40e88a451492086c10b82cf13ae277c362870f00ce14bc51289dd0f8602b45e78199000e2d2c5e683fb080a27bc17c8a81064935ce5e38bcb0312)) (q (ReplayFast.packedGroup 6 0x14042858bcf1216322c4a08cbf12f6268270cc19d1c322892712cbc3159938664eb89d514622a7458b800707d614140e38a5d13f238620e3c505038e2fdc32e4e238d4a072a70ccacd0a851a7e15682b30d3e072a0e3c79b038e0ac270ac46b17b62f2c5e3826504ae1d0c2278bd7003606240738e150cc2198c39687311c321db471286c50e1a1f0c5a789f315aa389c71183bf1c57150c714c50b179d389e2a185010a162f3c4d288b10c9d389610d8d271c43112c22189a29c0f381c3df4e1997961d0c5eb879119c61b1470c8e23077e3882711c183030e026c6388e21979e1f0c2858d2099c7086c69383ed0896338a70ac46b17b611445e3874307f6113c5eb81891c2a19943c4878b0df2086c11081d70d761b040ec809b0152250400788e911ca25ec1f9858309360fac54e89d7144a06743378e190c2a267c2f08cbe9c2b197c33f86891c06086c22589409c0b23a427c89849bfb13e41794c6b978e2f142278bd10312039c6358bdb08d638145e686610cc6029c110870f07a2171462c4dfb8f86331667488c098d72f1c5e2831504ca1d0c1fd844f17ae2f440c4891b1bea31ac18f80a704421b1433f86650e5a1ccc6ae8501084a0b44238814d155e2f3c4eb85031b1931ae5e38bc5062a09943a183fb089e2f5c5e8801b03122f342288c6b1c2a37f439687330eda2f540768dfb0e1a2f4c3e18b4b169e27bc4f98af115aa150c28082d1029a2f3c28183eb153a2a8c4eb89e3144a27840ce80070cf201cc6624dfd8312113c5e38df50e860fec00d86651bfa199c33f86890efe02ec0ce821b044225045ea8a2503a2019c054882113ae2f4c4ea8a9d16aa001c1f587c309362d2c1f989ef09f22bc421085b10b5e201c2b1858f0fe2217c3f44e1598d62f1c5e2831504ca095c3a18bd717a2039c70a86610e5a1cc43c88e1918b20efc1ec8bcf17b2387e4508e1d9186386e67487c29c3319143e18bd9169a2d3c4f889f316f62b544618543112e385e28089a498b3316404781869bf7086c11081cf0136003c0a28dfb05a138560c4844f178e2f146fa831504ae0fec00d86651bfa199c05d819d1452277c5088e1498d72f445e684510312113c5e38bc51bea0c5412b83fb17ae006c362866f043608840ce81cf03a2026c0548a251452003c5e989d713be02ec3638a9d162e28441f5865d09361c541f986650d1225044108e1509f2108440388570fe20f644a8836318d5385600d878d0bd203ea709cbd91c231f0c5a58b4d13de27c45788b7b1a4b33442fc88c499b30d745e74ccd909a20ec428884717b22f4c3f8888d10be1f0c5a58b4d13de27c45788b7b19a216bc45d86790ac6204c0cf87e9144a1c465d48b54862b2f445eb8315199a114c0f581f708da2f6c2348bcd19b2079c5e4844f0312039c69286630ee21ccc14587111bc224346964d2597a20c546668469179a0a5c5e48bc50312039c69283f11c2213f4145825501be384a708cbd1062a333469283ed17ae114c0f581f708da2f6c2348bcd19b219940f9874307f6113c69e89110bd21bd45e98bc504b2006c07383d101fe283450889d713be275454e8a2907d6067c28286791c2234ec0be812318270ab460987c29c2302ec70880069a4b2f5c22981eb03ee11b45ed8469179a3364332890b03e60a5c5e48bc5089e06240738d2519220a2c70b86af1c3238541f94e1987de23a412a842101b20d0419e817c9c2f250447483f30982384e1e883829a4b2f5c66c86650e86242c14b8bc907f606240738d3d0bd2349437a86af17a634b41458e1304aa385626284bd1345384e12c801b017603e45068a1113ae277c4ea8a9d1452001c1f5819f0a0a19e4708c7c3168e2d2c4fc89ef14ba2bc415680490b51381e60982b09a4b2f243a183fb089e006c0c480e719c637841f7828b04aa02ec3e180f9169628444f789df15e228a46688679033d33663a183fb04b2006c333819f144a28a44eb89df153a28441f587c30a0a2d1c4fc80f714ba02f41564ccd87f6006c0cc8a2513ae2a745e28bc9178e0c540c48ccd17ae2f443a1844f17b611ac22a8cdb179a0fac0538505044219fc35a86650ee22f74266879d1a4933365e48bc7062a0a5c2278bd10312039c66c828b0e6633341f6890d1c0e199437c81d9043533361fd801b033228a44ef8a11144a275c54e8bc5178e113c0c48e030df2242c10d8221199a25040eb809b07d6003c24d80bb07e603e447485e91a7933661fd801b033228a44ef8a11178a2f245e38297089e062466c872d0e62383c48689a3088603dc10b80bb19bf023c66f4e0f9a5a2f2266cce0f0f0632444c08cd90cc9383e70786651c0619fc4868de09c1f1be44858de09c07380c6934e0d9bea2f1a18ac3151789382e5a389f915220e726e2c149001d34ee0488d3a99bb0744696471190a21c4218acbc91796113c5e8818901ce3374145823f0e6609047028bdb1bfa37145e383f308d214cc4868bcd1c0e19943d881df1346269c2268875062a382642387f09c0f19fc3c18ce29c0b113c236846b178e2f3466d80a703a60884701c67f0cc937160c4828b0e6608fc2278dfd178e11a45e683d11b8937f66fa86650cfe086c11081cf19bd33765e48bcb089e2f441418cdd08da2f6c6968533121a37f46f0867f1bfe1994700c72d0e62268a6ffc5330f62) (ReplayFast.packedGroup 6 0x37945a38b4d169e27e44f889f314ba287c56a8e5f08aa0fac26685431cc314042828bcb03a61ec416982170246019c0b44e5f87f6006c0cc8a2913be284451389db15622f1c227825903122f6c2388df5085210945e582ad024a03f26f2cbc703121f0c6c386c51bca2f2a449c97512ee1fd44494e5b80da16bc0248168999b0fec00d8199144a275c54e89d517922f5c5ee8bc70e86113c0c480e717aa03ac003803b1cbe2f646668bdb1cb611545e583eb0a0a361c2668d20999b2f5c5ea8bdd0e86223401d8bc9178e0fec227818910a223145e98b7b00da27c46668b4d0d8a361c5da8bca9cbf0fec00d8199144a275c4ea8bd501d6001c5eb8b550e8621344318bda9cb734f45da867f0f0e1c3c39980ad0516337410b4bb58442086c05081d1001e34b411f828a90c7210c41b884f0fe22f4c42f86df00da1f0c5a589ef15e216bc2d8858f0ac61fa23c5c2eb17ae2f4412c801b01ce2f345da80f304ca03a44318bcd08d62f6c5e38bd50efe1db433286f90e860fec22781891cb61e2c5e581d3043a019c3e18b4b169a27bc4f88af1143e05a472f819d0cf216c45e98c5b0b8e025c05185c30c2a17840074e5f944a39764eb89d5025e001a72dcbcd08d62f6c5e386f90d2a11441fd844f031219bc0ce8e19144a2f2c4eb81d313aa2c5c10e80070cba019c72cc12f0f2a395e0b48d6f9ad21efa431cbcd08a211ac5eb874307f62f746b787c316922d3c4f689f3176e2b542a18e53033a196433d897912ea218c25483eb154239564ef8bad129d394e5128a2d13ae279c54e8b8b1c2539462d885af02d219e40248c1d983a0672709cbf707d535be5ee8bcd08d611443a183fb0cde06745128a2d13ae279c54e8b8b07d62fdc1fd866f033a28944eb8b1717ae1d0c5f687be976b11ac5ed8451178e2f5c1fd844f04b2006c0c48bc9033228944eb89d5153a0fac5da87830f0a1dc45ea866501d6001c0358df517961414095879d02d2317c6abcddf14312ed61fd84510036066451289d7153a0fac51689e7171611ac5eb874317ba2ed43e18bf7899a2d245a789ed13e62edc56a8543095235bc6644bb587f6114400d8199144a275c54e83eb17ba13345eb8a2d13ce2e2c58b8a31179211ac5ed8bc70e86113c0c4866f1aae1e043b786650d2a19744a48cc9176a27e452e8bf71bea2f2a6abc66f0d8a0fec228801b033228944eb8a9d07d62f742668bd7093627545e4846b17b62f1c227825903122f5407580071c3200ec5e582210436355c0e8823f0e660a0c1f9800f0f0e00ac18ac68908410bae3a18bd717a209640738bc5062a0994175846d03d611a40fb81f317b62f347098bcb1c9f20ec42387f118d60f443e1817d168e048c4fc8a5d1c9b1e741574e1397ae2f447268e4f1c25328e3d88ca29c9f1dfc3b686650e8621345ec87c3169a2d3c4f889f316f62b542a188c30a02225c3d8890b134d384e3a18bd717aa21347094e4d84ae1d0c5eb8e4b81ce381a724c3eb13d62a9a703c84d1076211c5ec87f10f862d344f88b7b1c0e38de5e78e159142230a703c3d1029a0d741c18381082a0cd427f8529075d31ae1e88d3b06821afe1b1838085d70c545e88c6b178a2f1c70a8bcd014e2f2c3a1844f01ce0bac38a872d0e620f4435f85010a162f3c4d288b505ce0d241d583808d7f2f2c13283fb17ae006c35f84551c69317e15882b3008a001c4ea89d913ae276c5128a33033a195c0e546bf979a2f6c6018d5c8963297415942eb89622f145e38e15179a029c5e58743089e2f5c12c818901ce0f44724877f18be19945ec8e451c0e2f6c71b85010a162f3c35f8e1b05d538de22a8e368d7f1b1436f821d17a61afc31f85c9030215dc6384e078e861be43ce8e27043a06f47034e49979a2f5c5e58bc7014e095c3a183fb089e096400d818917aa1e24076865f0cce19fc0ce821d144a289c4eb89db13aa28c454e8b171562001c01d81e5084611c41f581c714ba27e45a387c30f7e1e5c55a4e4795aa08e41584e458d5e1aec10e42eb85d6087435989a71a47225c46142eb8d8207644d189a7192e25fc4bd88b507e60bac2104a0f8e861f0a3c5c7430df21e747138d22896338545e68bcb04ca095c3a18bd704b2006c5ee878d09621e2c38a872d0e62283c284842908aa2f6c60187c3168e27e452e879d0561300e1fd8e3f1865283e5eb85e904ca0fec00d8c03141e11c455a8d5c9c871e6c05e82b298270b9401c4ab58cde1b2471e4a0f84b2006c5578ab113ae276c5188a0f144e03ec0ce8005017a195c33781cb182512c62f48bc5179a2f1c0538bcb0e860fec227825900360624333867f033a08745128a27145206f44eb89db13be2a7458b8ab1142203ec05e80c1096214241568a5d13f22d1c3c8c79d0f7d12c61f584710a0a0ab452e8a5f13f227b45a38ab5096225243e186c90cb91e363c886610f19317e1ef864518bd335e66b88d29c83126c1f94e159c2a2f1271fc66f0d8e38f66bf819c9c6b099471a4c038036140428283eb153a2a944d289d713ce225c5068a25163e03ec0ce879d018602f43378c030c6e38ee5a38e3997862c2a71bc26507f638d62a18ad513e62d3c3e182650a862b344fc8a5d04b2006c337819d1c32289400280bd13ae28c434f4e3381f638c60038a0d1c5f2ea44ea4e2d94ba27e45a387be9c4f))) (q (q (ReplayFast.packedGroup 6 0x139c49683f31cf7110c4d04e798a02142c5e78951191624b44c14ccd8a16333273bc18901ce2f2473ac4fd052939ce5318b1196fa2c426c3c6790b51192e5e3818901ce192a609c7bf0f861e5471f464b87b23164325844f1b0e088410b817d039e074c0a2800f1ce62f6c387846b0d02304c5e64e7399aa1c1449b8dfd8cca255c4c14d8787b2026c0538cdf179a11ac5ed8cd5107e0d8c1c08dfd070533d61468dd30529224e1758bd717a22f746c38bd7112633d45e24e71945a2d0c5c54e6d8f7e1f0c34b87971cbf19bc71e4e558442061c2e2864e9c2705340be4cf58036099c13280e7178e2f5c67a85431cda2f2c21288b907f6113c0c48e13111a220c4448bd51ce218fc72a8bcd1cbe029c1e8891b19b608840be81cf03a60514007870f05ca1a0401c4e558c7e33d42a18e6d179610945e383fb063e11ac73989d7144a2e0c0ce86590cde19ec3e18b4917ee27b41f58bb7154239544ba4e73953a2d541f587e90a06203c5e78857029a0efc403817d17f2337a738cbc7084a0fec227818918b2185c30d83bf07a220145e78bcd0a0611ac1f58bdb153a2a8c6fa89d713c628945ad819d0fd2199c40786650bba1fc2709c8c516ee2dec4f689f1176e2d344bc89770f7e1f0c33d86970e4238f26c3cbdd178a2f447098d869cdf071c1f54e1397b20994133801b19ea150c7368e13179539b61fd84b10a0a2a7455089d713be28945d6819d0cb219bc33d87c3169227b45db8e6192ea370c4bc4e13976a2f4c2128267178e0fec00d818901ce39845ea80ed1c253986280844f0c8a31641ef88c9179a185c2358bdb19aa178443d8cdf134a085c163817e9c272f1c28083d918b2231c7098bcf0a060fac54e8aa313ae278c51289e1033a001c33786790b1a1f0c2d38e439696389e5d08af09c2705340be83b506b6337a67acbc707f6113c0c48acf15aa27b44f98bb7169e1efc3e186970cde06745128a2d13ae279c58b8b8b0cba1c8467a8cc89b0f2f445ee8893978e2f141fd844f003606240738bc903322894514828d052a275c4ef84c9153a2c5c5088dd3179612c42a1801b159a2b544fc89f314ba2d3c4498d869ba712dc11f824319be088410b81cf03a60744007866507e61a0420a8038976b213c4258bcd08d62f6a449c25900361d4c3ab874701f2390c32e44b1884a14141f542eb97ae2f4400d874305d612c4236846903ee07cc5ed8bcd1b521f0c5a58b4d13de27c45788a1f16f605a405e8893176a374a651c5010a16328c5e54de587760edc1da830d06b20fca6e9cbd703e636a40fb87430f862d344f88b7b169627bc5788469179a11b45ed8bc90f0a34945ea4cd1912e2302449cbd717a20bac25881f31b5207dc3a187c3169a27c450f8169017a2dec5a589ef15e22d244f68b0308d22f342368bdb08a60fec00d8bdd1ca6218c4498bb581e6063c5c3c85119a223145e987f71cb615c40038e2f15b5224e05e801b033e1e2c07e4863941a28444eb89df153a2e1c709478b8cf2223446086270bf912c65eb8bd105d61d0c1fd844f003606245e3878b1126258c4318bd909622f6c22a8bb501e603a45ea877f0eda199434a8bf117be2f4a5f8c0ad0dee08825efc6df0f862d2c5a689ef13e22bc45cf8a1f16f6230c46288611cb6001c4ea89d913ae276c5128b671722067444a867b0fc6241c5f84bb588aa2f1c3a183fb089e096400d818901ce2f240cc87830f0a1dc45128bd50cca275c0758de513aa2a745a38b4b169a001c1f589f913de27c401d8a5d15e2287c5bd8e6117be2f4c05686f7043a2ed40de8bcb02560ab25efc6df00da1afe6e988c48963218c5ec80e7096203cc1328bd50efe1db43328bc70df21d0c22781891076211c3f88bdf0a86389c5e581d3043a02540508341068a1afc0074bdf95a62b544f889f316f62d3c46187bf112e1e4c4858951133d12c65e3874307f6113c12c801b03122f240cc87830f0a1dc45128bd50cca275c07586f91bea37944ea8bcb168e001c3ce8e27025627e425848638e860fec4268bdb10c603cc1328bd50efe1db45ef86649cd701b4734c12f02d1398e2818ccd91622f3a5efc0e7109e2f4c36f87c3169e27cc56a8543108620dc3f885011cca2f3c2858bcb12a21ec445489a490c72f6c3a1801b179206643c28a2517aa275c07589d516aa218c003489397ae1d0c00d8bdd199a03cc1328e63112611545eb8bdd0e860fec73487c316922d2c5a68b4f13da27bc4f889f3176e2e7c5bd8ad51186231465e88891cd60fac54e8aa313ae278c5128b5b033a2f7c33d89209cd72f743a184a912ea19ec0ce8a2513ae2d545f24e6997ae2f1c22781890d8a1b7c5e980ad0441224e22a83fb0036039c4494e678b6216bc33c858d1839224e5ec8843106e213c3f88bd310be1b7c3e18b49169e27b44f98bb715aa150c2808e65179e140c1f58a9d1542275c4ef8a2516ce2eb40ce88930cb2253a732c83710861fc41e988ab06ba0ec419a83809cc72f5c5ee831f0e860fec72f8425197a2b3c56a89ed13e62edc5a787c30f7e19bc0ce8a25145e275c4f58b8d0d2e2c5c66487210cb9397e1fd8471155e2ac44eb89db153a289c5c283eb033a2fdc33787c29b0311c41f58d81155d33365eb8bdd063e2f1c3a183fb089e006c0c48bc9033228944eb8a9d199a17a43c0876f0cca) (ReplayFast.packedGroup 6 0x337610b8cdd0529361e07c80f3179203ac17583fb17ae2f4412c801b0312039c0338d8717b23954236845303ee1e2e3c58e7517b91e2e3ab87c316922d3472989ed13e2067c5818a1f16f61e2c0b44e5580ce2f241fd844f03122f1c0cc8a2513ae2754003803b1bea2f2c32586bf17b6003c23580a1179937d61fd8199144a275c54e84b1025605a450c8a1f13f227c452e8b4d05663a5c3db8e6c9b0f03e407980eb05d62f5c5e882590036039c6d38d869ba330841f54d8780ce2f241fd8189178e066451289d713aa2a7458b8007007637445e680ad01422f4c00786bf179612c40958d871d2e39b43a28e3e9b0f2d1c5a589f913de297457882b3055a1e6c3cb804d0cba38fc6c34dd187f6066451289d7162e2a745188bc71792113c0c4846b08a22f6c3258bcb025605a450c8a1d13f227bc52e8af11cde19bc6e8464b9bea0a3414a82431a5a19940e8870504350c465ec8bb517a503e607c8bd10c960bac5eb8da717b20c4472a8469179a11b45ed81f708a62f141fd844f0036062473b826704ca063c3e18b47169e27e44f98b0b15aa3a645e7814d1d3614d46f2884711693a7644b85351bc93a6e47482e309f2108274cc8a10a86140c1f58a9d154a275c4f38a0d163e03ec5f68851818602f431b431197a22f1432583111b4e11a45e6846d10a22f6a72ace5517953a5e3e187c10cea1d143cd8e959afe067a428c3d110a1330633a8bed1982067a428c5e901ce2142748c24b098d37160a28dc490a3061c428864e9cab1e740fb81eb07f6096400d8e4d0f8202f45a982af14cf27d45334e119c4a0e724f4c00713d627a2188cbc517a2192c2348bcd1a7602ec0fb81eb05d60fec5eb82590036369c5ec8e111caa2f142348bcd1a7611b45ed81f70312039c35f81451792099c13287c3169a2d3c4f889f316f62b54748817b06213a4e2c685ae8623150c2808e15179e348c1db83b506220da47044e9197aa2f140738d3b0a86140470a8bcf078a348c1da80e30c2d38465e88bd705d62f143258da717b211a45e68d3b017607dc0f583fb04b2006c7088e55979639363ce87c1168e27e452e82b1055e12c409f8c209c97276c5724e1188d22f3469d846d17b607cc0fb818901ce1afc5e482671c2138a629783f29a4b0fac3f48aa310c72dc45ad40f99a4a2f5c5e88bdd0c9611a45e681f703d611b45e2825901ce03e443182670f862d1c5a789f913e6297456a8e4b179638a40be81231c9938a61e28e291979392e133825717b6392c5e24e4f986a2a72431cbd110c62f72712ce251521218e23681f708a60fec00d88630ea6067c51489df142203fa431c01b0f86218c07f40f99a4a2f443258469179a11b45ed81f703d60bac1fd80f89c4315c42d84e0793e22bca07ccbc51a7602ec04e80ab17aa2f5c12c80e71076211c3f885e11c0e2f2c07c82671c9d03e65ea801b01ce03e450889df1452067c33385830c31381e0c480e70d7e2f241338e069a4b38845ec8bd717a22f743258469179a07cc0fb846d1a4938de05e853b055934963ab87c3169a27c45bd8b4b13de2bc46928bda96df278c5b7471191c21fa43888b829c432f446d3864a9c3311b462b4c21800e30845514dfd876a2f3a449c44b03c51afe11f828c8c970bac5e888930d7e192a67acdfd11851afe5e28bd70d7e2f3472a8cf49bfb2484408842a99eb2f5c2278bc717aa33d45e580a707f6096400d818901ce088410b86b51bfa2f6c22a8e1904ce099473c8bc70312113c0538221042e1ad41fd84b10a162a745e789d7078a28940c3819d0c7e199c3874e19979606245e48e21051a0a5427486650992095433380bb1c3133d6053818901ce33d41108bc90d8a099c3e18b4d13e22dec71b8e8f814e3a261e28e129bfb20ec4238705126e37f43f84e55978a2f5c35f8bcd0312113c5e388b90bd2029c07383d11ca938860c48bc9051a0a5464887390e7e3882609c9e516862d7235fc451178a0fec6098bcb0d7e3a245e38bc50036019c0548cdf17a602ec745819901f23a365148b9514211afe35f8e8988d62f6c5e3844f0312088437c8e889d17096400d826704ca39b470c8b4b0cde19e4743c9ef15e216c235fcbc719be02ec6098bcb08a20fec12c801b0312039c35f87590cea2f2470c84c905291afe5e38cdf013611ac5ed831f07f6113c0c480e70d7e1be410d81d90d82250447488e507e60bcc273835f0709304e0738189089e2f1c67a8bc904ca099c2358bdb1bea006c7438bd518260884744c705126e19944a9898298270624227846b17b62f1c6fa831f11720fec033808f0152337c5e980bb028a3a240bd8c1316962d345a789ef13e227cc5788b7b15aa399c46185430d8a225c450850104362f3c1db81d1104a0c6a744c6170c36177c402866510ae1c14473882112813a1e0738189089e2f1c67a8bc904ce37d41fd86bf0442085c49b81d1131a13e4742c4e707e51afe2f48bc700360624033809b01522f4c7408e830cca1c5471f87c316962d344f789f115e22dec35f4e838e0a239c3494e81900a1602325c89305d6192c5e84e799a4239b271ac6371c722b32325cbd9178a2f5c3258bcb1cee39e45e68bd904ce0fec073884d17b6115471a85010a1639fe7328bce9cf311ac5ed845117b2099c1fd8cd51cf238d273eccd5115225444c48e051306)) (q (ReplayFast.packedGroup 6 0x2b42348bcd08da2f6c0f981f70f162f5c07c801b03322f6410b826701d2063c3e18b4b169a27bc4f88af1143e2dec5c3421788d22f342368bdb03e607dc1fd801b042e05a46b58a1d143e27bc4f88af1169a1f0c33a8717033e28944eb8b170cba1a842d78c32842f02f400d80fd1cba28320cccbd11b4e02b6056878b17ae2f4407c82eb07f6113c12c801b03122f1c34f8bd9076a2f2c0cc80e90442085c36281bd1c9906665e583fb04b2006c0c480e7179206645128a2913ae277c5188a9d15762cf42588aa71c7e001405d8d8714ba27e45668b4716ea150c73684c90cea0a4c71184dd12de2312553c0bd1c7d0ed607c869f178e02b43c582eb089e006c0c480e719ba2f24133826501d22a9c14b8bd117b22f5c1fd8aaf08aa2ac45a38b4916962d345a789f913da27bc4f889f316162edc5cf8a1f16f62b540b4854317ee2f3c55a86570cde19ec1da8bdf87d62a7c4ed8af9958214521dac46b179a0eec280845507f6113c24d84a912ea2f746598af913ae27fc1da800f00762f7c04643b587760d6c0a78381076a0b9c45a4af9971e33d255acbd108d62f3422a8189089e2f1c5eb8bd507f6067451289d713aa2a7457c8b1716aa2e3c00383eb00da010c24d84a917a62fc455a8bed118a18cc31c886b17ca176c3fa865b19e92ad65e383fb089e06243628ab5123e087438a897503a219945ee83f30ae623cc3494bf78a060fac54e8e51153d2ac61fd87c30f7e1e5455a4aaf978e0fec227818917b62fdc280842518d22d245a689ed13e22edc50f8169155e0fac24d84a90a062f3c558819d0cf625d45ee8e5907e60744486821d089a1c341868c849563289451389d713b627545588e52955f2a7455189d713c62abc4f08e5388e201ac0034bf79aee150c56a89f3169e1f0c3df866f0d2e06745128a2713ae276c4ea8b2d000e01b43764aa781f2039c0c4844f05d602b45e38cdd179203a413282670d3e2f645eb801b02be31a45a689f116f62d2c4f78b9f17a20fec5eb8aa70a8610945fb8bdb025e001c4ea89d91ca3275c4ed8a251722067432b866f0cf633d25fbcb4d13e2287c5a589ef15e22f1c1fd844f0312246c7298e5117a61c3410e81d1025e001c4ea89e113ae278c5c18aa307d6126c5fb83f31cc739645ee4e5187f63942729c91b178e0fec22781890d8a19bc10e819d03a2289472989d717ba2a741f5849b07e6396647484f9131931a61fd87c30f7e19bc34b8bb58f2a38f2553cbc7089e062456a89f3169e2a9a34fcbd117ae0bac07c878b17aa02b45da8bcb07f6006c07381330d3e099c13280e918d239b234fcbcb02660fec12c801b0312039c0cc869f144a28a400280bb13ae277c5188a9d167a12c46c38a5d13f22b345a38e6d0cea2f2c2588bc90a8613241498e2307d611542288c629c47126c26682550e2a1d926c3c2ad056610a47114cc1810a05a2601c123026a2f3c1e0853511620ed41ae8cd4976b039c0c4844f178e33745e480e904ca099c1fd801b176a300c634cb4d169e27c44f98a1f15aa05a42a18501084a31a400389e113c62a8c1f58e630a062f3c1e088d30c7a39946424c6980d601b46344c03978e113c0c48aa7954e1f0a5dac3fb0036057c60187c3169627bc5788bb51cdd300e5e3844f03122a9e3628220838f2a9c32e89eb164102b65e88bd705d603e43c580ad08d22f340fb845308da019c1fd801b1806099c13280e9031e1f0c5a68b4f13e227cc50f8ad502d2150c0918d87179e33041f58aa3154a278c4f389e1163e071a660c3bb0a021f0c5ed83fb089e062424d8e7713ae2e0c5fb8bdd1d3639641f94c0397ae07dc1fd80670036300c05e81691ad6287c4f88b4d19821f0a601c067003603f45068a1113ae277c4ea8a29000e067c33a8c030f8539e655183ea9cef275458b81c7838e001a73ac3f3192223a44c64e59861a211c45a83b69b0f04b42818dd0838f2fb40978d6a815b019c5ea8bd107f6006c5e38d871796071c5e68095015a02845e9800f017638fc13382651cf210947454e3f87f61a7a6abcd570559071e03383fb04b2006c22881c71c7e001407480bd033205a46b58a2514321e6c4eb89f914622a7452e81cb09620ab271fc067038e2f541fd801b01ce1a7c1338e748d3f006c07e8e8d0331071e22883fb04b2006c337819d144a275c4ea8a31153a2c5c25883eb0d3e001c0958e3f038d1a7e00280bd0d3e38fe6ab81689b0f2f1c00d818901ce361c04a80a1001e1afc5e48267178e0254050800f017602b45e9806707f638fc3e18b4b13de2bc47334e3f978e0254050800f017602b45e9806707f619bc71f819d144a275c4ea8e59000d361e5e3806717a20fec227801b0312039c5e6846b17b6192c5e4826701d2361c73ac7c316962d344f789f115e2287c7288bd30b8e170c30d4d878cde067451289d713aa001c58b80671b0d39be7338bd29cab04bc2c681690b5237d67138a1c9b0f2fb43df8c03969a27c450f8e688f172f5c5e880f905d60fec12c801b0312039c07980eb1792361c601846d08a611a40fb81f317b62f34426878b17b1300e5e483fb089e06245e38199144a275c4ea8a9d000e33745e584b1025637d4035803f179a0ab452e89f9168e2f2c1fd8e9717962f1c1fd844f03121b1410e81bd055a29744fc8b471cda1d1455a8c0317b5) (ReplayFast.packedGroup 6 0x9c34983870702200c264835d0fe233544128bdb076e11ac2808dcc93cf014c0a949db89aa275e23585468dd704cc0b48a1d13de2bc45408a1913f229742858e51056a08a41128eb30cba2c5c58c8b1d163e275c4ed89e313ce2cac51989e1154a3ae4375846b1b9a0cb417b8c729d733acc2d785b10b1a001c0e5802508a20cba759c5890d3a16ba755c61b17a93a7e4208d48945326645148d489d330edc5e74e2593aa001a53dce25073523ae005800d016902de005800d016502be05b8d2d178a29ec47589b9015e009c007805700aa19840338eab1d6609e413f86930dfe3a645e383d31d3e3ae45e58255098212f41d78559179e3ab45e84eb984fe34b45e28eb90f5a0b4a75cc3d3145a2f4407380670a0232ca759ceab016e34b45e28a7b11d626e40578027001e015407380671d720b2c2808eb3050a13c43498bd10dfe3a645e38e9f19653ace0578a7b004e003c02a80b7059614046968bc51d6626e40738067051e06945e380b907a63a7c5168cb317a13aee5e78e298a5238a275cc0b71a5a2f1453d8eb317a626e40738067179604cc75c8189034a2f1c05c8e9f02c628744f78a3d040a1b9462b4eb9816e34b45e281331d5629ec47589b9015e009c007805701ce019c34986ff1d322f1c1e98e9f02c6287c4f88ad3051e13241ba84f117a23ab42a08bcf199a0eca755ceb31d553ade2ac8bd09d6b11f424483f29d6726e43308eb19816191c3f04eab94f6047c0138e809cdf27d45114a7b937229ea297c52f179d29ee05786611cde2f1c37f81a50fb61eb453d4e6f9cde191c05b8d2d03ce02e41e98eb117a213c42ac8eab052212f460f44fd89fa2632758c0b71a5a2f14737864703ce02e474f83d300ce0d041c083871b6a13245e78eaf826a3592756c50b156a317274fc3d3089e3a7c755c4f10ab939be7378ea993723a9e752834107a6210c41b87f110f20e02752c3d311a53a8e0528099001d3a861d98bce9d3f38645e84e8d943e142c74643b987722f3a737c0b71a5a39bc74cc66118161bfc05c4d2d822634b205bc0af11d61984029800f005a009c014869318161bfc74c828d057e0b0405b864d13721f7205bc053001e009c05b8e6502a93a660578053001e00a4330802714f70a3414a84e504a902be0838a7b015e193414686851cdf26e43f040af820e29ec73780ae9b4336840034e7791ae25e2737c1a5051902be006800b015e02c253dc10701c229ec320861694f7041c06c8d2d0cc239bc6058a7a815f213c0574e6f801a002c47580b10dfe069474086929a5b19341ec818294f726e4006800b11d629ec34981a50fc2191c32680b094f7041c3f0800d0016191c326858101660b9c74c48eb8cc21a0c34888eb1cee0a3414a8d2d09ca39bc323864d14f611f410d864b03aa0954005884d016529ee27e84e51a5a1a44341866114f61fb440589611d3209540e8821b087e10e43d689b913453a66005800d01be02cc1e983809cdf23ac34882950d061f844e58e6e941b278c5064e778d0639dc4e587e10c8e193442680b98172002405b4e7791d61a4414a8e6f900629ea609c1cd16bb197451989e597562c6247bc7e91826001a475c2570cce019c0738027020e047c089800f17aa2f1401d88eb178e39bc1a5837106ea39dc5ed8e9917a602e43728803106e1fc442f835d10fa2f3c4dc898911ee0fd409a8163143228744fc89ef140e28f457885af0b62162c2c485630aca1fa45fb8b5516ae2d6c5ae89d713b6278c4f38a2514662c744f2819f0cba001c0fe8205019e10a411981cc9d33191c40188350fe221e44dc88d29cef213442580b89cdf23ac01381130d0639dc13f8e6f083a202c1a082f29d2f1b942d84e6f9cde02e432387e1119e0dfa73bc8eb004e044c3488e770172200c4258a7b051d3a364f88ad30a893a2e20e82f29cef0d04737c3d3100621341bf8a7b883213f447b49eb93d629ea736c3eb039a2a7c5d58a329cbb058c50c89f9161618e431b858b1cb316245fb4e538696130c1cd8897134139361ac83ae99672ad40b548eb804e041c007805300aa044c5e280e70d221a0c0338095190a23ac69684e504fe13c421c82cb19662f42475c9b90d220a3c11186830cc21f6c3c988eb07ae0f040b58bd1179e286409a89f914ba39341208bcb1ca3142c15948eb8d061f6c348828f0cc223ac726c7ad04a923ae20983f1097a13042ac849511d60bcc1bf4e3f924620641854e238b9a31e26eece071745369e31b8d9782ca37745854d8787822f6266ec30b07d629d45d58a9e9967039c5e2844f0d121a44341866104aa26e43f0864102d6048450f828f13e213245698546990b086c110805518d3009c0074c35812a02840074c3384362f1a5fbc5cd0b9e218e32e87e910c62c725f8c7ad13492f9645088be976f1e4c4d24b8781e604cc0b18a1b143a27b44f78a53147a2bc413982030b62089411481bf038631e259ec9391006216255aca211b2e1512558c0e7070d2abe40d85ae954f137c27583f2946307344718c3514612a7651684ef09c60fcc60f83b4945b15742ac8519183d28a64778982941b2d6c3f449df96b21fa23c5c5890c711a7e24083f28ceb146412082ce896317342e88c78876b147c2ad42eb8306061c0a28d3a842f1dfc3b686648333025c051800e81f3279c51640ad97a2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c09a81631436287c4f689f114a62b4c139822311a6086c51483ef09d60b8c4f18bd10a8614046fb82d112c221f40b68380945319fc345865f194e2f143bb8bc909921dcc5ea80f3026a058c50f89f115a6234c10d891b145207441f984b3097237da469c44f0916301219bc2a1186a02bc3bb80a70fa60f4c32f8ca70d1619fc1ad88d313c628a419b8db694531a2c33f86610cbe086c701844307e2156c27f49e387da121469348d3986a0d6c1e9814f0a6a0cec1d746eb923e159473343b7829e092c29482d08543019c05780a70fa60f4c15080b117a219345e287771792197c6538bdd09aa2f1c70c87731d5e2f3c3238a29076e38a473243b785c60eda24bc4971c5210f416742a1815e1ddc05386470c9a1dcc5e38bc9178a2f540798bd30cbe329c5ee874300ce2f2c09981631436287450f89ed13de27c45298a3d15a61bac5e884d51c3209cc1508c56909739345e742a18dca0a82375c0af014e1f4c1e983c19d72307c26f851b0ab10d1e2ae8eb10ab5029e4dc83c111a60f041a389b9014e2f1c4258bd319ae2f6c3728bcd0dd6113c057877717921dcc5ea865f194e2f7433f866700ce225c6a488b11b621fcc5e78bd10fbe1e4c3d6899d19fa2f2c2ac80e7028613245538ec10846162c4f18dad031a2c54767c2051d5327d45214ea788ee2a9a1a3c3470dd71bac5e28ea71a76040c7544ea7878226e475c8ea69d9b089c1128dd09d97070c4f04ea793722f340538bc70782212c5e980af0eee2f2432f8ca717ba019c5e88cd717b6234c6d8c6e508d213546a488b10fe62f3c4eb8ad113de28f45408af1173e080c102832f065a326c4948eb3031a062c17082f713ce241a5c7cba9171d2c7658e865c814f1bac5e283c1015e1ddc32f8ca70d1619fc0538cdf0136040c7538183024631c406d8bcf13722f2c5e68bc917ba1f7c3c98ebd17a213542858cd717b63b2c4eb821b159a06f44fc8db09d970e0c20684ff07e21252764c40f05e50b361668bca9cbb0b3c5e546eb815e19fc37589b90fbd1bae05787c70f26019c3b98bd510962f4c3bb8bc901e60f0433387ad179604cc72e88d28783212c5e980af0eee2f2433f866700ce0f5c1e983d907822f445e68bc501722f3c0f389b90fbe1e4c3da87ad0dd62f2a761c3811d3f0b5c197484b815e1dcc5ea877717923b0c5e280f30cbe329c5ee884b17b63b245e883d71d3d3b2603384d502d6287c4f88ad30a8e11ac2368b3f967e2f1a761c3d91d3f26e474f88d29d4f05140c14e7783861b441014e2b911e39da455c55f0b610976455825c98b331645e5416d804e03440b681209b4303cc669c54718d72b4c4f88a1f02d52bd66be816a945b39bc0b5484f8e9e08a413947c99b4208f230dcd3b020631ac6d943b787a636d41c043b593e62bd21d9c91f0b610d761f58cd3047909761ae83b2815f26e433083b704ba1a0405786410c361844752810b10ee179a058c3b5145902be12e86ff0cc21bf405783b7109e02c469d8a291d4e1f2446383d30cbe0d0441b8db3070221f44cf89a5088a2462058c25d0dfe0edc427800b001a02c432681031d4d09760578bc9076e213c5e983d30cce019c3f0864d0c822f145ea80f30fb61e4c7618bcb026639740b18a1f068e213419d83411b6627c475c8bdb15a62f4476284c904ba30d41b1838101a20ecc7154ec78a16150a12ec4c900ce2f545e48bc501e604cc0b18a1d13de28f450c89f914ba2f4c1e98bc7145211b43728381040a2e1c6da825d1ca22f3a762c37f070e0d8c61a8a289d871eb43ed4ebf8c3e16aa742ce8517b928b65538a2c876b11cc1da4eb18a3e2a9a514c02714520482522c65d0f46291458c4c9b8b1616ba5adc88f1617158c3024a9188da32ca514c00d01610ede3308eb1076d278632e8b1d16e206fc4f08006876f0edc05c864d0fc21a0461e8bd517a62f3433086fd17b62f1c23786c50fba1e4c1ec80af1792199c0338a9119fa039c64d88590fe6234c44b87ad179622c44ce8bcf0ab2050c2648aa708463b042c58dad161627e451d8205031a278c5148bdc93c7162c6d68b0b13f229443b18ebf110e1fa45ad89e304e62a8c11383ea9d8318e46d785ae9d7f162c2c48dad17ee2c3462486029cb308a41128c7899fb02e41ec864d0306014c05a800b005633f464d88589b5b18dc72c863899fb1fb44698381070e0eb426f836a987b045c30d4a91815e2f241db8bc717a22f3433080b90c9a1f8437e8bdb08de1b143ee879307b22f4c3338067187a2f3c64d88590fe6234c44b87ad179628a40a1850b17ba13542a38cfd159a2b444fc89ef15222c2c578839d1baa2abc5fb4c9b903e234a61ec3b7017219341ec8c3c93cf326c5c743b7815e1ed437f87e10fb6193432088d11d7a1eb45e888c711a202dc5e2879303ce2f4c5e68bc90cce019c5e589e70dd60edc5e781ab005236b402b80b29d7b3ae423a8481154e37242ac4eb98aba156c2758dc8930f261c5ee4e5d912e35243f98e5c9d03071c63943b780ce2f145e8813302d2287c4f88ad3016e23441db8bcf0a163a0401580271d713a065e28bd102d2287c4f88ad302423a0434988031d163ae61c38b178992150a1dbcbc5179a02dc0338b170166048474080570d260edc1d988031d1614041ae838719aa13245ed846b1b992c5e033802d0056) (ReplayFast.packedGroup 6 0x2f522bacbd50aea2f4a2b9cbd50ae62f4a2bdc57b17a915fe2ce85e90afd18363068bd48af315e45e9457797aa15dc5e945b38b662f4a4a0c94117b508861108bc6843b08745e3421f843e2f1a2a9c55317a1156e2ad8bd0995b2f6c5e78bdd195a2f5a4c6c98d17b926264c48bdc99032f6c6408bdc8abb15745e845578aae2f422aac55517a102d60f3859d063e02d2329c8b90b3a17a40ae86528c9f1ed42f488b90b3a193a42dc59d123622e418f885a8cab1ed40ae88b90b3a195242ec31f1236167445c885c8ca31ed40ae85e90b3a194204ccbd301322f32055cbd3178a02ac5e6417782ee2f120b9c1731789028e5e980a3178d084e1098bc6841f083c5e340a997a62f140548bc6813f027c5e2409b978a026c5e340a597a602945e640a1979a02845e34b3f967e2f4a04ecbcd013a2f12048cbc501222f320bdc17b17890bce18f82f290b3246c2ce831f10b1215618f891b117221525fecbd717fa2f6a304c60917a917862f08bd48bcb17a42f24ca999522f3a2efc5df17a917762ee8bd4816705742ce831f016507860f3829703c1054e0ae829702a505561c4815d02a9055e1c4829702ba055a0bec17d17890b461688bca85ab0b545e542d385a62f2a0bfc17f178906160c28bc48b0b17a42c241bb84ae06ea0dcc1e7037106d612b81e70369160e2ce85828deb2f4c37a8bda8de32f5c3788bda83bb07745e541df83be2f2a0e9cbcb03a62f1a278cbd109e22f2227bc4f7179135366a68bc889e72f742798bd0823304645e4411382262f2208bcbd5022e2f121e8cbcd07a22f121ddcbcf07762f321ebcbd107ae2f621eacbd107aa2f121decbd1077a2f3a08ec11d17a9043e0878bc4877f2f141df8bce8bc717a42f1415b87120a5c0ad415987120a5c0ae815887c70e2418f815d117214e41f1418383062f120c0c1811789061e0c38bc4996f2f6c5e58cb717a1046e5ea811b1791042e0858bd4820b2f540828bc482232f540888bc48c7f2f4c5e2863f17a9190e5ea8bd70c862f1231ecbd917a618f45ea464197aa2f643208bd68c8b2f645e2864517a91bf65ed86fd17ad181e3038bd48f0b1e145e4460b8c162f523bacbd70eea2f723c1cbdd0f062f223becbc917ba1df45eb4ca797ba329c5eb47cf8f9e2f5a3b6cbd50eda2f723b3cbd50ece2f5a3c0cbd50f022f223bfcbd50efe2f723b9cbd50ee62f5a3e3c7c717ad1f4e3e98bd68c1f183c5ea477997aa2f5c3bc8bdc8f13095c2f487b50f111dc65ee877117911dbe5ea876f17911dee5ea8bc90ef62f5a3c3c9630f6a17a43c3478d92c6095c3da85e90f191ea63d48bd68f631ec45e547a58f4a2f5a3e2c7c517ad1ece3da82970f651ebe3d78bca858f0b1c5e547ad97ae1eb45e547ab97961eac5eb47a797961e9c5eb47e18fc22f5a3ecc7d917ad1f5e3eb8bd68fbf1f7c5eb4bf9979e2fe45e2478f92c6095c2f4878e996b2f2c5ed8bdd196a2f5a1e5cbcf17a20f2c5ec43c387862f421e4cbd1178a0f245e749b797b626dc5e849cf97a22f6c4e78bd687bb2f445ec83dd17990f865ec8bc507c22f42089c11317893bbe2a3854308a2117428183ea9ddb1b8c23687c31dd724a4774cb4b173f2e845cf4ee7934a11144cf478597ba1e145ea42cf859e087c16980d903310f0e5e683c3179d3b9637f86f30cc93b8e042808117a61c263848bc69c1326944d3895112123822770c955066e155c277897f07e61f6c48b86ff0cc93b7e041816a9dbb10140ce4edb8266059a6cbcd970c713b66241847707e53b5e099813517962f3c29183bd0aa527962c8865d13ca2b9219ec383067a0e12186c1d1061a11e42264ed5890a068c1104ec5938a329c3ee4a21824a3b124f9ca21065a27cc5424ed391b2063c36e8db9840a36e44954ed189920e1a762c0e9044a05840678a191786281a2a7c3810a9e0e1254dc2fb05f223da4fac9f5153520f6424883c9d63062410cc219178d39964618e4d82ce38a65bf8e1996a228826d8c27304e203bc074818d1ba133f646c88db038d31a60688c6898631dcc6184c57903e20844d44c058fda1fbc42a4a5d8c761f743ef87671815294e0c381111b8a06120e3c1c707d528a637187c085970b2c16886bb03c527e63ab87be93df0d6428b83b0846f2d1c5a589f913de297451e82af046e07f24f8c30d07da37941d889ed80a6036c00748d380ce020c1a48bd305ce20f641e87f08d3f0204323c6e31ad51566235854488eb35bc0b5433788ea1a7a10dc5010a1605b61658bca81731394273878c815f0e0c260828a814f02bc33f868b014e191c326816d016e02e42ac83370056003c02a821b100e3b222acc8d1014d0cde05787730eee029c326864702da02dc46980b90fa62f2432f8ca717ba0cdc26484d506fa2f442ae8475090215644f1c4bb07e5234e0138120866f029c323864d02da02e405b8bcd015e1dcc5ea877717922f1407987d30f8a1a2c33f806711a6321419b838117a236842358bdb19aa2bd441f8d4910fa385a469c44f1b422f4423a8481154e0fcc2ac884d89760dfa19bc67f0d16086c330865f0ab60d1c2218e0282db0d0405780a7109a2f6c0b683d30eee193432387731d8a36ca150c2e3084105b626482a1015e1ddc5e480a70c9a2f143e983d30ee62f5407987c50cbe329c345867f0e861984033891b066e)) (q (ReplayFast.packedGroup 6 0x8345e3448397b6120c5e8447797b611dc5e8420984122f1a108c211178d123e5ed8bc7091e2f42632cc6517a924c64988bda926f24dc5ed484597b621145e9483997a620e45ed484997a621245e64c87990e2f6a41dcbdb10762f32499c93317b524e649c8bda907f2f6441f8bda90832f644208bd29887310c5ec4c5598aa2f62419cbd910662f6a41acbd9106a2f4a463c8c717b131166228bd889f313e45ee44eb89d62f42277cbdd09de2f42648cbc919222f7227acbdd179213d45e8497f92fe2f724c0c98117b90a0e1418bc889cb13945e444e997ba13a45e444e1979213845e845c38b862f4a386cbd317b61c345e34d919b3e2f62173c2e717990cfe19f8bcc86830d045e64335866a2f322e4c5c917a5211e5e6884717b5361e6c88bda86930d245e642e385c62f32172c2e517990ba61748bcc88ff2f3423f8bd088e72f442398bcc983f2f3460f8bd0981f2f6c6078bcc99972f1c6658bc4891b2f6c5e6848d17a1210e5ec88431799318e6318bd898cf2f4c6338bd8906f2f3441b8bd898c32f645e28c611799185630a8bd48c3318645ea41d583aa2f1a2cac59517a5075e0eb8bc681272f4c0498bc4812f2f4c04b8bc6812b2f1c04a8bcc811f2f1c0478bc4848b09145e4424b84962f2a126c24d179508fe5e4823f17950b061608bca828f2f3c0a38bc482972f3c0a58bc4828b2f140a28bca829f2f3c0a78bca82a32f3c0a88bca82932f140a48bca829b2f2c5e7814d17891dde5eb87771791239e5ed88e717b91c0e5e98703178d1c165ed8705178d1bfe5e386ff17ad22c65e788b117b105d60ba8bc4868b0d145e6417182e22f121a1c34317990f165e78bcd078a2f121eccbc507b22f621e7cbd1079e2f3269ccd87179d23464688bd8919323245ec43c7979e2f641e38bcc87bf2f645e683df17890f365e78bd9079a2f121edcbd1178a0f6c5e643d397b20f4c5e645518aa22f423b5cbd70ed62f22606cc0d17a9091e1238bc898f731ec5e446178c2e2f52308c61117a9184e3098bd497cf2f4c5e28be717a931d65ed8c7517ad31de63b8bda8fb71f6c5eb47dd8fba2f5a10ac215178d1c265e9870917ad082e1058bc68b7f16fc5e945c58b8a2f4a2dac5b517a516ee2dd8bd28def2f1c37b8bd28df32f1c37c8bda8de72f5c3798bc68ddf2f5c3778bd298172f4c6058bd68b8317045e9470b97b62f5c3858bc68e032f6c3808bd28df72f5c37d8bd28e0f2f4c5eb870717b51c3e3da859d12361c3a49ac93517b5047e5e4811f17a904565e48bd5022a2f120b7c16f17890a161428bc884ff09fc5e44107820e2f22081c10317890a1e1438bc885030a045e4417982f22f1213cc279179104365e4810d178904065e48101178904265ea810917911da65ee876917ad16de2db8bd28b7b16f45e945c78b8e2f4a2dcc5b917a518ee5ea8bd70c762f4a324cbd717a619245e24c7197ae34e45ec464d97b22f5c3268bc497e72f646ca8bc48f971f2c5eb493d927a2f6a3e6c7cd17ad1f563ea8bd6919b23345ec48cb91962f623e8c7d117ad15362a68bd0927f24fc5ed49b393662f624dacbdb136a2f5a4e0cbdb17ba27045eb49af97ae26bc5ee49cd97b62f644e68bd093972f645ed89cb17ad26fe5ec8bdb137e2f724d5cbdb13562f724e1cbdb17ba270c5e849b197a226c45ee49ad97b226b45ee49c797b22f744e38bd093772f644dd8bd093732f644dc8bd6938b2f645eb89c517b927265e88bdd13922f5a4e8cbd117ae27445ec49bd97a226f45eb48cf919e2f624e9c91b17e523d64b1891b11e91c4e48d859d03ce1c4a429c91b12c622e429c87b513a5095e2ce891b1172214a090c2570bd2057409048b7979e31c45e248578b3a22e418f88568b2f16742cb45998b3a16621c4c389117222da45ac8b5179d23ee4b188fa8b0317a42ce858091f3246c47c4c9397ba324c5eb43b187622f3a14ac2951791316e5ed8c5b17a532866508bda92c3258c4b04ca597b632945eb425384ae094a27fc96304ae14e427f4251852e095c12841b384ae079c0d94c9997b62f3c64c8bdc99172f3c6458bdc99132f6c5ee8c8917ad0a4e1498bc8851f0a3c5e4428b85162f22146c28d17910a461488bc886cf0d9c5e743ad875a2f3a1d0c3a1179d0e8e1d18bce86b70d6c5e7436586ca2f3a1b4c369179d0dae1c4836a9317262c5ee4985930a2f724c1c98317b90ce619c8bcc87530ea45e743ab87562f3a1d3c3a7179d0cee19d8bcc86630cc45e6433386662f32187cbcf061e2f3218dc31f06350e961d28bce86330c645e7431d87120c7218bc317179d0c4e1898bcc9233246c48c41e5852e07920f1c1e703c506de0f38257036d320e6418bce8927079c29c831f0925126648d831f03ce126224ac91b063e14e424a44e789ce2f7226fc4df17a10d661ac8bce89c72f742718bd0992f2f7464b8bce92b325645ee424984922f22127c24f179514862908bd085870b0c5e5454b8a962f422a4c54917a114ae2958bce8a37146c5e84517979e145c5e8451d97a214745e742c5858a2f2a15fc2bf17950b261648bca8a6f0e2429c82970a6d14d65e58535179d14be2978bca8a5b14b45e54529979614a45e7452797a2149c5e545258a4a2f42291cbd11796148c5e7451f97a2147c5e5451997a214645e54cab97b632ac5eb457d8afa) (ReplayFast.packedGroup 6 0x77448c899e9dab1b7c76a8ee397b62354770c95113090a1e1f68c91066a017c19c8bd31daa2f6c46a898d050e108276ac7930f3a0b344a8828113112f4e0d18c8c835b2fcc51e81ad0c8915fe47e8bd2835b0fb40be857f0822106c0d68349116e20dc02d831c8aff05f41f68c9107de0a2c14a873301b21e0c12a8dc505d200e4421857e9b3336643e04a3d8c9a0fb40338d3b199605dc0b98dab1daa324451e8c6294871a1414a4a3d88da290c280854515a22b545d08b51147a2d3c10287c303123b663a18294948711b45218ad916a628a43c9879d1daf08fc1684a4395ae290c2a2820503120a2c06f823f199a142c6fe4ed582ee3b542648dc69dab19343228759199636ac6318ec988da35ca762c99713053af63c989a69d77043c45b4eb986b6040c1be4eb58b0e169a717ccd90f692da662088411af12d663f48b69172a2d62639c8e3000e38bc5c14bdd8c0a15845ee4c21984231ca753ca57160b2df45824aa3954631ca752c2d31d471ce41294e9d935a261474dc9511b653a460a68dfc9d1702ec0074a9f97562a7c1f54e0995aa318668a87c0987722dc0be4bdd8c0a180c2b18bf697b711b45148ee912552f4e1f689ad1162318463388431b6619143268c8b12a21b7c29a899f0f3a1f045a78b51174a2f4c46a841913a624ac4c4846d0e5a332c72287b297a7260c4c2872d19221ecc32f87888e031bd4380866497973524773485d883e1a440dc485b90ba1fac42d4bc79d6e157428b8c1e859f2f4c5e382cf17952f5e5e38ee517ad2f667718bd6979b2f345ee8e0917b52f465e88bd717ba3b845e34bcf97b63b645e84bc99dae2f4219ec33d17990c365e38bcd179e0c345e54b3d97922f1c76a8bcc92372f645eb8ec517b9153e2a78bd0907b2f6461d8bd28f6b2f4c41e8bcc863f0c7c745459d863e3b2229ccbd11d4e2f6a24bc31f0b3a2cf2053cbd9014e2f5a11bc7b5046d079e5e7853903ce246c24b8bca9af32f646bc8bce9c072f1c75a8bda9a5b2f4c7518bcc953b2f445e68bdd153a2f2a33acbc917a219d45e54bc597ae2f245e28d2d17b136ce5ec8db3179935266a48bd8990b32145e340af815e2f22165c1e705962f2a6e9cebb17950a861508bcc987b3a445e549ef979e27bc5e849f1979a27c45e74aa7954e2f4230dcbc5179a186c5ec44fd97ba13f45e448d391a62f321e0cbd107822f32058cbd1179602c45e64bd597aa30f45e24c359d722f425f8cbcb17e22f5a618cbd91d4a2f3212ecbd904ba2f3a1dbcbcf076e2f2a1a3cbd1068e2f2a0cccbd303322f1a529cbcb17aa294c5e24337978e0cdc5e84c05978e30d45e648eb97a23af45e345e997aa30c45eb40b98f6a17a405c48b99172246c18f8c0482bb0c7c2ce81e711d502de18f859d02ba02da52ecbd517ae29745e94d03978e2f2c5e28dd317910a5e5e382971c05258e5ed89631a062f5a661c96317a2330c5eb4e8397b62f1c7418bdc9bcb2f3c6f28bcc9d1f2f345ed8e9b17b9300e5ec8bdb18062f2a731ce6317b533565ec8cd517b539fe5ec8e7f179933366668bd89a772f1469d8bcc99bf2f1466f8bc69c8b39145e3464b97922f1c5e5864b17b51afe5e586bf17910bae5e28bcd05d62f2a056c7b50a7202b26ffcdff179539d65ed8bc91cea2f72651cca317b537de48d8bc71bee2f2a73ecbdb17ba39f45ec4c59978e31645e2489383ce224a744cbc7179e2f345e28e8f1795384e5e68bcf178a3a245e54e0d978a2f3c7098bca9c0b2f345e58e9d179d338e5ed829712c6338c5e34de997b638345e54de797b638145ee421797aa085c5ee4dc5978a37145e54cd797b2335c5ed4d27978e0a5c6934d3f97b234fc5ed4d939b262f6a6dacbd9179e36d45e64dc99b922f426f0cbdb12c6379c5eb4dbf979236fc5e84d0592c634145eb4db7978a37a45eb4c3f987e2f3a6c2cd85178d24465ed8963122136ae6d58bd89a972f646a58bda99f7258c5ed8cfb17ad35464b18d509b3f258c6f08bda99f32f1c67c8bd69a572f140f38d2b179532fe65f8bda99730c7c0f38539197136565ec8db7179d34f63da85e912c634f266dcbc719b62f12456c8ad17b1327e5ed8c9f17b922ce4598bce9837306c5ec48a991522f624abc95717b925464a88bdc84f709ec5e4428985122f2213ec27d179106b60d68bc8835f06bc5e4490f921e2f6a484c90917b509065e482411795090e5e48243179523be4778bdc925b24b45ed492f925e2f6a478c8f117b923965ed88e517b925f64be8bdc92f725ec5ee42b985722f2a15ec2bd17950aee15d8bca875f0ebc5e7490d921a2f6a0edc1db179513ee5e484fb17b923a65ed88e917b923ce4798bdc91db23b45ed44ed97a213b45e44255852e09520d4c1a9178d06865e381a1179106965e381a51791068e5e481a3178d06ae0d58bc6834f069c5e341d983b22f1a5facbc71796246c5fa41cf978e073c5e54207840e2f1a0e8cbc703a22f2a23ccbcd08f22f1a2c9c59317a5242e4858bda992b2f745ed8bd7192a2f3a4a9c95317b932be5ed8bcf17ae32bc5ee4c7f98fe2f3a4aac95517b914ce2998bca8a6314c45e7493b92762f6a245cbc717a2122c5e6447b97b611ec5e6447d97b611f45e3448797b6121c5e64481978e12045e84485978e12145e6448997b612245e3449197b62f342488bc6841b))) (q (q (ReplayFast.packedGroup 6 0x2140b48eaf143a13245d0838715023a7a7c3c74310b22fb47a3858318c31a3c14a4bed8dbe13247078bed1dce2b543c98c60952f3e0c41e8cd51b662a5c042846b09923aba7c2ceab0c32231c43f80e30fe23d9c1b585e7104212ec39a89a89f071fb4402861901c60dac26084b505213de60428eae952f0e1c7bb803706d6160c260868f052520364068582892f2df454b4341892e0d046334b4f8c6e172c30b43419ef20d0427384f907e635343ac84971e7e1d0c42189ad1a92318c6d986df12a2260c4408ee711aa23e44e985dd0bc21e4c5ed865f0d0611e460287b31ee90d0624b8f791e7e1d1c3ad87531eae383c1c08c67099204d463186df17da2b4c56a8b7d16a20cfc1a08a1f169e05a43e080830f261e740e885330c953e0613d8e5c97db1b7c09a84230a8e150c227846d08c2142c28181d107d62a945a18b1f17da19746b5869500ce323410f81a50e1d192e72e827b1919125e7bc84c91e7e1d0c24b87570eb63d5c27b83811efa00dc0198eab0c7a04d40428eaf02d2113c2358469143e192c5be850b15a6150a24bcf7909923cfc24b883d19aa1826042846b1d5d125e4d68f791a9a1d6427384f907e61d0c3f687ef1152254462089831dce220431e84970f261cd43048135010a21641c08d6b11ce0bcc3708665005600cc7224f7f826a05a2761c0e71d853de63a1837f070600c47ab8f791e8a3dea7bec80705e53de61bf83831eae1d0c7bc8f7b935a26327bccf3f026a235417382e301ce318c633833f068223e44e986df0d06059c50f8b7d174624ac23682209eeb074410e4f4388da020c6594f3f8e863d0c4e384f3131a3dd41bf838300623d1479f4f758e863d0c27989c71312263479f8f67001603547a283869e871d0c3ab875b1eae13c41c183871e7e3dd47bb836b0fda21fc30c80371e853dde00580e301be185c30c82930c7a203434785829eeb13c47b8c4c105213d5e3ab875b023d3cfe3a18f711e7e271c2798f5713113cfe7b887430eae1d6c278811f1e7e0e1a7b8cf710eae1d6c2788f73823e0e0a7b8c9c709e60dfc19f855c9edf145c28e83f29edb149474c4f6b93a60a4a7b4c0db07053d9e43e84c306d53d9639f82549ec733641c14f619eb6003a7afcd4d070d3d760838119001d3cde60f8f3707e53d6e0838f489b4704646d14ea385a63a8c0b64c6980a631a27accc1b10fa0ec2564cacb15913d5e43e8db29eab1a342c14f5381ce0e0a7a8cc1f0ab93d3e60f851d0aa93d3666c87f09e97042c7a4c35b07053d1e08e8da29e8b202c18f4f4385e6106c14a4b5d96ba072a7a0cdb507053cfe19f8db310fe185c466855c9e7b0d846d94f3b86ce0ec279cc1bd17a527b61d889ed1d313cde28e8dd9103e379402c882108993cd602a844c9e67198c12a4f31826618da797c0851b213cb60d2821c9e5722344604f298a6a0ee2793c0150cde3072415c82b06353c960408f2382d63c8671488c29e3f320439889849e3b261478dc95118b53c66197865d05c22c7c5a18a6e9c9f0fac72788e29e2f11a46b94f1589aa1d6c37187c316a62b5e56c8ad713ad3c4e46a892a99af26cc66b4f11842e260a787c6e11b213c3636287c29e17021c1978f0991862a045d08b789e0f1b8c3708d869e0b2d345bdcb7d16f6230a781c7a717ad3c0635d8ca69dff1b143f04efd83a6397277dc1d3059d35d66ba85589df3287c1028b7d147d046e08d800e99cf287c67387c0835b26b40d64a9180ce2a4459f41ad835a318a77bc50113413bc636f86e3167d14de29b89a69dcb0a54069828e970f08fc1474a23831208120d6cb871dea06b46338db3118e1b7c4a884f91dca26143a188d50826107c47987c316a62d3c56c8b5114462e94495892108da23f44cf872d0cca39143d8806718b92e1e77a81ad07da31c43208ef1099210346488417083236cc463895113061d0c65387c5134a267c28086c119f2020c23686e5170e373409a85349de33b9477a864118e206b43be8ef10f8a03cc23686e51dbe287c5be8ba3118e36cc4a8899f130a249e47e88d5124d3bd66208ef3915236ca778cca7118e1ea42428db312a2267c4c286c1083e33e2772ce9b13113b8e6328c409d4b2b4c5be8a1f147b04d40b3457f85c628f219dc7830ee219920d6c61b067606b4174857f1b6626b47524ee185c60d22752c98510ea310219dc1ad07da26b441b833b115e0c7402d81849d3b0404086800e947b33641bf41ad919a28f40d68db305d23b842bfc413083a0d22174c40d082a0d220d6c64d035a2fcc51e8c630dbe19143ac87c316a62b6456b83ed1d4a113c2368e9d05d2132420b85430a0220dc6d988c7063a254464589a51c8a2462174ce9d05d23b8c00742e99d3a318c752846d089e19340d68bf30dbe19143ac87c3169e2d445d283ed05d2069c210883711aa0c742bf89209dc7040c6e34e9d947a318c752846d089e017c74e841719193a76631846d19b6107c74e4ea58c9a06b45f98c630dbe19143ac87c316a62b6456b83ef0a8a151c28084c91b8e043c081816f001e0c3c02f850b1d4a086a76ac7af04a50a1e2428bd2835b06b4080810d001e05bc1f68c9117e6193451e8c630dbe20dc6d988cd118e0a1c76a8485034608845e983490d6a1074387878313193b56080810d001e0fb464886df1daa3b8c3c9879d12a2) (ReplayFast.packedGroup 6 0x327a2bfc3bb0afd3c7e4728f1e9dff1b7c77f4f4f87e23d3a83ecd391eb539460988e509b6f1b8c6db4cdb88da336a637c50d18dd32761ff8c9ca0f711ac495504d93624132825c9b120953ed61e18fb4978f0f0c5e34fef87a23fba7f0c3d11fc13eee1de8fba9f7b0ef47de5079877a3ee27d8c3c91f613e764e78fb09e4f26dc7ce41f583ea3c9a75cc9ad1de90f061e783c0996b270465a430d8a5e0c32058c3cf016127be1de89ee98eb26d463a4cab8de232aa649c9af192530363b68c0c84bb34e412e4bd58c8a2f52457c3c7115d3a3e1df8eb8890f121c747507782021afa652c9b519492fe61df8bf89dbb008476e48938d82224a83ac5231bf941ce62c810519bd184e146861304862f8a838d06504823bf63d88efca0df1cdc4b0506d9d6e157428c83369f0b1e4c7c2506b83120a3208dc151001d0426084811aa0d306940d08582a0cf069433250658f021dbc332506383420a32830ccfd1255417e14a8291034208fc007505d840a062414a505b8e5a199282cc76917ad410e2808dc90566068c8215057923e0cba7c4c2f70659244e3d489131f11415638a8664a0a71e746b549e19cee2784101505183861e6c15a504f9f2e16c2826d03f209213bc6e4504ba06613bc2718dc9183e156a817d02f2065412675b855b09c60cda823c1bd0569411621c8291052a12f420883f2a087088c1474fb59f6a2f1c2398dbea08313bc27183f2a07f157475b84811b9140f611182728b0b172410c81a50b0940ee21f8dbea0731f843ee90378f4a302a81ac18b04ed40ce2ae8eb708fe3722818c79d145140be6df84730a42156a816c7df0eee1dac3d48664a0571a140dc502985161e0c0dc5027840608140e081bf031a062c6e844b18c0612c430250258ac216c2811c65f0f6540865ce892aa03f406c0888105116e407666f8184a037061c0c1814719bd406636f90179f2605aa511ca3f144540561108c8d05d21ad418781e4a0273ed419b851709c23ada808c51d0a2e0cdc1f984ef0ab9403e3ee87e10f4a2f5a806c1330f3a4012805c1330f3a4002804c2b304460a2a803c6df0f85401636f8d6aa007198438750018eae1efc7ffcd6902cd3ff66e78b5c9c971fa42c88e4b16ad3fee17d82f71a493ed62ae8fb50ab53fe63ab87c29fef14941d84adf96e22b7a7fac08102d53fce27082549f3f1e9c7cf4fed830a3fb40c34ff18126027c6e2800f0206060a7f7c2eb1fc23fb60878dc49fd7043c0074b1f963e19727f4c8db12f13f9e6e485549fcb180c2e885cf11ed3f8e1ab83949fc306140c181031a753f7e22d8fdd8382080a7edc347066e137c28c8eb69fb30d641c14fd783420a2a7eac359066d3eee7dc833709be3eea7e9c8d90add3f461eb84f10aba3adc19b8517097604c47a98166852f0a2c69e8733052d3f3e2788eb693ab080c73b8205038206fc00389d513b22ea45d58a251722241c49288db11b2067a469c08111a53f3660f8bef13dd3f2e30186050b9e17442b1856511ed3f261a38539196d3f1e3ff832e9f8b13c465b4fc38f66197c47d4fc189e215727dfc3591bf93ef67dc8bcf0a723eee28b8eb69f7315742ad851d154d3ede60b8a1a9f6b14746df4fb380b60c6a7d8cf991f5f145c28e8bcf1b7e15727d6c4831b913eae01a85829f530bec1964fa780a6056a7d2cfa10dfa1dac7d1c7a70fb93e863f087df0eee1dac7cfc7ab0cc93e767cc85211b9236fc7cdc4830ab93e662ad8eb708ee36fa7cbc6790046067a7cac7270e3e0aba552caa507d53e4e6b487c29f23090c72e4f8f9b7e155a7c6c1a318653e2e33186af1f13267c4d384bf12c12f76148828f005e06e2581c18d031e2382579cb49169a2ee45be8b0315e616bc2c5858917b93e1e22b832c9b1b2ea46c64c8f80ce323a712cba91c493e1629389a69b7719746dd8afa9f0730cc0dd8f7b843e00a46194f3f8e161f8273ec5191cf93cb627a855c9cfb147c1f94af18386080a42ec291051e00bc42e4a819342287e4748dc88c130cbc568834197422a0218fca1f06821d0c30487591a9a0c7c41e887d15e10c7e50f86090eb235341a08743063e03547b38af1935a262218fcd4d070e201c5788e7d1b660c7c7bd4e7d900e353443e8989131626fc5f6c9d305292bc66a68387100e002c0198da31ece0a4c4c484c1137e0dac306c7ef10b1182650f83410c1218f441e8879135a3102304ca1f06821d0c3048af1135a1832578c4b506ea2fb430c460d931a26244018f6701aa3e12304ca1f06823cfc3a1880515e223343068609131a0e1c34680370b05182609a84c9096a13e41f98e7d12a233543048db29cfb20143a1898317961a343c9858311f200b401a8c631cfa24e449b8085043a3bbe3708d6a95e32bc425a83750c2e2fb643f80e306d52bc64028af1023a03542c18f670d1a262a578c617070e21fc07180371b663d9c7a2898a952f12d41b54a1f8e863cfc1a087571eae1d6c7c18f850abe1d4c3a38135152e1fbc43e887906c20d8c43f86170c7a23347c3844f143e21642368bed180a0e1c7a382e30b06003c1f9868103aa3cb250fcc63010a11742288169143e28745be8ba115a62bc469f86c70cba2c7c5a18aa51dde13341f54f878e863d5c3ab83411e7e1d6c7c18f85152e21fc30b88cd0c7a21e443e87ef026a1d4c3a38f8718c6)) (q (ReplayFast.packedGroup 6 0x1f7a897c7e10fba1e9c37e5073a0e6294a896c18f0eaa09da895d0cd0c2944a6471892aa24f2cb4376512597560cba891c2f51d4144860c3911f8306435e04f88b68d1b435c10f441993062624308868d083223e288ec13922370894159511994722e6a88bc117030d44560c5807d0409444e46c876112f14446471857115c22e2a887c22518f9348669087c0a21b119c885c18d040944264558eaaa20f2d4c6ac8cbca20b0e0c66c8cd4a207162c31850f7a1ee44062788f68a1ff11a42a250fd8012002c0ad45ad809a16b287dc6d316b943e62348d98a1ef337c0c350f594ca1d4c3a38b1c8c37045c30d50f38af61992877c19f03fd19163d687dc8c37191430d86171d56060c06e8f51030d186e322861b022e060c6e2814514a600b4015861521d743ac1c0461b8c8a186c08b883d21de061a878c50b05660ad41148225044e2c7454583571b9e0e5417b8b5ca1df024c04f85c3001e43b62f086148c37045c322861b1a9222a440288070c2a0e0407190cc8c37045c322861b030d2f5626484d507060e1c3c0887f101a185230dc645188226e466b86df17aa1d0c3ce87bd16962e7c5a68e0716a635644d6811700ce186c2d88c9b0b5e11ac2af8589125224ac30a88db21ca43a42a084c907063d2c875c87f219943a6282850921cf39245cd8906a1cb142c2ac50dd85ee437254bc381152e0e1a871cd590a8d4386452839ca1bf21a44bb50dd85f6241a86dc8d7085543660c38183028e34ea86acc41115220f25eac645137631046a4880521aa2f5286bc219090206ea86ac645137631046a488051152045c30a872f17c6060a869c6630e1d43462f487a9219f1bcc3ef50cd8e5e179a865c9bd205d3f9e171837b1fcd43263d490c78f4a1992862c9bd201d430e0428f22a1832bfc54650bf89e6263228bc517109542f64f48b010bb52f1e83c8bc708e62a9a85dc525116a37f285cc525116a3a6285bd00f0fba1f843d486810e2542d62b98c0b0cca1ea43eb50b381063a5a858c05b00b2113279ac0571e6942be2f387f10e761cd462b4f5180a63d42856cdfd01c637f443f85e70e761cd44d250ab81063c8a854c8e711ca160a853cc1f0aa5429644f889b186d428e4aa8988a1431d543a4865ca13f201c1a4509d9e0a28a284dc111020a003a84cca83065d425e4a98664a12b25445dc5093938613d47cc89890aba12fc5e7509185660ad41128227211f07046e850879386421c4c48955179d42361ce832d21170d0454a50899e0a1efa843c9c30aaa287c4c650858cee15c2841c77f172942062788386a0fb26dc1e05021848a0fca7f9c2951fe60a327a8c02d001d3d3e04f800e9bf71b846fd4e2188de1b947698e209bc3230c6a5ce2902d1340e38389cf0fad330e44488d710024082643c87718b52f6e264838297a30b5c019832f089e08825e1c8d712e12ee6423883b0fe12eae58f8b1d186e0b745324ba98aee3aaa5d0c665172b15cc7554b9382160474007480d806e20325c7c847190e1fc25c2c7030dee19925bec6b30cc92dc62b987030b912dae4838b8f15b52d962ad85391d6d2d8e5ab8de496c305ac5afce1916fe23125abc4eb1b8d2d566fe83591bca307c275855296a30c6418b800f05da0fca5a1c99517a1258e1f6896296831b8c5ed4b39937a330a489c7ef12252cde4d98d4a966b26d46f0427f84fe340a599c3c31e9d2b2e6a6907c957f2b2c55f4a179596285a502cacb140928be5658a2e94e32b2c5384a8f95962a3a51ccacb14712c7e5a18b1e96532d0c5a04aff96862bfa574cb4315d12b865a18ae0942b2d0c50a4a039686280a51bcb43146d2c9e5b88b6a95fb2dc457e4ae796e22b9a536cb7114d92a2e5b88a8a94ef2dc453b49df972a277a550cb9515410fae5ca83ea93bb2e544ee4b25972a2e4a591cbab1645282e5d58a0a800f2eac0034b2197562e1256ecbab15b92ae65d58ab894d72eac5354a479756291a513cbab144d2b665d48b2094e72ea4539440b95b2102a52dcad914b52c1e5a88b0696272d445894a5996a22962067cb7d019d01465be8050903b2e8440e46ad97421ab24fbcba113ed21ce5dc887290032ee44004b1b97722c6a33ecbb90cf928265dc8a0893fb2ee44fe4aad97862ab2555cbc3155527ee5e189fa93b32f0c4ec487396ca21ca40ecb63103920065b088008fd32d7c3f44b2396ae1fa2590cb550fd11cae59b872a96372cd43954b1996721caa556cb330e551ab659486ac95572c9c356467d964619f2554cb250cf91976590865c95432c6c32e4a0b96321972205caad08152826554840a940f2aac20543eb95420faa067ca0b019d27f650480ce93f7281c067405193fa01424fbc9fb00a127664fb8050800f27640034c5987a613e41f781ad138e3d420accc590206337c7f6415782b200340ab5043a086149a5e8c9af17a12f364d58bcc9ca712ec7294f7781aa3dda601c133180541fe4d5898292c7198c4b14cc387da330a72ac06d1ca9244e3318912a0a704cc8294caf935632ba64cc9ab1931352e4858d4a9d8b26ac4c44d058cc634124c8c9911d8937863318de0992b26ac64a4c3998721932656c9ab195932264d58c8893e30eec4f84d0384f6340a702c8a11c0924461f6891097fb1b145fe5011a02241227f8cff11fd93f361dd8fcc9f171acc7c54c9f89aa) (q (ReplayFast.packedGroup 6 0x1b7c8d3806d00f2388406180bb0106039c5a58b9f169a2c446ac808500ce3d1c1c18387001e3d9c17182e7039e3f9c31b8897114a228c55d903b089e323410f81a5119a1c3c3d889a4a07715142a3892b0a0e140c26988d71a4940363d882d29fcf1e4c6a48abb119a269255dc52d0a660fca26cc61b09b2021455d8fe701ce3cdc553851d1cfd3cde5ab8f471e960e0c1c3800f19b20d641738f370fe13f9e30d86df2312403255dc61b09b2020c042848b00f201b45ea86df063e04d48998fe7200e039c5a48b5316962d5c60b8cf114ce39bc5cf903b0f3a2aec074800713ba30a46e489bb14662eb42aa84c9154e108c8c18229044e41228c1c2b3055e09c428681cb154a1aac46d83fb124944ce24589c721b713cc2ae4fe78c360c7c26c8083010a122c03c806d00ce1b7c8038b4916a62d345a58c1719e227d45338e6f16222e7c806879d157626ec7f38b571b9215542648aa704e6213c2118225044e27746148bad20932a9446d8e609fcf26ec30d813517263f9c1a48db305ea0c4c42f8aa70aaa0dfc280834b05660e7c1148225114a42f40038c290c662e4461b858921b52aee55d861aa01b186c26c808323053f460618e209dc739bc0b444d98c36403426c4e3189e23d02710ce3101f937ce49491330b5d2aee4dd8fd089b32f5471084f3209213640738383070e0b5c55d8ee308de37cc542832ea353451c1854df39c4241245ea84f309b2039c1c1838715763b8c23789c70a463f3c36f8a411a2a0814133900695770b5c824861b026a2aec2378df2a30f0cbc8b4c34114392aee27989c718b20b9c73e8555183e130c4c489850efe23e226cce21209213cc4e38bd50dbe186c26c85231f9e15542278ee30fff05ac50e8d090682389c8868205222a0cbc2d8818f0ffe15c41708a7115c51366710904909e6271c36f861b063e04d40b18a1b143228746b38c171a8634247138b4d0f761e643ca85271f9e1554886844f040a080c88a818f1542197455d85af0b1a18a44f48c1307d210bc21984d9073e0324139503b919a3f6a771c5231cfe2e4c463915e8a9b13c47e7854d0aa5388636f861b1dc6039c8d38523230640ec3e08d6b169a2d2c09781291c0e2e7c8b489e913ba2b8c50880fd1cfe11bc6298e20a2d303bc8c3503b8dbe40ec3ad8c071ada2d343159168a34f0c7c8d2c1351ad93b8e36f901902d60c7c3ad8d6720763b8a8d1ce79234311548cfc5090a8946762a3854308c211548cdc5051cf143d60d08c8c9beb1e6487a917113d204bc2d78df502d146661488c910a66074472e51978c7218cc43590bca32b088464686b503c9464e36f9188a3230c2c2b88ae114f145ee8b48b4c88cb236c23250f58b12163487a4f39856a3ce41f9503b8a4626ec458917b1d6e40ec7c2518f810a11ac669518d8a061e648c5ce49214146263ce81331ffe1f028bfc2d30f261f028bbcb531cde3b7a232c46512553b8e5a687c097ab1b7c30d8bd522ee45fc8a5860d137631047718d79100a201c30a838106b643328c3c52313763f3a8c2c807070d45fe5ea861b22ee039c8bf89bb187d460e4dd8fdaa303094c0b6517f810a0c7c80c460d8fda18328bec1cf001d452e042914aa093271c824906d0a3e41028bdc9bb068d45e62a98b571cf945de5ea8ef4a2eb04d40b1454d889e153460f8205048245ce0c4828aa2e31d4c3a3865ca2df1a143874ef593763bd28b6cb5322d739bc51e4a9d938e2a728a6c7fb21092f5630d8bd5181245328b4ce070b5d302623580850dbe039c08f816b203228746b383411c4e2e7c5698b4d065e16bc49585470f820ffc3fe86a1181145365ea861b010a1b7c8a6846b010a1b7c8b5854709920e1c16b832f150a0ed48b4516b810a1b7c5688ad51c4e45a668a85af22cf18ac3e051618ae230be56f8b1c97ab186c61786df17aa039c08f8b930076459418f87c320322d4c03c916109aa3ae28b2c30f02a2458e12e8db2a2c33564737914902ce049c614515f861e054474c515d84820fca8adc2d3097a0b328abc44f0a8d2f5689f861b0dbe452c5ea8eb8a29704d48a64bd58c361b7c18f87c316a635646d98bd50a8e113c2a185011cde2d347038e5b185e019c04180792296049c0b380e922ae456683287b103a6397413e8c8ca2af36cc755861710fe0e0419e880d1c1e1a043478f7497ab13245ea838310fe185a8aac87b22a7274c4c551518252059a8a7ce3b0c6545360b48d6d143a1d0c884ce272211452e36f8c2914ca452456a8d15200e1f043a387530f322c728a4c5430a8e109428184611549451e0038a74a28b314c4959143986e2b84842514186b2131a89ec1a307e544ee2c488629bab17840074c2f8dbe30bc30d89bb188222c46a481310f3a210c402808502d228646b38e39169a37543dd85cb0e861842617c61b185e22c462089ad22761b7c89e8b53169a2d2c7378e07173e450489f80e71db54506042846b13ae15642d7892909a61a9c40b90e8a27f36cc73f8cd919060b8c1c0513d8dbe309a89dc6df22732b5489bcd15184d44d63a9879b163d30be36f81310a1644d418f87c31ada2d4c042806d13ea356473785430a8a059c26484d3099a11540738383153e0d2c61751359d72021482951338d4e241a04fca530126027c84d8dc5030544c63a18eaaa25f44bc2f486f10f56) (ReplayFast.packedGroup 6 0x3104779861b242613643209215026a1ffc2858d7521a948663bc898c8fff4854235861b24261364320811f01ce435404292170dca1ffa90bc7ad21a21f7290ac4d90c82335c26c86411dea047c30d80e709b2190490990d5010a23ac372846f0ffd484e26c89b89aeb02146ba52119b1a0bf4712520f814e1992906c1311af9458e1879162a4172b441a0832ca413177441e520784860a32902c72304e5480e5688546a403219c4bb51ff904a0c6a8fec77b17ae47f4121814f02a2003c0849062a3fb1dec3e58bd704860b3410581cf02120a327d1cfa317ad35f66be8166a3f7062461951f98f521f7a8f8c7d923c61eac0d291f116e2086441181cf0b3547c604b819902121afa8f1cf9f0fb141ae3628c0b0e12081439e906aa28f451c1844ec38e121f822dfca5d0f561e9c2f48c0b0fc1136630d84d90c7a335c86a89bb135a16fc633883d062233647b989d715a22b4c56a83411ace34548f886c90daa478c761806b00ee27a4094816701ce0e0c1c0841505ae365417a83269d873b0c6694f73899213547b951f18b7e136431e883d19b2210463390d5135a301c3e1811f0e860e0c1c08eab082a47c28fbd0530a6a37f41d8812305ea27ce4f98168a3eb45c48f991e39f0a1e5432e4fb3825e27a22dfc61b09b218f486a89bb135a335c633883d10820c4418f91f50aee16fc2e18fb30dc602048d34fb39f66132426a811f07060e1c1b1887f0b3a0bcc0078617083641940eb821c9f6704d44eb8eaf15a62b5403580771ace34540b387c30f7e039c36486d50f3a1e5458e8a65017603a400781cf23c608642ce8387070221fc7d951f589b218f486a89bb135a20f48fa84c909aa047c30a887f070547d630d84d90c7a335c86a89bb18ce0c7c09a8311107a275c7578ad315aa01ac03b8d671a2a059c3e187bf01ce1b2436a879d0f2a3aac30a8b1d10fe29941c180e90506383c6ff9064a3e71b543e151f18aee0bca1b4c00d06d203447508dfd08820c6a8f7cd710f7d016e6fe805b076147b623490e2a3d711a40408cd2a3d313b424081a3084112f616682d3097a094a8f3caeb0b2147963de832f150e2d4a8f1d1e30bba17845c28199043e08840e99066a3c7185430b85bf0b8641940e9821ea3c339248b851df93ea0e528edca0d186e2c741198c2882c301dc0b051c59b1a28940ce51b58daa2c7281fc8d916393f0e1ce849714c53ece14282890c2d3e163df87c10d9245c26fac6e3202d136626c8cd7136637d47c288b119aa33644a891c91102181c4c14f859bea186c26c8cd7180626cc18f8c6319aa46d4042885f12a21e4c8df81691432359c6ef8d43169a1eec37086c70da63e1427990f11a993e1630d831f09b226cc6fa8cd7236a33544a891bf0f26300c631808502d2359c5a687bb0da61b1c3708a191a86377c42f88c723763e1487887849beb186c26c8c0313663f0c4588c63107e335441991c5010a336481f83830702132420a8c831b2a0bcc7d98dfd0012002c019802b02a60b1c18d843b16ca37d4646503f9eae395a7e1c61b09b2300c4d9831f23be318c41f8cd5010a40fc26491db0a722a9c27581690a4224346b389a1134e2d344ad87930f761b1437089411f863f6a81fc4d91366477c66a861b18c6021441f831f18063e1489f81691cae35b41c183871ace1e4c3ce86e110fa0d845698bcb134a380c1f985010836150c26a91b29f0b02140b48d67169a3e143dd86e1207d3e163ce8f850a4e24cc2aa51df89b247764638cd6a3b705a472b8d6d1d5e359c3cc87950da611742288ad3163e2a948ecc5030a8544fe073811f09aa44fa8ebc48d0aa9475609181331ba637f28e9cdd31bc946ce8d982949beb1b842348df519a547460778c28a39f048c0999074a39b0e0c2aa8359179d472e1c1834b07354726474892d1906322a8e3c10920bd46de3c291b6a38b1e4c3ce85351f6720cc66a89b31162269c4d2890d10fa3d647d98dfca387351456951c188ba39228dfc7af0f62085c33288e7130546d666a88c7236a25444cf91bd9216085a8ddc9892373254466a51b7992226328daccd5118e25444cf892d1305442e231910aa36737a483251ad9ba6053c6fe51838da619728b2c1a30515454e602800f0342088289fc13502d2359c5a68ad31436305c66985431eef141c28182770f7e1f0c33783fb0d2e1e540e34dbb8b1618d25eacdbb0bb5136630d86df09b22f54042846b1812454a5eacf7717aa1b7c8b2913f0c36039c8c45165a2ca460c8d651b19ba639fa8d7c381096a0ea417484fea35b39fc6e991ab85c636d41c0518397260dd41878151118e3a828b2d1651fcd454e8a98a8515aa0cbc2a3916785ae3b428a9c3b51c3234542d7916702d144ce00f8e209beb151c5688ad315aa34246b38d15040a05a43e087c3003604a46fa4fe79e8e3d2c0074f7789b2186c36f831f026a469c803808500da01e45a98d591cde059c7f390491eee03a46148a65154645227bbc0e71eed412622a903b8a0e15127bbcd4d0f0a0e0c1c38f77052a3d9c17391529fcf186c09a84d9063e401c5a98e6f02ce299c6ac86df234e01e4036903b1c423f9c05f879d1ca140ee26a80e9185245227f3c61b0dbe469c042808300ce3f9c707847903a2323410f81a504f637fc3874fe797aa186c09a84d9063e401c5a98e6f02ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fcc804879d0266395a804c53524793fce8a592af0d8a1b843d8802d133e21ec30a4d9fa55620fc66a8c631322136446888c9119e055c1bc83e10796021409a8ff31b3e1e127f9c6171d56177443d85e10abe40240b48a1d1c4e16c437090691fe5402629389a1121a24cc7c74d9fa0ca242c964879d0e8605a450c8d671bbe2d343dd86c50dc2123c6cf8d510aae068c2809008a593149c91e52ab89b24aac1ec499189b226441ec52c7982e09c2962c75b17162a942818543159e305c6788cc9095e09c40568272a5872c8447152938cf6102471e499189b2234446488cf02ae0de492192932556318c4c88cd50f26217c4a88c0d237e4b0c8e489850f664a2c59b840d19054b0e04281310a1605a450c8a1d1ace377c6a18e27169a0ad40de92c31d56260c2af8937127242a42d886e11ef54b0e3a182170f761a5437090f18da643c2955c4d907a6055c36f84d911a20de48a58d38a527490c0ab84d92526318c9558d38a527135436f8c0716a6356494945679d9a2a942b38b1ea583008c60e52bf8316299295ec4c913194aee48487f0a5733f1c2b852b78f2a1d243dd52b58a0e0bdc1ce52b3925223f44d352b189ea13b46e49281931225549404e179286385a957c085026a05a46b38ad30a161e7482985450a86395c36386d308a211742668747038d4ab655d89a6a557021409a81691ace2d343ad84d51cae1f0c95092a38f321e5495152a99c0630ca953c4b924fd08b671e822d183944268848ad09157389c4554e099c12275a952d27b02fd4a8e3698b1ea54304d40b48d6715a63abc2a18451253f11742818aa4a53b073c72e529b8df2242c65f529991b210aa0abc4d91a7213640ab83d88ae71cd42b95297914a283294acdc50c7b02a40bf4157a48618f41bc84d9026a055c4d690831192319c6c8883d12a230343328695251614042ac8ad315aa359c68a816902ce01ac03b92911a9a1e144c4529181d227a485087bf0f861e54947c6d50cb9182e2368d71145115ce39d899e82af490c09a863d06f2136446788c918ce364441e860b251e185c75585e110f617742b985770b8616cc007866500761a5494592950a02075c2ac8acd15a6350c6b3816902ce01dc71080c1072a0bd4032815705920afc8b2528f89b2490c6c8860b18ce04d41bc8743252241949448e570f7e1bdc0338b531ab243943d881d3251e459294ac46b026a020494481691d5e45c46b384d3099a2b4c8248e489a2f13dc55d460b8c161b246038d1709aa4a4e4eb83d2a5231d0c921813506f213643c9879d0f32182c83283d32512074c37b916504fa08fc0cc8218a2cb074c6ff8e5d1c1e459455d528f84fa0862946cb3d15763972305c4d50c1603a407783d308d6275c7578ad500d634544f491f4a517269435c89a0a5131b8c0408d6c805b19942c181d3005a49c2943c2430bcd43ce0a082f90739184e6e281a1051a184c12190f2a50b05c49388dc4a50706340c58e49154a19742ec8c28a5030cdc2ab44ed834613b414a4b4f8e8638e45a7527f84820a4293ec06d025a05a293dc1d319be08fc1664f4f81263d3a643cc870c2949e61798384832307346098a330322001a93bce031ef549d63708f16a4e706846e2527183420862937c229163537560e7828d18660a5425b8e028b2b383c14545938b2616546ea87f0a4cb37140e782cca4a707741694efb8dee3bea635c8e70cc90de626c83d9243e0de432084d924ca184492e924307a6039c0428c6b24a5184692e877924ae1f8485b86610d0618444c180d724db21ec2f35253a4a6275a935c8e7131949a62c486cf0b5d499e113850d05653c4e789898c9f17244c3d488590fbe1fb47c5526586f2190490f9037a06e29743d485e89b2f162c6cb526395ba15c2930c8e71f3d497e5068b96a4bb31d42f487a924b71bc43ef525980f230a292bd00f0fba1f843d48712a4ab235c4b9503794ba40dc3f044198ef21f743f08c0b0e6e1cd44c1841910121842929c4d5023d4946096924f824e29921bcc4d906f20f624c8ccd512a2136446489a5133e242c49682171321493649c89828edb1db44a98982a49325448e48982a01b073c0a8900d039e0544918816d0cca09e43828c8486f313641bc8d38a46f48dc4d2513f8e0a1992476c90b121a199447683f29eef073c6464c0992be1cdc1f9890d134d0de626c837907a5182e09a81671ace2d345698a1b182e1d6c6be8f770a8d0de69249243243e1364042837106f2302489f88c90c163352925d0a913194926924811ea27f3d5c89f5249826a136492180e702ce359c569921f06e20de44648311107a151c26a860b92a226243058880a48f254c4c45245856a06fc848524387ae1362920c08120a548fe4c4898d12aa254c47488e707e61994486923d8f62269a91dc97d11ca35244d04f8988b23e2291cc5010aad48de4a8883ca46b1c9c5ae52338f621992918c7af04863e4402c82d0a45f08646c281e4a45b1ebc7c8522b85a605b43d78279170a0862914c0d102a9489e5cf8928a44b29dc18552239a1e1562910c8d90db224aa90fc8cf09b148760e78218a43701e45325215850e2aea909c94f12e91ffe3f987f08c37236433e44d989b219049098c411162186c26c8641242631046a488a9100a201c30a838101c62a5a30dc4d90c82335c90984d90c82) (ReplayFast.packedGroup 6 0x243477389a712a6110c33281a519194d5636286d3043e088432e81a3034227a472480bb09364d4e00781d507e54d466a691baa69b12ac0648dd09cbf044c6a68290846300b46ad8067089e397c9a687970f360a8c9a88aa5094208c42a18a6515aa2c7468a86d30f854d466148b1f017e032c36985610f86312c2ff534d805a1efc5a48b53169a31246ac8b1126a2150c282829f154a30a405f934ca6a300b42508aa5185202fc062934d819617fc2d086329cbf38dc72f8bd3191a087c0d286c50cca1f0c9a68b52a69f048c99683cd022605f29a6ca6713661e7499688b1190630249a3c93113414cb6285923b82860aca72fce37037a26cc72f82210d8a1c143e1866516a6299c91d91950012017c3ce82b10a02142c666932ca4770fc4221890d03aa3a74700ce01051a31ec7b287391345397e4d98e37034a068c1059347088624344a08e5f24760cec8dd5347a68e0164089934b82fe23440be4e5f928220fc47d4e378df2087c11081d703b24d1a6adcd5b005a1d6471b8b492696397a71bc02d0eb238dc6248c17005a1d644d980ad269a377c5a3934aa69b3b3413984cb0a762a9451b80f91852067432b8679039617fc06382ac9cbf356c01687591c6f38dc3ac8e5ea6931e6c36387ba9cbf3b3472f4d5b9d9a356c9a68e371cbf397c282853b154a09c460b8b492691397e7668d0709962a946148e5f16a64d263e187bf0d2e1e5c58f4e5f94b6299c13780bd05660ab43cb879b16b938de76686570cb21b4c9a481cb1cbe1f0c5528b4916a630a460b8a6704de38dc138534d9ab63b349a58b4916a62d3460b8cf114ce35646998e0711862314430934d0a0a14ec5528e4904e603e45d980ad033a26ac32c867b24254d36766854309962a9451b80f9033a195c36986790396169c31482b0a6971f0c3df86970da61e5c71e4d5b8eaa1d249a582691c7a06743cd86c7144a1f046c68b530a0a356a9a5c7490eaa1d6c3ac8ecd2696141429d8aa51cf230a458f8b270f361b1c3e08b4916a62d3460b8a671a66381c13688c3118a02f44308895055e1fdc35485a6a6971d243aa875b0eb23b349a584cb154a39e458f8b270f361b1c3e08b53169a299c6998e070562230c46286a910c222543fb85a6a6971d243aa8543159e2b3456a8c171bbe3454136934b16ba1e6c36387c0a6970ac4156879b017a308a9a4ca3314722a7c85084cb0a0a341e1388c171a0d397e26585050a862b3c56a8c171a2a09c472f87c2a68f068c0d0934587e6003c24d80bb1ba14d0e409832f0652109c02788a106154d0666f8145022a4d0455d81a30d7e41943d8927aa68308fc168816d0f62081c83286bea67f1c5c338865ca67b190c4d7903724af495c63a52538f62494a99dc9ad21454ce65c38c8491df26b46a4898d131223bc84b53379cde35640b58167233a01b403c9335824a2992999cc9317ad4cc64d68c8aa65f438c5c0532d916e0f3474c532b93424a2c48c4e4d9c9a2312994c381264f33645dc53258a4a0f0c2aa53238a460f242ad532191ce250298fc67712454c760e982112637329c3ed531991c6248a98bc9d313194c56120828f26270684104811b02d94c460a7800ea61f296c5c0530d81a600bc007530b91aa2632984c85d130d498693087da9cdb10cc0258e6c99bb080c557843300963372983c6a518254c162478556a607215c45a890913414c065bf88be8d731ae436082d2a5ff1ebc91952fd8e86262297dc8e5130946b61f883ef001a053c1b291ad10560eba97cc95518794bb623792eca5ef3b7c3da52f58d1223e20d8c8f303621082979c7590c314bc6034807518514bbe1d7882b20e94bb604086e302d64bae1018d0914393b3e0c48ecea5d30b5c1bf52e786820b5c19252e580560e1a96ac46f01024b5419652e3810237d2970c2e706fd4b7e04187b4a5bb0ef429184f313623ada96dc08102d14b664e48eb6a5af2f3c4e18554a5ab2a1470c816aa5a71b740cf52d1838206fc66e524fa4fa03cc265816b02ce01e49278e78a59f02142d852cd89e2397494e8209219d1c3e33f870ea59714046fe52af80ee3742955c0310241490e0e99270a47b1b54611411b829e046a90fc12305a14826371846d1b3948065418ba2a29701ac61451198f723ba462950cf9eba0a2a834c7a50fad1906234832e86f30b5c1c2402d805a0de44e5864124b933ee37887df0d721aec6198cfb083e25026eac0ef206917765eb87de89b3021c74b437989b20f646ea802d0c82487c2ee8379216e3aaa7f9ca3703993de67d087dd0df63e7a6ead21f0bba0de401686411d56185c90490b49b87260c4c484f911f135d602c800e91933d9c1c24859904221622eec4d907a6136469c88c90266490c2858d75005a17a43d485dc9b3f33c460b884f04e609dc1138225252630a44bc89751762370a4c8c86f2401232626c83d309b2232469c48cf8f56433a464d24308d600b43bd877909aa3de401685e90f56177690f8a5c8af744640e64157839a28dc537402d89b20f649558cd51322136446888cf06f2232430b887b005a35344c4402da556335426c88d106f2232430b85e10bba318c0ab8d9f107e264469c8eab22964abc36286e1005a15ec3478dd5001d23269558c6302ae02146cf883f19aa264426c88d11192233c1bc87430f0a41943c0876f1216)) (q (ReplayFast.packedGroup 6 0x14046148aa5095a466429a530f8e1600b432689cb18323c043ef872d0f1d294604380670e1608840c48085043e01cc03f8e3726ba29443b1888d09aa391e9a9930f1189294676681bd0e1627045288c29154a126c265850507e6076465387db0a861e4c7234a5181da04e452886bb218d29464e081bd0fb61d0c653826f0d8229444a08ddf12f60ab46518c98a6bb1c2c7cf81d303a20fcc24d8aa5185203b42e893552637270498d53558ec622344628603160f2c1c5bf53539d9a09c2780c70b13823cfc78087de9c6f190c71b50d1a3c6074c2f44e37936a434463a48fb810e0214227823100ce11ac385821f0442068c0d0807f00e6114422e8e3721461994745811311f53a2e123824926a5306632689cb0fc123ee3b582910e16397c707844b136a1e364a0880311f508c622e846b08a20214039807f010e019c22782310f1a306471b90a30cca090c7459355191a07440e78e9d0b294d560338087010a06846e2864f022605fa745c44f00ce021c03f807308a2117460c846b1c6e428c332871526aa08c4121808520ca04541468291034606842648e8aa6b31ebc932cabb05a13a2e12192650f86384474587531ab549965a98d590a864d6428081d124593a2e38a8b1d14ca02ec00787af24c930663c6823108ba1144191808500e601fc0338c190eb2045c9a688a111862e045bf89f51a2a384485089e91c920d3409d83989c231b1c3cc87c0983308c422e845100e601fc0438067089e30647088c1716921efc3e187230d8a1b1c369935d043e088458e81a7039e3a2c5324e1180fe01cc228845d1832088c3c6823108d60c8c042808700ce113c70884cb154a30a405d935f021e003c0e792650f5e4d829afc08500ce4d7c9a6c3bf1c1938461118e1104ee062411086c50f862d4c6ac85430a02129c552935f077e2242708d34d01ce02fc6148aa5094e38442a183bf159a350c8ccc8a1072d30663c6823108ba1144191808500e601fc043806718320efc8cc84cb154a4d7e4508f0525454666227919904e2062411086c51c3d4d2e7058b4ca333295c705cd331c2930662278e0b233205240e7817d043e039c3628c1904e546668cc8c29154a38447f5c1031fd53846706817d0a06048c2a188a11c21466605d800f021e38340be81231142230c5bb8b81182e27d413980c10731382e22784cb0a762a9461480bb2332073c007810f1c1a05f409192a31142382a8cccc8d043e062436287c316922d4c60b89f504de039c05e80c1072a383249ac989126a262a89bc1cf0572003c087817c8f1b08c422e846b08a20214039807f010e019c227802d226e46643c6822326ca4d2c5a48b53182e31246ac854309962a9407c8c2901da17449af826ea6cb088c227936526971f0c362821f0442073c15c930d26954d9629d846b1692305c1398271136602b23c6c067010e01fc039808508a211ac22e82312332113c89b802d0f1a140429d83d91122140c55280f91852174495180ed26c62d22951c7bf25461f0a9b1cc17189209dc9afc5ff0ac20672448c14d1c1a05b4081810f22f91e36033808700fe01cc042832308a211ac22e82312332113c89b8067089e0f643c6814d1c1a040c087800f24ca073c3c9821f26c205b4362872d1ba61eec5a98d59197a26fc731478d80ce113c3c68891137e4d840e9935f0cca1c143458220a6c3323410f86850df219929afce6303a6074433283f311ce4b16273898c912313542a18ad51a2a1f0c3df86c70da61e54962478d87b20564033844f0e2a1e3444884d50a862b5468a87c30d8e1b4c962cb1f13664b12448c715137e398c448935d8d8a1b1c369821f163e07447208aa48f1b00b4398878d0e5a26fc6f383d915760b444d281451b8a05bc6a488a905e22a5a448c02d0f862d245a98c4913ea35642a184cb154a39e46148b2701da174409d86030bfe0e744308563112146662278e372146199412191990e5a0f341ec817d1b8a0684646935785160744707519984860f64089828d24e605f289bc02d0eb21d5c71b90a30cca090c87ac7431cbd356e12187af18f746641e6ce9d021a4992118c2310e86113c033808700fe01cc228845d010a11ac6ad8e372146199438a935521ea31ec0168751022600b471b90a30cca1c549aa879d0f822d4c5a68a671ab22c4489b850b0a0a0f34552817d18522c7c09185d1269f162431951378a8613241488223269e0aca87ad13716fd31ee3a190a30cca230c0898c7b21ea0a3414881a109924d7c89cd1390a8543d608988c304461cf430c855f0f3a1f045a98b4d14ce381c2d3862d05660abc9af81bd21e931ee44b81130e86428c33287571a9a397c14a82490e72068c9ab83f28463113c033808700fe01cc228846b08ba02146ad8e372146199438a823118f6068c0d0935d16a62d345338d591a66230c462811326b64d64486935f0a86132414882230e721cfc44b879d265a14c44d4535f8a1622dc1df817ca6b30fcc1249358a6ab1b1c9aa535da6924d543e15359822613941484c7b8442323436287c3169a34cc46188c5112e4d6c63d8113052a3244274844308964d6263dc88d022e31ec14a828d09ca383c7b287390896110c4d4535ba0ca22343b8535998f60a347b287391351428e0d2870504412c5e4d089890a022c5a73ac9ab1cea324485153579356) (ReplayFast.packedGroup 6 0x476c4208ce713761e741e59013005a35e427a8ab102c6359c5a68f3994523c3c3e04ce7867e0f2c8ed8841010226ec80949f9867e0f2c8ed8841005a1e7467389c713f22d4c5338d7900ce020480080e709e20e0c1ac83370aa6140428e8f389af31d5c72b4ce7867e1e741e591db1082404c673869f1b21339e19f83cb23b6404c42080810f3a40141e588071af220cc66a8faf19b20ec402d831b08ee13c42aa433fa3b621040168ce701ce03ac1eb939b21020b5c9bc93a70dc2020c19f937d143a359c1a08e27169a4d243dd87970b620ca417c8c78867f339c07391db07ae42042788b571376372419f8554a74f4de4420939b0f3a4ea49d387baa7531b8c6c853a796a639bc63393a581024df29d0c7f311ed339e420937918da1e749d0884119ce058a9d1c405065d3f7622b8fdca05f26ec1ee902ea74336ac9bc539f8aae068c6e4539d921a242c19d8e74a7370f5c18f533582564cd29ccca0b224d4e5e5a98e6f0266058a9cac27304de100460e447581e61d6423a5393a04a20f29c8c6df259d4e3e2b285b0a717106c0dd538986c2131a9c3cfb906fd4e163968788a5eb28e40e58e49044e0ab291dc39506520d2c97451db908204cc01680f30eb2059c6b38b4d0f21436e3cb87bea06709bc1148b1ea04b33646fe4413881e104c06ac37f070e261406a8f66a03b01c4813467d831e19f27dcc9851312107440592f49dd739244474d758442087c068802f1ae9351e46d892a988b18b42d74c43830a060c0498e9c9557060c080901c8b0b1b8c36f80a917e6061c2c2818490830f8401689bb155621043a187570eb23cb4775898c90832aac9bc89bb07c20e2c84886df0f3a210401687bb16a62d345338e07270a351c93485b10aca158c2b08eb70a4a31140a191db1146310a6a3c9bb07c242440439032988b140491d852495574de41c583e11376424436f879d005a388c3dd8b4d270a381c5a98ea9169233c460b8aab2506156c2278c451a8d388e3ab875909e931164dd8087188a11cc60f84b92655351e36f85b109e239dc26486df1cb209cc07685f909e631e4813894912ed2aae463838b07c226ec848879d108200b477a8c41112e22c46a481430fe64de423780871555310e5888e07204a36b2555c6df14522d4c5a68b4b1d522c445cf82051a8e36b2420caab26f1161636f8bf301521b140168e9d021a017402c88410b092aae4dd879d0716310c016875707c242448038b4d1c0e2c443718aab1022205c47f85a70b5e01c47114aab8716310c016875707c242448038b4d1c0e2c445a386e316e6113c2c593851936169c0f78aab1c4622947dc4e238c7218c409c8e2298870f841c584f30f3a1b8c8488c4313121d0c3dd8b4d1c0e326c04383c098870f841c584f32122162c371880f12a2310c3f8509197e64352621c79d107a310c40185af131a389c3a18b4b0f753bae2098dc91d6d2dce3718eeb14510e2e9c389cd07c213cc9c4838b0a020f844e68d910f3a00b45b99091270e436c3dd8b4d270a31547038b5314ce14940a19051056639642d850db8dc2123c86d5389891e15729c3d091005a0f845b9879d139a36449c386e118aa1eec5a68e07270a326c9c480f501da27a49c5938d8ac616c29c5c7e910be3352447c88f110e1fa29c4c3e1139a36443ce802d16e642449c386e118aa1eec5a68e07270a326c5a48c49182e2d1c7e5938b005a36449349388a717305c3708561031e44b44b5867ca713223c4438a0d17ee2c741148aad12ce213a9c3c48f26fe1574941c521154d424e61981a50f1942461f08f2696e71d0c3ab875921250e2e6c88c63010e0f844e68f991b221e74370802d0eb21eec5a6938518c6381c5888b5314ce3aa45a38b4922164e1c2aa844f179e44541018205093607040e1818f2506392473c90271d9a2dcc32e9091027203b458d85af0c6e27ec434858b0716229a9c3c3e1139a36443ce86e1005a3e643ac87bb169a4e147038b49182e132466a8d3f0b5e49a442f85650ac639642c58273186e03b461453859c0e4e0e0388e92a7031b1c2d7537f891e156a672cc1719c94dae139936b04ed4246848813914c94df60988168a6f705747d3537987ae26ec475537786960dfa75dcebb03094dd63ac9088a6e7085c4c65371985242927e1cfc305694dbe2e580e4852f149c6e481a3052e13b29b6c3fd07ee25e29afc55709da3722118c44f010a08c49a2935ea6d70fec766535f810e02141188067089e0f549af53699e0a309a9b3ccf311894d7e646855d26be156a9b2c39d19db33b4461535f882e37229aecc8d043e1a1420b802f03760a129a2c3d50aba13ac9a24e378fc238dc3ef53458aba156c259844307e5416e55385529c8f1eb41684e378d76416a47dc76b0f4a26f43ed44ad87aa4132118c323010a01cc03f808700ce113c228846b08ba08c4385821f0442062447d84ad03521a2c0d58691183238dc72389c112821f6c4ca89829c8f135463a86430ec622347234e3783a2073c9a24a51801e09440e744ad810e019c38582210312021410f807300fe4c3c5288417083e069c71b84ad136a3c7a8ccc1d30cc93c7e4a086c10cca1ccc39c87da9c6f1c2c4e0894110421b0442b8f1f0cc912b671b84d5261e1d8c44688c516ee2e0460b8cf113ea4d4c4bb8f9f039e371400782d10176))) (q (q (ReplayFast.packedGroup 6 0x4cc3ce90531cae0984a0790a0838b04cc3ce806b18ba414c72b8a191ace09841358ddf15a60acc1578547038a141434e845d23150c8e09983230f3a03bc0748695282a01ac62e90531cae28643aa82610e92377c1578a0b037e449aa0ac69513d2299485087bf16a6299c6ac8f1b13564a2c6f385011b924eee9dd82b2a82704cc3ce80f301de03a40738c5d1cae28643a182612142377c71c8617055e27a42e5804d0c6550463e087bf0d8e4282a07c69d055d50163a19088a80704ac0358e568647225c079802d0f3a0c8c9fdc75b21110c8e09980e901de03cc016879d112e4ffc9fd832328061a5410b8845116a142c4d58897280a2624a06c4c90a8650265bd8ad2a80b21d462d540381e603a4077879d112e00b4a01806b13d242848445403912e1e7407780e902d2395c50c82612142377c71c82af13d2013431c53ff91863c148448b810d92428473789e9025601ac0b44323936203cc077879d27f6502c34a890b108a22d409884f301ce03cc07480ef0f3a4fec44b802d280631749d2806b0e1a123c0038c2914662b94a02832306420bdc17d940917ca4ffc58a8a6724ce2a940e58941055e235412c825f0815502e2798217217e26244739096a8132e045ba8b7f14ce38e468a86390b221a6435487bb04c20abaa02c9dd151200b4a028be517022dd453389f51c72499c1cc8637280f21c41ab540593ba2a24a028b1527ff18e49ff8636a80b299c4fa92670732219c1ab5403805a286470c8e3916fe18e431b8be527fe01ac17c9400a7ff219485e865b27fd500650e83411432350c1cc832906960de29ffce25000e2d9c57288950fc616429fdc897005a02149fd53fd856610bc0e553fb91863c148448b810da61b1c3a48e6f163a4cd40b453f994da39e29fbc90d12aa0fca9fac4c91fcd163e58e8b1f15be29945cc85710b1e1fec21553f387f6151a9f8ca1d1c4e16ba9f7c13102d237b450c889b1bbe350c6e78fe2a7db0f3c6e34fe393ba001c5448a331fc63b340e582ac9fc70fa417b8fe2a7d7149c29288a10f3a14946e483f50a4e14044618f0521124d945c086c90e860bdc17c8a6720864bd485053e98a4a0ef475b53e791864f9645083bca7c70f4c75c53e1916234e462053df8cf2008c71e53dd88d611a438553db84e60ab4136875f16ba000471e53d98f42072a9ebc7ad0fb54f564128856a7a726ac9248bb8a277162c89d4f059e0a1f02088c1110c7e2ea2697c6e1010e11bc1028d2f0f81252e4a58023003e09dc136874922c3089c2b3494b9d9a252c3aa874922c1252e1398271031e15c456d8d8d1c4a350456c80c312962ab29e8c6a31022218a8ccc2d105a6090c8cc53cf8d921ee29e6c0e105a94f2e7db8272a79303cc26a8af4a6af081c9ab53c7857216529e2c7571a994f0e1e98da2a78311a42a353bf88da15129dcc3dd15394ece68d85589feb0ae41454f939f263fd21efc3df05d54836285920ca75f4ebc3ec876b0cc94ebe3bb87d8a40f1dac9034e238eb21d0c71182949e732e7c5684f3380220cfc7998b5314ce27d46ac8f390a8a150c2ac844f08a2117426493b3277204c49d78119220b34e488253b3899200449d893af07b2043c159910507063b341a58dce9e733ccc5a98d5921fe0cfa799cf39067e16149df8acd1bbe002c004802d0f821efc36287430ea21d143ac81a127663a7466f9063245e0a5425b8f32a76700449dc93b3266a1b2458e53b9867e00b415993b905694efe01685430ab213243df87430eae46ea7b5c80b1ed54ef622e84d10a81418e0048e9d20c54ee69dc8b531cde35649db93bb8a8a150c228845d094239e29dcc7c10f7e1a743a88745163e2c749db8d6715a615142a1845108ba128455253b782ce05a4075806b14c94ed62738fd8a767004499a8b1d0d8e36429d8c1a10016002466f8e9d232a0a5414583f10e6609529d7c01109962a9409f813918514eb63708d98a75735642a24b2196422e429d4c4c909aa476e0898382a1df326c6f94e9380e63a4a830c8e3163e1fec3fa85cd0bf938c63f68cd91ec60dfc08782f28f7b0c5c6fe835907e516164d6879d1c620cfc8ed83d909aa044c26984c9136600b43ab846b0f7a196c2c287bf16a62d2c5438d59173e15641c3892905ae43a440c83268f7b0cfc8ed84cd09a613544d9802d0eae11ac9d486e30f7a2d4c5a58ea91ab22e7c2ac8509154a03e483086571cee070c03d90eea75338c419f91db07b2135408984cd09a613240168757136611ac2c287bf16a62d2c5438d59173e43942ac901b0a122fcc5528a9f24420e1c53a8929163e0b5c47f8327065e010418553a7865a0c9c03d82e0a3b71e748ed539b803e15ba8edc02d0eae0cfc4d9846b23dd404e1138b1f200b2ec44a74faf9eb6337a718c9b3135a0cfc235802d1c621e5c3cd8faf055615145698ad51ace34544208ff9266a46d27d7c02d067e3ebc5a98ff90daa2c7c32e900515a6359c0b3816901d601ac42089e8a00b15644eb85090a0a40062698aa49f5f00b419f8e6f1ab221040b381690ab2275c075806b0a1214142698dd09c6300b43ab833f0f7e2d4c7378d590ab2275c284850509a62a9473c8841266a395c0b3806b1af303ac614484180ee03c40b5433f908204cc19f4ce794563e5a4fcc3cb01ce38c219fc33f23b640ba19fc9f9067e) (ReplayFast.packedGroup 6 0x63c12c818d055a3bbc196804f242216ac56d92b89ddf140434b8793139e18ec3738d03165a17a454f8b350a1e3bba6abc12b25b5125e0e280f30992097c13284970256355c03481bf282648e41de8525137a155422781fb1b97372c51f48f399fa248a11bc23711e53bbe1de91cc91e723cc7775239937a06fc034812b274a286450e8ddf1a1207ec22782ad099248e2a09c49701e6071412f8d57037e01a4095826509920f3c0b48a19143a377c68482ad03f61404227941aa1172d7c0b44d578992355c09584c9005a01ac4de8fbb11420be49be8a19143a350c1a0839d0a02155c227832c8d1b222444183f90602283224bc25f0992071407980ef01d2039c4ee8c2915121a3477784cf04c2125c8458b56a2d30ef424582e31ede154a845c4c9026245a454c8e190472500c3c99413211545a62878f5505ee355e1e7848b137a157224bc0e901de30a407380f3038a13243468eef04c2133c4ee8a8904be07046ab81310a1e0ab453184971eaa0bdc845c3cf07053d561ca839d10da0d5a6abc0e709921a345abc3bd07051a3607380f3038a03a40778c291eaa27a4132825f099223cc346826093c7248c3fe82e08d1b23cc016868d2116355c4f183bd19b20d647dd838707e6273c16b82e305de116404287f1065e203c1a08b792316230c46288610fd1278e1a581310a1e42646f68085079e2d5c4f18552a13322840164d578106070484c81310a1e355c9be509981060ef41ac838707e60b5c84c82e2a117113c8458083038207ec51f8d6726fa0ef41ac8387081e0fca845c48b066e123c042835926fa45a47c4468da82e0d2c34683f306b212ec098850f21160e1c1e782f7072a2a6411c82ad280606f40e087930e12066452e8551043d422e287834b05ae0db42a9844f283a122c17b839521160c9aa0ec50f005a07041568a63092e5066450839a8d1b0fbc936868d077a0e1c16b82ed0836103c0079419283a020484cc45703f6426451f541d812e1c24110541983821c24a0c541b937a1552a0cc1bd0382025c10e468d8c760d2c098836b0a1e0bdc43f83950c2e185454c85e90ee615dc11c86ef001e0ab40de81c1012e1a32a0bc34b06b60d7c098850f07e649b417b83951532386411c82b30f26504e66089bd14b949b61e78b5691e71de44e490bf1312130c1f9841d11e623c41c383bd1ece002c07186170c32160c31d4f558992108c1308779139208dc79bd0bf13123bbc7b3800b01c6185c30c863b10123d52777c9c90ef2262485f8383070a0f3c7a2800b006e186439d926c846f0ef411b838284c3133c26b8aa4846f33641ad83ed1ede0ef41f8877913924b5c1c390bf1666202c7a288f9006e19842f38618838b03bc07480f301ce071411b826109923bbc1dd93b51fce50541f9803b084630a479b92df899613445524eef84c2097c135879d1dde2e3e7168e5084c31e745c781311dde142c2a18acd15aa377c68a82b304c21efa777c237038a34de1e7904a971f03cc11b81c501ce0eec69b8133171e071411b83bb01ce4ed4a0a83f31bb21e7445a88b305ce0e041ad8eef28260d2496f8478971f039c0e28237077650546418b8ea82b0b8c27c8386971f03cc01680e7038a08dc79b83bb276a1e746f283f3024637641d8835b19b23bbca098b8f08f6182c23c4b8f86921ed45c782e505ce095c00788212161504e3ce81691cae35ac50c8d6704c21b146ef8ad3055e151c0de844f03e2087a777c067180a3bbc6964f37877634de2798f36846f1e740798237005a22243ad8d36846f03cc016879d046e22849fd802c846f03cc016879d0eb608dc84453ff889e307c245848d09361b8c8134b63910622ea11bc1c5077603cc3ce875b0f7e2d4c5338b4919e203bc07480e7112e4ffc2928b6302462d5c4a589ef046e307c1f9880f2826245456090b116463f9c26490de92970eec1878dd9154e3f9a11bc0e707762d5c44b852516c6048c3ad87bf169a381c5a98ea91692305c5a38ff713de0d6c66c8c1f07e61fc421182e706923b440338d2d180a211c37085b10b5e443411b88130d5201344a554138a4a3f345f789ef07e6108c48a844d037a0abc15a84a70a212d8e1dd8b62a8070acc21782aea7ff1d6c3df8b531ab22d246788c1709aa32f42a385090a0a500c73c93ff07f608a413854038eb61efc5a48cf109aa437c5a68b1116a6299c737933514ca28340b48813007e0abc1149402a1bf218486f540395fa176c31953ff975e39e41fe936d12ea21844a753bb85ca0d241d48380838b1e74079802d01de03a40e2875b27f61efc5a68d33280627a4016918b118a218444e87e887f30cb419483f905c1465e852914b26f9462e44488c4a24f26dc29283bd0aaa1324553890d134225044a188d512e90c8e9ea844c838b03a407780f3005a1e7419193ff01ce04cc0e288a10d3e26c427993eb077a4ed419b8554864703cc01689ab038a502c34a8323010a1954a0941c582661e7407980ef01d207144f4912714c6377c5888b470f821efc3a490a10d32465a893c0ef01d207140038a3314ca27a409980f30f3a449c040918b21421efc5a98d59282a072c28493baa31730a432d918b0f7e2d4c5a68d591622465c3549415856a0abc2848ecd04be503e22e8546a317098413582b3055e10bc282869d154a1f0422e8d70a24f)) (q (ReplayFast.packedGroup 6 0x182431d8aa314ca00ec2f08547099213543bc89af1d56185ca0989888bc311aca178cbd0a02142c1dd942f1fce1ed44598cd91bfa0e040a982e30bc213fca18c95d110150be31d8779284b3aac30b8577001e17843da4b67853a03bc074846d16ce2e047548d591546151c532826500d240de0df81fa96cf0a7407981c501ce03a407786090c7600b45b3806913d2450c44c889d206e26bc8c587e8a287230c0164b67853a039c07980e901de07145b34df98a0a142473c4b678c1218ec01688c5118621845b38df9111226bc20c4df9986e28346148df915452d9e44e802c964f343c4eb4609805a182423680830dca50bc57b8b81174e42cc2d788c3118a24ac3fb881310c2450a304c02d0c125094a178af71702230c462886116ce04ac0b48d6715a62a8c59388950fee4ff62c685aa95474684551919c96cf2184712800714ca2d9c51988950fee16ac2d886d90d9a2c740998c5d0c5208a450c8ddf27fa0abaa17ce6f1ab205a40959335185250baa12c60900da30a4532942517023564a17d19d23424b7aa12c08500ce35141988c4c9a8b38540164c4d877650549da83f31bb211e41a44609805a1354a158609284a0eec6a2806700da27a4532919d15a634cc462888911060e1c1c087e9096a0d6c66c880f09fe1fc41748417061e20146264d45805a50ac26a9425077618246a28ad3233a4cd45328169007638645bf88c51112220c1c38381141a12d41ad8cd9101e13fc602800f0fe2105c2be8038a84b11ac4eb808515a22b4c1a08d671a660cb4660918b1186231440a812b13ed182626a82d7066211ac4eb80850c110cc617382e305ca0cc4a1686f30dfe2f5c00785e9101a177c30c433187760b9417182e7190622d4a16800f06b650941d8880d1bb20cc4199865f0d1e079410e542d990622d46f283bb00b633641ac87f107e6245423c90b0a84b0b8c64182e7116a3794172942501ba06ec3b98618a8571354098850b197a35dc569806d1a6650a661494279186231444490a4a84b0b8c1738c83077622d41ad83b106620ccc110542386e60ec440f82568e9f1d3c3b08b1e94b329645df897488b7116c2338aa483c342c40f05421837e0ad2a0fcbbd210b34cc4604c2f91b230bc8424daf9b5e18d2963c7a10b123b0214ec0e701e6071411b829d258e0f02a0ec39b073a0d5c54489df060a2772a0dca8f0cb9505e12c82aca8271cec85a540190f21ed29fcc1bf228d4fbe53a8308a58f07144de523985ca0d2279bce1916fe38525ffc90d1346269c24bc875197d08de3bc89c909e63cdc11b429d81e600b40e280ef01d20a7424b8bff24724b1c04088c3274a462c44f8a1d06823f8a963c02d17fe11bc04083bd0a4a317450e8341065a0bd4461918b112e22743f48ff71d3227a41ad803b02a548e60408b811cde31725ffc9bd005a3eec09988a117fe230a24bc1c5137a03cc016829d1106125c2378fbb02662f945ffcb811cde3304434c63b206d125e079802d11064d9c079802d1106125c434874f128a25da434c497053a03cc016888322261f9c91c83e511b625cc43488bd16f22e7c23289230d362ffa95ccb99120d48e6079802d11061f940e2829d01de4ae434a85e9258e22f45c08e6f1d522a1c91c90c50c764c0e0428c5ca58f226401652b9892e0a74079802d1106444c3f280ef01d22c7c58e8a6f14ca0b84035832f150a386462e5239810211bc91c832f14da0b8291cc46f1da639dc58e4eef83860aba6abc577014617225cac2e114e21fa252ece270dcf16ac2d7866b0ae10a760e280ef01d203cc073829d0dce1e943d486650bd22e5452e86fd0266273c0168cc11432386471c8b7f1aae0ef42928555154e137c486894110064c0c42b87ef12c12e56016844f0a72123c5e780810936317450e8e1906822dfc19782d71dde426252ec63b17291b9e4e786e714b942661de835906f91b9e68186e7198238645bf8a191c72355a777ceef17c93f8e56c8a9b14d20fe2777c88911062a6c19683f908ae118c9fc4d57805a426431c8be50b1a162c44489f7910623da14ec1c5139e03cc016849701de03a407387930dce0a747f189f7198202143858fbb1c321f6c84c8b7f0bd222fc59a888911062a6ca0049f78f263f8c373808108ae118c7778aa5185206fc6ab8a1d13ee0be468149f78b1a27da7f1c9cf14b93bbe3c986e7139e089c681850d1dde330452e4eef9436286460b8ddf055a06fc0e181eb13d209c438b87610cb9340e4e78fbc853b03cc0e287930dce273c24b80ef01d20a7424d8227179e340c0408eef037e355c50c8a1d1bbe342415682030a02143436283bd0aaa2a9c4868941134e200c45a4eef939e1b9c681822713d21e4c52e8cc114361e843cf8c1718fa19743b082709a070f9c3c9802d1f7629743d090990a1a330404293ef211a28641a782f91bbe350c7f1429d81e607143c986e7139e03bc07480e7053a123c3858fbb14ba1f6c84c8cc1010a17a459a890b2802354417c82f707ea374214ec0f3038a1b9c24b80ef01d23bbc71289e916560a72373c9cf02623ef214ec0810f2648e431d8d030e8617a434a8dcb204e1b9c33781fb18ba0a749638a1aa47302046608a1d1a12409c34b86db24231e7c32e4eef810203cc0e280ef01d2039c09581bf1aae286450e8ddf1a120d0471381fb0406) (ReplayFast.packedGroup 6 0x52f63ed87a50f5219940e280830266058c50e8b9f11aa239c372846d125552ee1ec864d188152e63d692aca96f20941a454b5a96252ac5eb86650442087c0d481d114a252ce12583f2a96352ac1219450a2d345a41a454af93d2223aa56c0f302cd51465eb94510cc9493e268924ea957074c379821ea95351b414754a7918652966888544a9471354683517d8442087c0d3917ca2bb374c16982d103a2457290dc16702d600f490d54a194ce39bc0958169007e0ad2a4fc077185152766ac93bea9371c64393826ea93304ac0348162a92f020c5b054959856359c70c8b4d16fe4fb4a4087c30daa524e58f9426a9232224a42548f8f821efc36a8749163952364a989a50e5a2622a45c009001a0482a44c57f17714e5e3ad87bea27f1be489f5079a0f204c49cb4a1f8aae287c4c35487921a268a671c70b194e1a2c6715485a14a230aa40c6c90f361f029f6c74721b54e5e24583c120fa26c44de81671436359c60b8b4d272e1324278875b180e09dc3628ef1031208829cbc3c1137a26c483e83cf0916154c6e4852105c64e5c6038ff9023e4fb29cbc6c51de2087c1a4805f22d3209418e5079a0fa41e459f806729021b7c8b484f109e64e5c6035169a0f230141ad83c322d141e6245907928fe0f0ca09907d2846376419a8aa7074e154a8b4d16906fd504e24583c32826154c8b483a70691504e1e18aa71bb20d24173837b116a504aa41c57f0f690e9e1d3837ea8470f0c245834905c60b9c8b48f6f2845520624589bd20f151fe19f89d0a02b0fb420b9014a8fb019c5b0547b84aa0a2aa3cc3bd09e20a442768f6f0aa60cdc2608382a8ef223427a9246a8eb155c28d8dc904aa068c642828a9f1f23ec4de8221034606940d0880d1b923e3aa39c9bd205a1f820b0c0f102c151c62e387de848b0914145546f89e20ef42a9544d81ce5132a36c76b0eee1992a35c6010c0619c42b754699ac615626cbc0851b2d519e5528c3705b7118c16d832ea8cb00cc64654638ebe063c13754618db616c2a2fc2330e3a1c9c61485650bfd517640d85aaa8b71d8c13b545987ae13cc620887910ea4e1aa2bc6770cd6248255ad3a508d22ad2a2ac7430ef622343015453843e08840d281a10cca075c007522fa0ce48baa28c1a50441513e5c088c2a89b13c4148544b855a09640fd4ced99da0e6aa24c0811b0d4fbe59193eea88f063c0c681c6a88b0fb40d58d26a887039ca20cd4d052950fe27a8988a87b23047148164a87323045838604956f363455b5437884e10cc0fd52b181ce180a8e6c13102ce004c9be51558d3a072a7b8c38505e60cf2630c9c1181232ba5f6c4c101be0952406c1b90cca2f5c630431788da020c3728db8852707146a680e70f0a0c5c149880d1ee20e12406c7851a9a4734958898a9017202c4e94293852607143c280e7101a2fb412a80e1287131860ec821e97db0a4c0e2878501ce1cf4a1c480d838a1e146a680e7052120263f6915485270c5c0e287851a9a039ca1b88091d5618644068293131a19544d7480d81ce07143c288090c3250dc6a6838501c62034148441d80ca003a149c41d101623e44e986610526038412a480d8e7a0952404c317038a1e146a680e7101a20245f6480d838a1e146a680e7287a0e14630880ca87b07143c28d4d131650dc07382912877037c7b2543781ce07143c28d4d05220c5c0e287851a9a039c26284c113160e14958c80b17d915ce00580e10ae547363c28d4d098a0a4218bd1cd038a1e146a680e71cea4e744d583ed190226244c6895112a6239c3f88665212a4ac464188b5062e269c49c86bb08994ac61f1838707060bcc0058f66a39b50dc0e287851a9a039c11b89c31cc6473409892b101061b840b48a1d1c4e16c42af86551d5547361de8f6f239950de0e29436a873185c2de8618a86f1e146a689ab286b3c6c4c453f78fae3aac3d290b4a35316342c591a895471e4c5db93f7134d15ce85486188663329486389a2853b211c45a41c58ae603cc14e81c501de03a40738331154550ce4868e84a8570d641d853a187020e1c1ac84fe96cf230c44e93a0962f26d492e4331805a0cc4285942b1c2a2d9c3bc89c117022ee46ac89510a8613244c4433182662c5c1dd8bb919b23d8c1c084c9066a4b146bb808306614b1628088b307612c5e099802d1982359c70c89b515a62dfc4618897113222749d087791cc62c5c486892d258a0fca58bc9b51cc62c5c6418c0912aa1bf4657898d1282455e2649156a743135465e918b0a8e14142848a0d08ba39e2610c7ed0fde215a551c57301e600b414e81c501de03a40738d8718b6217c5b38aa30ef230845698d671a663174461918b00d641a644e88f698431de42f48cbd0f52242c28089b51166269a5b3c1330a1638544508b8126ca356417c82f71842150a551c7070c763aac4da90692169182622f85468bc33444460457381ce03cc07480ef038a0a742f08ad31a6600b469180e701e6071414e80e901de18245b385e115a634cc551802d0e1215cc70a88c51186218444e93a0a85f38944ff808ca743208ca09806b274221522b9c0670c7600b42e488051c2a231446188b510c22274a09806b10aa27a441087e923161de44d786170ae642d2a09c7b5077633641c082e3066a470e64183b09547039c07980e901de071414e91c30bc3)))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c94c550b991a46542238348a307460c3e154ed8a8a53b42a15509935626144a094fb92aa380a303ccdf1996026c3ce86071eb62fe427b8f7ca1eb22d44d046078c0e337ca838cdf017602a4a75888d0286228487a90890c6e1c643a994faaa0f04046a68e5f01be0e0a303c0af19be04040c18743211222840808b3b1eb60d6c303828301c9541608980af02fa0efc3a19503914242223b2c97b133d02be3ce81230eca068404d810d21fa54041df9503276202bc70155039a9a383c4468d850df24192a80c10d013606848318295044612dc7018c8d044206f43628c15055d1d96091879d29d622dc45090f50c6e18e42e5886529fe1d0c2f78719022a185c30c863f0eca1d4c854810aa9ff1e7484450f58a162c5471c8a671ab22d1c15985430f7e088c4b790f4a9fb25f44d04b3b911a0efc0898d4d1f5e05f23b2c589227635044448b3b0ec953ee43285db15f62a843638f04a9f30f14a7bcccb02f953d61e88180a9e72dec53154f187a2061aa76c4cd09a653b2a77c85f18b553b62288e48a9d70f549bf54e9827a0be49b24d5d9b9223a44a089971ab9539e0a182b4a9cb2504348878ca9c71b1461354e188960792a6fd13f07de1994610890b197e25844a0899f083e1aec61954dd8f3a4e5a9bfc48f26fe26dc275855ca9b71b14a67537f936e4dfa823ca67208d53664468117070533a64608ce9272d4dfe6e4937ea9af1b3c58f54d5834a068c55d9198a1cf0bdc17d90e6a9a7238c58f8b8aa9a33df41c254c78e8a173430154bd8b9e228c31b53cd8ac244ea95ec5070a7a109c1ce521988a241fe283853c80c3166c02e806105a93c4613b8273047a0d74524819715413af64c28de71d0935764d5890d130a22ae25984f907e520ee6b185428acf114c73c41f18eb23572085c9ab021607c448589971e2107c60f8810b0a02159c016883b12a622ac37e8701227e53445dc8d1da9861512455c10b107625544a981f1135625042278439199e380c6078c5b07e6021c2089219021614042b386e11a3a151410b866515a222ac349483b821626ac41d8941199e261241dc1f118b6159c4d5876d13061bf489f8d1d042d07c6085856713562544a5e89850eda085c3bc890b199e25043808d1d227d042e01689ab1076328408581f118b62544a5e8c8b134638d63a18aa391421e4c84441f1935620ec650894120fe380c2b3810b089e00b468e86e1042e4af475e410b9356159c41d8ca11282113c83f8e03181e1db43bc94bd131a10341f9843d087626ac2648c5b0ef200b46a6810b03e2045c3218c650c2e2a8c2e58ca91142142c0a18e350a79042e01687ad2972207c42b8389100a531c085814f279a1862a63c2530bce0b5430c815117254dce1ad810b07014976688853ca36f190c92e507f92aa26aca634ca19356242c10b94bd0eda26344c18955194120ee4988567135620ec8db89530dfa1c0489f8d1d26e520ee4d5883b297a13243628567005a41fc4a986fd227e534475ec54715a62b546998d1511861f0444b8ebca9a311a45dc54c58f4a1bf22b3c9ab298a159c4a894bd130a138c8208bcf0a4220ec4a0456789e6159aa66c9a72997207c1c44dd7914216243cc86389077085c4bf86af1345159e6eb86c5298a00b44d594cb10762f3c423876d131a316c37e913f0e861e1410b80870d2a155c28085270a4a37241fa8566a5f70bdc22b8d531fb9375e97d8c5a90771fc46eb883aa997255428d91b7930e532c4d14dd78d8a1fc4a62802d1356316c40f94cd12a61bf489f808729a21a5435792c9134e140429085251b920fd44c691b70e86159e3ce88a102861eec6eb8ec116a62d342c68a671c0e0acc93385b10452159aa68c9ab26e5533e4628ce90f8153364cf898729971abc10b54bf92aa146c4d052fba98a00b44d594bf12822f3c610895509c6146c97d89a12993207c3f854c593562434485904126e552fe4d5848d1282242c5dc82172979347648586e1005a26aca5f8d1d128253146078955298f139c4c254c58dc2021ca6185450a8e140424e84c9298a269c3c987b10f82142c5a98b4d1d522a1c7038205065e0cb42028cdca98b225c4618b7f1a2a283c4c64d1d8dc252fc016890b0d2a26ac3578d1d010e530c2a285470a0212744d388971e16230c78283ff17023aa45438203065a0aa473654c3810e1b84a60cad115a62b547138d331a2a16bc46194478c521f0268ec9ab288e2ee42808951297a26143a184c91a3952fe48589ab089e11a44a09447177214044a894bd130a1d0c2648d5ca97b25444c1544793561abc48589a7134621d45dc53d3998a1f020f8c1c5297a511c23689c1010604cc0b18a191bbe530437e87db27a652fc3c981f1056953064e094c10a02142c4a98c950ed953060998d770992491aa5fc1c5297a511c23689c108be114c041813302c628646ef8d670fb61e4c9e98d77248a0ad415984c9099600040c581c30452098c4c68e490ace197446a8aa8a7a7511c23684690a164f4aa23c1c5297a020ca608779288d52f63709188a88f020c0e294c10266058c6b38ad3143a3424669854509961424a5f89af288e52f4a6154478d8a1bf410182050e2a070ca2354c3a9824af466954c189aa334aa5fc1c5010604cc0b18d6715a628745cf8e271a121b942368c9b221a39dc2a290e91251) (ReplayFast.packedGroup 6 0x7441f984b5070121e645088c317022dfc4fa8d591a2a4ad42a1854725464a7a225c75b0eb2139c27c89ab02162aec1f9897d237e521a163c1a7021e4d341ec817d1366002c1638381152e3d9c25a8879059224c4486917d07e50b264d082c9133d0b1e17682f100662aec6a48221191a24c416341a7821e4d340d383d91366112c1c142c7858e269a225c00b1ece0e1c17682f100662aec6a493470441069e0878c1502fa112c2a98e7d058a069c6464d5180660e1a60ac3d5089702bc087934d00161104110821f22fa06240d481d303a20fcc332844b182934868989088982b093c55d895f2712316a49aca4f12b2305c567854724324702225c7150936112c36386d30cba2c7c52789350eb613544ac8a571a66509a4acc27704e202fc11e4935849e25643d789351576131a49ac9ab12b212ec1b0948d1346209c1c4444b83aa256470a8b7f1a2a1f0c3a18ec488831b1489f81d526961b143e1874306df254c49a41d58eb6387a057c113182a0f541df80af0342088464686c5227e1c2c0ea81d1048616520ead3b10a16132489c40af982a0efc1ea83d9022602bc69084c91a9a13dc707836f08820754385821f0442112c4da94e483ab142c851854315a62b546998d151aa207640ea800f0cca091c072872f051a082c91780e50bbe22345f24d51a9c6087a220c17f04fe074410f936102da323416686c50e161c34220828911421cd432788c301ca18645bc800f0abe389c75a80649a43044c057817f182a0f646a88d212042417c14881cf208f090c9b05021a146408489f870d0c9e1dba810c221043e068c13e81cf03a60744007866507e61cbc1af80e49aa3428c385821f0442068c7fa82910efa51b43e986c11aa13fd611081a31d16514c40690209a4330541ea83bf02260f6428588a102861e7482395050522088ca79932c815f30541df83d507b2044c09181751b8a142c4508d211fea1e740579047a7a623043628b81208e087a7facdc50e16087c02c8f0102b60364148876b19f751b44da8cfa9a4330541ec83bf11420f546e2850b02ea1324690870b044238061448c749a433714057953c982b044c49e817d024638046e288b729d6142c7fa803b00b2087c9b086c50df21c2c38a879d277630542648d20982b1e741488223182a4cb29ddc79d0a161d0c83287bb16a62d346cc8a671ab22c44228845d265a0ad42a184a1154a293451b823b0396174435486329feb3804089817d001e4eec06c81a309ee0a2a700c113030e05f4091893d03420884646913f0df21c2c3868ff51c1e13940e884430896541c700556d8eae22346a755078c9e1e7483295009c03068408985851c013fd60d093b11fe94eee089817d127a003c06d93659efa0e0249ecc63127a53ac9b281132776142c0a1956c8e0b323410f8705037524f649e93650206003c08b849119960f440ac81cf043e1c2c327870ca6cb24f466583d126ca53866e2817ca6cb361c83e893d2776124466583d10a1655bc0be812311424d9446182f517022dd45bf834914ce356471c8d1505c653843ce8dd70a8a422415a932d0f82109c334871d00962d72a70cccb0922428c1e8870b136a087c02c800f2a0e1e3436094e0aa0f1df4a83556fa0fa4eec2858ccb07a205f4091956d9142256e9b288c31a22098e2a2854307ee109c2658d808473142c0a188a10f3a0e7454c8d4304723454566932d0f7e098c2a1493da776124466583d100120b94a5b8349063a11242208447199612441e882e51772043c7bd9361127a256c1c0887913414eee2488ccb07a255b40be93bb116d55b62488ccb07a2040c087800f061e427c1a4956b85c650b28b4c1cf03a22a9c2a98e7d05c645a2ab4c3d106920ebc17288b6aacf27043858941044223a447381ba98d709dc13980cb18f9255e4c4898d12ae31aa61dc8170d4e218a585c88b16152aa62b086db031e2aa2455c441066a22ac1bf437b86920b941bd8c3aaacb26fc4c140b9930a379c05c83f2a9370ceca4d55118ac61584a88556392aa268aa4dcc91130d4afe0c682768ba7392473c865d2936174c95f54bf935652fc5e78940aac3530c9e04037806e0e12aafc3c903055576474810aaab728345cb842aaa37546c10255598dbe1b84a7555578dc2021c8bdd17b0f81555636d818f04093436234808727821b3c0e18d0c95e31b3c578555391362d8aaa8c4410892269aaa7d54b152d55367b3837caa971fb43f78256aa9325cc38dc71b129d451e8a38394aa8f06fc1015545935e1de43ee554388f6383c1c355418d4624a2a9fc8e7021553d608b94f4aa7b344c45e5035803e40d2024c04f00920e72a9dc3d5030554e63708469010e230c5c08b7f1d52356468a8205278209a43e15537891e4d82a9ac6df0dc2123c0e79360aa6719ec13b553184521c6c139552f8bc25482a96c30b13d61fa25cac32d065e0bec2028021172954ae3708f04aa531d6c6fd552791ca042aa92c8c30b4e548e1da8b7eaa43142c65e54ff912e53faa8fcd09037a07faa8ec4692782342e6858204aa373aa45c04d0188de340445e551990de253aa8bcb771179033e0678a63055935560df8d548b6716cc30a525fa4be241aa8ac2b104b607fa809c2292025544e3a9897912e2128c4a75511963e4292a87ce4917195436114874904e54a6661b8a0d163e)) (q (ReplayFast.packedGroup 6 0x270438582190d763c0465386490c8632042c08e83218d05e601a8e0309ce069c4e0870b127a1224089810f1fd624ec653931b1e7e3204118817905e6213249dc65f03ae06ec10c4231806a123c0898e03034e139c0878feb04621c2c3c984bf043206f402f80591e0205e442588a129e6306225fc9c10912380c0dd868b0d2225544c3423193821c2c65a8dc5039e456c10c87c51f3e1a444c384c5097e05b20d3c035091e380c22781a70462039c08b81030226043c7f58759127637140e7915b0f26366c3df8501169205b460b8223049e09bc89f8eb09277123c70184e708fa26ac4aa8c0d12762612606c95509ce113c69089551356139c280850b19420d6426387398e720942118c0351c06069c273847d046230349a68441135625542968ca10f621ebc33288e7253e54fa650cec5134624bc05c8ca0981b123c70184e7089e3032690c54515aa34544d589890e861e42118c0351c06069c273848f089e08c4606c79d135625545b392fd1b352d9e28584bb877e4ed2118c0351c06069c2738489127a09041458291041206843c28dc502fe05b432784bb108a49e20d3c1a7046200d470184e50226123c5c08b7f1ab234544cd83bf269a05f43ce8123116e1efc3a195009337113c3b28241051608240d08dc5043615123b2c50b0a8908c646280351c06069c27288c311420efc1ac94d8834f00d4247893d089e1d6c26a8547159e2b4c6788d33015e2d9c462888d022e38549a640af9106437c4604035927a02bc0d394eb0eca08c401a89ab133620e25b3c83929d5266e05781a704621d9449e94eb006a26ac440c88309aa1d6c6a788c516ee2e045bf8cf11ab234544bc8977197a151c9f693970cda251c284845d0f36071a01ac765046202bc0d3893d29d600d43ad84d51072220c46294ff16ee2e045bf8cf11ab234544bb8cbd272e250c2808bb690731e749cb8b53169a35646998b6684734d9c4bc4037913a230a01ac93d015e069ca758765046206ac47488e511ce24b449b84210f3a00d401b88570fe2472469081170c7e303201bc715103e20e44d085011906228411c88c3211253a478282f717021d543638a6716ba306201ac765015e069c118893d0356239449688e711d224dc210879d0cca00d41f984e7006e207c4cf89a11c8a12ec0dd810f00660e1201bc4e711d2239447388570fe226248e483610f12045c4cd80371ee100d649e80af034e1d9411881ab11ce1994472892d11d224dc3ce81d9043a06ec005810f006a220442b87f12392266c690c7592a05266e31f88a11a4122063f78825089a14c42f388a121121d0c979442192a2254c4aa8c5b0fe219941f993d51046076463b899b089906ae0858759110225444a9895518b644fc4a088211216243442b866507e6201c0d584f9084122062f189410d8a44fc3e18b4d1a66260c461872d112e267a2f1c10b121a02e44c142318eca069c3ce823084bb33544a88de719ae231c0168cd92392320c44095651bfa037439785e284631d9449e81a707b202bca758cd719aa20cc463823119b238b479988b704ba37f466c853119060c6c02f91bf06fe4d741c051bf88363232716ccd90a024b1402d8dfd06363fac45b844728ca0e02118cbf307b2161401687590f7e2d347038b531ab227d4543850b1c5a050c6cd854308a208c426492df24763acc51b82f9039538b63ce8e2d1833142ca734765815e1c2c10f82210eca3064345930e8ecb1c2c110821f015e1d9478089b518ea2c5c3ef868b0f4a1e3a3b2c93d015e069ca75870b0442087c3248c210c8606244da876509aa1d8c44688c516ee2e0460b8cf11ab209dc138897912ee150c2a380f511aa250c280850908ba25046528ecd121a00ec0f24765936a1c2c10f91bf0d821aec94d89410eca1f6a8dfc9b50e160884057931b0f4a19940d486912ace24344ca8ebc98af0f643268186858b200c4a041a7834e1c2c10f81cf1fd652ac057893d136a1eb49a287db0fbe1d0c65385e90c9a192444684d5118a2ddc678897911aa250461088210fe21fcc10f934529561eb43ed8ca709aa1d0c2f487df0c9a223432488c516ee33c44bb8b811ab227d462482210d16199439987310e5e4d34450838917e214041628abb0a7e43cc1fa917d08a202ec072834b072e1c1617d8fcb01ea299454d89471cf1069e05781a71b8a46fc38281cf03a6074400783f30206092c9a6817f02fa0f644508c5726b21e4c89f866504421a449a393750c7d4d1e32790890eb6042a8dfc1a71b8a02bc8df8221043e45f420d8417083e06ac0e981031d1e19940be87af049a0f641ea82d1114214049a393b1a81232f29a3c3ed1356042c4a9929f817244e28dfc1a71b8a02bc36291bf191a073c0078103269a05f41ec81d509f211028dfd13f0f5e06241058417083e0b4c16685010a4e088c39f873322721d6ca5151399356261a810c6651d6b06ac1104c5795761c1416881cf03a252cc0074931849a1992163cabb07e612dc16841a7815e24c41ea81a7021e0b1c264934d0022002c004893d089630543868221043e45f40d4803503a6074455d866507e61ebc127935912be05d42e48c570b35305645088c3211221e45bf87950f32050409d8d1513d2460a498d37f021e05f409182c7034e13249a6800b015e24f422588790e1a088410f917d0066) (ReplayFast.packedGroup 6 0x250416288e711d210841988f830886081c1af83f2840f3d141c041d9936a1c2c485890d194e4c6c69389951cc6260c34881ba83571c2c0d581d90346081c7078d4d136a2434a724879912e21e2440c793056f26d43ed428386960d6c450850b02860e6a103c29107061f4ca36877d06be258c1f941ab81be06ac13d83828357037c12382230e1630cc0de81ab040e3b947078d4d0886111c44683af17ca050c5c08a670a160ada103c7d30eee0a0c78f8f4506f906ae3858793136a1f6ca3687770efa1b04a6f878c82e300d41098cdf0356081c3858171048e22046198f0119f631d2440c27d18e905c6a75803519be040c0d584bb0426081c38585950a160764440817101b638041c141d998660a2c1468e0f03b251b2440c70b110226d43ef48818f2622840a188c317022dd44fa8e39073618dc1a5936e8b2b337c081809b1b8a08fc9ab8c33059a06947cf4207835600d466f8881047e026c6e28103040e1e4c16894d50a661652103c03519be040c25d88a111862dfc68a94eb035600d466f8881047e026c6e281030976023c3df874320be1afc264820704363582440d4eb127a00d466f8103097602a4033850b194222840a1879d118653a48448f0517022dd433486c714ce38e460c932d246a18da43ccc831bf920e64408838909b1d6489841aba9d600d4054893d0426337c081809b00ce12ec426893502e22ec46f78e2d10f206ac6b08ca125be22844618b8116fe356468a8e11277a392485092a2835726ac0d588e711d20fcc0dd81d11bd224c410d48799bde02ec26a81d50eb6358436385071142305443c88c321120e345bb8b810f2a305c5438f11003a0ca2716cbb10e16338a6f7c4cb0a063582671c9b50f5a1f7a5d8d4eb006a337c08184bb127a019c2858ca119c62ec42658d618a8635467058ad299c7142c22e8ccd9142529a650c45105ee482c2a24bb1a9d600d466f8103097602ec73c8a8b1761303617c8f549763142c450814311862e045ba89f51ab238e41cd952106ae21c431b87930f3a26ac38587de926b040c25d81590306228428580db11862e046ac8bdb0a852136a75803519be0d7c24d8103097602a449e884d08a211747248e79126a2d9c273838302e24d2ca088bb10f361e5c850918297631e4c1f7824b24c92d9e5c684d50eb607544cd86d30d8e2ddc5bf865d19e234546648721282124d649e884d08a2126c22e8e7907de00d466f81030976084c04d893513362e046ac95211b8a266c5c08d592a42092c2968e469337554c8c588c3113e283249ac70b1e02270465a8f831e7e197c671484d806a337c08184bb127a019c12244bb877e406a122c35f017609143b285470a8a132426a850125f1091624d8ad115a60d04699832f126a0b5c27383848427123c01a899b07b224f466f820d0136023c701847d109a05c40818213048a2d9c22788a10976230c1258b8104364eaa5b3c48f1c06113c26a88a111862e046ac95210a7e092c10d424589ca09124cdc48f127a00d404d8cdf011e380c23e884d06be126c106844f020602ec03383830992333c27384b7110e142c29e8ad115a60d046998935006a337c701810306be0e0c66b84c9091e24f401a809b19be023c701847d109a083466784b7110e142c2278e0f0a7a2b5468a8ad31a662b441a084e7093602ec0338935005a19343b18790926b462c4619553065e0cb444f8ffb05b23f8a443cdc502d921361af8103077e22dc0bc8ccf070505e6425882b1bf900d6606817916ce2fcc42683d9005a00d42478e03127a26cc6f78d511942126c22787571ac23714008899b0f2a1e6426a8547159e2b546788d1525461f0c5d886d30cba24d4949897912ea221c4a74ca189ca33324cdc44f1942266a6b0c17d02263fac26a81cf0a8e456c6b08ad49bdf14b41ec88b106b23a42666c113048205f4939828a9337113c3df8b531ab2151c26a81131335328626491ee981b05e442683d9006a11f42478e03127a16143ce8ca1199e139c25a8c0d199a142c6f783b100b6242418d4ca1806a380c247817907b2213449e85850f3a11f42448d21181a142c6508359029647fc6ca4c0d805a1d5c6064d5189ce34864aa8939130932862808ccd0a163efa606c44f1b352d9e0bc83d919ad21360bc858187b2193466b44bf8b0a272a0bcc84d02f200d40d38e030226139414a8291208a06942c04179897e069c426877b02f22234a368035091e1c2c49e8e03089e2ddc5c08c4913ea35645b388a1181a26d48fc4c0da8da1a543bd84e50e86126c32487c5181a32840e9915a9943142c0a1853f21e60e6c95a84d3096239e40608a8b142603dc1ab85650b9e17f2606c113024605d46068dc50a16472a606d0fd24852d9e2728113077e3f62426c035091e05e426a844f265e12fe0bc81a71c2a08c4663864284630efc75d901a83cb03b42e886370c6a17fc3cf93cc82f3069c38589c103ca1f7c3ed931b02f200d470184e7091e113c25d81d3043208c46e2915a84631df4331800b097a05d46a841e5806a069c385847d0462002425f82190d7607943d644bf846205e40d38035091e380c22781a91f3e12ee5b394a7114212ea118c0351c06139c0d38231109a12fc0d2484d806a08c40bc8e0309ce069c24481bb0efa0a448228581849213146528664846300d470184e7034e))) (q (q (ReplayFast.packedGroup 6 0x31b409a8eaf02d210042698a1d1e3e342436282049fb70f5c7e24931921652e2477c24518c624c41eb88ef08ba00d47ed9045281e151426484d309a214049ce950911ce23946a489a71aea48ca822c03518c6364404282451fcf2b4c6b38f7e9fb71d945698d671e5f3cbc9be48ef88ba00d438680851d5a00d438586f90d8a0fd409a8eaf1ada2aec26484d30e8623bc7184931806a091463189310d8a1c343858085234d24c68ee89309e3f3c7c3be9260926324c428b833f1fb524c601a8c631b22021412283f5005a11747f389311d5a52e49eb900d921651b27f3cc41006a19440164fe3a8da3e7c3ed4fd989ca09040d2821905163dc60e78f5c848b09146314f659bb20fca79fc7db05a2090c37e4f1f8efa13f2498c45d09a23682419cd0f281d1ef63de8e98848b091469c83f519aa20cc6c88cd91836021478084c912623c7c1d8805b05ea0c6c21d855b08ba0cb45418ad3281d083e1b4820e9e3f0fd42808f6f08ba3732780ccd91ec60dfc0188f7c9deb01742cd4eeb84de063c1398401038d079609c81e48b1f167c2c7468d80021a32309d0650c2515361e7854c9d771f448354e918cb2544a630c8e918c1184630888689cf700348064bd180562f420bcc3f102f10dee1e2837a8ae7034c2b9480d87da2032723c161276d39164d892809c6326ac91f4b43932e2d0a107c00b041d24ee004893a9c5b271ca2c4e01882a51da6f7d4550ef935d64d5948c956b142c55a4c2f8ff630ba6adc3bb27e934a63d89164883318ec20c4cfb936646ea650d0b718e9308631d90b496ab0f3c5aa4879914221e2554c75f1551305632f94449763270ca054b6781e6510a59cc50b258926063b88d5a92c71de499e493d87763f9a49ac9ab23910da63f78368926304d48ea490f826a473a475c1c51db520e63318b388e2326d48db470589be4262348cc691ae90a4e149802c8c8b14a48d646078c8644ba2dfc6491d8516564de864487bb0f7477a4517937a23aa27fc63b0b7d12ce1de8516888b0f1486c409f8c7e027a220cccf20891056331935a86c7130ca1d428380664e2a12ec4c51ec9091601683bf006a33546c88c5510be306ca5d86e11f7a11a412283f51c62097451f8b4d22164f143e1425d87ca1b845418e07271a16c42d78e930ac2162c89d87e90e8a27ac3e1830b16a60cac7548405040909161df8cd5183652ec7de803508d23644370802d10be3154122825d0eae1f0c5a98b4d1d52381c102938d0b5e19ec2c58710848b3ef401a8d9119aa306ca5d802d19b231541df846904ba1b843ab93a90f862d245a98b4d19e23aa46ac8e0712f225d410185410b5e12a4217858b1dd505c62698d28806b00d40b883d919be040c04d820f1279084e11f935702d9083e109820f26c9084e0d5820f86c633520f8cdd30357083c1c141718356076401a817102e605ec054893d19be019c0f894eb10721e7430388c5299e2e045bf86c70da62a1c4fa8d591a2a0a0c3df93ed22e22c7ca7685010a12142c28283af154a0bd422e832c83e305c401a80a90356193c0f881d9127a26dc9a082450a02084c29a424589aa1d6c0b9817b19be0cc44618b811ab232f42a3845108ba0912198c89711420d6c6fe4245815205cc0bd8cdf0206023c461908916fe1e4c68a82452546037c5528503040d07c601a817102f6337c9bf81f106b638545c089f5050600d405481d90356337c0b8817b26fe07c41ad8e1516fe34545c08d5901be05cc08182450f26193c9cb93410069091616682d126ae140465e42139aa232f20f8c93d006a084c0b881ab03b207c4264817302f602a466f8103041e091470784230662181c4628b8116fe1e746ac8d150f7e150c70891710a0a47042a3433183a208fc19882cd01ca111439a913f21250cc60e8823f02d909160d581d9006a05c40b9817b0152337c081808f00ce24f427f83f1093612cc0bc824508a211747248b671cf1083e20a838083e305ec66f8103070507660ec803502e205ec49e8cdf0206026c19841d9935600d466f835f042611041f981d903e224344a041f183b200d466f835f08820fcc1b1817102f6084c081809b127a239c4728f450fe2243c40f83871a9a25f473d8f8283b300d466f80df01c60d6c0d5817102f64dfc49e81730152040c04d86c5041e086c0ec90a91e8a0e1c2648d4d130207c430c41d9806a337c06f817102e605ec9bf835b041e086c36281ab03b213246a681f10215076601a821519be037c1ad81ab02060762220c03519be037c1ad81ab02e205ec109893d0152040c27c8705042a0766220828a835700d40b8817302f6084c66f8103013602a449e870b035616540ec89c106620d7c06f86910e0b13e447489411042461442b469187e607440b68f83088a4c82198d36509f20e0a0ecc9b503b1081e1698dfd075e074441541d982e2190c446803504261c2c0d585950ec605ec49e80a919be040c05d834709aa23145bb8b81189233c44fa8d5912ee25e44a188d51282308441088570fe6201c1c3838117f20d2c1af88a1071213fc3d689a507ea140429f90f3072e114438241ab82e2190c385803502e605ec054893d0426337c081808f013653ac0d589b503b213543b1888d118a2ddc5c08cf113ea35644bc8283197a548446a8501128237f41d7890d105507664da870b03b2) (ReplayFast.packedGroup 6 0x241a045ce1516f22e7c5c08a8716ee33c4008875b06965364087837d05ae0cbc19382f905ee21bc26b8261140630a404583510dbe314c7fd486f92f225dc46d88d710de3fea106c02707aa3c8428c84df004e154c2458e1516ee2e045bf8c17189233c45438d15041a53648a0838301ce1d6c08b8feb021e1814301803b039e494c44382d3049e1e4c33293cf298e199c58f836d04c200647c451418eb625e44bb88db1286131c61e822319be44dc0be82d301ce045c3c98275298e18149e793de841b13040b6820d039e3fac0be4f218a32137c013814d0792154c75b848b06b214641f89075075e264c41581cf05a5083604d820d110d3ac609a88a11cc938d668a91f49c5326dc9824b2b8342046a528cb5f1479263e36486d5163d009e013937888b30a44145872d1a7a419a1b6c5cd0ba2308a013c51909be0db475b8553004e3bf422c92cd131e1ebc263866506b2069409a8e1505160a3c5c080e719c239bc0b280671fb1116628c84df06da3adc22c80270eb638d4168851909be0db42a980271d6e122c24784590eb638d459588c31c522942726c0f3111a393271ac98f15464502595c8970a32137c2a9848b07e24a74450835923fe0ec2528c12302ce05a403b806b0eb6230c8448b7f1a2a301c34b929088b341341b6c36d08b225522a7cf21198111661eb83bd1142009c1b685190a9e397494e8a5105a2048c1eb8943077a0f3c24d84591112220ca278e6f13ea05a40b3806b00ee03a454d89dd07322a241ab4459a7f61d6c4608b7717022dfc6788e6f150e34544bb897102d233040b387c309ae19b4035807701d21a5c7128a6514d22cac73c86ed05ee116446b82e1064d294626f898b1eba0a2c95381a50e621e1a4c5c1d320ca46ea2a7c3bd07ae38d42a7493b9eba3f5a2a7c54f06da24ec7ae92a692770db41de83d715461d6c4aa454f86da1cdc3c983bd07ae137c01385190076073c0b6812300a654dc45088c317022dfc7378d150a9e24ec78281670d9203bc948493b8e6e0a3c0d28efd0cc9153e3c9940486db0ef41eb84df004e1464263837106be0db42a780270a322a8c49d454f804e1d0c2a7829092770b4494e815486db009c28c84df098e0dc41b6874324c20a421b6c4df0a32009c263835f06da0dc41eb8557077a2a8c93282d11cba4a748fc88c302460834104800f23062e0401c8e6f295a15da013c51907e20fbc12084c50496093c26084b7004e06645c2898b14a2122c2a8848f07ae0ef49308aa312763ac40739273934a37dc4d18219104e246432f82830709499644b89a49d633ac452b8d671a6605ac0b388c3231601ac03b812726e13ac65c28199044609bc0c48df7043124ee75889891f72085c1c2893b172529465c281992476482c10f866503522942758c989130a1a243c4498b8a3212dc2a9848b098213141208eb10e861d6c3ac838306fe262c7a9c11d1e893ac625b824104961304939824f004e06647a98b85044649943e18b4907060dfc60b803104de29447585273805a0e0c955837ea4cb146425b8553091e1b5428c8241098212dc75b855309163d4c11189b124ca22345b088c500d601dc5bb8b81182e312473793950c06031c0b352658a3212dc1f784c10aa6122c1c1837f023a3df2013c241096e130428c80270aa6122c24780850dbe49943e18b531cde3d4c0b551a58dbe4692932c75b209948fe8b687c2804f146412084c5096e460c260824f0496009c91f51838aae4c14227848b24c23eec04286df0f8635b45a98b4d150e34cc8c183d6a4c31d0c3ad8988a47f0f3c1de8241049e092c1f7855124c2153c91f52618d8a54d49058221001e06a4332523f810a4692013c3d7077a48fc0138c0503322944921c0b300a60b4a91fcaa30a9f1d6c4d84027804e153a91dc199170a08822a7c02b0a9d48d60298154a417197c90552338bd21dcc905c1d31f0547e619b8241259947be49d8154a3bb1bfc3ba87da945b28b45c051d5814e3e7a8e7caa70aad472e0e891c0a393228409a943ca3830f3c82d4eb58cca2f5c75a51bf87e6092c1278c05296946ee0e881cf1b7e471a8dbc48b22d2087a8d6c00b02a945a60e8848b079e2a9c8b485230aa5469e3748d411655461637187c3169a34cc5a98a87010211bc944918391860e4419651658a3e0fc40e88e5d0e664362898c917134544be0ef90d99cba0b4c06c8252a18f295c6b388eaa16f0a3c772825ca16b07fc102803f039942a60e981d1039e0cec6488e9d20bd42662c6807313b1421e6d68c558f4216063cf8b1e848b3154122858087171934a9d937b18ad091662a88ef048a0fd41c590871b22142c3ce845f2759421e47783f518aa0e2c22f802d07b23c3c3709087022642645a98ea921c61324200820500ce021c9e194e0a13300b43e187430eae353467d50878dc2117c1f383e5031a1d6426887c316922d4c60b8ea904ee09c410281ff222a03b4038800713ba28cc52481cd0cb608f2787c3d917e63fc21c5c3d90716421a62acf0f11de315401680f307ea31b484c845f09a2334a84cc3d7210f39f45b24f0f87ea3c3a822c4f3210d31561fa8c551e1f3c3c1eb8dc916c93c3e4778c6d048a117c7564c5591de09147ed904518aa3c3c77c50938f2a1efa77cc13508be3abc0b484011df141ae6848204a08b23bc7ed845f048a)) (q (ReplayFast.packedGroup 6 0x1c243ad8c071a9e2d4c5a68889110639bc69988c323d201dc035906901d245428f4cd6d02d603a407791cb825e41a28ddc75b180e353c80c8b53169a222444180e901de39bc6998e071cb6230c8dd85aea383548c2d74aa3914204d42a7417b8f564de442d817a8f5705ec9bc8027066e149c3d583c3154647046ec9423180a053c8b4c35b075d2a8e3d58b3f28251eae29386c506ee06ec3d58709170a2cfc6038b49182e0ddc0dd875b004e0cdc1e791690aa632343d784c90312397411182708f57149c9bc81bb02f60ddc01383370f561d6c1f08aa3239643623d5c527020a0ddc01383371e062f5c37f87ab03530fb40e88e5d05a6093491a8155035232328e8c079004a16c20bdd37903761c2c1bb875b0d8a04143e18b4d1c0e34cc5a98e6f0e1a41f4042817b231616bc46288c31cb603a407788832377204c47b518381d247428a0caa71c51433e6028c8ca1633c0c7c88bd6a0e72f5c37982432951290e11f828b01a20b42437cea3001a21ba342cc3305a63974348805304f609f482f4377820a009c19b84f10a4e154c1e7837714063a8c342898b18663dec0d28f9f24860b3a4c5c1d3039e262a501cf0317ae1bcc7c88243041652a21bbc4f10a4e38a42788027066e149c0dd83771d461a1447a905f1406003c11f8efd26ae397422c90649407009c19b85270d0a13c482f8ea312763dec015824303a6074433283f30d1247a247acea3001a073c437d23100a621ba342c1071eba1a4464281cf04f205b21bbd37909e2009c19b852703761b141bb83f303a248b447a811f1eba3d5c4468a03118a19945bf86851a2a32343dc8c690f26450247ac52709e2009c19b837707e607449168b8511ea280c3878a430cc9280e48b90b124a523d629384f1004e0cdc1bb83f303a248b4a37810520be33848a08e5d047e280a1bbc4f10a4e068c1bb8b852462090c867437789e2149c013833703760ddc8a081a30aa60f3c082907317a631a402980b7052a003c33f82ed23d223d43f68be0a0e7074c0e7870f20e50dde3d78376a2830b4c8cc81cf0cfe41ce7ae905e86ef13c401383370a4e154c3d88ce10cca13b4341837723d10aee0e782bb219d41b65d9894ea00748b45c24fd7982e312467882770c0a444c4bc840925813cd60b3884124a13a8e110821f03461f460e883f28b8b162458f43e18cc6400a0bdc6c50e161c340429016820b00d40bd85c501521b7c1f081052ada06ea2e2c527004e0cdc3e8810502f60f84013833707aa056455381d10b8a087a0bdc527004e0cdc0bd83d50ab6154c0ac8aa70faa074410f417b87aa05ea4c5d46d20bd05ee0ac8527004e0cdc0bd8275937a156a082c1050c860f5483941058a4e009c19b8105131609d464681a503423f5c6e286650b1f1ec48cc427581363cd466f41058a4e06ec1f08027066e1d6c082906d00ce026c0548cdf011e332c6e286df01763a8c0e981d107e60fd48a08b7716f22dfc60b8e27173e34542d885af0f7216243c9879505a24f7c111824d0cca199c2c7801f04ea13243e851419c2a0f241ad92ee9d471b7c0b682d301be1e4c3dc8b4d1a6638541e49323132641d2082c1052136073c0a48ea2a1a70b94aa7506d87aa027c36f83e10a4e009c19b85531c1a06ec3ad8e1516fe34543dc8793154e0744646821f21b21a148694fa39f461f821f0c027066e0f840ac88cd068d408634282829faf068412188869e6b08fc4434f218d92197274ec6630979171632785c4837726c40dd4b7d970a4082501c155246a2f4c646821f07e606945be90b090df30cc10f8f7b034a068c007866507e61ae479a47378246088c9e581668c1f30cc10f818900ce09dc2a8cfb702d5144e48687af13450b0639f87371cb9093e12181a30ee20a3a104cc8d083e261a0ddc027066e149c2798556835300240dd41758ec6223430185d114ca30a473c82611fd1009e0ba80270a320fc41f787ad137a0b1c16982d1260a13146fb417986b205e20bac513004e0824125824f098212dc16082b917ae183c6e28cdf03523dec10c8283005e05d42a8837c82eb41b40ba87de8c1f183c01389bc823b0474019837c8f57122c8e0460f804e08241278bd70582092c091851307de1f6c3d58fbb0c1e21bc653923523dd183e0138fbb0a32082425b824f17ae0b043ef87db260a130412584c50a260fc4307923524e51eae10482c1004e093c5eb87db096e41b415c824b0a260fbc1e5923502aa0864004868b037508261f88aa7004e1eb410441a9828a371466f81a90431082601385191cba08244de87aa8fa30f542a947ab8aae08443ed42098412146472e81d30246009c65385e90f561f441eb886f9c9a144a3e8c0270a3226f475b47ab804e14640a28cdf0f563adc3e981588f5705d43d5855704221f7a3d5c5510fa20882104c0270a32397410489bd0aad144e013851907e236fc120808b0cea0b440e9946d29520a44104820b0d21022e7cf87ab034a52a2013c51907e2009c0458dbf048204346e2888705a2073c8548e9d08b2262a086c10d1fad022e013851909be022c1f089bb1d6d022e0138035004e0f54045904c841b392485087b881173c8428c84df004e126c10681231b8a22841ea8553089e122c70a8b8116f227d45cf808b07360e6421682fb0a262b045618a9f164a236c23289230d92) (q (ReplayFast.packedGroup 6 0x2e7c5a68d3314ce22344418889026201ac4618e21113e429405f879d141a28dc15782b32806143473c81cb0d921192190c02702f60cfc82683cf06422d4c5a68e6f1a6630ac8e688c511860a4c075888b232d0c860bd84f106421f0c3a189b1004e39144c4898d1b9242dc47889d28643009c0bd9481209a0f3c09886d5064228646ef879d09e205ec3df874320863912190c13118560a4c7238b1d0f2e1d143df42978dbe353a124c8c3112e0e0c02d8f5c848f009c0998247066e257c28d84e10492131c013817b067e152c24582970522039c013817b067e0d641b8904d1eae525214bc7150e8610543b78d4f118a1b543648b81163a39bc723424782f6009c19089b109e215a4098824720f20f3c07385530a42372414b876f09d915a6292946e848f13c42a5802702f60cfc2b4888d082a047c2768291052a091c39e81a10c32185c745855f0b7633047378af7272116ee0cc85bb043d15a6462856917022dfc7378d152902287c0b380e70e2a1b1436a8221043e2c740d181a11c8e3a2c3b78290943f1e74a674321864213d43b892468643198c19087c90a421e3627885568ad3019c84543218d8a15a43b783208ad305ec013833f1c021d5c6a7454b804e05ec19f8569136e38042a5878c91f726dc27a877112a6287a2a5c17b004e152c19f478d936e123c33086630f920fb4290890d0aae1e3427a47c9804e36fc9cf8d268f5755746e445698ede123c4db83208a971e74a6d432189e2047c9af40db9d32036c1d8417b82f606ee4de83c082f71eac4de8869004e04cc190817b1c9a4de20bdc56906421eac4de88690e12009c82688eb1c322dfc27981bb066e152c240895511f62cbc5be8ca70eea1da43e2817b1346225c41388bf0f9226141c487ed11f12df64de8988965f26f440090c491f726f4638933b10031f7c20fc7a9194d06ee4de8fbb004e0c844758e1916fe28646a18ddf0ad204cc3d584f3137a21a401385570a0237241fa81bb107a22845f290f3073a222c44282fb05ee3fec3f492f50f42499a0ddc709209a26f42ab81bb1b92254445c898518e2262420f8e3719f2329a2b4c9bd0f56123c2b48c5b12a2379c2798dc90aad15a601383210f5626f44348d91111a23ac70c8b7f17ca3eea190c7ab0e1251cc2b48321091e171c7c745698f561c2447d89bd209a1df427a87db0f5219940dd8e4486431eac384947318e2009c09989bd10d222344628b7717022dd45bc8e6f13ea38e45cf816902ce0584723806700d603ac00389dd165e3e3c7dd8ae51512113c19b88a109360c843f385cf297a18d43d0859086430d5c1cc83211536235c4008c530ad2248c34d86e896871dec76147c9911a27241de90108f57009c09989bd26f2330470c8b7f1c2a3eea1bbc7df0fb6194c3bc41bb804e37242a58c1482f71ea44de928b1686269a082c2ad04de06f48fd4027804e0cdc082937906ee05ec0dd8527137a1eb42ab87db0fbe45941f984171866074c2f486530a4e009c19b81bb137a155c3d6837702f61f6c8b283f3082e51c4110451f816602dc02984bc849b087ca5587d103a2053c1f98eb5049a1e9c16842cf877a416a0ddc7ab02f6041401383370f92147c29381bb016e1b7c10f81d1228106ee2938377020a2f2407780e90f924de40dd87ab02f6009c19b8edd1f062df4167812303a2228455393fb1c521a5c3ca86d5163a38545328b8100d63b8a5bec027066e149c0dd810526f20ddc3d58bc901d203bc76e8f831df6147c3ad82d305a20744111824d07e62a9c33283f516fa38a433380671142230c5bb8b81182e39bc54381691f1204b46148c1d04c209c27c1c79311424fea76ec5270a3e00343d583bd1f760d6c0a790751326081a28fc5270a3e2a9c3e48027066e05ec3e881990dbe38a228fc027066e05ec3e8837707da147c0e88f7b1f06003c330805323012f261bb810503761d6c0bd8027066e2f240b58d67169a1efc3c98edd01761f440cc90190a4e26dc5ff91408fa3087c8be87d09dbb490c3e481bb06ee1d6c08287ab179205ac6b38b4d0f7e1a5c50e8341143633c460b827704e619bc39191ff0cba2c7c1f384af145e2e2c4ba8edd20ae3322921c10526f22f240b58e1916fe13244619379004e0cdc29393e50aa547fe3e4937903760ddc3ad8105179205ac6b38b4d0f7e1a5c70c8b7f2316286c678817b004e0cdc391823d1492293455086d51186225c852912697930ddc08281bb0eb61eac0bd8027066e019c042807700d6087c11081d303a206241f9917d16fa02ec38a89dd14922f240b38a1b182e09dc8f7c26f099e08f28e5d06911852f26082806702f6009c19b821f03a20fcc110841717911f261bb810503761d6c3d5817b004e0cdc3e18b4916a6305c73791cb02d6059c033808500ee01ac10f822103a607440c483f304ee09bc5be84cf018a1c543e451cb83764de408287ab06ee1d6c3e18b4d1a66462c07480ef23de472c8528c2900d647e60968d6ca39704141bb91ef0a4e03bc07481bb26f21d6c3e18b4d1a66462c5a48cf102f6009c19b83bd0aa6132455380af03a2087c03391cb1ad947be1bb81bb26f247a63ad8e1c8f571eac83e51b78da62c723d5c1050f562cfc033937906ee06ec8db8ef1237546de1e78516a2a349b473e47aba36e05ee9bc81bb020a1b141bb87ab02f6) (ReplayFast.packedGroup 6 0x6e228bc39d094a0e62256c6cb0dae2284234851714162c7458f84ad15ca230c037807b17022dd41b68a6513ea356471c813b0a8a151c31a92b50a06164455282fb07fe0c9a28bc8a10e8a1e5484444ad88d21b2c36b8b1f11862e047548d590a8a151c2838503154a10041ff81fb064a012c3b28c1289171b8c793848b01020f52245c6e31e4e22841ea81351cae05a431b8e190bde4c02080c02702020cfc3ce88a1213a05da240cb1316fd05de1ea8f26820b0f6c08280ab066e05dc0804337822a18fc0c34177867e2284013879d1e4e412c514888d198904161ed8101067e2284013879d02861b8427881130f822d4c5a68b4b14ce2c446998e07173e375c31c86370b1a162c793904b0f1a22ec441926d25321fa45918dc91f2a17644f48b910aa6070403e844f1be504061ea90cb07aa04140bb8f4f0c92310c080910082ef0414013815d066e05dc2788f27137a3f0475b844108721dac24c83ef082251ea19bc105004e05747d3811303050b3e4de8868820b0f5408241798b9a1e7c31b4105822605f48658f27022613c401389bd1f823adc22084390ed612641f784110516036412a4027804e4de204dc6d92531023e3d0878a804f04141ea809b004e044c87b8aaa804f023c08288a1004e0f5428b879d095a4e5c5a68d3302f2152c0544179811e026c45084ad1e56171a04dc08f020a0f5428b8027013616ec31f409b811e38544508027011e04140bc814307aa145c3ce809b095a1d5ca758b8116ea2dfc4fa8e391a2a52f431c86370f724f3c2e194dd0b9a1b1432e8a0b02262a3c572817d059e056c01d80590b22087c40d8337093603341cc42cf820a044c27883d51ed105e608283d50c9e145a04dc10507aa145c2568757111a02a4aac8d4e811f04141ea8525011e026c66f88b7066205e2047c10507aa145c2568027011e3fac0898117029622340c282cf0901023e08283d5030e023c3e482cf095a223408283d50a2e009c240c79d19d10b3e3e4810507aa145c047864f0152009c3ce84ad0eae223416793970246189c5a4817d18924ac2167c027020a0f5428b84ad272e2d2c5cf8b4919e2225c0478757111a1494a75889d11320b3c46b8e2b12e213244a18553089e0cdc240892306b2131c47e887901b21ce44d442cf804e04141ea8517095a4e5c5a58b9f16a6299c5a48cf118921d5c446852529d628345d78ac5059e08a4113894f12ee25c4264825f09ae23642a986031cf22fdc22786c9120624a2167c4ad004e0414a7582b3280614442678a1e811f04141ea8517095a009ca7585490f3a5564047895f16a62d345a58a6716222e7c3e48179113a2264167844f066e122c629849b08ca283459794031cf10b3e08281791132227401383d50a2e12b43ad895f16962e7c5a68b1116a62a1c5338b4919e2305c04785492ab253ac3ce85250aa60b3c2648423143e222450687e9158a27ac5388b2f05660abc13982710a2206f40c4801b191e0f9c64682e122f64d0c6654b2f986e2bfc11282290bb64d3c94c4a1f92f225dc46d88d7141a39e411384a90565257e08283d50a2e009c2a495590f3a045c25693970f721d0ca3c417982f21f2608283d50ad213c47ea91da82f312b408283d50a2e009c3ce93fa811f04141ea8517004e1524aac94eb0f3a045c29284ad024604fc09c94f902fa019c66f808f06b60cc40bc90bb066e1fcc2b48bdb272e2d245a68b4b22f6305c6998e07173e16242c588bb0b62220c94c87e92a1a007c4f44231a03608c40818cde819b03341ab478d911222ea2e3c10507aa445a2e1c6d50ea21ee22ddd55909d9152eaac8f048a9318fc80f451b91fa268a276c79d11423c12256c10509591386a93810b121a22d4a7e448f82ce05ac03b933482f752043df87c30f2e46d2082c10502f60ef48264415844e09b2123c12b024a30a20bdc027048e05ec5a98e6f11d505ee0bd824729ba009a082c027048e07140bd833f1856359c5a68415020a138436284ed0eb64e5ca4a8793091e2ffc8e744ed820a009c0bd8247082a0cfc0e28c2b1c322dfc6b38b4d09e6155c19b895524c21efc461879324c91386082802702f6091c20a81c51856359c5a68c0709e6155c19b895524c21f0a082c02702f6091c20a833f038a30ac70c8b7f1ace2d3450e8b9f1b924a0c08286c5180e3c343a187590e921d54aae9481131a2c7c46a8b9919e910560e2833f136226dc3ad9494820b009c6e4851b066e14040bd833f048e07140989079020a4fac6ae4321928225442f1410587ea07146158e1916fe28646a18ddf1436305c098875b2316041411382251186554c44f87e91ff62a3c7aa4247804e05ec1238321091e44fc4db8f27082a14846e485490f92068ca3a890b0442002c0068ee512820d1405988e918b6171c2e18d3d020e43b220ac321091e26dc3c6432182f6009c27883210ad23eec19b89b1082a039c805811e882b0d645ab432189e2009c0bd833f06421054276907901ce1382276c131118a2e045bf8e6f14ce3454615937d239a52049f6806b09da3fe472391b489db52040988e21017e1e747c282af280628e40e544158642009c0bd833f09e2091c446811f09c210543ce87bf0a961d0c276454b823e1efc3a18291052a2fb40d094d089c3122c1e7926d1b92154a20acb531cde47349be8c2b1696))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x345443c854b154a114c81d44a381fe1b843718fbb12ca259c7ea8b7716fe33c468a87bf29de128a7eac0ff12ce23127ddc0ff05963e0c5678ad315aa33c46998d15118a02bc43c88890a963e8601b8c369f07151c2a1845f08a612a45ef4f6981020b2c2348b8116fe39bc7548a871ab23454734816902d64f0443c80bd1c421334269854b00363da4a1b8aa48ffb47b45c041ed84e207b415741f99906379207fc2cb0dc21b5c36586e30ffa03fc444893f10f21efc5af865d11123e0c7d0845303f22bec0b489770c5e507a7d0ce691b0e22243f287e3231602045c08b6102d22a1c05e91249f07361c234918b1a223e6249fc8891a6903fe3fe82cb0dc21b5c36586e3127e220c07f8f8315b2283461b87e917062c7443c8b4916a633c47378d591f2a3e6422f845315f633227ccc5470a8a2bec28385091f1d3e56734816b02ce01d40948c289f1f18fc1df8ff09f071b8c36586d705961b8444e88c321122e043ca8a871ab2152c32e8a6f1b0e11a49e094ed09a62bec21693a695f713342698e4881ff24fc44187fd15f62d4c5a68e6f150e35646998f07059611a49e0854509aa13342698f49142e39242168f6901f603fc05e92da9ed3004c00e83249e9300dc3f44afb85961b8436b86cb0dc621e43df854b0cba2a843ce8a6f186e2bec44e85db11862e045ba8e6f150e356471c8f49017a03ec009801d0c82361a7a4c6e10c6a206c7a480fb002600741948f0c9e930b2c37086e30006361c23493c1064e134c1704f0d8022004c0b4863f01563714a7a4e8b85ce22d207dca1701f639a44f4493f8dae1b8c69a88790a962e2c9b3893e8ffb1b8436b86cb111a1ff45708b1f0b9a21e45a48c491d1617f49cd94c68ffb223416586d70d961b8c5c58d3510f21efc58e879d1e1a1fcc7a4897112ee100c3fe84c909aa133455288c508a62e045438d590a8a1404283842d064e22d41dd8f61a2be38a27a9c2e5262139a60348e689e9322349b34f0d911a24fc5de8d331e563b7644e88991419394e62486030bfa394c745cc4919e217f43fd89709ca703c42b74e45899a400271bc57f0fe138a61dd8da31ec138061f6831b0afd357e2348d86905f1f2407880eb105d35763df8e5716a601a403a8e6f14ca03ac0b34d4b8a8a1d942808e309a43038c7b34c8f80ce0d6c7508dfd066614041c0837f01ce132457a493f92e224fc4bb448b89161efa251c7b712e225e439084a30a964012245c6050bfa03c4075848a97bb0cb440a88c296fb227c4614b2f89f250ca55cc88b11892a061df8f48945b4f046c340c7818e122e38f8c22859728b43718c8f091a0b2c040813502d21b8c647848d1b560b2c2458e1916fe462c0d7875b1ace2d343df844f010228b450e83411f5222843ca88c10a962cba516c6e3198924fe20188e08a730e0c7a9837e89bf1b8c647848d059602046d581af0d8a137c51688970a72270c5e7847712aa2a04497929e89bf1b8c647848d1b560b2c04081af01e605ac70c8b7f198d0b2e0d786e3191e36ac37086d70d960b2c3ce848b0eb64e5c5a48b4d189234cc1b0888d1182462c44e889917ee2b6430185fd15b603d42b74361979e14e41ea811707060d8462d44db908a22d2245c6e3191e270c23b90411a422f3a1bcc9a51aea4a2c3d942cb8dc6323c5e784df05950b6e48589a285971b8c4db83d5196d00360068145059506be64781af0dc624fa0d7c6e3191e11dc6df8bcf0906123422782db1cfa09041bc8081035e1d0c24584db051606240dc80090596048c0b48a1d1ace34245a681fb037a357c33a44db835e1d0c3718c8f091a0de4040848305b639f45e7824101ce05ac6b38b4d0f7e1e4c33a82d100b23d72245c1af0dc6323c246837901020b6c5e7824108ee36fc6d587810f061a2c44684db051506be3718c8f091a0de4040848305b639f45e7824108ee36fc2278dab17ba0a3c1488189035e039c0b58a19143a38e468481fb037a19d40b6879301a2003c0a8848b023d281e4aa833b1aba1ec44d143798dc6323c24182db1cfa0f547cc42db8dc63c9c16d83790779136e0738b6086f31b8c647848d16fa36aa16dc6e3191e120c6e484771b7e2f3c24d848d089e1b8436b86cb0d8a25546a588451aba225c4c288b50f3a2354080814301024e9450c8a1d1ace377c6a18e39068218dc31c82db098e088c157940303da01347d4859115ca2ae45058a9f09b61734503811f06f10b6e24d834b1ca60e6428782fb05f216445728a0b153e175c16d8b229abb24bc485949a9a972f3c4aa84831b9211dc540928b125e526a693c35913de37f402d82f502463d740b4837d25ce28725bec3d5274a359c70c8b4d16fe2df267ac5270aad323e6d586e31e0e323c0408cc519d304d46a58e14998b26dc7de4c8f936e0f5461a4a8193862a04a5f45db8186176a60ac8c11793227444c8c36945b230c0798a2c96fb462c9f6854b29092d5e077816a965f220c61b4b13822e18fc3a1875b09e2061c148818301b23d3a555c52328dd257e4db932490f31e543a387be905f4944532806902d11f260b5816700ea49423c5c3d71f9d1bbe7d08f790dde51b239ccdd328560fca0b2c12f02c9171e036807906d916ee03692588a971b5c3658b1e863b1124417831c8a9336fc01389b70aae2f3c241824105220a2c165868b0012) (ReplayFast.packedGroup 6 0x431644582e09d2b10140108e949aff3e5c33c8d7ea177142c6ce507985f201bc196507588d2347282dd26b0cc90b0672e82c1098a436282bc027089e11bc4db8556835f009c0d793ed1ad644d46b65055899e41361138272a087226c093812d20d1407e8c58b7d0fd2404644d88c29fab3564a078fd4a00b059c0b58127025a527a7eace6f1ab2059c0b592191ed2049c09692ae8bc726ac2f18ca7130520864a887f1104226ac4a082c511ce23a42104fbb969a381c5a98d59150e3aa42348d1d010e08149e0832d080212741c78cdc834f1b143e08b4d1c0e2d4c6ac8a871d5222840d384691a3a021c10293c1065a100424e8cdc834f1b143e08b4d1c0e2d4c73781a70b5e18b40b48034834f019c04281a69f4311a468e8087298616bc9e08af7093a3aa4543820504060cb42008e6c9eff0f6c2ad4f2f88d23c1e92e88be9b531e8431b4d79938a233c6538fa297a3198c38587a72635290e1cb8627072923d6552835d01f217449b14315895603241ae4311862231b43ab831101fe1f0c5a98e6f062a1f240b5855d87ae113c07380f309e215742a989cd1cfa11bc93647c981fe1d5c23384530f862d4c7378d591ed22a9473c87c901e2152c92880691ad90c561888da9067d0c46013831508aa119c47a8ff916a639bc6ac8f69154a3d1418848f5804e1b7c18843159af2009c3ab8467089e3c1c5a987c30f7e1b143c9869718c6114479785010a06142c29d8e491f42286c50e8c1706820c54079945b04e619bc391865c862b2ffc7dd8e0f062a09046948e5d05220a2c0e781a1034a4014007431597fe23d41f98ea320be068c0338d3d14860a2c007824317a20c543324f2f889e1d5c0138f0716a61f0c63187bf0d2e119c7ea849b099a3da45678ad3182e359c42090111e5e1b1475180671efd404601380f328b64f241398d7d0cde00f41164fd5804e3c1c5a98c6308a2119c7ea8aa4a00b19941af873118793f563ab802725460c427ddc691020e53546424f07804e119c7378d591ed23c1c7d0ce791b0221049288e469ed313348ec4f45a4fa152c778c16702d6049c2dd4d79804e1d5c7788f451af226ca7a2c02708ce2d4c7378d590a86140c2838aa51cf23d140b4816701d616ec1884f45804e049c92880f124360c42778cef113653c1e2288c629de3009c78384d50a7613343ab8467089e11ac22a8afb154a39e47a28b530f861b1436a86c91de2087c751865d03a63f6482a4f45951604d47b44f078eae119c28581311366115478384cd15f62a9473c8a8b1e8a2d4c7b4ce6f13ea05a40b380f101d630a40208f549e8b4fb43e19481251d3c1e7638ad51a2a35e6803831088cf3c1c233846108be35e401a4f1d916e53e26bcc4671af2118422f823908ba0fdc1fd89b51e1203cc863945a9e131c2c6c38653205a31d211cc46708ba118463182391e0e1eb211cc46708be118478383fd07ee08e26d5c095039e087a15bd15d02a236aa11cc88d04721c2c3a182b69e0f0ff41fb87571af2223411c4e65803250ba6d5c14f22a535e6233845d08c2318a6afc0e704ee3d72233c02708ce118c83e4d5d939e0f02679c6531f45322e2308e4898cb173438b85fe96c7374c98a49579c4e0d04a2e83288e4f305c62482730bfe1c9c11e46e388a21512370c07d271d1b5e094863701863992365c0c1283112b65bd8a3e81ff31945b186cb0dae255c58e86e301fe26ac2568dab0dc21b1462d895119d2322c49a8c99190614d408589410f2610340998d5d0e8644e2632c6e30dc251242564b638dc603fc5b182cb095a1b84a248c65125a26ac08580f319a6132478e4c658dc603fc9ce4957895a03fc37187150f2a3c1c040895712161994a9f84752739255e2568f0701021e5438a86e301fe26ac3708c650cca54fc23a8c5b0f0635344ab4c658dc60b2c07f89ab0dc221142568b631e0e020463281691ace2b4c2a28f1b171531960998135116a40225c5c90b0a02328c87a4b6385961b843718d5e895b1b8c07f89ab0dc212b41df8f07108a316c45a8a2d92a233646f38c83128f268402d83b11212243418d44ad8dc61b846c88947095a361a289cabb1356254c76285131d0912b645082cb0dc23c2425649478dc61b8407f8d9113560b2c31f955d0216045c7838469145a2aec4a3821712f61ec416d494781fe1b8caae82cb0dc2364431f81171e0e11a45168abb021626ac4a3879318ca24b44d34947822e1b8431f80ff0dc6042c78381111e8a5574a9f81b9059636442348a2d114242240888dc5022e18fc30b955d15762d3c7a78947089631947184b4f822e038c83b844b070928b6450879d0286142c3b28d9b169e2b324a3c11502fd152e0788d7881ff36ac07f875b0d9645c43ab82cb0dc21b8c2a587e51f4225bc4628b811ab23e647b48d8691c322645b147e588be114c724454b8dae03fc3a3854b17160b2c37086e3099a28b41f387e51132220c4a388e1118233cc4b94609894618247244fa18dc21b8ca7780ff0e8e152c16586e10dc628b66c393c115a634cc8c58fa092cf376470740ff85961b8437180ff0f3a1efc5a98d59145a03fc3ce87bf169a34cc7ea44a388a6467a07fc4a3114203fc4b388c305961b5c3658b8116fe356468a85470a8621e422f84530952071a4b3c8a101fe0b2c26684d312ce23045c08b7f1ab2)) (q (ReplayFast.packedGroup 6 0xb2c04388c31e0a2e045bc8b7f1cde3aa47138b9f1a2a16c42d78c070f861a8438b8b35004e0b2c04385af0c5633040bb4b3588de11946bf82048ee7068c64247378792060c0c3802b116d06563bd877901f6065416b84bb09aa11149e08ad1077e0d040c380670c8106560ca8a571ace33920cac77b038a1de426a85e90d2a1d0c82a884f04e6065413b45e1a66e147e5c088c48747071426a846d0a8e2b3c5698c171ace526462341978bc24f0207dc7730ece1dec2f481971f3e03ec2918705225e33221d0c643029a557a1c2ce5d0e6e0b4a07dcb350ee6065c7cf87670ef21dec2f480fb17ae074c5df83a11ba64e8472e82d321b20e8c25b83848743074c1f790d90a3e10341c283a1070d147e0e98bd729563dec619851f082e06641ad8384977f0eec9d0937307de121460287d081f72cd43bc877b0e862efc01690f7159e305c6ea8ad31a66359c67880af220247ac8c580e901f63d22880d0f715a6359c5688b9f1c4e0eec1c08cd925ee03a407d8ae317721ed423692210dca42cc6298570a1ef2efc2a393c108da43b61dd9328966b065c321814d09b30efc0c141978ece065c26c86430792060c0c381471ea218545f1887f070113660cb90ed0ef2190c3bd8bbf0ece17a41df8bf920360e1c1c093c1166a336456885e71c4e18542af84d921e73d3c2bb88b7030143b60cb8f118c861112768c46d1af536c68d78386832f1dec863819699cb23ac3bd41978ef607143bc8bbf0bd21a543a1905504e609dc4278ce5032b065458e8b1f032e0a7c99a801515e9065e0b38d7d1ace142456993f3154906563bd87790e8607141398db119e200b4427827720aa17a434a8197031e19ec0ca897912ea220c6cf894f02562eb41f585091af936c60e28a1b159e32f414f816699cb2efc0e2884f04ee4154013818f031a2c7c552842319930ef455383869987115c17e832c988f09cc13b884f221d2efe26a83bd1da1075e0eb809500c92ace4458d4e948f2a7c56085151c92295c699901e933709dc13880bf094e1c8c1ae4551884a1d6c26a8c170aa2129c13845518eb6135460b8cf104ee09c405f85508ddb32f428395211ed213542a386ed13360ff41fd8a470d1a00d2523c75b005a13545a48b770f861efc36986c729261c843918975188e09c24cdc02d09aa151c7b49521197a141c376875b154a39e44cd8b7f1a2a4a8a376c44f005a1eb44da870b0c0e1f6c09a88a12466153c1fa8d808d1b135460b8cf1148d15b626a875b16ee2e045bf8cf11ab234544bc89751ed21efc4418721129d11c64e191d688b752444bc42618eb609846b64045808a116c07f879519c9116e02286590cb603cc01680e901de1d6c013845b07f602b40ce8c1d10a628ac51780f914da2cc45c68ab319922f045de8bbf150e35646998d15197a1f0c21286ed08e201b434688c488b707143ad81f5176a1e546cd40458eb61c843df8b531ab201140c683fb0a8e009a022c0f30eb61c843df8b531ab23aa47378b49182e252412c865901d207140778cef01fe3c4422d856d1b6201a46b68045040515b629380ff005a1c843df8b4d1a6625244a286590cb6108c55390f3010201a404183cf185227a47c18a6f15c643b42b68cc30fd224045b950f388462a9c29380ff0f7e2d346998b53150e3aa46b68203008a39b421b8c2914de43b419283cf16e63e0e4db91d688b7149c2278e69185236c422d842308ae26dc55383cf0aa93c4607f894904b22d4c6ac8b49182e07143ad8cbd0a8e3e0c21281f323f236c2677c027238a32f4212854699cb0964079802d0eb61efc5a98d59169233c432c80ef163625d42048f110a8e02b4672885319de0672788c0f30eb61efc5a48cf112ea102432c80e901de009c01687bf127e2d246788b4d1a6602bc5a98e6f01f62e343f48cc9113a4272672c02d169a34cc0f98d6d0c4e230a5dac75b0a8e2b5468a87c30f7e1a5c07f8ad31a66359c5678cf1182e339413882730cde03bc079802d015e3c44390897508122ed2788caa11c7a4a4c5d683e72425339634b82a30e46129c6728167018a3c420fac75b0a8e2b5468a87c30f7e1a5c5698d331ace2b3c6788c1707ca0fa45da872319ca059c13b816b018a00f40fa4ce581e609640168959015e33925dac75b0a8e2b5468a87c30f7e1a5c07f8acf182e09c4139866f01de2ed2523c75b04ee03cc0168271148e0fa42128cbd15a62b546998d15015e301c3df86970e462564672ca49149e2a845d9866d2425291e3ad827701e600b413880e9045e0f9c9b683fd110625d43948959149e41b2117c75b0aa2129c11784af197a25d456a8d15180e1efc48f866d0d2e35045c18cc88aa3291c672835d15821c8c39487bf12ee24fc5a98b4d110628346ac8d331186150c44f851484c31d6c2a88261004e13543e18b4916a6305c6788d5904ee09c407781c501d2150c2a384a7084a339492890f2a1eb24fc3f44ce59496339473c50f3804e13541388277038a03a4253842515f2291e5238a9f19cb08f41fe872912e915466848b4b180d09863ad81fd04c20a9c67290f284c307f4022820508521d6c2a880ef01e603a4614802d04c2301c5a48b4d19e234cc057893f239515460fe820508521d6c2a8804504de09dc06284cf09ae09841ae8a370cb60732879c1c5053209ba876d18b05c1) (ReplayFast.packedGroup 6 0x7c19489572a59181e53b80851186430c5c08b791cde2a1c3038cc093e7021428484510a8a32cc5688ad30682359c699832f065a3304462918b17ba007417e812513ed181e0959335003a007c1948957061501160bb802d008a3b3c4f986071a5e54e44508cb68c0f27cc0bb80451d9e00b426a93c1298626d430349f3805a05dc0228ecf1f5627cc65b4fab810e11a426a91eb278203a40778ad115a60d046b38d33065a330446188c5231640c2767c045010e05dc234802d1f56045482e87851a5e03fca6093c1196e132470a82951d9e2e0282ec1771f560114016905d1c2a2e045bc8b7f1d5235647138d150e22021c934846901fe21e49e082050b62134c6bf505d82ee3eac08a8045005a0534822864309b1411604380ff1ea253049e04fab9f5627ce022808716ad153e043846901fe41d42a78393071e27ca7d5ccb7008a05dc0438469005a3eac8f593c115a22b4c1a08d671a661904820c32d1982230c462918b003a02f4818c0471f7721848344fab808a05dc01684c9023e3d447c3c77b05223db612186fd19413d4626984cd010e11a407f8e670f8625bc4628b8116f23aa45438e2719ba0cb2733c0ff169a3eec5bd4045808a00d2697c9c10c0d01160168aa3008a32de4d5953f2a4e042c29a8cb725fe22d44be89a4996f26aca9f9527021614d497f88b5134a25ec7184045806a01140428b5799d200b2497c70b194101160228b57125d32864da93d696af011438589b50f5a14d49eb85e903a60b04652492f8e16047c3bd892f09ca383c7018ea303a214bc05b8f7b10de003a497c70b20be0a444c582950482068c7018dd310dd0116042802d19d201123fdcd2920ca0a42022c085005a05dc02294c10c221354130875b180e503c6b68679169a04a47378e0716ae399a308c535023e184437c913f20ca090c916820b05190116042802d02ee1b1436386d30c2213543ad86791cde35640b48e6b197a151c737816b01de1354228845d008a03142538dd08cf32d4c5c092a30cef00dc470918b186d184629a86110912380c272907116c5184629a86110f02419497f81d30d0a087a308c11f0c224bfc0d2828d057a30ca308c11f0a6a18442728e0f1d4607443424611a366417c0a894d4846f0d0471383f9065200942d540458eb639bc52d816b04e203bc0228e3c82ef05dc49782370ef227243218ca10c223aaa11bc677004e08dc23786e502ee021c3ce8a291a5e2d345a58e07173e16c449580230cf21fec2049110925f19dc013823708de1b94043802d125e35549d292fb143228746a18d090682389c102832f216647442028fc70cf215c456d8ae11c4a36348528c6e925f19dc013823708de1b94043813302d2287468483411c4e3f74102832f065a42cc64d8e9323a23f1c33c91908cef05dc01692dd1142009c11b846f0dca021c7858e1517022de45438e27173e16c44958fc7004a101c33b91108a73270c5e7892f2ac508de29c81771386009c04384f3022e0f5411b838705960b5c65b879d0f5641142aa8743089e47926a9c58b141914e60bb89c309e614e43bc8e6313122ec43d589550de21ea45e78bff07e514e601382cb0a7200b4450854f810e54ac461854f21862de45bf812d024e389c68a85b10b5e1f0c00f86a113d24cfa29cc1770a720f2439b8d5289c7156c2718bce8e6f4b744e185252a4e22d439b92d712aa0de239bc52513861384820453982ee1cdc3bc85389aa7549c45a8525021632be6498c9512aa32ba29cc9c3217e13cc1de8e630a723dbc1ac92d68e6f05dc96e8027010e175e16590528ae71d5458f43a18f0a26344c4885d0ae609720bbc027010e00b41d081770dca11bc70a88a116ee2e045bc8f0b150e389c5cf862b1f5216c4934846512560094617914d228a25142eb8adb110621cc1a78d8c8d733cdc9d2417782ee1c440168aa3074113b64e7877b023e13c4148824304821bf45e787db0586155a1d0c17707420f243218027022e061c0c1873702ba3d4407d8eaa8743009c27683a102ee1ae4016846f0dca071476f94971e4a4b5450e8883111220546848e27173e30dc88a90b312562b848a646b9804e11bc37280870ef6047c27882950312081451f8d671c0e05ac6608e5b0d7242ca672c189295133165c0876f9cde4c0a1d0c1770ede045c1d0476f804e13b423786e5005a148c0bb80870ede331451f8ba3040624a40de88fd137a1eb4664c2c11345331623786e5010e359c6998a831c0e3b7c72d88c51186462c19791d101d2220c834476f877a148c4de8fce89db340c0bbc027005a0b2c0bb876f09da331259ace1916fe462a3b7c02d010e11bc818879d169a2d2caab8d2f1c0e2e7c2c4858b0b6224ac0119145185e220c44c87471bf51ae609291328c570bdc7c34177804e0b2c043802d02ee225c59a846f0a4e1ae445083c9029a3db431582f51aa51ae60138b3508de00b416580872376047c27886b91c2a46145c087431d52417235cc02d004e021c1658b35237613c40bb852708de225c1de8d270caa47dc66c835b177e1d0c832876f1ada1ec44b081230d7226a25dfc11f0522090c2f386168d1f1a3c7d54b3582ee00b44db88a11f7918ae2378087040a080c0de82d30f2628a45b99557169a2d2c35384370b1a381c5cf81cd0b62314c9108a330046498a0bbc02d004e))) (q (q (ReplayFast.packedGroup 6 0x10860bb8aa486471a940fe4177808a1f0c3e0896f22e21a848e088c4808b2d4c5a68e6f1c0e05a40b58e5b0b6202f400f8c28800300b40bb804508d60c8c26c84210fc233143bc8643135e3bfc807808727823b445688ad31a120d047138d331fba0cbc19688c30ff2385400047e1884213641918177008a0a4c8c74421884200b40bb804508d613646308323135e190c3bc84c912c61f84341898c98c31b7c3ce87c11b32533c7828b4b0a121414430889d173e24ac20187f51a49108626c832302ee0114235802d010a10845c088c3118a2184149816b19662874284850506820cbc5ee83ff0ff2349226cc177008a11ac0168c611c2a2e046ac854709b20c8c660802d02ee01146308e1516fe34545bc8b9f1702356423586df1a5f24ac2018d1d8dbe2284a538f052092401c70885030f2a333633981c698c313641918177008a11ac0168c611982331636f854715a22b4c56a8b9f1a6634544958929118623143e090070fea19cc44c879527a1318626c832302ee01140168c6113e633063218caf8f5a55124f9c08708d61b7c4f94c618992045c9a68a8119bd2d660d292fe954716bc49589290b12101c8734391810a0e442a344d9805a2a8c26c4ac185ae0df21c8cad115a60d046b38d33065a33041c888c289b305dc016804509b22d643728ac127812d6626c8085064605dc022846b005a23b43bc87ad135e14d430386c517ae324c4a988971346230c47e922716f123b636f94c10a8d13660bb802d008a23b43728ac116b21362560c08515a22b4c7138d671a6616bc660862d1185136626c88ed06461de40bb80450dca1324042846b023e0a540c48db911aa26bc4c649f39cce3474514849d0742384428a8fa1158218a454f83ff1e1523b6191802d09b21de44768ad31a66230c44b85352666181a476c177008a0c8c26c8779099227cc4768b59810a11ac26584d10a8a0e845ef49f3864613643bc86c50c0d23b608f88948c0f26bc9eb44d9810a05dc022846b005a1b7ca608559093a0e8428a8ac1153e0ffc201832f240241ea1d0c42d08620cb49008928864705dc022846b005a0c8c26c83a11c2a142c92e43a189b20e843038643064605dc0228117077e065480d80870dca44244eb44d982ee13640168323008a11ac392d32f1c291a3e4bc89770e4a33f226cc3a10c0e190c0a6811709b1181e1918177008a1b7c303879d1c11181e0168177008a0c8c34786df08d6181c70a8b8116ea2de45438d591c72389c5cf92190a7e3a4c2328c531252140c7248e79173623b403f8fa91be523b65368a6505c204ec1938dd721cd1a3e3ad89d71ab219e2303c02d02ee0e84822811526824d32191c3a102ee0114235802d0992135408b86070646190c3bd82950d1e20ce2858ccc8d1f0efc0c38183005222da191c6df0f3a0c8ca674607874205dc08b84d50992181c321877b052a0a4411f8bbf0fda1a3c755460782ee134c266804508d600b436f86071c2a2e045bc8b7f150e2e7c68a922118a624ac494896d0f721e543cc8d4121ce29a4196832700fe0b82303c17709aa0e8408b84c9005a0efc8228faf1c190e860bb8045005a02141d089f311da20cc57d84cd09a639e43038b358266226444e8169166a1fa21d0c177008a00b41d088ec93ef241c4914001902a00b444c952d186e00042c68ae10dcd23b6042846b231e275c5688ad30682359c6999041065d0e860428177005a011426484d5023e0e843bd8295031223b4674889491db021423586e5062e25aca8d88c4912b0a5482f81a503460544410cf9f22b90e8636f8323118a353c5bc896d173e41ea191c6df12d625bc83d8ee9200d04ae5ac8894808b04ac022802d02ee0e84191850b1142529c23481d886470c8c26483a1025600b40bb9527021655740d3956103b10c8e1d083230edf549c085955d034d0c8e1918b7f1a2a0e84022802d0f3a26aca93955d0f8222d464186c501fe0de435dd4fb10410c8e1d08045005a230c44b89ab2a7e549c085955d034e320c1bc8d7512aa23b433283f3134e1aec49c8322874304ac022802d02ee0e8470a850b1702356487f803487430e84095802d02ee1dbc388495799b2179a3b7d56100690e86095802d02ee00d47a88710834f320c45a8cae8257011404281770742069c5c0812b0262142c6bb41a78ede0112095c3a102560114042802d02ee230ca93810b2aba320c09981691aee359c284850515a62d342a3940f089e39240d393c127ba208464a41a79356225cab0879d034e2084a08939d13410e86042802d19d200b40228085025610845c088c3112e13241d08779138224de4c689890e3b23a44aa8c8318c11086737829302d50e86264812b008a02140bb829302d6359c5698b4d06520e843ce84cb09a23924a0843a18256557408595272a7e26ac022802d0f0a4e744c48939126e0e8421046e389421c740e343298a121b8a095c045010a00b40bb89f30256071426a816b15ea334c70c850508ba2dfc7248328825700b40bb8045010a27cc0958833a6fa04c42858e191aee2dfc57d901e825701146628957005a05dc02289f3010a23148c5812b110614140998f4902d220cc7244957805a05dc02289f315f63314194c02d118a462c4418f48825700b40bb88c51106462c4f980851aee150c57a812502562b447108341003a) (ReplayFast.packedGroup 6 0x1f860008785238e073c04a82871e960a4414a84790626090c0d287e10cca1acc55d844c9a43389c6b38d331cb6472a404c39d0a7e0bd4227834888431dec8e38095039e0a1c21041c782ee000408f81c70ef60a540c487fb01062024685c6e508da342c2a34809823e3e1a3fdc291047e301440441c7805a05dc2c181c70ff61b7c5df85471ed241242308e491bae38344618f0516fe34548038d1d8f3245c25dfc6df15a22b4c56a8b9f1a66345446188c52aa6401c3e0888912d21d1c3a98393a7a224820e3c177010603fc5df85070a060e4c6b58d6d0f2a1e643a98ef9038d0e4e281850701fe020c016812d024e0e4c2568d1d1dfe334a68ec0ff0106117c5528c2911863c8c5bc801f1d0d2efe6bb812d024e03fc2a18af515a22b547108d091a2a006c3e187c103fa08143a3875308524c1a3e8ca390399160e01681770b061f44414c46d19891f4601681770002331432a844f09b208fc6028bbe8b0700041dd811f0966374c14e8f6089670eec6e34177800205dc2c183db2096347400081770b0613241ed8027005a12cc7f788a10c860b2c6038b4b173e1f44a94852712d6154c227892a8fa305dc00085830992045c1ed848d22f1160e0bb80010b061dfe3218fee8b0705dc2648001005a347426a84d107a2045c5f494151e8e0e0c6e28e05105253dc07f8abb0b0611b44618b8116f22dfc6ac8b9f1a2a1f422c1c9ab2a7e042c97f85830efe18664c48d210c3120a61e884c909aa3d1c6e28117282a2fa46ad93b51ec6474c048830f07e61fc441481db00c934760bb84c9000202723e8cd1d125506d608a8291047e34ec1208243052a471c7a581a51db21f440a483130cca1ac40eb409d822a0f440da817d013a34ec11f829105161e041c382e30372332a0dac3d11e8e37120bbc177036a00044b1c9bd016112ce4b1894b183e12cc0a8814f1726003c1728704836b05dc0da8d699362000405841b5805a06d40bb802705963ba404191ba8f1b1e346fd888312d6556a3bfc21712f60b6a130d0951d8906d60bb802705963ba4264800104c2270c01383cf23ae3d1c73e84871cc61dfc0da4261980e35a4041826104ca3b7a774c4c902ee3ba423f8f131f5d410628c82410cea0a44168805902113ebe3bd8001005a0f3c08f8291047e090460f85531cfa0b8caa5836b06f93c4e26481771dd2009c04180270dca000408f8527141f0f3c01385530a9a307c68482411696283c148447f804e00041e18963183e11fc08ec241023e0d64148828b023a1e040dc4ee982ee1324000848d15f326dc67a49638a460f0c2a94177899200b40bb896309aa1de457c8ee91e2633a470a8b811cde356451e904901d216ec96f4f13800238d46ad4ee9810611b43728c45135e2e8c7894e3582a20c3c1dd8faf061e073c0a8809500ca52ac411859695f3258c26a81770ef21324000802d1382327c731898d1312239c7cf8af9010633a46ad83bb1ba6457c43a94c895f31c2c3ed4963805a2be4041896308da1b9418b8ce9188a2b4c51f93bf0406127471a4c459ace34cc7038169188a230a672c24319c9258e0bb877b0992258c6504e0984860a424b1c9630df92be60bb877b005a132400091c7012a073c14384211c2a2e04737880901ce28f2404c2911e9611e4a584421839e22546e98ecf140609e410c43e189221c2c6d54177805a05dc21086df1c12132c26883e101063ba467494c1153e2be42a243e19c1200b40bb800107c2228440494a70a0e4b7a1f0cd5b07c20eec29a830f02a240c64258ed89f5f121476c8dd31095382621086df005a05dc7048083062e3ba467494c10a8a12745ef4fa1893a2ada18bc40108060c5a71ac42f17bd382621086df005a05dc7048e3511423854a538b79093a141c5cf8ab71ea3100c4954e359c1200b432a84c9000238d27a5c291052a090489e4e358f0a047c26c83bb0c2e3d2c7b192869c1300b421086df02ee19542648001023e136411f8241180a3b645df88a11c2a38247828b7f15f638d276cc479090a0fca704c4230a0e0fcc6ce81a31db1108621084d502ee00b465b88a11c12202496f4e09805a141ca534cc18a02529a210c02d099200042108cc10106382277fc20500363882660c78509223302767cdd302a205b2210c02d099a134c767808301fe108401681771dd3020c69880ff298215142178203147e359c69981690c5e230a698c0ff1b321f042178d309d9f13243fdc0010922136411f8243180a44fca2944d9823e1fea210cafb084105de0168001089e1364236845502ee4b7c1f0880999d238542dd8b8101d245aa1f0c5351ab60eec04a830f22be427c45a417782ee00b432a84d908da113c26480010f0a1f841f0811f0c2e0a4414a880901c2179a0bbc02d09b21b7c32a845508da0fdc22784c909aa133457d8aa502ee019c2dd80bb177e228470a8f0516fe38d63cc8e34977f00b429a954b22b22efa706c89b113e1fa26ebc88911ae533c4628d4f16f245c45cf86a3124113666eb808309b200b4704cce9196d375e26c83f7099200046eb84cb1b02108c4d5953f2aba4bfc55d83f312aa26248de89a29baf113c264878519831f8489f89638486047c14844d987ee00b426484d5099a136408f844f000236048d9842303460fcc12087fa8fc31e146d591c689b3020c22980ff0fca)) (q (ReplayFast.packedGroup 6 0x150c2a387c30a061d0c3f28261214225f49ce89a2836b00b4310817703b21b7c1e288a111862e045bf8d591a2a06d495b9149200e38442b941b5800202f46658785215206d464884e908f23a8c646827f22de1abc63d43c5805a076400080bd199605dc1e28e892136045418781cf198a113c66d8dab20420d220ecc0bd005a0764310c0bd000218843bf482180820e72310c02d0c4205dc414882091ef10c45ef452f822e0f140a6809d02fa383c69d8dd90a5e45a2428c8db08c224aa044c45520fd00f601e80190111208605e802d0c42000408b8e8919960f440be8dc5028a434a310c0bd00021dfc0168621017a05dc01a876181fe228470a8f0517022dfc3cc8d591a2a3da42a387c30fca45c2373c8511c651a063ad80ff117645ec2d888890b16163481a88f68cab190c52982eb0122426a310c0bd000214d41e2814d018b0a749938dfc817b02f400080c512c5071e461889716a902f60e38177005a195405e84a50ae32e0470a44a59cde35643409148817b00b432a8177094a020c05e44a5818a12943bc89af0a6a181c5eb8c93116a200c3b644a5805a19540e38177094a020c3728ed108da342c44488830a8e334c0c58ad115a603a469044a5894a03140168655038e05dc00083bb1c6a2e4c2b88f2302d6334c57a8b61112e226444e8a1b08aa11844448ad90fd2305c724864b03562894253835b04e609b40078761002206722b8c001018a38d425285350f5a19540e3817700f215c45bb8b81182e39bc6ac81670a8e048c094846105a2486c1118a2b04e609b43b0819c8ae3019c5c98001077600b40e388c30cee225c2dd893d0c9606ac05d841705d20b8c66c800f17de00e42be87f0894b00b432a81c702ee03a4077857110422ddc5c08b7919e239bc6ac8e271cd605a42a185472306389422a8ac715b6145425484a50fc22f24373858b0c4230dc4418872904303bc01688c50cee222457091831cd6163452e8a1c8ae3071c07780e9018a14d4016865502ee019c03685bb02be38944f48ac715b619dc5bb8b8116ea2de46788d591c72389c2a18547089e115428a849b095209343628bd70e2a1f844108883222619742b889158b12169a410c02d179242f46dd8c368fc3222492a46558caa071c06281770dda1de45ab870b0c0d1bb601687e115a63da42a185470dda141c22f87e5154a1a0470c8b7f203d1a0693e91831de119563408cb6818b00b40e380c50caa009c04182cb237635a232ac00120fa03160e3802d0caa031467486df00da01e442e40c58caa071c0bb80c5010603fc09a8ef91d5e35dc6b68d6b08a64632062c655005a33a432a80c5005a071c0368079026a208442ec8a11c2a3c145c08b7f0f3239bc68a8a3d0f8603a46124821aaba2aeca9f92ff005a22844d5800109221b145ff895b07e6139c4aa82611946085a32ac1c702ee208436f8655010611b4685854719a6099c68d465590421b7c01680c510ba19540b58f23143a359c7138b4d288e16ba32ac0c51042071c016885d00020eec36f80e701de50549da83f3061a245c10b8655188a3aac5a6855f1c223954948485d8a6a00041dd802d00ce21745c9830f02a2457c42588b51db2427a42ec067077650549da8c4d07e60b9c186891504ad20860628cb68fef13e4a4440c5805a071c0bb875b018a1a043fb8cbd1ed2151c376850708be020c07f8a471cf235b46ea92508fef2b4c3f0cd671a6649f43f0816902d6049c07794288fc301e44629427118622242dd904301d2059a062c75b0dbe301c4298d4f23762d245a98b4d1112220c0368079182e39bc6ac8d33197a151c46184610aa202b40b38273018a41a2340c1c7000213b61dd8535108e22d48af8b93077613b4325c3bb23a63d4c9d044ed977211fe66c81aa838f071c278847f0c96071c7d7864b038e13b2325c1c7004e0b2c04180010a4e047c2788a0e88ff071c278847e84f7243464441c7838e2d5c34041c7838e09ec0008e0f0a671eb423c81d10a6639748588685296109ee3408b57005a1a040e3817700021f8436f827b09f6324455d847903a222846748f0500ce1e4c325427b8dbe2efc7078f692092151c23c81d10a6611847248dd71c1a3c143c98e5d047e09ec86747e1800212440e38e0f0d7f0744299922d26c244fc6198b590d091a060e3802d02ee000434086bf01061f8405ec6e51da211b4685854719a6006c5688ad31c4e359c69990b31cb605a446187f7017a3eea35fc77b10ba20848fe8dab22a6042435f8417034a3e7c15b48ed8f5a535242ec77b090a333c76c84b726260a3408481cf1d9d20863bd882102120a1404a8f769043217460286bf029e105c0d2882090bb52c4a55828d28a2105c0d287a71ba63f8c1058e5c8d0300b40bb868101061f8423688ec8fc3071c000811f0776383c27b8dd90a5e11ec486829d089a07e48af83b101b60ae40ef800f06e64194146802906911a0601681c702ee00043088655198a113c210ce0f08420c3448b9064884314d408f8e0f061a074448b922d0cca3aac0d286811865071e01681c70842160e0418ce888431f840e3c583038e1e140bb80010842020c42e846d1a16334c0c480e70529217600084210f0a00b44e0898d1312239c42e873f1f3e1bf41bb45838b0637ec5abc08316ad37ee2c187e1805a071c3f080e71d61) (ReplayFast.packedGroup 6 0x108c44b889d190607e406d8123116e34ec00882e5189a11b45a0938316e61504376818d11ba07fc76e81c3172e241a376cecd1dde43a2297c0010136045c1e88d5b0122052c0be439386ca026c08b800107a200b404e8d4d07060d2c1c981430a1622846764393813600041e883651a9a3d1c08b8a81116e34ec0be4365805a02741b283931aa254821c9c09b072600041ed436581360e4c08b800107a200b404e8f1106ca142c2648d608727066c04e802d0a5e0e4a365c22720aa02b413846af87a2113c2368ccb1e3a002417281a12a1514be016819b0a5e0272028c1bf00e216340284671844e253a1edc1171e21066e04d802d0336228404e850b07b6503404e8143006a045c00083d1005a0e0c7a3834b28322a6468a81a70c861de44e0924b1d550f6e04d802d033602742858035022e00041e88d61013600b4450809d099213541b2837581fe4da21b2c6430ef60a440c3818301b23e9a0cdc09b022e00041e8819b0fee4ed41f98dd921da0b9445b836506e614c41d7436587a23d8c5dc419b813a026c01a819b06ca2dfa0cdc02d013623840cd809d006a230c462889d11121fa42748ad506cb345438881a78f3a03fc3e0419b80020d9204dc09d0336142c01681a70136020c23683a3052632ca04dc09d03360dd490681c501360a4a1bac02d013a066c1ba83da8cab26244a98bd686eb02740cd850b026200b40d3800109aa13342698375170239bc4fa8d5924fa30ac8e691a11c4239e40608a7707360e5444f830886eb00b470a819b833600b40d3809d05260dd4310c0830dca11b4855816b0b46334c6598a1d15ee2e9c18b8d090b5e24a473b881321d10dd60cd809d052600041dd802d034e188426484f909ce4cdc1f98b811bb2230c44b8c830762036c1b98c0506ea3132310c09d052600041dd802d127a0c3c04a813302ce38645bf88c3113a18644628861285a1fcc0954619890a3b820cdc02d034e02740cd83a381061b9423685a315ee2e045d390b30b5e230c462892b1252314c3538813110625ac4288969141a342c1d18ce68b4711b47378ea91ab205a410182a5277d066e01681a7013a1864099809b038a23ac2f08d7d1ace222444185090a0a2b4c310409b813a04cc01681a7013617844628b7717022dd45bc8e6f1ab238e45cf8e6b02d246842a1854700f214142308e21018603040cd87e7113221cc0478635128a43a42d18cfd1241066e04e802d034e23145c08d592342150c282854708c239245d98b7719e2188446b87e10e3625e204dc09d026600b40d380011112220c04d85090a0a18845678ad115a62e7c6b38d3302d2230c33b8079113a03e450687e91cf229c446d846105be2824910819a8c430274099802d034e46742a38afd141a118444e858b154a230c5c08b751cde4cdc71c81690c6a16ec2ec85da813700b44418889034e027409985431aee35f45668ad115a601b403c8ddf173e34cc71088c30cee02fc44e82b30f3e1e8404d8b1e87271e7436f83931e0a533c8ce8899113a222450643938dbe2b445698ad5173e34cc68a88c3118a401c9f687c11112220c3a989690725186600081a7005a027426484d5023e14bc3bd8295034615ce1dd893d070e0b9ca16452f8f3a1b7c6308f05299e115444c889d1112105657d87e8838f2c7473c818f082903265dc885f1b020fec13b826d045203241ab8a89154219c43348d92834f02740d3802d038e0f6e1498f371855071e04e81a70a1604c401681c70dda48342a18d77159a01b403c8d430d9638820e3c1a7005a160c26984cd034e00b4450809d0a1604c400081c702d228646b38d4315a60e742a284271b01071e000849109aa047c2648067038e1c2c3bd8295043e428c14881a11fe9071e26984cd09aa069c01683db1702071c46243db80f201b404e81a70a1604c40008e6f13ea35640b387651c42360421380c10729071e4b7802d013a071c6158d67169a4fb43e193490da6524a0e3c96f00f201b426a809d005a388406080bf171e1e5c3cd850b0262407ca138afb163e1b4c3e190bb16a6109c8ef41a78002071c3fb809d052614bc2b983db0c12069c085460981fe46222b9c001108e50b2297c09d038e0a4c09981671ace2b4c00087f707762e4c49e93b509920fcc2a18501135613821edc001108d071e016809d038e020c09981691c322dfc1ed88c489d31824259c5050a850f6e016809d038e020c09981691c322dfc4708d6715a6000444483650a8614143048f4886cb0eec9938f72838f000442383bb013a22d40e38095180a2e4c1ad8c8f035607620e3c09d0266000424888470776071c0ec82e326e60d24187815283b322d41dd8c83285a054c1ad80dd01b62fbc6ec87f128620fca0e3c001108e22d41dd809d03f202f40e284d5177235f466c92ca836b320c6fe8e9906ca3d920bbc08301fe414a05ec11f09ee12ca04ec177000202f41ed904b02ee009c00080bd07b61954165802d036a38545bf8d15180e02720dac02d000202f40bb83db0caa009c1658523029a071c5bf8d15180e14ba04ec4f1013905de00080bd0efe05dc01681b5105206d43108177000200b465b953f021655740ec43c592fa25ec30c838284c3557455d953f25fe26ac0858785273a268c4be826083b32aec97f88a1135603fc4618f0517022dfc3cc8d591a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x43ce851d038a23ac8c48d67169a4e5c3df89ab2a7e549caae87490eaa22d464193990d2a19946ba84e11d09147605780010e1a00b40ce84ed0f0a35344d595270d762622276c1330f3a00b400084ed0a5e147446093d316ea2dfc71c8d150c724fb41b287be8a3b04cc3ce802d000214745668ad315aa38e46b38d331a2a059c0b4918b27da1f043df801300d62f241b28c29018618ca28ec02d00021e74099855109da150ca07842b0a0a392476e8aa5166a462c03b806b0a3914be000802d0f3a04cc2a884cd09a639e429788c314262e045ba8e6f1c72059c0b48f310026030c07e45518a1211441948d991b362b343a387531bbe4e640e482b48a5f00b426984cd09da04cc3ce800115f62a9459a807700d6231428ed4cf18522e045ba8b7f1cde38e468a816727da1efc061844289db04cc3ce802d1112220c20e84ed0a3a283461b842b15fe2b345698ad51c72359c68a8f3102ce4fb42ed451d805a000401b8b7521123c1471c874706ca18e2276c02d083a220c44481330f3a00045e48edd15fe10ac5668ad315aa38e46b38d1502ce4fb43e087bf0bb6110e1b2863288570ca42a1940f2335107644188890f3a25bc26684d30f7e2d4c5a68d591a660ca47248f4886cb1a643349398853b1eb44da87d6823b000431d877b23e102f626a93c115a6359c08e40af815e000431d870719c502be057842b015e009c165802d25ba02f40ce8c0716a62d34737811d9a66107205ec3bd004e2aac2788483023a2f3a057c0011f1e02f444b802d196e02bc14e808128120d92215c3c9035d0dee3868b3f09222cf485192ff056d02f60168001017a009c96e82cb077a06bc1bd8c0716a62d347378d331b0e107604088e1006e462c734816b230630da1bdc3bd0a46009c55584f1089e12345e780811a4d06be000809e817b00b465b80bd02460534057819d010206bc0b48d0f06c902be0578610817b32dc05e84d5015e03fc6038b531ab24f040cec0011b0d02be65b84d50eb600b4276819d159e2b4c56a8c1719e234cc68a80af006e462c7a48879180e4e5c5068a4f0f322c74337866d04e236244ac419d805a32dc26a875b197a151ca07842517be129c254837b16922d3449f8c1719e215446998273015e25d400d8f490cf628bc0ce437b980e1d6c0008879272e1e649cc866f0cda29644cd40bd996e00b400086111f1e02f41b9c0ff08d202040d7836515a22b4c6848d671a660814734816902d6462c4708f49003604a44f4436588d203fc9e08545099a134c5ef842f040628fc6848d3316960786460896f0f8506be04080ff035e2b4c56a8d671a2a05a40e3c62f0f8106be040846901fe4f042a284cd09a62f7c698842f0c5e372c101419b88d203fc04093c1040a09940b540bd817a474a082d271034207449e3409d89ee068c24491b28137052c0c24001813600041e7904b033600b40d788a1013a026c00081050286009c0e38aa708e614841b281e1137a3dfa1b2c001013641f20e3c19b005a06bc450809d013600040828143022e009c0e381bb03c31b943ce93970eb654a45a48b4d169622244418c17162234cc7038b9f011e18e431b93830b161e3494c87e9188e17644f480130d01071e1e78f8324da37220d7c0010136252c0cd8117079e06bc553851d08e611141bd8d3b02e645a20d7c0010136252c0cd8117079e149485389ef1d161c120cdc09b00020f3c825819b013600040dd802d013a026c013808326fa38645bf8d67169a04c41658c07035e509a0cdc09b004e020c04e800103360a4c09981631ace2d340e389c9178d071e0d380268337026c0138083013a00041e783730266066c1b281c502c6286c50e8c171a12389c5cf884f083a2a9c211883903c21b9464d90b324d24e0c8869161188e071c136874f15be062c5cc914d08550786000809b08e614744a583cf004e0274423890d217207846ed441d813a0714099809b004e020c0b18a1b182e213c50e8b9f1c4e34240008525137a3e0c99286e52166113c9349115185e24aa1b9c0010136252c0138083013a0f3c01684c906ca07141b9813302c6287470c8b9f16fe107437289bd264a113c60f892b13de25ac668441d891a257a1b9c1c50992009c1658c0716a639bc7548163024a4ffc292855286cb026c00083cf2196066e04e809b004e020c2eb409b805a026c04e800107a2045c0cd81430a1622844618b8113ea3564a0c854306962f6a0cdc09b022e00041e88365282a00b40cd93b507e6376420e83730c861de475586170726356c22185410a0214bc45a82e70afa4dcc007452f8762036c64989568887066c1b9809b022e00041e8864320361b941b287790c2e3aac2af9415276a0fcc6ec802d15a2389c2d8806729ea22dc0a382e50afa0d24aa58439215d0e4e048814b29e90dce01680010136066c1b28117083a02741c983d10f3a1b7c3e08b4916a62d345a58c171d5235645888d331c0e2e7c29786ed1176150449589290a0214143fa837327064454373912d2a1a110c091813902fa019c81344438c6e18e44328c3a86e7045c1e89415276a0fcc6ec8ccb1db231342b983732ad110761e89415276a0fcc6ec844f08da332c626909f05ca095c40f88b710463a8474c835b08861072376c79d0dbe1f045a68e0716a635645338ea907a250549da83f31bb2) (ReplayFast.packedGroup 6 0xee41ad887f0bce1cd439e82d087db0e9403188310636166c1f883ed03a2198c35b915d05aa038412944ed822a042c29a84ed1d320ec402e887f17c6198c39a873b0b3620b44d4451181c6053c75044ed800216d42dc806310620c6c2cd83f108763dd432f86631d460a0c9b98381092f21fc2f3410b822a0004085863f01560f44a7a805d01ba003c172845b800243ac088410b822a172c2c3802d06c2042a225ce2f0761042e085830d08430eec00087b519b214d41d8833507010c3608a85cb0b0e1e74099914f034d042e0008b3f0216098631f94f08217112c2c381150b960f141dd8001167e042c62693b5282a0b9c17283f323a6164c186805d04c1042e08a85870b960f14225810b0776000459f8027013a00b44298535084242b48af8db105c6192a210c3bb0a6a457c49e8e0f08f21082225c1150b96161c04e80010f3a04cc3198b151c7239bc5a388eb02d2059ca408013052647d45028a17011a001404f43c5805a0d8645081350af90b6e2308546853b39dc4834261905a166a10bc09d08d600b45a98b4d1cde2a1c6ac8d3302d2059c2ac854711862314035918317924b7c3fc842d064d083683287810b1d066e0cd83bc836f0eec8e1419d914204d431c4115800216cc085c0010b6d03f623c8e0e815f13dc6e3409f802603f204ec55f013a027c3d5810b136e00041ea84f306c2155204fc0af013a00b4450809f004e0b2c8f4409f815e042c04e800102020f5404f407580ea01a485e410b833a02bc04e8115026a1eac085953f004e0b2c0008bb10d2a1bd46c3808102d2286450e8d671bbe34245a6910b036e1e746de9267041906de48589b725fe4b2429c84971345067608a8785013a13d44db80012869045608a802d013a009c05786b903390456016809d004e0b2c05781d5013a149c01680af136e009c2788cf5023e41f423b80811c2a15245c081231dc5027604e8711015e00b4450821701fe4da408a821701fe00b4057809d11420984a9f955d036e38740ce955d2a4e26ac08b80010c7e1d0c22592610222185c289895105e62d3c2f34261805a13543b04115813a000404f809d022a085c07f80af00020f4423482612a7e55743c28d4d052a04440dc4261805a000428e88790f821f0c3cc87530cba35447cc4217806a02760578001013a085c297822f8a161e7407f81a720a636645a981ef14ce306210bc09d015e00b410b8f3711d5085e11782170f0a549c4d580010e1a00b46a689890d76361a117c0010c7626d45a14217805a02bc04e850b114204d43ce84ed042e48346bb856d002603042eb42178a16133426981df0eca366c569896f2109077e6c0842708523f0a04ec09d03bd07860408ce883bf0004016863b0e0e26d414e8fa5242e1de405e8d86813b077c10b809d015e09840f041df813a02bc1178261135654fcaae92ff1576144c332890b1346255416081df07e5098607f84d5180e144416d8b490a0e2ed40f9868c845f02bc000802d023e07844d5953f2a4e042caae8d4d04c24bfc55d85131cea26241f1870117fe0f141c385770b39078604e80ff005a02bc09a88a103c211a40408eaf08b605a20f0c09d01fe02bc09a81e1045e28f46be8d670a062b4c5a6854710f21f0c3e087e50ea61e6432e422f805a02bc16d806900ea04d44508001045e0304061856d0a0617645c08b7513ea356471c83990a8e18d431b87e50d42206c8f345d99a8a02ba2b6ca7b0a850b6e07f81351df23abc6b58d771ada10943cc850323c1078607f802d11420b6c51e8d671c322d345bf81e085b700b445080ff05b6134c26681350ada08bc00280c1018650641cc8507153e29d4184881b0afb3854240c4810c6915b607f8001005a01d4786845b9ada38644b7930085b72a646a18d1516ea0782117c0ff1c4203f40348a171ad634746b6409d88b602741178217935654fc085955d042e4bfc4bd8abb05b5027608f809d0ae641941f982411a51116e000870d005a15f411789ab2a7e549caae92ff1576144c332890b1346269c35d8951092232fa117c0011b0e13543ad802d015e04d445093fb0f321e5422d8a3d1afa3f5450d8507176a15b45e08c1708ba000c117827288b702bc09a802d11424fec3ca879909aa1d6c00080ef01d215b42a18d770a222b3c569806b273233c46998c290cda116a2b6c4d50eb6141c2818bb508ba291c724899b1766407c949856c8baf00042a18d77159a50bc6a188208afb047c2b98e0f1e9515ce23e86be8a23441c60343c981fe43e2057c00107920b3c28883c9015e1c422afc0010a5f18ec58b451187921dba270ce390c6502be01683c9015e067427088eb09aa359c70c8ad316fe10ac470803723162832270c9b500021c1c31d877b023e4fda267c3bf022e000431d911f066d0f26270852f07921cdc29780010c7e045c26788b50aea321a267c4e1136e149429785510eb602bc01381a7169233c41e480010a2215548938aa709d61c0448684ce8a2300041b044cf981226820f4cac916a6299c5a48c170792009c033806f00f606044f48123044a0acc15794030a2207a426782708aa30f24000863f1886435c19b452f815e138401382cb24820672270c00109c218fc08b83bf224114765a68d3316a63564000802d11c2462c7cc8f4889c3000427080af01fe512482944e1815e)) (q (ReplayFast.packedGroup 6 0x27470a8b7f1a2a2dd471c8b8113ea04d445080010d921b549488e210186030436b836107321e5440d89e481df00b4071809d01d203fc237853500362d4c5c08ba714521f0c4618037118a24ac3cc8795113219cc3fa88628037020404e846f01fe39bc7548a871ab239a40b4816b040a0cb4091812900360bd4710819b1d3103a6016809d004e11ac07780e91e0a1f046cc8899113a2d4c28890e281d303bc224809d004e11ac01686c90daa03a45a98b81174e230c01b88c50a5e1fe43fa8923041a2b441a08421064e2e5c21a804f2449083623585590a8e10c424e8515120e2c9456140e9813a1b5436486c501de1124016802708d614d40008e6f150e35642ac85470992127407488c321122dd45bc8b7f0e8638e45cf8d150dae0834091812f047a16445728ae71416523c3a38538847b1f8c40d8817064e0cb449183ff00ee25b4639420d805a37840b3807700d609ac71040e9804e00b404e8001113a18b40b4816700ce01dc035859115ca2bac0038a0b159202ec07487150a2a1364a298423092a3d2c2088549041903be04e802708d600b420e88c3294e2e045bc8d59173e151c24e80ef125224ac218810b88062f7a077c02d004e0274235841d294e230c5c08d590a8e12742648a8716ee305c3ca87990f2614d436a87b70aaa19740918129025e293c08589e909da08f4077802104dd107604e802708d600b444c889d0abe10745a98b81174e1f0c462892b0fea25a4095441d8abe18bc016889d11321e6404e802708d635642ac85470a221f0c3a1841c8a2300b404e8b4d169634cc5cf85111189157e317802d113a1e543cc809d004e11ac36a8b1d14163b745c8855517022e9c46287f50842248c1a0890715a210c42ac45558f2a1e6404e86d50cba2b243628793004e11ac29a8e6f1ab205a40b385590a8e019c03b806b099212744f4851501d2108c26c810b1e9609f42a4c2b90431112604e802708d600b422488c321123c145c08b750d921b545438e390c7218c436b812f0e3219744f480771e4600741974449813a009c235802d1132227422494cf0f8236645a98b4b1ab22e7c2a3851192561fd42404449805a227444c809d004e11ac29a86c90daa11240918129025e125c3df87430a222e04462852f23161fe429c948f14ca01dc077918702d514e66a6810b16b20a52297c02d113a22645e4812b10f22c7a288c743004e11ac5438d590ab2151c264849d09da0ffc5d58bdf0e92108c7a544ed864e0cbc21680770a2a29945624497805a227444c809d08d62d4c5a68b4b150e35646998b9f0ab2151c46284810ff210841978b9100ee001a240c49d013a04ac4b584d311ee248a224c09d0daa1b24016889d1132009c23583ed0f7e1d0c20e8b1517022e9c3198719163a282c5ea8edd1722030c0b38a1d06822314210c7f90fea248c4838435064d107604e802708d614d47378d5902d2059c2a3807700d64a4426484d920be0a54121815124a6419a1f6cb53169a085c7378b1102d2059c319807700d63f42071c02d01c610841e2cf37078a00b403a8527026a03fc45080011cd228f478683ed0f321e4c1e7809d0f864a443a184f12082429a03ac02d0ae201d41e28799013a11b409a802d114203fc0008e6f1d5227d46ac8e69147a41249df85471e1a140c20e8ae714ca1644060881b0731107651a8e79080242d21e2c02d11420c3684e809c80eb02742368135005a228407f8001061a1e541e2841d0f8601d44608b811cde35647348a3d0a8e030c1358f0d1c4101d601688651e6e04d451e8169018601d220ec02d11420fb65a68d3322850c360ce8e3b0f81038e04680e2822b2b9c506859110ce010c02781691bd60e62085c20d29aa0a52046c135005a2284013809d000233a470a8b8116ea39bc4fa8d591c7228f48248013011a0f1431c871f018650bc02083990a2e21c406690c10bb502360098043285e023406089ff073229cc6f840e38776000459f802700c6474c0a78151001e15dc1728039189a36c40d04063877638bc0d54061805a02740008587022a172c08580610c7e018c3ce830d14522d3458886310c66228409183bf03023d3c04980e306623a84298883106350c3604e802d004e11ac419830c8773142ca53430d800218fc25d406380c20274016810b022a172c2c3806301fe11bc18688a111862e045ba8b7916fe356471c8b9f1a2a18c449587990f2a0e940d7c3d5035d0e9607f8559278241243e1850308063332186c06101c30efc0d74063800218fc01680a9269a05fc45081230902230a030c061005a042c04e81150b96161c3ce8133061a18cc0138b151c7211ac7378d5916ea059c2a388c5083a0a4a030c02d013a161c08a85cb02160d841dc80ff08de020429a806107da47dc1de802d0b0e172c1b0853500c20fb4031852f19523ca43f78ef480c714d4030809d005a0e9403188310636166c22484470d6e402416a89a910a603844a885e687db0d6c24b40618cc61cd439e873b135220b403043b9813a042c0168115000214d4276851107da0ee402e80dd001e15dc75588b92199144600085390a223a641d8805d10fe003c8668ba88a73000403188310636166c21d86b71df513b60858535022a13b41f683b900ba14bc2cd87ef105a2f8c39a873b135114be33186bd0d6e32a443d89a88773) (ReplayFast.packedGroup 6 0xc3c45a8e2f036d002616880092359042604e846d0002006c31d877b0fb21b14605824301ca04240a8853505a10646684818903fd039612192070522062426484170a8e374c568951f1f21029600d877b000218ec08f80a5079e13c414882430482302c60f87d90586154a052c01b000218ec7f7811f00261dec0cd87d91816090c90380a5052213dc8158009001605549ac40a58002006c3bd863b023e066c3ec8c0b048606440528d2d02360d6c2ef80e48337006c3d641918776047c00d80130ef6000431d809d0fb2302c1219207052213dc70781e72056376491c401380022cfc00980c387a20cda009c001023a006c384877b0c761f643c9802d0266030c45080128187000408e813300361c243bd863b0fb21e4c0c88013805a230c6f08b8116ea39bc71c81670c6e18e400980c3008638820c8c001167e047400d87090ef618ec3ec8b3d112e07e43d487a5245e199402e8b70823b000400d87090239042e76e88c281d339cc31b40e3936250fa04fc24312a61d0204cc795163d01d659e82b680c30af410c401b813a01840738117023e01d400d879d0c1204cc8c488eb004e085c36486d51ace11ac3df8ad30e920ca47408546803700b404e806101ce045c03a8eb1172600ec04c80ff25da3c9404092d50866225c44c889d1bea2d84a96853500363d5c3fa8ba720f64b7204cc09d00ea009c235802d00c2045c5c9803b023e039c04c88c31e46529c5c08b7900ee39bc5438d59173e059c2a38129099613445328c291cf229bc21889e309d9026604e8075004e11ac0168061022e039c44c889d01321e643178167143a359c70c8b9f15a62dfc2ac8547041a231424087f5124502660168897013a009c03080750a6a2e4c0a880990fe6027c1b88f290632215204fce991bfa0c647a64099805a227444c809d00ea11ac04c86c90f8236645a9851115ad02660168edd113a226403a8061172600ec08b811f013a0004725948f07da04a424b407580c2045c03a802701ce1824030811701ce00b4758808c80eb01845c9803b022e047c073809d00ea1e743048133231223ac36486d51432359c6ef8ad3169a46843df874921422c7c5ae92df056a151c2828c8a80eb018408b8075011b2e4c0008099061e0eec0a8808d05d2520a046c3bb23a6374ca0083ae80c300b40308897011a009c165809f011a009c071879d0525038e046802d01c6009c1e281ae81c7023401382cb00c2225c016830d013f4da40468027013a11bc01682cb00c2225c0d78081213a230c6f087990f2a2e045bc8129025e3aa45cf8203040a24a421b8190811b018444b802d013a023404f846b11862e045bc8b7f1ab22e7c68a80e921ca038c07f909d12561e643ca83a481c7000431f9295000215dc005863f01c621dc30a40e9805a02740308897013e230c5c08d5908d60004046863f077e151c2648a8107063d3c1d68180813f0234000863f07a20982046c061112e00b404e808d08d6230ca538b8116f22dfc73789f51ab22e7c68a8547093a027c0748135256a33a451e807700d6066c3e1892b10ba25b411e409f813a1e74a40809e81d31274016809d00c2225c4618b79173e03a407f80810742042c495408d861a0e4c117808c87270c3403ac07501190c3603088b500022122149c02d00c2225c18641e9909222d2095c8b901c7000431f912b02210186149879d0002038c31f802d013a018401382cb07aa069c5a98b4d16963aa46998b9f072611bc84e803716e6533c49588a111321fd42a8812b1e923b7458981e9172e0a767ee829c8727018407183d5000218fc130c0ab030d0186149879d01c600b404e806101fe069c236860b1b322d345a584c90a1634cc5cf8261213a147401b907b299e22643fa812a84c3000431f839312790186149802d013a0984235883301c60004054863f00c20efc0c08147116e43cc6ab81110c2a1cbc5c2426181c6000405482608527038c0d7829301fe038c016809d083a1084450909d11861e643ca8b8116f22dfc6ac8b9f1a2a0e9483d442181c6000431f83bf029a14d40c08dfd06b63d3a20ec0010c7e02ac1e894f5028a37142bb82e508b61852149c00101c618fc030802d013a02a494a934d0aee355c7f7817f11421b1437b88c31172184c5bf884d1a31038e016809d01c61e7409984490d3e009c235841d0d921b5404f8b5317022e9c01b88c3118a385429787f923160a4c0b38a1d1ace0d045698421064e0cbc1948b9700824892224c0e30f3a1124016809d034e2d345888b5314ce39bc07f841d079e04cc304864711d639a40098e21018602fc31b82b3114214044a589ef0762307c66c88d28893038c3ce8027083a0234224441d805a04cc04e91890f820a4c5a98b4d1ab2027c5888d3305b6196c4708b010bb636a444e841c8893038c000879d004e0274364809f17022d4c36a802d1186231429780630fe607660ec81f8813f04cc04e8e6f1ab223ac0b4816705260b6c5758f8522e22d3401680012112027c44e80430b210b6e8d08afb05b603ba20ec02d013a43d47c240ef95f612cc724409f805a2c4469986330cee030c50a809e81c700b404e80e301de228409a8e151bc22e045bc808100ee01ac73789f51ab22e7c0138a3d256a11ac2ac85470a06066c782885d12561e643ca8cfd047b100c55b419b805a))) (q (q (ReplayFast.packedGroup 6 0x3bf20d4c001045e271400a83d318b20a4c0798a3d1ace2b4c3d68abb106e0b0c26484e707e60ba4211853d0a060cdc8ee8ed903a206a219bc001143a342450c8e391436305c079813501061b9488695550406392454f8a33061a19740e685cd0e9a16349028632861b2874713926885d3113c23681d123ba06a60d490d885872fa41c183870fe221f47dc42939a9a1df45f49317052908be1178c6284231eb476c82411dfa3974a36821127ad07860e993af03c22f5a117c001002a08bc16182930ec613542528af7178226e43d68135147a35f450d8d670a02140c60b8ad304ee09cc8a4854707f6088c5268e5d05a2073c6fb8155128602ec4ba85bb0dd61c9a149c22f05250b3e00085630ac2218a161c001045e03cc149c29307a602bc55d42b783a2383c4c5429384c23b6413a81d121623a8c8ea868484eb098470783f31316280c7c6426189ca09044c5823d81163972117c015010611b41178501137236cc4548eaf17e2132443e833c845f020c7f393be842f14d43d688b51799082e4a88bf083e337f474c83671ec9079e19c8f3b1db107861059206838b417c7a5829103b60254823419ba8fa059ca58921e832b37a419d412b8002194c65a411f84824c4c1454117800227043298fa482231df4148410b9f46233ca3640e18106334a061c7d30529029617180a4802b000400a92dd077650549da83f31bb202941c0838706b633646a680f3177202f45698d671dbe301462640bd8992455c2a3834908da3012052c2e705ca046c45a91d2802b005401680bd19b20d645dc8c1f0002009c555876301e61b940418523111a0eec5798ff904e90056000802d111a0eec00a881f017a33645dc87f1014a2fa205ec3bb07020b9419a811b03e20eba052c8c5170235648ab84c9103e0eec768825705ce0e041ad83ab180a0d2200ac3bb002a0e1c17182e50236474a00ac001005a22344628b811ab239bc5bb8cf1182e0eec26480a507ea06ac27b8cd901e61d8ca2d8bb9292e09cc4bb816b002a444c2578cee814b0004016888d118a2e046ac915709920eec6e991d322be046c0a7864b05ca383c1c08dd919b20d245dc8ed11809027664d8ddd1255023600086e50ac6314c6ee8e96805b46c400dc3bb2355000600080a48027078401340018002006c31d8013135e02f43bc811703ce420c755819512a63082009c09d021611ac016808d1142006c06185e90d2a004c0a1850b21ca2b345688ad31bbe350c5cf8d33023e4ad41ce88bd2aa60bec4448a0d25322e5c58e866d13ed004e00d80c30bd21a5400984d5013a042c235802d011a22844eb8ad115a634241a08d33117a554c44480e120f204440338fa91f122e543f487d103f5044600d80bd0002045c085863b013a00b40bf814502223712070c01b017a000408b810b0c76027401680e1252a0514088c5770255030e00984d5013a00b408580bd011a2284000801b0c76045c06181430a1643942b68acd15a22b4c6ef8d43173e34cc08f839d117a554c17d88890fd2283430b8a8f0222066c3d092990dba2c720cdc08d0286004c933911d06ad044608580bd0002006c31d809d005a1c2407087d9117203743d285e6818702f4000801b0c761eb43ec811101863aaa08fc013011a08a43cf932c81873714061410b817a0004055801b0c76045ca7840bd813a02f408f846b021502f600d80bd000218ec657419580361de46e1809c823f004c046802d09aa1c92085c01b017a1eb4000863b013a113c2368709167e088410f87d90d164342046c01b00020b3c000801b011a26bc43440fb9dba37e2070c001003618ec31e408d8026038407d84d5013a275c568834108d60234000801b0c76045c0ca811117ce22dc45a808d077e045c000801b0c7606040338f4f065a0d6c89140fb811a006c1ed40e181c20236000801b011a0b3c05ec01b002607144758a1b182e33c46b38ad31c322dfc05e89af0002106404e40bd813a00b400984d5109e0b6c65e88e1233a2ecc282894f0fc2042a046c01b000202344de84fe811b027407d846d00361eb429a80010c7602343bc89af0fae1b1460589530eda268c4c488d511fa13244928f390a8d023604e80fb08da00b400984d50a8e2b4c69988c3005a004c07d80bd011a225c08f802d013a004c07d846d09aa151c5698d331ace39a40918167230619da08fc00100c607e207dc01300361eb429a80010c7602743849217135e1f6426a87430bd21d9c0e98efb070a0b4c86c80e702360fbc1f880fb092a0b9204dcf4f013504765888a568183132c2688a9e8027047c009801b0ef6000431d87a90f4a2e82009c01b00020b3c04e802d002611ac06088a10772006c3bd80010c7604743ec8c0b0df6090c9038291082e2ea40dc4109802a067a061c5c102fd030604e801308d600b400d877b000218ec26780c10266030c362870918162f642d187151bc205a48458ba71132227450e907b1a12185c46a87f51cee3aec94c876c8183042408e40138026029600d8001059d004e08f8013014a027401680c100361dec0cd41e9a48e302a060c50b277e2b345698d431ace22840a180c10735030e00d877b000218ec3ec40c18002030405580c2818302940098a3d018247347348e2083cf000400d863b0aea3aaa0d7c1e903f1066e000801b0c763aac03194250aea) (ReplayFast.packedGroup 6 0x14462b1800089ff175400044ed8b9e000207ac0f50001137e2b5800081e303c400044d98aca0002267c757000112ce3ac8000884f222c0004421910a000220cc5fd00010fee2ff800087db180400043c58c0a000219cc76300010c36301800085ab31e40004279911a0002105c789000106a6000801501ce06a4a4583d304f227140d687ad1576082c9148a3d143628746b38c491a122e7c5699049050a020c372846d1df21064aaa820509964b7c1348e49171a0c34830892a850b0b44169931d03a246fa105c9c51162082c6d94279800200540d4948b01ce1d8c26a82790f5a04d49148a3d1afa286c2808c17207a0b4213cc00103520054a4580e713721eb4458853517e2269c47e828501061b94236827911260b549138a5485ab000429a84d50ec6516c139818d0446129c16a8bdf024610bc9758162850b0b0441b8bf484f3000426a876301061b942368541159e2b445698c171892389c6b38dd51936058c0978129295e3f2a11ec3d318b2353408384fd13123d9c34192e111f108463be8f9f1e0635340d2808b06724ce20d4c015035226e411e806701063d7410881cf242908f600a80e722ea2874684823d0a02141c2818f5d00760844372846d1df2080c552830d1fe50846918821117ae36aa11ec01501ce3d0c7ae8095039e0a1c55d823c83fb00042e381fc847b42c410c828504f208f219bd15b1db10afe29a915f1eb907f689d863483530054026c1191eba046c8b14015800202b40138083002a0afc26f81a9094a28fc5a687c30f821d143a88e2303120c4c0fe84290d4a304c02693f124f906a600080ad004e020c15f81a901e6137c3ac91770f8506a6000802709be4ee47fc8b531d5206a401342bf815a258a0d4d1510a9902b6000801503520cdc2528a5715a62d3405680f30eb2401c3e180ff038a075c131c263114204d451e8deb0739075e00087590a0e4a8c96f41c58a86151c13b85070a060fec6c040ad857e00540d48337094a2b4c5a68ba3078a075c26483ed089e02b43e186c501fe07146d5833b22a608fc69440ad80020f141f6853b07ee113c15f801503520cdc2528ad3169a2e8c0eb84c9147e1d0c3a28751038a020c07f84530f822adc24f89ab015a28646a18323826a5062056c00101fe20bc0b58b1d015a0c8a1f6c2bf002a06a419b84a515a62d345d183c503ae132451f85450a0e140c55b8401062612440e2874308410c4e04180ff04090afe000801503520cdc2528ad3169a2e8c1e281d7099222343ab87c30d8a03fc36386d3092236ac0e29153017608fc14588a1034a23043c38b7717021c546248e6f24fa31e424541d789921b7c80387431a5e113c236905f1e960a4414a81db1b560c4c8b786b10d66075c15f844c878b00540d48337094a2d34569842707da150c2a3844f084235341e24421935614043e187bf0d8a03fc3c98bff074a2ee4423895117150f160008015066e12945698547089e150c28184270e860714041845f0fca0f1444585fb084112960008d671a6633dc7a2888b29090fb6000888d07da20ea213c3710ae1031e68a80c702cd0cde00081a9084e1d6400a833718c6401c5a98e6f1ab241249274427884e318a24bc0ff040a080c24b8f970b5a073224bc20504063e5c35485a8884f0cdc0d48015084e141c281800109920f4c0f0900716a639bc7a28aa509a626b4224c8370585109e00a81a9084e07848b69006884f00040d48337002a07848038b531cde27d46ac8f4524fa15148248a79157a0c4423084dd093e109c0af8c2c884f06a400a81e12349106623680e0866f0cdc63143a599220cec7a540c780021f0c3df86c70da6169406385fe866f06a400a828386e22d4c80381e187a60c7a0d4c001002a06a40f0833701e61064283850307b6132426a84d1050639e47248083084e0e921edc0010a06141c079844909221c2c49787430c1e074c1ed8ca68893000428180f3089112060008083026a49a42c5865d0b9a18d2224c0010106038422f84488833000419b80f303c206a400a812d0992135426884cb08b60a0a1a2d2df1c921062141c001138212446798775194e37a4a558283068a0e1a22dc001010632cc224c7e5078a109e44584219c1a3c8a096c00101e604b220ec45308be1f9473c87e91516162c06686348833000445f8e0d1616158c3a6875f29ae16c220bc001143238e450d8c490fd2173ca5e86010c0618d4350933e825b00046be883b15ea150c093812d111601e456989e91c1a2dea19bc00103c206a400a83370a02141c2818117111a105c2698393074a39e220bc1a903c2005419b83ed8a06141c1edc001111a33dc5698547047236041e2c567074b00045af882e866f00040d481e1066e045c26684d3002a228409a8f2b170239bc4fa8d59073a00042a28f45084e2a9213dc4fb19222aec13d439384c23b6413a4371800235647378f4522910cf6000808308da1b947a193bf16ce2b440c4906a83c300040d480150ca60d9c19e85010f5a160c0f082d31cba42c406c824102aa3b644374367800203cc758433d802a06a470a8b811ab24efc19b84c90ff651b413a8d290673090476c43378352005470a8b811ab2160c29f844f04eb14cc15b8e0f04ea1fec55d946d034633e20d4c1a918c50ba600080f301c10a4e3be87dc845f1d0c65382730446)) (q (ReplayFast.packedGroup 6 0x2622072c46b010205a48458d65143a359c70c842708420d045698b7f17ba19042ac84a3141a0ffc8cd40d7813235343be89af0d3d027e4d7877d0a6a1eb43ed86c50e12302c23680e5013e324c06b88770b811a7e34f89888c2b109c2108c3683d31eb40f487da802702640098615067e271c340c5270f1518564e3877d18e240e2106c08108de3c940b58b61113628742138d0906822e5410240139a6e004c106447588421fa2106c127082e0832225c4f5067e271c1e585231d6d105e01382cb0102414c96e420d813213d44e493e8824f26c43404115804e02f4165918925b902f64e48fb4813303cc05e81150966105c23592e3041a112c5a987c30f7e1b2436a81270a8e412404c92de824f03cc5678ad3182e359c30a816b0bd6059c58e806b024e1c8c9ca420d841a26b408a8417017a12cc45886bf1ace2b4c5a6855908ea1efa35fc20d116203cc47581670a6a048c69c939288eb1e4c2809236841b105c05e820d08962e0433488c316fa11d2225c46b01e639bc6ac8615089511d623580f31136429450690051a1e112a106c0bd022a105c25980f308ea083401b889d17022dfc8448f231cde34543cc879500ee01ac0b387c3025248f223ac4270cd22d846a78b7700ee01ac36486d518920db4186420d896603cc106807700d611d45e48c37118610845bb8c490ba911d65708c29025214740b38a1b1ace31245a683fb0f861b542b7420d8d7e11ac25980f302d611d47918a1b143a359c3cc86230f2a3b746248b9f15a608341fd931f16391a16210830c8a1b20f466c8951270d105e07980bd022a12cc9718026822b02f4079850d0d0a11ac37a8eb118e235e40408135147a286c50c8a1d1ace305c6a18e391a120d0456986ed1f521bdc44b8d49256a1fcc08a853d0a06105c27685f10c6a1a8452285392409105e7d48b23141a28cc73c910b031a1b440fd9079039904560798a3d143238e409a84d1099639e47248a0d082e13b42f886350d42045237bc0f3017a26bc28686850dea3ac46388a3d143635e4040846b143a0d0468486ed1892305c09a87ad107a20d496a90791f12217c4a88bf1133e3b9c2808abb0d1624646e683f513121a542658ffb0e86174c7e383fa8deb02f4342850d01e6142c9118c2a8d0b02f428686eb0d091bb60c786dd04091bae013808108de03cc450816b25aa286c50e8e1905f20bdc17d8c171a120d045bf88bf084e10845ca8a0d186e08140fd8a350dba1b440e68b1f04521b9e29c826e8a1b26bc2868c7127c11b8627685ee8a1b1adc4d780bd0d7e1eb429a850d0e12181c3b48ca703a63bec16090d922621b5e1f784948a1b11ac079808125aa3c948f58cb316c2205444c84d1099610b428646bf91d6359c70c8ad316fe1af62ac83ab234219a446185051dba39e235bc9af0d4b13cc9f4468598e238b441e467b9a722da2286c4271a4902f605e8c66893f4b7c8a443c38a1a0d9e24f8322817b0d9c05e43a793d21a9205ec3c3017a0e9c259879d1ade23aa1e1c3c320950e9e1b383a6889741241d585450a0639e21d5c46109a2151a1d3c3a70cf602f629a844b112e092c052c0a507761ed44618cd917020ebc1bf8d59029e02f2125c3bb1bb20c3c5f783ab0d1a1a2c3f8837f10ea380417283f3001e092c9c4444b8776112c6ec868b0d091a361dd868c874f19ec07983a7185648346b38e1909a2132c5698b7f23421ac672486a5918623142138e0c874f19ec07988eb1ace38645698b7f135e0e9c69186a4874f0eec2808c8315224efc27c82e3074e1862352c3bb089637645f7932b0d3f25443da468d9bb20eac970868b89f23a121d3c3bb074d1a165f78685109238da342cdd907760fcc9da83bb07e637941ac80d106fe0b9409046838fbe1da4605468189e62ccc1e18525264a307c1ac895525c222d47e6932a8cf727241e04001a872000233bcab30001119e2338000847308e4000447588ea0002339c7c9000119bea2d800086230c44000466995720002245c48b0001194e41780008abb15740004651a18a00022a5c54b0001193e47a80008c973d1400046479ca600022e1c5c30001190e78480008c7f33cc000463d98ca00020bcc179000118ee37080008c5f4e3400046179616000230acf350001184ea8880008c232aa4000436d86da0002302d0870001174e2e980008c073f5c0004601a91600022ffd385000105d60ba8000817302e400045fd998e00020f2c1e5000117ee79580008bf33934000445988b200022fbd45f000117d659d800082c3058400045f3a8c600022f8d4bd000117bea3580008bdb388c00045eb908200022f4cff90001179e5b380008bcb2d6c00045dfa7b600022edce470001176644780008baf4d5400044b1896200022eacfe5000117467e580008b9f402c0004121824200022e6c6530001172e32780008b8f194400045c18bca00022dbc787000116d63c780008b6734f400045ad9cb200022cdcbf70001164e6d680008b1f38ac00045839b4200022bec5ed000115de2fc800081e703cc00045758bea00022b8c5fb000115ae2f880008acf17dc00045658ebe00022b1c75d000115862b080008abf1d4400045558bde00022a8c5eb000115362f980008a93173400045398e9a0002299c74b000114be3a2800081db03b4000451d8ba20002075c0eb0001) (q (ReplayFast.packedGroup 6 0x31c44dc93e08c4b004c26a80f31d4a275a0fac0410c4a07d2068cd391162054c1ad80d100360e0417381d88c4b03cc2e7801283eb010400981f518cd167607981671afa286c6b38c1715a609cc1d58547094e11545ef41f589aa0ce4079846b13ae07d46698ad5176a01ac03b8d151afa366c355887902521e646114041808226ec2ce8c710b870f5c86a459d93760cfc3404041808226e463886ef08b231c44dc93e118da14362368eac88b31c248168ec2857b18943df40418026133c02081330f3a1efc5a98e6f1ab2319c4eb85590333176c2698df88083319c02085351a7222c40098199012e028c15e419988d6133c07f808125c61f0c6b680f116a62d2c091812f150e35645cf8e990a96275c62982f514de134c0cc42bd812e14d415e80970a6a0e641c383830b863d6c1b383590fd62d447518e99020a16721ccce0f03a23e0404c4367870e3d8c3f882ef05e2046c8ae40978a6a3d740a88097039e48aa0ccc2e10649028e05181990236084a15ed2ff034a1c0c04c82191c1e0af422c409983a2400c6c2404180260c446338135099e01046cd854527661e643ca8ad30daa359c35f4041826a133c28385030082359c2ed8baf1cf2134c46d89d7159e2b546788d1510f23982020cad3169a275c2f488790d562bec7904013873201040098099135a14341b3877d18e23b0c55a93e286cf004c1cc850d0a1604d43ce836721ca11ac5698d991b36359c36486d50a5e1afe2ed8b1c8a1b01044d683990026026428686f50a02141c281836708d61bdc35f92ff107a22a44a889a48def03fc0408ef9156e3aba37ac099008214341cc813500260d9c235855915a62b546b38d150bb61aac3058b1d0d921e646cc46bf9a9a1e0c0d286be8d57157c8f9450d8efa27146388f788733010404c8d391a9a26b428643678082319a0f4ced91d45029653c830a80d303fc040820480c703fc1014041802602640318367170227d46ac9049008215142a1846101490106009806900c60d9c5c08d5916fe34545bc8b9f16ea38e44fa8e6f0132140c09a88a10d3e182c51e8169151a452407580f10a7607a436486d50cba27a402080430732501c31a41e98d3e2af40f445c1a902042436a8b1f0a5e436a084c7c10f861e5c08444758812067a1b3ce1500c505ee4628427290902961b38ab680c701a40318ad315aa34cc37a40638132004c0348063014a05ec6a685c30b8105ee23a8b8116fe356468a869f157a2b1c355846b0a8e12740bd46ab8c1635342e18b3f0dee1b2436a86ab0cb91bde59e87c10f861e4c3a1807516c63b6223ac47515aa1bd668a81910d3f182c4c785148c1714bc84945158f821f0c3ca87990213157c58f40a580c601a4009809908da03fc08480a524123664297855f0f322c7c46284271792529a1d3c92b216a102455241e99ea21372084cb8116f22dfc6ac8b9f1a2a0e9a052c69f014a02042f58669118a230c0b5842101d639a483440a580d203fc009846d0d3e018c04c8e69014a28e45178ac903d2182c2a3879915a22b546848b9f1a2a1f0c2af86f5039a145485a820307ce042237ac4311251029604c80630a6a353400988c5084e108471487e9061e227405246bf970e0a3c14a819904863d745c2921c8d3f02646a6806300d2004c50e8d671c322e7c5698b4d16fe0e9c2e184750b8315142ac844f167e1a7a23ac5c108d619a401b8547118a07a423a45c19a9a170c59f85c10d5707a42a3844f0d3f08845ac80748b8714d43818b8501ca090c918893b023517061dd8b3f0a6a35344628427084238a43f48151039e457c40782d32456264c16143a788da03fc9df8a290a8e1f0c297855f03d2550432e41e9893a2afc564817b89ba0f9428a40e5a5fe4662045c7c318960c32031c13301ca07a407880eb011601a4009809900c605a41d38ad51a2a05eca3485db0b8505ee6a6817a874f039404c81e91a9a03c4075808b002615640bdd42f007638a2031c0e503d2039c04580131ace2b4c2ac806281cb07a4078806901ca2b5468a94810b824cd415583a702f517060728ad51a2a2b4c6998069011607a42e080e700c6176c46285c38ae205ea072c133002601a404581e90b821424073816900c611ac2ed806b0a8e37e42a5840307fe29e40c88b8116f22a1c5cf8e3f064d018e03180e48b83359c70c8b4d16fe1e743df8571118907a60f48eda874f170c2978b1c83d301a46b38b4d290238645bf91890f3a1b543df852f163e0646334815f9792230a072c849116a076206bc3b106b23b62045c069002611b407f860901d603c40458d9d277e1d0c297855f15a2179c7658190811703ac07f808b02be0aac2d18b530f81022e2828509011603fc236816925e22a943ce81a70c162d2c2018b9f1255027e35581fe811703fc2368a1d1ace34245698b4d277e128c2a38a2929021f0c28287970552157c58f81ff08022a92034c0990efa01a404587090c0d022e04c80690efa022c0738d4d0222090c60586068117027c752801308da0264034877d0a8e13244d781e880d3027c04c877d002626bc03487090fb643240d285e70b824832034c50b277e2b4c6b38d3318564df48e680eb00d20e9a030cf9f01160694030409f81321df400980d708d626bc04f813301ca1c243ed90c9034a179c0b38d6715a6151c2e0c4c9216e) (ReplayFast.packedGroup 6 0x151c0b880cb095e1ca4212443184f210c401384d5076e147c2cece6f1ab2123c215453b826617e2212c42506b910c613c8161076f004c6c342bd877637641d48e0f06f909d607880eb08da28746b38d0915a646849df85470a0a134c55292f10d7d01ae699817a808734440bd404184f2008e2678022804b1ccc605402381fe353a00cc02323de40d2009c01900860094009804104f223145bf8d15025e06ea00cc0430082004c00c846d04f223145c08b791cde35645cf80750a8e4efc26684d312da2a9421889228033010c2368041002609e44628b7717022de46248e6f1ab22e7c73480750a8e4efc26684d3154a10c449489230dba1b444b2801901d603c44f4836d00d500661e2830d02d600641b640759cd201d2097c0ff0bd101d62a58f948087004c09780250ac614cc03a8041004e09e409985c30bae05a40b380eb01e215aca1780430c661e8432e88c51a220b6a097c075057a01040138025002609e409985c30bae059c0b480eb01e250bc021803f0bd623145bb8b8116f231246788a671ab22e7c16d8bb315c617bc09788d711b215bc32e8549083104be495897912e214ec266894f0f3e0ad203ac025002601d4267833904e901d60208025002609e44628b77189201d407985f916c20f14094812f1cc909d659f87090f5a079a03ac025167e180c38481e90082004c13c8075089e36aca55945122a61e9c1db8a5101ce09d21c9cf5d056d079e0f482410a5a0e4c7b8928c80eb180c3848041004e009459f801300ea17ec5c08d590a8a151c28084c909aa01840f4824104c23dc472e40758c0601040138025002609e4450807501e613542a3859d159e04a40f340758e1201d2301c2bd0082004c13c8d4e857b0af40208025002604cc1a184e50b86059c0b480eb01e250bc01f80430bae180c29985630ad6469c3d086328c07009c2eb85eb0686139413c88c516ee2e046788a671ab20b6c5d98b310bde1ba432c88d912f225c4266894e8bdf2ecc2f582790cb61e8431c82b5113a14143f4894f178517ae44c84ed0c69175e13c8e3916ea23122e1c27916bd13962678790868709e469a42bd857a03cc0738025167e1b140f4824109ca0a2c0d083f11e963f6459e80f101d6004c1a18abb04c10d0e36486d50b6e1c54398865d13d200ec007835f0a5a30f215ec2bd0d8a0104012801304f223145bb8b75189238e41a185d7061a0fb4299870100e90d0e020801304f223145ba8e39057a1b1401285490686158c19c869900e90d0e28e85490082009c0098279118a2dd471c8b7718920af43628025078a1c0403a84d50bf2079e097860280eb2cfc0f485290f5a01d43da83431166079a15ec013099e010413c88c516ee2e045bf8c491cde345418682bd02cd0e6607580f101e60b845348a6f1c4a03e4025819f04010d8613c8198833b236c1704199899e353a012c041002609e44628b81150e0094013846f01020cbc16b819901ce03cc0ce83bd210107d61b683010b3506760cc80f101d601040098279118a2e045438025004e11bc040832f16f22e7c83c8fa90a9627a45378aeb033a119462982e0833b010436e86d106da16441b04199804a004c020816584f2009c0b0c08116c10096009804104f223145c08d59150e39bc0b0802504f223145c08d591cde04cca34819913ad058623580811cd24f049df816b065a025e2a584cd09a610b4552406b95c6191a012c013008217ac38487ad02c214d403580250e860ce49eb80970b86028c1cc406b8e12039c07980a3056e07d2012c46b0082004c13c88c516f22e7c5c08a871cde2ddc62483c5061a1474012806b033a27a483d8c5315c63f4a035c06b02c9009603b8025065d0676335851d13d20db4571869b0ade235c491416188d6004c02085eb04f223145bc8b9f16ea38e409a88a10bde058429985630ad61a641b0863712521a9c52241618bde03ac020801304f223145c08e6f026a05844fa88a1256a11ac2f58b79173e2dd471c8b7718921a5c83d8c53125223640ce865b0a920d8420c881716d615ba0cec8d9026a06742f886a31489067646c88a1026a2a6c61d8517033a1a8c67e46978082228409a8b751c722ddc00982790d2e1c0c32c85490dd218dc596872115ba191a381cb751c722ddc6788c490026010413c87010d32106446c84ed12f225c42668afb20d917be020801304f223145c08e6f026a0584450846b0bd62de45cf8b751c722ddc624917500d617bc000830d0a9214744f48ae30e0241ec6298fd28e0319ac34c45ef8082004c13c88c5170239bc8ba806b026a05844fa88a1256a11ac2f58b79173e2dd471c8d5916ee312429985630d3241ec2328c5312da14fc2818e7915be299428e85ee8d33469c34bc6970d3206722f5c279118a2dfc68a8b811cde133c6a786ab10f217ac36491f5163a176c0948fb28deb199c1b641e38cc6078a144c6f51c1e36140d2828923c51afe73c8d8d14ca28940df86be8df70fec4b783ec8def152c55246f580c24ebc3ec81d3295608640d1827d092a10e472e46bf83f64b4c10145c38e1222544c580a30f8e07d61699271023501060fa804118e2170a312c0591125170e4dd85c2808301040fa802700260b2c2f48b531cde009c07983d70c4a22c4633883d0102336448781628c4b03cc51e41f583ea010463386250d03)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e04737816702462d84042836506be032c05c87ad0a6a4574242819a83330d7c13c8009004e020c372819901ce005423788c5011a2e045bc8ea9150e2e7c196832f08ca48841cc419980120664013435f84f20d7c01388c5170235648d0837301d603c41d2908b048e4cd41d143a5a342002403685bb14ca0e8e722919c86e70d7c013800904f223145c08d59234239bc2f081250bdd0d7e13c800901060e8c1af84f10172422c4de813127d10d960cc800886bf002413c80f3292d0bc600486e5010634247138b9f040a18ec910819e824b00240b381252435066613c9496817309e400486df0331020697f92ac80ef0b443128e5c80eb14741fd40698e3a2632009c2f11169002600980091b21008660189bf1a9a020407f816920a635b46b38fdb0e862b4c2348c811a92352a004c3b7004203cc0048d4d01ce004c03485bd00ea01dc2b9842b01470e947a5827d1a5101de45080270a16028a03ac0130012008407980690b7a009c1db80f101d602e4099879d00ea01dc1af845108ba0dcc58a8b530c161efc2b5844286bf009c2a28d9b159a15ac297836509c1028e075802700ee1e7407980f10596114422e8373162a2e040518f30859715141658d9a80ef1e74829807702133c14a678427179101d64d58f1b108a009c5c5869680d30edc01080f300123534073801300d201d408481c7026a124a0e3c9ab0a4e2be423b8bcf140e49fa084c0ff274a359c70c8b4d16fe19a4084407580d20edc004802101e6004c383877d0d723282034c00900260edc01080f308fa03fc24192dd092601a45a981c706bd01a696e84691cde3aa46ac807500d243fc9e08abd0802127426e449388d2020496d8d65143a359c70c8d0906822b4c5bf806900c643fc3348bdd080210bc24e837a890703fc920447d8efa191a1b9c02714ce3564a50854314ca2adc51a84a122aa0ac21afcb5317021f0c2b888c085972b4c2b890848147153446040098012004c6c84009804203cc073801301460edc00482cb07c6038c1b985731c1e3d2c21581a5034609f41c192ff0b6e2aec1f982d106be48c40aa442b8516090c11f82411c0648ea1b9c0a3001200841db82cb01c6133c13c80eb002604c42158b5317022f049f687bf0f86462c8088b7d0f364e64506866d175e3a42071c4cf01fe346c07142cb899e009c70a82cb1c3500261db80a304f2008407980eb01ce004c38389b5001204d4450848311821bbc6508b8128da39bc96d82b71a5232ac12085b91c063a8a004c013136a0edc051802101e6009c70a8b811cde4e9429380090ddd038e7b484cf01fe19cc3e185450a8e2d4c28384d31cde194c73c40a3804203cc07580e700260edc071847d092614d41b9870d023e028c851822116560392249c13309ca10ac5a9447d804e26dc1de82cb24823f12071c3b7004203cc07580e700261c1c4da847d090614d43d680e30fb651b44858ca51a0a269c4ae8cb9197d120e13c81330a3e10ae7378d59085511f61de8f9c88570ca42ed8169085601dc72242af8652091c99a8e45085506e613c8d6282c30eec27889b70a4a475a08fc47d0912380c7078dd3023d038e38380a304c2380c2494009939e03cc278802701ce155c2418bcf0482513414587770f8a00240dc402180263644758801302c2008478d89ab09b6038c2b98535108a22d494589a50b3a526a071c021076e038c294801302661e748c481671432359c70c8ddf1c722b4c5a68b7f0c161efc33480370abe0d949cc85eb02521a7461b8a0d055e293421584a10475136e0098161076e038c2948603017314d478d89ab09b6191c4d289a125fe243447380b880430edc01080e28d333a3461546978676191a335c68b1309191e4d5924918b5167647392fe81c714a40b080131356009c165859d09ea46242938cf508ee2f3c4aa8a0701c504263e0879b021252122cec0270a5212cc2eb83b68a53004c0b0859d0b7a14a41db86031d62191a2dec70713561df422c87db219206942de8e828c8f1c1c4d587ad0a6a4c6c48584db134d180e47581331ace38645698b7f065219a401b85f9281e35f4282837a8bf31344265837a8b3b14a41db8021810211a48f5816b1966286c50e8e19189234241a08b7f0b3a19a42348bdd093a0dec217842d03f60c9401082e114d229bc56c8ae108421b822cec3ff0c810dee7248e790fd23b741bd45299d62004c681407780ee452a094c12908e3147431943f198b239f4238424b9ba60eec8e9824b10950dee21088c082cb091c96f4161802636440b0801304f205942678a510b9e0dec2eb85350e1a14a40b3816b0246019c07290a3034a0fc47014529899e09e450d8d671c3231245a68b7f061a1efc31185fa87e305ac2ce80671fb24bfa1bdc1650b9e09e4528816100260d8407f837a82cb05940b080130e0e0fc41db44939d46428c11085291f3e2cac8cc43f184f229442fc89b50a6a3284a36890b194a34148048875098a0fbc1f88cbf09263bf22fcc279091e147a2cec16702d6048c03382210912380c55d824105a1123e7378d590b3a123c19485ef899a134c73c45d781fe3e4a0b2c165076d170e13c8b608863009c26782cb202d05860098d9104f210c41db85c304f205822e1c027084b2314065c4d504f20ce45bb8b81182e31246788d590cde09cc1868977197a) (ReplayFast.packedGroup 6 0x4b5450e8d090682389c7ee820504060cbc9678aaf037e10141858f97144e29d2093c0bd08de00243728083024e05ac96a8a1d1ace34241a08e2715a63f748869115065e18bc66e8c9d1821049e027947f01c21a9205ec04f00120f1c05e8127033b171c75c4127824e013c19f846d022304bc5a98b4b1ab205440884127809e0cfc23680090dca020c259900716922d4c60b8e6f1d52058c03191150532091c0e092df04e502f602783c700121b940418127138a067405e877d08da06b4641813302c628745cf8db312a24cc44938982833b013c09389c5078e00243728083033a11b40d688b1190604cc0b18a19143a377c6848e27221a555488a8e770406326c0e081bf06da3b341068505248a3a6c5db420d9c720fac552902716da2c7c4fd817910da229a0cec04f024e27145e341278012020c02780e1021211b409981631ace2b4c09381518a0a13342a04127809e0384084846d0012020c0998163143a044600486e5010634245cf82031256070446d8d8d144a0bc2084d47f1f69038619c80090dca020c09981631436287460b8c491a12389c82a85e5221a326c7ef80cb9cf2392450685d9017313b4186404f8172013c07380f31a9a032c08480e102a21df40888127052a225411f82410342068c1f1838306d61fb4179838682a3042402780090dbe05444628d4f16f2159c71392ce824f032c00486e5021211ac042804f01e602e43be833d0bce0e840c4951d062e3e82070c04f0172038409380090212021406586df02a251a484582ab299d054600486df0212013c2b88577200e390c967412781e61df42f381a5219203cc6a6877d135e19543ed4109809e039c00480cb015a038405c81270dbe414c00480b9009e039c06580ad01c2049c36f80eb0b761e74084412781e604560ce800881c3032c027800901061b942d18af71702038485940cb809e039c004802701061b94065812708de04548c284a5144617b208ac04f01e602e408a80090efa17342ca4115804e049c23780cb00121b94041804f01e603c4075937d1aaa28745328d090682389c5158205065e16c42028f968197013c07980b91a9a039c1de80cb082e27243be8fc108823ada070c5771189013e02780e108d60024042918f16c205ac65984270842287470c849d06822dfc5ee832d065e1fa421683ff1c910386758815101c2002408a80151e46225c1dd82be836314d48af415181c2002408a80150172019c04181b111860eec7ae8897061e054430c91d2836300240418067002a2e045bf8e6f1a2a059c091820d0dbe1f043e187930e86457427d81a3090a0a1c1278ee5039e074c0078665006206c2106c21122ba13ec0d190731679038608a804f01720024106816b1e4628746b38897173e2b4c1d580e10a6a0954142c4b3203109563d689af23ba2fc44d38c9305821b0433240e180121b9423680e11e8624a426588f6841b00241dd8115002a180405c8067010601b403c820d0dbe12cc33b8297200e10845a98b4d1cde34cc0b388c30246225c83491d30176121427c82e30afe003ca5b87f1005e23c4150420d8012020c08a80b90f5a26bc2e6837720b21f72092c9af0f5a0b4c14281d3263a37dc4a98eb4822b00248c9811501720024092819d009e05ac6b38ad3234238645bf8b610842109c106804f001205ac6b38ad30756468450e8b9f1c4e286c60b8b61084e286479181150172204c40888150b5616bca2b816509b215d4366825504e64dac2a1829b053e276212ac4cb25be47148194125822a02e40048125033b1df42e689af201d0496004807900da045402781250db21b344758a1b1ace305c56983ab23423b340ce84cb25be47143738b1e833b150c1368505238905961d585471246132c7274125801201e402781651702230c5d38af7024a1084213811511d6286c6b38c1715a60eac8d0819d041b28342fc919c833b002403680791d9a204c40885a728ae24a42ba936b04de132c8e24165801239bc6ac933702ce46840b24125809e00242f088c509a2132c5c08e6f1ab204948d14115809e1884004404f8172002401386e5009e045496e41998012020c0b58a1d1c3234241a08e2716fe081431788bf11362e52027c009004e1b940278115841a049a027c0b9009e13d40048027010605ac50e8e27216615841a08d090dca045420b846f25aa1df473b820504060cbc5578189080a3a54968828f1dca1c5424d8254809f0024013808302d6287471390b30a221b942d7863b1c322dfc68481270dd64b547ee8aaf009e54b4185842114ea22fc003886d10d62882093c0b91a6d032e09380b9801209e41af8199118a2e045bc8a871c4e2e7c06580e701e202b4042846b065a0cbc05c8fa91f120be42a58a6f173237cc36689071246235c0ce40b9833202e406580e701e60d7c1b982b7001209e44628b79173e02b4235922117022a1c042832f065a03c40758e2716ea38e45bb8cf118921eb429a90b105a6173409187d9275e1d0c34a83990a220c0417084d31fd10c060048a6914e238942c683010bd61fa21ccc0090b561064027836c86e7002413c8199118a2de45cf835f0196039c056846b24422e045438085065e0cb475486e5011a21441cc419b848207a2065c00904f206644628b811ab239bc06583710c963da48249000819706640048279118a)) (q (ReplayFast.packedGroup 6 0x3cc05e81099a9a028205ec033032603cc07880eb0036142c098800906e2150c58a8acf159a2b4c6ef8d431ace49f462e8a6513d228d405e81a31ca230640e5808f02122294255914683471e7c3d0865d05aa072c36c8563282e186a05ec3e507d202f20c9c01b0a1604c400480831bc5059e00d80db006648320b1c50b147a359c569853d1432377c50d8c1702620024036807926d63b3429c8e510f42177a06dc04f13720f02019c01b0262013c00484c90066039c07580f101b61b7c19f81e1200e35b45a98d59074a03864d680a081b700cc07980f101d6039c264801b009e26e481780a1099a134c05e8c5d1d5a286450e84551bbe350c7138afb1cf22a2c0708a64817b006c28580f301e203ac098800900da0e942dd8a65159a2a345528a4b1bbe350c7aa843318320ab43cf823a81430f4c2244033803604c4027800900661b7c0b38d67169a07843e14033803604c4019802702ce359c5698a1d1c4e28646a18ddf009e26e426483d30142412406d80bd0efa20dc99d898905863b644a98107047a3014a2940bd803604c40b38d6715a628747138a191a86377c28584cd09a60b6c73c8aa514ee2a2c07080bd09da03345218ded114a0c2205ec1310012059c50d8c490df614442b080bd026200240b38a191c72377c50d8c491ca217c431985f72275036e019801b009e26e4098802702ce28646ef8d43143a389c05083d30992019c06d877d106e4cec4c482c31db2254c083823d28a5036e0048079003604c40b38d6715a6286471c8a1b18920b6c1d2851d0df615842d08129017b1e7c3d0865c8143013c00d80270a161324098800909aa13442658c5901b602841f9842325be030473c8e49146e29d454580e1017a000c26c8f55024f517418440e18036142c09880090b1a012c60c879f0f4219742b086d90b5102f6013850b02623b3405e40db809e009c26a84c900363164268850b02620024036807901420fcc21192df1d9a28dc05ece5127b20ab2050c3d312aa3ee479e837e809700140258f548067002400d8083009e0f4c019850d219500ce027801b07a60024098808302c628746848a191bbe286c60b86e5221a0384825846d0a16132c81382051cee080c88a9245044a09a40e0879f1dd5006e00d8033004e02842358009010a04cc6b2401b8992013c0198027014211ac0048085003634e462e8a1d06820cbc16b8ab08143013c00d8d3901e600cc0508e0f09ee37646da8d94814334e404ec0f3156238a4173956a803700cc0138009013a0214235816b143a359c1a08e27173e2b4c5a6832d00361b7c2e0948112522abc8d092b88037013c050801b0efa35344d684fd1312200c4e990b68143013c0198027013a0024042816b1ace2b4c458846b143a0d0419682f5065e389c4eb8cb3234234e426985011bf2036c74c8a7714da054c01d830b0fc6517426c82e0813b00cc01380bd026635f4019804f0036140445883c7013a02540508c051eba27c44f6835b1c1e0ccc1be4111859e16c2084c00900f201b432d85890252370205ec01b0066013c264809d012a38a204ec3c7013a320c29881a3090a2f4c30c805f2329006e0278033004e006c004808502d6359c56988b108d628741a0832d05ea0cbc7138a191bbe34e405e853d0a02142406d8e9902a600ec08484d905b251749128df88213013c019802700360024042816b1ace2b4c4588d3908d628741a0832d05ea28646ef8e27065e02f429e850101b63a640a9803b07620d2c28481331436305c068840504da09dc11482250aca27a48d4865d0d9a16ba068c5091bf23b34532851d13f502f60278d3905ea0b5c00480850066009c264838706fe18041ad812102a6004474c8501017a030464e8a750fc614449fe830a817b04cc004843305fa0ab415a8229044a1e844f4865d05aa1b64967401b8066013c00d88b1004e0f1c0d6884303b1006e0198027009e002426a83390266006c22a80bd00da01e4863936a817b009c22a84670672135400481631436287460b8cf11c4e213c82a805107d60ecc5d68e60803704cc01384d50036058c6b38ad30a82140404e401b8672009c26a800900da01e404e8501190615041fa801b159e2b343008c171b3e377c6af86570f42447460e409d91620f1c6d98cd91bfa016c06840518012158426c802709aa2a948e282470cde3edc0b14033809e02f407380f31a72014404e8d4d041a2ac41c185851f720d8c145841b00663df204ec04f067e11b4079811080a3013c05e8d3901e6039c02889c50efa2b2c6a684fd13122ac412e8f6a80a3014405e804f1a7202340798009010609d462e408d81e6013ca3f84f115623f0475b840f08721262028c0bd01e603c407580e700121b94041804f021211b4106808d147e28ec6848e071bbe2b4464d8151013a15042698051038204cc00482ad056a1c8c6e087a10476163452485a90ac22a8204ec46d009e02f407380f3041a02346848ad102a2002404186e5147e381c64d8a41174a14246a38051826600245528e790a9629dc1838050811b04cc004808308da023407980f101d61b941028203037e152c1088b0f15a22eec0a8812709a6236c0c9809d13c230dc29990df02f1084600486e50106389c5cf8c9b13a9083669c8d4d1e81049e10181c10d7d02f605e846f00121b94041812702d6) (ReplayFast.packedGroup 6 0x1f0c5a98e6f26fa012400a848302c1012600d833f004e03fc0048083002a03cc259819d089e01144e184f31f7a155c76f81311142140450d8a19143a305c6ef8d431c4e16c42d7804d20a201242d6419d804e006c25980f3067e03fc0048083002a01144e18fbd1dbe0f0450d8a1d189234241a081990c2e036e189842117290116079801b004e036c004401b801200544e7801b1f920f5c022804f8b9a3e92022c0f3008a005400d8d03004e002476f8e1916fe28741a08d09139e020c45088bf04f213cc019844f19e900ce21084270c563ea483c8b950c2a08140fd8a370d9e073200dc045002a273c013801b009e13c479383d7033a113c82b8dc903521df447d88e91d8a1bf401941a9a74a38645bf827917c9067600480450036013c00a8f2707ae009c9d28a1d06823424041832d05ea0674213827908424e745ca877d03f639d40de852108ee11320ced3a51c322dfc5f2404f804e0024022801b274a38645bf8a1d1436312460b8083002a03cc70a819d06721794027905508ae118c73c80cb14da0bec2c58236833b0f5c4e7812989e630d47d68eb6809f00249d28a1d1a12020caaa80f31c4e286471c8a1b1892305c098833920aa013c05e818d09ae09da05ec0090bca392406588a50901013e19c8ddf0382143c17b8fdd213207ec15686cf04b6311a026c26f03d60ab2022c0151ab900ce4cb8940805b0054631401b802a273c7de8015809a00b40198009017a0054235801b008a159c9c88af71cde2a1c6ac8169065a0e342ac4045817a00542358009005a00cc02686df0f8635b49d98b53071a33fa00dc0bd002a01142358009033a00b4026816b1966463c50e85030a0e04a200ac02d0066013400d804f001200540f080e720310676019804d001203cc14240bd805a00cc027802707ae0c7c0ce80bd09e211bc004804d00661b7c3e18df516a62ac45438e9e833b006c004801501ce013c016803307ae0c7c0138df5009b006c0048085002a039c01680330dbe013c0f0923e805b00cc0d480090dbe006c0278d39009a039c079802d010a11ac0228d4d15620b5c1978a85076a34549678567200d01162358009010a00cc36f84cf0bd24ecc5a980450742356472289d6809b00cc0d480090dbe0134042918f08d605ac80c8cb3143a133c259849d074204a61a08ab707fe0cba026c04f1a7200cc004819d0036002400a804f009a00cc00484cf203200cc26780090dbe17a45a48c170352135413b8273169a2c44678801b010601b403c821104721154094822d0cb223646c4864e8253002432b85890f3204a460e4211801200cc36f85e916a635642a381a98012009c041804f079600cc36f801b0352039c07580f101e615744fc908108962aac16b840f0bd212645a98b4d08462a1c703832b235216ba0d4c04f006600240d489c70b8e4f820d4c027001200cc06dc0830861023626c85aa8067006c02780db137206a407380f300661df46a685e709fa0a444c4880b047e2322019c0db006602342358009010a0844757423b832642c468b823a8423036c027801b035203cc04680e7137200cc26484cd0422064c085806104764f5c7f18d29047e09f46198219246a039455d840f11a20e1a11dc7cf1c122f5a108c13508d6002404286e525b628741a08e27173e0cbc551832c835306a406d808d001200cc0428b2722e908363e78654835306a406d808d001200cc0429175143a2e7c02789b908d6006c106877d09fa181c46a86c5125508360d48033011a11ac004808501b645d450e8341065e0ffc7c4832d1ace2b4c5cf8e270036013c05e81a30996140455182550db21b346a490e70fe605920d4c03301b60234004808508d645d450e8341065a0be47d48f89065e2e7c7138a1b1892013c4dc801b15f613342ec8aa30ba21b143a193d6834703cc6594193839e0e4a030c6ff0eee069405387db1b0a383c03041579f3e466206dc19302ae006c06d8033011a11ac00480850f5a14d48c78d6501ce048c15b82d28327013c4dc84c902ae006c06d804f1a7200cc00487ad116214d44d38a0303464f5ca368efd12260a041b34157809e26e40c9808d00121b94019846b0036013c3d688b10a6a269c47e815713ad068e3be84fd100621620c9c04f13721324046801b01b6013c69c803308d6002404287ad116214d44d38bf100ee08fc120819325aa05ac17a8a1d1d323d641a0811b065e046416b8be08327013c69c80091562201c42c41679a723d8a0abd22715a1036e0278033011a11ac0048085003603cc0b58a1d1ace34241a08e2715a60cbc19689db01b622c429a825481b70024042801b0dca4434101863b270649a431782e10866055a046c0330036013c004802713a20f5c1a3808d017a13c47e78e7d0a32103c1c3837f020e18341b540bd88de00243728085003603cc76f92d5143a0bdc17c8d090682389c8868203222a0cbc31785af05c21aa40ab408d809e0f5c00d89d1068e148c75b8aa709d610fc45894b88067006c02780090352036a00dc01b001200cc042937d1ace2b4c872801b00660024042937d143a0d047c48e271a122864098804f004e0f5c372846f0c7641e404685b10c5e39dc102832f0ac210141708a691c4a35046c6851d069a08d44fd40338036013c0048033017a0a0c19f40bd809e26e406d816701ce))) (q (q (ReplayFast.packedGroup 6 0x28646ef84bf0162142c028853d065a0cbc26482f707fe26244c28689125a267c3ce85ff039a3942078c00902ee021400d816b143238e400a8069097e0274058813100a21e742f880ef1ace2d346a18ddf09664d2487887ba81df00240bb8085003605ac6b38b4d15a628747138d091432377c50d8c17002a01a425f809d0162142c098805108d203fc18990510a7a3f7420080ef156e128472887971afe34fa077c0ff003612cc12d84cb0f761e5c77540b19a7222c45168cd4813b014400a806902ee12fc00d8009010a027407380f301621b1407f80ef06223ab2077c0151a72335441f8cd902ce06ac6ca83811c1e10ec22382f3121a5394015821c8163027407880510036133c0bb8009010a1f0c0588d6c813b00540348177097e014400d8245099e0024042816b091e359c5a98ad30f864fb49a483290da603bc32e4051802a01a40bb84bf00a203cc04e877d26a1027602880f3003605dc004808518ba28741a08a191a8604cc0348015013a1c2c0a9850b19aa22a40ef844f08a2117411681e181d60fac5528a89181a152a0efc01b001202146e6832d05ee0be42a58e4482a70144073801500d234e40a98c8308fe335204ec051003605dc004808518ba28746848a191bbe04cc23481e10a160272028c01500d205dc25f81e50e16014466a88a912a2077c22781eb125a239c864899e83bf014400a817703ca006c38581fd002a01a40bb84bf03be33542278951126a07ae59b85e31281014600a81e50e16006c0bb8009010a317450e8e271436312460b806903d6083c227845108ba335442f88a900a20844116c49b045a1ea43d290c9014e5142116c01500d205dc25f801b0fb651b448589110a6d084600d850b0012021462e8a1d1c4e28646a18ddf143631240998015154a08443a185630a66220458f8eb31831084600485e501963fec870405180a20022107c01b03d605dc0fec009010a3ab20f5c01503ca1c2c00d81770012021462e8a1d1c4e286c6248c1700d234e445881df089e114422e81531906335466c81ab06d21dcc028c33920aa01442f285ab0b16032a0a9c069116234e400a817719aa33646fe805b041e054a0efc069003605dc004808518ba28741a0813303bd079600d8177156a078600d817708d200240428c5d143a0d04099806903bf005469c8cd5065a336417a8b3903bd02766e684d3099a02720eccd3919aa076460d8cd90e16059c780837f06d2106c64241df803600240428dcd065e132497441d98912380c2738f00838f336497440b181622d4a0bbc06900590276a2581c1037e1bda034c00900d20274042813318ba38645bf81770f3a23142b88e5682ef002404e85cd00d203cc0788177002a1df463a41778012021400d82790bfa422c5c080b19ab20aba04ec06901e6006c00480b10f3a05dc0e3809d0a16228425282cb15a6298c7638c191ca20fdc21481cd89422ada04ec0f31a9a0eec04e41c7816209e469a84e482ef05dc00440b180d203cc00a89b50c86005403480f30162036a0d4c1c127f102c60048083026609e48454069801202c4042816b1ace2d340348049218646243058e111dba46da034c0b1001202140b58e1916fe385400a80690e1626d40588009010a05ac70c8b7f0bfa06a43ba8ca72192242c64c8c970d76380c16241a98012173400a8c74833325044ca85e280d3182400d80b1156a00541b289ab016206643be8d4d190232b445a8068833b3afc1f641998c06006a0b1c77d1a9a24da064d2d115b207ec534818b05c102c600d8015016203240b18699026230ac285920d07ee28646a1879d11420f0c0ef4163802a058c4d580c9092202c48c486c5177224d419041638b9e02c2064c609016300540cc80db001202c40cc819d185638645bf801500362ee45f28427143238e409888a1011e05e42858d430646254442f8d6715a628747138ddf1436312460b89b502c606a495e853d01920f9c11385de8353006c2858131073a002426484cb13121d0c0f2941d06ae1364544945d13bd058e0048c2b143238e409888a1011e05e46a18a1b1892006c285807903fa15940f2941d07d20f9c1e18162833b00544da8bb9108e25444598de703b1066600a80b1136a14ec321416193be28345448e7906ae070411282ac81630d9400a80b101b735343be89b5212a2622058c009010601240b58e1916fe359c5698b611e46108444e801b09461fa42fc84e8809b0eec75088ab1bf901262138b60808b269c485807728da3db2011cc370fd22c7c72486cf1fb9006e01380150036012401189c309e601147ed80b11f7a149c0e3905701ce036a022c01b096603cc01380450bae0f5c01184f3002a01241f8404580460124013801b01fe002496e87c3094a2d32011c049002a011401189cd1fb5008e13c80270046006a024c027003603fc0048083002a0cfc0268161033201249d28a1d1ace38647138b4d16fe16c42bb8567117e1eec9a487970c2501260cc80e7002a012402684f1077a14949da92d68333002400d833f002a01340b0802701fe020c0b58a1d1ace0d047138b4d0c5e16c431d8561033a066421085750f764d243cb8b1d059e29b417d83f88333002404191c881b70024041816b143a389c07f862f0682342406d8198833b270c7de416193860f02026c009004e020c00d84cf01fe) (ReplayFast.packedGroup 6 0x39c0b58d67169a1f0c0188743099e3d744d58d4d22be320445a4031805a03fc004808301e612cc80b402d80a20054022870b005a013c4e580611fc6064c0788009157624c46558157115a01742cc402d802a01143858051009e272c04b802d0062006c004808501e605ac6b38ad3013a486450c8d431436312460b8051009e005402281350e160ce433782730bca1eb40c48223017a113c2338c331bd208840e780b7014e02cc91a866500220b4438a85010c9e0c541158ded072a228c54d40bd81e6006c004808502d6286c60b833904e6088c624866f1ace2b4c90c8a1d0682014429e85010a06397416881cf02aa02ec9d180090bca04d402880cb06ba22943918d96813b01440278015008a1c2c4e5801b09aa025e6bc87ad19aa231c98d89511bce24c2022c031002a013c4e5801b005a0024042805108d2025c09a92db143a359c6848ad3008a14f428087ad013a3284a36890b1946269c43a8cbf1972341478f409d80a2005436286fd040606f47c84045805a006c018804f002a014404b813525b628741a08d0908d2272c264809d1e3e02f40228e4520f2152a05ec09700a200b4004801b0062013c00a813525b6287468484c9013a272c78f8ca128da1a543a184cd09a6389c50c8e39143631242f2804515f602f40658b450cb222943d18d96808b002409a92db143a0d040224097803600b4234800905d2013c00d802d08d2002404280f31dbe287468495551c4e0d0450c8e391436312460b8031002a014426884cb1806025c96f81a320f20cb493485d3071e39b458f86351b4e080c2cf863c812f03cc01680091dbe28741a08031008b02143154031802a013c4e58051008a1c2c018819300c203c47cf8dd322ba397408d824124ed00c600a80450e1601440278d39005a025c5e880311c06076427c8dd32416483c126403180a219141ac84e70061025e04b8009005a0214079816b1436305c00a80450e16014402789cb1a720ce413982230f5a22c44978535070a0b445f889a7039e07440a7873112120c6c2da8739014e12248be4097802a0114027802d0036132426a81d880634ed4090803106fd0116027809700a200544e587ad116214d40224097812e006c0168469001202142c1409789920054027809701ce441208ad2bb134d025e02880970992005402789cb005a0024042816b143a342404e87ad116214d4650900d134d03be2b185330cb90276028801b08d2005437e86f119ca2ff204bc4c9009e34e400a801b005a002404280f31dbe28741a08cd5038e1902027c02d00a20054027870b013a025c0778193022a03c42fe8b811cde045c004808522e903be00a870b00a2002404280f302d6286c70c8c1716fe17f43d6892f26361d0c11781d3157612243074097802a013c3858051005a025c0c980f1022a03bc08bc0e70ae62aec13083f281df002404285c2813b0054027870b00a200b404e819301e2374c077811b1ef6046408f40f189123e32077c0150e1601440ab816d034a0904954409d80120214028801501e605ac70c8b7f0bfa04aa04bc01500a2002400d84d50255013e00d802d001211a40278391009e00b40048051002a011c08b801b08d20024042805101e63b7c26884cb1436287470c8c491a120d047138b7f006618ac1a2404f805a014400a8009009e025c08b801b0ffa17f204bc0510012005408b8047803611a4004808504f217f48458b6117022a1c6ac832d21fe011c04b404f803600b42348009010a014400a80f31f563b7c4e08a1b143a359c60b8d090682389c5699555065a1904027853d0f5a10b42e6809d0fae1d0c1398277094e10145ef409d801249a402880150d8a1bf410193830e2a304a027c009003602140798edf143a0d043208469065a389c6848a1b1892014426884cb19ba1b3c73681fb031609a430b82e1193a29a45388cc305fe38943f484ff0d0900b600a8c630036002402880ad005a00541f08f5d0922013c4e080ef0c7d013e00d800900a202b40738279084900b600a8c630012014400a802d136a013a016c01b0012014405680e7005a020c0b58e1916fe00542fe809d07b604b2016c01b001201440568015005a12441f08f5d09aa2704077863f18c503be0288015196a1c2c3488ca70f8a37a40e9930d059900b600a8c6300a2006c00480ad01ce00b400a812b00360024041816b1ace2b4c7b484d300360024041816b1c322dfc22d85070d6100b600d800900a202b400a83bb01de3d74016812b0036002402880ad01ce020c0b58e1916fe09e44608897036103be00d84d5013b00540288847042d01a62b0946080a3006c00a800900d205dc04284bf00a2027405881310a1603bc9be80f3143228746b38d4d1bbe350c7138b4d03ca03c4228845d03c233544a8879d1312306472887431d6612ac11a87bb1b9e43ea078c00902ee021400a8069097e0274058937d1ace2b4c50e83411432350c6ef80ef0036142c09880510a7a0cb419782f707fe1e740f084a11ca103be00d801500d205dc25f809d0162142c0988051001202140b58a19143a359c6ef8d431c4e2d340778cd512a204cc228845d0f3a03c460c8e511a9a3acc4c487430f761b4c02584ab046a3ff2025ca9f07d628cc544804b039504ce04e8069002a33544a888a9001205dc042801b02d6359c5698a1d0682)) (q (ReplayFast.packedGroup 6 0x413218fc11303290c6e0a9867a82070864081816a862f302c3e5824305a10c560898d4d023613f414a880b070d0c4e1ad816a862305546bc81151a7202dc09880a702ba08b47cf80551d3a246a183c6d90aca54cc495430189960a1496f42fd865a0c9c03f8c9c8173108405c42f9831a238a17bc6ed221a238a179c46b294d0bc61428aa483d70f4c0f580b702923d72175c3d3153a06b40898d4d1b4605bc12380bd026a08fc81481d685d3062407b42d989b20fea166c113059702f46d1816e858b05140e98337295504f64958475216904de09e9115026e545426584d1211d028e08980a2807b00f42d742bf822605a412d4137826e446a15bc1430dca3b042c680e9056e298c5308b111c0e34240bc863b0dda278215bc2b324ce16b481385b1055f381c51f413d827a508212cc005203906060ff8259056105de0bb8181029608b208cc51d02310a8673c8a8b141a0d4c27688728533162436781c30d590a3e6148614850f068411c41479c6a08b40a340e98a3a447409c80e8850b025c8138a3f1c0e4e0c31d8c2881230eec0898da31c5204ac04880bc85071c2434842818b4a07d4196416d822a37f41d7816d088e20aa13fcdd9075d041e1dd8181020e3d7409a814b016d07860ab80ab016d046609c86368043055c01081e1023204aa13ac0ff1e2d018633f806084df02447ae4263822604c2130c169017a048c0b7941905ca0d2c658880884b7055c05580a284ab206421a8414849f13dc08b400980121aba01ec009007909360048e12848f0024a7b400d80120032118c009046108f60048f7e8473002478e422f801212ea116c0091fd500d60048034821b0024086422b8012221a10ec0092151085e0048c56842300241c5420f801253e20fec0090be907ae00483de83cb002483141e18012310a0efc0091e9d076600493a883af002472f41d1801242420e6c0091301071e00485be838b002499141b1801249ea0d5c0092549068e0049136832b00249a6418780124a120c2c0091121060e00483cc83030024222417f80123ec20bec0091fd90566004815882ef00247f0417380123fba049c0090125052e004814a829300240a4416f801237120b5c00919bd044e004811282d300241e8416780120efa048c009012102a600480a881570024055415f801234aa0abc0090c910556004864c82a700245f9414f801205ca0a6c00905d5051e0048e88828b00246654135801234ea099c00902fd04c60048182825b00241ea412b801222da090c0091871047e0048bc4823700241ec411780123a3a08ac0090299043e004827e8207002483b4101801236da07bc00919b503ce00480f681e300240a340eb80120512071c00902dd031e0048102817b00240be40b780120612059c009021d02b60048180814700240c3409d80122fe204dc00902260efc0be88b705ca0af4aa18348812f01f40388c28812b002478740858012044c1c340838012192437740818012476a03cc00902260df414582950ed62fb2024c009077e0122023c4f1008d01b611c8d4680c31c4c33185b480bb1b3c9634051875a0e02027c0090672039c7f5803b188d012600486490042040c04d8fea808f002408983d5068e3adc73e840f070d01160e181fe806300240738feb00761742017c009020100b60768c28804300243249120803700243248ff0802b2aec8dc8de6801300bc0048085004200b40288015008a04d40b48d671c322b4c5a68b7f1c2a26cc47780470092006c2b980310e861dc419d92a3227e074c55280f11c81006e016801b0012021409a81691ace2b4c0248b4d09664a8c96f92a08093006c228903a808f00bc0048045005a006c042813502d238645bf8e15002a00844d988ef1ace2d3456984cf1ed20c4495185450a0e2a92022c02d002a00242e38047009e008402880150ae6383c29a802f00ba012407380a30089012602e8009010a00b4028801502d6430c0248d67112e2f245a68e310e864a8a02ec009010a00b426786790bfa0d8413c8e6f16ee2dfc36386d316c239ac6248d15091603ac30582d4809f00b400485c7005e021400a80f3009e011e69c8cd6808b0144010801501ce179c08f8194805f006c017800900a202b407380150042124451e8d67169a01147ae8dab012a073c36286f9227e0a1c023833b0a250116016801b005e002402880ad01ce28f46b38b4d15a6286c60b85c70042005425981c509aa075c13193e2805f005401084910036002402880ad0a6a00bc73d8f5c805f0eec00a802d0012171c66b801b00a202b407384b3009e01142fe802e809f00b4259800902d601246b38e19169a2dfc951815e805f00b425983bb002a00242e38cd700a214d400d80ad01ce011446288c3084e00bc5e481231ffe4a8a022c00900f201b40168b7717022dfc6248e6f018d00be00d800900a202b400a8e050662121c0178120806300549ce8d4d1356014427e8c811cc6239c6a480808043005402e801b009e011401680090062153c010405d80360114071802c809f01140048083002a33a463140478bd200b2022c0510a6a00b407f801b002a00240228031008e26ac0588d4d1cce1f0c3e087430f26320476288b512a20452023c045003600b40048015099e49d40238d390b8e335a022c0510a6a00b407f80090106006c00a80ad0776) (ReplayFast.packedGroup 6 0x35640cf813d022607ac085819304764f5ca368d29047e09f40b5821883d717ec5bc8b9f1c4e2e04543846b0dca021c785863b0c5e21447d48f8905c2279c6f941e7800e17ec5c08d5913b5067e0ab89db0ddd04f63d68535022a0b4442d80258f5a055c3ef80250fb9018602987ad00c205543ef87dd029a19fc633813d0b6a09bc0f5413d8cfe20dc33187310e26051405b8db3108622a45e589190591029e372863b270621446e8406184f2014c3d68007003622ec5bb8b8116ea2de46788d591c72389c5cf8061014e04f423686e5013e14fc4289383125218ec04485010a0623f473c8e49134629944a1813b0a3a25dc31b86350d4203ba09ec11302e61eb40a2823b03cd027e13c88bb16f22e7c9108e271702356475486e50c76027a079c9dd142203ca04fc92909a641247228a3701f2067c04f813c814f001c029801b04f222ec5bc8b9f00c22e046ac89f516ee33c462484d5067225e44bb8943042e11b448e8145014e140455d82610c3200c417a858b1039029e3d680a6842f006c3d6853f0a02029e5f889a3104e552c1c440618f5a14d408a814705a211b4372892911fa269c4d188b3098a1cfc4b0405380c20a1c140835302aa0d7408f8113042e029c02990c924ae1f7ca3686f302ba056a1aec0070a1611ac26a833913b62b3c5668ad119e2350c71c8b9f0b1e48840a1856d073a023c0bc82fb163e264461b435382aa30fa194c6e509aa0ce4769854105e22b3c56880f501da33c46848977204e25244f042db876226844d3835920dd0a06003828708d6018413c88bb17022dd45bc89f51ab238e45cf92210502142c29f8143011e05e495a8afb0cb90a06003828705420182000c27911762de45cf92211c4e2e045438b77189200042f2830d09b20b1c3668280858f3a4c16342a184f222ec5c08d5913b611ac5bc8b9f24422dd471c8b771892275c19482db02a2134c7228e79142a29b41ae8353054219743cf85490232106426c80f2854309e445d8b811ab2275c269846b02a20ca45bc8b9f16ea38e45bb86cd0f4241ec62989290232259447f82a086bb25b407786cd20f50d4e13c88bb17022a1c5bb8c490002179418684d90a3a0b84614834d80e60cba143c28702aa3bcc6184287800e0a1c285806104f223045bb8b8116ea33c44fa8d591c72050c1cd808f02f20d320ecc34b03b10d368248f6905b633f45d980ef2a3225c2143c28702aa22ba178c46d0dca15045678ad1182e31246848b9f06420964163c2a3125100f63668589011e00f4a924287800e01840808009822600240dd82398226051410782870472052c172807901fa542a0ddc27911762e046ac815116f22e7c9108e2716ea38e45338ea916ee3124372938310a218ec494892b18a606ec1088541120625b40c084b0842339e45328139042106060e08903120206040ff859b0f3e35fc20c42a38ba223fc25841bb8a1237e45528a6501f204640cf82a903fd040613c800711762de47138b751c722e046ac8a671d522ddc6788c49182e135419c911312f225dc46d81010376150422a82a3044e0c844a4827101ea03b471e87a118bd0a8e46d83391c922ecc0ba80e7041e048c108c08f038b05e467e41bb8a0a14246fc8e49176605d407380f501da083c8e28a65024609c42c682a30c7105d6a9880b9129d040613c84d5067225e446d846d0dca15040a882590c76142417880ed02e901860ab806102024354003850b02ae17ec5c08d592a4243fc22c4101800e008426a89d715a634cc2fd868080c301240038c67057e013e13c952e800f04b400389bd16ca3eb461a4007825a013c00389bd09e630d496c84131b91013e35b8007937a009c00387ad0202013c0aa815704f222ec5c08b79150e389c5cf863b00da01844b1846f010e24a46299269193618ac7858907172229ac17040618a4e0ef40e281151d6e0b4c206843d058d013e29387ad137a009c2ca87df0cfe013c2da86650d6a1acc33a8d04809f1ccc39880771345001e4de8027000e0f5c0aa81d107ba310437280871162352401781430fe6084403090c90cce013a030c9bd004e1f7403087de809f009c02e8793133a3b0475b858b0992164c08e804e800f26f401382790376055c37288bb16f2389c5cf9383000e00bc7da8525077a11bc0438eb7193636fc2118d011be60c2c4f58b9a800f009c372827911762de471393830c762dd471c8b7718920ce4003814306a506ee13c802703761b9445d8b7716ea2de46248e391c4e18ec9c1834d005e050c19c835382f2023c25880ed13d231f416a861b0cb90d360dd89bd0a4a0ef475b84f1000f009c372827911762de45cf83bd0a4a156c227892911fa3adc2648e27270618ec5ba8e3917023aa45bb8cf1067225dc4a189a30f2604640038b910782021c7ee90ee83770d3413c81bb11762e045ba8ea9150e38e4024814306a6050c0bc802708de41e41a689bd0fbe1e4c86481190be218e433386870b0e17240338e771f5244921a9c12d137a30d413c88bb16f22e7c5c089f5004e11bc3628ce1181624a439888fd1976268c55384990a02103c9bb839a869b26f481c43478b124e021a2ca3701f2125a19ec12d1f910cde29c8549061904a609689c302510cce4e183bd06663dbc2778f9a8667270c27192d886571f04721862e8647134495f43218996)))) (q (q (q (ReplayFast.packedGroup 6 0x6c4d7827911762e0475480090f5a045429a82d3037a0b4406b81cf040e037c04fc16b0345009600d8009002626e44d78007004a037404f8145014e05240b78f5d034205343e987d5052a079425b81e8814f05143d68247016e060c3ea819a813f11b413c88bb16f22e7c7138b811ab205cc089809f011214fc28180a7017604d40e380bc81bb004c4dc8007004a006c4d7827900121eb426a81730faa3b440e3824700b208b455d84851b5501660a2824705a60b44027c0c70345009600989b9003626bc13c88bb16f22e7c7138b811d522ddc62480090f5a001c29a811505a2051c23686e5270624a40128113047e04d412640258a6a051c372846d0f5a045416981bd06720a8c10180e700ce093200dc01b0013004c4d789b904f2001c004850b009e22ec5c08b7516f227d46ac8e39173e0094235853f099a134c0a1808f1b1605e495a90e711e50096003801313720024285804f135e09e445d8b811ab24efc0a28b79173e2dd471c89f516ee33c40128113014602f43e987d50f9a050ca0c90fd011e05e40ec853f0112202422782e70442087c12b81a500b2203c7fa815b05220374707880d0e82250c4b987e119fa247c1a79298809f004c4dc80070012142c01289af02ae17ec5c08d59277e02a40514009802626e40038009004a008415089ae8057044c05e806702d60cbc196835b05ae0bd41be83af09ee320a004c0250042004c4dc89af0012001a012c013137226bc003804f000e004c4d789b904f2012445d8b811ab2276c08040138056004c3d6803d004a055448d82931af24f8c3ef86630d6a0c449f1817d188205746a488a9097a201c6348a96804b00ac00987ad000e0094092877d0c0e1b140e981cd17ad074e4618b79173e11b449581d31251082659088e283a723540e98abb09f626320e9c8fd134e268c4a894ca824b001c012802b00261eb401e88c316f22e7c06a8125027b082423587ad23ba079c09e814f042a181c3b48ca703a652ac16090d919761b5a10ac6c517ae24a44a9851a8413230c5c08d590a02156209ec13d05a50496003802b00261eb401e802501aa079c09281c781d605bc07190d2824b05143d691dd017a0b14092822d194e199455d81cf12a6121427c820881ab230c5bc8b9f170235647548b77189211b4372892b1252529c82483ab0a8e23f42808503134639241608b8d037a07fc0c7826904ca185c471403d82ae1a0c0304025800e004c3d6802b0a6a045416882d3004a06f40e3846d0dca035401e877d047e181c35a86650cce076c0438f0b11862e045bc8ea91c4e2e7c10085b10c5e41ec2028f971ce2238a0edc1350226093201ec02b0026071c29a87ad022a0b4401282d3037a001c01e84ad01ad071e3d68535022a0b4c8ee813d9bee074c84b40d788d61b946d2403d822a14d401e8145024900f63d68535022a0b4c16880d5007a0fbc17184f9022e094a06ac6630cc21da43898606807b05cc08a813d049609341f981db0459004e0158007007a004c0aa80d703ce03543be831481ab4354043850b08d631040a18d4900ba1fcc4038803056e03543cf84c90a7a2b446848341038d079e80787690eea43242ee41c78dca021c88a910b0dda3c6206bc3530027001c01e846b0772004a030c1572071012e003850b05e5004e01580130042012c029c77d1a9a044c14a81a50342432409587db042a02f2025c0070efa079a009c03d000e11ac015805300c2230ca538b8116f214042848a871ab22e7c1d585471bf229dc00980d706260592009c053000e00f4235802b00c2230c5c08d590a8e08c426494a70a1214141d58aa516f22e7c5ba8e39150e1404091812b01c605e4047804b163e004c33386d9075a4324959416588d6151c05e822d0076035c66c81c71d3222d43f982fd061620640b286d91251071e17a83190ffe0bf206bc3af1bfa0bd445a87f305f901860ab87091002071a029c007007a11ac02486e5010e3c2c46194a717022de42848ea91ab2389c88a93c10c5e3272009c3b100260df2025c2f507522b04193403d805600f40aa93e2807b00ac003805300c2142c4618b8113ea35649df8145007a1df40a1839b0696353408981d725c2035a01ec0070a16230c5c08d59277e2de47138b751c7227d45338b7718920eac8d085430996030473c8e4914022a2c0a1803d073605e4025865d055a1594112825f01720d5a030c0530056001c030877d0472079e4618b79173e2e046ac846d0dca151c49584c92615018602988c3170235645ba8e391d522ddc60b802b03ce01460a2805105c6121480a8619296e0c3c03041e7800e46841d5846d0dca4efc2a391150a0a37e496f825914ca3b3407681390be605e40478b1e823f15dc2ba85ad04e503660bc808f22760db431a40d7817a0a5406c89d304ba261a028c177027a320c0f0812b01c60b9408f805101ae0d220f0cc83017a07e411688b5061e40c484f419f844a04e428e89fd161a18d209ecc83026a053c0da835b116a1a341d7411f82560b946ec83a90d160df2085d49d1701014e00380530a16001c12d81e1294e113c236828280c308b4161405382ae05da015c0530f5a018408581550fbe1f7400d813d0f5a05543ee946d06a6047c089817d1f1603ac0b788a900562a5a09ec67f0b6a198c38981588217079c00385fb1702) (ReplayFast.packedGroup 6 0x9e426a833901ba230428085030a0e2ddc5c08b79182e33c46ac8e2712f225dc2a383fd128639e44d18077044609cc13880f501da07dc9c18a64818b05a429a8115018902de4599024811300240448c62811f31d43bb946d2192496a044c089016e035413c808e816f001c0048089016e142c06d80cda94a17ea047c0b70286022415f8007001200d4285845f08a603542fd80cd16ee2e045ba84cd15f631244fa8e391cf20e6c0bc808f15161974077811681ab002406d40cd9a2617ea044c0091b0e002405b80070a16037406a80350a16050c0668427084202241f483e7099614f45678acd182e04cc71c813d1b7502260668421084e050c01a850b020213440838b15161e2c4453389f507360e740b08303103239e46c68e4901122a2c5c1835711be03a43089210820f10842138143006a023c09381070b1618d42a88125152a389c2d385ab0db601f4038836c824b0e6c092839c820f283408341278286297c549839b073a04940b041018286142c29e8acf159a2b4460b8ddf1a8638e4684839b073a05e404781010b160c1431a85550a9a31aa080c421084e18540b08b23163e0f9453a86db04b20c22066c50b019a132c78340cd828600d4285951718922f945c08b7514ce27d46ac8e3907360e7429e8179011e13440808125059e049c1e283ed0aca506c066412781ea03b412f81a905590496181858b1cf218d454580cc820313b42f583510b1a0b540804107824e2e2446f4101883209ac1f640d5800e002401a80b70a1603740838427084203540a1845308be142c1138101182e04cc2c5813d0c6a2c545878a6713ea389c93382ad073a31bc3d0879f024904f62aa854d064104ce0a18c37141a2e245cb88df120a049c58a8b0f1622299c04486110b02499a093cc3702f2023c30282cf0db6159433e41018286297c5498aef161a0404156839d18de05e40478125837e07bc16a945c81ab050c01a845f0a161f945d98b8d0fd2253446f858b024a049c29c85650aaa36bc06a412788be114c73c8a8b154a050c2858127162a2c3c58889f51c4e18441cd80d5019a1e7c937412782f2023c31a8b1f0aa21b6c33e412595262c3420e839a820f02dc0a18007001200d4229845f0a16041c26592df118239e45bb8b8116ea2a2c62489f51c720e6c0bc808f163e159408bc561083213b40664107816e050c0038009006a114c22f850b17ca2ddc5c08b7516f2305c53389f51c72389c1ce8179011e041c06a865d044e31bc4f582ad037e07bc16a8126820f1b6c2b2818f270618ec9a9410194be2a4c156839b0a2e06fc1a793ee81bb4ec400340b7801202dc06540d588a6117c3f28aa50cba1e8493480e9012d032e4da8025013a11ec607868b0a560d644aa84c71d8a045c6528c950e660944a4d409d804a0eec04e813506922ee46ec8951126a19aa05bc3bb0012009405b8107013604d40a7835b022e13dc7078c8304fd02de0048d87000e00d413c84d5067223045bb8b8116ea305c6248cf11ab238e44bb85470a8613a42338505176637e40ba80f501da299409f858d0bd605e44a740a784e20a6c0fd40898f420a62036c00501da09dc75385d080970ce426a897902e2543c581402585ca0b9c171812b116a07e2009d2690d8a1bf49c185b10e2a0b52004c0090236012c0128013000e11ac04488c317022de47548a871c4e2e7c03680b70efa35340898607052a029c36293830312021c785907b0c5e0804034862b24d2101c51840b7800e004c036802511862de45cf804b0f5a02244d780d50279012e004811b0026012c03640a7935e079c3be8295034a432410687da8113002408d8013016e029c3d68007004a002403681eb01ba044c0c9920717ae08640c38103036251b2036c167001100960128061935e00f601e841f00c100960ab8009000e004c01287090152029c3d687df0fb226e414485fb170235645438b7719e2312413c8743015211ac26a91130a7e25dc4bc858f0a0212a446d81670112392473c8ae314da01b40b780110ade0b841e28419064e03b42768a9a80db04cc16981cf04590096003801308d6055c05b80a70dde26e413c85fb16ee2e045ba8c49150e27d46ac8e390036044c065853f004a048c1c6813300ce3402012c0b702ae029c37789b9000e004c00d81130bf62e046ac846b16ee312454389f516ea38e4065853f0a0602245bc8b9f19e209e43d6806d0d8a302c012892b12521c542f586a719f9032e00d907902ae1bbc4dc8279000e132426684d3020204cc03381df1f5218ac19780bb047e39141488c290e86007416e80ca8203001c091816f256a00447228ae115d22ca4614851d0c6a18dc35085910f461c5c3f186590ade106200dc7ad0a6a045400d82d1047e077a053c013000e002405390e502cd02de0038013001213544eb80a795a634cc2fd811a80db4ebc3ec86950e861a3c4bb89790c6e1c8467e40258d8a302c036892912561c5472488d719fa23fc3f4401b82ae1bbc3d6813305a60c5c7ae81dd275d004e0b48009800e004c4d789b90012006c01280a7016e07ac06e819302b21f4c3ea810281bb23b40d0816e816f004c4d789b904f2006c45d8b7719e2001c26a833912f2236c0538b811ab20094044846b0a7e140c73c8a6d0b1e2a1c00080f501da0b841a68a64814f004c4dc8007004a)) (q (ReplayFast.packedGroup 6 0x7644e88990039017693482cf1d7e1062025d555055e01a2019c2cf27fa2eaa00ec08708d24f046868acf15a22b4c60b8d09068234ccaaa832f118a19a430a87e9163e29c4114827304e203d40c686508027002400388a10195003693482cf033900264da8007112e2284004800d0a4a0ef49f4855b179e12e425a8946801b226419c827909aa4f045678ad3182e33c4699897912ee19a476e8baf17122c0c13882290ce1002600388a1136a0024292848d0479002626a8007113a0ce413c8d87001a432433380091af601c403e845f08a607cc766806d1a0e29946fc400989aa09e46bd84d5113a226419c827908a623145bb8b7919e2389c4bb926900122524809854909aa0ce460b8c4919e209c420c85110095003600389b5112e09e446284d5067209e45bb8b8119e235644bb8e171979002693480690672002416785ab0c3e18a4316841916122c1452d8a67177a07b48098976801349a4088400780120314004803500ba00244da80331f4a001c3be86070dfa090c4a9827b2611001e019805d0f5a00244da80070a6a045479f82d105a651b412081dd11263412003c009136a01740198083001a021c13c800711822de4713806924d22e046ac8a8716ee33c462484691e1641e47d4862b002632843a1946d022e00741b684190a2201dc57d8e450cba1fa46148351128a21ca03bc53f12ee250c6514013801a021c5bc8e2700d249a45ba8e3900ba002436286fd002618bc38a813b148a164a019c00d001226d402e800700ee00f404384690f5a03240448ca126361d0c34a80cd0066132c26880d9084e10847fd908d065a04ec0a08a7d150a350c1da839706ae2a244ef89dd0b16023206cc087117e2e047548a87065a41e4736811701ab09940fd40cd801201743d680892636242c06d89b50a025332019c08708d23cbc29e8ad11a120d0401940898012017465a86fd01121f3c4a98abb09f23b12064c009136a017401e87ad001a001c29a811502ce022406a82d1194232e4399825302ba031c05e405d80120174062c1550189023e4da808e818b046c66b405d801200d402e8009136a0314064877d1a9a1f6c93590c881930174006800708d209e406688c10a12142c5c08b7516f2059c0108ea91ab238e471380871e164f04034926905ae132457d80790cba06240bc82a503f5031600486fd0ed603146a6836e818b00340048707010e1bf438a800708d209e44608f0b17022de47548e2717fa01a49348e9480bb001c00684691982001c006807708d200244da808901aa32e449c80c50f261ea48648ca70cce49344a189511332316c04380c9101e209406c842708421854731898d16460fcc2648a750846037429e850b02ce1ef4091805d0b26166c58f8b0d045214e458d40dd959a2b4471c83410b260cb40a1813f06150366043879308d222fc5c08b75150e38e4196811901b21424285816718fe048c0958639002246a206cc087117e2de4713926908d22e04543832d14ce1e4c79784cb09a2036499690790c561b8c12f811681b31e4c0b392d118fe048c15a40c998b6021c333807708d21fc473187f3100a327c1f98693084606240d980d90022142c0a180dd01d242342108a9a818b0024003800d00ee03544998089136a03144d189a71286254478d87f10712021c3f9880702ce041c3a18ca712fe1a541c3837f01ce08b41a5803b022e108407784cb09a2032403481010a12230c96f8b77163e047e3cf82290a922c6a064c4d10996021c2348aef15ee305c6248ea9150e5554197832d01920bfc64e85d305b1040634a81170842021c0348101033e16ac2a884d90b5a0b545328c290f3e39e453786150e560bfc11b41018d2a161c2c5913b0d86166c3cf8229037a2c6c52f82b081df1a5465c846901de14f4284811f1bf20fd419183f314aa10f47138c770b0e040208fc509010e11a4506858b033e04045328aef15ee062c60b8ea9014d03be0438469159e2b440778c171a120d042c5832106460cbc064832c822f22fc58384b0820f00244da8007001a01dc04487da8203021c23480690b5615dc26c819f020229940c68df881df2b3c5688c171c4e047c2d540d9810e11a43338693031206cc00880dd084203bc29e810115ee2bb47548e3903f606fc15280d88203021c934810102720aac14f82a5027e27a40fd836d0cba3aa429c8b188203021c0808b0f02f244ec31a85510b5504060438d09068207ec19681bf01b254b4586945d182e15d405340ef810e2b345688e391a120d0471381fb065a49a40df81f501b254b4153910281bb021c2348f2f117e2e045ba8b791d522a1c71c8e2703f60cb493482a5055207d431b40d5801202244da80d50f524324473819881ab002404480dd136a2ffc062868b01a903764da8ca7121632944bd894081ab003400489b50fae320442b8156818b242440f89a6811326d437e94c50ed2254c7628b2f134501de13c84d5032d00360048c63001200d404487ad001226d40b480c501ba035408980ef08f6303c707852d04820b44006807702de268c172954c81df044c062816902e61eb44da8bb9015e2aec07780bd029205bc17283870692383c18e955110ea268a077c135029e3b5a06ecbb901b71eb44da89511bce2aec4d18ca5121a329c3458ec481ab00244da8007011203140b981570f5a) (ReplayFast.packedGroup 6 0x309a010cc63000f01040014005822600940b48cd9070e02bc4b381b68007000c0aa89b9000e225c08d8c408007001c45080050f5a000c29a811505a60b4400381670662027a002c0071142001200bc32d064e005c170401391323b7401040058006059c0028013135e014a009c003006a009c0b38005047211ac11880070bfa2e045bc8a87173e00ac095814f002200a43628c53002500a60d08035004e08846c284951c1e0bb403c40139132227456c8a690bfa2de45cf8b811ab22a1c235892908ca0074170853f04aa0c9a002c0070006227444c80350092009c002846b0012004c21386151646277c56c8a0d17222eb45c1801b159e2b345688c490682389c5cf80230d9a1b6458f859b0f3e08a429c8aad129a0fa41f389072631008e56c8b831d2624ac006802311c62fec2b085a70c3e0fea011c3e5080e54b4193401b875637e42a24013804e226401a88c528d22e045ba8b790a0214142848a871ab2389c5cf83ab1bf229dc5458edd06aa144400981230256004400d807327f9006e2828509154a00340684013804e00d40048167066205ac0b240098372276a002c167000600d400289af00a1001613c8003028a0094013800702ce227444c8035009208c444b833909aa001422784791db21214295835903c206dc091812b01c62fbc008837d09724cac3e687d5135223f448c86950d8208640c4806d00121b6400988d70b1e313c4914013986e166c6148b1f0b1a1e7c1148633023a09c2004c89d1132314449488d7173a2e9c61b8cf11ab2008c2a04005828a00940b3802706920c3c1168db1041d000e00388a1000600143d681150a6a0b4411f801b05a6001c44b811302ce098c05e8e9903b6015405a8447112600a470780c3134d001600187ad0a6a045416982d1000e225c0b383311bfa3a641ac844700be078c1294003800e000c00289bd114213c49f44005800a002401690ff0a0a128c9e08007114211b4001811302ce012400986e5010e2adc20084031b7100b6003889d11420014004846d15a22b4c6848e27173e34cc3348edd00922e5c37280871fba37ca002c0071142001400184c9012100160048007113a001430a8ed0800b002423680052405008e44c801d1746381c0108edd0a22163c2d385330ac61712010c505175e37e446d954912f100160128003022600241dd80210dca001c44e889908da34247138b9f270618ec4948c29017604e428e8135017a0af40118541000a2b3c11180bf046631246f781d7051a48840c48c0103fd008e00388970a020ec400e877d19262fb40eb401d98a6214407d40058a822b346ef82ad0566070c3cf8629059e169a001c009000e225c0018005137a22849f48525077a156c2068499087610fc7fb89a110fa0b6c27940058012000c003846f1142226444e801d0996134400285091bf24b7c5458edd06aa109c3348b7717022dd46248ea9150e008c19b802d0aca09a458f86d1008900b618683c50c4e3f1c26f806f01a1008e132800d00de40da002d46921fe109c30a8acf159a2b4460b8ddf1a120d04002401d913a2264450846f27822b3c5668ad115a6305c6ef8d09068234cc3348191118a3b740028df9031a0074191826d0a72159414d8b1f0da207fa00ec571001a01bc053400588de0014006801d1852089488e85f318a9007603d818b065a50dca96400d81ea00b2002c46f027e01bc0df86ed1cee160415a4003800e228400189bd178d000e0068061001211b4003889911421b9400e84cb09a2008c21380330a1237e418088c51516000c00280ed02722dd41aa80d08067042c4624023913a22644508bc91dba277c1428e791bf22a240768225027214740e08355019d007600486e5001a11b4003889d003a109c30a8edd0a8e2e245678ad1182e34247138b9f222a4e0c4958c2901da089418382f904d900767688008801b00242368007113a09e419c84d5001a055c00e88d70b1e31445e08bbb0da21b7452d8d59173e1504491850921d2241c0c68b9104e208a4505401d801a02ac26a833904f211b445083bb113a22645e48edd15b22b845d78a69003a37e42a08acf159a305c6248cf11bbe444c4bb8023064205d2011c0e701ea02b42b781230832188c922401d89aa0ce423683f511b606340d7897902562f0400882df0815003626a833904f211b43728c5111ae236c5e48edd1bf20ca417880ed012d002600689b50012001c450817f011e055c44b811302ce058c009c469010e09e44628b81150e356419791672781003600480071142023c44b83bb004a026c09a814f049e06d2004c009136a00f40098009000e22841998469113a22644da8897003a1d0c29c8033001a132449b400d88d2021c025889d113222840118c49001a18546868b1e801b11a4043804b00ba00345688af70a7a3aa454385050a12519c5788b1e806714e4043804b01ea03b41338ecb03f628fc5418e07065e49a4019405d810e0d04713832f24d2003407680328047021c2348a7f159e2bbc196832f0a7a49a40198509163e0014052401d88d2021c025889d1132007426584d100ba109c76e8baf1bf2253487f8acf15a2342408f802280bb007426884cb08d222646c78c4900ba1e7c1148549163610644a685111dba2eba02ec0870096227444c88a100ba2bdc7548a8700460cb430b92d101a9))) (q (q (ReplayFast.packedGroup 6 0x8fc6ff404d8006006c07f93c115a62b546998d15006e19a428a8615182900be00182750035007600184b301fe00bc3e18b4b173e2d347038b531d52007400d84690236013426a84cb09a226b40e8808701ae3bb4495862f086e543c17b404d800612cc07f8ec9005d01064d98d49008101164728ebd09860bbc1f94041a3722692017c003003a12cc00d8469000e03fc3e18b53169a3aa45438d591622381c01785470a8a132c26885071b2239e4043911514da18bcaaa820305c20c941c782fb1cda0e343cc8592805f000c25980ff0f862d4c6ac801d1366006c234854709aa02c200ec0030966006c23480ff0f8609d46ce8b4916a62d3473384cb09a231247548d33006e19a41bd842f00c607fc03d806f031e099405c8ad90fd22b6c4f4856f00e9006e00180ff000e006c69b83cf003a133c0208b7f1a2a1ee43c98527022613c42a98c1f08e609040174041803634dc00e902f04f22f94020401d803600744dd83c0803b000c020801b1a6e03fc0ea401b8006014c5a98ea90036001c02680450992007423680ff022601540338135040a08fc8b9405582260f4c16540538006006c0268007025e0baa00dc007009a0114264801b015605a41664051800611b400380ff0d3e28a4355860b03221e6432e8b8116f228e47548d59173e41242a28503074d006e00d8002809b000c02284c900820074236800701fe12cc26a87c302d22d245a98b4d169631247548d33173e38549f180e1135a06b441b815301ce08b40718abb222a00ec929804908460fcc48c89552676268c4c2868925fd012600184d10996135425992df1b1a30a45c1851d07f615842889128808b000c00e846d00820114003804905d635c409740498006007423680ff0091012e31c85f11aa50116001854715a62b546998d150d3e05ea020c003000e010402285cb000e05ca024c4b31ae501161dd8535022a02dc6d940418776001c019c535022a02dc3da401d803a318a017c2910b66057a00ec0070006361c00dc5cb02e5001e00180ff0036001c020846f003a0cfc2c2811b03a21e740d3808716822dcc8bd8b53169a0cac2c58ea91c0e00bc102806917221024961401d8066007429288a100890076001804101fe006c23780070066012c25987c316962e7c49588d50f3a2dcc47e8b531d5200745a68d33162226c4024807b009a225c4d389a112a61ecc32f820b217d0136001879d009613cc4d88119117630a430a90bf130a205c47f89530c621bd410540498006006c020846f0066001c02580490f3a2dcc47e80ff09661f0c5a98ea9003a2d346998b11169226c48858fdd040a39dc376818b06da3b340268897113a2684483894317222c6c505404d917618c42138421102e392a025c4f3136204b40898f2d1d6e3724220840f08221dc41be8bed05150126001801b010e0104237800701fe12cc02587c316a62d345a58ea91c0e2e7c88585af0c5e24a44958817041200ba020c003000e006c07f89ab00820cfc08d8cd71b2202c4234879d010e142c0a18049022635341c38cfb05ae1d0c0908b53169a3aa45338a871ab22c447038205265a0c9429e85f10c5e10042508ffa8093000c28580ff09661eec5a98ea914ce356409b853c808b0dd40014041800e00cc094403d800612cc70f4033807a000c019801b08d2001c07f879d034e0f245a98b4d0a0a14247548d59162234cc00e93c10cd200dc55b840103fe08140e182a500f601044608119051d010644c8bc91c9611c4614403d8006006c73381a68067000c00d846901fe12cc6ce82750f86141428484d1169a34cc334803706f500be001846f01fe0a72003c003000e010419f401d800603fc0379546800f000c00d8469000e046c00e8585025e2d4c6ac8151005e0744001812f16962e7c5a68e0716a63aa407f80871fba0814910863b08ca360a017cf150005007600180070236006c23484cf01fe12fc66b8153048a04840438b4916a62d3460b8ea91ab2381c7ee82050406054455281c3037e03e48278003099e13540068c468037007400d8d36805b000c494892b102e534c2b08bea804312cc14b401b8006007407f801b0a1600b42368021022635340709209277e36642af852f15a61e6c58f806a8043000c259802d08da006c285801d01fe1e740d380211a3e2d4c9f181531d52299c09b402d82d2007400d802d1a9a318c00181430a16069c5a989f501020d2ca0c402d8036318c010c0030f3a03fc259934b0f75006e00e8169004a006c0898f5e8037000c00e802108da03fc2598177184e2d4c5a68d591a6600ac7768d4f003619dc461842110222832015c169116206b46d98c8303e2038c73f402981c60132010c00302d226ac04e847b181e1a2c295895506b24b8445a8378803b0074014802f000e319c00e8021000611b407f84cf200e2d2c5cf8c53169a2c445a98a670a16347c26984cd02861e742f890511832070472487e9125622940e2401d804a00a4089801d0e0a307c2b4401d80520074002c8b1000a36ca00ec029004200ac00287b5000611b426780ff0f862d4c6ac815116962e7c5a68e0714ce3aa45a48c4904f221440dd863b003a4e0c6298eed24423b7444e85d5030239e2015c003099e03fc3e18b4d1a6609e46684029800603fc014833f06c2000a014c003004203fc26a846d1ae2) (ReplayFast.packedGroup 6 0x8b41c04009800e005401a814502d611ac078835b25961502000c007002a000c00484b3099e1d0c00080a9007a353408981d7052a088c0d080190f3a003c9968a631bbe34cc5a385c10321003e0b3812b01790026003800101520024009800f039a2e14017400f801e4d2c013400f802a000c0038009002635340898001015200f418f8167001e1e7401380bd08d6366c5a6812b0296140469981a11276092414a873317d9004e0018015000200f4009801d1c2a2e045bf8d591a2a412434f849e803b001c00180a90a6a04540ca81670036061406987930f5e422412988971f7d004e0048001004e2d4c5a68d591a66004c70a800e8027005435e803c801f001c05480250f6a22cc66c817700523132004c015000e0004054803d0012044c0098019063e22842fd8b8113ea356400f801d0d8a361411082191c1e12540e782bb0516103c15c823f01ca003c2bc8038803b001c00a8003007a0024009800101520c7c45085fb170227d46ac801f08d62de45cf8a8718a624ac00e84651252236400bc7950f32005a00fc015000e0004054831f11420064089816904c2091c280816f01320b94707808480270d0c0134009800e000c00a8001015200f426a800900261efc34f87930036010c8a4401b800e14d408a819502ce061402782d28027005413c8001007a2d4c5a68d591a66276c5f281690065002613c8027169a34cc45d8015000600f426a8279004e2d24678897911b6163c5a98d59182e214c44e889900261fa42a084550d963922000c0030012008400c811300021d0c26794408033001c0d2801a8003000c00a803d0dbe008c45088c316f22e7c01085cb001205cc235892920f6044c5bf8d151c4e2e044fa8a870f721e4c3ca87990002353400c84270842007c09192b524be0bec0168407064d007e00381ab29aa0cec14a4019802a000c01e86df004622844618b7f1a2a1ee43cc879516f22e7c235892920f6389c7498b751c722ddc62482c70032158428882d50afa2c7ca69813b0c6a2e641f2858b120d000600a8003007a1b7c01188a111862dfc68a87b90f321e545bc8e270042172c0b98e9308d62e7c5ba8e3917022a1c5bb8c4904f211949108c530002006458e801f05aa15f4536813b0c6a0b842d0832e8047001c001803d0012008408a81fd118a2dfc68a86df0a6a008c267821d22fd008e3e180028043000c0038009007a172c36f879d0f82044c5a68e0b045d00260018007007a172c36f84b30f862d34699800902b238540b34009800600f436f84b30f862d346998e15002a000c3ce803d0dbe12cc3e18b4d1a662d2c5cf8e0716a62a1c5a48c490b96059c0048021084e10840bb846b211200dc01181908043000c010803c8013000c00380150f3a00f436f84b30f862d346998b531ab2299c5a48cf11892172c00484d504f205142c788bb113a226400980310a8202b422a8123143d00f60038034805f001c10e802f00360862017c007034a197c10e833b0205009e3c880028037001c0d092ff02de535200cc5a70c3a106200ac027000f006400a80070a4e006c4dd878a8037000c017801b003211bc00a800701fe011c4d884cf04f200f42e5805d11422f9400e8b8116f21e543cc8a87173e24a4495846518a6236400bc65d163e29c45cc90dd002d00f600a84f1025a044c003826302fa4b940b74019800603fc2598007002a149c00c83d71376156c00d802f1d6e103424c843f087a33243c987bb169a381c5a98ea9084611bc04a8087068e326c9c1806316e615ec4834019800612cc07f87c3169a34cc70a8003007a00bc07f801b08de12cc3e18b4b173e24ac00a8b4d1a664f9c5a48c49182e001c293811525ba09e462988d911763b741988bc91496077c57080bd01ce022c1e283370a3a00642b7403d8006005400d84b301fe1f0c5a68d3327ce381c5a48c49000e021c2e58347007a326c034862f022a4b742cd813104f2039c186402f800e00544db833c803b000c67585fa802b0054003804d003a02549a58050803b000c00a802f003611a407f8087003a08146dc8a3f1a12100c7038b4b0c5e01a41a3812f0c16534a00ec003003a044c00a802f0992062420082950e86482424e8040809b000c00e8113002a00bc2648007003614d408a816700ba02f44f9815d11623a6402b92e5001d0106001801b010e11a407f8040802b000c01784c9000e007400d846901fe044c0298743099e157c29781d7052a00541218189009a017402f81ff040a01bc0308b1f18262af41f283e909b901864d5869520b5017e00180ff147e34246998b4b006e19a48088515186d0176003853500b90136001801d00a6133c00a8113005e13243a182950312006c23480ff010e0134a8d8e1480a7000c003801d003611a407f8053012a36743e18501169a34cc70a805d8226001c00d811502ce02f40ef809306b608fc0b64053800600bc00e801b08d203fc0438053002a133426980418f862d4c5a68ea91ab2381c1018041085e1512029c003003603fc73387c2809b000c00e80070a6a04540b380b704c6172c66a40418006006c043801d08d2001c1a28aa4805f000c026801d008200bc3a184cf008b26b418a40418006007400a84cf005d00564d9801b000e02c400a8d4d023633ec19d87b102260e1c040939d136601044d180451ece)) (q (ReplayFast.packedGroup 5 0x1404a8035200e2d4c6ac8b49182e002408d8159028a316441b8abb0026006c073822d0166031c07181cf24a6016400e822b0b2e1ebc264806504a60cd4260837e803b00542a082730446086a00dc007135a00d400780a109ce3b62009c007002a000c04a811b02b200d4227800f045a038c0e78dab24a645bc07b400b800e005400180050002025401a900716a6356426a85470006001c00a8035012a401c5a98d59001613545a48c17089e003c073822d04ee073c174400f800e0514004811b02b2091c075814902de231c46682e507020d247b3831d0591002e4ed80148013001c08d88b10a6a04546fe835b06b205ac18f801b1daa0612002c015000e00d4000811b004e2d4c6ac80130226001487281450146054c00489ad0211002600a800700061b7c0138b5314ce1e7499682231832050c5a58b9f169a381c588800909921334269828b052200840d28c530b6e007c38a8e79086e072481f8924801300540038003004e2d4c6ac90e5028a299c3ce8c19037a4cb42858143169a381c5888b4919e2163c2a0801f089e008407b821f095e08d48b789750d2a40fa002c003002a001c0098113006a009c5a58b9f0f3a0004458822f02a61b7c002846b125223f40048d4d1596002c0b5800e8013000c00a8007006a0004009800508d6044c11781530dbe009c5a58b9f125223f44958b4d1c0e3a4c4588b4918921e7400484c912d60b1c005800f00ce05ac2d880bb09b203ca005c00700061614005810d1e66097477b401180061b7c5a58b9f169a381c8774009800e000c00a80350002004c089822f02a61b7c458802716962e7c5a68e0716222d4c6ac8b4919e21e7408d8009001e0044002846b1d2611947998151125224ac2848df904222dbc86f8811114d004e0038003002a00d40138b4b173e2d347038b1116a63564533879d0002046c00981430a164cb460c90e524ce007462c89ad03a21b7c010854109920384116803b0046108c21b83f3124a255446a89848047000c00a800709a21b7c96f8ecd146e136448a81ca8043000c00a80070dbe118422a8e79154a28dc00f85110b62169c01f85890395007e2f89297009500760038003002a1e7401a802716a6299c009850b223a2d3458881430be2499c6ac89f5169233c426a858f0a82118422a8e79151628341ab88a5073e206c31c4013800e00540018035004e2d2c5cf8b531ab200044588013135a4f8418d802b0dbe11ac2ac8547125224ac28084c911fa23544c689a70e5a408c2ff4013802a001c01a89db028a001c00a88b1023600940098ed9090a14ac1ac93a100b608b2009c02502360d246d9830f19b2) (q (ReplayFast.packedGroup 3 0x1b7c0078acf15a22b546788341173e34542c784651252488400b87b8801f0054001800700020014004800b001a00d404a846b0032044c36f811b02b214fc90c85010a06003c05e812302de041400980110d661c3c14a828d1c1e10fc0874013802a000c23586df0f7244645a68b4b16222e7c00f84651cf1004600180010f261e543cc8cfd12562e7467889751286268c46589a8801f001c089816b029e084a006c0070226051400780fd00a9002e0038003002a00040028009006a025436f900716922d4c5a68b4b189235647038b9f001611ac74990490a8e4b7c060800d1722012403f80108017000c00380010016) (ReplayFast.packedGroup 2 0xe000c0008035000a1d0c26784b3008900160038001023600d400280090016044c00c800d135a353404083871f720a2c06f8f66801b000c0038005001600640898001012a046c01a800d09920a2c14a823f0b6605ac0d1870f0431003600380150006000400280090016003401a809508d6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok691568 : (runProg 6 (evenMask 217) (s691568,get4 s691568 0) p691568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h22 h24 h39 h40 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u86 := (R Z3902 u22 22)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s691568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2548 u52 52),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z589,Z3352,Z589,Z589⟩,(R u25 Z1294 25),(R Z1947 u40 40)⟩,⟨⟨Z158,(R Z2731 u118 118),Z158,Z158⟩,⟨Z706,Z3510,Z706,Z706⟩,Z1432,(R u105 Z2145 105)⟩,⟨⟨Z275,Z3008,Z275,Z275⟩,⟨Z946,Z3670,Z946,Z946⟩,Z1553,Z2263⟩,⟨⟨Z402,Z3203,Z402,Z402⟩,⟨(R (R u86 Z1144 86) u118 118),Z3832,(R (R u86 Z1144 86) u118 118),(R (R u86 Z1144 86) u118 118)⟩,(R Z1761 u97 97),Z2373⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u116 (R u113 Z2603 113) 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z617 u80 80),Z3397,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1340,(R u39 Z1990 39)⟩,⟨⟨Z181,(R u39 Z2797 39),Z181,Z181⟩,⟨Z739,Z3557,Z739,Z739⟩,(R u25 Z1453 25),(R u41 Z2181 41)⟩,⟨⟨Z295,(R (R Z3073 u52 52) u64 64),Z295,Z295⟩,⟨Z992,Z3706,Z992,Z992⟩,(R u127 Z1586 127),(R u41 Z2288 41)⟩,⟨⟨Z496,(R u127 Z3259 127),Z496,Z496⟩,⟨Z1176,Z3861,Z1176,Z1176⟩,Z1822,(R u39 Z2400 39)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u116 Z2666 116),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z647,Z3437,Z647,Z647⟩,(R u89 Z1378 89),Z2070⟩,⟨⟨(R u1 Z200 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z765,Z3608,Z765,Z765⟩,(R u89 Z1490 89),(R u105 Z2212 105)⟩,⟨⟨(R u39 Z319 39),Z3101,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u116 Z1031 116),Z3755,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R Z1629 u16 16) u64 64),Z2326⟩,⟨⟨Z518,Z3302,Z518,Z518⟩,⟨(R u86 Z1231 86),Z3879,(R u86 Z1231 86),(R u86 Z1231 86)⟩,Z1859,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2682 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z680,Z3463,Z680,Z680⟩,Z1407,(R u105 Z2102 105)⟩,⟨⟨(R u65 Z238 65),(R Z2970 u57 57),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z908 u17 17) u22 22),Z3639,(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,Z1529,Z2241⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3156 u121 121),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u86 Z1077 86),Z3776,(R u86 Z1077 86),(R u86 Z1077 86)⟩,Z1723,Z2348⟩,⟨⟨(R Z560 u73 73),Z3323,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1247,Z1907,(R Z2487 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2556 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z594,Z3363,Z594,Z594⟩,(R u25 Z1298 25),Z1954⟩,⟨⟨Z162,Z2745,Z162,Z162⟩,⟨Z716,Z3521,Z716,Z716⟩,Z1436,(R u105 Z2149 105)⟩,⟨⟨Z282,(R u127 Z3030 127),Z282,Z282⟩,⟨(R Z960 u17 17),Z3679,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1559,Z2267⟩,⟨⟨Z459,(R Z3208 u118 118),Z459,Z459⟩,⟨Z1148,Z3847,Z1148,Z1148⟩,(R u39 Z1770 39),Z2377⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2613 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z622,Z3415,Z622,Z622⟩,(R u25 Z1344 25),(R u39 Z1994 39)⟩,⟨⟨Z185,(R u127 Z2815 127),Z185,Z185⟩,⟨Z743,Z3564,Z743,Z743⟩,(R u25 Z1460 25),(R u41 Z2185 41)⟩,⟨⟨(R u39 Z304 39),(R (R Z3077 u52 52) u64 64),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3719,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1593,(R u41 Z2295 41)⟩,⟨⟨Z500,(R u127 Z3263 127),Z500,Z500⟩,⟨Z1186,Z3866,Z1186,Z1186⟩,(R Z1840 u40 40),(R u127 Z2414 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u116 Z2670 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z654,Z3445,Z654,Z654⟩,(R u89 Z1382 89),Z2074⟩,⟨⟨(R u1 Z211 1),(R u116 Z2873 116),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z770,Z3612,Z770,Z770⟩,Z1500,Z2229⟩,⟨⟨Z331,Z3115,Z331,Z331⟩,⟨Z1036,Z3759,Z1036,Z1036⟩,Z1634,Z2333⟩,⟨⟨Z531,Z3306,Z531,Z531⟩,⟨Z1235,Z3897,Z1235,Z1235⟩,Z1866,Z2466⟩⟩,⟨⟨⟨Z146,(R u49 Z2692 49),Z146,Z146⟩,⟨Z690,Z3488,Z690,Z690⟩,Z1411,(R u41 Z2118 41)⟩,⟨⟨Z249,Z2985,Z249,Z249⟩,⟨Z923,Z3649,Z923,Z923⟩,Z1536,Z2245⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3175,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1084,Z3813,Z1084,Z1084⟩,Z1729,Z2358⟩,⟨⟨Z567,Z3327,Z567,Z567⟩,(R u25 Z1261 25),Z1924,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2586 49),Z35,Z35⟩,⟨Z601,Z3375,Z601,Z601⟩,(R u89 Z1317 89),(R Z1971 u118 118)⟩,⟨⟨Z173,(R Z2756 u22 22),Z173,Z173⟩,⟨(R Z721 u80 80),Z3536,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1440,(R u105 Z2153 105)⟩,⟨⟨Z286,Z3035,Z286,Z286⟩,⟨Z969,Z3684,Z969,Z969⟩,(R Z1575 u63 63),Z2271⟩,⟨⟨Z474,(R u127 Z3244 127),Z474,Z474⟩,⟨Z1167,Z3852,Z1167,Z1167⟩,(R Z1789 u33 33),Z2381⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2617 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z632,Z3422,Z632,Z632⟩,(R u25 Z1354 25),(R (R u39 Z1998 39) u40 40)⟩,⟨⟨Z189,(R u127 Z2822 127),Z189,Z189⟩,⟨(R Z747 u16 16),Z3582,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1471,(R u105 Z2198 105)⟩,⟨⟨Z308,(R u116 Z3086 116),Z308,Z308⟩,⟨Z1017,Z3732,Z1017,Z1017⟩,(R u127 Z1597 127),(R u105 Z2308 105)⟩,⟨⟨Z505,(R u127 Z3294 127),Z505,Z505⟩,⟨Z1196,Z3871,Z1196,Z1196⟩,(R (R Z1844 u40 40) u52 52),(R u127 Z2427 127)⟩⟩,⟨⟨⟨Z113,(R u116 Z2674 116),Z113,Z113⟩,⟨(R Z666 u73 73),Z3451,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1399,(R Z2078 u103 103)⟩,⟨⟨(R u65 Z221 65),(R u116 Z2885 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z774 u80 80),Z3616,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1512,Z2233⟩,⟨⟨Z343,(R u127 Z3133 127),Z343,Z343⟩,⟨Z1058,Z3763,Z1058,Z1058⟩,Z1650,Z2340⟩,⟨⟨Z544,Z3310,Z544,Z544⟩,⟨(R u86 Z1239 86),Z3904,(R u86 Z1239 86),(R u86 Z1239 86)⟩,(R u39 Z1875 39),Z2473⟩⟩,⟨⟨⟨Z150,(R u49 Z2700 49),Z150,Z150⟩,⟨(R Z694 u16 16),Z3496,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1418,(R u41 Z2122 41)⟩,⟨⟨Z260,Z2990,Z260,Z260⟩,⟨(R u86 Z928 86),Z3654,(R u86 Z928 86),(R u86 Z928 86)⟩,(R u86 Z1540 86),Z2255⟩,⟨⟨Z385,(R Z3179 u64 64),Z385,Z385⟩,⟨(R u86 Z1124 86),Z3823,(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R Z1737 u33 33),Z2365⟩,⟨⟨Z575,Z3335,Z575,Z575⟩,(R u89 Z1277 89),Z1933,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2590 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z613 u80 80),Z3392,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u89 Z1321 89),(R Z1975 u118 118)⟩,⟨⟨Z177,(R u39 Z2790 39),Z177,Z177⟩,⟨Z735,Z3542,Z735,Z735⟩,Z1444,(R u41 Z2172 41)⟩,⟨⟨(R u86 Z290 86),(R Z3049 u121 121),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z981,Z3699,Z981,Z981⟩,Z1582,(R u41 Z2281 41)⟩,⟨⟨(R Z480 u9 9),(R u127 Z3251 127),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1171 u24 24),Z3856,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R Z1814 u97 97) u103 103),(R u39 Z2387 39)⟩⟩,⟨⟨⟨Z87,(R u116 Z2662 116),Z87,Z87⟩,⟨(R Z640 u9 9),Z3430,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u89 Z1368 89),(R (R u39 Z2002 39) u40 40)⟩,⟨⟨Z193,Z2840,Z193,Z193⟩,⟨Z761,Z3599,Z761,Z761⟩,(R u89 Z1480 89),(R u105 Z2208 105)⟩,⟨⟨(R u39 Z315 39),(R u116 Z3093 116),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u116 Z1024 116),Z3741,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1606,(R u105 Z2315 105)⟩,⟨⟨(R Z509 u73 73),(R u127 Z3298 127),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1200,Z3875,Z1200,Z1200⟩,Z1851,(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u116 Z2678 116),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z676,Z3456,Z676,Z676⟩,Z1403,(R u41 Z2086 41)⟩,⟨⟨(R u65 Z231 65),Z2958,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z897,Z3620,Z897,Z897⟩,(R Z1522 u22 22),Z2237⟩,⟨⟨(R Z351 u103 103),Z3141,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u86 Z1070 86),Z3769,(R u86 Z1070 86),(R u86 Z1070 86)⟩,(R Z1656 u80 80),Z2344⟩,⟨⟨Z548,Z3319,Z548,Z548⟩,⟨(R u86 Z1243 86),Z3911,(R u86 Z1243 86),(R u86 Z1243 86)⟩,(R u39 Z1886 39),(R Z2483 u80 80)⟩⟩,⟨⟨⟨Z154,(R u113 Z2720 113),Z154,Z154⟩,⟨Z702,Z3505,Z702,Z702⟩,Z1428,(R u41 Z2126 41)⟩,⟨⟨Z269,(R Z2996 u121 121),Z269,Z269⟩,⟨Z942,Z3661,Z942,Z942⟩,(R u86 Z1544 86),Z2259⟩,⟨⟨Z395,(R Z3184 u64 64),Z395,Z395⟩,⟨(R u86 Z1135 86),Z3828,(R u86 Z1135 86),(R u86 Z1135 86)⟩,Z1753,Z2369⟩,⟨⟨Z585,Z3341,Z585,Z585⟩,(R u25 Z1290 25),Z1943,(R u49 Z2529 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u116 (R u113 Z2550 113) 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z590 u16 16),Z3357,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u25 Z1295 25),(R Z1948 u40 40)⟩,⟨⟨Z159,Z2736,Z159,Z159⟩,⟨Z707,Z3512,Z707,Z707⟩,Z1433,(R u105 Z2146 105)⟩,⟨⟨(R u86 Z276 86),Z3009,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z954,Z3672,Z954,Z954⟩,Z1555,Z2264⟩,⟨⟨(R Z403 u80 80),(R Z3205 u118 118),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R u86 Z1145 86) u118 118),Z3842,(R (R u86 Z1145 86) u118 118),(R (R u86 Z1145 86) u118 118)⟩,(R Z1762 u97 97),Z2374⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u116 (R u113 Z2604 113) 116),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z618,Z3399,Z618,Z618⟩,Z1341,(R u39 Z1991 39)⟩,⟨⟨Z182,(R u39 Z2803 39),Z182,Z182⟩,⟨Z740,Z3559,Z740,Z740⟩,(R u25 Z1454 25),(R u41 Z2182 41)⟩,⟨⟨Z300,(R (R Z3074 u52 52) u64 64),Z300,Z300⟩,⟨Z997,Z3708,Z997,Z997⟩,Z1587,(R u41 Z2289 41)⟩,⟨⟨Z497,(R u127 Z3260 127),Z497,Z497⟩,⟨Z1177,Z3862,Z1177,Z1177⟩,Z1827,(R Z2405 u63 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u116 Z2667 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z648,Z3439,Z648,Z648⟩,(R u89 Z1379 89),Z2071⟩,⟨⟨(R u1 Z201 1),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z766,Z3609,Z766,Z766⟩,(R u89 Z1491 89),Z2221⟩,⟨⟨(R u39 Z320 39),Z3105,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u116 Z1033 116),Z3756,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2329⟩,⟨⟨Z519,Z3303,Z519,Z519⟩,⟨Z1232,Z3881,Z1232,Z1232⟩,(R u116 Z1860 116),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2686 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z681,Z3464,Z681,Z681⟩,Z1408,(R u105 Z2106 105)⟩,⟨⟨(R u65 Z239 65),(R Z2971 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z920 86),Z3641,(R u86 Z920 86),(R u86 Z920 86)⟩,Z1530,Z2242⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3158,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u86 Z1078 86),Z3787,(R u86 Z1078 86),(R u86 Z1078 86)⟩,Z1724,Z2349⟩,⟨⟨(R Z562 u73 73),Z3324,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1252,(R (R Z1919 u97 97) u103 103),(R u49 Z2490 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2557 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z595,Z3366,Z595,Z595⟩,Z1314,Z1959⟩,⟨⟨Z163,Z2746,Z163,Z163⟩,⟨(R Z718 u80 80),Z3522,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1437,(R u105 Z2150 105)⟩,⟨⟨(R u86 Z283 86),(R u127 Z3031 127),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z962 u17 17),Z3680,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1561,Z2268⟩,⟨⟨Z470,(R Z3209 u118 118),Z470,Z470⟩,⟨Z1163,Z3848,Z1163,Z1163⟩,(R u39 Z1771 39),Z2378⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2614 113),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z626,Z3417,Z626,Z626⟩,(R u25 Z1345 25),(R u39 Z1995 39)⟩,⟨⟨Z186,Z2817,Z186,Z186⟩,⟨Z744,Z3568,Z744,Z744⟩,(R u25 Z1464 25),(R u41 Z2186 41)⟩,⟨⟨Z305,(R (R Z3078 u52 52) u64 64),Z305,Z305⟩,⟨(R Z1013 u52 52),Z3725,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u127 Z1594 127),Z2300⟩,⟨⟨Z501,(R u127 Z3291 127),Z501,Z501⟩,⟨Z1187,Z3868,Z1187,Z1187⟩,(R (R Z1841 u40 40) u52 52),Z2415⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u116 Z2671 116),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z658,Z3446,Z658,Z658⟩,(R u89 Z1383 89),Z2075⟩,⟨⟨(R u1 Z212 1),Z2874,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z771 u80 80),Z3613,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1503,Z2230⟩,⟨⟨Z332,Z3125,Z332,Z332⟩,⟨Z1042,Z3760,Z1042,Z1042⟩,Z1637,Z2337⟩,⟨⟨(R Z536 u9 9),Z3307,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1236,Z3898,Z1236,Z1236⟩,Z1871,Z2467⟩⟩,⟨⟨⟨Z147,(R u49 Z2693 49),Z147,Z147⟩,⟨Z691,Z3489,Z691,Z691⟩,Z1412,(R u41 Z2119 41)⟩,⟨⟨Z251,Z2986,Z251,Z251⟩,⟨Z924,Z3651,Z924,Z924⟩,(R u86 Z1537 86),Z2246⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3176,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1094 u81 81),Z3814,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1731,Z2359⟩,⟨⟨Z568,Z3328,Z568,Z568⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1930,(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2587 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z605,Z3376,Z605,Z605⟩,(R u89 Z1318 89),Z1972⟩,⟨⟨Z174,(R Z2757 u22 22),Z174,Z174⟩,⟨Z722,Z3538,Z722,Z722⟩,Z1441,Z2169⟩,⟨⟨(R u86 Z287 86),(R u127 Z3042 127),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z970,Z3686,Z970,Z970⟩,(R Z1576 u63 63),Z2273⟩,⟨⟨Z475,(R u127 Z3245 127),Z475,Z475⟩,⟨Z1168,Z3853,Z1168,Z1168⟩,Z1799,Z2382⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u116 Z2659 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z633,Z3424,Z633,Z633⟩,(R u25 Z1355 25),(R (R u39 Z1999 39) u40 40)⟩,⟨⟨Z190,(R u127 Z2828 127),Z190,Z190⟩,⟨(R Z748 u16 16),Z3586,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u89 Z1474 89),(R u105 Z2199 105)⟩,⟨⟨(R u39 Z309 39),(R u116 Z3087 116),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1018,Z3733,Z1018,Z1018⟩,(R u127 Z1598 127),(R u105 Z2309 105)⟩,⟨⟨(R Z506 u73 73),(R u127 Z3295 127),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1197,Z3872,Z1197,Z1197⟩,(R u116 Z1847 116),(R Z2430 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u116 Z2675 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z669 u73 73),Z3452,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1400,(R Z2079 u103 103)⟩,⟨⟨(R u65 Z225 65),(R Z2890 u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z775 u80 80),Z3617,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1513,Z2234⟩,⟨⟨(R Z348 u103 103),(R u127 Z3134 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1063 u17 17) u22 22),Z3764,(R (R Z1063 u17 17) u22 22),(R (R Z1063 u17 17) u22 22)⟩,(R Z1653 u80 80),Z2341⟩,⟨⟨Z545,Z3316,Z545,Z545⟩,⟨(R u86 Z1240 86),Z3907,(R u86 Z1240 86),(R u86 Z1240 86)⟩,Z1880,Z2475⟩⟩,⟨⟨⟨Z151,Z2705,Z151,Z151⟩,⟨(R Z695 u16 16),Z3498,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1425,(R u41 Z2123 41)⟩,⟨⟨Z262,Z2991,Z262,Z262⟩,⟨(R Z933 u81 81),Z3656,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u86 Z1541 86),Z2256⟩,⟨⟨Z386,(R Z3180 u64 64),Z386,Z386⟩,⟨(R u86 Z1126 86),Z3825,(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z1749,Z2366⟩,⟨⟨Z579,Z3337,Z579,Z579⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1934,Z2522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2591 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z614 u80 80),Z3393,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u89 Z1322 89),(R Z1976 u118 118)⟩,⟨⟨Z178,Z2791,Z178,Z178⟩,⟨Z736,Z3543,Z736,Z736⟩,Z1447,(R u41 Z2173 41)⟩,⟨⟨Z291,Z3052,Z291,Z291⟩,⟨(R Z986 u81 81),Z3701,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u127 Z1583 127),(R u41 Z2282 41)⟩,⟨⟨(R Z481 u9 9),(R u127 Z3253 127),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1172 u24 24),Z3857,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z1817 u97 97) u103 103),Z2389⟩⟩,⟨⟨⟨Z88,(R u116 Z2663 116),Z88,Z88⟩,⟨(R Z643 u9 9),Z3432,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1369 89),Z2067⟩,⟨⟨Z194,(R (R (R Z2861 u40 40) u52 52) u64 64),Z194,Z194⟩,⟨Z762,Z3601,Z762,Z762⟩,(R u89 Z1484 89),(R u105 Z2209 105)⟩,⟨⟨(R u39 Z316 39),Z3094,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u116 Z1025 116),Z3742,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1607,(R u105 Z2319 105)⟩,⟨⟨(R Z510 u73 73),(R u127 Z3299 127),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u86 Z1228 86),Z3876,(R u86 Z1228 86),(R u86 Z1228 86)⟩,Z1855,(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u116 Z2679 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z677,Z3458,Z677,Z677⟩,Z1404,(R u41 Z2090 41)⟩,⟨⟨(R u65 Z232 65),Z2959,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z898,Z3632,Z898,Z898⟩,(R Z1524 u22 22),Z2238⟩,⟨⟨(R Z352 u103 103),(R u127 Z3145 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u86 Z1071 86),Z3771,(R u86 Z1071 86),(R u86 Z1071 86)⟩,(R Z1657 u80 80),Z2345⟩,⟨⟨Z555,Z3320,Z555,Z555⟩,⟨Z1244,Z3914,Z1244,Z1244⟩,(R Z1896 u33 33),(R Z2484 u80 80)⟩⟩,⟨⟨⟨Z155,(R u113 Z2724 113),Z155,Z155⟩,⟨Z703,Z3506,Z703,Z703⟩,Z1429,(R u41 Z2127 41)⟩,⟨⟨(R Z270 u22 22),(R Z2997 u121 121),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z943,Z3665,Z943,Z943⟩,Z1545,Z2260⟩,⟨⟨Z398,Z3190,Z398,Z398⟩,⟨(R u86 Z1138 86),Z3829,(R u86 Z1138 86),(R u86 Z1138 86)⟩,Z1756,Z2370⟩,⟨⟨(R Z586 u16 16),Z3343,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1291 25),Z1944,(R u49 Z2530 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u116 (R u113 Z2551 113) 116),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z591 u16 16),Z3359,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u25 Z1296 25),(R Z1950 u40 40)⟩,⟨⟨Z160,Z2737,Z160,Z160⟩,⟨Z714,Z3514,Z714,Z714⟩,Z1434,(R u105 Z2147 105)⟩,⟨⟨Z277,(R (R Z3021 u57 57) u63 63),Z277,Z277⟩,⟨Z955,Z3675,Z955,Z955⟩,Z1556,Z2265⟩,⟨⟨(R Z404 u80 80),(R Z3206 u118 118),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R u86 Z1146 86) u118 118),Z3843,(R (R u86 Z1146 86) u118 118),(R (R u86 Z1146 86) u118 118)⟩,(R Z1763 u97 97),Z2375⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u116 (R u113 Z2605 113) 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z620,Z3412,Z620,Z620⟩,(R u25 Z1342 25),(R u39 Z1992 39)⟩,⟨⟨Z183,(R u39 Z2806 39),Z183,Z183⟩,⟨Z741,Z3560,Z741,Z741⟩,(R u25 Z1458 25),(R u41 Z2183 41)⟩,⟨⟨Z302,(R Z3075 u64 64),Z302,Z302⟩,⟨(R Z1010 u24 24),Z3712,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u127 Z1588 127),(R u41 Z2293 41)⟩,⟨⟨Z498,(R u127 Z3261 127),Z498,Z498⟩,⟨Z1180,Z3863,Z1180,Z1180⟩,Z1833,(R u127 Z2411 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u116 Z2668 116),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z652,Z3441,Z652,Z652⟩,(R u89 Z1380 89),Z2072⟩,⟨⟨(R u1 Z205 1),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z767,Z3610,Z767,Z767⟩,(R u89 Z1492 89),Z2223⟩,⟨⟨Z328,Z3113,Z328,Z328⟩,⟨(R u116 Z1034 116),Z3757,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2331⟩,⟨⟨Z529,Z3304,Z529,Z529⟩,⟨Z1233,Z3893,Z1233,Z1233⟩,(R u116 Z1861 116),Z2463⟩⟩,⟨⟨⟨Z139,(R u49 Z2687 49),Z139,Z139⟩,⟨Z688,Z3465,Z688,Z688⟩,Z1409,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z244,Z2983,Z244,Z244⟩,⟨(R u86 Z921 86),Z3644,(R u86 Z921 86),(R u86 Z921 86)⟩,(R u86 Z1534 86),Z2243⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3165,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1082,Z3803,Z1082,Z1082⟩,Z1725,Z2354⟩,⟨⟨(R Z564 u73 73),Z3325,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1256 25),(R (R Z1920 u97 97) u103 103),(R u49 Z2491 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2558 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z599,Z3372,Z599,Z599⟩,(R u89 Z1315 89),Z1963⟩,⟨⟨Z165,Z2748,Z165,Z165⟩,⟨(R Z719 u80 80),Z3524,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1438,(R u105 Z2151 105)⟩,⟨⟨Z284,(R u127 Z3032 127),Z284,Z284⟩,⟨Z967,Z3682,Z967,Z967⟩,Z1567,Z2269⟩,⟨⟨Z471,(R Z3210 u118 118),Z471,Z471⟩,⟨Z1165,Z3849,Z1165,Z1165⟩,(R u39 Z1772 39),Z2379⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2615 113),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z627,Z3418,Z627,Z627⟩,(R u25 Z1352 25),(R u39 Z1996 39)⟩,⟨⟨Z187,(R u127 Z2818 127),Z187,Z187⟩,⟨(R Z745 u16 16),Z3570,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u25 Z1465 25),Z2195⟩,⟨⟨Z306,(R u116 Z3080 116),Z306,Z306⟩,⟨(R (R Z1014 u24 24) u52 52),Z3726,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R u127 Z1595 127),(R u105 Z2303 105)⟩,⟨⟨Z502,(R u127 Z3292 127),Z502,Z502⟩,⟨Z1190,Z3869,Z1190,Z1190⟩,(R Z1842 u52 52),(R u127 Z2418 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u116 Z2672 116),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z659,Z3447,Z659,Z659⟩,Z1392,Z2076⟩,⟨⟨(R u1 Z213 1),(R u116 Z2883 116),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z772 u80 80),Z3614,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1504,Z2231⟩,⟨⟨Z334,(R (R Z3127 u57 57) u63 63),Z334,Z334⟩,⟨Z1056,Z3761,Z1056,Z1056⟩,Z1645,Z2338⟩,⟨⟨(R Z538 u9 9),Z3308,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1237,Z3901,Z1237,Z1237⟩,(R u39 Z1873 39),Z2469⟩⟩,⟨⟨⟨Z148,(R u49 Z2694 49),Z148,Z148⟩,⟨(R Z692 u16 16),Z3493,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1413,(R u41 Z2120 41)⟩,⟨⟨Z256,Z2988,Z256,Z256⟩,⟨(R u86 Z926 86),Z3652,(R u86 Z926 86),(R u86 Z926 86)⟩,Z1538,Z2247⟩,⟨⟨Z380,Z3177,Z380,Z380⟩,⟨(R u86 Z1122 86),Z3821,(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R Z1734 u33 33),Z2363⟩,⟨⟨Z569,Z3331,Z569,Z569⟩,(R u89 Z1272 89),Z1931,(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2588 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z606,Z3378,Z606,Z606⟩,(R u89 Z1319 89),(R Z1973 u118 118)⟩,⟨⟨Z175,(R Z2759 u22 22),Z175,Z175⟩,⟨(R Z723 u80 80),Z3539,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1442,Z2170⟩,⟨⟨Z288,(R u127 Z3043 127),Z288,Z288⟩,⟨Z971,Z3688,Z971,Z971⟩,(R Z1579 u63 63),Z2276⟩,⟨⟨Z477,(R u127 Z3249 127),Z477,Z477⟩,⟨(R Z1169 u24 24),Z3854,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1800,(R u39 Z2384 39)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u116 Z2660 116),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z634,Z3427,Z634,Z634⟩,(R u25 Z1356 25),(R (R u39 Z2000 39) u40 40)⟩,⟨⟨Z191,(R u127 Z2831 127),Z191,Z191⟩,⟨(R Z749 u16 16),Z3591,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u89 Z1478 89),(R u105 Z2200 105)⟩,⟨⟨(R u39 Z310 39),Z3090,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u116 Z1019 116),Z3735,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u127 Z1599 127),(R u105 Z2313 105)⟩,⟨⟨(R Z507 u73 73),(R u127 Z3296 127),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1198,Z3873,Z1198,Z1198⟩,Z1849,Z2435⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u116 Z2676 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z670 u73 73),Z3454,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1401,(R Z2081 u103 103)⟩,⟨⟨(R u65 Z226 65),Z2946,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z776,Z3618,Z776,Z776⟩,Z1516,Z2235⟩,⟨⟨(R Z349 u103 103),(R u127 Z3135 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1064 u17 17) u22 22),Z3765,(R (R Z1064 u17 17) u22 22),(R (R Z1064 u17 17) u22 22)⟩,Z1654,Z2342⟩,⟨⟨Z546,Z3317,Z546,Z546⟩,⟨(R u86 Z1241 86),Z3908,(R u86 Z1241 86),(R u86 Z1241 86)⟩,Z1881,Z2478⟩⟩,⟨⟨⟨Z152,(R u113 Z2718 113),Z152,Z152⟩,⟨Z696,Z3500,Z696,Z696⟩,Z1426,(R u41 Z2124 41)⟩,⟨⟨Z265,(R Z2993 u121 121),Z265,Z265⟩,⟨Z936,Z3658,Z936,Z936⟩,Z1542,Z2257⟩,⟨⟨Z389,(R Z3181 u64 64),Z389,Z389⟩,⟨(R u86 Z1129 86),Z3826,(R u86 Z1129 86),(R u86 Z1129 86)⟩,Z1750,Z2367⟩,⟨⟨Z580,Z3339,Z580,Z580⟩,Z1288,Z1941,(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z2600 u52 52),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z615,Z3394,Z615,Z615⟩,(R u89 Z1323 89),(R u39 Z1988 39)⟩,⟨⟨Z179,(R u39 Z2793 39),Z179,Z179⟩,⟨Z737,Z3553,Z737,Z737⟩,(R u25 Z1448 25),(R u41 Z2174 41)⟩,⟨⟨(R u86 Z292 86),Z3056,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z988 u81 81),Z3703,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1584,(R u41 Z2283 41)⟩,⟨⟨(R Z483 u9 9),(R u127 Z3257 127),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1173 u24 24),Z3859,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1818,(R u39 Z2391 39)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u116 Z2664 116),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z644 u9 9),Z3434,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1370 89),Z2068⟩,⟨⟨(R u1 Z195 1),(R (R (R Z2862 u24 24) u52 52) u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z763,Z3603,Z763,Z763⟩,(R u89 Z1485 89),(R u105 Z2210 105)⟩,⟨⟨Z317,(R u116 Z3095 116),Z317,Z317⟩,⟨(R u116 Z1028 116),Z3745,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R Z1627 u16 16) u24 24),(R u105 Z2320 105)⟩,⟨⟨Z512,(R u127 Z3300 127),Z512,Z512⟩,⟨(R u86 Z1229 86),Z3877,(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R u116 Z1856 116),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u116 Z2680 116),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z678,Z3460,Z678,Z678⟩,Z1405,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u65 Z233 65),Z2961,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z899,Z3633,Z899,Z899⟩,(R Z1525 u22 22),Z2239⟩,⟨⟨Z353,(R u127 Z3146 127),Z353,Z353⟩,⟨(R u86 Z1072 86),Z3773,(R u86 Z1072 86),(R u86 Z1072 86)⟩,(R Z1658 u80 80),Z2346⟩,⟨⟨Z556,Z3321,Z556,Z556⟩,⟨Z1245,Z3915,Z1245,Z1245⟩,Z1905,(R Z2485 u80 80)⟩⟩,⟨⟨⟨Z156,(R u113 Z2725 113),Z156,Z156⟩,⟨Z704,Z3508,Z704,Z704⟩,Z1430,Z2143⟩,⟨⟨(R Z272 u22 22),Z2999,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z944,Z3666,Z944,Z944⟩,(R u86 Z1546 86),Z2261⟩,⟨⟨(R Z400 u80 80),Z3191,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u86 Z1142 86),Z3830,(R u86 Z1142 86),(R u86 Z1142 86)⟩,Z1757,Z2371⟩,⟨⟨(R Z587 u16 16),Z3345,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1292 25),(R Z1945 u40 40),(R u49 Z2531 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u116 (R u113 Z2552 113) 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z593,Z3361,Z593,Z593⟩,(R u25 Z1297 25),Z1952⟩,⟨⟨Z161,Z2742,Z161,Z161⟩,⟨Z715,Z3515,Z715,Z715⟩,Z1435,(R u105 Z2148 105)⟩,⟨⟨(R u86 Z281 86),(R (R Z3025 u57 57) u63 63),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z958 u17 17),Z3677,(R Z958 u17 17),(R Z958 u17 17)⟩,Z1558,Z2266⟩,⟨⟨(R Z405 u80 80),Z3207,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R u86 Z1147 86) u118 118),Z3845,(R (R u86 Z1147 86) u118 118),(R (R u86 Z1147 86) u118 118)⟩,Z1765,Z2376⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2612 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z621,Z3413,Z621,Z621⟩,(R u25 Z1343 25),(R u39 Z1993 39)⟩,⟨⟨Z184,(R Z2809 u63 63),Z184,Z184⟩,⟨Z742,Z3561,Z742,Z742⟩,(R u25 Z1459 25),(R u41 Z2184 41)⟩,⟨⟨Z303,(R Z3076 u52 52),Z303,Z303⟩,⟨(R (R Z1011 u24 24) u52 52),Z3716,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R u127 Z1589 127),(R u41 Z2294 41)⟩,⟨⟨Z499,(R u127 Z3262 127),Z499,Z499⟩,⟨Z1185,Z3864,Z1185,Z1185⟩,(R (R Z1839 u40 40) u52 52),Z2412⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u116 Z2669 116),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z653,Z3443,Z653,Z653⟩,(R u89 Z1381 89),Z2073⟩,⟨⟨(R u1 Z207 1),(R u116 Z2872 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z768,Z3611,Z768,Z768⟩,Z1497,Z2228⟩,⟨⟨Z329,Z3114,Z329,Z329⟩,⟨(R u116 Z1035 116),Z3758,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2332⟩,⟨⟨Z530,Z3305,Z530,Z530⟩,⟨Z1234,Z3896,Z1234,Z1234⟩,(R u116 Z1863 116),Z2464⟩⟩,⟨⟨⟨Z141,(R u49 Z2688 49),Z141,Z141⟩,⟨Z689,Z3467,Z689,Z689⟩,Z1410,Z2117⟩,⟨⟨Z247,Z2984,Z247,Z247⟩,⟨(R u86 Z922 86),Z3647,(R u86 Z922 86),(R u86 Z922 86)⟩,(R u86 Z1535 86),Z2244⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3167,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1083,Z3810,Z1083,Z1083⟩,Z1727,Z2357⟩,⟨⟨Z565,Z3326,Z565,Z565⟩,(R u25 Z1257 25),(R (R Z1923 u97 97) u103 103),(R u49 Z2495 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2575,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z600,Z3373,Z600,Z600⟩,(R u89 Z1316 89),Z1965⟩,⟨⟨Z172,Z2751,Z172,Z172⟩,⟨(R Z720 u80 80),Z3525,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1439,(R u105 Z2152 105)⟩,⟨⟨(R u86 Z285 86),Z3034,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z968,Z3683,Z968,Z968⟩,Z1570,Z2270⟩,⟨⟨Z472,(R u127 Z3240 127),Z472,Z472⟩,⟨Z1166,Z3850,Z1166,Z1166⟩,Z1775,Z2380⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2616 113),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z628,Z3420,Z628,Z628⟩,(R u25 Z1353 25),(R u39 Z1997 39)⟩,⟨⟨Z188,Z2820,Z188,Z188⟩,⟨(R Z746 u16 16),Z3581,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u25 Z1466 25),(R u105 Z2197 105)⟩,⟨⟨(R u39 Z307 39),Z3082,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3729,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1596,(R u105 Z2307 105)⟩,⟨⟨Z503,(R u127 Z3293 127),Z503,Z503⟩,⟨Z1195,Z3870,Z1195,Z1195⟩,(R (R Z1843 u40 40) u52 52),(R u127 Z2424 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u116 Z2673 116),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z660,Z3449,Z660,Z660⟩,Z1394,(R Z2077 u103 103)⟩,⟨⟨Z218,(R u116 Z2884 116),Z218,Z218⟩,⟨(R Z773 u80 80),Z3615,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1510,Z2232⟩,⟨⟨Z340,(R (R Z3131 u57 57) u63 63),Z340,Z340⟩,⟨Z1057,Z3762,Z1057,Z1057⟩,Z1647,Z2339⟩,⟨⟨Z543,Z3309,Z543,Z543⟩,⟨(R u86 Z1238 86),Z3903,(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R u39 Z1874 39),Z2472⟩⟩,⟨⟨⟨Z149,(R u49 Z2699 49),Z149,Z149⟩,⟨(R Z693 u16 16),Z3495,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1414,(R u41 Z2121 41)⟩,⟨⟨Z258,Z2989,Z258,Z258⟩,⟨(R u86 Z927 86),Z3653,(R u86 Z927 86),(R u86 Z927 86)⟩,Z1539,Z2254⟩,⟨⟨Z383,Z3178,Z383,Z383⟩,⟨(R u86 Z1123 86),Z3822,(R u86 Z1123 86),(R u86 Z1123 86)⟩,(R Z1736 u33 33),Z2364⟩,⟨⟨Z573,Z3333,Z573,Z573⟩,(R u89 Z1273 89),Z1932,(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2589 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z612 u80 80),Z3380,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u89 Z1320 89),(R Z1974 u118 118)⟩,⟨⟨Z176,Z2787,Z176,Z176⟩,⟨Z724,Z3540,Z724,Z724⟩,Z1443,(R u41 Z2171 41)⟩,⟨⟨(R u86 Z289 86),(R u127 Z3044 127),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z980,Z3697,Z980,Z980⟩,Z1581,(R u41 Z2277 41)⟩,⟨⟨Z478,(R u127 Z3250 127),Z478,Z478⟩,⟨(R Z1170 u24 24),Z3855,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R Z1812 u97 97) u103 103),Z2386⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u116 Z2661 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z639 u9 9),Z3428,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1357 25),(R (R u39 Z2001 39) u40 40)⟩,⟨⟨Z192,(R Z2836 u103 103),Z192,Z192⟩,⟨Z750,Z3598,Z750,Z750⟩,(R u89 Z1479 89),(R u105 Z2207 105)⟩,⟨⟨Z314,(R u116 Z3092 116),Z314,Z314⟩,⟨Z1023,Z3737,Z1023,Z1023⟩,Z1600,(R u105 Z2314 105)⟩,⟨⟨(R Z508 u73 73),(R u127 Z3297 127),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1199,Z3874,Z1199,Z1199⟩,(R u116 Z1850 116),Z2436⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u116 Z2677 116),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z671,Z3455,Z671,Z671⟩,Z1402,(R u41 Z2085 41)⟩,⟨⟨(R u65 Z227 65),Z2957,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z883,Z3619,Z883,Z883⟩,Z1519,Z2236⟩,⟨⟨(R Z350 u103 103),Z3139,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1067 u17 17) u22 22),Z3767,(R (R Z1067 u17 17) u22 22),(R (R Z1067 u17 17) u22 22)⟩,(R Z1655 u80 80),Z2343⟩,⟨⟨Z547,Z3318,Z547,Z547⟩,⟨(R u86 Z1242 86),Z3910,(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u39 Z1885 39),Z2482⟩⟩,⟨⟨⟨Z153,(R u113 Z2719 113),Z153,Z153⟩,⟨(R Z697 u16 16),Z3503,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1427,(R u41 Z2125 41)⟩,⟨⟨(R Z268 u22 22),(R Z2994 u121 121),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z941,Z3660,Z941,Z941⟩,(R u86 Z1543 86),Z2258⟩,⟨⟨Z392,(R Z3182 u64 64),Z392,Z392⟩,⟨(R u86 Z1133 86),Z3827,(R u86 Z1133 86),(R u86 Z1133 86)⟩,Z1751,Z2368⟩,⟨⟨Z581,Z3340,Z581,Z581⟩,(R u25 Z1289 25),Z1942,(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u116 (R u113 Z2602 113) 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z616 u80 80),Z3395,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u89 Z1324 89),(R u39 Z1989 39)⟩,⟨⟨Z180,Z2794,Z180,Z180⟩,⟨Z738,Z3555,Z738,Z738⟩,(R u25 Z1452 25),Z2177⟩,⟨⟨(R u86 Z293 86),Z3068,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z989,Z3704,Z989,Z989⟩,Z1585,(R u41 Z2287 41)⟩,⟨⟨(R Z484 u9 9),(R u127 Z3258 127),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1174,Z3860,Z1174,Z1174⟩,Z1820,(R u39 Z2397 39)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u116 Z2665 116),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z646,Z3436,Z646,Z646⟩,(R u89 Z1371 89),Z2069⟩,⟨⟨(R u1 Z199 1),(R (R (R Z2863 u24 24) u40 40) u52 52),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z764,Z3604,Z764,Z764⟩,(R u89 Z1486 89),(R u105 Z2211 105)⟩,⟨⟨(R u39 Z318 39),(R u116 Z3096 116),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u116 Z1030 116),Z3752,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R Z1628 u24 24) u64 64),(R u105 Z2321 105)⟩,⟨⟨Z517,Z3301,Z517,Z517⟩,⟨(R u86 Z1230 86),Z3878,(R u86 Z1230 86),(R u86 Z1230 86)⟩,(R u116 Z1858 116),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2681,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z679,Z3462,Z679,Z679⟩,Z1406,(R u105 Z2101 105)⟩,⟨⟨(R u65 Z237 65),(R Z2968 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z906 u17 17) u22 22),Z3637,(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,(R u86 Z1528 86),Z2240⟩,⟨⟨Z354,(R u127 Z3147 127),Z354,Z354⟩,⟨(R u86 Z1076 86),Z3774,(R u86 Z1076 86),(R u86 Z1076 86)⟩,Z1712,Z2347⟩,⟨⟨Z557,Z3322,Z557,Z557⟩,Z1246,Z1906,(R Z2486 u80 80)⟩⟩,⟨⟨⟨Z157,(R u113 Z2726 113),Z157,Z157⟩,⟨Z705,Z3509,Z705,Z705⟩,Z1431,(R u105 Z2144 105)⟩,⟨⟨(R Z273 u22 22),Z3007,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z945,Z3668,Z945,Z945⟩,Z1549,Z2262⟩,⟨⟨(R Z401 u80 80),Z3194,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R u86 Z1143 86) u118 118),Z3831,(R (R u86 Z1143 86) u118 118),(R (R u86 Z1143 86) u118 118)⟩,(R Z1759 u97 97),Z2372⟩,⟨⟨(R Z588 u16 16),Z3351,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u25 Z1293 25),(R Z1946 u40 40),(R u49 Z2532 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p691568 ok691568)
