import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s1835596 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 68727060930661) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 3490145) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 864796144299327662) (lf 53332287332425)) (node (node (lf 1252030385236402194) (lf 13577312605488510795824) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 62126769446953) (lf 1867876) (lf 62126769446953) (lf 62126769446953)) (lf 47833655337027) (lf 139103053717709)) (node (node (lf 6375858207) (lf 3178761) (lf 6375858207) (lf 6375858207)) (node (lf 34638307680295) (lf 138551351017536) (lf 34638307680295) (lf 34638307680295)) (lf 113813212455107) (lf 7181492323)) (node (node (lf 1026919682362613922) (lf 3522871) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 855786745484361882) (lf 12396716465226540220488) (lf 62129454243941))) (node (node (node (lf 1679517) (lf 139104127639757) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 3539303) (lf 3020251173) (lf 3020251173)) (lf 12953575601) (lf 51133398278219)) (node (node (lf 50031738740763) (lf 1859763) (lf 50031738740763) (lf 50031738740763)) (node (lf 1080969475564863656) (lf 128654135607336) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 118211393151171) (lf 6510338079)) (node (node (lf 1297089471455674396) (lf 3522835) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (lf 6241755211) (lf 1876069)) (node (node (lf 127004935774371) (lf 3178821) (lf 127004935774371) (lf 127004935774371)) (lf 68723570810909) (lf 5704933395) (lf 132506789404841))) (node (node (node (lf 1812127763) (lf 7584211047) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 3424627) (lf 15906218149) (lf 15906218149)) (lf 13624713411) (lf 122060489179290)) (node (node (lf 1286173) (lf 16980353213) (lf 1286173) (lf 1286173)) (node (lf 12550856883) (lf 102266795671606) (lf 12550856883) (lf 12550856883)) (lf 99135754527527676485877828) (lf 1008928926708908190)) (node (node (lf 11208532131) (lf 3178789) (lf 11208532131) (lf 11208532131)) (node (lf 12416639145) (lf 126458870415456) (lf 12416639145) (lf 12416639145)) (lf 15906480325) (lf 128108474179749)) (node (node (lf 31339370061863) (lf 3260747) (lf 31339370061863) (lf 31339370061863)) (lf 139100905971885) (lf 12544200348022960848916) (lf 61030211084331))) (node (node (node (lf 46732801122323) (lf 132507192058063) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 3383707) (lf 12819243183) (lf 12819243183)) (lf 112713432342723) (lf 68725718556749)) (node (node (lf 12684894365) (lf 138554573062336) (lf 12684894365) (lf 12684894365)) (node (lf 101716973740197) (lf 119859250413626) (lf 101716973740197) (lf 101716973740197)) (lf 128106595131529) (lf 12986944727638820388896)) (node (node (lf 55528894308389) (lf 3260715) (lf 55528894308389) (lf 55528894308389)) (lf 11584834533905444192282) (lf 16040730831) (lf 13208337187768711561254)) (node (node (lf 101716168319113) (lf 3539287) (lf 101716168319113) (lf 101716168319113)) (lf 4362592287) (lf 12617969311018801217558) (lf 129207851638955)))) (node (node (node (node (lf 1597587) (lf 68727060930605) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 3195235) (lf 129204227498147) (lf 129204227498147)) (lf 860289795624386718) (lf 14564384981)) (node (node (lf 118209782145171) (lf 16175194345) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 2064508) (lf 106114751783085) (lf 106114751783085)) (lf 56630687899719) (lf 9298167940976811344028)) (node (node (lf 14966595743) (lf 3195149) (lf 14966595743) (lf 14966595743)) (node (lf 11437260579666835947558) (lf 123158724870216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 30239321546787) (lf 3522875) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311931) (lf 123709085573321) (lf 62129454243881))) (node (node (node (lf 647199) (lf 139104127590605) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 3457387) (lf 7315267629) (lf 7315267629)) (lf 12953460897) (lf 12765570287955625000986)) (node (node (lf 102815008792731) (lf 1777849) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557187619) (lf 102266661453876) (lf 3557187619) (lf 3557187619)) (lf 963883583378350274) (lf 6376054863)) (node (node (lf 123156108132508) (lf 3277077) (lf 123156108132508) (lf 123156108132508)) (node (lf 855785096552431766) (lf 125358687682646) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315529805) (lf 13134568226422340206628)) (node (node (lf 100617059360931) (lf 3162439) (lf 100617059360931) (lf 100617059360931)) (lf 106115557187757) (lf 6107586627) (lf 16175145189))) (node (node (node (lf 5570256915) (lf 7584210991) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 3252619) (lf 3288719403) (lf 3288719403)) (lf 15235375299) (lf 68725987057755)) (node (node (lf 6241361947) (lf 25636487230) (lf 6241361947) (lf 6241361947)) (node (lf 12550824083) (lf 117659958689846) (lf 12550824083) (lf 12550824083)) (lf 119310502125765) (lf 53332690051161)) (node (node (lf 11476983971) (lf 3162407) (lf 11476983971) (lf 11476983971)) (node (lf 12953526441) (lf 126459138850916) (lf 12953526441) (lf 12953526441)) (lf 5436465227) (lf 1044961022799544484)) (node (node (lf 57728185999397) (lf 3342673) (lf 57728185999397) (lf 57728185999397)) (lf 9298023808194401697948) (lf 119311307415701) (lf 61030076801067))) (node (node (node (lf 1243039680132513813) (lf 1080995317913796814) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16040452267) (lf 3506559) (lf 16040452267) (lf 16040452267)) (lf 125907840311491) (lf 123709890978005)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (node (lf 103916265447589) (lf 128655343566906) (lf 103916265447589) (lf 103916265447589)) (lf 8560226109437932765320) (lf 15101321377)) (node (node (lf 95119098552483) (lf 3227955) (lf 95119098552483) (lf 95119098552483)) (lf 103916399648939) (lf 14966972615) (lf 128108608643239)) (node (node (lf 8560118009301034123428) (lf 3359067) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4228341807) (lf 122610110881943) (lf 1062978719843958954)))) (node (node (node (node (lf 17717329929) (lf 110016824868412175078228012) (lf 17717329929) (lf 17717329929)) (node (lf 129205167055019) (lf 3424613) (lf 129205167055019) (lf 129205167055019)) (lf 35738356162593) (lf 123709622493385)) (node (node (lf 117659959222418) (lf 16175177937) (lf 117659959222418) (lf 117659959222418)) (node (lf 106114751766697) (lf 105564391079976) (lf 106114751766697) (lf 106114751766697)) (lf 12027664488512367419458) (lf 53332690034775)) (node (node (lf 12819095703) (lf 3326221) (lf 12819095703) (lf 12819095703)) (node (lf 11437260579116744491030) (lf 131954818023496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129207314800843) (lf 15369789635)) (node (node (lf 56628540153895) (lf 3277119) (lf 56628540153895) (lf 56628540153895)) (lf 68723570860077) (lf 132506252353741) (lf 57731139051561))) (node (node (node (lf 1695903) (lf 8855504637150434525356) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 3309935) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 122610379350219)) (node (node (lf 120409073885339) (lf 68726792364093) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691405331) (lf 117659824472116) (lf 3691405331) (lf 3691405331)) (lf 1035945575865442498) (lf 123710025195727)) (node (node (lf 2617548835) (lf 3277079) (lf 2617548835) (lf 2617548835)) (node (lf 31339772813353) (lf 138552827412566) (lf 31339772813353) (lf 31339772813353)) (lf 14027432139) (lf 130307766132963)) (node (node (lf 819750800968704162) (lf 3375433) (lf 819750800968704162) (lf 819750800968704162)) (lf 139100906021045) (lf 48933972369429) (lf 15638241449))) (node (node (node (lf 12013707411) (lf 7449960527) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 3375485) (lf 3154468903) (lf 3154468903)) (lf 46734412128323) (lf 51133398294557)) (node (node (lf 4093878293) (lf 210014103650366) (lf 4093878293) (lf 4093878293)) (node (lf 33538661834789) (lf 126456051843126) (lf 33538661834789) (lf 33538661834789)) (lf 114912455614601) (lf 53332689952801)) (node (node (lf 15235113123) (lf 3375401) (lf 15235113123) (lf 15235113123)) (node (lf 34638710399019) (lf 128658296356966) (lf 34638710399019) (lf 34638710399019)) (lf 5302214727) (lf 57731273482279)) (node (node (lf 89464347826477860678565896) (lf 3424597) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1564735) (lf 118761551593620) (lf 131407546245347))) (node (node (node (lf 117110136348821) (lf 1974385) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 1490998) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377215173) (lf 121510733455565)) (node (node (lf 2214846487) (lf 3326211) (lf 2214846487) (lf 2214846487)) (node (lf 846777897163571364) (lf 116561118134336) (lf 846777897163571364) (lf 846777897163571364)) (lf 1663051) (lf 123709890896033)) (node (node (lf 125905692565667) (lf 3424565) (lf 125905692565667) (lf 125905692565667)) (lf 105015911276699) (lf 1712209) (lf 127008828350631)) (node (node (lf 8560118009301034107016) (lf 3277149) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96111964126363120197550110) (lf 122060287959190) (lf 68727060930667)))) (node (node (node (node (lf 630813) (lf 132507057873069) (lf 630813) (lf 630813)) (node (lf 1053944578930204834) (lf 3408231) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11806208974138999439392) (lf 1008925627905638600)) (node (node (lf 50029859676187) (lf 811091) (lf 50029859676187) (lf 50029859676187)) (node (lf 864788446912544936) (lf 119858042454056) (lf 864788446912544936) (lf 864788446912544936)) (lf 127007083520195) (lf 53332690001999)) (node (node (lf 1318945) (lf 3260687) (lf 1318945) (lf 1318945)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (lf 1053962173398221003) (lf 15504007331)) (node (node (lf 10847144907794660253730) (lf 3440961) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 68723839311925) (lf 1080987069898653896) (lf 128108608659657))) (node (node (node (lf 1543675923) (lf 1957999) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 3457393) (lf 11879686309) (lf 11879686309)) (lf 6644359235) (lf 122060556427466)) (node (node (lf 120409073868947) (lf 1711436585126035516) (lf 120409073868947) (lf 120409073868947)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (lf 48933703852103) (lf 122610245099727)) (node (node (lf 3422871587) (lf 3277083) (lf 3422871587) (lf 3422871587)) (node (lf 101717107974313) (lf 128657491050586) (lf 101717107974313) (lf 101717107974313)) (lf 14027432133) (lf 130307497681061)) (node (node (lf 1035927981531652258) (lf 3490121) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115557138589) (lf 51132995510293) (lf 15638012073))) (node (node (node (lf 801725406134829203) (lf 110620845065368920025317422) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7449468967) (lf 3473789) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 68725987057749)) (node (node (lf 10537361557) (lf 16980517057) (lf 10537361557) (lf 10537361557)) (node (lf 11363464596172608782356) (lf 105565599039546) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107132035269) (lf 12986944728738600517712)) (node (node (lf 55528088969251) (lf 3522857) (lf 55528088969251) (lf 55528088969251)) (node (lf 11584834534455804051498) (lf 138554169589866) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 7449862223) (lf 61029808365607)) (node (node (lf 128104447402149) (lf 3408215) (lf 128104447402149) (lf 128104447402149)) (lf 35738356211759) (lf 48934106488855) (lf 130307900137643))) (node (node (node (lf 116560313417877) (lf 62129856913489) (lf 116560313417877) (lf 116560313417877)) (node (lf 62126769446959) (lf 1736788) (lf 62126769446959) (lf 62126769446959)) (lf 1026937276696404162) (lf 139103053766813)) (node (node (lf 4228112411) (lf 3482023) (lf 4228112411) (lf 4228112411)) (node (lf 846777897163456660) (lf 125357211287616) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979639883) (lf 6913040483)) (node (node (lf 125906229469349) (lf 3359031) (lf 125906229469349) (lf 125906229469349)) (lf 855787295844221098) (lf 62127843418185) (lf 1044962122311188646)) (node (node (lf 58827831877675) (lf 3375457) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372719) (lf 1777753) (lf 59930565189709))))) (node (node (node (node (node (lf 548883) (lf 62129722662989) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 3514795) (lf 102816082665643) (lf 102816082665643)) (lf 864796144299327646) (lf 1549287205854937160)) (node (node (lf 1252047977422446610) (lf 13577312605488242360368) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11215908654132681343016) (lf 1884262) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 56629748359235) (lf 139103053717661)) (node (node (lf 10805829787) (lf 3211529) (lf 10805829787) (lf 10805829787)) (node (lf 34638307680279) (lf 116561655005256) (lf 34638307680279) (lf 34638307680279)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 1026919682631049378) (lf 3359035) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1548349) (lf 12396716473473078771788) (lf 57731273498697))) (node (node (node (lf 1679533) (lf 139104127639725) (lf 1679533) (lf 1679533)) (node (lf 7315234859) (lf 3359083) (lf 7315234859) (lf 7315234859)) (lf 12953559225) (lf 51133398278171)) (node (node (lf 50031738707987) (lf 1851570) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466419) (lf 131952670539816) (lf 1466419) (lf 1466419)) (lf 127007486173379) (lf 6376087639)) (node (node (lf 106113677910173) (lf 3178773) (lf 106113677910173) (lf 106113677910173)) (node (lf 855785096552530086) (lf 138552693194836) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315497035) (lf 59930162520133)) (node (node (lf 100617059377319) (lf 3195205) (lf 100617059377319) (lf 100617059377319)) (lf 95507501207548606221221916) (lf 6107619411) (lf 15638257865))) (node (node (node (lf 3422740499) (lf 62129856897103) (lf 3422740499) (lf 3422740499)) (node (lf 15906349229) (lf 3473779) (lf 15906349229) (lf 15906349229)) (lf 15235326147) (lf 1810525)) (node (node (lf 2214830107) (lf 139104060407996) (lf 2214830107) (lf 2214830107)) (node (lf 12282388643) (lf 105565330604086) (lf 12282388643) (lf 12282388643)) (lf 99135754527527676485877768) (lf 1008928926440472734)) (node (node (lf 11476967587) (lf 3227941) (lf 11476967587) (lf 11476967587)) (node (lf 106115288703145) (lf 128657893703776) (lf 106115288703145) (lf 106115288703145)) (lf 15906611405) (lf 130307497435301)) (node (node (lf 31339370061861) (lf 3342667) (lf 31339370061861) (lf 31339370061861)) (lf 139100905971869) (lf 12544200349672429617172) (lf 59930565173323))) (node (node (node (lf 46732801187861) (lf 132507192058031) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 3408255) (lf 16040468655) (lf 16040468655)) (lf 117111478853827) (lf 68725718556701)) (node (node (lf 14832378013) (lf 3162371) (lf 14832378013) (lf 14832378013)) (node (lf 101716973740181) (lf 123157785346106) (lf 101716973740181) (lf 101716973740181)) (lf 119311039013001) (lf 15101321437)) (node (node (lf 55528894341157) (lf 3309867) (lf 55528894341157) (lf 55528894341157)) (lf 105016045559987) (lf 13893198023) (lf 13208364209916567142438)) (node (node (lf 128105521160357) (lf 3178841) (lf 128105521160357) (lf 128105521160357)) (lf 34638576148527) (lf 12617996333166656798742) (lf 1071986469458690250)))) (node (node (node (node (lf 1597603) (lf 68726792429645) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 3228003) (lf 129205167038635) (lf 129205167038635)) (lf 1581121) (lf 123709622509769)) (node (node (lf 118209782210711) (lf 16175194321) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 98967321215016) (lf 132503030849709) (lf 132503030849709)) (lf 47834057990211) (lf 9298167940976811278492)) (node (node (lf 10671579287) (lf 3244301) (lf 10671579287) (lf 10671579287)) (node (lf 11437260579666835947542) (lf 125357748158536) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129207314784459) (lf 106993846205060452603936802)) (node (node (lf 56627600613411) (lf 3178813) (lf 56627600613411) (lf 56627600613411)) (lf 33539064504365) (lf 132505178595529) (lf 57731273269289))) (node (node (node (lf 647215) (lf 139104127590573) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 3309933) (lf 4094009381) (lf 4094009381)) (lf 7121298999747529801888) (lf 12765570287955624935450)) (node (node (lf 120407194837147) (lf 15638143161) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187603) (lf 105565196386356) (lf 3557187603) (lf 3557187603)) (lf 1035941177416278210) (lf 6376054815)) (node (node (lf 123158188531870) (lf 3162391) (lf 123158188531870) (lf 123158188531870)) (node (lf 855784546461073558) (lf 126458199326806) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241755205) (lf 13134550210374361710628)) (node (node (lf 127005338427555) (lf 3211591) (lf 127005338427555) (lf 127005338427555)) (lf 106115557187741) (lf 6107586579) (lf 132506789388489))) (node (node (node (lf 82814444134824463330082835) (lf 7449960551) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 3449251) (lf 3288719399) (lf 3288719399)) (lf 1017924579749298371) (lf 53332555816989)) (node (node (lf 2214830101) (lf 25636356158) (lf 2214830101) (lf 2214830101)) (node (lf 6863008549520194945170) (lf 119858981978166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 128106595147973) (lf 53332690051153)) (node (node (lf 12013854883) (lf 3211559) (lf 12013854883) (lf 12013854883)) (node (lf 864792845495992488) (lf 128658162139236) (lf 864792845495992488) (lf 864792845495992488)) (lf 5436465223) (lf 1062975421309026468)) (node (node (lf 89462576903014139050622984) (lf 3342675) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808194401632412) (lf 121510330671253) (lf 13355938164705535475786))) (node (node (node (lf 99516339626131) (lf 1080995317913796782) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 3539327) (lf 12819226791) (lf 12819226791)) (lf 125908377182403) (lf 123709890977997)) (node (node (lf 8117414157133615939732) (lf 3227907) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916265447573) (lf 131953878499386) (lf 103916265447573) (lf 103916265447573)) (lf 8560262138234951729288) (lf 15101305049)) (node (node (lf 99517145063587) (lf 3277107) (lf 99517145063587) (lf 99517145063587)) (lf 103916399648923) (lf 16040714439) (lf 131407277777095)) (node (node (lf 8560081976655523119240) (lf 3391835) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4228341791) (lf 119311441649815) (lf 1071985919098699946)))) (node (node (node (node (lf 1376393) (lf 132507057873125) (lf 1376393) (lf 1376393)) (node (lf 129205167022243) (lf 3457381) (lf 129205167022243) (lf 129205167022243)) (lf 11806208975238779568176) (lf 15101272277)) (node (node (lf 117659959279767) (lf 16175145169) (lf 117659959279767) (lf 117659959279767)) (node (lf 132503030833321) (lf 109962437656616) (lf 132503030833321) (lf 132503030833321)) (lf 12027736546106405347394) (lf 53332690034767)) (node (node (lf 14966579351) (lf 3162383) (lf 14966579351) (lf 14966579351)) (node (lf 101717107957911) (lf 138551887888456) (lf 101717107957911) (lf 101717107957911)) (lf 129207314768067) (lf 15369789603)) (node (node (lf 56628540137507) (lf 3350935) (lf 56628540137507) (lf 56628540137507)) (lf 68723570860061) (lf 1080978823360118984) (lf 62129453998121))) (node (node (node (lf 1695919) (lf 9298240007368015970476) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 3375473) (lf 11611234469) (lf 11611234469)) (lf 6644342851) (lf 122610379350171)) (node (node (lf 102815008776339) (lf 208915598770268) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959840803) (lf 119858847760436) (lf 3959840803) (lf 3959840803)) (lf 1646665) (lf 123710025195679)) (node (node (lf 2885984291) (lf 3162395) (lf 2885984291) (lf 2885984291)) (node (lf 35737953558569) (lf 123159932829786) (lf 35737953558569) (lf 35737953558569)) (lf 13758980293) (lf 128108474425541)) (node (node (lf 1035923583082487970) (lf 3408201) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 139100906021037) (lf 51132995624981) (lf 128108474212521))) (node (node (node (lf 10403111059) (lf 7449960495) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 3391869) (lf 4228243499) (lf 4228243499)) (lf 55531042021443) (lf 68725718605901)) (node (node (lf 6241361941) (lf 2072817) (lf 6241361941) (lf 6241361941)) (node (lf 33538661834773) (lf 128655075131446) (lf 33538661834773) (lf 33538661834773)) (lf 128107668906183) (lf 53332555800657)) (node (node (lf 8338730055520019054755) (lf 3408169) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 33539064487979) (lf 131956831289446) (lf 33539064487979) (lf 33539064487979)) (lf 7449731147) (lf 61029942616135)) (node (node (lf 97318121824421) (lf 3473749) (lf 97318121824421) (lf 97318121824421)) (lf 35738356244535) (lf 120960574849172) (lf 131407546245323))) (node (node (node (lf 98966516703378) (lf 62129856946281) (lf 98966516703378) (lf 98966516703378)) (node (lf 1450033) (lf 1523770) (lf 1450033) (lf 1450033)) (lf 125908377247941) (lf 139103053766869)) (node (node (lf 4228128799) (lf 3350935) (lf 4228128799) (lf 4228128799)) (node (lf 846777897163571348) (lf 117660629778496) (lf 846777897163571348) (lf 846777897163571348)) (lf 50032947060803) (lf 15101304993)) (node (node (lf 125906229436579) (lf 3473717) (lf 125906229436579) (lf 125906229436579)) (lf 105015911211163) (lf 53331750412361) (lf 131407143297191)) (node (node (lf 1400875) (lf 3342685) (lf 1400875) (lf 1400875)) (lf 106115691405495) (lf 118761685827734) (lf 62129722712141)))) (node (node (node (node (lf 630829) (lf 139104127639781) (lf 630829) (lf 630829)) (node (lf 1053944579064422562) (lf 3424615) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421881) (lf 1794139)) (node (node (lf 32437539397651) (lf 811059) (lf 32437539397651) (lf 32437539397651)) (node (lf 1080961229026328744) (lf 123156577386536) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 118211393167559) (lf 6510338135)) (node (node (lf 53330676293663) (lf 3293455) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015642841255) (lf 125358553464916) (lf 105015642841255) (lf 105015642841255)) (lf 1679437) (lf 15772442819)) (node (node (lf 10847144912193109418018) (lf 3522881) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 68723839311917) (lf 5839167571) (lf 128108608659625))) (node (node (node (lf 1812111379) (lf 62129856929895) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 3482023) (lf 12685025453) (lf 12685025453)) (lf 6644392003) (lf 122060556427418)) (node (node (lf 837756402579759250) (lf 1711436585126035516) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550840499) (lf 128654940913716) (lf 12550840499) (lf 12550840499)) (lf 48933703852101) (lf 122610245099679)) (node (node (lf 6644097059) (lf 3178785) (lf 6644097059) (lf 6644097059)) (node (lf 12416639157) (lf 131956025983066) (lf 12416639157) (lf 12416639157)) (lf 14832771277) (lf 125909316706469)) (node (node (lf 1384489) (lf 3162443) (lf 1384489) (lf 1384489)) (lf 139101174472885) (lf 12544200349672429731908) (lf 8855486620552901755048))) (node (node (node (lf 1220629) (lf 132507192090855) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 3506557) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 53332555767837)) (node (node (lf 12684861595) (lf 1974497) (lf 12684861595) (lf 12684861595)) (node (lf 11363446580124630417428) (lf 109963645616186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 114912455598217) (lf 12986944728738600517664)) (node (node (lf 55528894275619) (lf 3162411) (lf 55528894275619) (lf 55528894275619)) (node (lf 11584834534455804051482) (lf 138554572243056) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14027448523) (lf 56631493189671)) (node (node (lf 101716705222823) (lf 3424599) (lf 101716705222823) (lf 101716705222823)) (lf 35738356211743) (lf 52232641470487) (lf 131407411962059))) (node (node (node (lf 1237015) (lf 62129722695729) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 1753174) (lf 35737416605737) (lf 35737416605737)) (lf 1026937276964839618) (lf 123709890928845)) (node (node (lf 6375596059) (lf 3514795) (lf 6375596059) (lf 6375596059)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (lf 58829979607107) (lf 7181475939)) (node (node (lf 125906229502117) (lf 3408183) (lf 125906229502117) (lf 125906229502117)) (lf 855787295844221082) (lf 62128917192781) (lf 1071984270166769830)) (node (node (lf 58827831894059) (lf 3408225) (lf 58827831894059) (lf 58827831894059)) (lf 106115691372703) (lf 53332287348821) (lf 59930565189677))))) (node (node (node (node (node (lf 141841429446674) (lf 62129722662957) (lf 141841429446674) (lf 141841429446674)) (node (lf 129204361732267) (lf 3539297) (lf 129204361732267) (lf 129204361732267)) (lf 864796144299262110) (lf 123709622509781)) (node (node (lf 100615985488019) (lf 13577312604388730732592) (lf 100615985488019) (lf 100615985488019)) (node (lf 11216124826914795126824) (lf 1917034) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 47834058006599) (lf 9298167940976811344076)) (node (node (lf 10805829783) (lf 3227913) (lf 10805829783) (lf 10805829783)) (node (lf 30239992635415) (lf 117661166649416) (lf 30239992635415) (lf 30239992635415)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 1026919682631073957) (lf 3391803) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738222026805) (lf 114912858317001) (lf 57731273498665))) (node (node (node (lf 13691617436) (lf 132507057823949) (lf 13691617436) (lf 13691617436)) (node (lf 3288703013) (lf 3391851) (lf 3288703013) (lf 3288703013)) (lf 12953559217) (lf 52232909905995)) (node (node (lf 10404224882845128286226) (lf 1908953) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691421747) (lf 138549740404776) (lf 3691421747) (lf 3691421747)) (lf 127008023044291) (lf 6376087631)) (node (node (lf 123705863954589) (lf 3195157) (lf 123705863954589) (lf 123705863954589)) (node (lf 855785096552530070) (lf 119861129461846) (lf 855785096552530070) (lf 855785096552530070)) (lf 5436448837) (lf 59930162520101)) (node (node (lf 127005338443943) (lf 3227973) (lf 127005338443943) (lf 127005338443943)) (lf 95509714830349899919622172) (lf 5839151171) (lf 15638257833))) (node (node (node (lf 5570224147) (lf 62129856897071) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 3506547) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624729795) (lf 53332555817045)) (node (node (lf 1946378261) (lf 7449862207) (lf 1946378261) (lf 1946378261)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (lf 99135754527527676485861384) (lf 1004422578034032798)) (node (node (lf 12013838499) (lf 3309861) (lf 12013838499) (lf 12013838499)) (node (lf 12953526453) (lf 131956428636256) (lf 12953526453) (lf 12953526453)) (lf 8707854109071898132676) (lf 1062977070778040516)) (node (node (lf 26940786647049) (lf 3178833) (lf 26940786647049) (lf 26940786647049)) (lf 7084401006900703232156) (lf 121510599237829) (lf 59930565173291))) (node (node (node (lf 1243022086335799314) (lf 131407411994831) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 11745452199) (lf 3441023) (lf 11745452199) (lf 11745452199)) (lf 125907571876035) (lf 105180088500219139439820828)) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (node (lf 103915996995733) (lf 125356808634426) (lf 103915996995733) (lf 103915996995733)) (lf 8560262142083443769540) (lf 15101321433)) (node (node (lf 10773132750418941878306) (lf 3178801) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105016045559979) (lf 14966972619) (lf 13208364209366475784230)) (node (node (lf 101716705222793) (lf 3277145) (lf 101716705222793) (lf 101716705222793)) (lf 34638576148511) (lf 12617996332616565440534) (lf 1071986469458690218)))) (node (node (node (node (lf 13020446866) (lf 68726792429613) (lf 13020446866) (lf 13020446866)) (node (lf 102816082649251) (lf 3375461) (lf 102816082649251) (lf 102816082649251)) (lf 35738356260913) (lf 15101272279)) (node (node (lf 100066162565266) (lf 16175194289) (lf 100066162565266) (lf 100066162565266)) (node (lf 106114751783081) (lf 100066832859176) (lf 106114751783081) (lf 106114751783081)) (lf 56630687883331) (lf 9298167940976408625308)) (node (node (lf 12819095707) (lf 3260685) (lf 12819095707) (lf 12819095707)) (node (lf 11437233557518980268054) (lf 126457259802696) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410416439491) (lf 15504023779)) (node (node (lf 30239724216359) (lf 3277117) (lf 30239724216359) (lf 30239724216359)) (lf 33539064504349) (lf 123709085556937) (lf 62129454227529))) (node (node (node (lf 148439304618014) (lf 9298240007368016167116) (lf 148439304618014) (lf 148439304618014)) (node (lf 7315234853) (lf 3342701) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 12765561280206010400794)) (node (node (lf 102814874558611) (lf 15571026104) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959873587) (lf 109963242962996) (lf 3959873587) (lf 3959873587)) (lf 1035945575462789314) (lf 105784551419033653416149022)) (node (node (lf 123158188531868) (lf 3211543) (lf 123158188531868) (lf 123158188531868)) (node (lf 1515577) (lf 128657222615126) (lf 1515577) (lf 1515577)) (lf 7315497029) (lf 13134568224772871192612)) (node (node (lf 127005875298467) (lf 3227975) (lf 127005875298467) (lf 127005875298467)) (lf 103916399665325) (lf 102157552558725185994768402) (lf 132506789388457))) (node (node (node (lf 10134659219) (lf 61030076833871) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 3187075) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 51133398294605)) (node (node (lf 4093911069) (lf 210014103650366) (lf 4093911069) (lf 4093911069)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (lf 110514274869385) (lf 53332690051105)) (node (node (lf 15235080355) (lf 3227943) (lf 15235080355) (lf 15235080355)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (lf 6376005711) (lf 1062977070777794724)) (node (node (lf 89464347826477860678582308) (lf 3375445) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298010295745849426076) (lf 120960776315076) (lf 13355938164705535475754))) (node (node (node (lf 117108525670547) (lf 1080995317913600174) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 1376296) (lf 16040452263) (lf 16040452263)) (lf 117111747322053) (lf 139103322218715)) (node (node (lf 1302559) (lf 3260675) (lf 1302559) (lf 1302559)) (node (lf 101716973625493) (lf 138550948364346) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443769480) (lf 123709890961569)) (node (node (lf 125905424130211) (lf 3375413) (lf 125905424130211) (lf 125905424130211)) (lf 103916399583387) (lf 16040845519) (lf 131407277777063)) (node (node (lf 8560118005452542083208) (lf 3440987) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4228309039) (lf 122609976533143) (lf 1941613)))) (node (node (node (node (lf 1638537) (lf 139104396091627) (lf 1638537) (lf 1638537)) (node (lf 837765199746654370) (lf 3539301) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208975238779568160) (lf 14564368585)) (node (node (lf 963870386419851410) (lf 16175145137) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 132504104607917) (lf 116559507521576) (lf 132504104607917) (lf 132504104607917)) (lf 113812943986883) (lf 6510338139)) (node (node (lf 14966841503) (lf 3211535) (lf 14966841503) (lf 14966841503)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (lf 981897982156300482) (lf 15772475619)) (node (node (lf 56628540203047) (lf 3375425) (lf 56628540203047) (lf 56628540203047)) (lf 35738221977645) (lf 1080987069898670284) (lf 132506789404901))) (node (node (node (lf 13825851550) (lf 9298226494919463764140) (lf 13825851550) (lf 13825851550)) (node (lf 12684992683) (lf 3408241) (lf 12684992683) (lf 12684992683)) (lf 5033746499) (lf 121510733373595)) (node (node (lf 120407194820755) (lf 208915598770236) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959840787) (lf 123157382692916) (lf 3959840787) (lf 3959840787)) (lf 44535120453701) (lf 123710025162959)) (node (node (lf 6644080675) (lf 3195163) (lf 6644080675) (lf 6644080675)) (node (lf 35737953542185) (lf 125358956118106) (lf 35737953542185) (lf 35737953542185)) (lf 14832738507) (lf 128108474425509)) (node (node (lf 1035927981128999074) (lf 3424585) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 139100906021021) (lf 46734814781461) (lf 16175145161))) (node (node (node (lf 12013723795) (lf 7449927759) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 3416479) (lf 7449468971) (lf 7449468971)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 6241624093) (lf 2072801) (lf 6241624093) (lf 6241624093)) (node (lf 33538661720085) (lf 131953610063926) (lf 33538661720085) (lf 33538661720085)) (lf 119310502125705) (lf 53332555800609)) (node (node (lf 1351717) (lf 3424553) (lf 1351717) (lf 1351717)) (node (lf 33539064487963) (lf 138553901154406) (lf 33539064487963) (lf 33539064487963)) (lf 6375989319) (lf 57731273252903)) (node (node (lf 101716168335525) (lf 3490133) (lf 101716168335525) (lf 101716168335525)) (lf 35738356244511) (lf 990910679573102740) (lf 131407546245291))) (node (node (node (lf 116558702747794) (lf 62129856946257) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737416622121) (lf 1572928) (lf 35737416622121) (lf 35737416622121)) (lf 954875284611965122) (lf 121510733455517)) (node (node (lf 6375612447) (lf 3416479) (lf 6375612447) (lf 6375612447)) (node (lf 828761849185206420) (lf 119859653066816) (lf 828761849185206420) (lf 828761849185206420)) (lf 58829040083011) (lf 8302034753247350751392)) (node (node (lf 99517413531813) (lf 3506485) (lf 99517413531813) (lf 99517413531813)) (lf 102816351084699) (lf 62128917192783) (lf 1071984270166999238)) (node (node (lf 32438747504683) (lf 3318163) (lf 32438747504683) (lf 32438747504683)) (lf 106115691405487) (lf 999917878962077846) (lf 62129722712109)))) (node (node (node (node (lf 147339658756124) (lf 130307900350669) (lf 147339658756124) (lf 147339658756124)) (node (lf 1417261) (lf 3457383) (lf 1417261) (lf 1417261)) (lf 12953575613) (lf 52233044189259)) (node (node (lf 50029725442067) (lf 679987) (lf 50029725442067) (lf 50029725442067)) (node (lf 1080969475564880044) (lf 125355600674856) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 127007486189767) (lf 53332690001951)) (node (node (lf 53330676293661) (lf 3326223) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015642841239) (lf 126458065109076) (lf 105015642841239) (lf 105015642841239)) (lf 5436448843) (lf 15772442787)) (node (node (lf 96218610196643) (lf 3547567) (lf 96218610196643) (lf 96218610196643)) (lf 68723839311901) (lf 6107603027) (lf 16175145191))) (node (node (node (lf 3422724115) (lf 7584211051) (lf 3422724115) (lf 3422724115)) (node (lf 15906250925) (lf 3359091) (lf 15906250925) (lf 15906250925)) (lf 97322144410151951708749891) (lf 999920078253801626)) (node (node (lf 981871590655615122) (lf 16980484317) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (lf 57729796874309) (lf 1008928926708973774)) (node (node (lf 3422904355) (lf 3211553) (lf 3422904355) (lf 3422904355)) (node (lf 106115288719529) (lf 138553095848026) (lf 106115288719529) (lf 106115288719529)) (lf 15906513101) (lf 130307766132933)) (node (node (lf 26940786663461) (lf 3195211) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472877) (lf 12544200349672429731860) (lf 1925227))) (node (node (node (lf 29139004465171) (lf 132507192090831) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 3539325) (lf 11879702699) (lf 11879702699)) (lf 11953868503918762827842) (lf 68725987057741)) (node (node (lf 14832345243) (lf 1974465) (lf 14832345243) (lf 14832345243)) (node (lf 11363464594523139899412) (lf 116560715481146) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 128107668906181) (lf 12986944728738600452128)) (node (node (lf 29140078370853) (lf 3195179) (lf 29140078370853) (lf 29140078370853)) (lf 11584834534455803985946) (lf 14027448519) (lf 13208364209916567371846)) (node (node (lf 101716168335497) (lf 3473751) (lf 101716168335497) (lf 101716168335497)) (lf 4362592311) (lf 12617996333166656897094) (lf 131407411962027))) (node (node (node (lf 47832446984211) (lf 13577312605488510992464) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695672361) (lf 1785946) (lf 62125695672361) (lf 62125695672361)) (lf 1026937276964864197) (lf 139103322218709)) (node (node (lf 4228112407) (lf 3547567) (lf 4228112407) (lf 4228112407)) (node (lf 34638441930775) (lf 128655746220096) (lf 34638441930775) (lf 34638441930775)) (lf 12175256455500821782594) (lf 6778806339)) (node (node (lf 810742502202319010) (lf 3424567) (lf 810742502202319010) (lf 810742502202319010)) (lf 855787295844155546) (lf 62128917192777) (lf 1071983720075411622)) (node (node (lf 58827831861283) (lf 3440993) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309487) (lf 48934106603593) (lf 68726792478797))))) (node (node (node (node (node (lf 1335443) (lf 68727060930637) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 3162467) (lf 102815948431523) (lf 102815948431523)) (lf 864796144030826654) (lf 119311441764553)) (node (node (lf 118208171532435) (lf 16175194349) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 1966192) (lf 97318524526761) (lf 97318524526761)) (lf 56630151028807) (lf 8265136760400524181660)) (node (node (lf 12819112095) (lf 3178765) (lf 12819112095) (lf 12819112095)) (node (lf 93694038668630720082395158) (lf 119860189937736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 1368103) (lf 3440955) (lf 1368103) (lf 1368103)) (lf 35738222026797) (lf 132505178595533) (lf 62129454243913))) (node (node (node (lf 385055) (lf 132507057823917) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 3441003) (lf 4094042157) (lf 4094042157)) (lf 12953559201) (lf 12765570287955625001034)) (node (node (lf 10404368998033204142098) (lf 1908921) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959857203) (lf 100067638165556) (lf 3959857203) (lf 3959857203)) (lf 127008023109831) (lf 6376087583)) (node (node (lf 105563922088092) (lf 3227925) (lf 105563922088092) (lf 105563922088092)) (node (lf 828762948696850582) (lf 123159664394326) (lf 828762948696850582) (lf 828762948696850582)) (lf 6241787981) (lf 13134568226422340206660)) (node (node (lf 127005875314855) (lf 3342661) (lf 127005875314855) (lf 127005875314855)) (lf 106115557187765) (lf 5839151123) (lf 128108608430249))) (node (node (node (lf 3422773267) (lf 7584211023) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 3539315) (lf 1433647) (lf 1433647)) (lf 15235342531) (lf 53332555817037)) (node (node (lf 4093878299) (lf 25636487262) (lf 4093878299) (lf 4093878299)) (node (lf 12550824099) (lf 116560447045686) (lf 12550824099) (lf 12550824099)) (lf 114912455614661) (lf 1843297)) (node (node (lf 15235063971) (lf 3326245) (lf 15235063971) (lf 15235063971)) (node (lf 12416622761) (lf 138553498501216) (lf 12416622761) (lf 12416622761)) (lf 1695823) (lf 1062977070778040484)) (node (node (lf 31338833158153) (lf 3211601) (lf 31338833158153) (lf 31338833158153)) (lf 9298023808194401697964) (lf 121510599237781) (lf 61030076801099))) (node (node (node (lf 1243039678521843730) (lf 131407411994799) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12819226795) (lf 3473791) (lf 12819226795) (lf 12819226795)) (lf 117111747289283) (lf 105181121531399715726917660)) (node (node (lf 14832345237) (lf 3195139) (lf 14832345237) (lf 14832345237)) (node (lf 99517816152213) (lf 126456320278586) (lf 99517816152213) (lf 99517816152213)) (lf 7969930299079227113608) (lf 15101321425)) (node (node (lf 10773348923201055662114) (lf 3211569) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 105016045559963) (lf 16040714443) (lf 128108608643271)) (node (node (lf 6789194545579406164104) (lf 3342681) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228341815) (lf 122610110881991) (lf 1071986469458493610)))) (node (node (node (node (lf 17717067785) (lf 110016382146554406048989228) (lf 17717067785) (lf 17717067785)) (node (lf 129204361715875) (lf 3391845) (lf 129204361715875) (lf 129204361715875)) (lf 35738356260897) (lf 14564384969)) (node (node (lf 117658348609682) (lf 16175177961) (lf 117658348609682) (lf 117658348609682)) (node (lf 132503030849705) (lf 102265856147496) (lf 132503030849705) (lf 132503030849705)) (lf 56630687948871) (lf 1826911)) (node (node (lf 14966579355) (lf 3293453) (lf 14966579355) (lf 14966579355)) (node (lf 11437260579666835849238) (lf 128656283091016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206509461699) (lf 15772459235)) (node (node (lf 56628003282983) (lf 3162431) (lf 56628003282983) (lf 56628003282983)) (lf 68723570860085) (lf 132505178579145) (lf 62129454227497))) (node (node (node (lf 1433759) (lf 9298240007368016167084) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 3285391) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 12765570287405265141786)) (node (node (lf 120407060603027) (lf 2072701) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691405347) (lf 116560312827956) (lf 3691405347) (lf 3691405347)) (lf 1035945575865450695) (lf 123710025195735)) (node (node (lf 1335331) (lf 3227927) (lf 1335331) (lf 1335331)) (node (lf 35737953558581) (lf 131955757547606) (lf 35737953558581) (lf 35737953558581)) (lf 7315628109) (lf 13134568226422339960868)) (node (node (lf 127005875364007) (lf 3342663) (lf 127005875364007) (lf 127005875364007)) (lf 103916399665309) (lf 1744981) (lf 15638241481))) (node (node (node (lf 10403094675) (lf 61030076833839) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 3219847) (lf 7449485359) (lf 7449485359)) (lf 46734143692867) (lf 68725718605909)) (node (node (lf 6241394717) (lf 210014103650366) (lf 6241394717) (lf 6241394717)) (node (lf 31339638579237) (lf 125356540198966) (lf 31339638579237) (lf 31339638579237)) (lf 119311039013063) (lf 53332690018385)) (node (node (lf 12013887651) (lf 3309863) (lf 12013887651) (lf 12013887651)) (node (lf 34638710399027) (lf 138553766936676) (lf 34638710399027) (lf 34638710399027)) (lf 7449747535) (lf 1892455)) (node (node (lf 89464347790445215167578120) (lf 3391829) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9298023808193998979228) (lf 120960776315028) (lf 13355938164155175485482))) (node (node (node (lf 117110136283283) (lf 1080995317645164718) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 1474612) (lf 16040583343) (lf 16040583343)) (lf 125907840344261) (lf 123709890977949)) (node (node (lf 2214846491) (lf 3293443) (lf 2214846491) (lf 2214846491)) (node (lf 103915996881045) (lf 109964048269376) (lf 103915996881045) (lf 103915996881045)) (lf 8560262142083443753096) (lf 15101305041)) (node (node (lf 99517413499043) (lf 3391797) (lf 99517413499043) (lf 99517413499043)) (lf 105015911276715) (lf 8781650092566125297862) (lf 128108608413863)) (node (node (lf 8560118009301034123400) (lf 3490139) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4228309023) (lf 122060287959238) (lf 62129722712165)))) (node (node (node (node (lf 368669) (lf 132507057873101) (lf 368669) (lf 368669)) (node (lf 1053937981860438178) (lf 3359079) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208975238511067168) (lf 15101272265)) (node (node (lf 1269787) (lf 8892402629997261095088) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 117659019165736) (lf 132504104607913) (lf 132504104607913)) (lf 118210990497987) (lf 53332690034719)) (node (node (lf 8191210140627843104918) (lf 3244303) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015777091735) (lf 119860995244116) (lf 105015777091735) (lf 105015777091735)) (lf 1053955576194228418) (lf 15504007363)) (node (node (lf 10846928735012546469922) (lf 3408193) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 35738221977629) (lf 1080987069898670280) (lf 15638257893))) (node (node (node (lf 1204243) (lf 9298240007367613317292) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 3441009) (lf 15906218155) (lf 15906218155)) (lf 5570617411) (lf 122610245001371)) (node (node (lf 120409073901723) (lf 208915598639164) (lf 120409073901723) (lf 120409073901723)) (node (lf 92484965266054652776169490) (lf 125356405981236) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 48933166964805) (lf 123710025162911)) (node (node (lf 2886000675) (lf 3244315) (lf 2886000675) (lf 2886000675)) (node (lf 106115288719541) (lf 126458467762266) (lf 106115288719541) (lf 106115288719541)) (lf 15906480331) (lf 130307497681093)) (node (node (lf 1035927981531660455) (lf 3457353) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115557138605) (lf 51133264076821) (lf 16175145129))) (node (node (node (lf 12013756563) (lf 7449927727) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 3441021) (lf 4228243495) (lf 4228243495)) (lf 55530505183301) (lf 53332555767885)) (node (node (lf 10805813403) (lf 2072769) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608782372) (lf 138550679928886) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 119311039013061) (lf 53332555735073)) (node (node (lf 29139809902627) (lf 3457321) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638576115739) (lf 131957099724906) (lf 34638576115739) (lf 34638576115739)) (lf 7449731143) (lf 61029808365639)) (node (node (lf 92919941079177) (lf 3359063) (lf 92919941079177) (lf 92919941079177)) (lf 4362592315) (lf 1761367) (lf 130307900334251))) (node (node (node (lf 116560313360530) (lf 62129856946225) (lf 116560313360530) (lf 116560313360530)) (node (lf 62125695688745) (lf 1638472) (lf 62125695688745) (lf 62125695688745)) (lf 1026932878649893058) (lf 139103053766861)) (node (node (lf 2080595991) (lf 3449251) (lf 2080595991) (lf 2080595991)) (node (lf 846776247694688404) (lf 123158187999296) (lf 846776247694688404) (lf 846776247694688404)) (lf 58829979623499) (lf 1859683)) (node (node (lf 125905692598437) (lf 3522869) (lf 125905692598437) (lf 125905692598437)) (lf 7010609527555859234970) (lf 53331750395977) (lf 1071984270166999206)) (node (node (lf 32438613270563) (lf 3342687) (lf 32438613270563) (lf 32438613270563)) (lf 106115691405471) (lf 122060220711062) (lf 68726792478821)))) (node (node (node (node (lf 1417373) (lf 130307900350637) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 3506535) (lf 3288703019) (lf 3288703019)) (lf 12953575609) (lf 52233044189211)) (node (node (lf 50031738724379) (lf 203416228479026) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080969475564880040) (lf 126455112319016) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 127008023060679) (lf 6510338127)) (node (node (lf 1297071879269629980) (lf 3424531) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 100617327796375) (lf 128657088397396) (lf 100617327796375) (lf 100617327796375)) (lf 5167996997) (lf 8634112179769926238370)) (node (node (lf 100616656707747) (lf 3391811) (lf 100616656707747) (lf 100616656707747)) (lf 68723570810925) (lf 5704933443) (lf 132506789404873))) (node (node (node (lf 5570207763) (lf 62129856929839) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 3391859) (lf 12684992677) (lf 12684992677)) (lf 13356277955) (lf 120960977551514)) (node (node (lf 981886983818403986) (lf 16980484285) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (lf 44535120437257) (lf 1008928926708973726)) (node (node (lf 6644129827) (lf 3277089) (lf 6644129827) (lf 6644129827)) (node (lf 12953526455) (lf 125359358771296) (lf 12953526455) (lf 12953526455)) (lf 14832738501) (lf 130307766132901)) (node (node (lf 31338833174565) (lf 3244363) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472861) (lf 12544182333624451366932) (lf 61030211084363))) (node (node (node (lf 46731190509587) (lf 132507192090799) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 3359103) (lf 11879702695) (lf 11879702695)) (lf 11953940561512800755778) (lf 68725987057693)) (node (node (lf 10805813397) (lf 1843393) (lf 10805813397) (lf 10805813397)) (node (lf 11363464596172608667668) (lf 117660227125306) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119310502109321) (lf 12986944728738332016672)) (node (node (lf 55528357437477) (lf 3244331) (lf 55528357437477) (lf 55528357437477)) (lf 11584825526706189451290) (lf 14966989007) (lf 13208364209916567371814)) (node (node (lf 97318121808009) (lf 3490135) (lf 97318121808009) (lf 97318121808009)) (lf 4362592303) (lf 12617996333166656897046) (lf 131407411765419))) (node (node (node (lf 47832447049751) (lf 13577312605488510992432) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446957) (lf 1835104) (lf 62126769446957) (lf 62126769446957)) (lf 1630279) (lf 123709890928797)) (node (node (lf 6375596055) (lf 3383707) (lf 6375596055) (lf 6375596055)) (node (lf 31339772698647) (lf 131954281152576) (lf 31339772698647) (lf 31339772698647)) (lf 12175328513094859710530) (lf 6778806307)) (node (node (lf 1026915284316102818) (lf 3473719) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 846779546229620890) (lf 12396644407632502292552) (lf 1908841)) (node (node (lf 10994520702001000833058) (lf 3473761) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309471) (lf 53332287348809) (lf 68726792478765))))))
set_option maxRecDepth 524288 in
private def p1835596 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28fa5dac59b091211642ee8bb50b7532ae6558d329a87058416f4d41850221fa69fc4590b7534f62cd85ba9a770d0467b4d39907a231a69bc47f09d1326e41e8c9b0e5134d61a083269a67166c2de4d31835a1df2697c1ad0ef134b628b86389a57145c3204c3b87ae30ea4cdc71f114523f647e899a9a53145c31f4d2789123496425875c9a471a6c4634d21855a0c2a47bc8f71421347e19d82b905e134762be887c9a37212c3af4d1988ae1c9a68bc5a511c534561e9830a9a271fdc45a4d118cb6343e2cf85a11711343637d87f908b61c9a5d8c8bf06f1239e52788e691d323a42298bb097372e6c0164b81891215f443e8a3314c22e02685c2a5061534263e787cd0a4613f2683c385082934160c3875e920f241c00e48e588b21c9a471c8e511c5340e24485dc946311643938a130b7521660168859123627d45184d0183f207f43148627013e028c27bc4fb09ee2e2267fc3d7119926ee52689ba87931104299847a878f0f2400f83c699fb050418c82f491ff22dc52888ff14be2de267dc055011933e619e8cf7834e07ba1dec3bf077933d629e85390e8933ce43181ab0eed33c619e832299a3129c6684cef8a7e11d2675c4a519d61dd42fb886310c233b6045803499d7002c2528ce98eea339e3bc8863036133966718b090c1a2c12671c60f0c2e2c9a670c53f08f5337666e8ce115261e3c5854ce18f261e3454e4cdd99ba2d3266fc70d0e91337658887911545336e66c8b0d0f222a7a66cc7830f0a2a4a5d5c67917550eee1dd82f299af12743ba4be190c62f8266ac2410049334e14881f0936f28ec4db4cd190c21dd2667c7ed0e8933361f38c7499970f744644cc98e2a1dd2663ca0d1082331647f8a5f11a1330e0c38326998322fc3a34cbf916632f660f8a5099771d1445e85cc99731fb44404cb791fe297c63a4cb58d3632ce1ee88ca99631a6c63a8caf98221772656ca4b13b532ae5da85dc93af29844eb4ca9980228324c8c02d07e224645178990994f12243ae4ca58e1e228a651c06f194302e402c498b8a9a262a64fc28d085527de15d83a705e124764fb88f3805a23cc48e4c9d871e0d6a64dcc8b118d326645087e4992f02e432049cf939e29544fd4c95887e12aa649c855118d324619d88ac991f02e41c04c8d904a00924acc8fd12b1255652589549917307c5064c8984d61012643cc81116d32166158bfe990711c43a24c8191ee25c263fc8f713a131f64208c7b8df21d7263cc6f90ec1313e1f98c4e98ef069c3bb4c758d36232a639c49f0ee931c64638c6f983e27e24eac26b006923ee4ea88b711f6296a5d7cbaf14bd31b632486da98d725bc4cb498b8a9e231a1d2c98b074925be52a896e98d31abc2f84c67983e2322507ca55141d319642088c898c7212c3b2497992f229844ca4933949a24ca630c7b91845317e08a840698bb232c2ac88c898b700b40538915126b293c49a4c598c2a22b262bc5130c7d31562ee8557118d314e42388c698a30ec41bd4c4f85820c92626c4730049312e15c833b0649255e1c488b691f323e44ab4c498d7214443204c4790560092622c935149e24b2621ca5514a5310660f896c987f18244564c3d970a25b247ac8f5143130ee34a88ca98731a3c2f84c3785720cdc1924c358d7617da619c8390eed30c6334863a92ef23f44bb43bd877a0092617c2b906720c9a616c8fb13a930ae2df8a13942628ec4e94c2993aa280c4ba4c279366309652a89ce98470d1c4564c21977225ca60fca6114bd307645082f09837192445b494d9492253260cc359130723fc4c14c17893e303260ac47f181926e647d89b89827123c2ee85590eb930464ed8a4b14c9303e24f8778935b29244d64c0d8c0e17ca605c2b906760c9a604c49f0c1e17ca603c93912c328bc4b04c05854e0e3c16b4c03854a0cc40c882db0ec225b4600ca61142d2ffe22c872a97fb1be43944bfb876e00925fcc59d113d2fde30485f097eb09240ff4bf38862147c27e845f17e326ec52689a097df1d243a38541104e00925f6c7490e8e150423a4beb8ad62f625f4c56b00692f9e10987ea97cb1bec3f787cc97c706843d2877897c3218401a4bdf8df61fdc3e54bdd8df61fdc5ba87cb17b72944511ca6114452f66137803497af14dc31f4bd586d618ea5e9c0b700692f46101837c979f1c4c4514bcd80fe01f45e44bcb92fe287651d8a1c9793064c0ca8b6b96d600125e3c05b0b792f160968116978703a41bd4bc186f62efe08a863a977b02e431d4bbb8aca00d25dcc8f914252ede0c88308976b2ebc4eb4bb38e2a228a5d8c8e700092ebe47f89cc975b1d2c3a287b102f92e1e0028163170d2eae33b802497530ed45bf4ba7876a0ecc0124ba5858e2e8e164800c97431f943f58243173f14dc0124b9d8a1600925cdc915173300745cbc8e912112e5641d875e91c7238c0024b938e36144c3f44b918e362e3e38e800c971b01845c5c063171300145c3c01d11c629344834b8594c225e25c1c913149a27125c0ca170eb92dfe411882100492df615d83a706f52dee4508b6296f30f9c4644b7790022dd61cc88b496e7127c2f74b7188b22c225b7c49516db14342254b6b805a239c527891496d3245401648f791ee295a5b3c44308821f8a5b2c1a10ef12d8e0d3877896c311ac2e84b5f82d60bd25aec0d90049) (ReplayFast.packedGroup 6 0x12e48f804a92232484025402d923600b2486c91900590076488801c9217242c00e48f1921a0072002c8f1000923be477800491db23b400248eb91d600125f3c71d17cd37ce3c08df297f31bec5fc4d4d8f2235326fcc8011bf1367638b8d9c9c1f1be47074a318f0628c26cdc7171b353b9e02b8d6a9bc31e1c6f04ebb8e1e3aea67ec2c319f9318e3808c629cb31e0472c4e4985863922628c2bb18a135a63c28d6899e71c646794be38e322f8a772c7af1abd3a361198e8c9ceb0d144fb4bf5868639d210fc21f17e938462998e109dc71ec44564ee182d605d410b4edf91360abc0b287289dbb08c414e4edb8582394a76cc0e90d1a3b5e01183ce9dab144431c4ed38a221fa2768c4a70ef93b3e52f88c89d9b12d443e4ecb8a221c5443287e29d9314442b74a3b887e1de2514ca3b14513b1e24f860b09c93b160bb81f09d87307c69c4ec18fb218fa4b8ca4b12e13afe2d18cae9d5b1a8c58b4a2594aa289248ac1d30eed24267578851005a245452789091d5a1ffc3fe801c9d7b11bc3a64ebb903a1f8c29987449d73129430c4eb7821e0dea75ac81710320092759c20b06f1244e489802c9d6308dc10b4d75891235d2757c65f074222da756c8b511660e841cf865d00393aae12d825906113aa61f78ea78d42232a752c0d305b13a8e0a18378921f00744fa890e9d431a8c2d185dc9d3f22643934e9d8166003274dc7f11169361e3248b16947315f46c38d2293ff28e451d89fe9d33240c0074e979886276272fce5f10f93a5665e8da29d270eac6a448e791ce00125cbc283003a2e5c4b34c9999320de24d2ca4913493a4602d82d89347293c4d149db9496276c2ef4e8f8fde2c7a746c14303053a2e0a5814906f13a2641c847f0ee93a1e52f887e9d0b19244594a538fda295452988b49d0708cc1bc4e8183261c143af4e7f8a6e20ca73ec84b118d2e0e5c1802c9cf7084c1bc4e798ada00d273bc4970be539d60bc89f69ce709cc0c381ee9ce305040c14ddf8592377a737c149037139b624b85ee9cd7040c06b81289cc7398c3ae4e698c2e399e00a81f09b0b14fc23e4a179b0a285a732c50f0895398e44c85e09cc321fc72fc8b51cbb310c51a4c8d88de1d125d0c38106f2036c5d0482f904e3232416c82d004620ba4d4ca4d1351396e394872f0dfa117272cc6f91caf21043af4e5585ea01347164e53834e0c8a728c78f1a81393e15683e706b539365bc88c91c970f5c5614e49835a0caa723c021003e20c2201c111022a2fda200c403005e1002722ca5713fa197c45b80cd0db5390e1f786ab119539066c38b789a5f1c646974e3f913637ac4644e3d8ec6286e50d8a4b14ca232271dc4a90aba15ac44b4e398d061a0401241e383c607842774e378d321b7c2a585dc9c6b008401183c49c6704542024e318afa20ec3c387f110f938be2fd8d3c9c5b0bd417880e500e938ae574838915f928c637c8a309c530ccc15683d3061128fe51f889e896f12dc25a86d89c4f05b43a34e258f062a0a711c45914ed3886300859d1a7d387e3d4874c9c3b036c0124e1b854e0a945604bf988b22fe43938bb9148538663048a7a984305846108d689c2f04442fb4dd78012002c6eb4e158df21bec5a84e1381b618fa489ca4d1225308661082d69c23110428b4e0f8eba32a43934d45913e35142ee4e0d8c12173a705c02d0102246451789309c130a9c16b4a138b76284c3954e078f0211642608c270b7538163fb88b29c070a044424e018f021c9a6ffc80108b237f64598c7f0b75274652589d09bf70b044514df98f1a22cc47b87289423292c5084deb9bd6299a6fac3dd1be937de3f086409beb0a946e4832f1bdd37ce4008c7d1b1622ca4daca4b136937c63038b729bdf295c4be830a9bdb01bc1794981933a26026f5ca1d0eb934ae00480531a5537a63f083809bcf015c05d4de58012129404685f69bc70ae44514de18df220044724dcb94aa372a6efc05306f537760b082da9bb717743ae8dd9943a27726ebc2cb114537563c08c7d1aa2232a6acc5ff1ab1374e6a888c69ba321043ae4dcf907223226e6c7970eed372e52988b29b930e6445b4dc78e6a228a6e2ca671106370e51d8a389b8317fc6dfc4891b7b15f42604dbb857e228a6dcc70d02f21e6c3a44db787ae23226dac7ef1b5d36ce42084891b6332bc4634daf8df61ca26d6c89b061136ae1858bcd0611245e48b802c9b531e543a24da798de1b6a6d2cd53061528065018a009b471fc44594da1801202e46954bdb97b61f326cfc51317260dd43204d9d88d6366e3a2876b089536661b487e89b2f0e0c45b4d95871e22da6c9c07b00b136464eb89f89b1f21044634d8d9aa21d8a6c5cc0114a1362652e897705ad361e43e8a5f94be36165308a329b0721bc3f14d8185760dea6bfccbd116d35f665e88c69af71b6c45b8d79988627ea6bbc83b1aeb1c043ae4d73854a0b5a6b6c05b1ad935c603d85f29adf01bc17b4d6d889a17426b5cd47114535a60b08bfc9acf1f741c04d65837a21fa6b1c7ed0e4d358624f87a30c1e13b26afc60f115935760c8875e9ab718046acc57d0db123d60c8889f0ebe23d451f4d5787ba32cc6aac3091aa729944beca4b12f935465328d4f9496286a6a6c16105ae30845ff4d4b94d230b42dd4d4980f201626a3c00700121c7a6a2c9d914aa)) (q (ReplayFast.packedGroup 6 0x40fe5a6883d169540f657e883d15fd40ee37d8b2ca0730cfc5385037830e346a81ac3d714e940ce1c5815d1c1140c67b886daa05f183c277502d90fe21f413b8f4692c324dc49c8961040223ac815c59f0e0e25aa814c71d04121f92813c59b0bbd40961c2811b0829408e153838d2043018c16c501f85b203141ad501d8f9a148c3e7501b926a2574100835f0076029a80cc70f103e1d2a80bc70d0f2a1d1a80ac8030af621f2809c11f0db940460b0872e9f5f29ac47e8a63130a29944b882a707ae0e147d7500f818a403612a8c5a9f5b00ec7d6500b8aca3842804c1911aad401e42d8774a00b20f45bc5003931229aa800cb4110822d127ffc65b0cae2e622dac2db113216d43954ffd8866117a7fdc59f0b42238a7fcc6570aed3fde6ad8a869feb2be43cb8afa9fe7180453b4ff18b3a29e27f7c68f00f62fda7f6c5ab11d53fae34a8a7c9fd31fbc7f3c57d107a21f26b6ca0f12de1cac6b682da9fcb1c1c7f1c5a913d53f8608f86e09fbf0e1416c4fdd8c8e15de2bb86d89fb71d243a2824102f93f661408412935326a44d04fd78322346a7eac5ab0b5202845b54fd396ae15f45874fd19376241a7e7c7970f523ecc2be8b529eff17ec2cd8a6514d227446568f7f12d53f364e785ba9f97280436c4fc9930e27b468083589f8f21046388d5a9f8b11340aa8cde9f8723b44984fc19b2235627dfcfbf163217f45844fbf8bf617fc5814fbd8b3636ca7ddcc11118d3ee647e8a6a9f6f1ea43a34fb585020cd42094fb38f2e1ebc5864fb186622eda7d7c2d906b61054061803b01de3eb60538067124e24da7d5c3e706153ea6380884b13d63e9e53188c69f4b15ac2544fa38e1a1e5c3ba4fa188d6112a7cfc70d0e893e761f583e917353e6e1568f729f330cfc53a4f9781462e227cac8e7125a02027c9c92712153e4603388e312453e3e08f86de9eff28042ee8f7f0db13dde7bb8a7892f30a044bc4f8d88be00144d34f7f8872152c2de85bb00c212d42928f7e9f1726041844f89854e27aa7c3c5dd0bbe3e0407b89eb014a0aa47c2c8eb126d3e0e0788041018602927c0c6f90dfe3db21dfc3bf16fd3dfe22f89a11352238c38284929efb0fa47054f7b925e245a7bcc2c303653dde53d85fb14fd3dd67898f7393d6298a7b5c6ff0dfa1be42dd8d3308b201847b54f71823e3dbe478893e9edb15447b5c4931ed300144d74f678cae116c2dd4f658df227aa7b1cb19162e1a4458a4f5d8dfa3d727b0c93b023d3d7e2ce86450db21b6c4c5890d127e047c06180cb0c5216f44e889ec98830f5c52a8c4111953d7637f8b6a9eb726f427f4a55870a29527accf5716661a8c5934f578d2a1a6c5924f55855a0c22102c2050fcd3d4e2e8843f0be53d462af856909d93d3e00684470be53d361e9838908253d2e548878f15fd3d261098ba09e8f15ec2ba8b9a89af135c26e88969e8b01c41dc82f29e872b4c3fb8ace9e8304240944f3f84d209b40a94f3d83561df279dc2131d6a1f9279cceb50fc53cde01985651e6b1fac52182149e6715a42b2844a9e632a1c5418e3114ed3cbe08980929e5b29cc795cf1314e13ca65438e0314d93c9e2b484b09a371c0468d4f259686192459c4f179c963c5a791c3d707ce2b0a725c8cb1e26392a790cf1315aa34e45694f1f90761f2a78ec10f01753c6e70a8f198fee1c9a78bcad919662b0278ac6fb0e4d3bf677e8b570fee2d32789c3e711953c4635e856d0d8200bc089886f0ed617ca787c56d10de3c3601786c29e171c7435fc2bd11451af635f80310d792226444888f0fc53c2638d88a29e0f044c047409582260252782c7170ee93c0e15e88a3028e0bc2780c2f305f20af40bf4c598efe316466e4eff94da0ccc5384efd8fe220045a54efb817618fa778cb3f0c922cd2517ca2f1de222ca77ccef50d16173277bc46b00193bd62e880e70b993bce04483249de322d41c78ab50c922aca777c44108ce3ba263ec007057e31f2776cd951166200455b4eeb804202ea774c7e3148620da76fc74b1483050c5204edd82c23012675c781153d31f60378c2185ea0bcc11f817e976b144c285863108ee1732517ca2f1165298630a87a3115929561538335149f058416b4a4d87a60ccc2094a3d858628f2525c70f08d62926289844a948f1854522c7af1159290e3f182370fd52906119817c947f1f943f188a30a26053c51ec2c5001925e615683d3066606441848979082528be571864915c1282e0af8bfc94130a9476f4a078f0a3082501c71719d527d62fe8bb493df1e0463e499384ba3b7200ec993003900164c98004928f264c4a3402d93ea00b2477c9f511dd2436517890c91e328bc47848ed945e23b24e0ca2f1381246e524891a9233292448c48eb949223aa4a1ca49128524be524892e924f2924493490594922412385ca4f0e1526f652789bc92bb293c4ae4925949e249248fca4d123d263e526898e92b729344ad4949949a2522495ca4d125525ae525896a8097292c02549eb94aa28fa21eca55087927a652a89ea930b29544c2496994c225a24ceca6113d124464ce8910931326744c449df940627ba4e5ca0313bd227e523889e933f291444f496b9482227a4b4ca3d113d2486521889e8e172824385491f940e1c2a48dca0b0e1516b64e585ac887b267c21e42b792d60ada48cc969056d) (ReplayFast.packedGroup 6 0x31661f483eb0b5e0e3c15384b30c2a29847d58913148a268c62c8b4902c2200488f8a5714a228444b889831cb61ca416e801b00321bfc80d511f871e365475788b50cba203448351118c1242163cb88ac84eb29b488882751511410e2cd85dca02715f4420887c98831e8c6394275854e235c4698275188229d41eb8385066a0a042098999132e26544b88985183e0b64704903306b6232c4648c5d018a055c07d8695109220f480d8b6898830a9c5908b3b15fe447c34a859d0c8a0f5c1c28a63188227ac4c289e9169a1bdc1ac8d010c4e07cc5ab84f110361fa213ac61b208629945318a6b130a23f413a912514e925865b4890d1ffe24fc809427592e20a9c5908aff07ae0e1419a902508260b64704835b06b240cc13a803b02ae258484250438c360a9c54390430d4229d41eb8385066a0a044648413109220f44cc899712e2261481982d91c120d6c1ac803b018a055c82250fd8afa1b7c87e811ea247183c5b95121a2060032888d111151216bc46b88d3224229945318a6b12e223f48919115224b0f5c7dac3851f69448e4c282a716762bfc1eb8385066a105420982d91c120d6c1ac9033023a09d401d815700ce248c4ad88e31fca0802890d11507ae3fac465511f967630ec57f511d87ae232a88cc55d0b294446544911111ae186c2d791191f5f3ebc53a511b9e3a18fa88cc673119631d43478e190c76445e86e85ce92134374706438b854e0e2c484511591ae29d2889c615213944461eb910f94ea443646b8a88a217383486e863aa1db43b431c510990261d12883c74b220b29043f45103858a228a87bc64b21ed440636d86d901e2047c2bd8f6e9bbb016c6ee4faf866a3eba87fc5ff21fb15f46ac80cf0dbd1fce2bc87f310f943ee16190f98e3a228a87bc09f0c5143d603380030072124c2f250f389fe18ba874c8a321d218e2878c10f00b143be86e863ea1db043c31f50139e8e404a875c11f121a24fa874c2c521cf0b0c872c5130019438e0d7877ca1c313c43f150df83520c8a86ec0d9009e01ca1c6c8cb07ae0fa41f582a7071a3a947b082d8a1b703642e950d9930a265a752c2a71d49435e0c88b52a1ab1e64639500d854e0b641ad835900c203ec80650d39036230a752c38d1d49434608f8f470dbd433e7ff8b68a19b14bc5cc50cb96d243264ae8200a18f206c3a550c583e61f927f0cf471fc1430e1c888b504460d627d5c3eb07d22da2261c98b0aae130a505c80d14153d761568faa86af295c528899d0c52189c05183570aa63d744b544f389e6189a6c3c6591b0d42e62ce806112d6189c09a90b8a167261485950c19b2a42fe3248a7c9ec3415c36d891301963d8285ec6490d2a365485dccbd119542e62a9843b16d542de07b8041014d42d607c9096a16700ec01f835f13d6094c8504c19854e0e3c6ca88b50a5e30644f880c901a60d6c16c8971130d27c633288f113e142be2fc8e19121623c44938939215d42c680f82a7071e365445a865d1832214c4658a6514c625c44c282d906b600ec7c9485390a6407e153838f203d42be84d8067014e0b7407b81570bc6177c21b88eaa03f3abc52b8a5112e2260c80f48538d3e1a84153838f1b2a22d432e8c191732243c5b48a2b10a623245328a6312e2261484b835a90a70a9c1c7885304aa21241ac880f130e25c476e4c19854e30627c9cf9300cd15de32e85769c6f24b449e8b69023e38da856c5e30bba011404050ab85ba429c03350a991ee22d2853c0390b4e177a852cb991ee22da271bc6df1c6e152c2d380810bc5246e4008e5a8f9324343e489290002019a484c15d05b91ff61c789711c12055c76e82a705b240cc1f483eb1b2a3abc45a865d212e23c448589071252256c4898067000600fc4b590a106be262453588c71926242448d44f587d20fac153838f0d3e231448b8b6911d62e6480d84f50ffa1c1c3e550a3958e2bc458d8b1516060cfc7724f718d3e415c4c5865d1ee21b7a850c7c50401427e238874c8f9324345b489292036019c01f803b12d61f241af509d88e2173284dc5a70082177a84cc46b0b99425e153903305b223c401d90959272029a849c0f30db542461538a5714a225c44b5898306b60d6409f87c90402005c0ae80a7211f018416e508d854e0e3c8448c5d14ca298c4b88c43130a408c8198d9506b61984842908b9266241a844c2a7071e243448989392112365445a86610cc6241c60cd033044630644b65089854e295c5288971130642141ad508780c60b72842c2a720460b6403080a6a107168403085bca1032874490507f8df2353262ac6a918a941f63548caf1925415e34f905688a3244c2288b68a0f71bec55d5079957a210455c5077957620f455e50758f3e31ca228c90708a2239a839c6ff0dfa239a838c69b204d41be4258b42a0db030c489893b024141ae5a2883d168541a62cf85a111cd419e3878746a0cb052410a4f7d87d63df261cc97b14c60c2c465807b1871418e4b48a0d0e514186053835aa0bf416c2fb905d8d7200d282dc4a7006909661278259039911462cf84510b7541667bd804106b53dee1858eab1ef6020a82bc98b0db141565429053907a2a1a828c35b209f025c31d504d88260a04543504b88b21cba824c83d1659411e4208afaa08b029c6038200a08740d4465504195f23fd43d4884115fd))) (q (q (ReplayFast.packedGroup 6 0x296c5008a5914520f5c27a8fe1027e16c44b547fd85ba07240e1815702c241a42de85f90d9e18044418dea871b0a9c1c78695180a0b64819902302ae018427a41c799020b620e0c3e7071e40e40e0838d038e19245288c1f118e0a9c52b8a5b140226744c183d707d20fac3fe8f5f0b3a17e430090f706ae25ac31389611c6e10ec3e3801b1eb63eaa3fec8c712e20f5c1f483eb054e2c8469c884713c9071e0e08a5b1402294460f88c71306295c4b8895507ae0fa41f383eb071e0a9c0e38017003605741c584c31ec229e403086010ffa3eac479891721d624d44e48905129a1b7405380110b020d7c420827d10f207dc0cd81ce8ffb211c54344c38cb229e20e3c1c114b628045288c1f118e0a9c1c78a5712e226d44e887fd14f224f400c806305ba07240e3815702c2130c62c8fab20ae17e471b4c5993a2268c834896b1ffa1702261c601098616f48348faa927b231c153838f12e20f5c1f483eb18b2396c2fc896102c20b7403085b112d641cc49e8fab023e153c36e4e5b9ee235e687586da92c338dc4b08dea98b318042bb90a48ffb197c3fe438d8382296c5008a51183e231c153838f14ae25c44ce898307ae0fa41f58edd180a0b648198157071a192485c8f6116422c6c2fc8841115a1e5c58e438d871e0a9c4b882d9118e0f5c1f483eb18b217e41c687fd1ec131661c782a712e20b641eb83e71af2316432f806301962c84851857d0db9316646382a7071e0f5c1f483eb0ffa3d8462c80610c0238dc7d5901b2056239a71bc8471bd72d345228b1098b30fa41f58c589af30e3c153897105b235e4031838d163629147df4d79918e0f5c1f483eb0ffa3d842fd8c599642211c3e447fd8cba19647ce8847164107061eb83e907d60e3c6ca8eaf116a197432c8649164220244008f471f3a23c458d8847127e231c5328a6714d2353c3fe8dc3140243442fc89e7115a291444187971606070458e84870ec5311660290b52155180e13a838f054e16bc3018c450d2a1a8481a8c59203e42c452b8a5112e2260c16c8fad06b5316619a8a74988b16bc81a90bd1f5e232a429c855090e37ac64946d388e21742364c5a50bb9180e13a86d30d2a29f434d86a10d2a23741c782a70c062a1c364833110a6407c52b8a5112e225f44c182d906160d6c01d8083188a42da364c69f0d421a54205838f054e40e43648d9514ae29444b88983183e0d6c1ac88c9109220f4016890d12c624e451f80a7002e0314100815705b928fe000803b07160802364c69b1c32279c34f86a1071e0a9c321865d0cbe1b2436585cf00b628fc4648a6514ce25c46e182d905ba070c4414a3f871e21245b48a3f116a295c5288a5b12e2307c500838b214928fe4048b988c071a6c70c869f0d421a3c20585af069a0f9c4629039150e28fc6ca8a5914b6370c50089e714a6180c0608d790fda1fc44008e3714e238644568bf70bde022c0448c59150a2a0405d807309661e5c6248c950ba138de5648b2d16521c3c45182c50586003477b8edf172535e634d8e1913ce1a3c43e857d18b3386453d8a770bde2984772847f150637cc5404a5384fa202443f49e78efe22b2301c3e9121a24fc47989e71e8e3e747f088070c061e4c43e4a3f8d96197c32e88c50d3e3eac7ce8a5304fa20244b98dc311011b4e13a86d3147e298c62190c0947f28fc463884711960fa41f58d3904ea1b4c20585af071e0a9c62c8a5714a2296c4b88983133a280485f8a7d13cb24347d589e512ba26f46bc90ad21d535e636e86db0afa15ec30185a312d6189c21d84fe98b30d346ca8eaf145e1974525c8091f3928fe46e8a86926336546bc86d8923719246ca46d391ba102c13a861b126229945318a6714d228444b88cad1a9e310c4c28dc314022a1c62c838f116a200440487f11b2a19743218eaf0c3616bc153891b21620d6c1ac90af0b9e016c16e81c9037e070c0ab8a3f10821d8c3af88830e0615d42be86d3121626b4475909b092128fe32185cf00b60b740ab88ad147e292c4414a3f90920804487896292370e3c45a88090fe23654321865d1d5e0a9c1f583e9123638642e78f4700b60b6416e81c90386220c4238a3e92370fa41f383eb071e0a9c71b85cf00b60b6416e81c31e8e07244418839108e210448d4e378bf22e6471b4c598b5e0cb481c83e72161278e4eb89b09263232c1f483eb118e23742058a871a72211c4988e19147e295c5288a5b12e2260c50083e907d616bc1c78fab122625744f18e5b0cbe3164856c017054e032c06182dd21570d7c0ab82009cb7244c4f185af21d6294c62cc6dd0db615f43014a538c8619742e7805b07162e62525cfcf150128fe1c78e5a9263102c789903911ba2a1c4658d39118e211c420911f195a25c4508883907d20fac48d85f9114a2a14541890d0e2a24c43ba847f2159246e30d8c590b5e22b43bf8fab147e268c00c865f1d5e296c5008d591f662c2c0b0891a947f22b43bf861b18b20fa41f585af071e0a9c7d58913121a23cc492893b126226bc51f85ff1f662c2c0b0880105ba1ca444c90f4947f16bc856847f147e05848554a3f915a28fc567879715a128fe4568a4b0f762c2c5a590fd0e2a27ec5298a3e949722b43cb8b51149644a63879127947a228a88fc8c7108e232c1f483eb071e295c72dcd951d5e22d432e88091735) (ReplayFast.packedGroup 6 0xe2e2398da886af1a8c59441cf8b3a18a20e4c01b14d9070e0998221040100a642384851b61006e3018faf00362a1c0e18028837f319c528402980520cd40df402b819227c2014c1c9071e0a9c0148357039200ac4ca90ad037d00ae6ca864f1ef900a6014802b0d4a42320e4c38f054e1b1c0e481cf06af295c52889711306307c602903306b20d6c87a88c902ae03ec27a41cf8c3e30620e4c6a518ba32f460c41c387ae06fe46f8a74833738345fb813f809a01ca02ec98714ca1f0200dc38f054e006c2fc86130c1a185c543805d119629945318cad188626146ca88b51ffa0d6c40380c911e224e453c8a7b0c9e1c2a02eca7914f60e2c53b401b871e0a9c3638a870036232c5328a6313a225c46a78c43130a365445a8ffd06b20d6c40388010fe20324478890f1732241c02e893912c6271c0cd864f037e04fc1008ffb004e2124128896b014e000c030891f0f121d8c7b8857f096a12e42df413f92e2055c09f82dd0b6625aa0dfc029005628fc053419ba15e03244838d4f054e1b1c3fe89f10f1221047af81c280bb25c4153838f05b230140ab80c911e2243c49489630402009c84b864f2289006e54381bf0036294460f88c7108e0a9c1c78a5712e228441f483eb16d201740b0878f100221e4394405d837e294460f88c7108213cc85787fc8037294460f88c7108e210469c84f307d20f9c1f590af071e1ff44008a5714221e3c0b087290dfa22648088971054e0b74528899d130629646e18b69003624944de8357228a14ac879401b94221e3c0b087290dfa1bfc8088971054e0b744aa8b69122e268c839894d00ba066c3e4801b04fa117444284bf039d06fe279832d07d242bc1c782a71b2a22d47fe880710021fc40df86552296243c483884712c6231c4f387fd14ca298c6a789851ebe08041af81c38146188c471870312d506fe1c788b510021fc44038ffd1b2a13cc1f483eb0392198c8a686cf11e2243c49c8963108e231c5338dc314c626145328d4f065a42bc15389e70ffa3d7c100835f014e018416e81bf03861d8c2a58882839342bc19682a70d8e27c406980c913ce1ff442088c714ca298c4b88d4f130a0b747af835f0392432a3fec32d0ff907260e181bf03920cb48578847118e29945338d4f1b86220c2a587630ffb22b446f8ff489e70fa41f5838f054e1ff452b8a5112e2260c4ce8c1f180a0b6481988c71a72055c4238b6912ba08041af80c500762e6480d88e70ca63f5427947fd871e22d43f888071b2a3ff41f482a710e63e74478890f108e24a44b188c714ca298c4b88985180a0b643fe81572166193c033487387d20fac1538ea5019225cc4b688f91306307c1af88c7108e21dc43990cb02ae04dc0e6461f8d4e1a941c782a71b2a3ff430f86530caa0d6c5cc898916d229ac87a4f7d871e0a9c4c18c1f06b643d462e80fb2111276e400887c8f830d643e088c88e1742dc813438b8b360e2c5328a63195a310c2ee84850e150e2e367859b07ce231c69c8841108e0e2c385806114ae3df44ed470b9b2a3ff48a6438b9f560e3c153838b05ba055c0b0914d1b2a295c4e8896b0b8210cc385514d8cc619847ce514b8ca619547ce514994a226743135147931229728a2c0a3013e019a301c60314d9450e616899ea2831bec4b551378b362a52301c2a71f5e44dc46f88d516b62c041eb8385066a180a856c3d7215944fe265913d887e11da7b8cb691f563dc289dc6690b9d24763c78db48d5b247435651399ee6232289bd135150e29d4857c335215d44d646f8fae9b6b05846da4c29985216fa899c8c71a7221045a85131938a15fa897c6b70d6a00d2896cc8b1a71180e30190aca2570d44464511f9772248287ecdc310f943d61f488491191311e4148c46a1bf115426050d58df625a2868c9ef1639432641e88c8a1831c044f550bf8afe42f600e89c8a173298c69c50b58fde1c9a858c70d21a942be1eb90ad1f72232a301c999132e26544b88985183e40cc704835b0c060d62856c3851fb142ae57d8df115e5428e52a8b3496e7182c5b950a18bfe1224848c75d11321772847c79d11593dc642482771ee1421e7fe9039120e197440388b2a073197c1c988b6a06b00d4006901f8586437a7fec3911fc3202445a4d659cb220046b28bfc9f5f07045374f719b8a23227b0c80510fd3d7e382818b0ebd3d6e2208edf8a6611da76ed0dd0ba5396e24484c09c6f241448549e393c613026f5c59d0b75316604b835e988b12043644a4b8072020a4f2c6730b9d258609f90a0927b25c416c487982c2423c83947fd921e258c1c782a718891b3e1c7896d12ee307c52e88c71b2a22d442386610cc6292a0e0c1c114fd180e62e88c902ae03ec12a84f596d220f48644275988625ea0e0ca6d04ea0e3c1538603038242f453c86591b2a29444c18c1f06b6232c62e88c901f60a9c528898306b209541ad8a5712e200b44868b6912c624e484885a120d2029c0ab9086871b1d1c3a587af08e907de6408d9483830f5c53a83e711ba070481c84c314f21a5454382a7071e365452b897114a2260c52c8a291b862744462869f07d20fac7d58917126a0e343fe806100c6029c1af84f5101209f40fb888120d223ac367896b086616ea27ac2a71b2a29444c1838f07d6018c34f8fab126a1a5403080a706be0fa4486893f14ae)) (q (ReplayFast.packedGroup 6 0xaec30f8537088211143ba877d036236e43d08836a4971ddc9258774a49b1e7c42d8b950eee492e24c81ad001949268ea82af11d5491e00e8a2d101d49163929006a48701bc03880bca2c7458c31d52418bf6018c91d89cf1a65270627f89c11271468615291a0a47f0a941978308a47b15ec32b9206a477047432d86daa4730444047523781ca01ca91ac83b157548ce1848191150548c65458ab9154e2af45558979155148be26e8ceea45b07ac45581e6a45709fc5cd46c9885e1b22914c0e901ba0df2913c54108ed489635188c6a44714dc28b52218a6614528c8c2352321487e11d829ca43b036c05d521b90022ff290cc2330429485e06f842aa42b1bec509521381c604a2908c0dd0179483e073807490ef153443b520d85e60bdc1a3817ea41715f472052098d560f8446752078d361b625c3c45b08a62e1a902c5e10aaa177a12cc18f04b21d7a0acc15f02b22e22901c33d07e63b6a900c15b05520b6a0fbc1f7180947fe38a8867231547f6085808e98571a8c69c4c298f2211646158c28a3f7190c6e451f98d52324a8dfc1b304da46fa8fbc5a323ed30a60b08c2911362ffa661c07b198547de35185dea3eb262c2c151f390721f928f8c3df23df0f845cd51ed8d46232a8f5c5a30d22177a8f4c6591a791ff63d287fca3cf18e48f2c56d0fc503d607980f51195478e130829ca3c309ac0d951df85020e6473051dd882622d48edcc43132d475e12b91d6a3b304e409882d6a3af092c20950c78e1e431a8eac2b10b4227aa8e9c039171147461d882f6a39f193c45b51cd8b3a193c2de51cb85020e562be888282bb0e540ae82d6a3930e5416b91c7844a104a8e2c6591b29470e10883809c6f38dc00751c1932e310c6e44f8b913e06447c551bf84ca1f928dec2110fd546ee1378406a3730e641ee82a5065e299453591b792e225f447e82d7061206f48d951b58c9e1a8c85d8dc8a3670e6420951b1842e0dfa1edc2a5065e0f6c03f830aa0430e5c81044858d5212142ee4d07865e0f4c68351af8f4a22b28a2c191228930a60b08791185146b60e388b4a35720f45f251a983621df28d3c3ef061603fc4654fe1873e3f828d2c695119618a41e891a3812e0dea8d0c6f91a89467e33088b2a33b0944489441b85ea106c17b519b886213f2849c69d2125263603f85de874723c44c683a29b6b1e3c6da51999076465e38088f4a04b098c14d43d587aa4092753c3eb1d4d465620b80cd0825149e29285271a79032e8ca8415019e032c699519581aa0344699519382b641a28c8c36904293aae13c8eab10fd00a63548028a31f1a446ac518d83460fe4194518b84221f928c4c3dd0611461e6219187116541d642d9074a30f30944f587230b75461608a9183821e0df28c0c4590afa2de47208a65100a28446a7896b0e563a048bfcffb128205928bec6fd0dfe238a8bdc1ed03e2097c14e4c2988b22ffc16d8899185145e64208e60a2ef229437a5175850229328b9c4891aed36462cd8d031b22356a88cc4eb223213ba8b8c7a3095145be6ac8dcb13f545b63dc88aca2d7116c2298b88a2d325a452851678e02376a8b2c8650c3d458e2b2863ea2c31a6c78b515f901a0e6c45d515d8c0a173a6d7c1631b5d456e40f881d004920d6010801f106945662f091579bb21d828aac7b509dd454e246848f16d545461e083c30049453e2a08024a29b02c431f514b887e12c28a2ca190ebd447e1bd82350701395e3c086f91ad206445068c011cad43ce1c48978a197094409b81fea16736041bf82671d6142be0bc874689731bdc25c8726a15b0b1c0064def87ba0a946f78b74a12f1e3c37d883d0e4e42367289089941e28d26dac6fb223e36d2819c8b511660e741cd8527217d406e50889710e52401e44d82d6976b44ec33490dd0c762ed431f4ff599fe297c7284fd58676302c191804d1efb0ffc0474f718a3e117279ad11f0e4d3b360bc8df3903e207417882f51b6303940124da98a6a00926b2c6ff18330aa44b54b8782b62e1a5cac715200d28fe1cf880d116921e637f82a913d5115e40086f90f0221045ca88c9118e040451f84570eba383c6f98a191a9e14ac5078c43146e2ff445a887d01aa08ac483898b1225115e4208b95119228fc46387810df2200422b8a37146a28446218bfd0e4e22cc45a852b01aa08ac43c46cb86760c8a22bc841172a231c2aa8457119228fc08087810df2200443e891311e627144d78c190e4e2ee452c88b30a4e1b2c2bf4c198aaa10bc29284910d3615fa5cac8410f021be44008a6514c6299c5088d4f1886370c5fe87271cb2359445988b510fe08ac098852b049603545cc890f12ce25141418b7502c9115e42087810df2200422b88c714ca299c5088dc31d9a1c9a22bcb9510821e0437c8801146e28d45198a111886307c5fe8727116622d4464822b08ae035451f8879973221e25cac8410f021be4400887d10fe15e425a8727141a2ee460f8a59119222cc45a8a3f10f203541138b98947f21043c0880104ae093472c89a3942e21fa4b9c10b0119247e38b88f98e32003243cc55510ef04045b448738616095c18647fd834e0d040f647c98b9e17440748c4c8f833d145fd470b8e022e52367c73f0e82151230fc8a11e69180e3528c9289eb216c3bb44f38be615a464a44bf8ad6325225cc44d0b99) (q (ReplayFast.packedGroup 6 0x46c7a353a183e61f329cfc60f252d4e766db8cbd25994e6e0d081eca733021c05a8058a72f18342f7537d88b24df29cac9eb14c623429c9cd7d1c094e4601b88e2a71f237c55a538d8d56232c07e85e4a717212c70753898d6200d29c3d2cd270b32f488e538390964bba42ccc1f133a232c463862704b6154c42c5381835e0cfc1914f198df63c6274fce9f13654dfe22c848926fb1e0c7074a318b3617f4518537b95520ab455353798a6a145a9bbc5fb0d221b6268ac32f1a294dd62cd9373a2d222ca72bcaeb15ca2a3c5738e5715814dc65728161151d4dbe197833515194db600f868ca6d72bac4008ae4a6d3014c05d4dbd8f1a11643008dbca6cf1e0c3c08b109bc32af45578ab91bc22ab29b1c6f926c54d965418e018df2380291acabd246a2ae29b1c75d0f0a1e045514d879b0e2c643278b329717167c0ad8b8aa6c308341bc535f8ab6190431c80dd0a761a322adc55b0a6216529aec3c90c8218e406e853f0d194d6e8408d76a6b3068c191535781ca0f3a9aac341070205240d953538b3617ec6a2889f091e12344c08daa93c717ec2cd8781091211642be89e31a054d4627584ed0a7211ea9a7c26103dd4d360888beaa54709b401a52a1811617c27b5c59b1ed50fc61cc83f09caf200472b521b8f064a828ccc7892331006e0dd801aa2c31e0c95150978fde425a78dc40b22c1070616681c08a031c6c2804ef38f7a3c6a6d7c781243521ae3fd8dae90d30b14779468990d200cc43546858d0a00843444f87a1363e1a924c89b24910fc61d083f0a5431be495052a58f1a4a92988c8011cc14a2e3c6931083930b340e445018a024a2a6f7c32f1bdd3f561608fd49ddf110c77752838df64a0a0aec33502b90e2e412838a9ff318047fc4f6d886a3db27c0c43b1f013cde2b68f369a4b1c046924a0b8f0a282a8b9c78722e5239637d88e4a49b1c54926534b9096232268cc8631a313cf638c8f3ca4f31c7493c518d867a46327b8c4311ee1258611189609f431c447d0506584ca419294bc56325cd1cde39b9296a323053c8c85219828648624b9c05312e54d26275855d09dd4d1e6ff8ac499af335c01a51fd80a647f29a2cb2320e22cc29a1c3e71ea94d061c1805b05e54cfe32c8e2ea67b001c0b98e2ca6770e646b9c32f1ae54ce602d85c2a66f1a6c24484c1212226c299ac2c711454cce6379206a6631a5432486d8a65f1a6c69c532d8bc6304463a532b800e01ca867c845219d4ca615c8e2d1caa001c93d4fe78f263f9a993c38f23594c961c4917499271a7c6494b6589522d92991c38f11694c86706804d17ed4c7e1ee923ea63b052c0d852a38df24a8a98dc14302fd4c661d888c2a62f016c17c4e9f984a283c74f4d21833e0c8a142c3d31a41093620a8419049a0a1298ac007028238b274fce9f0b754c4e152830ca623116432c929ea61f1bfc0988728a61b0024039530b9aa2233a984c59b12d14c1e6bf88c8a60b1964459530391520c92980c69b0b3619646e585dca5ff08a41178418a5fb240c00852fb8df21d7a97cc2b90d9541c62fd9070a5ef1fdc37d8d130e520e0c97ac15505e14bce0a0817ea5e3201448352ef87ba1be43c2819114361d7a976ca65195a409a767c83d1d9e3942975c649197e4ba2738c1f11ce207ba974c69519654b9e22284aaa5cb0e64971c2a505b14b862d186a31a053bbe2358eee9cc7122473152df800e02ea96ec8cb01fa177a6e5cdcb13b14b6e1ce92d98cc622da22ac66108aa16ea915c27924554b5e404827f10fd3de61928f7906514b5603d8c4a98ab275c60f8c54a5a705cc17b52d194ca298c4e88c430b764b3e4598ccf889a333a966c38911694b2e03a82f6a5930e6c209454d8a9a156443e52c782aa2ff2962c5130c712d8e3cd8b62a5870a0420c52c1888e12aa95fc44709614af61148412a57702e41bf52b98fee1ca295bd0bd0b014a7e400929e9bfb1fc46fe52b5943a299c69152b3a3b61052958c6c10be14abe221847a91cb1e3447252ad8f0e3472955c0b90c7d4aa67188659254f28d46218da2a54b15f422c887d21121c9a951c6592543116494fc727253b2ee452c88b2a53728046ad5299888611da94bc443244d4a561569080a527168c7b991eca5233a2c0d8528f80aa228a15bc8ed056d4a36276914b09dd4a2e40e84690fc615ac225528987e64a2406c8b7ca5130cdc179528787122b02942c3b105760de2941c7ef0f953b7e5b38edea5032b047eb8ae8a4ff29ac93ec8fd082549ee19391e1064943660738cef001201d2526c3d3055a293486c8358a4f3084c3f4527185ea0bc40729270a4ef0aec1789275875a0ebc0125273857a1c4c17a82f10e8e1d24072854124e3090c012526f8f4a308a936c8b3116e201c1c98906a12330044eb9090a4d70d1c0095269816203aa933c61924cb004c274526393be29a2472c7ef11c949863878715159e115c568525f8c1217327f6c54301d200922d4c5a91fd949764f48627039e232c2a980f90076031412d890d122e2da449c88eb20e6029415989eaa4b728444b890070e5534663d0898f834a1dda2b9c80b1a310fc61c7839f07e2263c48340cd8aee1b6436d8573019a2e6a92cc7110e26003292bcdf1182e4956089808ca4a70af4928c2bf0019093e4648c5d01ea093c5b4524f857e1c5415e800d0572) (ReplayFast.packedGroup 6 0x122453b54eb96a6122458854e1836e054aa6ec00b089a1dfc23d83c908f214e426587a30f725384a6e54e99696374c5a454e796b62cc45ac8b4f168e1fbc3938c8b265d539670a8b4b0e022d22a70c6b124f218fc1b394e0a9c7051c45154e18d1e4cd437b88c315123bf41e894df119629945088d4f0e4e2d2c5a48a9d1fae2b3aa6fc3f311c1537693c86890add536e3899334a9b3322c39354d7907a28e2a6ac69b167d534e32c8b3ea9a3307c46554cf958a2b545698ad11c622b32a66cb7511662bc432c8af6a9970aec86e54c98a861f8aa63c0250a163ce2a62c2bb0fca205c75a93bfa4ea4efaa61c11102160e02a60c26b080d52fe33a8e0ca97b2d543278b36937312242cd84c11372267a1e6c02100460f321f2c2c907010f8e1f183e516d152ee0bc834305f152e638685f30be215a4960484f831e213c3af535b8e024d6aa5bc459141e30946868b8b97fe420c2e18b8b0b75474615d91d0a96b458ca59ce110c7d52c692982f6a95f458c31f8e110ba552b669e85bb0b3a2c929cdc16b273552ae15a8968a953494c45154a791420bd2a52c0870bed528e386879b294305b45f64ccf9b8626dc43e8ccf0981527e0ba82f89c6f047471b53a3a746105a7cbc70d0f361dda04fc09f1f2d513e24f944ea93b0f24274542b8e1a50aaa4dc7f123bd5266386879927b5525e48e87ef2119525608782c10702089c11a8216a9270b1401a81af279d52461c79323291f451c1ad548d888617329dec6072779522e2e88ef500e55226372948896f71e9c24c8b7aa9131b8c2e65487a7ea173ca2c8072a90b05447585483894a0032a40c399082951fe1fe947d87fe00d25b1c70d16c551ee252877ca8f30cf48e9547787e60dea799c44b1e661462a3ac089123d2f662b6811517b151ce04485f6a8e30fec1fc8034a8df219c4328034a8db250c485546b905e225aa34c51327cd4e869d08378a4fb49f452e546785720ce4729546585023982a31c2b90672474a9d5c7f1275551864ab835b0c86413aa2fc1ef03da08e414e545d85720ce49ac545b804a11cc2e654598042037c2c986f4a8af1c5c00654559c5a514e03a801f02fd514611c829aa89f1e9c3bd46cf85ea0bcc61086cf17f551360bd92710e95512e24d85f4a7a31acc9e8494990be0a3c44b422182620944110894898e331c436e5449829605140f55447857a00326a2c59b1a89437e12f829a8a4f149c86f51d3834e0c9a316c64f0c59225644a888f04892fee1dc8bfaa29f383492f80e5229d2e7631d863901622e72866c39923ae104c16b91c9037a25260cc894902cd093e1ee87590e06474a067c3991332295c53291b3082a2dd46e48229049e033c866544592fa25ac3818daa98d7104c63582d6a8870d0400954418c1217ba759c3b31d6550fe3dc8615287b0d04456543b86720ae49385439833e00327e6c64508b23f349bb51d387320cbc15288c914ca298c535897112fa310c47e8309061637245ba91c905b24764069852f23a550de1b0835d05660ad41c983911711374e4258dd31a3550d60b582f09f4b1ddc7d2877886a729945318a2512d60d4c3e654338026139a107c20f006950c63be87770f3212a2a17c37f021a02f2a16c3ab07520092a15c79919ad50a65d388c2a84f0fcc19152bd845e4af28e3c22b238d062619982af03124622a12c0bd004a04341d99423840e0de2a10c85d10be00d2a0fc22f074548461bf8379021a4842a0ec37906f6082ca0dc0b100491e7e3cf8861093a1deaa0cd1ed1679505e33a8671004950562d186911a054ae637d92b8a82708fc0c1541184820bda90dc7f72435503e2a085430ba550360bc90af0e92502e2a09270a8130f7457f54078bda3cbaa02cacd03222d02a01c3dd0615500611f93ff81d20f2a9fec24304820be29fdd1db25994d3632c8e04a4cb1e8c9324eb796fe1f9250ac3270ef24d343bb497782f20bd24acce5d10f9103606e9368874b17c4186c04d0119089e08a8eb6839b0cc40c887850df205843958a0d142a30045c2895912ee4bec3b08309061a09640e682d705b6155c07e8227081a034448983a4a7f322843bc8f0527ef09b40d853f58cf619fc01253f3858a001c605833b009a30829f8c5ff1a054fbe4678d5125f54fb6420930b1cb14fae338863ea7d30f7446753e78fd21f8c13482149ec309fc7b053e38fc64f8c3f353e5924a24b29f1c71d27c3099c10a53df85720cec17953dd81ce0bca9edc471213a1d143a48ef50a8633529ecca1d14ce210469153d78d3636ca9eac1910f161d826eccdd90bc543c6450811321e14f4e2b184450a294f4628580250cde02ac31d49118f4a1dda04dcb9911ce017c04d8910981f1e9c60753cf81120caa79fc16d1e7d4f36004808ea6d3042c9b453cb81be049a9e4c7f115754f1e08a93c0a78b1e543bb53c38c9e22ca9e0c10d0c754efe058837ea77b126c2f753bb90962aea9dcc115271125264a48940a76f06440c98164a76b1c043e54eab873609fc2094a09920e242c489894314123aaa9d9c08700194ec60888058a56f196434d89f50bf6166c5328a6314d227446568c43140234f469985dd116622dc903845b01a2123c40692b683cb079400953af87ce0ab418853ad8b3617f46ff53ab9b8621fa9d4cd7d11654e9e4598cbd19654e9622b8abca747))))) (q (q (q (ReplayFast.packedGroup 6 0x28446e195cb02aa5734ae7c2b905e9569e9e395a6ab87570c00655cd9f5e4dc69b88aa8ab971cbcae4cb0b16962a7459f8fe71699571e1fc905cab8b1814ad855c1a78e570419f95c509ba56caae2d5bf0b9e11047ad800d0f720b14ae1c04d24f557063d195b2ab7f56fc31e53bba7762ae2adfd5490b9d56f62448e0eab770cdc61055b98996118c60695b7809a0032adac8dd2b5156ce7ad8638ab6317c42f780350112128400655af8c26569aad6c06f001956ae044800cab531b3c9e384052b4a00ccad486e52b4f569c2e755a98d863834ad3d549296956960198e110c71568e21f84a8ab432d64acfc84b16a946a63d291a8ab3b1804593559b8c7e566605c800cab2f0dc4451559583221c2a367c6cf2b270f243d5863f2b2302e41b8957d801a110c45146cf879255543d5957d0d9e563e46b84048d9f0f24aaa9553089a1dfc20484052b1e3bacaa480350c721ae4358833f0f6a1e8c3dc958d2a960ae4367558f879218faac6cb4f16b21beca73558b89123512ac1c9730be555f61e4863f2afa00bc77587a31dce4874461557d805e0f2431f8eeb0c721a3c1e8844d0efe560cabe83f90f461ee4ab54db58b3636d2aa4c04f2a9155f61e4863f0c7200bc775868f04d60f44226877f08021e8c3dc94e52b161abc4658a65142242d4abe8c0b27e6023aac5d5730801562615695878b364662ac2c7271e6a2ee4a958a592599560e01787b51dd55606029808eaaff53944658a6514c6284462190b51dfa537285acb4f16b242d45ad55679dfa22d2775c47908fa0024775555389b214e423e55218042008c1e54d27899610fc23c47ab9a4e4f1c01a87ab2aa6559ca9055538e261d04ab855218f56349c9e38035296a0d9c4618e110c721a3c163834d07fa0fd41e8844d29fa554ca72877f2a421edcabe8b4f16b22d6c46587ef29b155f677e88cb14ca298c5088c430e4e22d4abdcaf907322adaa90d50d119655945328a112a41554e4538f02aaa3322c95c47ab9a4e1eac9e3803504ce09bcaa987130fca2294aa8557995862b045698a8d07120a0441d87f11cc155de2f384a8aaeb0a0457c557387f22382aa8c0072aa252d2ab4cefd2ad22d3a905d5730e5e2b945a68acf16962cfc585883d241555cea688a0caaa7554cab3c71d2ab9554e01787ab0016001ca5a80bb2a920084aa084768f57349c00595532ace1c4c3a09571006a02dc08a863d1c22142c10984750fca1e643d5886eaae30b1c135956f841a054aab3d5531a4e002c1e8844d0efe0f2423c92790c72045401a83fd0f461ee43da95672adb1a3cab5d4e52aca232c5328a110e4e3bf4ab4cb590fde2d6aab3c8c306ce18faab2ca9d16922d2c567934b2ac735447eb556196a62d4484b8afaaaaf2c7c5638af116362c8458e8a95107a4bbaaa9d5570f5e554aaafc8cb119254044209502aabb09bc13387e4aaa7002c23d83c90042554aaadc7f1270d55661568a70aaaf002c23a80210a66554eaa99555822a043431e5553800e3beaaa8d5490b9d553eaa5954d9f5e2bb2aa5cfaf15ca2b9c22b8aeaaa5f0b0ca97807102de0092aa4c0d90175551e3bf87a90f62551aaa1c7132a85551e7d78adb15be2b9c5748ae315d612249ec8d24aa8b2ae45588ab5157a4f64a9355438586228aa92cb591ba62d52693d5251a4e00c4003916301760364a9e554189ba173aa9fc2a7193954f645285ceaa4f2ae45588abb22e62ab2a92c00b2a4a1c4c3a095270a060e32a9dca9f15ce2bec7da8ab8aa731c043af55379642166c5975535963e1c0458e5405a80a2a6aa93d5250e821c4c69380330062002c0038409080a0b0c1c6833f004202ec31e86b111ae1ec4a9382f12a673ebc5395531963e374c58e552f97f654b619b82f0aa572b7c2cd8adcaa53137426585eeaa4f4cf41e655259a4e00cc018800b000e0f44226877f08f60f2423c8021004602ec20287b50f4618f434786b90d6215b49f194e511ae539c77e88cb14ca298c5088c4329bb1c9c45994d3a9a62c6a693c2c7179e537400583d1089a1dfc3da879d08ee14cc93c86390d1e1ae469381552a4a53945088d4f0e56547a693c6390d721a3c93c916306ce230c1638d26aa4b299446555239422353ca90951e9a4f1e74a7287b70f6a0f443bf88a705e2232c5328a111a9e547ca908b1316622d646938b54aa435394a8c551f96962ca45a48b0b2a3b122469255198e563bcca87cabb02c22a82a7fcb4b10962d22a6ec2c7179e0b1ca6e94fd22c60d9c46180b106e6001c226950f0d1e1ae42b286b124f2546426e87b908da173c01294e329fd546e0c88dd2aa331dfca8bd51529ed50d61a39434a9ef2c4ca7b8b5aaa2b539477e9511226629945088d4f0e4e2d2c5948b4922e62c2aa89c34705e1544677e8b5316ae2d3459794eb2715543ea6e916306ce02c41b9800b000e18e42818477004a13743dc85cf29fe05bc039550d969e2d545528ad7157e073615281ccaa1706449f75509aa025414a83cb310d362d1aa82d50308ae5356a6a8b28aa072d0434d8b2aaa032cbc34d8b44a9ff00cc122829f1cea01caa7ec71911455376a6d94dca9f71d8c58794f989122cb2a7bcb3116b22d1c5aa93d922e553d6597916796a62d5ca75884b22cd53ce5a98dd316ad53c65328cad29df53bc2ee4f319e622a12a77ca8329db) (ReplayFast.packedGroup 6 0x2be2663c31b0d9e331c08a86310d724ee401a4cc78d9e14fc89f8cc709ba17ba663c53f08fa17142f7431b8d9e14fc89f864307a211343bf8cc70cd2172c33996070d1e0454b0686c3006615b4202840911ba0cfc20e831b08c61ee43d18a3d05e6580a18dc44d2532228c18d877d2a2d5836b0381150d9e331ca0b86730b9619a429f864307a211343bf86b913aa00d4137960d2ae61004b0784630f721e8cb019253068a58465fd82f2ac1f44fc94c84770efa228c004800b0f760b2c1a4817517f60be2b06c6cf0a7e44fc66385c50be61ed446e929911460c7420056078d9e331ca0b86730b9619a429f864307a211343bf960708c61ed43dc87a32c0623841a28bfb18fa582e17c960982de0032b03c6cf2c0b14fc7ad95fd08ed580e7d78ae915ca2bb43fb8edeabfb0024ac955f780661022aeac0090882564a76ad5691da9564e3d58640ab1f00c40868e110c81331e367853f0792349c67092af08fa002426e87ab198e19b432081152b261b0c019958eab2717cc45194e7863a33ea663c6cf0a7e11f422694e70d1e190c1e8877f0f6a1e8ca72959316b642d46638b54aac32a7cab08b48a9cf1134367853f1a4e11f426e86430efe17bc3da87b90f465394ac98b4f16b2539c5ad8aa5212e237c5805593aad20f4476fd4e51166295c5288a11183e1c9ca7f88c89dab283c62188b321691eae06e810d01751b3e3d586cf1daa3b7c399955d2b2611ac9e395d52bfd57d686983b3076a0d9401285330fd1564e76f87af2bfa3b5436795e12bed498693a82f69dbf564c9e38ed52bfa3b7c8ec86cf0f5657d493055d5a3b20032930cf5b2bed3b7eafe868f2b263b541a686cf0f560f44226826f07ea099c1fe955d23fe3b7caea88a10172142c7ad837f09ba0e0c93a85cf00da00941d987b50f7254344658a63188622d4b00880124c22be455b91b91539580656a8aa315fe46e455e55ff977a0032afec7ab0d9e3b54afdcbbd2bf34b140065593ab263b52afbcbd92ba957c63da87a310dd57563f383730c7d3b7e1378b6700193b569e386cf1dbe1cccaae87ab2a76557476a5541822a54ee79b80349dab3b5401a4edfabaa1eac36795f1278e57cca9d8009006a458c2b695492a823b7aa9dc7ab0d9e57c49e3953b2beb118c006553b9eb618fc05d8021003e4a649f34edf9dbe54ec23b55f38c7218ec7ad95492a8157563d586cf2be24f1c019826f04ce09849dc8b671dbe142c00684dd0996173caa4806f009a18ec60686c30f72060446f88d52ba957c61e49555277200d431c8f370ada4abca9dc02327c54ee6137820527c51b3e3d586cf277254ec46183b3076a009429984692b3557be23595b9ab3252d2a9dc7ab0d9e1d049dc953b2b721ccc1e8877f0f521e5c3d887af1bf600d4ac886b10d1e1ae4aaf94d129ee29945198d4f2b633cc4aeb55a59aa24d2aac8cbbd241618e2a9dc03304ce098470892ab0c7e00341b380b108d256928ecc0350aca4aaa866d1d921994ee6a9d93b9083a230a9dcd53b2b721b3c3a087ab277211ac23884730f2e56442048033001a384425595892b6257bc46f86c2abdf3834304804d0be556c63cb95bf2882184caa355918f2e0fe43e088df2a8e182482e95b0ab132fec6b7c2bf1add1f0615c83370f820bc29dcd53b0d9e1d0439987ab27721ea43cb87b10f5e5644af795af0d5e5622af7d5b9081200cc7088345083a571aaecd5370b365762af6c8cb14ca298c6a78c432bae57a4af5cb5915ae2d547eb8aa4abd322dc32c8b1f1d362c82ac4d5e92b122ac2af4ce1b03922ba4a958ac115ce2a3c8cc8aeaab132af45548aa715762abc54595891571579e1539490abcb25cc2fb55c785f2552431f528195ce4a0454753b9aa760fe4adc86cf0e821eac3cb87b10f5e5794ae395e72772551aaf3c33f265157963999590abc716642b755e18a66110423a55df95ce210457555dba6d218f2aebcb4516822d0c5669595153554eeadc86cf0e66100420280331c2254ec461863f01b6440c05d553b8f56100436787332a7611ac89055d580de01b41e395a5848a0092a9dd5a50d1e56e4202826b08021b3c3a083d10efe1ea43cb87b10f5e575caea953b2ab72bb40e48abeaa77556caed953b1196577453285fd0bb2353c5868d25161d54ee46595dd14ca29ac2cd9167195a353c47e85dd2a4e54ec24481c915b5576eaef88cb14ca29ac65688fd2bba166c2fe95db15de2b6c5568fb51525577e4658a65195a409caeecadf03922ac2aeac33b2ba9576e59794eb0bc9556e58f8add15e2556c59055d98fe22cb2aebc4010d5e55caaeac2b91caa0c9aad2d5b92b4a1012ae9cd511a49574657487f115d557365798aef15f645cc57f55b980623844aaa55b5854e0e141ad55afaa9a56a40e48add15d22b6c5738aeb25522b8aad4cabd15722ab455a8abb25522abaad3cafd26962beaac8c8a30c7618e402b920a8d9f1b3c3d595912969482e220800c8d9f1b3c9e3920b296a552445289e4a4171b3c9e387ab2b5256d4ad384092b4a56bc9e395a7081200cc3618e0d2b72102401986c30c1238341e8844d2416325418685f2a417182434795690efe1e94ae895cd241557462e7830d00de5706a4185f2ab4f237cae0868f278e0f44226877f2b8e569c26e85c9067e57443d29516aba355a44658a6514ce)) (q (ReplayFast.packedGroup 6 0x2b3c22b8ad4acfb115c57f565199165942b3dd3231569595e590845716391b3e36794b52cae173ab3cc5671c2159de3599388aceb2b641ee8ac0ace756dc2f956718e3a083c3f2566f8e3a08243f4565f815602d4b2f8024acdb35446db566b95e659a66918af6accf0094b32c06d00192e3e2f988a301122e3ab31c6392cae18fab30c63b16ba013cb2fd02900194dee70d937aacbb2cb45a1959718e9596e191800d035200d2b2cc3e7158d595e0879548a06b1ae435d88692069595657683e715ad5946b2783e72ca1594e5768b5516b22b5c4258b78aca35944572564fac9e2b3ab28cf1915d1593e5698f431e2959365728ae926e21bec395564b95ca0f5c57c56499eb611dc29f8638ac8b2bb41eb8b00ac67212c6db559795d20f5c57e4edf82c22afa73cc67319c1266e3348ce08d9f18e4af980311c210ef6a8b88b71c0a38aa18dc44d0efe1b3c29f831b133611042218e792b1e0ef43a0846508d61ea43cb87b11bf63b7c00f9633006a101c46b868d0d62565ab12d4e711923544b1254e7a9ce210441e8b50ac4b23245338dc311062d4c5888b2f1aea2d5aa73cb5310962d5a917d4bb1b1657da76fc64307a22eac01280b101ce19bc32092610d1e232c5328a6313a2353c62195d72bd657dc6e48c9707ea00d435c8f7714f247a4a734c9794d2280457896011ab62bba1dec31b133639e4ac78443087e110400586cf0c860f44226877f192e19a43398463077a55a4b12803520ba48bc76f94f6a45f37ec8d488a30ada48bab12c3f511c10ef618d899b08861b3c64b8dfb282e172c73c958f00161edcb12840707520ef4b1581812afb0d1417943bd8d9e325ca0b831b1336110c6fd8e792b1e58942038295001600241de957cac4b1edc13088a32c560ef264bc31b133639e4ac7844308821b3c29f844d08fa1ed43dc87a30efe002c64b864307a237ecb129644ac8f1ac42b75645aad2539476f8ed5143257aab12cdfb11ae0ecc203963f2c56228a64bc3d11756009405880e90c8246c4ab6499b86361b3c29f96411336325c39987410f2e0e34b119416992f266c367853f2c820c6c1a6864307a2113489f847b08ee19a433994170f721e8c105962311421c7464b85110c6218d4a20837f070649d4a3f9624ac870ff401a5625aa1a35fcaaf4c978fce09bcaf8856d192e00324cdc31b13361cccb16505da0ba5102917c3710c81266e367853f2c8248bc18d8643089a1dfc89f847b08ee19a42e58673282e1ee43d19625057649840b7899aac4b5394ab4834d07a23b54531964307fa5894aaf56439dbe5432b15c2bb2c5559063d487b508ed58fe1338261048958f63f88afea3630ff416091b0ac77190406e868c9cf3110c22087e92aba2d9c1b98641022a39e2b1cc7271772283c52c8a3510fe2d6c7028b56ab2f565c320563784161fa2b1ac56f006958ce13083bd114558c6596869b168558be203958f822a563ab16cba5114540ee81d8b28ac570b1c0c0562991421c74b035627806a508428887e6ac4b0ffc82e85eea4c30aec9305623aaba082cb10c7e50fd21444437561f822200d2b0ecad30fe22b52aa0c83b23bd0ef61b7836304890c6e367853f06361ccc3a083bd2aba55043d8838d0cd21384a9955418016550420d56178c621f8c2b6886ea45f171491755939a462b7aac4c2f105f20afc03a44e191463c2c928441b8012144cac943bd86361d0439986cf0a7e106c270846508d60ef43718797022a1b0cac48de32a8d0ef63d887a9022a1a3c32183d10d5e585c5d583bd1bc6586e465961994d2280453c8a871f5e2b8c6ad8adaac2f1ec43cb87a90d1a039c07495af1bc60be41a2840098df31bc6ad55d58cde0092ae8c1150d72275401a826f0ef9539e5828b27165a2cac9548b2e89c3106c08a86cf06361d0439984e10cd211c42e585c50f2e539c36195472b120cecae754e7822a1ae445184ab29ce17ca204d5fd2ba222ca1dec40108120ef421082670489106e36795d50835583e56e81c9155d581619d9328abfb3654afbcabd1b462aea769c0e701d20bda20dc31b0e821b3c29f864309c219a423885cb0b8a19cc76987972bee1004ac4841b095617bcaa355f788e21d04afb87b10f2e3ebc5748aed15c62b9c5758adb2a76368aafbc7c111c1562601895f6aae70ce4ae7553b9cba38c2a5dd5271579511e5ac8b1316622d548b98b5aa7732feca5d4ed38f520c6a764cde70c81138618d87410e661b3c29f838c8837106c2709446998f054c00644e1857e106a18dc6cf06363b2408a86312772138473c8b6689c30c6c3678ec90c624ee408a953b282e3b4c33985cb0cd218cc663853f08ee13843da86c3081210140068ecb0ada28f43f38059243208c418b83212b12079caa7553b8a7e3384957800b2a753b26663831b0d9e14fc89f960509b257f433486750b9619cca0b84630f6a3b243dc87a32ae600c40178111021a57c4814800d00b20afcaa75573a82e102413790292c1d478634d93a89d93585c3dc87a31d9209bcaf884051da6144451e833f23c219049b483269d933b24ab98034ac2f43ecb0a4ed3841200d438e8ed2ac1f583c20455bb857256eab0ac111021a00341628058ac2736ec006560faaba4ee40068093114218d402c560d871e0e24555560780b20032afec3c92bfa3382a8bcae512ae) (ReplayFast.packedGroup 6 0x39e446188a5114e234c46a88d707065a0c71a847b08ee279436787b90f46598c07296610aca009481492311f5e2b945478ae7039a2b02814d0351e1e1b0c8148a3d022649eab41c4cb2e6639e445288c322a214ccb41966313c95a0e26597331cf2230c1e191510a66379c45384790f72228cb31970d294d54f6b25956489975cccb4184cb0f4654f2ba0cfaf2d9a5b3c5728a8f15522b6441e9496ab9729945318a671422310c6e195cb02aa0bc4b9fc38311695c8e7f38b4a9caf5b0404744cb9cae5a0cb9984cb0f6a59047ad8021004614fcb9d86090c7218fc8768f1d0d86001c773803310ba5cf2786c0331e195456b9195932cba3c5c42595028997395cb41973309963d6c23b8021004614fcb9f5505a9ee5444a829514ae7f5cec30486390c7e43b47878f1d0d86001cb478ee6ae7b08543f3573bacc6173ab05d4d91501132e72b97330f72553cb9d968308da1ee4b99834517f631f426585cb2c16505a265d68309ba173c2659724ae77395c470573996aa2d3c5ad8aa516022b5cb9bc84125dd5cd622b8ae4ae475b945328a111a9e4a045428ef32e29132eb41846d09ba173c038802500de132c72b97332cc25c8c7859672ae47003478790289caf5a0cb99899b0c2644ec72b87a32cbd5c86b3596cd14ca2844b268f152dd7072455b5691835e0c8a72bd6830c2644ecb99899b1cae1ed4b2f4e57ad06184c89d97331336395cb2fcf5b2cc5395e46f97332d06184c89d899b2e4a5ccc3dc96912d0611b4309913b13360c6cb30965f29f21a3c01a96eb1e2e5cbc532897d2e42395ab75c8a7224e407c45095c2ad235a0c309913b00de5ccc4cd97192e495a0eb9984790f6a1ee43d196832a9e237cb41973308f21e8c3dc87b508f600841e48ce106365a44b91937b1b06583cb7586f72bba18e42cd868f12d6299478b57238efe5a44b9196e4ad23229c6f3832526d218fab41d73308f21e8c3da84dd08f6008469383c919c25a0c31c863f2d223b9c78e5715959e0f9cab2564f94ae29445088d4f183e593c5bc9280ad3b0d1415c86cb25e64ca2b41d73308f21e8c3dc87b509ba11ec01180210792554c670831b11be5484b419715028e05fab41cce1079211ec01180212a420a84b8a817f0286050400387e92d3a5a0c34486b104e200d2260c9b51a9e575c2608d251a365cd4a758b2eae6b353c4da8e5b2e0e06442448a96ae671ec43d4873329525cb2b98cd8b1b455cbe9bd8aed16aa2d6c5528abf15ae59540c8884116f20cc46aa572d94e65cae0e48a6eae530f7471e572791be54cab91d7230392583455e8ab915162aac4bc8aa6ae4b598ca5a8e1100625522b91ca8f15ce2bac5548ad915d22104a4d572183922ae45458aab1c522a9ab8fc1c914e55c7657e8ad316a225e45504d83ad32479c6c155b1a9ee539cad89592ae371ccc45157199e160032b8bcb5516b62a945ac8b311646561c56b55b194ca299c6a78dc32b615c566f3966305ed395e72b8aa8aa7b3d6c23b853f2cc654f2b89cb49153e2bec52a8ab8ae23051445150f3953a2be48798aceae1f0ae419d95cf11465c360a38c20ae17173cb84cf0b2b595c1e587959515255c162cd85fb14255c0e51a887eab3b379c4514c279f7e2b6c5768ae315ce2b745758c2715bd3efe7df8b052b3a2c52b80d69b16395bfeb538b30adfb2d6c32c8b44ad375a6c5aa56fb8cb22a226f3c63f21da379ab7ccc251a794e169c28956adef255c65e8db6adeb21046db4e29832238a2b79c8b72c1a2aa46e48ad89b7f2d545988b5b168e36fc58956f1ac1a5abc55456ef916e22cc71587f115d6255c57f56ed9f7236dab75c6af0c715ba688e9047118d5b9e6db8aaaadcb57ac6a89652adc735445bc563396822b8cb198af6adc32b6c1eb8aeea3d32d645968b4323d22c7ab6fc8cb2dbb565c42596c6adb717c4b6cc56909555b5e3f88e40adab4c8c55c56d38fe221fab35cf212cd62ba2b68cae91a362b9ab67caeb03922af2b66cae903922aeab65c05300194f269e48abcad932bb4571865915b95b1e57383d715f55b0608996c0ad8b0f7456c56c39a462b8ab60c10b0c795afeb4a88c6acd734e45755593acd636dcac98ae2a3cf14448f34cc785120912107c20f198d479628891e4ad7b1a6c56f5047a08e2bfab5dc2b906720bc2752cea513e15ae606d8de6acbf53e4359965f0c7553e628886b10c71331e3f292a3198d13065a88b0f1fa653e426056b79682329c58456b5a33229b2114c883045221f2b59c35f06b6094c1004c278afa12248f48c2709815ac656f96a71b295abe1cc8ad89cb72b145668ac90afa396ab56c48927a95aae5628d0315a1396e5628e5b15a15aa658e8b1516324fc4581546da8da2b72b53cb270cb22c52b52d699006951b61c78aae82cb51b40b256a395fe0f4c56a569fad3e2b1aabad57515393cf601a8f3d00195a860ca807d22a55a7e1e98af0ad3b1accb41569b8cb22d02b2bcb1b2cae2c8ab4cc7e304d21fa2b4bcae516f22b3ab4ad69310822b547898aeaad272b9c7898ad0ad23338423d83c90042008c31f90ed26d23c7400385f31e1e1b0cb47c7e700660852b46c19d02a5597e017886f2cbd598631c85110b9e57ccb30968b805e21bab44caeb1b2a2af2b43c0b500195a164009322ad0718f437a810301755a060ba82f0acff))) (q (q (ReplayFast.packedGroup 6 0x1ac401a86af0c7e02c43478443089a1dfcab7868f1bf6228c15d97752f3755a45328a631422310cba88b4f2f362d32ba8d7511e2a2aeabcdcb4b156e582c57c556daac255b4ab2973908ae5022ab7c44300161dfc232879708d237ec34481b5004a5dd4a73820314ca299c1388d4f1b8609cc11d944706f20aecb00887f0fe22d445508ad3032255baa0dc443087e11343bf846b08c6119c01297990f4a0a1c344941b07065deabccc2030f76228c1b5962b048a5e5e131825f0ef95d4678a90111541331ea168cc70049446e35d905c8517132c220828b0f6a1ea4004975108fa008488d564dadbe3ebc5328a112c995d464529750af2b5454625930aaea3132c22084431b8a0a2c3d486cea6174c2ca918a652dbd4c26574974715c90a2e46988a50f521ed4145847d0046132c22090ed0c7e02c42218dc511b610fc18d844d11ba4c242f98dfb12e54c263ce87b70f52002c3bf86c30066085cb4193088517132c220863f0162119c01284431bf643b46e287b70f5210fc226828b11ba5d42145d05d11460a2c101836b2c560912ba8c34d0f3a1edc3da87a90d1e1dfcb41959faaca5434a918a65118e479cba8959ea6172d645898b5516625914425930b1ae95e4e775863eaf2329ecbc7c5fd14ed562e2cd8a7aaa332c2c58d8b292b162d22984c3cf06f20d34a7282a305825434ab295192e865d149848a0caf1b231c42591e6af171bec5ac489391261bd2b6fd6df118d5e263f797878df620f4952578587ba2a9abc1caaf02c22a52bc0d27506f15df61d48cc6aeeb232c8f38d392811331e1018cc6aecb2be46598aceaea34eec4258b5507322beaacfd7472b3d5a962cd8d02a9c319649d45423956e2afcba38abaa837080cba882449dbf3b7c5a751e795fa32cc5694dc5a1da479cb5244dd801a0ea473d44cb839a132cbb294231b8a2ef431c863b2b22506c5ea8e1106da53f411f803329c2592426e83c8a9c31ccc3d894e09b8b508c1c19765039a132c18d877f0d1e402c955863f21da0dac1b6977511ae0ecc45288a711a62354451971b0dee0034a7e814d0d120c8cbbe86b9006a09c413982a10f723714a7388c714ce29ac6e188fd2efe3a1c44187ef161615f459f577f957a2b54a048aff065e104a6e2cb431fa62d5ca738dc5118d5df6226877f2efa11e43dc8f771506539cab295572e8a166c4638a65142232b46a7896b0e4e2a1c81392fb060a1fbc569577da46e2792bbccb29169a547c9ec8b3eaeef2d445878b2d16862d5ca7393d9194d137626e92370b9d5dd60e694232eca402c31f836b07065ddca7e836d0d1e11343bf97752ef25deea7294e7118e42d65328a631422310cab390b4aef31a3c1c1877f0e661d043cb8153030e53cca928a851d36294460f9132aeeb5d940e684cb2846402c31f80b12c82008c46e83cea9c337eca705423aeca073418d97752b22506c1639422aeef402cacd5775a016566c16383792ee705444515767968650146e95765839a5d9cbb28bbd0c7218ec5ce8bd5016e08fc288800d0e3a083abb2c31b039a5d94acd831b039a5d946f497719746228abb7cba319495d9e0e6831b1cf65d9caff55f190de57c43cb8f5aaedb0dd43f4576b974a0deabb3c31b039a39ecbb3959aaed31fa41ba88a2aecf18dc5d1837aaecb49e431b8d269bd3228431b8de89cf70b1c73d4d27858e349abb1ca9f10962a82bb0d4e7118d506e31c863b0a66506abafcad307ba2bf2baec0b707013a1e69c883d1d0d5d6e2b4856d0ef95d661638719246206ac01a5757840e054abaac2a515aa24745465753a9ce35f28ccc2a523314f5e5878b5727ae2d0a5edc7f117b63a6aba8c1d904e13b7e76f8aa4ae9f3f845cd5409a8122b52ba4cafb07ba2b42b60d6fd1641598657d8b532c170e6474d52c3ad562b22741cb5715fa4b0c5504d2784260e02265c1cd06360aec2658d270a7e172ca0b92751d064982693c4cb039a0aecb608d2709ba17244558f5b05ea228c95581470019349e0e684cb0576173c037970d0996173c03781cd2d820aec18d8d271eb611dcb2493eb2cc2582c00656618d7212acb309582ac1711340e684cb26325b0418d85cf1a4e59243478f5b24f2582c3db806f05761dfc72b8c4b2d0605440a383791cea0e0cab28a852e8e2a945aa951b15ad55965678af907ba5592b05d4e50efe55a4a73960b118d349e03780711a4d5c36a7e800c9a4f0aec2369275004a508c00644cb899633843d78cee8997073418d84cb25564c64226877f2e1a11ec23c95531a4e008401187b50f721e8cba4800d24f25d3c1c183a711775394ab4974b0e4e2ee45078a59146a22ec5528b5516b62d64580883b1ca15d3e15d837902864b2a45dcd1311765d3653f8659163d5d2ea72956916922d3c5a68a9d15f22d2ca69883b05023b54b815749a5564c6415d9729001a49e4a7286892c8e00d4106837907060e9c15094e72ac209c40c381a90ebe5ce450c8c432acd5d1e77988f71a255d165958a9715e62cb49c18ac8ae872c7454a8af1163e4e0c5635729816e1acc31e570d839a5b0615d971aad070aec451566198960cecb60965aaadf2bf45878b51165a2b4c2449728a46355bc01a5029a4f2003273cc7e32d3221ba265c2bb0a660f2493a874106f2360493080b916ba081c90541cd86361134b9984cb115e) (ReplayFast.packedGroup 6 0xd14a8c4c9781d2038c321877f24520aec160825d2ade5d845328a631a9e310caf595d72b9a372464b4289843218cc18d94170512118c9854289843219cca0b8675052a1abc04a86330c6214fc18d844d0efe508c89f84772532446c004800b11465a64ab587a523d2229c470957f11c20a24347950f07062fec16590e3107242d2ae3cb470afa2c4aac6ca9d16165c8c59f50b59f5e5b344638ae50df642d2abfd42d06f955ae3bf87bb050e229c470868f2ef60e0ca87cf410855541669e859b22853c5678a8b4aa9af2a5458f8b1b15e2525c5574dd99aea12246ec499b95b62b8c56e8d9115cd22eeba5956929ca1c9c5dc8a59069a0dec15d82c111765434afb83991c0a2bf214ac095043218cc347853f0c860c6c226877f052a2eac33686732ad63c340058443133611f43dc87a32c2e535c10d88d7053e5d048a888a3048a0ae40aa8a832ece5376a72953d2aae5c14ba254d7a9ca1a3c3bf911f18a20b0446b82a31eee2a0cab295572e8a166c7d48f15aa1e284a4cdc219052a19b45d5956b0886002c7868673012a1a3c29f86430e821e5c3d887af2c2e539c4cd821b118e29946a788d7053e09148a895830efe539cb0d8a852d8e5b841eb8d7515bd266e10c82950ce602543cb868f0f5e1dfc3368bab2ad6110c78696171f7e1ec4319831b089a447c1608a8309822994bb04295812a0864347853f06360a544cd8f0d29ae11ec957847d0d1a002c3dc87a3003e3c3cb0b821724523c52a6bc99b1e1a086429f8295227e02543bf85cb282e55ac005844308c653743d2957f2f4246a4a82970f29ad55fe4cd8219282e55ac2318443052a0254347864306362d9c5c991e51072082c11a82310d860424ab7941bab26298c5348c431402506cabf8b13166235645ad557f950222cc9b58801270a2bfaab7c8a7085553764cd8219282e55ac2318295012a1a3c321877f1e1e5374a7294f72eee539c9c9956daef22d22ab5c2190c660c6c98554dd843218c45b387e7041607324cdc295012a0864318868f0a7e190c226877f133619a4221967708fa5a643d194e52ec23b545314295812a0864318868f0a7e0c6c39987970f621ebc14a8f0f1e1a1f8ca11847529ba3c52a11c2190c660c6c235941726170734984c4cb1746447a14ac6e30431025610c86330c621a3c29f8643063611343bf87a90f6a1edc3ce9641227e4a6423e80090b8a19d42e594170ce619a404a86bb20ba3d4c4519699052a4c24b87808ca6132374b264295869a37ec10182bb2c5654341be8cc70706559445b97472846295c5508ad30662058492d409584321ea429f87b508fa19a433994170b96590400580090f6e4a643ce86330d1e0c6c226877f1e1a55acab6821b052a5c3c04a88dd2f290a5698581811f5e0a54122954d07064c22ab6c68f069a37ec88f82bb11ba567aab5c2190f5214fc3da92990c622222a93cadb15262c345628e2915dd506e5a38ae3270a2bda8f4c26904ca1df25e8c3b317a1309e425939289970b1c10383808433132c004844108860a2c10c863891271dfc3dd94d7189646a2367cae325522b721a7c61311250a2e461863f21da228c1b5921c8433506c145868f099611042218dc50016002418d844d0efe0d3c01786cf043247a461387b90f464e04aa788e105720cfcb4e801f00ea30829c0d56b27025b92613c44d0efe11f40108de7184e1e94ab7954b2afe4e06b289760984f008c010877f0f7605fc613952125965d02613d54b2ad24e0461383452a4d552eab4978716b5549eae5966aa3d311043bf874108ca1e5c3d884691f6647a4b029519adca59ac5328a671a9e370caeb92811e4657b4715838915fe2bec7188aeea3d30d145fd95c69f671e5c3d895ae84331b3c1a78441089a08647d987b90f461a3c3bf966311be55b4bb0970f2f353ece017979284330d3c22184410016002423287b10d5e1dfc3cb88df0d1e5d845328d4f0d1218fc78e801f04320a841388187036a53ccb688de30392549a613d5692e410d3e347844d0efe59dcbd086cf2f4a5e8cac68f150f721e947df94e529ce5d84a88977b184e5ddcabf8a63069e0d445128be52a313c563bf844d2f46563400580091f663c543d181b325f2552a78ac44d2b1a55a423e8fbf29ae008401182b9067605fc96595cb070622d452b8a1113a247a469c8f1516995e9635c86bb00695e8e00587b10f2e06cc2328fb325f2551a367c46b0d9d535eab48faf2bba5b34b678adb29ae2b8abd0c56d10d91b3e45286ceaf3b1acc01a55cdad0656a2ac1d5cd15f955be1a09358a9bb110c3d894dcaa0b110c21f800b089a1dfc23584631bf65e72a0dd56f0996110431f90ed0516110c6e2941b2a0a00cc3618443087e37ec4529582af3f2b3432c8ac6af0f2d645898b23169e5e1c5a355058d1e11343bf80350ada1ae4bcf87b90f621e94a82579f888653766fd8fb3888610fc00591a9089a1dfcbb08a6514c629a45088d4f18862804af58fb32ad25394a6e4fb38efe353caeb844d08ca3efc2608b531f662c74b4d8d5aa83755bc26584410c7e02c4876828b0d1e110c6e2843f00160c6c226877f08d6118ca0d8dfb006a15b435c979da3525412ab7c4cb0882110c6e2831b0d5e0a2c347844d0efe237cab787b90f621e94ab494e52ec229945088d4f0e4e547aab7c44121da)) (q (ReplayFast.packedGroup 6 0x3e72bb3c2b91bc61c4438987352b86529aba5d5051bc55d1e39e81ccae670e3c47f5723a85a51da87ec57d21f95c8646588c728122104ba457179b8638c2b6ec7011076368c9d4937314ae2964528859f0b42353c6e18c1f1a36153446483ef179151de1609476ada3505c8b156cda82e18eab4ed63d162559462448d030ec2166c984564f8a2e4aaab26c44b001958f65818659161158ee1b8850d0c81325e387823f2c46325c869563183223f5c1528bcb2311534660f94d12a064d2cb184bd3858e0e041388bd2a5770b2495d5639a63205ec5d5561b8a26112c3f1856b1cf1586693c821302a614443f2826d10dd580e65f88c8abdb505c2e94ed5857602e476a8bbcabab125c22555cd8c7618e405885070049572e32184f10c71572605c8bbd223e0dec32094172ad603a4acfc5350d192dbe5b7800cab0f310c74d4235948208d40be556da4521a328c5c85f231555ae33595d4aac34a5c2fb55538a2221743f155318cd21732a91c39f116d546642b8912aa2b05ec930550f8ce24982a82d47324b153ce88f9416a9bb143401a536d80464db2a0dca9b16863f5c5664ed58c8214d493a88939b020dfc13382168e83033c5ac431b847e0f3a11ac23f06f908661a28c20812b07343d182190a7e0a5433a87971eb60254320874126d211dc00480bb020600bc0189299001644fca2086690ce6505c3ce86430636224c5b38b93107208d4118956f28365404a83959314c6310c45988012a2d224e3ce87a50f461e5c43688928e83073410c853f052a1e5c3d1929911463d6c04a864108ee002c3348673282e172c89f87a50f3a190c18d844d0efe5da46fd9799284658ac1b583752ad246a4122883904e613044598b59169e1becb1c44c194ae29645088dc32ea2572223dc035016e1902144d4d52ec907363a088d7012a073410c853f098211f423d95290f720a241e486410cda19e45d5800b00124abc321831b089a1dfc76a9369017600c40178e79053e086cba09151189609140aa953d29ca1cac5068c0129ba575a76ac095039a086429f84c108fa54a414487410cda235c3dc83c917564abc321844d0efe58dc6fd94e511460a8c7bb95572aca5414ba247418e82073410c853f098211f43dc828908f6002c00492af07920254321831b089a1dfc9ae86410cde4da405d8031005e39e40d988a711be0ca4b7294e72c9e0ef23a0c1cd043214fc260847d0f720a24aa992af079244fc04a8643063611343bf935d0c8219bc05b80252c6e1a242b780350406237c344956929ca3b54a739561143228d43af818704e209ccb1c887f1699130610c94f30cda07342609733012a19e422086410a7e0a2446b87b1001202ec017829f001600c45d587410e6639e410d824522a254caa79c2190a7e02540e6874109825ccc220843f08ca0a24a7987b10016002439986430efe190406e9369017600943468031005e39e40d9821b11be0a7c12283c718165b94b7794e714ae29446a78c1f2b0636dc94054f3a72e58ea663ca9716562cb456481912a711bc658c857d160513063d487410e66073404a82190a7e0c6c226877f0f621ebc1c695e1001210fc6fd864101ba02dc01296372a121bc433688d7114657941518a83150e29ec7df8cc709821a6c5329774998f2c6454d8b432b0e2b32378c0dd0d120094321877f0d1a4e5ca79942d198e00d42b785710de255bc54382731512543ca738882aa1f28d4621950d9b462a12a84d27505764b2aa79c689001606d432195090ade00d4101827104e608ec1bc82a32e2e48bc9c08a5714ba353c47e958326de0e64bbf841329ce53cc73055098c8615c45438a892702295c52c8a511a9e370c60f958329ce232443e94f387ba1fc45695381916e22ccafb911b073258f2984ca9503222b1a88dcabb1b922bf2444c17505e9073604a82190a7e4c2489f94410cd2222433986750c8611343bf911b039a0024220844308c6190405d80311cf25394a7b9511253e55b288dc095043214fc984913f288219a444486730c860c6c226877f2236539476a8a632a125d8288dd4172236082c5c953098432505c04a831b08d6073445d80b9001a0b1cb8d4889812a086429f87a9227e51043da87b725323d6c3348673282e172c33a8643063611343bf864111124e049b488dd2a2a312cb0196dd26114e061a68dfb11ba4e04a11d261057608ccbc05381aaca5d14a8695232b3e295c34d8e05168522263d487b51eb6086429f929911114c2e37c8ca6a6135534b798cbd2b25446ea0b8c9711421c74acc911e992f58dc31a930891771904265911f0592482a14ac7970f4611f2144c7a90f6a11f204ac2190c6618c4347853f063611343bf8095052a1abc35c86bb0512325c3d787b90f464abc01a8e791176446c46b88a32e820ae47d994e529ce54f4ab0977514ca28446a7872725f61fbc550819115a5446e346801f01ce03a49c0954f06763c0245dc8bb17a22eaa45dc6430efe1a3407180e9245222ec12e956e992f0a2414a86bb0d721abc04a82190c6618c4347853f0c860c6c3bf847d0e661d043cb87b12e3600d473c8c971756235c5e8911b1bc65864bb0511b9f665dd45328a6912fa353c50095272bae356c85aca95163a2b1c0c895309f672a8c5a98ad5032253ca64bc7b10f2e1dfc34680e701d2325c7d98de305f2) (q (ReplayFast.packedGroup 6 0x62264b9863aa6d722cc45b936b10020e2457f5887868605ac17c561186865842c42cb5316925c04c41c80111656206a9b986b15a9532628594c8b0e30cf451e8322abe757ccc38587f89122f2e7148bcb27a961f6bee800cb0f71c3caa95879963a5a6cbfa587782065522c3ac0db079561ce29a8640b0e318ecaa485d2b0df1f9490c874a912b0eb444a586d9d6a554aa55c6f90cb222dc52b8a112f7229444c189d10c0211645ff91610b76170c406889d0b3e0d6c1ac80c5026652aa862c3891886261496683590fda4312c35c2ad13d56186c308b0aa9e718cca7958698012145ac33d36d1da961962e98c2105ea05bca0b5863ae9a2d62c30cb4916365a94594585f96062c14556859b3011617658e8b1526162c0ac2dc3bd2d92534cba687f7259a2bc49a68af6b0b32a7457c8e29159d615e7a4800cb0ab583445a58538416612a6e2c71b0a263712c28cb4f17fe2c8ac27cc0514dd61364518df7817237dc95d584b8fca22841c051f3803e47cac24c2e31e115fce589969d2fe5611e50e8dc3108a4bec125887eb08b4404813584381e20482c20d6630ba53da67b48490970f1be45fe8b870e4d60fe2cd8fa6b07b173c2e6983ba1ba52d2c1cc69b14fd60de10592bab06b1fbcbb08dd31d0e29940c3827314224b1c0f34e6f84ca39ba7d3cf891f4d60ce11f823b03cd60c62858ba6b05f208c4c982871d6e1fa42b3886e930f0f5c1c282a7130d3b060588ec1277d56260ba9588ad7b5af4b19582d8a06141c258582b801a60a605c97e51892609e1fb982587ea00d2c11c457168960864348d210019199e00e89f30ccd607e1098152b03b1c740a956f596b62c04b7a8aec81c3037c07082f29cdb39b4929581b94e629d4b7a8a86b03329cc53a89571511605e5908457164560565978457166152ae4838ffb2956238ac09c81724f12256103816f11295d5e1639756887b123421e559f8c82039cacf5811858e0dfac07cd110e55603615286f902c20cc47eb85b51431602e133837ab0130a9c4b4580784060de27c5c2ad1f1560162cd8ac68b6b283c4b785b513d5600e0038074b003351cbffc2c9114541864ad90ca9a230a9c0ad97eb1a2227aa1b0cbab0c6218cc16ac3b3041658dc450837e807f1be44648a6514c628444e88d4f130a1cac2e185bb25f600fc44e859f06c204c447682d500c624e48305193941e27ac8c9872aaffb2b8c1538ab4aba72c1434d8b089fa32c3c42588c71fa2574a690c2c31a415fee104800caa6350b4a0e5437834600d22c8c5912a612e2e22c86f90c025f4c32c9161101a50dc7ce8a5714a228444e88d4f13062e2aa1bc4590df229945318a1113a2353c4c28b8b97fe16ec8bf859f026204cc97d88c50ab250dc07d836084af116437c869f0d421804be9865922c2095c4068a57142227445c542578df228fc6b189071226215cbf58a1914c64bec12b88c8afd711645078c251715343e2e185bb00c6343aa8cc8192fd53e7634f86a120723e74483951911915fe61d6817505760bc284acabb071e2ba2486c80d072222d21b0c89d0b4245fc098813325f6231442b836106b22434063909484131c74aa9820900694c5e0aa9316a8d3002c38d94688413217cb38416982d2082412257f78e36144c52157f595ce255c57d57f395b6255c57757f1aad62e7293cc50b24f157260738024a7630b24ae493b100695fbe38d85132aa6462c23d57ed816219029dfc2bb277e0092bf5c3ad0526082c0ba8244afd348ec36c8b990a965f564e397d4afcf447cb6657e581720b24ae48c4907025f8e35d97e1842200d27a4c71d058e3d22befd2791cf6142ca1657dd85925722bedca57019e47be1ef91eeafb325c406757d790aa123c3ae57d194162034be857d596d2160408d86dcafa7202cbdc97d191ee4c12be7ca0b11ee5efabe6d4171739575638d85132ba95f2e15d927528395f262a5875caf8f1b6c36c80f5122627142c0845b0a521c9abe2d15111853e7681c8f9caf8727142c057c187263e72a98c817012a54c2bdfc80d073622d2bdec3370572126c24b947110d2596a524c71b1491063e0c7885725f55eee2978726aa63205c285866b0a894b665d58b9ca593142c2a2427b84f64b226b1c3a125b118463089530839b1dfc2268d6303994c6e119931aa3df4b6c8f757b988b6202c39357b79ffe04743704fd1918e298c5128c4314ca28449c992b91de6344c5ef852b045603542a88fd123354bde5078c4325ed5ed608180d7024d5ece0b092b8af632a746ae8aceab9728946218e052b962f7aac3c07b064d0d4e53183532b0d5ebe044849700194eae6db82812756299abd6cb531a362d5abd5d47106495136011944caf5301bc2e957a7af4e05ec5d590d2af4f08fc40d870f02e6454428593e6af472eac461579996ae2d0c7e9887cadcf5b9c554579595d62de456a57938d6618eabc3ca2914cd5e063318661120d588638785132c364b14ae1c64101ba456a80ecc43144a407474d5465871251928dfc2b90e960bd438887132b8537ce39f8df28b5b210456845558e061d722a6c54d0aaa28dc6a78d24800b00142d641a9a37e5e040d4962089a717dc26985f0abdb5b34a0b8edca3e701c4af64987930e29941ac88c903e647cabc0c149237d5dfe1c782a706b15dee0fc8906a03b0e441c98351203a) (ReplayFast.packedGroup 6 0x59444868e94aca35cd457555859f7e56145858b4d16362cfca6994d51b222ca2ac2d815302e115cb7e8b112a0227d274acd3f14260d3a69fcb4d16962cfca698b2917973a549974a1388ae3bcc5ab490d921a38ac1a78d3e921b102c715834f169a2c6c59f94d329aa2ca456788410bf63c4c9d488ff14ca29a44048393195a2804c22434fb02a605c22b8b452a02243456a411f95062a243d48a810f6a047c2c8834f14ed223e6a9830e8b231824be9434f94e6223c08f834f0f6e1ea47d78e2b14f629b437c848914fe5fac538411f8f522a043da888f023e636c3d487b70efe1be42c88bcb2b0a2b7c5478add2a562b6c56c8aa926e212242fe84592f9e0cd41cc8a1320fa496c33097daab0b1be43db87b52b0a2a4c577985f155a25b452a55858f6e5614b0686f931962a5c5798ab1066a0a9c6a65585952a2abc5788a55066a0f5cbec4bcb94e61ea43db888f023e1ed4c6d8e2b0b221be43bf8bcb16062c14a938ac50b3661ac4bd4bcb8df2594454b8b1515e62b2422c82ad179638a4ac2848312f6202c5078c4323aa2ffc96d8158aca3594453658d79396267ab28c4890df229d45e58a708b23164453945b9868a2fec98b45918df21ed4c6d85910f6e1ea43bf965131ae2a4c581985f155a2834528896d054e0e3c0b08d9505ba16e439558d794f6632e37c87b70efe29e42cd8a6f14da0a9c0b08969141a2ffab28c34517f638ac53b965114f661fe2fe8a78aca329ec37c84892ca244dc2cd8ac72cb24f545108a1d1302299cc6b8f12aca31be498b8a9531962b1a98bc459190a0a8c4b48a0d139a2ffc98b85be990b116417982f100b6055464250a58282003208fc7a9111e1ed445288dd2fa6047c5728d3fa9a6282e57c94d52709047e3da8fbf0f521edc3bf86f914163ebcb288e2b1e46047c2b983891a7e42942cd987eaca32bbcb1e95d3270934fe69f838907ae32c4852d4ab162932c62448cb09a7f2bc4579865931bd282e56f8add15b62b8cb6498de823f1ed4438811f16122c0c58295d3158a243695b8f12823f1be43db811f0ae72a6c5938b19159a12242cd98ca823f1ed47df86f90f6e1dfc08f8a5714a2296c5088cad1a9e307c50085731d4e34fc54b8b151592063c50583e7214a0e4ca55411f8f6a3efc37c87b70efe047c4ec8a1914c62434b7f8d3f8d365942486d039121a22cc40598d8823f1ed47df86f90f6e1dfc5078d3f0ae644dc08f96ff2f3e1224bf5cccd1aa24f5208fd039121a047cbf55137a26e2a5abf5d8d914d228045328cad12fa1be4bf586a10db659440788ac931c706449d758d99d4e5fac5468ccd152d5fae37c818f31c6121c5cd411fa072287c50e8a0114ce3a9c478893f023e3e7436d4d3f984a27ac1568ac72f3e34fab2dc2b928e2596a60ecf0b1c56639494b86410c7203749b68eb5079605fc60e93e6afa763642f84e2b867638aabe8d7d10df25f4c30082572fd62ffc42989fb1432298c50886db031e232c72280f321d56396785935d0bee5794524840d0c7656dc285936d0d1a03a478058e38eba21545cd4e2b9e160ae4b8788a324f61c6cadb488f9506237445287a929ca1ed43bf888f15da2d6458995a1160236dc5328d4f1a4a329c23f85ef1661223e447809511b6237445287a90efe38ac2e6864331c60ef45288c1f2cba212cac958e3a88211fc1de8a571a9e349454255cb994e572c50c4fd1aba63f42b70c7c10ce218f472b80bb021a312ab61cadf194e287453396c29de7212c15c95cb1432298c68d934b030e0f443654e2b8f521ed4c6e877f30b6294460f98e11c562c3cb70934a9c573bcc5748e2b1686565ca5558e19696592c9a54ef388b21fdc7798bb914b24c1453f58df8d3627d2333cc250cce34f2c6ecb2315e22b7458f8b1b319e63729c5d53d27162c3c5778adb31a263763fb939ca71754f4a7298dd08b24e2ac6ecae915422b4c5e58afca7171fdc9c55877801202321a7c6691862184c1a798770b9d45668ac85e1030e276419182a313d55966b2c8adc8ccf199c2df58db8c1a31a4c6cc5ef252e103294aca93161e2c0c56d8ac50b364a547eb58d795ba2b1c98482ad0622176c49058d590962cb2c69d5cb14c563464258b0eb19f212c58f58cd92fa353c6539526b0ff2bc45818ac730fe2a52333c0d30ccd632e156908127a9103631c840d0c81227e47e889eb193353c3b158c7944628ca9bac65926e9523e1568389259a0f4ca4758c5905605c43a558c395ce2bac574883b31832bac5478d4115b162fe2b38516b17b2d4cc5dcaff15aa38a455158b996a22bf45698e29154162de0bc9572b16b166c59458b39c8e230ac58c0310012143405d8640b15f434c31d8e1d847e3872aeac4d32baa021c01a50458826105412480ef2089301e60380a6abab575400657bb8a565eeac56cab70df22ae2c55cbab118205d4b5d58a995fe0e1455e571d9c565c72b26c56b0ace5932c53d56b0c756296ab593d10c7134ae0298d2b0c8214d431d58a3a6da18eac50c70f114628f4c4fd2c526da570ac4ec2331725626eb588ab0ab87144c96295c328d162660bb9018b12f368c5a8589591421cd4178569dad825a74b7f970122e6618ac37c70f30dd3c7e3808f1eb12719d4a0b915b203208cc3f258918a22290ac47c5111dd16236247988b891a2f32a8bd36b2a2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eae04d811f0f761854171882d012a174403785cd0ce2004c6bb91f32ad253943e0877f11c22fec781800d31621654273847f092e11143208e6b0f5655bc1398a1329ce268c3ae4a13aa023eca171c11f0f760b8c04a846d08c620dc12182411ade5c62171c11f0f7618542e8806f0b9a505c6bb8f0b001a1c6c784841b0a26586c17182e50c8208f473589cb885623823e0c09b06760ae43e097470f6247cc398944d282e009492f97a913960f2c178817324f600342838e5693970ae419d944d282e5ea492f91f3004a272c0b9874b0a6e5b824e5c2b9067649ec509808e8e631cd439891be8f83026c08f82b90676272c41680951aee1f0430a943f0b9a174463e867111c254bc93d8a13011e5ef4a204a13857200bc1fd81b30d951f064e5882d012a35dc3bf87bb14261f04a7b4d778cd2184c2e64a1394261f0692f8671282e23840ba87c09427284cbbc49cb85720cec7858e2b1e121ee4b24800d2f5201bca0b81752b9d15ce3d8833b04330ae46e3932881372a2404d938d04321ec43d7811f0efe15cc367d4e70d9e237c9cb847f0d5a272c3f88d77143a353c5338a371c9a630a4e5d71d15d11b3ea7386ad0d9e2c0c56d8b0f2c7a2b143f882ad2db91b3ea7386ad13961b3c3f894e7143e4aa456696e32bad287e56386f11c81272e3568ae915422c7cc318b4315a65bdc47f86011fa60f9c1568b7903220e4c5328a6714d225f46a78dc314020c443b188831ab61b8407f848704ee43aa356cb5715462b54ab197948ae708643d8833b2ecd026e544938d04321ec43d79747023e1dfc30d809b0a4e15cc5828b0f0e024a522b9ca7329ce15cc36389cb143e2cb46638d510d59287e2f08a8493971fc4542457395d62d5c38091448a4f3efc8b394e72a921c043f893c12d8615cc2f092a91629026e15c94e71396026c5818adb160a2c3c2cd87010fe20d4c46491f907a240743658a19206d026e6ec89cb29ce0cec04d86c70a4e2b7c58a8a97165a1c043568a6514c6299c1a98d4f144a370c2d0859f1a4a3d7c78f87f311d6121c4df84fc8d5b231c46490f50a9a0fac3564527867612242938ae915ba54ac38085fd26b645641e88e3e8a4f122450f807b0bc22c7c2fe85268bc31c048b98a19143a310c5128a671d3644ac3e64527963e166c01485e113b227746568c25188626dc53285271ffa22d4be088c8943f0ae419d933c8137539c15c87ed10121fc440391bf15d22a8458f8b2d02e6576424485fd005249ec03d85e113ba27846568a1d14ca3d7c65388c911361c0c04d8faa9397539c15c833b165e2d5c5909537162253ac2fe8d75143e272c2f0807b267b4cf493d4dd99f7e539c8b395490fe2398c03d8dd9278155ce65e93049bb31c04a738dd92d85398e6058c4b030e0f44ad2870a9bb31fc4a738fbf1bb2368c4ac8a570afa32b46a78e63164d376638094e71f7e5bfcb4e8dd914322874354901d14ce4d2aaa4d777165a22649eb51679f7e2cbca9b950122cd544667d85f6a71b086408f938ca783574cb1e93a8a71b1c3cba3962109c14606387874b2c3605ccb094a219f7e2bac597953716222b545a283e71961160e3878de28433047c2c1938d16b62d3c591884114421ee458982192ad24df423f93972a9508663dc8b1303762d3c37c811f16b6210457682cd0efe0864c6d8ad7168e0ab48c04a21a71a2d3c37c811f16b6160c4208aed0efe1eec55281b50c1e134cab485ef00f611fc9b18a191442283c4c0872902aa5814c718ad6a71b160c08f965117062d34420936b023e1dfc3dd81b50c1e134cab497150bde4e7404597bd15f14dae3dc9317914a5f4a8ced5b7184136fe22b9817162245845a24b83823e26ce22b8a8684333c2c3dc82b911461c6c006947301124a5c2558c0b0c8200c40ec95492ae506d63dd860f0bde125c24d8e6d09a654a47158f0b11461034aea81b52b6e1f6c3f08219080209c4150890d847208ec17b4583921a160c5918b31169e047c5ad86c70efe186c420866716261ee455289b32ad22d6446f8b012c8a3b3a333c59b08b217f498595bd1432201440186669367047c46f8e2b2e71160e486811f0b0655a4b2889b329fe4e7446f8af89367160c08f877f13661ee422b981716221164a8849b3823e59442c194e5121a2e0c46f89b29707047c3bf8a128b07160c54042ff995a353ca2285e105fe1d8a2dcc84115ca2be4b258389273a36dcb7b8e3f1012201c5328a630cc6353c4c289070ec646741ac45839b7e1ee437c890d0d8e047c3bf965108ae2cbc5909537162253ac2dc84590bfa41f456a9881055a276450c8a631e6a26e4985938d1016160c42b8b828b73047c2dc8dbf068e1ee437c890d0efe2cbc5909537162253ac2fe931722b20ae400a8f0b11461c6cac096152782016c3218d3318fe4daaac0c347080a068c60598332b02629a8accc4b00f645622dcc11f1b7e1ee4486877f08ae1be45978b212a6e2c442fe85b9219f142c33586389c0f285c6ae495992b222ca6dfc90d023e237cb2886f91c5626ce22b8e9483530ae40d48c0b0d960444aae840493632d1c59885fb0b361be45ad8b1308b212242be89e31b7e381c34c869d136626c45078c0117fe1c9c985822d219d24364868a88a28b2a8c56a988122893a565518ad531022bfc4bd8e28921b047c3bf95850f72) (ReplayFast.packedGroup 6 0x2e0e3d5936b068e1ee404d88d3169a1be404d88d316422c4415c877f2a6e2cbc2fe8c8522a219dc31c850b11aa459a3d5c09b11a61dfc3dd87ab17061ab446b88d50316134c307840d0bde11142b18c658a2e008433b93690c75184612093fd0c220bc2356d4e70d592e0e3d5809b11aa3b746328b829dbb0ae419d809b11a61eec451960509a610340a384492339319646994e711ae0cec3bf8edd265205546324edd95be2b945478ae315d22b6434d82810fde3a1a632ca7518ca2a745508db70fde29945088bfc98cb2a046db8a671b863504618c7ef15092e0e04d88d705721eac46987bb0efe2bac57f8b5729ce36dc5328d4f2f5a34940c3847f18164fcc3658111011e183c2f747ab8136234c0da88d711aa1eac715818b83162b945478ac12e6e2b620c5c18b0f832cfc54d8acd2e6e2bda0c5c77f0f8230c45c1818b108231949778ac898cb210434d8ff498632a7489b8a8d108236dc37c8f9a83172e0c0c5973715912e0ea6a8acf14270ab40c8897f8666355a0c5c77f100a200c0c581911c5225fc50e8e5883171be456388411e4636dc34d859b0bf64fbc6ed8a6514d2062c2468cad12d62804838804324762e223e0caf915e62b0c54890471e461a6ca8547ab95d62d3437c8e2b1d29184602880748137026c54145e196aa2c74c428a5714a232b460f8b411656557c838859187a24b5226cc33114e1047e08f8a96883744dc5498a9709b22a8208fcaf329362cb2081cfaf1551026e08f809b0836040a26cc70105fd106e53787b12e3d0bfe8408ca682070bfc0818bf70c12026c26c95290835136617f85910205106e2e8804d2915040e08f809b08361ee417f954f0cd2184426c91771862040caf945b99dba18ea20dc2ff023e106c5ad8b4f16262cc437c848913de28649ec8a0f168e07346bb441b85fe047c3bf841b17062d345858b2929aa44ac59f8d2327b2299465690a0883719a46bb95f31eb643b217fc7c10f720bfcc6d8a130f810bfe2dc87c10f72047c3bf87ab05fe19ac20d45b998ca1b1c3e087b90136047c3bf861b0b725394ab485e1272e11fc46f90cf169e2c8c589914526f9433eb28985514ae29445088c1f31c2115c3938b211fa3116458845e19fa25944ab494e7217a2d2c5a68b0b0bc22ca285ed81508ae605c58894eb26f916e663287c10f7216e4867841b88fa106a632c11f0f821ee43ed935d083616e23edc7db2d82552c22b94d285ff026c08f877f0c3626e43d586c71fa24dec3bf8a872ca2115c58d8b0b159e2ca4895859b07ce17f42448acf2d2e299401482fe937318ec31c92972bc916e696287b90136047c3bf861b147a36fc3d586c711be3f444dc845716362c2c594859b0bfa12246d980290d5616e24dcd651165e2c84a9b8b4d16222bfc55e85fd0df211641eb82a71f123cd463289b914c620342948663217a47d26dfd2c50c72228c94b871d28e600323e0c11f013636fa20dc41b0f8128c65978b21169a28c45884de18936125c28b840c8f83190c3e086c7023e55a4a72809b0efe186c6df87b931b6237cc6e90f32ca248bc1538de0a1e72d6c5a78b13166245143334de1a6e643ccc5a4dbfad9e556cb2884572dd51f0608f87db0f721f023edd5692a9622cc6df8a59169a2c2c59f97171695106e20d87db1426186c3bf811f0136190c3dc86c731b6237c6f0515984d606e26f0cde122561be48a28457281231928a2c84116b544ae4208b4c9bc33784b2896f314a2307c72650f38df2115ca9b9372a06f1904521805701763de6018968a9bc32d6c5a78b231626199c5984a138f72047c3bf93170f55268e38e840d0bee4b042b5968e8fb7106c3dc86430136047c3bf861b0682284c6f086c72ad6636c33789a3147a228c37b871d001a01e47bc85110c6a1f6c3f08059010a00d40d1828704e20f446328fd196b62d3c5918b13166221043334c65aca25bcc52b8a511422307c6e382a712d63194a9b4f79881a19041928327016a068c2024de1a6da1eac4d894693042449c38e800d28e64a5c960856b27c5284e20d88df1425371e6f08ab694270d043dc811f0efe4db43d589b128d260841fd83f9006a144420693e30ad617da4d8c543106d1eaeac28b4f13622c8a20dc8a7023e026c20d954f11be5b3cb9784570f55106e08f87bb0f82185c33586ef0836228438d871d24f6003420680130a22139c04484b08837228c16182c5001a106c289840d1dd20ca41368f788f83026c08f954e85c7353cc668cc68137026c17197471aee47cc3d887af0f82047c3bf85911fa2284c1a295b094270b8c04d97471426371a718ca63144a3c7a509c09b05c61afc08f974723e61ebc2c88fd10efe1f043d88d771426539cb728671282e05ec81b806f11c22fec006989531621d2c25787ed1f4213c48798f1f144e28946a78a352bae533c7189706a1e72c3c5968a3916851afe38986bea06f05eca5393fd0e953f46ba3915b2301371e45285cc91130af478188a3029a60ca171c2e30f72026c08f877f111220b404a8d770b22539430d97792eee53dca738fd12b966052444c3470f72047c4448f5b2c92025431c8467106e172c9fe48898f7216441a391f313465c64bd482bf00de2224a0b49a3949262c425747aba1e62b92171c09b023e1f043bf82e313460d143d549a3aa7a539cb9c84570d59)) (q (ReplayFast.packedGroup 6 0x47d47858641252e144c2fb95b7001a0afc90651f5b1a21e0ca554bc7854622745e382f29e031be4166861b15de1e0c90d916117162bf43f68e4b1e1651a4532800d14220afc97a8bfe983b23749b693ff1152183c8488c1d19b23c049c580e700ea11fc02685f6a1230ae417980e700ea0024a39808910d212ac605826b006210127facff515be2bb4a958ae515b217ec34d92b72de6231c63a8a5710ae0f844e88cad1aca420c78dd1530bb92e0e43888dd1e36190c0148a0b212222b2505cff514162e0a78dc029115229cc30c86431fea3c6c8fa8a810df24b1e94a82a723e22a2294acab1157e3ef455551f5a6da4ffc15c82f305e2039c03a868d000e0024026853f0a7605fc6058c4b03ae09ac2748405006212c2603c61b14e629e41968faf06822a0437c8c069feb3fd456e425794e629e45448a7514ee1e0c12b9384a3e35bcc52b91bfab1625aa8b3c9f51625301e5448f2326f65bccb068a5714a225c44b58c1f130616849a58ea711920d641ad8a6f309e215c0e19023180d424619d83412a653c6e6328a0b9fea2a245058f1b21224e148a1c69b14f5424657992b719993c6e5648ac3256e3c6a840c6f908b2396a504c78314113fd65918b1515e23ef634d938497072e0c56f4edd967e2a6c57b8b4327062b32632cae716aa540c9c28afa97072bb45728ac115b228c695b8cb494130e24a554a07958a2b24c6f8ace930f0d141a4953292a71e2c54e409b96462b7447f8ac68053026c0148673114a173c31d85cd01b202545bf9724920b28c45a948d996522ac45798a97292e2cb240acab70fde2aea3d5cab71516394455540298136235404d80290f5e4c5c1714667811249ea171c8d70f521ec43d7877f05c65b3c269c92f1f7e21047d78adf151e2b6c5718ad909121a6c2be8281212228cc44142e38f5e3efc46b87a90f625d1c3bf85730316459c1719749153e2d0457d8fcf05025892171d4e72a921c041718a652eea3934b5e418b90364602014c09b11aa00a49b5818a836b5cdcb67418b836a54ca014c4d3036a4dec04d877f031606ec3dc87b71f7e1eac3338ae7163a2d245688ab916822cac58683e70b36333446b802914ca299c5358afb142227444b8897d12d6370c47e8385065e3d9c06591c907b649145044667a6f61eac7df866715ca2c2c58d8b3f16522b3c1f391f48ccf22bc33347ab96a62c845a686f911b1062e26981b501361eac3da8815125e235c0c5481597062d4a269c09b11aa134c3dc931709a61ee404d8fbf102a2d245858b1b167e2ca446b859b2c9632c240ac4d30f7220540da8a83013622bc3bf86678c36235c37c8fbf10823fd44828667140e261c4a98805100611642be933715be36dc5328a631422603a503cab1226e2ab24c3c9871209199e5848667164d261e37c895308b24a94ade8b2692a72b6c58295d3307d241658a8b1927b26172269c81510e20bec0da809b0efe1eec25984d311aa2412269c4d30c1e022420685ef088a158c00682c311461c746324905920a0204497cfaf15cd241643896eb15c9020643886f9130e235c0818faf15be54ac547937115c62b64420869b0bf60a046ed848d091e0204482838311861fb4c6090891ad1241614083350d362104497865b0cae2412497c281066a1a6c42086f92e0a490422d8905920a281c635880523e1241615582a9118e23ac532890b100a406a040c3350bf61a6c3218bab2e0a490410e845b12162414497801103a2254c4a88c25183e275c8419209010241c24c3c8712c1d205640a87b7150d23665888b450c022cbca8094eb1a8920560da809b1dba2b9c5a98b1d16922a7c55c82a70f6a23645868afb2e260e1419a89711a9a1bdc70a8815130d3b760da8b831dba1ed4b674edd836a636ca994e5ba28616ea5c1c1b501361eac3da8aeb169a2af455195370df20a9c4b4896d14aa235c57f47ab8136234c3dd447995ca070455b41b581361dfc23c81b50f72420454181bb1cb506d65c1847901362354469877f0f761eac2598ae7163a2d245688a9f055a0f9c76e81b516a2235c3f78ecf15f53b765a08b2b2a06557c2cd85fb14ca29a44e88955195a25ac5008f6720e21bf437f807d11ae239c57d890305020ccc91d801102b207425c1c4790136234c5758b53169a1eac37c87b921022e0c588447988f22a0a72dd1bf059a235c46a8fbf1cb62c2ca6a8b1b1f7a2ca272dc8411cb62b7c56d8edd15c5396e42086f91f7e39345328cad1a9e61743ae875f1cb6574c5828ac5311a409a72dc9b5142211645ff8e5b0e4e08b409882ad22fe25aa8dfc8d315d62d3458886f9170542061a387b9013626e433b867917564544ac44b8391a62c84c408b2f13b217f4b5288d52a0111e63d587b90376026c469877f11ae4dac5c1847911aa539ca7282cd2ef25ddc7fa8e6300f646fc3f78fbf1b6e29945318a11195a353c512985d0ebe2f94472930f03f22ff4ae98b0522fe177a23ccb830f564dac04d88d70f722354c558fbf258a11e48408b0b2c962c6c59f8b2923eb166c6585081813623543dc877f210246fe56f8add15b62b8c89bc69b13c5433e2858638a1031be4c5588d511ae0ae446988411fea36dc5328a111a9e1d7c0c38c0b0d96044420280330b2e42043f68821258e50ea840d2c92f893fd64208aef15e62bdc76ed3d92615) (ReplayFast.packedGroup 6 0xa42ec8ae715ba2b7ca958ad915d62b0442083dd119229944be8d4f1b9e52ac5478e958f1236b60c883331b5a35726e7cad907ba2bac42088c914c6310c96d8a2514ca353cb778ae90cc21fc474d90c10e021f341cd82b1055e243c483896311c6432c2468c628bb300a40fa93ff1d4a236c3638dcf15f62bfc5788af31586411c2cd82ad16f229945318a6712fa353c4b590c11b861bdc381870515fa52ac548878903224ebc3b1807f00fa1764244848f22a6239c9688277138e19842bf88829b9f00a40fa93ff1d4a236cab1870f29563c8c74a8ad116a62a7c1569325132e26548628c1f1b9d3a5677f870f07124144791889b055a3a545468841050249fc6db50519e46414441c8841218a25ecc5d505187124142a55d4ab2b7b185c6305563ab965754aa495372bb221049ce5549abaa539c6db939d14ca1fb4b0e82ad12d654a437b90aea7bb05e41a3927303e207b414781b89d4b29cc01493ff1d4a29ecac593dd15f62bfc5788aab208e166c15381c9068222b430b86eb15de12243c3935b05fe2bf437b90e8a7bb00a40fa93ff1d4a562c9ee8a6f0e1e440c0e48341115a228c37582c32bf14f76ae595f327ba5764a73939ca7bb0a9caea94e71b6e298c8608a849d4b562c9ff81f526f64f747528ae72a562b645548ac107ba5522752c61b2c1a3a9457d8aff15e22bcc5618aab208e166c7918e4d11fe299453186630cc2310c4c293919fc24c8c483893312b626ca752d60d0e1e00a45418ea5165e2b24558884107a60cbc9ce80cf0fda25c43a381551ae53a96b06870f26f61b1c014861b1d4a166cab18abd154e21044bc8db7273a5bdc5458a650fda201c40486430cc625ac3a392c5120e1c0c382816d27220032828cdb72dee298c3219050aac74dec30d86c71d4a166c1eb8a712a930cbc067897d12d6093c91f4ea5ac1a2abc563969f1642210447f832f019e4e74297897110123a929eed37b2a922b9ca958ad915522b0457483dd065e4f72aa4d37b2b16558c57d8af115e62b0c8238afd0b3655245bc5563ab165754ab18b2f31aa56f459655f3957a48d4ade8abaabab2d445a994e72b79572e58e8b21163e633cadec7f12739558eab18a82ab6329bc5438a85293629b2ac5c8db27fd562638788130e8a1d1caf09104aac7558cac2ca712b034cdc5375563a6f629cc53c8a7107a6166c5378a8527bb4f7406754ab8e1e52aa9ffd3ff1511558638788130e8a1d1caf0817b02e64f9aaa4d0c114c554f638788130e8a1d1caf0817702da4f9aa97c619115954a64be896b0e0262e2a71c17317d952ae0bc90af17da207cae15491abc25136b4c92190fd150ee2fd943aa62f4c5c31d543b8cb22bcc561859b25a233329ffd38d14e54f76380896aa71b29e47deca7f14ea29ec32c8fbca7171c443a2538381c6045a9bec10702554dc65808b5b228a59b44f741f583ea2a22504c2ad065e28220fac1f5150126ce4be82ad1c9e25ac1ac90b712c206549d741f5950607d44d9536b88fe15c427241f591b607d299ec105024d4cde1978a748057430c015835aa62f19049b6853527fe4f7434652f58df22a0296acb1b17be2c7a0fac1f5258f2a0c4d18a88a2ab2d1c59f9823168142461a283492a9d3fd659595030bf6166c9ba85dd20ae3daa603d28b113237fa505cb312a0e60fa4d1c9b315012626c0b8b1a83eb2a0c53f8a89141607d446e89a31fea262432c8c069feb0cec4dc863b1f3b183c4b985f0941707d446e89a310e231945058a7e993b25ac0674a0b94162bb45918b4f1662541c58086f90b3644745328a6312d63e241568abf06762b5a505cc9d22aa19645058faf1fea040a505c3411415327619d84c314152826067893d92fa345212bc93d019d07d653f8a83151242440fa88dd134600a44c488ad0cb2183c540825715562aa455683d71411262656e8b1b15e22abc15383d70c76025c64e9491130a2624405880d14c629747ce911ca12323748488c65ae023192848c1f511ba42445768b23169e2cc4a838b01157e1be42cd911d23eb3e24531509183ea23744389090a2ab2b7458a8af1155e0a9c1c483d718ea298c828c98520a1424653c865915021be49638ff5155107d60fa8a8286bb07f48bf41f591ba268c1ae81f49917322c5ff4e1d95de486c57e48ed9e020bcc17a95211c390d7601488ad0c1e42444dc41f591ba186c8aa8aed16462d3c59895071602591437c85fb0b3644745328a6314d22744656896b130a28047b393450bba0ab415982b5247601ec246848f15ae312c60588ed11d609ac49c890b080a42dc1c380ed06ba07d448b5155898623744d188711416424615c863b11463c04a5382f32e1e05d4c3a4f01809e036403a4c1d867622b4307909093472a0c4d18a7e970722b42fc8bc6934700a44d188ad11ba190c6038b830052268c45685ef26da23749ff926b2fa639b424b8ce122aa14ec34680e71da6538c9064b8b9eba2a324d1cb8326da23749ff86431152183c5c58add15da2b9456d921b22c22ba43f689a304ae2aa24d1d4691e16003415f82f3114656dcab089a297172e0c30788dd0c86186c60e8a8104ae29e47d78aad157e2aac0dd878317164e1260eca81151223749b693ff170622a430790911e4629e42fc8643183a06ec780838912ae5bdc52b8a5113a2260c5e3835b012e))) (q (q (ReplayFast.packedGroup 6 0x24cc053401b805207d42ec801b272e183446f847f115a17c446d832d00f6026c19d83470d9e1c3cc6d8e6d11451b3ea7386cf1c9a29944be8f5d17162b5c56a8ad10f1255e2367cae715b22bac5608a8f07ba06443c48e3c813717640fa80290036183445685f101360c4c04481f9a4b2228a04dc5d9003618342f8807b03ea00a446d88ad11be026c38788a300aa0b2c0a28747103e55acc44409b865a2a249bd809b15b22aa45758ac115d21fc46f7409ba9ce37f472695f3273a299449e961c8037006c4c3801b0bb207d401481f924d622a42f885ef01364d7cbe9840d205e39b424d8ca51c21026e00d88a903f249ac19d85d903ea00a4367809b15da2c04b298d531cc1026e01481f50bb2006c45486cf0be201ec0fc926b068e0cec196809b15051b3ec4f86ce813729e404d8ad915d22b0454783dd0322223c9a5409b9bfa026c5a18bdb1aa658ca04dc659013537f67918ac32b4e354c7ae4a09941210320fcc01b0bb207e445497d297e72a245f98a7883f307e44704a099a56384428b92591bf907e62ec860f0bde125c0fa80290d9e07e454446cf8be21c3c40988a30e8e01540a2800c83f3006c2ec8a830be201ec0fc83410207040c0e08add0d9e2b8a0fcc1f914fe1b3e32c809b14e507e656e8af1155e2b1cb2c8a08803717640fa8029115a3b9400a801b24e607e446e904f0d9e2d545ad8b1316b21e1c83482b92ac2398cb0286670bd600340bd92592b5239fe3a28e7f089541a683496e48d9f17640fa802903f223748278ee529ce006c00a86cf15ce5c045a08b5316a22c346d187f10afa29444ac8c1f0f262de454f956115a11b3e82785d903ea00a40fc801b24e622b477280150d9e0ae4ab0927b0bd65d2aad4d5e108d22fec01282f301b2039c31e556182f25aeca9dc42503e11b3e46e8ee5002a41a43679317a62e1e2c3c38aa2a62f2c443c48a92a0d349cc0bc81f103da0a340dc4ea596062c8458f8ac70afa1e1cb6b41f983f22a22730cb5527ba0a0e56b8e29154907e601481f50bb23b9400d88e12ac200540fc8ae315ee2d0cb198a6512fa0a0c5edcb4127ba259e5668e29153507e65398a83005207d42ec8ee500362384ab08a790cb207e4141c2b911da4c5a0fcc01527ba2a14791870110964d2cb7b8a6515de2b0c5488d4f0f16357204dca75150a212cb7b401b951217640fa80291d4a2374772904f29ce102c45685d7013656a480e8ae316825ff46728b4516860e3c3c387f10e023a6c5ed801b1cc2295c0fe81fb03f20a0c4b5906912cd413e2ec81f500523b94387989f11462fb40a2800d00ae015462484ab0bed407632c840914b23eae6e18f30813700a40fa8ea50bb223747728add163a2c645578b0316420e3c4208fab0e1e627c4518bed028a003416289b90c86026a7d5cb21163e54ecaf44ea58bb207d401488ad0bf23b9430d8a7911c2373c5448bf3950629fc32c96f314b2294452d8a29183e280482b96df150a1a84380884b2dce29cc60f88c930120fa42cf8b69137a41a40fe8d088bb3176446f8bf29bfb14dc3a24bf3951200a40fa85d9209e0d14752927314f2407459596ff15be2cbc8fc8ac9115a17e45958b2f10822c9c390861b0c32160c2598b2d0fe21c046d18a5914a2296c5148c1f14021f2c3e6955f20ae2fcc0fe8fab20d237f28fcc84115be23fc5bc8391072629945318d4f1886368c4598b2d0fda201c38790af0e8e242c54b817b0f1235747af94690e06003401b88eaa03b00a40fa85d9209e3a94b0a86cb868a29e42cd858329ce2a1cb108b4315c62d0438087f105720d141a9955f23f20f4480e8c370d96286472a818702f21c2cb12c7891535588645685f90b3619646918b83a5a2299453186f713a225ac6218d971705585601481f51d4a54f453c55f9883a05e4b5d4d178b4e345a939c17324e556267fe86590bf61a6c81c9844aa7b29cc5419589108254f4aac8a650b3625ac37b956314fd56262cd8b4515aa5404ab182ad1f521c3c5ab50e98e921194929504f8bb207d4390904f11ba237cac48aed16aa2c8c5a38b31157e541c8a282a70b363ea44638a0b16b23dfc37b864321d15626ac48a7aab970a9c2cd8d9525a2295caaf91f913a225ac7d590830e061c14473558994de29cc2ec81f5209e237c46e958931422a0c2cd82a720a329fc8288a84ab130e3c58e8b1916421a6c42088c714c6310cc5095e8a09f176446f904ea95748cc53653919096430453188c8a09f2a240fa872100523a94a55870f209e2b74571956315bd413e752904f16565bfc5978ac915622104b99504f83ea1c8475294ab0e1e00a48278b1d2ac62d02827c1f50e423a94a55870f0052186c827859b2ac62b345a28ab510820f9c4648a63130a310c532838f11fe198c3309390aac717ec2cd86590d364b44b4a8d22a09f2c645578ac716420e3c66688410136298c3218985209e393aa55d37b29564ffe9ff8ae6a95752ac59596ff15922ac4c6a9732a957558c58e970129562d02ab1d56316322abc5908b1f319e348c1c78cbd1d35558e2cd94e72a7a298c62190c130c657f2a9ecd232a572de456654ab95722b4434d8f7f19994ffe5718adf2a562ba4828c69b1f513a9646e85d98bb22a226e7d53d2b1117669ff80291d4a176419d82b9115a23b4375863a8bb307d49ff8ea511b6) (ReplayFast.packedGroup 6 0x110491045d984863fb2269c2a70cb245a46ca43c99036419a189c11b0da23c6a0e2c69d02361b6a0b4c84523ae1d7a098c3df10ae233a05dc69b1cf90206409987a807f00ecb59401b94e6006c05d88d70052176446a81312006020478581692fa622a41e489b91756230445e831309a60714791803f14f107165a087c1001a05d415f82f0807f26e432197d30bf22a0c54088411c9a29a45008a671b8629946a789b512fa284410e80290c361be43c0904f13de11642be8bff1ab6121c26288830d42071401f44d38bb22a1a1e4c2b91c5662ac6df41698c1e17c4456840d24d6156c1e484ee826329cc54181310bb2006c05d802911aa02040b48a8720d22a047d78a79068229dc53f86f910825f4c2fc92a50fda0c4c26983d13041134e0f28a6e86271c6c962851328d2228c33c903683cb210437c92a5100620143c088c914ca298c5088d1117fd04c62ec801b0176235c01488d5010205a4be98a8720d22a042fc89b91f5e190c5d581bb043a2a0c9bd88410df21e047268a65142227446a7896b1cb229e453b845917fe1c9c09888031a1e45fa0b4c8d511ae183c2f885ef115a103424b855b0a160c4c1e4902f28860d2c4b981e503c618ec5d588c1117a05a4122800d0fc24a3a189c70f10360e3445180550626051416540818102134c57340818bb2006c05d88d7010230740149069226e134e2ec801b0176235c0408c1d005241a426993ff296d44de56e8ae315be2b6c89b8ae4983b3efc60e8b52a0d31c3c40d874529221d1a269ca870c322a0483488ad0682337426940818052006c05d80812006235c2ec8a8727fe29cca5bd39f15054ffe014801b0176400c19d82b91c5662ac31d86391e02142c8a882f2a73f3ddc53c8a7b108239345328a7f195a166c6a788410d3641c42ee848f1411020600d80bb0bb200a404092e7950e29cc973935f90822a0a973c81b0e1e1d143a3815508ca235c8938e4d14ca25c45378a7514e2223e1c28d728103006c46b85d9150241a454182fb150e2a04259878101020d0453988410df229e48df8ab515562ac4b73869b07ae223c53293ed054632b40c3958720e146fe153888f15ee2bcc34d983ea0d34dec5398f2314f2557c53d8a650b3625ac37c8a82a0071c3c40d97a70e8d3af65a48e31963a37865a08b5316a224f45864c1d968a2baca9b8b2f15fe2c441eb8cb086bb0f5c6db90032b6902ee1ae801b11ae176405d863b0c7213c40fa936901b6230c3f68a8715062a14718981a83eb17c49cf85f6817702ec1ae801b11aa176401481f51bc230745394de186760ae4456863b0c72378c780855b2b9e0bcc0bc873b22a260b49334c1d94f6176400d88d514f2539c2cd8a8314fe29bc542869b0e023e9a0faca7314f6006c46a8a790b3629c415681f4943f22fc75e915083eb414454140bb86ba02ec0fa863b0c723c0450f833b05725c3cae788a302d62f6e224871e943f3e744dc41f581760d740fa833b057218ec31c88a31e02112438f814705e907d653985d90036235ca7294e71c9a299453c8a7b0b3655644b540bb86ba006c46b85d903ea18ec31c8ee7143e007c9b480bb0be217dc018860f25cd07d600d88d511ae53941ae85d92e82539c0fa83410c7618e47738a1f003e4da405d810d064a0a8c9ff8bdb14f1287e36788c301b60f120fad37b14e629e40fa8e4c8d9f14dc418435d8d9e006c45e88c1175619dc46a85d900520d740bd87470e9a2284388951305e20bdc23a801311523c04320855b1c22158c276435d8d9e006c4608bab11aa235c2ec802929ca378460e94e706ba2b9c56e8ae515c62b645758ac115d24bbc3f78a8f254a308c3078ada86bb539c5438a1f150639345328d4f12fa28441ae8af920d22bf21aece4d14c6289453294e5059a08741ae506991ca413e72c89ef030e11fc2f788a90c1e0054a93817503d90d765088a71150a2a0415692ef0fde2f943c0896b06ba1ca250fd4e7163a2c7c58d95570f021fbc611860f143d378646086790c86235446b8e6114e6539c7bb8a871bc229e2730c33b0572228c1798d4700e9378653d8e4d14d228045328d4f195a29fc2cd869b20e2481c2ee857514132a0c5388a810f02622c97d46cf8d9e006c45e8bab0c86235446b85d90052378450481772a6537f630785f12f5e17ba6f0d4e714e629bc53c8f77054e3ebc0bb87470e9a1bdc226888f130f396c2cd8af28d9f006c46a88d70bb25d0400d88d511ae2a04a7286cf1756087432185d900520d0445685f91bc2183ca738dfd15ba2b8c4c38aea9bfb539c54394e514f238f46fe8ab5102a4a945564e3d95ee2bf449e8aee9bfb36dc5318a83150a29dc3c094b69bc329cc53c94e714de53941538bdb94ea223e0fa8db68d9f006c45e8bab11aa235c2ec8029111e1b3c504817706963b947d78ae715b22aa45608a8f15d24c5c77f963094131d1c3a6871119de183c2f885ef09362822367ca731f5e05dc3a386f70d9d223e00d867711aa235c2ec94e50d9e223c2f885ef1bc25f4a447c5d900362354a7288d70d9e2a044478a868d5b1ab45a9488f8c1e539c4478add15c6261e5748adb127b1fbc952488f8bb2539c5438e4d14ca298c6a78a25150627bc23f95e50c8213c49418a848d9f4dec5398a791e4629ec2cd89eb14c6557a2ecc8d3003507d68df8a648137)) (q (ReplayFast.packedGroup 6 0x4b9c8344a138df21bdc00d868f1e1a38cc82888d314f250143d48fbd14260cec15c92f924e650340d94fbdaba22cc2509c6f9280a1ea437b8a1315ee50ec5804a138df250143d487011136226437b94b7215e3ef45668a1315353ef679185fb1f7a2b5c552911d20fa0ccca228a64a96f1fb4409938716b150165a78af9167e19649c25051955e234c703497f950629cc00d868f005629e48288f0d1c6625fca028ab115e62cbc97c8c4b223a21040c38a651a9e1d7c3c48a97296e2382a02c01b1e1a38cca028a6f25f2312c0d980071e0d5016828801b1e1a38cca02868f068229bc97c8c4b030e01ecb188af707ae44749f68a65167e32b477185f9204d58c603d859b0d1e17ec2ef8cad14ca5ba2a5bc1131e1a00d42b298ab23fa18faa02cabd15fe2d1462583d718ea01ec53291d9995a41c24bfc02b14f2414400d868f2c6225fc5588af3165e2b24b908a6512fa38a454b9653296d25fe00d868f2cb6476457b8acd15365014156897ea3b3596c015801b14f24144537859b2c623c8c347861b0bf6592c17190032cda4764b90907d14ca298c534897d195a353c5128a013172177491e848d2d165a3cb4eca912a8e2b0ab47ceff1b5629c2b45c2b505660ab447588e3158626fc91d977b1a1159b6c5d8d532e41596e0158a7920a229bcb18964b2ca70d1c00d8f0d05c605e493981b903d2487c14e82f1047a2284857564b803629e4828868f273e5916b90988114c5365e2c18e2a978f309462189eb1b2e2f1a94ac5dd038a454a828c8d32c61381e55a8abf0cb24a522dbc7811c0e3942269d45d1c5500ae00d84d320a229cc46f88d511361ac435986c70d1e186c01585b7006a2bec5aa82472d8e4e149c388cb0cc2198c5318c43130a430cbbf8d63921e258c4b045b78c361a3c363802b1136226437b86b1059a1be43808d632c8a5ba40e4964b14ca1ec465685b7166217f458945b7add2298c6218a6512e20b341c78d9530aa1fb43a287472bc2055473c82dd16ae2cb458785b71b655916b2587a91b9e565c5969645161d592eb258b29161659164658c110bf9358e30d868f0d8e00ac16683c711361bdc46d96e90392299453187b912e2310c4c286e90dc6358c54482cd071e61543f687450e8e11bc232815502ee05b416e8025001a016c05780ea9ac71c1438186f911360b345a7964b15f22d34776838f1ac6430c3308942849f093c8c45051a0a229cab1ec8412b95414626988d520a1572e3c38ca6a0a3006c269868f11be0a9c363861b005641445798b31270a0f5c1c286610cc644745328a6312e225ac62189850b42167c2d990c306b20b74485813311d541462cd88db23e900ae1538af116460e149c283d7270e44742978a631886261401544d38036134c541889b0d1e1be482888d72b962b7c56e8ae32d923dfc463884111ba2baaae5d05111ba1a3cae58b2f166221046be96b0ab97414437c870111ba29e47878f0d0dee572ab19c89916b636cc58955cb859a3ebc54087b12b962d1c5a1953d2206228c16190e50c3d572e1668faf15021ec45448f770cb2572aad3c841150d41465398f0d0e021be437b868f059a569c7878faf20a257445948b2d16621ec440d83c9271b48643f25051ab4e226437c889b0d1e4e341668faf1eee2a0454387b11b6629dc9739050ac633ef454455a791a64e369c68a8889a7134c54151bf94c64472269c01b0d1e0b348df88dd09a62cbc42088c714c6310cc4d88d71661134e5398a7911ba1a3c46b859b2c62134cad38b44ac63451450551f1997a3c4a269c59b09a546fe53991f1237e29e28fad1f52dd146fe5438841237d58a62d982d8ac4320ec49e5615a39238daafac32f14e13e461978d7305b2056c7c851f1a3e257ce4698a88abe3295453655d98a7a16528f8d1f114e5574645796ff270a2bca8f8c2a7115e0b3453c91f10b36134c53f51f1adfe47c24a1c9071216238c4a1806105b20b7419a8166ab53018c32d85bcab4f21047d355959ece058c5cc8fff00c616f20b1c80502c62ff24d9c3e7136549762ce925c86a71fc41a954258f2e5092936cffd24d94eae41e93aa9f9b17ec7e64ecf8fde3b3a81ad0350bdd558640d95f4817f001c05f4667800e199a398c7330e61525608a949485ab208c16a530b8f064c2a9ffc4a527fd551e3c49594a79f1c6cb14462d8b3a18b28ecc87123b1453e2ec914ea1b30b149e7500d875e43622acc5592019130666e84c09cff1c4473f54258f5e551a760cec100494ec605c93b09f9b166c7e64337866e5582658c5ff196102fea1280be9b2318046c8507d891e41f2333c2c50ccd1cc63868730ab0f0cdcb2d55798f02611aabbc3352c61528e2b395f091270aec4495495805e5252a2cc0e728b1490632d9240a47b17ec91e50b3857642caa48c70f312550d61fd9870831f1e140c754238046508aa0ac5cb2e494ffe38b95d0a7f316bcaec5231858e48c29bbc00b2945213e380884ea64f002c9fc52898c8a4dda910c2a7264d34561528d14a0bf06bc82f45fd8bfa5a928ecc74f29cd466e8ec8bbca2d30af4a1a514f8486453a698c7191a613cfe3898f3ea26f17fca0a50d985724a22833c1af20b53cee38e8f3aa09f102cac050378e2663127f6c6730b993c6e2b495769a23147c8cd4c1d8b9643621c5c70d071521161b596b88da3) (q (ReplayFast.packedGroup 6 0x39f26b1c6591b9227d45288d63183e04c27cdcb1915e2633c58f83991a463dd665e8d129427284c57b4e298c865d3431c884b09e22f726ecc5112fda61b26c8caf929aa534c5a5843d1cf9358e2cd86590bf61a6c83e8d6305520aac4748a1394262bf2474c69b0bf619642cd8dc914ae296c4e88a011ece4cfc47497d49ac725a47d48a51223531965988b4716aa2c8c5808ad72a0e0f7419782a526a5284e95b80ba936700bc05b863b0c8214d476c936d0d1a0dfc07393b10eb6145c00582168eb7144c109800c8bcb2c5458c8af116462b1c65a843d997a37221c6d8151651083eb3f8ad6835329cc00d86b10d1e29bc10788d5087a2bec5aa83d7270a4e1c46586430fda29ac47e88db16a657543878dc51cf2142c1c68179153e06a49928ad0887b006c358868f087a1c0446d96e914ca298c6568c430bca0cec293875b18ca17f42c18b2c8eb70cec2938899162a2c84581987f1b65179621e88db00361a3cb748a63130a310c44d86b10d663c8c53c85e515e62cc401a8957259a0e2496d90c3048e19846b183588bcb1a3cb748a65195a1c0444c86b10bfa26cc5448f230d1e5ba4531898518862994656897d1136430c50987050e062b0c57f85e500fa238c475926d0cc2198c48545e5913217943ad93ae94272614621889b21861bdc4ab92cd07124b6c862866106b221bc1238d6293672c3c57e8b590f5e552221ec01b0d621a3c46d96e914ca298c6568d4f188610f419d8527136631942fe8af316622cbc1c492cd1d361fb45098b2c98cb2c445898aef07124b3474d87ed161e284e8c0870f2bc239e24d9cb15164258f4581443d91b6006c34796e914c6310c532897d0d6229e421e8af316622cbc5648389270e3a6c71487ed165a2a5c38787b1215d10f64d9870f0b365ba45328cad0bfa298c621899b310227ac5618ad7158a0ad41598957259a4b6c7fe87af0cc21fb448587451cf223ac22684f1087926ce2cd96e914c6310c4cd8ac315ae587496645278c2e2912107c20f15f6149c46a8b548a4f2d2400d868f270e200446d8b52841f29bc46a820f1652236cc0a420f803629e435886b30d1e186c2cd85270dee226c37c87030e0a539457c8b4f07124e149c383d7223a190c33086630fda29945318dc518862614861890b120e23ac499895b006e26cc0068acf1c560af40b5820e8a4f29e42cd801b0d621acc34786c711b6284cb748a6514ce32b44b58dc30bfa0ad4159852716022d3c5898b5b228a4dc43c08617091e123463088e7154a271c1408e511106200c2bf4527add2298c6218a65195a149c510d67d15f1149e15c833b006a0e249c293872ace190c3f685271b8a09ac1378c0b2ce201ec8ce90270bf23184bc74a13ac8a266c56b8457159d266e1568f74931319646128c43259e4cfa4bfc17924e617860f881ed04be06e2293d45d05720c9480f8f0923390d3e387910885c700ac00d868f05c60d3c37b88991136235c29385e116822c74595969b16aa17ec4bf8c251886461c99f9305169211343f687450f524604c4b8b5292ff276453190712d26164446546cb8fe23f3c4ac45e185c6235c544802b05c60d3c29385e10d961c0437c88990dee262456f8add15c625fc572498980363c3c46b8f0d0e02226437b868f25ea262459796ff165a21049d487ed23ca39e4c378b670fca142c90c838c931329e400d868f12fe2b347898a65195a17f44c48b0892ff006c7878f0d0d1e17ec4bf8a21108236cc9eb956327825d1c3f6986e92ff1ebcab145e191ba0b8a293c34f11ae226437b801b0d1e2ae45588aaf156a62b446e8abf0bf62af432c8d91155a1ebc96890791a450d3e00d868f069e2c745958ae71572166c46b8b550a4e23742f08b530b062d44bb094e706a5149e5738ad11f365a4a1a7c01b0d1e25fc46b88dd069e2b7c56e8ae315d62bb4b6485fb1336594429389898f5e54f21a7c8d711ba006c347834f0d962d1c5ad9145118e29946568d4f268a01ec6258c0b07a2061c9f6875f169e1e24afc8aa48d970ae400d8f0f11ae3c341a2868f14f21b2c5938b2f2dfe60544208b29118e298c6219305116e368c3f68383165a0bc4387938c8d97235c4d185270d961dfc6ec45278f5e1b2a1a7c8d71512006c46e8f0f11ae3c34347834f162a2cbcb7f8ac9302a210447f93a9055a3c4c594839107261fb440387f114ca241c596896b1ff661bc097809523f10d3e00d88dd1e1e235c786868f069e29e42cd953d0efe1ebc3d897471f7e284c293986f108236cc3f693c0869f45541a78989159e166c1568f731999284ec408ad515462c44a758a1927a925fe205801b0d1e2aa45588ab511ba2af442088c714ca298c5348c431402235c6568aaf2b122afa171c01b0d1e00ac30d897f11320b8c5a08b1d16562b9c57d8ab90bf6284c5a98f0d18ca38cc88e8a6514c629a4535897d195a261450088fd20e2177491e923b00f610e46258ad100fa381c5a49653153e06248ba88eb070e242a703c6ff22fa23ac4838937070e42dc7274a1391a63192171ca7312fe1c0437c889b1132006c347802b14263c347198e0711c23ef417190032a6a2cb45a196df14ca32b4838807b1896594ca944fbd9e1a38cc3478b1b16522d3457c8b3f223a2994656907100f6312c9cf4dd98b063764a7b4e07955e381cc568abb05c6) (ReplayFast.packedGroup 6 0xa047434fff88d214fcacd4f9b81020b8c7c6c2bb19491406387881d0a165a6473c8d832c2e140432080b9205136ae3d883472819325e38782bb02e6084cb0c881f103a4efa5dfc2bb07621d6c64b8bbf117a19dc33c8bab2c724b2c93b80b92576229c6288203197358bc3a64bbf87624c646238829105602c49df8c51216608345df8406992f1d6c1d882bb067615cc93982f12c72311c05890b28eb71c3c40d96390daf1d2c04a8746872b18d41be4081810229ea189c787072902060408a8282bb0aa47c640fd8c86104c20b83830dae32e4461408194fe0b8c07e815d062629e464b8b01155617ec41c859b0e421a6c42b884b208e410457e870f102602041a7918b0fc61f944c48035089a2764076875b267e177401b89cd0eae454c1548968992f29e417180fd02ba325c41c885510ae36ac9dd907910260d3c5b38e99974a32926d5c69b0cb217ec6e48a5714a2296c4e88cad183e28048419071196607147054c9785c603f40ae8a89062720e446994e70e1e206c64b87e30fca57841058213175905760ae8a65062659a264bc81b0e1e1ebc1e4874508ca11bc64b8ba72f450c4e1898a7e9b23447c10b4d498f1229b24f1c57d13c50c4e07e815d14ca0c4c1714d0f85820c8a504c69b27d1278e91588828aab541c9f443138d3602ec4678a8507ba1c3c6fd8a7082bb29d45378a7f141229e407e872102ba29e41898cad01fa0b8c4f18a890aaa29c483882c1068237ec03d83250e221c4c1fe83ff001a466c05c86791a9115562cd85fb054a0cbc656897d0d3646243aa85dc862729fc53c8a0901fa1c84189815c891f12342aa415d93c629b434d815c86270b8c53c85fb1a9e32b44be859b0d3641c42ee807b091e12346d58a71062637ea650cca100190d3e3d4834e9a0b2a2464ec8d3150d304e058838094132824537424f854a0cbc1278c9c941329e454388d314fe278c54443138dee0c4a4f1c6591b212556152896a92032a5419a8ac72612204615291888627341422e40fd94de03f4540415d85021e2419a92410bf6166c4b88cad1a9e17747af848d118e299c5348a6b1b86280447e888310fe48f440892bd25fe05741ef82ab0625204648789071456238c40882ab1f5103f607e8a7483a327f451b888304f20744350869f16d25edc91541d194ca28dc4fe81d10dbd23a650889d1136a2ffc262815b1a1e3ffc74c40fd94f603f454141d1919e1044441400f88b2166c50889d1136a32b42df84c5188a0184007890122fa238c0ad8bfe81fb29fc07e8a7914121a6c420924113c623a45368335050205842cd87810bf628444e889552b2a4bf40e84a0994f203f4504869b108249044744a0985c632b4838884100f6166c65685fb0df21e046a78c130eba4bec0c3845d1a9e282222ec2c11a6903f607e8a8684b321046b4880510060a0419a87810df228444aa8d4f0e5609644f797d71ebe10bc22e89a1134e244c471801d07c20aac1cb8c6a9ad342346b44dab854a0f741978daa9ec309e443f4ddb95722adc9d28abe9b23372465e8d22996f144c23d4c658a261faa509cd27001923a637c85fb0b361e046ed848f13fa28dc532923d026248244898f61120d08269b689b081fb234c43882e3041203f455c8ab1155e2ad45558ab7157e4adc65a8c751a462a9c1e893bb0582144447492ab01723b641bd40fd951229ec1048a131502151c43882e3069a03f453f48e98a2221747848be7001903f62cd86590bf603f457d8dc914ae29444e88d65183e23a207ec5fb0cb2364495b8c75212603f4518d1d913f9284e10482e3163a2c645788b1b0df23e6c8f2851110ba0b045f38f09001a4aac05c86431db237241bd8a5107a232da104c87105c608243618f0d021e044c08a8d6314262a9c55c8ab1155e2ad45558ab714622afa509c2e304123c34361810f022604546b180ed0d1e284c5aa8b4f0df231928d0c2c9044e447c9ab80589ac70b0419293550655284e53d88711ac62a042cd91a10b360d3437c8a131a4e364457b8c9d252a2b326c8c59b0cb217ec6c8907d256e31d4691825b1eea26426b1cb1d16361be46b18d2723ca4a5616091f9864a0cac1a081b2a3cb2bc41cc8b19158e17941528cb5193a197c53285a50b4e25c47c8420990e20b8c1048ab915622abc55a8aab156e2afc95b8cb518ea348c55383d110724eec16097dd1e923dea104c20915113ef6197897d195a0f6c91f830b2d4217727bdcf09001908261048a7a808b0a941ee832f193a3aa418588c918ba01147bd420984122a042cd887105c63ef48d0cb4115f65c042fd8dc914ae29444e88d65183e3154474d33f210631d422c83df11d13ef64388fbd14fd442646588c707a2414641c8f48993b0a941ee832f19393ef637c86590d36284c6c892b718ea348c1e888391eea5f747a48ac3001a0b047844f7598ea1a6c4fa859b0bf641f437c82a5234225ac4b4875307da27f450697c69b231a6c2fd86590b36372452b8a5114b627446568d65183e28048418131252908261718b15163a2c645788b1b1f3636441608f091eea298c62194cd1b921fb43218bbd001a082410983ff2eb93dd663a8d2307a220e4bee98569b232c5458c869b15e22b1c2f283dd0c8636445de92c50fda003410482c71365364685d94cc9ac736447cd8a1394260e646b18b431eea))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0c5668b4707ba212c3fb88c92722298c15882af1886289445988b525b65efc3e586430cc20e0c48584f1255645a4475842d001904f62cd94e50bf642342c784fd0cb22f1c4598a6314ae28444e88d3300b604f417a44fd8bf6166c580950716b22b5c65a95a120fa3ea45328a6313a232b45128f670bba1f2c24684fd249226fa2c7c5fb211a166ca7281310b1e1fdc32c869b23ca479a2c7c5fb0b362c04a838b59196a3ea43fd87f914ca298c5348cad1402177491d848d2492242a0ebc59b02de1edc040834711a620940ef94e5184617e40eb8b4116aa5c04230cbc713b2298c838859118e9075e040882503be05bc46983470f6e308c2fc908d05f621c417182bb069a186c09889191686212c9bf8b091bf6351c716816b02ea003494a8461088e163c27481d725f23df460549198c360b8c1a68081104a077c0b7887111a60d1c17d87b7184617e4098908d0b36539416680430cb22f1c4598a6314ae28444e88d3300b6573c09ec1550e524c043a98d228087166ca838b592b423ea405d8a6514c632b451290710bba1f34021848d027a0ada098d08d02622d0c3fb8b46826342342cd94e5059a24643fb880b101a196434d8afd178e27d495b89d913f604c4bf485dc9233166c580950716b2568483e88c71f521fec3fc8a6514c629a46568a25140241c42ee923b008612344858907123226ec09e8d08a11b166ca728b3f169e53fc32c91e51a4515562aa8b4c9cc30db431f8bdb1145281e15888ea8d9f47f41c0455596922cfc5a78b0b25522d2a0b7c8e10aaa0b8c04082bb07621b3c0038679175605bc96546cf904a155404082e3076245a450387c10d36077caab85fb11f6002c00394e505764c643f68e47259605540b78143277e1b3c94285410a7a0f44aaa840725fa00cc53284b1142232b48b387290efe499c2724a078aaa020417183b106763c0a2aac55511c1155e177837e8aab077c41282e301020aec1d8908d1a8e1c7c22385550aae02dc05892cb263605fc942802304820f4498c864325f64b2473084070f8200cc2ca8a071842016c69989cd183e4bf634d8580940f1f0447d92fb0b3649ac45488a7150613b45038a7529ce4bbc6588a929cc320940ef855505c602048468d470762155c0588e60a5f72bc458d8b21163e3b3c54a52c98bf62bdc8eccb3f168a2d0c7678a9a8aab077c17185550101459e2cd85dd0e5253ac3c08f278f1a2c323e0cb410f822d1247dcb49169a2a743c495648b03539c46745578576224c1bf8023003e4c6ca84455587620aec1a3951305e605d47ff41df85c6020497d81df05761c7410992fd298a217401a80b706fe604c93a41df81020b8c15d908d1ef6134c78692fb05c6020415d882511a642340ef8e2b1ef621c42aa942109a61a3c05c8407006a466c88f837b0abe190c2ec82990706225c9a987b5114e3efc2c08c2100b623ec699455589a61a3c15d80ed044e04548788f77070649d46f4805b0a364aac32193530aaa32ac2448a8289a702e46fb92cf0c81077e04092fb05c60aeca8c8f7b0172077c78682110c82142c9df41df85c6020415d882525f6234c84684d31ef602e41a387b7115a17e438d88710aae5084203803523365f2cbee837b0c8633842ec851b0b0e1a3c7938383112e4d4c0ef85e1294e005402d84b31a6615544e689d7204e01fc53841df8dee0bbc0ef805909d201ec2cd902713b22f1c2c0cb5522ce2d3a2abc2e301020aec41292fb11a642342698f7b01720d1c3db88ad0bf25464438803101da476497f86192a26178493b805b0966163c26f83830a36205c28592c90c82190c3478a790aab15546558d330aae30944fd8a8310ae244c4e28581240e29fa269c71b05c600349d283fd09a54e969cf9421068e1c6c15d8035233614449d29513294e1764adb87e706ca312a9d2d39f006a02e428886410abe50843db83470e360aec9d292bb05e61f5cadb889703a6302a9d2d39f006a02e428886410abe466ca1087b70bb2589c44b836503a64be29cfc3ff010a312a655c59b19554d565aa8b01169e2a949778ad6a6a72c645788ac7164635fc65a45559a6627344e88c1f14ae22dc2aa53458172101c01a919b06f61764aa951d9857600c497f82ef2576089c8ec52ff8172016479793b0a5fb217c10894c48aab2c042aa8ad6a5f70b8c040908d0e361c7476088e0a5cf4c6c0bf823f25753b061d88ec1306e0032760cbab2632208476052cf8a1649d25ebc83713622f5a8ecc0b905762e74bee864106ca142cae482f2a167144c6c1961b2d32585c9ae508d85c65a0c0404f9b8042007c419482585c602045df82bb1f3642343d491d921662094389925901723b5488f882702f64db41d693c72c7e466a76ac2bb1daa02e4797889305d60162412c2bb257a2094005817317de008476983af01624efc6c0820d080e00c428b9554904b4af44129294a57b007c0bd8beea52b49d401280b1112542ce0408f9b211a1ea417192732412008c4128711115a1864859846f0b1e05e49338f271daa0032904c2bb24ea49dc179817b1fff3c044494825904a3ffa8f2cbc714c53ffe3a285331ffd47663d482e305760cec93988ad1bf61c4430c90b302f205ec39d801324f647f492c88931daa49d4793858f09d142ce93b9093904a11bc70f508d85c602045df88e0a083) (ReplayFast.packedGroup 6 0x1dfc03d8d8314ca25f45388f7507ba3bfc7be830aa08302e404483fd00b20dec7ffc0e500f13b86021866117ae1c44389800d0172321435c86bb006a1a3c4508bbf1dc60cb41a08fff2556488c7704fff9756230410192ba9dc302e446183b500f2016403d8d8314ca3b845388f7d854a29ba770cee114e1360e2c08d832e913b864be940314e9360e2c08e7d2ebd32162f785f11a56158c3204bd794f2010c45182c9058e37ec5df8661190a360c30780771dc21aec0958ba52f4a2f5c347828b0c862eac3198bd107a216047be8a69262e28045a08b531ab62c32770c60f137219dc4528fdb241611d4320843f2bc9360e64280431bf6228c16482c7177e19846c1868f0d725e947708643175618cc5e883d106962914456877f1efb16045328a691a9e2804aeb8a711eea3df47facd5b2e0e2c32770c8a305920b1c0068dfb05462efc14587ed188e02c431f8e11088a3f6c2f9877f00f6539c6d78f751dc23df65a98abd154655dc5ab4f7595f62a44a8d8afc9dc34fa41ee8a6514ce25f46e1830b1a820cbc5454daf95a62b0c56a904115190a2e14588c30a0e2e9a6c1cbcb0019321602188a3059237ec5df87b1190a183c03b8ba51a1226e435d812b1aaa311c1da92689aab1d144618469174d342633c8bab188e32c60bb8746990b1ec445182c9058e37ec006807717961aec095808d0be610fc3a28bd7988e22fc45e9268979717bc2f88445172325cc32049a5847e061248cc241030923a62f792970c71198633088af11c120966bf97208ff7098c0f747f984860f3a3abc24317ad198e2a0847c8cc3010c544866111422e4405c866318920dfcbf18df68cc723045d3850b255519861b088a28b230b046fd83411e121c740068869017202241ff8c4913aa0c9a0e8c4590c0215f49528803100a23a40e84361858e0b24006851306c22dfc45e914c86c337141b08d9e8b1f372453a43958e1e360c0ef863e85c70e54b1b4043808629ea0e3cd55119105be0e388b6827b3b8498d40f58df21e0c642404382de010a05dc2a514e1010e07a8043068a0b8c15d83a705e6016c05d88d7027a595c8aa85fb16922d4c5aa9701100234cc63f9304827b02ec02180f511ae595c8aa85fb068a0b8c15d83a705e6016c73a8155059a102c1a6813d0cb234cc4e689d313a2307c5dc8a5707e236bc459880b2a02295c32c88b7116617ec722941e87e344ac69140f5817603d41f8956922aa595c54486591166164452843f191ae010a07ac0bb0086235c8aa965715120b8c07a86590b3617ec1f88ab916922d4c56882a51002461c98289d913f6298c52b89d11fe90fc632c967f07e22d3455e92b71eea348a1f8c69b0cb2210422b8d23156e0a947bf40f591ae4554205834d05f60fcc160833f189e54c403d851b0cb217ec34d907113b232b462189fd14ca391498288b70db6348c63a941f01ea096c1f840bb8086237402180bb068a0b8c15d83a705e639d40bd81730b1e3ffa2c8cc1f0d365d822c7c3a705761404a0e802516ba0fdc1fa80e703ae00d227ec6590d36232c230cbaf1a65075e288863e8177010c46e80ba82df237402140bb8176010c46b81d702de29e20ebcb4116a62d445aa9701179505be02188d7017605bc55a8b4516862d1c23081d7159911863f887010b360a949c88fa912d64dcc1f783ed0d52295c33086632e9d075e02188d716860b8c1f98f77067e313c03d81d70d1e5f7415bd2591bf5075e9768e7c82df17ec39094e70d36231c5328a6313a2310c54486592bd257dc69982d31efd02ee53c8a8305c6010c280942d017650741648e7b027a1c3c15b8b45001a2104289816f0fda456c058863f0c82190c34793a881770b8c02183f507ee0f440eb859b01760adcaaf8ab5159a2a6c01a8a65054a0cc42a39444856f04f4021870f08160b8c15b83d108c25f7c0ef8d2688c3010c205870f027a0adc1e882e30a0250b4a0e82a3059211843f6816f0019118634d86590bf64dd4980875727510ade34d86590bf6166caaf8cb114ca298c53492d113a232b46218a010f5e34cc8389305155a2c4403188092201077e058915a83af04f43878a7f0f62166c2fd865925a2569c691416f8a26367c78787e2827b443402140bb8e1e0fcc160833f1e12440c191800d1d165f7c1d5915a8087010c53d408182f2544a021c2e301020aec41281df02de234c09e8043163a2c6458d8b1f16462a543c2974301760cec97b8a62808704f4412816f11a621c40ef80430262075c57d8b4916a213f456841d782623b74540865903ae22cc5288c1f0d3602ec8f341d78fee1a6c95b91e6826356849aa4043810205bc46981df0b3604f4412887129ca0b8c15d834d0676010c5a08b552e0217ec23040438676075c17d861b00862d0c5a38a9b0f0a3bcc97b868f14c639f2021c1d729ca0b342fd8131008619649ba88b314ae274499f8d3308a6016c01e8c21025e0ada0ebcb3f0bf6423209ec825010205bc46981df29ca0b8c15d813d163a2c645788b1b319e2c7c591869b1a461fdc9c98a6514c6197432f8a111a9e310c512930b116a5efc96a83831216544c4d281551ee21cb209ec1d7104a05bc46981df027a2bec5a48b5115a22d5427ed7012a061fdc9d3413d810205bc46981df03ae166c1a3882510e2539417182bb069a186c09e8af7167e)) (q (ReplayFast.packedGroup 6 0x539c541897126f629cc53a8a6f150a29c453b8f231aae0e148e490210f0e1fcc0c9902b128540d653f82a110a61ef400d81bb039a010c34785d70c3600146118a7915062a1c3bf82cd03cb2104539981b14e22a0453b8f2303c900165408a8326ce0012429c7b120d115ce59f8b45161223945a1443795e2321455741e588b215f49f78e410df229940c98805133628448bf872a800b29fc0028ad915e22bec57f8aef15f22aac79181d18c020792002c1d1163a596458d8b21158e2abc56e86f927da21048fa819306ba375421b8049000907469bd81d116925a4cb638b5315a22c3455c8a6514d229ac197860108b215f44b889b5140223f436f84c51ff258520e8d37b03a22bac5a696a331522b545888abd1c961be4197845910a629945318a6b232625f447e923f07aa475c5b441d1a6f621042b98e4b14ca298c5338a6914d625c44be89b51a9e26146e18a0111fa07445568ab70c0211642be8ff9098a08a471b86de83a30f5c420838506ba0d640e88d071a2a35cc740832f023a01048e3904483a3210456781d1158915ce4208adb15522b940e8c6f903a1073647082a1008640d40e6860f2a660ae419d93290ae6228c333970f028e514a0e6d035039a010c150801b0d761ae434793790bd2439c9a7d34f18154de681a81cd0542006c34790e7067615cc3dd88ac8ae70cec2b988aca1cf38f475e8a8729ce3784bb08a671b86425e7d78adb23962a3a81ac043206a183c71850358682073402182a100361aec35c868f212e17a400a90e70efe1ec481a5363985e4d3e4ea8c4aa1cf00d40d1934f0651425e1a082a1039a006c3478ee3115a1dfc81ac01529ce2e245408a87306a2a1275ecfaf15c538f67d78ad8839b010c0e6860f0542006c71886b91c7a1c3c40d88a32206439c73c4e31868245b20e6c2a1008638c40e68e3d9c5654ca0e6c0430542006c35d86b90682073418ec5e9286e0c9c19488a105860b14202826704de319400641cd8682010c1508e3100361a3c4568a81150e2a0c3bf88410df2231c5328a111a9e07343ae847f149217cc5c7831d206938c600d86b90b061c3c40d9069114639e4ba382c30c621d2c5d6823f21a50a8615088e09bc34c5c5a98a9f0f262c32686cfb32bd619647fa4bbf8086619c4dc4b9196b22afc5aa8aa52aee2b5a3edc5ef0be2126c24b89730cc319049bc863a8aab17bc2f892971721132e5ac8abf16022d6ca4b8aa48633595ca7285550fb6539c6f042a18cc2010c5df94e530020a8430794e717120c647ba84cb2aae23ec3e08d0b25de2a1455196211525132e021860f1eea539c5c485f909961a3c6c18a6514c629a45c3ca111a9e28045c343198cc22efc02198010542183ca73868926c6343466e94e71712539454083191c7934361608b2125f6535c1e883b12e1e3c041bd4319a9ce0c645a28a9b16122d0c22c909686332a1454387ef2c4234345498a37292e2844556831917f934363f796211ca22a4a5c4d4e51d792e1ea73801529ca2a0471e93670eba3a045428a7923aa2e1c5a288e516112e1e9b38d0d24762e1c588845917fe120c393822d17112e1e9b387ef2c4260d45c383471559132e021860f300226e433b8679175638c45d3807508fe132a718cf7529ca539c9168e3d1c624d9c9d04e3d95e238f457f53a1950a4aa61ee92c89eeb3dd4563522da9ce2d2457c8b4d159e2c2c1ee87872551132e30780152bca17dc046802f02220df426594231d1a264c0dc922ca6c737ec1a092fd26fe5e949b1537f8bd6111ca1c845ca6c70d0497e8dfb0c1e00542fb808b006a4bb4224800d033e2294a2f52ed8c7215bc33b8598854319845df804305424bb434786bb011a17cc23f92fea6a3539c6c18a6514ce353c6e1936315f649a45a852ff9b0629946a78a81150627bc54352ed8be22f2c4b9808d0c8218ec018937885432efc330868900860b046fd92ed25fe5e941fe8f4f0bda0a82880d4d716410c660aa96048543010cbd2868f002637ec1508319114e39827a7cf4f029a0caa730c4eb08864d4218cc3fd115a343c3bf818704ca4a14a74831915f6374c57e4319a9ce2a146e98ab916a6525c54f42a1a9ce010cbd283fd0d721a3c6fd82c129ca1eec96088ad0be6440418c8a85118e298c512935911860ecc150827102a239829acc7ed117e4e829a9ccdd167e2d345a58b0b153a34e452f91caa5ff37ec16085ef088e00340a6815125fe126ca3f8bd306f208ec15052ff8be20b043dd88e9115a230418b8378a5db010c6fd8bbf0cc20d04456877f0f724bf4bd285ef08fe111c0068d2107a24bb458e92c9163d4bf616083fd26b14bb6a7394e50bde11fc223800d1a420f449548a851bc24b26ad28d24a5532d245a58a1b1a4949a65a98a9f0fde3942933cb5125de2a82911c32f06662a2a8b3caa715a62b0c56a949715193dd6a728f7515a544065d586331182080c1bf508d918615145d34f75959e2b445668ad52c422b12685caff1c7a2be240ac815157932161978d0a97af2b3c56987ef15a92efe6428bd70e261c444508bbf0cc2010c307800d1eea19dc33c8bab19de2e9c62392bb114a08cc3a64f7581722ef495586b90bd2145c02c802100f13b860bb874c990b2f5c389871111422efc3308043001a02e4642868f0d721aec01a8ee120820d2c52288ad2972) (ReplayFast.packedGroup 6 0x29b43e08a848453056400288d31bf629e4021822915f62bdc5808aef15fa196490d847915f108a60228043151208a455c8ab5155a2aec32c921b156e11e63888713001a11e405c808903ea1902114c04314fe1bdc32c8dc9150629dc5368a8514ae08a4425878b1a9e1c44389875d08f211fca8247c18f1655da2c8c78b1fad062e5aa8b01154a2c4c3c58b9082b301140028a7900861314469818b14fe2a2453a8eff02b21a3c4dc8ed91dfe2a04538859115722ab46a391610fda5fba2c8c2a5073229b4541907f14ed062e02182c11e1232a40c584798d761ae41608035208200320c5c04305823c246df8ed91a8d056632c815915f62bbc5488af9155633640b097d082b319640c58cb3274e29945318a111a9e310c6e492db15722a2c55b98ad155a336440591d527aa2ffc2418158831719645678ac5151a2a9c0e68cdb08b205841cc925b14ad01162c8818b008600143db80450c1e308c71888d30fb629fc3478a8914f2539432c847915f62be46138afc88f319645408a7108f24e9c3fb8aba8b23010c00287b7008a183c61185911952234c53f8a890f821a3c35c86bb17965f9416480b9006a0f44133837f11960e0c5318c43098622da5e5c00d011a39da3e0cbcb001a2ef476c85f11796003404397e5059237dc9a282672575011600287b711a6062c02187c1008a0aec1a388a31c526004716817502d64a5438f80210892111c03a82f307062a247c2868f206b40ac5288c1f1a2940ae45b88b530c61fdca694f85abca1902714c0150576228c7858f091c513dd66598a6514c629a45088c431402252459f8b091de71e0c5ff49498cb24c1436c87ed0ae2252401a4e3d85763c2471bcf0b1146134c0064e29801a5f9405c84d318921aec4ea8035051e07ba022c7c1031601140024e1d988630e223cc2a507320f741978c39188625bc4f59629116d092e88d934d08f22be2022ca8314f2010c4698a7f0bae2a2432c804514c6310c1254d4799522e94c26800c808b011453a4ca9858e43e213ac1830bc1011654086f914de29c46e4827500891f060c5800511a6010c00a834125fa0b043db8dfb0b2222b437b8d4726fe35c42fb808b006a1f0472a815502ea05ac94a800d0a06161cae6856f0c8622340f7818719522c745a48b0d16aa2d4422c87f71c0a23dc3964ca999522c6c58f8b0316461e0c7794ca984522d3c5898b590f062ffc6548d1a8f832a0c02180050b22062c6b888d30f822c6457b8b3f168e2c2455a8b431c52486a6b8c34125fa5e923e0c043000a16440c588d30f8229e26b5caf90cb238723e0ca890cb208a223cc8b31b92446c3fb8ab6845329dc542921b1501062e021800511a6062c114860f18c21f043ed868f08f23456bc697491195322e0aa81ea8f830d3c36fcca508ca2e92114ca83008600143db88d3031600549ee822908f311e453145b194ee180453c4479988611e453f4229800a010c11484c58e1e0d3c40995e123165da4bd2864088f3092c150d6fb14f1092e53a8a6f1b922a22114ca7514e20f749a58a84839b2b5c6e48aa6836b1edc00a870f069e204c65295e123160b1c3f181b9111a07ba0c5c2c1068237ec97e87110e26003405c808910d201641ff947f23361ae4acf4005800a07340c587c10026010c150801b0d761ae43478853036a29945338a69142225f44da8dc314022e2454188410b6211e4791985927da375423f82292a4e183c2f98b8b011a0c3467d8007114e3082114c781202a1be42be83131ab6180422c8bff0452131436f824b0cb606f471b8b968317001400981cd00860a8400d86b90d1e214c5328a6712fa370c6458b891506062c30787af11c2400c5398f2331722e2c23f8d4925912e2e27684eb0a7216520c5ca8300860a840e6800500361a3c4298a6512fa299c6e18c8b2a4e353c4208d1511c25d1c42095271bc2062c45295d7250262e41898d252d3a0a0423f8eff1ae22e2a68acde111c2400c54295d72d3a472c5364c8bad9e38f475e834b15063b9498b8841212d2e26c5e8aea8b63596458d930927d911e656c8a8f15ca4bbc56041b59c7a11e47d7892f151e06d45604005839a0a8400d868f0086001430787b918c22a1c4298a6512fa353c2d88a8117120cb445645b18542073402180050c1e31843dc801b0d1e3b9419685b111c12e269bd8a8313de11fc2f9807b170f29c44a1c30b1eba5b122d8ca7f10a629a45008a63130a299430d894314f22a0c4b8937b170e29cc53a8a6f150a0e147d485b105b12e1e4be937b14e629d45378a71150a3c8c1c28e4f1eaa345491d902b1f5242dc02481931f09250e38783c91a12055486983831285214eb4a885292874dec532897105ae29ba429ce4b2cea233a002c00511c10796c428b54800b0734150801b0d1e35ac2fc885314fe00147ba8f1729ce29945318a69170e2e22002c7bd0542006c34781cd1ad6214c00a81bb0086175c30d80051e160d1c45285e102aa2a0453c81e515d62d4c5888e4b0df24d9c64541e5859a2a0c9b381e490a7005439087b110a639cc53f8943150939ce3d8834712fd250eb358a671b86539c00a8a8712862a0c53b832d0f0e0c4c7398dd29ad7073402182a100361aec347903521ce4bfc23f85f3011a33ec6b550e78e423b8c196834712872a1c53c966b14d623f45338dc314ca))) (q (q (ReplayFast.packedGroup 6 0x39de6a78d5c9c7b5d4c4594e2996aa2a9456b81912a49373e3078ee529b62f2c16480b9006a36fe21185909b17010c2ab860f098a040c3ed4d71b19e2c722abc005020606d413a84c50aae1a3c46e8bbe9a1b01647ff8590977f3784bb08a6514ce29a46a78dc31402575caf594cf1a1a42d24dccd8b1a49155e00288dd04ea010c08189b926da13140da80050632536c29885570e22003405c97dd0c820fd429a8217285a4aea2abd4db11460aec0be87472e8e2eb2298c54310651316021800504ea13142988bbf0d76183c0818ca9179514c630785ef0be2126c24b8ca9001a56dcbf283f52761131613a8103000a010c26285310aae2efc66ccca900192efe35d86b9304a5f92298c043305232a429888172fde0032262c275098a00140219657177e1a3c35c86bb195233625dfc4c504ea32a45df4d4787ea5e92262c043020609d4a6d84c50a02329416485310d761ae400298250086040c13a94db098a140465282c90a621aec35c8005285a00d4108800d06fa144c31983948a63010c29889b884eb235c00241b5800a010c1a488d704ea0e9c5fa916917e6237418c81b5177d09d6021800511ae0d240818bf304ea1ae435d88dd036a0c6477187b129b617a42f380150bc205dc6a3800d059202e401a8e930b21351ebd283f52f4a39fc146846903de50b4012826501620df20dac043000a237435d86b90d1e0d245f988d714f232a40da8cd9a2aa00d41fa82112fca003438d851317261fac3f6883919b22d54b8093a899b353845a78b5b16261be495241b5808632a4002834917e6040c3d881b50a020054a1685e102ee009405897a507ea08441be4275808600141a48bf311ae040c13a8cd911ba0c6266cc04306922fcc4dc88d70f62536c00a8cd907ea10840dc81ee99b3010ca6d936d2fba259c04681f50bee190400680b119b210fc34685430e89259e018802f016e11ec10b85352afd09d6021800511ae040c1a48bf313724db46548967002a2efc3db827497e7183c8b64bbf80864d74081800513720824c158cd92c35259e0218ca9000a235c1a48103194a3b9446e82c913721404298c68d02b302c48728640820700141f9810311ae0b0419f80430026343c0c388691bf649640a6800d1e12111c46e83190c1e37f4730868f0efe2a146e98a828207010c002833f189e022c1f988691ae24bf46908035001a143425086410c7202c446b868d0a7614fc2b78a4911ba1a22022c28f034607ba002c04500361a3c00288d302b2040c298494983222a42298ca8314f23c5c532897d14c6310c53a82830a621964c0c453192ce2b8a141caed05062c02081c159000a040c4698043008a006c35d86b90d1e1edc61183470bf2183c00a897f1e2e14c45318c4330b62a22298ca79002a25fc78b8a6318865fcc5328a111e1617840aa831d30f214c457b8acd167e1be47ba45319e2e29a45008a631886252218ecb55169e1be47794159800a040c4698043008a006c35d86b90d1e0cec0ac831d0a6253949948155269e17a4456877f0f6a5b7c5328a631422310cc2d98512fe514c615c833b0f5249cc45685e924f50c760218005008a006c35c86bb1b2e05663db8c230bd24d8a081c04500361a3c002810311a62a2453f8f1714c6310c26196f28207011400d868f000a186c081831d0a622efcaa6815930b52efe3db8341177e22b2298c8d300090c76021804500360014a9986bb0d721edc1a0831d1159040e021804500361aec002861b11a614c45f9954d02062a0a5f9c3411dc62efe2fc8bf28a631ea43878dcf069e204c88184652ff505665288c1f02632a0c73e8a84808b00140ac87b50086183c02288d3115a14c45df82bb24d6228c6a38e610936125c6b587db300204c438f868f0d7600d40a38dbf070640d26dfc2bb259602c42c84d6b8576228c654800d0172134c35d9407006a016417585909a8f0aec307870f0d7e1c443ed800d0d721aec05c80350b2249d41749092977f14c40ac80050086183c3da88ad008a0d2a125c65904952e462328fda8b23602c1bf45578e36144cbd2885f237914c602181590c1e00143da88ad11a60b046fd833b288616442ab8e613002126c24b800d28fe05441bc8f4f1db217b431c935d0a2e14c4817455785821c4438985568b230b040218ca91e12155e6fe800d20825e920acc00511a6155c021804502b208a415d88a30dee2e445df8d470d1e34545328d4f0b222bc457d8d6b15ed16462c884789a8f010cc0082290576228c2aa8cd90e3e051c4548e2c99b311242238f8488f311e45854bbf977e1a3c68a8a651a9e164453b4c2796822a6c3c5941a8b2329b45428a830b2229c25dfc713177e49625c8cb5516022a9458995a116b22b5c3c58d5d07ba56922abc043008a056411482bb11461bdc00288d3098a32a47848e3d0d1e1ae435d855714f2309c57d8af715de2e4457c4c2794ee2a0c53f8eff0b6219645368c27196606445328a6913a225f46a78a0123124f5444e84b70b75309e5678b91801a00d48b0942104221fb495d87c1a59e1f9a2abd355001a00d441c8211257649d440b850b0fcd11e658698d115264bbc56242298576228c19d86672652051c00687112e1e4c6c780855682b30564114804514ea29c41ee847915722a2c55693bb157606443c588c91aa2346a23cca8314ee) (ReplayFast.packedGroup 6 0x496333804311aa047ca7395690c361b1cb2b831d024a37ec48283d107fa1bcc464833b14c6310cab388b30706190c781863929ba1c7a482cdfb0cce047cc00804311aa0b0430d86c72cae0c74482800d02a205341c091fd06552416a7395690892190431c8643120a22cc52b8a591a9e370cac18a131bc23504a8f90bd153d284e1a091fd0649199e02188d5024d106e5108afa8317115c57c412785823c24654800d01725f74320851128fd047e02181270cd6199c092818b0836101c0198da12ad6190c46a94db001a1c4445182a305760dc408f86410f6257840f2441b83160f4402181270cd6190c46a866729b6106c4d589b9a9ce23224d5ca6514c6353c6219583288e3724a5d441b867648220c5c043024e55ac321866711aa5f74a6d82b7001a1c4445182a30576047c3d881770e8e1fb4a7386f32e925024baf8701031622cc17fca570b3e353c56491731589062e5988b231626166c3c382fe823f3784a73818b245e26acba494092ebe1d8420d811f0fe212248ef8aee9357062ca7386f311925874b00859f0fe2446a3b0d74928125d7c39fc9b91b451bcea7388c914ca298c6a78c432b06511c286cb752975049ea6d95910c7602c431c8bbd024a010c00687110a1a141cae6859303ca049c8bb46ed89121e1c95446678086235438786670cde55ac8ad96372c46536c289987c8ccf4b145de94db001907963a482410e89049602188d503a202dc363861b024a595c107831d03ca3bf42cf88b30c8618ea2cfca5714a2353c60f95830aaf539c6654491816e5e4a0f2c031005e010c46a831903ca19ac337956b1952082c00692bb276249d403c431d96aa2d3c9b3831c87f3595c1fc8af315de2bfc9d68af887f322dc52b8a110722371a107c20f15a10e46152832f02dd0c768798b54824b010c46a81d1016e00c4092839107f20f4453a94e706390fe605b97dd0122045c376863a8723010c46a81d1006200bc43780b70a020c6423a8391036e0e4c1e8976f14ea1c3c1638213192e1f941bf81530fda0e0c0aa8a89116a295c5288971183e232483c8d7314e10e4e18c80b72fba284a1c8c3190e1e1ec45f6989902da55acaff4319805e00c465b41258086235405b8031024a539c18c83d114ea0c764648a6514c6353c62194472f26190c335866f2ad6372445b8da100ea52ec1c182bb02f60bda18cc8d503a209d605b97dd0122045c379863a83cb02dc31d4125806200bc43780b70a020794092810722b6614c01241e5806200bc43780b70e1e14042c986f50cde55ac8ad820b2c46612a0e8c0b705820ffc88f956b2f2506d601889b282073bb4b4440438086040c00d86bb0d721a3c00281b503ca183c46e81d104ea595c01a91552ad220b48488bf3115a1dfc04a8e290cce0fe4009901f001a125c273855b0b2a14ec0108efa83a3001402181e511ba040c00d86b90d1e07420f2c00511ba06d400281e511ae0c620f2c103036a006c347800511ae07945df80151ce60c74a738b1d16322c8c7528adc863b2a2480e8a7e83cb001446b81b50086040c00d86bb0d720cfc0f286672b5e561c3888de283cb0cfc77185e9231a00d20dac0430206006c35d86b90d1e001446b81b50c1e23740e8909117e6362c456877f2a9e3c2c2ab8f091146308437b967308fe5afc5328d4f1506374454341d18c1e3b943d7833f068a0d24b67892f1f5e004c42096bf151e2b045c58a6503221e2423f98c8836b001446e800511ae1cfc0da80430206006c35d86b90d1e175cb2b803522aa42440e88f0b0b62155c451831d0dee3784610805b18de19646e781e5116e22ccb28839307221964b5f820f13362994534859f13a2353c50085c30a5a2e6448389ab1ff6064c740876110aa12dc2484c6f96aa2a9456b8b4f228a5954a85455791420afc2ab800c863b0a340dd8f0b059a45543478f091146003437b831d0cb2373c45b88b307061fb417982f100d605d47a080250856142c13793e2863b2d545768ad7169e2d6c58991452caa5afc4cd9367254a4fbc5328805032628448bf831c83a31cfc00288d7036a040c00d868f1bb64554b2b81d10cb2373c0f28d952ca107465aa8aed169e2d6c589965503a11cfe00288dd0e1e228c0da800511ae040c00d868f1cfe31bc1a28f0b057e3a4cba3918122b61cfc1dc82f901ce4394b314e9380860014081801b0d1e235c0da870f114639fc63782bf1e160d1435c88ad0bce00342898a491cf211a43a18bfb05f23074b314c6fac1e556cb678faf1d7a5afc32c8c6f15b539fe00288d70e1e040c00d868f00860d243d880151ce65e9414681ef04ca09b43f287ed151239fc749838f155e2ad483c94e09d272b9c57596c910824ea273fc8b51b9f294460f96be836b001446b80430206006c35d86b9067e06d446e8d8b806a0fe4434901f001a3c2438d85578a2642cc1048de7098b008400f8836836b001419f80430206006c35d86b90e1e228c88182c3036a5d1c01a800d07f2144c52485ed098906d60da80430e1e228c16180050b060cfc081801b115a3f6c2f495e12f4a0fe4262c32904ca09b43f541b58086001419f810300363b8c2f4918d2f49040e0218d8b0d761ae434785570c1e131413a81b50206001446e8dcf2cae4554ab49801006a0fd4714877f115a108c5e582c726c138a671486591c79)) (q (ReplayFast.packedGroup 6 0x47c46a858d041e23eca7389b91a1a299c9338dc324d207e622b92ef1545047e09381d1033a077c08f804311aa08347cd81f924ea20cc17f8237257507e6021811f024e07440ce81df041a19ac29b92ab03f108363d782bb1c4e1c4c92c852701723b541d6817b0b2232e20efc04311aa077c10684d324ea20dc00f98371441134e335850b2e524aac8dd840717ce099c006871b0fd5083615d820d0e3a1c6c00680b909a61ac435980352376099c3e0859083bf1c3c280820d103e55ac9df82110fb25ca4203419d83a212c4093804303be325c1c183b124ea0eb41079739033a23ecab38a51183e155e2ab8d0c833b19acb9c850b255632dc3f6820f0316067445a868f14a2573460f800d20a2232265bc50b255649e46e2800c83bf0744093811f03be32da713c7470e8a05cc0bd846f2529373e38087cc9b8f1e246a04cb78576010c29381f9000e02e488f8ed483f30aec0fc458d96aa2d6c5808aa515ae2d642ab8d512a8d077e28097ca83a312c40938043023e185c46a833b03a229142c683d107fa51fc71586892ad2077c637833b057626e45318c432ace22cc1c1864305e20bcc8cd90a51fa931be5a78b5b16022a947678b588b1b010c08f86170676291415d8323064a325c1d692f31ca912c609380432b7a047a106d55d2c46101cab586b3173906de2838544833b062c5ed4127841a049c0db83d10086047c30b87af11aa067473f8cb71c5226e43218a6514c65804248897d1886101c6378dcf0066099c71388b507064aec92c8dc7001655c42588df702e202c4012858d08de1392713d61d27921fc49fc824f15f932de38783d11c4e1c3c65b4e7f96aa2c0456b8abf154a451491182a51b1706440e3419d8086235408f87af024e06dc1e88a891b1638a43218491080e024c133819d059202e495d8fff00b138a64dc8a6318864e026c5c043036e0f4446a8a890e1e362c713c26f04ce55743f587ed103e456c289956b016218ec3478df707062f6a6fbc591257642b26c5c70f008606dc0938cb7880e1acc65b881f314932deb11956b0921049e0db83d10086047c30b83ff07fa38c446a8d8b006a1ac40938cb69b17010c08f88d50c2e38c400981b707fa0ffc1e887af0de6362c00989b914c6310c09288b30c8600d4358858909da1bd42b197b50c79362e5aa8b5b16b200d455285890f1213b423f92c89ad31e248ef4cb7aad2539c65b88c914c6299c6218dc3116a55ec68683990f562af2686d67d15f532de5aa8b4f16b62c0455f8d69154909d61528f72841b010c46a92c683bf162424a94dd2c8d06de02188d5258e010c08f86170f5e23546868013036e00cc94686ef0dce2ef410641b79a1a010c46a811f0f5e077c6c581b704ea00d435897dd196d362e46a81d1056e4e24bee41df808623540ef4d0d8086235408f87af0c2e38c46c5802f0126067416480b91a19067692c802f006637dc006819d02da48c26fbc4650e8a07943f6956b2b9a1a3cb908a891ba3298c6218a7516ea29ba6e7cab92cc22d426c5c11f0086185c71888d50f5e077c13a80350d625f7492c8c131b9e05b47cd8d8b0e923a2c23797570049373e7138c129b173e6c3fc4c139b162dba13ac8d50d6609d20efcc13006a1ac40ef4c138d660e4a1b6d56b0a2e0db2106d2591b8e0b1c10683790702304c05887f90e8d323e1648c8e9b8f3f6c6c5c4650019077e28881df0cde0c74ab54cb7a4b2371c6e78cb708ca11bc3a18d8b001932de3a48fdb148232da6e7c7450e8e11945208ba506f1371e6e387490e8a3e6c18d4dc788ca11bc5d2800d18261d1c6c5d7571065304e5208c130635336e42081c6823f010c46d811e92a7336c4a98b0a9997212c541436d86da18fa65bc2c706f1325e15d8d8106f202c405c931b2595254e4a98b4898df2c745788901155d2f6e4658bbf997a22d25cfcafb15222aac57e980d15852886120950894274ec400649ab8482060a4d1d56b2b9924168c48a7487f32cb45798ab116522f74598439580163f6a0d4cbbd041a080cae6800c823f010c08f802b8056237c0d4411f8086237c08f4125950a1fc4543411f80860494371811e863b1c3c105915b0fd1049609280430d8e186c46a96570a1a0c72092c04311aa047c3478015120a0e5453c94e72ec229946568d4f024a39cc6f08fb3198e5e3c2cd96ab150636ccb834125aec2298c6218a89024a0fe44588a871d362a121fcd76114ca298c6a78c4307f12416021811f120a1b944d1833b265222b439a8dfa9347010c08f88d50de61a3c4828de12ec229946a794472b06539cad8490586821b9477146f38e1e37ea1cacca519520e5416490e48ddb07945cf8744823f010c46f811e8ccf6014564459f804614dc5d6438d871a2caa286c9a31505077e9628bbd2052077c31e43f98a1a560a17fc17b2a11049609289ab13725d24a04975f05fe368a092cb3116aa2d6c5898b0116b21bb456b411f80862354363861b023e595c18e8125041e0fe4ab4859f2ace22cc1c1864303161bcc15d8bbd0c7618e405892cb1146051c5ed43f987f2083a0c5d74928120f740c543f98c361b1cb2b831d1952199c16480b92fba2ef445183d10c8637dc269838307f2016c02c807b116e295c5288a1112fa307c6e38c85208e2322333c00d0e36144c962866b08fa3ba4524964d095d) (q (ReplayFast.packedGroup 6 0x5f74104935d123e32bc7658b6e9e830b1ca7e4caf8036003c31a97dd123e08349ae898704120e4c5b7d33511774db40069483089614d4346922923d2085a31ac01b001e261c1068677174e18d425385ef0bee183c6ef891f1ee918d633b86350e2a32ba31acbab0cee0b8c6fd88a31b420b1c5d284b1290622ec31a826c930f2ef431d891f0963228c6fd82c729065792007c01b001e228438b8719001a02e4bee8bbd223e2eaa007c00f006600c4106801b1f0a1e8c24e8cd70ac23d0425897dd130e002c5f18ce124c9261e9ae8b6e89633d04321801b001e00cc0188f850f46335c432883905fe061c24e820d0962322c5f188a305460b2415d8b6f089a3ddc54282890df629c480e898715e140768278d5485132c6c5948b3f29aa2adc7bf82889f0b003c106801b1e823dd4bee8f8509463fee0068ba529f93e161068f75006600c4b1694dd26ba112a7bac01b006600c433b847d11460b1c1648ba52c9a128ca6e92ec9e9f3b2c17182089e83003c77d962c9e7b412c5874dafaad233746d7954b1a7e4f048808a0908b20f74bcd88c89df700cc01894dd0c713bce55a8abd155e2ab483b893c9b5f2b24566869b1b5d3bb655b82a5159d3af6a6a93528cdf5d54542400f8036003cbee891f001e083400d866f04123af43d183931dd93af6106800f0cde08243218fbf1d7a55a4aa588b31a7e294460f8dfb11465dd415d95012ba61e342f28dff08b2226494f45e58bca2aba75ec01b07270e4c8ff80348cdf003c00d8ebd0cde1e8c776c26d093258b2136c7790eea09b4436466f8cde12a422286388cdf003c1068ebd2ad2006c6fd88a30c760a8c15d80b7006a19bc76ac7a5034a1de275ed7dd00360e4c962800d1b6b3d2465cc8670069003e00d800f196f1c543e08677195f368448f47c180362ef448f400f801e006c6fd88a3174a1f043d18c9789324c9a3e0c7c105c6006c4518ba5058e0a8c33b820d001e2e9c64b8dfb0c8611f4657863508fe2a143379053102a29d45eb8a85197232dca4b8a868c6b2eac171844b0c6a2f446a2c86d235132be3e082e300362eac4518ba5041a003cb1582a31bf619dc5d38c971a8a4c9c23d847f040636d43bb883904c6440412287ed195d36d61018fbf0c86097c12287ed1b6a41ac713ce271d4b2c8441e8b1e9c4f41dc66e8e27165e2a8c5a68b571622058437d84592e09389e41e8b0f1696116474f8dbc9b6b4404657ccaf15e62a445558af915fe36d457e4caf995e29fa6aac3dd038d32be8808fbf1aaa2cbca9b8caf15a935567df88d91aaa166c65747c18036389c3d187c09c6f1ddc0d581492eba00d2713ce27001e083471b4e938efa3cf40a4975c9c6f37ec45182a305762f5446187ed0cdf41548808a7514fe2a1454388d91aaa166c65a8a8122822992007c01b0cde003c00d87a51c6e228c1718ba5093235143bc81a508f50b8e33b8ba7175619e45bf820b05c538de00d87a50f8132be34d8cae9c5322b426a81ee8f83228c31c863b0f822e92713c8a325b22f546cfc8231185322e1a08eda801f006c007866f8e2a247c6d0867717790a1e41e893c801f006c3d281bb041a19bc32186790cee2eac23e8dfb11460a8c16382c9057600344748d4508f6112c0d2828708fe1ddc00a88391916003a6a2cbab088a18d43ba8bd110d9003e0078d0b95e2282657c8afd0df6342a007cfbf001e2cbca9b8b452a0232bc56a400f99723efc6aa8d9f001e2c5458c86f126662822007cfbf001e2c9c5848b430b361e3422c9214801f3efc6a2800f157535167df86fb127a2c14ae98d449b3f32dc55b4d55958e2b345628ad3159e1bec9524cb99f7e2f5c65c8b2f2a6e2d14a808caf995e282265cc8151f7e32dc3f78b1f1686003e5968b0f1fa61a6c504878d001e299265bcb1b16522cfca6a8f7f1411304e6de8b0e94432c6c59494d5208523a65bf8d9e8cdf1e945de866f0c7218ec3e0c445016e1d863bc92a30ee919be2548be30019083600d870d0f2e08346fd94db11460b2400694830ef21dd47c29327034a159c289886c841b08344704501893211945244229888a0032106c01b0f2e1c34114803100660bfc269820d093a50ac2b08501096249945de846f18262e9c74545018e1a342431c420d80661c3410684b10c71134e2b385630ee912c633b8ba71bf64a4217fc7770ad61de2114c01b04521e5c38682ff17560794232962c85ff18ec0588c470e8a230c2378ba68453006c3cb822905fe006c3cb870d0cee2eac6fd88a303ca11d4ad1932685ff1c345de863b0162311c3a387451aaa568c85287788453006c3cb820d8e1a4ddc6848bbd001a57344158d5483bf413c53841d1823e00d20ced8d11619049e686957a823f0d0497e402b804619ac5ce401b8086237c021802b0d5e006c30685f1272e235446d811f0576228c223812709363184114819d041e5ce40e888fb29ce34342ab98d324cd074615d8e36833b228c6528d2b24b1049e02186af00360aec9cb860d11d24a5c335866f2ad6190493a80b92c124b2a08fc04300561abc00d88d5258e1abc9cb860d29b6047c24b8dfd2ede1f6a08fd4db0d5e23549cb847f0c1a23a494b86430cde55ac18e86410172003492c843f1bf607943bf87b10b1a1d84714402b808600ac02188df0086236c0218127096207440ce83d103be) (ReplayFast.packedGroup 6 0x211642288a29c4f11645888dd9907a2c3a65bc8c52ee9284e58083dd18dd26ce40088b487f323245319601188622d41c9c801150100ae6d7802a82b3294c1d1402b803605643cb800f11aa00acbf8839307f22ef4c1b80350bb247fa1fcccb9001a144c7744393afe2007cb4188d50725056600788d5003600acbf89683003e05641c9c02f0632003403c93b082b33344bee8393001a207c289803510ce3ba2007c01b02b2234c00787190e2a247c05c8bbd036a19049b680330a06389a0dac0b9036a2ef2007c01b02b21e7400783f919e626cc01882ff035a237420349b3803605643ce83f9058e234c509800e8f83008476b43f9803605643ce83f910c2134c3ba8641094656621fcc15911a6003c00d879d19a20fdc08883ff016e1f041e896831366563c320863b05460b242788643001a11143ba8c35107217946338f7711920fe41448a6514c6166c4b591872f15319e3ce88870e891f06469801b0f3a376400d8cd107ee32da0acc01b02b200cc3e087170e321c5400680b9177a190429a8c6726da389e346821701d24aea633c1590f82006c38c8717001a02e432085630ace156c278870d177a338429a86430e2a228437b80330062003c1e88bab174e4aec11988d7080e51cc5ff87a50f461da49f992fb18ce40fc53a8a87150a3b3c5364c679c4e3efc5048c671d7a2a142dd88e908b21fbc5884bff87a21dec1908315034e016417888ad24ca016c2fc92fb17fe389ea9b859b209223625ffccdd25f616f44e689d3183e2ee45ce8c6720ee40fc5ff845902c25d4478a87ef1545319e63389cc930f14444c34daf858e3686a7e801a9a5b1bec41e88e897cf22cc52b8a5113a2307c2dd84591739261e4328be68f834cd43e04919840e0dfa3e0c00f02b25ffc451963b0019056600d81590e2a261c3e080b9036b61cc6d04159801e609c0ac801b1b5e1e5c3d281b512320b1c005801b2d0626ccbac818500464db46964919803636bc3cb87a5036a0564163801b2d0626cc01a9759123247fa6d7c00f036a0b1c0ac801b142733441fb89b2839b2b0c56b979f039926ceb4189b2836b003cc138159003606d43d18797142620b4ab4800f18261e94b4181811df602dc05c8367006a275400683fd2c7e1df4ae6847f2906190c7df8a7f1c4e36ba77dc01b2d06003c0da8a1318260564320863b0a6a4db476c8517236211144b38d449427006c3cb8159001e284c05c8373001a4b141048b929427006c3cb8159001e190431d85350a260824346955d01ce284a0dac159001e006c6688cb704da02dcb4181b50c8211145d24cb7816e32da668c76113aa2fac3bb4cb7ad0618ec3208ed90a6a144c346800d01ce0b242c893b082b3006c65b800f00363d040ac4c1384de21b25e2ca85107a1fbc37d88e98f965e1c4644159affe05644518dfb06e218ec320867911d200342228d4504de259e135877c91d323a40064159801a228c25883710cf21904474844504d9003e00d800f0f3a234cbee8967123e33447a088dd02b1259e00788d32fba006c3ce891f12ce21843ba84a3266a00325b7c4591609259e46e88d32fba006c3ce8159058e33cc01a80b7223e0dec1c0814912ce03a431d4967879e4be40488bc482b3234cbee801b0f3a056400684b10352111423d864110c602c43bb868d04be150c29d8896896318e431d80b704521d820acd7dd0726056475a41a991a64db400d879d0ef21dd443192a3042e02dcb418ed906f9003e00d800f11ae5f744c381a9096200c425385f71bf60232258c01b1e8212c245dcb4316ae304c5a544b18036003c46b81a92fba261c4b38b6f26ba22ec258863a96df5f7400d8393041218e496287d330ad259e46b97dd0f2e536c25894830c762dbc13641a98036003c46b97dd130e06a49b68967006200cc77d8f4f1ff640bc17f87a50f460a6c65792132add40be0058ce111ae3a2c0d0942d0a7632bc814c49d24c93fee4c3801b001a4d745b6c4a316d93bee019936d0f2e0bfc77d85310e8e1d140a0853f042e55b277dc8651e923e8c251800c930f247c00d49678352006c00788d726da5f7477d85311d46259c00582c7130e1e943d184a9195e3a4c1bc826910d9261e163801b11ae4db42988ea32ad209b471b847f10da09a41bc8383130e2a1a4b3cefb0036003c46b97dd03524db42988ea32ad2190c0068967006a5a0c7fd87a50f463efcaa58d3f1166294452d84c1183e28045ce8459162a2c6459086f1240d3feeab4826d08fe12647df820d2a9634fc7028a511ff6307c5ce4ffb94ae28440c18f8519ba130495c84592f053e161a481a5051a07a2751c7970e8e1d14136843f0a7e2e94006942d1d453bee0d4801b001e235c5b7820907252dbe46b839322b602c491487d90c8106a6007801b177a1f040d48efb001a2dbc31c4f7596862cb45ac986323c132beaa58d3f2ad20e0c1d3902b14a2130460f8b9d08b22c5458c8b21265e2c7a5cecb0516122c449978b0e96df00cc2b384d30a06158c69887a5285a4a443be49879eee08345448e9b14a2307c69c84ddb07229ea106c4dd163d06a60078bbd003618e431d80b7041a00d40d48ffa8c6b559c54444dd96862cb49808b58835306a446b95cd088a0ea41368ed506f21e5cb15882d2ef908360078bbd258a13745ce400f8036083400789870c6a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x55a43d187a50352003c347824b2a9608245d2800d017218dc35c80350bca164423f83832056295c52884c1136a307c5e88667918e34e481f8fd11d4917964b385e48c6f1b0c7868caf2eb651dc0d8420980122db401a820929061b0a2f2d1e9191d092e46f81a884130fd48f4844b0c6e141cabf41cd80363d0400d800f0512334401a8e27191e06a446f8f3c8353003c00d82090f3a234c14481a900160b1c67980350d6602dc08a82271a4e5a0c76c87c11a5106a600d800f04121e7414488d30d1e5a0c0d4885b172a268c3bb847f298e061c058824b0d661aec78a800d0a26126487687e31f7e190c76c87ed044e0b040e685e485c72c041ee8ad6839b07345328a6312fa32b4621828b11660b8a0e6c667188607344598cb31601199e4bd89d9051632cc1718af726022bca145cac90cce1772125ccd11dbe00d20d4c01b04125a0c469800f051600bc35980b71e2a00340d4844521da4db476c8217230906a600d800f04120a2c05b8115292a234c3ce96830d660a2434787750ef206a441c81870c7e13c48058c67118e2994531897d188628940e682e325aa40ac125957b15ee2ad45ee8b4285c72afc98f8b0085171e741448cd10516003401a8e27191d0a2e3ce82890012236c79e42898ad215b43ba420980363d0400d82092ffe19ac007868f2d06228c6fd82a3051600bc35986bb016e045400682e310da32dc8d487970f4611fc222828921d90b8e1718c56996f08246fd800f0cd60a2c35d86b300365ffc006802f11460a8cb41868f10da09b43bb847f093211140d890ed1a120a263218677174e46140f98fbf2eea0a245328a63136a32b45128a1323562f4645d8b1e94272cbca9b85dc8517006c00797ff1426003401a88d50d86520c9ff91e905162f441be8bab196e2e9a145c01b2ffe18cc31b828b08960a562a08294996f141c31f4a1391aa3cf2104c01b1e82006cb41866b001e32dc3cb8e9314261d5c01a80b71e2a003428990ed04121f8c04a876b14913a4e00d8cb70f2e19ac0078a132f3a1d5e8ff886704221fac31b85130eae37da509c00f003632dc3d187970f4a1dfcb41868f1bf6211474995672af6284c55e8abb154e2aac54583dd1d9d284e4228e932ace55ecab48b7515e2284cbba49679826259a7a7c8451d2622d265bccb711c13cf636194830ec13c56089811523413bee45988b7100255ea6d7cba51b2336441c04cb780365a0c335800f0d661d84668979d1dbe389c6d78c8f056e003421f87450fda32da76fc86704221fac64790e49b5f006c335800f0d6633443b09683006a389c647800d087e111475e8daf030237ec4169569001e1a3c74988451166559c32183830c7e091405880250dce15126d7c00f0d6619ac01a811f1b5d3af6131825f0eed3a4e5288c1f2ee9389e13282690eed36be00795692d0632de3478a891ba25dd2335c00f003600ccbad85690ada1dd43d288a31bf64c72015c2172575003e00788db005511ee0da800c8057003c46f801b00561c5423d81b5123d11ee00788d5003600ac38a870d2ad21c6438b80310066003405c97dd177a19041e884070c86159c2b18cb70efe1e943d1876927e611ec33581bf11663b7a335c66b20ed32de3bd83150dd622b2015c00f11b600aa637c83d150911ee63792fb196e40fc83b9569142640f45ba8a57142211ea65bccb70997132c5a74cb7919229945318a111886559cabd8a1325722aea46cc8d9165d284eab48a632f36310c22c8b7515dd00ae6d7802a88fb129c9cb402b801e237c00d802b001e32dc46a847d0f2e20b404a8b6d2c5919ae81f92fb2ad231bc4598a5714a2284460f975108f611640b08a9288fb003c46a801b00565a0c01982ff09a618e4320866b2ad602e40068a130946112c3ba856108fa37666fd81b088fb1dd441c844d0c86061c0d388a305462a246a2847d02ee1d1c3f688b314ae274453c8dd9159240745794dd9af1e34f26a2c61709da07744564cb78a222194c48956b0c712f5605b86608057003c46d802a9347082c40c87e489630b1c0058007005e0fdc4368e92805736bc015447ba5f6232481f83f9a5723cf2015c00f11aa00ac00d847b0f2e20b43d29683036a060400683f91346008cbbe83a9006a02dcb9184b09427520c9cb43f9801e235400d802b036a003423d87a50f2e5a0c0c0882d2ad21e8c3bf83f911460b0442284b1016e0dd401a8a130c8655ac459824514ba09cc47e8bd528122af457f8aa315aa0ccc8d94bd59166294460f8a591b86295c508887f207e5d4465b92fb08b23762509d5cd0c7209142229796896306d400687a50f2e5a0c0c088d5105a190431d84452ad63514101963f06f90fe600788d500365a0c01587972ad21e8c3d2877f0706228c160836b17aa190432184f1108a22dc52b8a5914a228446e18a29183e0fe4258903e87f30fe4a04887f2aea2f7cbaf484594262b5a258d751196e389c97d447b8056003c46a801b04da06d400684b1087e111424c956b08f619040178cd11d7a079446f800f11aa20b4ab4801b0eee098c41c956b0406190cb41884506f2091415182c102aa060400a81ef065a3bec544957b1166295c5088a7507322af45578abb11ca2ab277dca89116e4c1c52b897105ae3b5ebc28a74908b00bc4224ebd840600bcb41825f034a3f6c4168181048a) (ReplayFast.packedGroup 6 0x2c3cb568aa09e3b2ae41c78b549dcf3b9c90e98b31e394246c63887ca0ff02d433050538e1a134c70887451f361bb25b2c91f16ca0032828cb5b154a3504580504f8e7a02526ecc1a50eee37643bd5049acf62b8a820c06f1dbd40d638b8b6d006940be386901d88d6536cbb84fff8ce6174a7fdd4b50b993f460378f4f914653f4a2b4f15834a1dea779c11d08293b7e15d9261075a08cc1bf4ed98f1a29da751c78d1a393a4e2228f049c6f12a43ba4dd98e2e12a26dfc00d1b6b1c5c4514daf98fa247a6bfc2c329f935160d3945e9a532c045528b4f15da2afc1408161070a0a9c6354cf3a2962e2a65bc2c129e532be19a8a6c87230e641c84c8f942e371a25cca0f188612e43218e0498cf1c3c9ed4c578f1e4a7a5ffd6cd282e445a3fdc03525461fea5f3c59509c92f7630a8c6092cf4dec52b897112ce29ba5e8cf5b0fce28867ad87370fd5284e1a397f893ab285c8e5498fae262b9a4c3c7370129259e1cc82d6927b219c4c7491597da3f6c0be802308e9233e0d38341142a394a3abc2ff093a16246a2466789a611143b0440d8f4a069c1a08911001a1de45f5844506521304206429580360a5404a4637a8aa3082260c6e5115912c63f687452ad10db643387ea84970d1c71441cd8df624f202cd575082500ae00d800f039a1c5c38c8715005602dc08a8208805700ac46e824b00b200ac469801b0f3a073438a87190e2e2284007836d0d72247c01a83fd29250db63618f0d001a15a42af856d0172466c3bd8d9126da069c14c91b10bb2225a02cc02b11ba092c01588d300361e740e687150e321c5c450800f123e02e4335803310c63c342c8836d00b21dec4ea84b080b317b42f3805905d622b21b6c7c11db2593a134c70d093e183c0098e608497236c015c36d0496006c0e6870d0e2a1c6445086f7001e1a3c13487a50f4600ac35c891f017200d497385911cea235c1c195692a9640ac52884c1183e231c333906b207e3a945ab928b161d09a6125801b039a1c5438c87171142003c01586b904d200342f3905b017236fc456402b86da092c00d81cd0e2a1c6438b88a1001e3c3400680b92336364446b841d26da00aa1b6c8df0497006c0e6800f04961da448f863706da1ae4b2190d886db092c1b681cd1142006c38a87a30e1a247c05c8719001e3c346c883d10f4a1bdc3478a8725f62454143ca7f14ee0a1c54246378036092c0e6836d123e02e438a87191142003c3358f0d0b220e0c00d87a3039a1c343b387a50e2a1bdc007868f0c6e0ec43ab83d1114a17cc03d9055122a4bec5049167119e2a145328ef30f9f25f4642475780361e8c0e6870d123e323c0f980b91142447c3d287150dee003c3478757255613c448a9055220228248b38a8507ba2324bc387ce922b2be481f93528eaf2eac76c466b880e36421b6c01b039a092c3b487a50e1a1c5438b88a1001e1ac4335891f017200d42c880b9006a4fcc46a83fd0f82323c88f836c8cd7003c358801b04961e940e688a1123e02e401a8591001e006c0e6870d0e2a1a3c1c188d50c6f55a47a7424b8036073438c87171142003c12586370ad2003401a86c3017217b42f3859100b222b41758ffe8c6f092c00d81cd0e1a1c5438c871711421bdc007826900661ae42af856d001a1dec05c919b1b22190c6708407034e4b9c47088c117fd092e00d81cd0e2a1c6438b800f0d5e1ac412584a904d309a44ea8c130ef509a613480350ef60034258c265191d09a6bd08269191e0032125c01b001e073437386e30d621c5438c87171142185c45688d5001a00d405c92ab0b22402c28b84ef24d61f02104c02f1b5d07360d488dd001e073408a80b70412349c00d81a911ae1acc12587970f46228c164800d0a2618dc876876b26da26c43f1424b801e06a40e68dfb022a02dc1048d2716fa042435d86b30036092c65282c9001a144c8768501096210fc3a487451fb6456c2ec8349245210ac3ea891489634c9c1a486191dc5092e00781cd0d7606a410488d70d6600c4347824b0cd611fc254844521da190c9b689b10fc620e4258466b801e073435986bb04963efc0d48115016e0824693801b11ae044c3478775107229e431b800d0592323c02c82270fbe016c1c190ed0c8617945ad8b3116262d1c69989cf1ab118de289844b1b0a43b2125c00f039a06a408a80b70412349c5be81130496003416480591ffe089a2f2cd7f118d12c67df8a89118e29945318cad1886284cc418a2084970824289800f039a1acc00d81a911ae43b49b689b10fc620e432186bb0d1e1264225844d14f22a1c7bb88c714ca298c4e88c431a7a2a24c418b288413003c0e681150d7606a400d8209005e00c4436800b058e12c48b88e368413006c0d4800f039a045446b81090d761acc01782090f4a1e5c3d18caf230a55bc11882168413003c0e686bb003600bc08a80b71b222e9416481a911ae00c4359868f04da11fc24c84451f7e43b453c864326da14c475195692a96083469f939317ce20f4a9b41cd8352073446b800f0036082412587970eae17944c380348bcb006c00781a9039a235c104824b0f2e1d5c01a88d70f2e1d5c3d28dd92eb5092e14487610d861294b1642098036235c35882090f2e1d5c01a42098d6233446da86b11dbe5e720e6c1a911ae006c7a0801b2d0607343cb882d012a)) (q (ReplayFast.packedGroup 6 0x235c46988532882133433e801f0d06383499092372b6e0c34017829d28922222642ce4d2cea2322444c6831186228c38e8e468cfb4ffc236885328824f4c23f93bd12e6118c46b80250cfa4c840438055006a32144608591080119f64b9807b11ae182400680730b9e230445e966f12325394a73888912fa299433e8d82990b510423f93bd00f6235c0039321010e015401a88bd223e228c37b871f040a20e4444897d14ca5c8433ece4d0cf922269bd8c8512862b445678ac30f022222429c07b11aa235c304868f02260c3404686c10b9e00cc46084071bbe4dec4298a6512fa2e1a9ffc60927fd48b655a8af7245a2b32642d40915fe2af46428ad4a45b0f746424c718c86497a208d4e529ce48b463888c71192104457b869515e931c65328a671a9e370c3ae8b5316822c345a8857d0fde21f2208c3dd28125d7c5658ac517ae2b3434a857d1d0e10446384919858e2462444c88914ca25f46a7875d2e922ae46428ad09113231c6db867c81131e943dc87b111ae234c304808924be4f7471c88c1142605d4b5d888917ee17cc34793ef88fe37565418a81150e29cc7918dd49113022492f8e390f4a18243dc93dd114e2304b4088a102ea5aec00a888914263bd43bf88d711a633ec0178113037251040f3847f305e2a0c5398a851e464b2218fcb370d2a2d02044c7a5114e1ee43d884f327de0c7c15c80891c722304b4040898c12235c3d887b9114e1e9427980890116500c2f782b911aa3834038940522a2501eb408024a80b15042338095263200343608d21006638caa01d13f087e325400686810a8200cc690931908090c7e3dc87a509e61ec49f78089063e510489f80210d0201cc706431f8c121ec43dc8f5b21de1e9427993ef01161134453877f11aa235c469868f1e221b04019831f0b9e1a0445e847716ce2a0454392ff15090c7e044801500e6008400f847725320a74005818303ce0c7c45150ef93ca19cc87744f38c1213ca9ffd3dd27de13ce2798bf6a7df18249f193e98062044c64a9440a7c70c3404685cf00121a0423b53dd8ba2522c026800917ee5b642f95257a4ae305c6f8804d010e27943608f510ada0774a2752f190064bc280dc1411f49120e0b0878f1002406a112c483090e2daa0decbfd10fe4c3c11281bd02c94f5e58d8b350c8a2cfa9eacd87167a2d1c3228b22a78b16c453f53c18d6a512a8bed17d0e0e203a9dfc8790552203c38489ea84af0e6412b53b18e2a1e9446753ad9a82297c72652fbacb24bea9d2d03f2d2d4e8e2698516a713044c36149af91e626bc2cd90270bba382c0018492a70307bc0f6829103050fee3868c7716c60fec5f5537f893211942744c8d804a311c64653799142112a9b1c497092a1b0a4a7d361129e16f29b0c59d0b362c9293bc1a5051a07ba66acb35167e47ac594494f9b0e191459e494b97f6527c012486b82d6067c0f64799941e4ae40ad886b18861bec7028d132f760b441d089eb121616a44f846998e1a1e643a2448b868a3d120ccc2bb05e649dc0388cd4805b06644a5894f11ce00b42d28699091617728eac70d0f2e0bfc8ea476b8e1e206c83493610ad61dac43792972d314d8638787e30fca111494b95e10f361d2ca548a40a3833c5c65e96f2a36f0e6414091c10825033e1cc83dd1b92033c8db8a5ca6ab25f406753538296228417f877710ce1f4c87680349b531c3c8ad874b02f605cc6d493e68cfb19cc33e934d95c21a545715345b13a51a299ad04f24be006a999c1870ec903ce35c85e704d903c607980f10615272635c849f04d9251e4a389c8a5ff1bec3f794d91a714bf699b8308a5db4b34a328a5715422a745498a1111c94b660bd8746a5ab1e6c857506d81de41b25f7c17717dd467e403919ea59f583455452a98e1a52a2952ca5730312f7e5ef8a80a52b3b4c9655291888a12a2183c3d3065e0c1a946cb2316422c6c8bf8b030f1a2562945cb1f16422c6c8bf8b030f1a424494149d593aa35723cac70d0f2a1dd2940cafb161a472c54f4437886e2b1a93cc9b128d1481e57b920715fd49b67fe978124d949a60a481b0a493082c3f3520595a60ab4574515f962607345a748739216241c475920500fa21ca7b3c0cb188630942cd8f6722be114c478890b12524924185807d00c946568ca93a28feb09fc3fa887ea4b7069c7cb52318fea09f443f52059226238c03e9204a45f2634574521da3ea2bf290dc71903420bfa5b8cb1916e22cfa90aca1d18f1484e1c49460a4131c349e2520795de36f457c51f595de239457c498d95b62394572469d8d3a26322adc55b293947869158b99070e104a8eac70d2861471e9d68aeea37b1c543d2893ca34329b43c78a80a3273d2c57c518d869642128c5c7a71e2946065a18b3f156a247454d517f8de22c822fecb4116322c242fe8b268ae715cc58c5173963234cc5935141a28219028b8c4c7112d459e1328378a2c32d3c63d8b54a297014400651418ac611143304f1d8e1a228a688cf1d15cd2fc67b88bf11a21445ebe29151282114ae29585250db143e65ac86fb169d43ce24c844aa1cf2aec55e8e9b157d40660bd9018a1cb1c3c0f250bd964e4c2c59f50b59a2e27aa859cf5b08ee1f9c29c825d112d3b161488ec4a15b0a4c0ba81f082e31c4c0b88746a12f311c01288c3047e1d1a849cb51165a) (ReplayFast.packedGroup 6 0x190c347863b11da579415f948299475e7c56b4ac180d2234c32188db001e237453f8ca315862b2456b869b2f3e19245ee8acb1e5e2b049c387ed28963d0a797c2bb1146247cbd48f5b2555328e3ce88db00d2234c53f8ca31e5e515401593d4a8ab0d1c5ee8a13002a4e6c3218a890c9229f4ae695fe9e5f328c46e88db14fe504446988dd14ea29ec5448a73196a19241568a6314fa310c4c292129947237453a8f2f11b601a453f868f1966236c35e868f0f3a0d1c4698643001e298c6218a811512196453c8bdd002a4e6c6518a7307124e1c68987ed150a512e6e284e099471af415d88a30e2e328c0065059983e4ba2034c643054201a482c52a58eea222c27650598f3a173c2e68a0300de0034674c71719d109ee037970c80d3237446d82a111a62a2453f8a751dfe29c432e865f0c2a17e42d782cd1c32012e1ee8cb50d362994535897d195a23f45368a77031209ec622890b120e249c4758d1700d20ac403e909b009533a621f8ce89ecf29e43228a7c8543234c07fd35701fe2a2446e8a7511b64f540078a7114f22a0453e869525d216749758a630fda1fdc4f4944b150903fe46e8f6700560a849528a8901fe29ca270c71509c103fe4be85d714ea504477f838912ae29c447f8a51055a3d7460f8983270a03fc62e905885430a849ab545396322dc49e285baa897189c38a885b21c13d9e46d8a7f14f62374a25802b11a629d453888db27aa003c92582cd196a0f745328a6314d627444be88fd1eee29e45408a891dfe34f47b385bca897234c46e958aa88f1a6c63a8c11208551163519042a8771a8c53e528795864a1c56b5439871229d2a1bc37f06f204348dd543187a20de4a08542b83621deaa08cf232ce93d0e7a18ad69eab3d5453953ff966a2cf43fb8b38a6c347342df92bd962611645a7524ba6c229e2673c64f2c05280e15e94fc8f2b2b2c1ee8af4801f1afc00742e980e2173a007c70d0f3a4ffc00488db257a003c64882e91f46492c75c42e991b64ffc4438a02801f4ffc3ca84a527fe1e5421f8db90e1a1e743a28887241206c40178187105e1fb466f88d308fe50c495e88db11ba50dc847832d05d20bb4786812b19ce003c9ab8a8914f24c149f1ca712822295a673cfbf0d0a03ac04b942b16622c9c5798ac925d62c923cac70d0f3a1e549f18ce6a86f236c3ce93ff28624af430c543188ca12646dc8ce6a57b236c9ff870d0f3a4af446e838b08d600943a28ef500e247cc44385f90c1222a42e98f591f46176423f819905e60ae478b8a65195a29ec2ee85a314f950ae53e86a30b4617744ec8cad13d22994314941d19662b1c3278ad6a83b2c043278af0a82325f4a02ca7328073c8c7aa4ce78e1a339c3ca53ff8e1a584a9f7c6b70c1a17c2501c85b0e1a1e743a2967910c62184857843f006a1de40d88c9127de280c045811518954fbe6ce84650c314f8e44390aea6af236c53f51ad8f6e308a64ac4f3192a00c418644878322121c4218762987b4884b5791ac9113447c9ab837a8f9f031ca0f436199660f743e78a6481130d843478bf700f62224b7986431c1a016c0444853959a1a54565408990a630f404448899112295a1b0c60906c2016c2e793218c86470205dc60901763d4e2e785d10a7e11dc004843f1ea6023492bc1130bdd02ee30480bb0d1e51045fb804d291601cc21f802108ed02ee05d896d183e1824456834921df29d451dccb314e102ee30488ad069229d40438609115a0cb402d8a6f147602ec16c4a3b87322a221b0cf1714ca25c45448089a6f629bc16c8399071e2b62043c60911a6235c46a8089115a308c1968341010e495c1b08a3b0d0219cc46090ef11421c5438b87192532174402d95b72ce62fdc253868f0d82089c9bd977514ca25c45378a751fbe29ca877c609114643bc14486c1022617cc25284770ba20144a4550ef8c1251045fb84a500aa11dca454ee1932a307c4cc897d1e2e3fbc4a14a3b86c2022430488ad068223540439257002a308c46b88d324be38347ad90ef147632c421f84a708ee0084011807326420144360802f053a07ac3b888a29bbf4decbba8a6512fa29c48c4830907ce2b62658c5f30bde044c9f14a3b83aa19f423b9299147519f6010802300e6001c0c1436181121824456834111aa021c92b80151846235c469867d0e1a11cc2358cb11c1a0d845fb85f30ad2377c0bb816d2ccd377e235870d07921d1c8058c47105643bc0368f1d0d820034a24802f053932c671c88bd19610d86adb830d02da486c0d0802f079221b47cb40878c1202244568341065a308c46b88d306c219f4238846b09e6021c7068dd5a7d20c32043c97300f638e446088bd02ee05c43a383c9001a22840438b870b2219aa5c3d4e7190a2994444c97d10a519f6044925f1c7222f477043618c12022445683411846235c469836124be17447f6948b0d0238e486e800700120134028967317ee228c23f93d30d1e1c7c16a8dd486c302243048c23115a0d04469867d27fe303424d8bf711aa11fc1b086c1021e100c236846311ae22245d3976a91132fdc34793ff27de30321b0c68f27fe11b446b860913ca43bc35d90dd20160d846ea4853a6f62e1a1b0c361174e50742c884068cfb182404488ad0682308c33e89e50ce6442c089830c8cfb02243048c23115a0d049ff8463065a))) (q (q (ReplayFast.packedGroup 6 0x36ec35f9683001a11ac6d4909898fb0474063841891ef182492f85cf09e6325418686bb0bdd1efe7e58a688a5321043c385ff077a1a6c44c8db289c3413c6bb43bda56a329a09ec8b311ee404207fc613227501a64578045068e0cec00780ff077a4d5c09e8069150104f6347869b1be229ea034c045067629c4022833b068e22bc07f83bd065a01a43ce88dd09c222dc70283830f7e29944be8a850e2a216c3bb8187280a1854022926b068e236c007879d027a0aec003806f0a5217442e7920d0a7e23b600f868a827b0aec48f8777254a126485282f700e204f454247bf9196231c78b91e707a220e415d87151e921c8e784961289c3294460f8cb314e90ef646d8a7f11ba003c022833b068e22bc07f83bd09c21c8a3c8c3830bc91c8e3918a8114ea29f45388a850fee4baa294d2e71add1386b418717057653f40068f2f00de4b9ca8743bd808a0d1c19d88af01fe0cb446d88dd14fe0ef42948a72877b01a4007879d11ba22cc1de87ed172a1c5442d84e1088a1f8a294d41114a2310c60f8c752ab229ec70c804b987229c2022c8db009629fc7f588d3008a2a220fdc1fb06b1011646e8a750a5229cc00788db00d2423c022804b14fe1a7c35087910c1e29e430d85f912ae0f5c1c48a5714a2274460f8983150229dc22c85bb0b8636dc44e85a10f3f0d6c80783588f2329ec46d9839009514a6025804511a6423c46d802b1eb2183c7f58b470a522c62114c6951679012e0228a790096234c847806911b62374544822915ee338c294938515c514a646d800f167e0114034802b0e462ccc5a1859d1c0a31fca29422991ba01a484788d3151217e41148c2513a227ec52b86d9116614a4c0c88dd001e01a446980451512274452b88b7045e27344ce8c1f00561c8c9ff8a850b3a189c27c8e050f7e2be48f788cc8e471c54b414229809629ec3ce88dd001e01a484788d3008a2a242fc860f0bd2170c114805b14c6310c45b838305e60aec15e82bf077a520c5ca45e99c462a02114c5bb0b86167402d88cb07a208a478b82b91896394c97c886919fa18da114c3d1057600ac17982f50f2a0eb472985e902fd04f65ca885b1e7608a479c404b8bae003c46980450f3a423c2fc806911b6237430c804b151204f457b8acd16320ae49c28ae30bd21c8c52b89d1195a45cc813805b00f6518c610472391b6003c59f879d00d222cc70287ed168647fc38a885b249a4e7c66b413d91ba29d446e800f11b601a4469908f0bf201140258a710f3a003c46d806911a6423c2fc80451512175c30c82b914f24e1453985e9027a519c0d3811f07fe1e7c01a45e98e3206b450a8d0e827b0ae47a18c211896016c1e884fc80972a045448a7f14ea0bec71b93a7196a274453c8a63267e166c3918bc6808b236c53f908f008a1a6c70c404591a62a243ce88dd00d2423c304804514f6298400a804b273642b4007813d14c6310c45b838314ea255c5398a81057638141798a8500de3dea09ecf1718ea04f43ca94171e5d04f653a92e914e101160258a61002a423c304879d0bf2234c46d800f11ba0ae4a3388cf034e474c02287fd07a21c5438b81ef00f647f4088813d111a10141bf877b070611fc78d91411eb223b42f4932d14f517a65938b33168633548f6404ba11e1824530879d11a601a446d800f11ba0b3463e85e91eb2012c3c88af7168e2c9c59985a3270a2b8c69789d9195a310c4f48a65116e18a48f68383012e0f446c04d2f8b460ae463e85f923ee177403d847f189634bc1ff800d18421c5c33385c908951e468478e1911ba29d43ce82cd11ba003c46d8069211e234c530860918fa17a40258f590bf23b2436d8a81151229dc53e8a6d0f22168c78c8a5714ca22dc20788ca9e33284465685dd08fe12dc5ca8f1915093b264fe89f9195a307c46583d1189601ec8fb8a7c809729fc2d785f914fa29ec7ac85a314ea3bfc5448e37195a177423f8ec914c629a44f48a010c4e18a436d86d90a3a030c0258a709d93231c41c891f0ee938de5328cb514e117a6847879d11a601a446d800f11ba17a471b88391d921c5c45182bb057250444648a6318866062764cc7d1cad38de63e8e371caf280c0064e378c12002c38b8f050eee10fc25191f31c6e1b0c45182bb1d9138de63e8609005e06c415c8e570b8e61922f4c00f18fa423c3048a610f3a17a45efce9311f2134c71b45e9801e13c484788d311b6237441c885b17be29847ad82bb30ca171c7974069801e01a419d82b90bd2417c63e8f4e97bf1824ac98a63144a2a145ef8a889caf395caaa8c4aa8331924544519b964e2cc43248b24a0bf01a419d85e914c200543ce8c910c12234c2fc82b90c86236c00788dd28ce233c0d391d3008a42b49cd83d102221c5448f807b00a6101410b8be123360dfc3bd8f59070611fc4768f25119633565328a63195a310c6898cd491db2cc4a0c8c110bc517a646d80690676234c9ea802b05721e746488643001e23744768ac128aa3c1c2f486bb20be0c9aa2ac8db0c8601a419d82b911a64f5401588dd289723b431d4f439842013431b4f0785720cec7868e3325f2312c0d6919d00123c1a560d1d30c7618fc2f48565271101a646d800f0f3a237403483471846234c56086090c1e4f54651801500564e6cb6495f31e8647c4c2d8b95094a13827a1d3d50056) (ReplayFast.packedGroup 6 0x1604179920d067649ac45388a9004617448208477016633cc113c033080d03d6273841107a208cc3a784610286001c46988d711aa0aec1d8873900b63c04035804d06fe16444498829004a2dfc98c86430a6a14ec45187dd060a03d42038031044e52942f4c5f10c1e4b0207ac3b111aa234c0a184610466139c20883d10e72016c02680071e02224c0358b7f2632190c15d837f1052009429a853b0e9e228c3ee83050bae0cec6058e2b05e2061c0ec8c2317e617e407a8feb0bd103d62fc8b33167e2c64672859d01e917a64658a6514d2274450085e9168a4fb459f45e98db245fc2f485c2860b0aec3a78f590d7a3ddc9258a7b060a4e7c9a7856f08fe17744ec8cad184a27a45328a7f234a5012273c4610286001c46a82bb09ce1a1c65288928d0f118427389ad249623547bb82330e9e3d641d882bb0102004c0a188d311ae02b40278c4705e64c6419d88a71152190c343853b0a7e13bc6528a791bc2360ca7a8a6514d232b46a78a010bfa3fd496149ad87620aec040801309ce11840a1800711aa228c6528893015a014c0278c4705e6474498c88a711521cec343853b09de52e2449c2bb07620dfc449801f105108ce15d88a304661c34541423384660aec0a188a308c2001c46a83b10b021ce4780806b06fe20a44498715150520a601182370d0e4c6239cc4610286001c46a82bb07624834011801f0d0e445a2c0c4110286118446b88d505760ec40378d6f0c12021c201970f2636101c1bf803300a64ac2119c23314f5139e0a182bb076201bc6b782f302f622a471c85ce8467050c119800925522a0a119c8d508c2050c46988d70762445420883d1046511860a18009000e00aca2a8bbd25565ea4760900a8823050c00382bb076231440279423241908ce7ac8037069a08cc7bb8a7f24961042119c009000e0aec0378d6f05e648341a3833b1152008c12082331dbe173ca1b80970166190c20380330a2a1f9c8ec8a85150e4cbc53189e908c22a642d1862888c33b3c540441194fa47b45328a6314d232b44f48a010bba29e4174d23b0c8a4a240e286290c4e152c0528435126e2a1c4d6918f0925050e46982bb0762104498c814305d2139c17980751e02391c1bf87d711450c165418f591eee29fc53c83051596191423091ec860b2a0453e8a8727da1be49498841060a3eea273c2e9028600ac208931911a6235c15d83b1068e0cec27392cb0042007c67688a289cf0aec1d88241263605fc942837f286e4ffc0058147021a008472384070fd600cc28a42e985d2104498c882b10360ec415d81431e022f3c44942e98576104498c91d10e72228a0a1c41126320ec40a18c47105201c40cc91d111521d0c2ea414389ce104498c858102864c6446982e910623f562a085cc85d30ba45bf414391a6235c4c982bb076222a4452861505e2066400a81432636208410b826503dd160627384112632234c46b88d505760ec4942837f07a2043490882f30332490c41085370a8218e492f8fed0d1e3c3436188a50c2a101cbd085691e06228c0068fd51e0a1bdc0c394e70b0229946a78a8315024a569b3875ea4230aec1bf88a9145b17342e7854116b9139e208931911a6235c46a82bb0762008c00f8823046e20ac5098199250a0dfc9ff80130676229c45480b712e63fb420388a3253200cc48f8cf3171623ec5fb847f0d1e4d42208c8d311ae235415d83b10c8622f4a2a9211252a38e43418a130d02082c119820700260bc4516800d0676229c454940d0e9a228c0188227222a111c38b85952882139c54188fb12a61044ba2848908f14a5694a8143046600349c594530e22228a9c5c00d00ea0094179920d0a7e229c9c554558ce600aaa29c01f01ce4832a17d1af210a4c6aa06c2bb017a16442038d80a7ff0aec1d893fe9f9b15f47e65405962e2c942fd8d32939f273c6ad53ffa85e4a129fdc609093e1e8c6f893f79ea22e2a9dfcaff1a72231c57e8715208d273e4e78e20a67f2b4c4728acea65b200474252e796161fbc5874e8f9d1e2c6a95ec83b1b8d441e40d870f220d1e6e3cd870d0ef14ad611e829ca54b2dfc4615261a0ae35e273bc1911192071c532889b1ced3eee8fb86a31f7536ce2d186a31b6535b60b08d6ca4bb16746a592e8a4af0f7419782a504ad493600f820b1d6d47ce2e68631089545f61a38044a11f12249ec89eea0bf22b43db88e0a01f15a424d8554a01317bc2f986bb0d7225cc01a8cfb0b213f2e2e8853f1c193dee15c940c9bd74af46f58b3c8bdb17b408987609e9f0ae41a292f9186e06b47a14f3fa4ba231a79dc383239d0a86022833b05413cbe15c82bd19f6520c92b4f19962e2ccc59e93d5180d3b4e3d282b928c651d44674ec9893e3584620856104d938de9fd8f4c9a5f1c347d18cfda7ee1de2676c8a124ea49845ae837f0b221f5ca424ce396c612940d3879b0e1a0bfc92d90d9001a0b0c7248f3f19d928b629f82f71da6172c343484d855a29b48048a828f970d04771452d89f221343e542d388d6174c2ec874a8007310c612859d239e22cc2dd822f01a214b448388f1003a24a44d38a2d19fa000c03282d319c645f44f54003800600f48c3845e99fb30942ce85bb0a5a27a422c844f101e338c032803d007627ac3e1862c99c730942dd852d21064efc4714cd59c1a1744239868a994f)) (q (ReplayFast.packedGroup 6 0x22cc8e787cf0c513c6634a8ff516762c1c3008f18a4b329bc05988e0a3632c445898b0b08ae2c327f5c9c11f8e2a1a7e1cb3b1e322cd2174c02b0d0a02cc1748a6e9db72fcc00a42e994fe00ac34288d314fa2a1c01586430d0a496446988bd05d229e47f588c10b3a3b6c53a8f8714ee16c46ad92b10b7627ec4fc87b1089a27a460f87450e9a18a451d88a10e1e1c4c0bb809723620dea7c3c59d0bae183c5f98e31065a29c451d82a506c229945318d5712d627a409d86270c5210ec07b80411f86020a76dc9cd184a307c4fd8d5b14ee183c7188a3b118e5c849df8839188127065a98b0d139e2d22295cb111c422d32174c02b0d0a234c92c80b30c86492c7bb8a6f14f23d6453e8a7f14f60d3476d8a6514c629a44e88cad13d2280484195a91c5e17740e78627150e29d4364852b05d212dc7c389c102ba3ea276dd22523da0f449428a71150e0d0476d935ea5970dfc1bc810d080d49064209224938317ec9208a6514c629a44e88cad13d2280471790830d92073c313923d038a1b64052854913814b0e9748a7ca5632a0453b8a87139e29f2942c3dd14e927fe4ff86d8a4ff29f434a8a7ea4b300ac46b8684a49f1a549d452118cea006a8f8c6131d72173c84c9664824f0e6409351d1995a27449258fbf0bfa253cb54516996322c5c8bf9330a2cb4f0c63fcc7f2399445e15c833b24f600bc08881b325f1410693982b92b9e22ac93d804d2b6e395492c846b0e9122ae3868cdf28161d1a10cc8ab0c121e5c10c40e181c204a27f1c21330213e9e32491491d093e4e3818fe29e5f517c01787fa89cb126423184e49d9b1c5c25283778bde1ad42f642078046081c93a83768bdb17cc2f685ee9d734fd4a2d4c4d8e8e1d140bd8c4c99a701c433f85ce87771c3478e8dbb077528865ed8a8893a709040bf461f85121d821ddcf2f14410d0e53e828b9f7629ea0ccc7150f4a0a2c8b48f9306865a0c0cc43438e2a14dc9e98cd283330a2c8b48f9306861e9445685f911be1c5446b81990776150430f82bf001a112c8798eb88c3f207401193d522d21e9438a87ed241a233c02d861f162e2c8c56e8b19158e22cc34a91f08c3f4f5453e859d0b7a27344e88c1f14ae22cc5768b4715ae1a5478943bb851645a47c988df237a235c0cc83430776187c1788ecd048220da30fc05b27aa1e9445685f9237a1fb415c82bf0c3e0b9c00680751072007c41b8db908ca113400a81f104e63e9c2e189cd13a6274460f8dc314ae5e548208881160e15f45995041af2a4f0cae388809f4f17e45908b17164645fc58c933113fe22027c9c7a5237a1c5446b8199005636ec451800d052e144c8768543241e0eea145c71511ae06643f683b917f617641d3915b0a6e56743d2841d28ce0e9c1c18343115a17e446f93d50516183c00a8db502aa3e4c7fa8a7d20823e9c851c6951631410634a8b089feb2cfc34a8b349f4f29f422c859d0b76274c4e88bb914ae412c45a878d16b53e4e9ea8f2d14ca298c4e88c43116a37ac591428ba7aa3d6454488b514ae29446568c1f14e60a2c23f877510721792145cf1305153d168bf86d89e7b0fdc1bc41d98eea07643be4ecba906399e3ba964d04d9385e3bb82ff10d9288615e95c08f43045470b42978e2a00d433391648333235c0cc83bf0a82150cbd48db9068628840d0816b0e32054c14b882d0faa244214bc7a1052e07a26dac3430f4a54ea510c00d033236d21dfc3431e8a2feca03419986860af415f87a5001a066446b83bf08d6150441a894b05ce28821dfc8d70f4a066415f82bd114200341a18db9105a0a5c1df85370a8643cc2e982e71ccd0efe46b87a5033236e44168835057e0af4450800d0686009485680150932221c3ba419983320b9c15e807116fe01bc38a8343001a28841df8025052207c400a849921e6334e3e98774944315042318025002a334a1dfc715127a008c29b924f089643cc3b9801503d9066638a87a5127a0664a0783bb86864ff49dc9611106e216c92741998f4a0d0c9fe871510362dfc1df88211c720eec17c988703320afc00692190ba6118c21f8a210ef221940e992a3024603ac086842a989302ac31f4a439d1a07aa2edcaa715524dec2ed89689363312428886b90c72037443287151d96290cc368b7f136113d638a84f49d832cfc3c78a9a9d7f2d3c3c78aa49cb722b4a218f509b07598ca65863e99e7061c0e34ced8d2a3aa4066c25b0199176e60f8b851e26176c7ae4ce38012522a628c141036130468f68c1123ed26b629f889381d21a2a068c15b0002480416b80d11f2520a683287ea8f87496c67181a716c62fac0888327094a28f2343c6491132310c4f488b30f86189a273c7cb0bf21ec40d38b6324b61c3446782ff08fe20e416082c5058628f42739483087e11144438af303ca1a1c57a92250e731a8c75f46878d0e22f4ab588e08d0f18e487686e51e791606a0b984089cf1f2c2fc88a11bc62aac51e82c315b21ec415187470e8a05dc226843f08d611049f38b6315e2006c57e8afb15ea212c380859d1f4e396c34a941d11aa2bda12dc8c704b6232a208c57d0c9225621d8c6b701190c165619287282249fc64242338f5e291c238926b09de1bbc8894143abe22a0207acaf521462a62059c3b10576235446b88d30286001c00482330e9e139c20880f500de) (q (ReplayFast.packedGroup 6 0x1144a7388c914ca353c5438313033e00341628ca506822fcc0c38a850e16227e3c38a768627235c3d888d5111e0c4c53f488f91a60d045f9801503de517c130901f21b20032189ccf507aa00341898a7087ab114476d808711ae1ec4389816d07922e1c5f643138f62235c2288edb2b0233d475d937b010e234c00d88d5006e078400a9069150a0f540aa8bed03d61bdc1398a75111e514c55c8abd246a2ab41898dc31241223e7f88a731e460e1444f841287ab29d49e2937b111e25b453983d315060f54380945312d130ee469801b278a29d461d8a8683c3114476d808711a6006c46b87b111aa2fcc3078b870e1e206c1e4874503c2513423793d327fd2e1e469808700362fcc196860f26f62e1c542807b0be21a3c5418ff11f513b6e73983471db53aee0438a7899eb021c22888d71bca33d453c4de591aa29fa67ac087003602cc635ca6f14fa234c3228a8314ea2a1c34a8fc71f0e29da616c6951cf9167e58e8dcf163d1146043870d08a25ffc2cf800d26ee0684607459f88a202cc04387b111aa0ba438688d30016129478292391bf63b544ba870d22d6206c2348cf50b3e15124bad7a110da00c46f244518e1a235c3d8808711a611447d18ed516c62f8c91c801520d245ecbd085f71bae4a3c006445191a6021c3d8849f0e1a12945f6815502f23aec2538dcd002a3cbc1a0845114ea223e5388a6f111e29ca228ca73107251d21eac96f132e0e141ea8975185a25b44c18971150e31ac20a835914fa3fc4542827904fe04740fe86451f921a4c228547592da519660f8b7914e13aee24f80870e1a1ec42528bed26ee003425388d50ee6075446b8ee30bce3aec2fc88d311465ffc02b8a870cc229d453f8a79187729cc53b857d187629f2a30c2b9057e520c0e551579f5e2a3a681c48922ae340a851d0a3162d516e59b859d1639515e59a859d1635515654c859d152932c62f785f31962044c18685d0a42b48544ee525d8c8a49727f8cff114f9514e559859d155d50de5508a932a3a2a5a878d0f1123d507e002863f0c76159428b87171bad41ee83d8ab697f32d0c5998b0917f22c62042c0850019503637d8a84a8170d1c179538b83d60d2a98ccb2b0d462cda1abc35716694a265538acf149e2a3291cc60f0f46127c891856d0bd94786a4b8a6ea3b32ab44728aaea1bf0b0486f83229c47388c53c4cfda5f248e4605495195c60f5c8ec4903907a39020e5ccfd0ee9071615e931880230ccc1e9828113f225444ca9289038a15d42bd91e112062da4008818d039542fe2a490bea49b58dc92685670da11efe3df911c987730ec34a86450f7d3aee75d916aa5ab11fc9c5517b8e1a0d1c0bc92d503e208f48bd5407915a18344705405894a52a28bdc17922f54ffe9fb85eea7fb183c3d78d61093e42c42b08b8aa7cf1e4c8e153bf80161c4ca7153b98d2a3f1a9cfcfc714ed4e2e41c8fa2a6ff513426986d0909b3bfc42653678e2605f2035c06b00194d8641592d8a3971e4c8e5532fa65e297c7f3534180f63eea98dd37f093216542b08fa2a6330aec15f920b27cd3ede38788131f6d4ac63d8897f1dc61d2426f8014a4b31c3c3f4944d14822e9c17490d2a387472c52f8db6a2d71c543cb90690792206c0598ba70e8a230caf082e92209452652f88c69bef1ebc64646ed8f2e1bb25d1cdf70b22053c5d1500f8b9a384431e4ff980161c647d24fc38c2a319a7e0c70f0e8a1d1ca268a411e8b1b442b387e49def1c3c6548ca51fb60b2477b4f19a05e3f6a78ac8ad0f6a23821cac2ff0ef23e94ad183948edb002c00390a50eda1d1a768d149116535ae3d38341115a340630b88e090871e0442197c910f926ce464930714c6193c6218b3b13662cd2113c031044d33665598aab154e2ac455786a30c9e4e9a4e9c2bb06fd1e864648cbd30a917a66628a5087eb2194768417f857605fc5d983f482ff0aec01982110b220de41fe826f12e617a417b82f31952228c3d0817f13a61c6c3048023040a00ac28a49bf8fca1fac29b85148f4300cc15d8ca9114617cc0bf89d30e3635ac0118515040917a615d8591009e3c2466c43f585760fd417882f326360de41bf810d137e00d21fac3f505760cec965931b04260bdc451871b001a56dc027837b1a0200d408a85e90f4134060188406937f013c06c8f01017a182435c8e2b07490fd615d8e75074e0d1498d82f306f23cf41bf83f307ea00d402780d91e0225cc05e86090be626c4807427584ea32ca3fdc3fd23851cae25382892881193635c86bb0bce1fec78a803485a300c4019840484973f0489b41bd808a1ee415c946328ce069c72a811102ea10148f1826f04961dea09cc6f908a6116c6a7859d1cb221044f7896b118e04e453189e9144a073c31380470aa223ac4af89bf09fe1fbc7438be51a02087a0b4c1390f021be43268651037a242c8b5894d0e5605941688168837b1e040b1880503790b3e15582b5156a02cc57141698272059415282cf02d2065a6f5cf4516311f3e4fe89fb13a2310c9b09341239d115692c834917e611545fa8a6e88ab235c1a4840b00560d3422a8b11160e2c4c5568b0b2362167415d83a7265a46bc1798a570bf2016c4e8936088ab3c643008fc308aa356c7fc8b5b0a56274452b8e451166507c8e744558b3a18044fe89fb13a2310c4f48deb08aa) (ReplayFast.packedGroup 6 0x1e945608c228c23312c60593c7191114de22888d511ae052c46980b9003600ac54085370c7e43b431c805700a6228c37b861f0c2220c6543828714f11bb61a091ae8c231e8c60486110d8638cc9818e5a8c3f1bdc34788d30172006c015861f18122a1c540977514ca299c5088dc30ae629dc542878d1fd1187e9bd8a7b2eea29944b585638b3629e229bc8d711aa02e4015845102960024469801b0a6e62fc28b85650ac618ec02985f72e821e943bd81a711a602e400d802b14ea29ecba087a50ef6061c53f869b03be377a29bc5371c6a230a228c8d511ae052c05c801b00561c348818dbb1146015c31f863b283e402c01086ec878b2c848bf8ac71d4a39020a5c0b90036247c1e2802b2b3a02e400d88310f2e247c1e2802b08a2187c0058b5f05120bfc46a863d0296429406c80db05ee54ca5afc8d30172006c1e288310c3e002c48f8451002600843cb88d50b2a2d7c4518d61028a2fb25afc3c50c720f1446a88f9a1da1b0a30fc797123e003487686390c3e0a2425288f888a302e400d879708a243b431c828911f32354361483191a60f144188e471c26230a418c3c50172006c0158de71b7e0f1405c802b1bce3682308cf0d0c7111861a38b5e878b234c05c801b078a0b94283800d08c2230c01588d70c2238d21e2c3c511a602e400d8797150e199e6188a80878b118405c801b0f2e1e943d1877f11aa0f14be285071cad184692994fc88c3234c05c801b0fda14dc172877f0f461e943cb88311c8e090c46a88a70c220f1646980b9150229e453b84592ea2283c51a8a7f14da2a1c7f38a8485cb0b9474988f927450d762528f0485cb159c43698bf005e247c33340b991a619cc05c88d506ba3fb492f8fff114a1854b3184f105ca230c3f683c5188e20ac038806d2bda1a3c78697a117be539cbb08a63144a2a149da8a82878b19cc05c835d1ffe598c17288c30a6e234c1e290dd08c2399a1e2c8d306ba3fb430a80150172229433982e511863ffcb31853710620904454823d03e233743f684f111ae5ea49388f031a3e2ef4a0888fb0d5a34b454242e586ba3fb430a80150ce602e47ff96631152229492f911511aa235c46988bf078a1d3477397a92f8a0b9428388a3001a0534a7e81ed19fa3374541895111f61ab423c908f2e893b9e339966321ba399c71a8461a2c661a21e2c0e5047e0bbc1e2435da22a02e446a867311a65054a5a89e51c1a025c45288a90c2a3b9c23984611e4e45441ae4f278ce652d42308097282a230c3a182f906bb551453994e706b93b9e05c941513ca185433994b511a63d6c87686391dce19cc05c941513ca18547ad863911aa383487686c311ae0b4434794b523fa22a44528097089a234c14486f711421cdc94c832511860e0c71a94a702aa2a14bba8a63130a2a047938aeb1c9e2b52793ca6514221fbc39644618ce611ac239870d1f4a425c451814b059302bc00640b9950a327446a84610ce6234c80f860901723ffc2dc90dd1e1a458c36193c7059201cc91b8e67003e0df4a6d8216859319cc00382c89ccf01cc91b98b28173407c30a88a50c12235433988d3089a52d405880b9016e399c7ad86390d1e3c3436197a10ad24364bb08a6514223c9a86ccf411e0a0032793cf271501407e339846130793c9e3f792ff1c023c9a733c473188e50a25dec00d0e2e3ffc73384451b050b2605c82c9177a458c78686c3278e36427e4c37f0b22085a7e0c6c71f5e5b3cb078adb27722b826aac8411aa939de3a78aab151641e41ee8e769f3b0a9417d874f26de0f7473f81c707324c240c893070c9e2a6209ec79308b204f27c3c2a51e230cd40674edb866a2ddc1cc848314ad04f6400813c9d7742243944da982aa2fb261dc7b1187534a60b08a6c98ff361c63f8dc88837106c5804cf5adea2d52660cd2916b532be55d8aab157a3b3c55b4c6b8c9e46da5e5c99722492026404839b22f12ec653a8caf14dd2e1e7da8a6c8ed71fb4459470b959a2a6c5a19199168912fe53c8a09097e2d6c5ac915f168d12fe4b396ee87cb2af48ec8ab685c32cec34a8fb2829f2a14b5a8a8280ab06e4469870f103607843cb80550036053c45288d505c2206c3879297220e12fc3f142e18bde17cc0898f110d8215943f1414f80aa078438788d3016622943b58ca51bc617bc2f982bf24a901560f087971036234c3048ca500aa497c9ee8ef5016636a202ac7970e1e11ac2798055001a0b0c0a7808d0fd21f9401794a283c3206c0dc88d5079207841ea8609115a3294170814522962e944f28fc087ab1c3c40d8745079241a4af080b322090786387881b0e8a0f242358469088241a40599258837306e40f08313801600245f9860f092e0d042f785f302262f2a0f0c08714f2021c46b8451003606e4388801503c231ac6f241e18f6239cc1a38f7a83731c2c189845111ae1ec45c38bf303aa06e4200826b22b20b1c389814919824b2a0dcc31317e6075438587b103721c4c0a4814b07aa2ec43a341b986262fcc0ee87b111aa1c2c469860f27fe126c0438451003606e400681e1005e09941f286c11f392e1e385831308a21ec40438c3b22b22e1a61dc71329412e1e6f288d708a21c2c1898087003623540dc800d006600bc13284ab0d8257941f28c3b1d751c2e2288a8306820c4c0cf800d10d20f441628ca511a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d600d917d0f4a0b940b8802100ea0d4a1e5c057003645f43d28f0106a605c400d80571e020d4c00582b3123e49bc8be87a500a64d748798ecb0c310d4e929846100190ace1a3801b24de1e948be86e50c2e1bac00a939b001a18e40b8c50705c9015e1a3801b24de00ac02982bf00ae1b9437588df2895052e254826c80af006c02b8007057e05c4906804d28c6052c0aa834722fa00ac029835305662ba45718aeb15ca2bb4b6486fb107a4e4c6fc869b15b62fcc56f435380360d1c8be805315ae328c56a8ad3159a2b3c228883d17e62b2434d93928567006c02b8007057e05c4906804d28c6016c93785f900a645f4ab4834700560acc5f983cb13a22a1c2408a8914c6310cab48d3f11665bfcba686fb107a158c1a9448187ce2de48648ea530c634cc59643cb94ae2994b358b792a0e3a94982906a856717e402995690c32552c1598a5714ca22cc5bc96c1107a5d32159c0532a9655a40158a110ae60acc5318c4311664c142df96c0856728442b989d107ce4e94b358b790d1e3a942fb86590b8611fc22c88bb162105c6029801b22fa1e9447082bf029655a41a3802b07060bbc212841d28ce02e45f980152a9607bc45a818714ae2944508897d130611440b88ae915ba263457541719c9e4ebc04b8d92817355a405c95012a0e22d45288c1f02e21a6c835952b15c505c65648b2d15be5bfc41e88fe8297015c00d926f0bf21e94029917d105a55a41a3802b2a26395417a838328c6016c78080e50796009446f8db51f0a1074213801509aa138c5f984df01721a3ca838117116a00d452b850313a215142b78643107245ccb01869b15920f9c56f40b9acd6298c621863480af0d1c00d926f0f4a45f40158053004605d402b82bf2a262fec11d8e6911c1015e0ba801f004638b403a82e51296379c37588e080a702e40298bab00ae12041e0814b02ea0d1ca8982f9057e483a0a5c0b900a6015c24088d70cda234c00d802b02961e8c29b82b302e222942f885ef12e6450229bc33b057235fc31b88a30ed24fca0a5c0130172014c02b848111ae19b432188d3003600ac0a586111146247c29b970f19223c1c9f98f010c321dc42ad86408a6f015c02986770172234c00d84810056190c33688d70296184445192af29fa3ddca088a8725f60acc4a8847f24ca16542b0803328550ace97d85370565184645082a3057a494c15c81cb09320acc32d414b80ae120405c801b029622841e2c2bd28c1052e46980b911461bdc1e2814b00a6015c33688d700562f7a1e2c1710172015c24088d7003600ac19d82b92e1e35fc31b88691e020024168866082e3052c05c805300ae120446b866d11a6006c01586bb0d7200d40b8833b035e4fcc15c8d7f0c6d05c654283c5150d015e02986770cda19e45d588d30172006c01587970e1a20ac3a281710c22004c45180570512195c13693fd087e33ba02bc057087e62c41364057a746003402b86408caf3c3414497a104da1ddc21f8a3d0361120646b80530cda02e400d802b09021e9432b82a326f6233c1a081a70e2e247c72991d3111e0b449c48d2a8caf02e40158a730902235c029866d11a602e40158a81150e19dc00d865711ca20c45428a79139320f453b81cd14fd23965408a7914f6166c3268a63281a27aa418c01b0f4a0c4c891849f0c1e338435c8be68caf0f44a08959707ae0d04729883d147a2dec685448191ae014c33688d3017200acba0435b805654ca159d41106b6186c32b859b09020f141598b4c8caf2c145948b270cae2cb232dcfbf15e22c548bf8add16321a6c3df4657af122cba308c70d1a1111462288ad2878b337432b86111d1e0f1456e4657a822283460f90c88c235044917921d0ae633745af883d11ca2ef22dfcb031d1e2c6c3c683c48567504415986fb1ee61932240cfbf15fa2d0c5748b4b15a62c7c5878fd32cba2cb434d944708b22994531899b0f7e12044e88cad130a196c32b85bf0bbe429c7034537a40a11441568add15c62bac572978915b511465678ac715aa2b34bc48ac486b72ba45718aeb15b22a3c56d883d2192297c8e542b396ae2b54a8095370df6266a0a5c8d30172006c3d1912304d22722029c8d30172006c3a7802b0296002401b88d711aa114429b925300a65044418834724de17e430884b317e62a1c1ad8097009e0acc1c1940a86b702e401588d711aa234c00d814b08a214dc004925300a62a1c31f84f1178a2a02159c64d14c626146048a731c9e0d6c5eb8acf15a60acc7b68d2c9813302456e8ae3288e2b7a604ce4f14f22b34a238ac8978b50445e2464da1925972308c8d30172006c29b883124de0d1c3d288d70056052c46a84510012494c0298dbb0dee005430c864d0c7218ec2788097009e502c1c18a8711a618447478ea5251518463088287274922ee4da90c9117518465328a63142226149178e4f0c2120c605c88d30036052c46b88d508a214dc004925300a636ec37b8007005630c42fc88a511523084b318c0910622a02604c013282209a4604855a9863004c05c802b28221bdc469801b17be1e8c1348e611eee302623f92fb150e254653a895115022a14a238ecf152d2f7e5438a7328222d7c97d8cdd050e2be459f903f177b470c54e4b5f95de2c2c5878ecf1525187e56a8611a67e2b12029c00700560cec3088f4300a6) (ReplayFast.packedGroup 6 0x2f843bd420d8f1a28e20edc7a503b623820f4c7a5068207a20efc07500ae061c0d38a6f00a62a24ac28a7114ea184c3048053102225ec4be8c4314ca0e6445a8cb307ba1d043fb94d483b707bc0f68ff90526060a0dac3dd155502d6566869b159101d602b805324de46bc1a48075016a06d447080ff1aee19a4c1d41b590c6218413840b580ea20e402b87a5235e0d041a4926f00a602d454488e110c22f840da828d03b61de41598fa483b7076c347810f1afa077c3218ffa83bf22dc88d93932af5076e0d081db03bb0834320920b2915076e05b81de836b01d43d28053235e0d2405a88e1111606d40ee877309d906d63d2805700ea014c8d78349016a238444584e5111a2f849378779036a228c106800d29161334a2441b58f4a015c03a8053235e0d24470888b09ca2f841a08a89107249bc3478115021e3fec32181b51e8208220dad4110bd25bca05ac07500ae49bc07f8d770cd24374b3c863e80eb015c8d7834106920cb4029926f0f4a098c0da82e5006a09c43bb8775030e06840ed8499001a02d403a86690d66403a03ac00d00a62a244708311098e225c3f688350ff23ac495d93e300e90c4600685d100a2228a172c49d0ef6077427685890b162382138c2e5006906d613180570f4a46bc1a08349065a49bc0298033034a462ca2789111142247c1a98a8911c23c3414781b508020c4413884cd14850d4e07f8d770cd24374a5942638f4a015c146826300663762146d1af068249bc3d280ba84c7015c3d291af06820d24196805324de098c54488e1051a228438b891f05ca101c1888f5b08ee19c4955973a862317342e8864300b6437444496f326f6294460f8a812cba29bc3fb8c3c85cb247c38c88a100a646bc1a48341151249bc05a820d0d1e04548788d91282a4c842e6428d865a1ddc3ba81a103b60a3401884a90567568c671428d806a530414484d30946003471d97dd0fda489c9bd95bf0ba2190c02d96f3187a294483d85db1561098e07f8d770cd243747ad96770c79077e018820d123e375c5b240b9a47231ca02bc0b911ba02e400d81df051a015c891944f0d762f8202bc02b0036015c0ef821b282202e40298015056609cc131832d11b62a24c2d8a5d11fa29bc8d98a74858b307c64242b3802a0a3401580570036077c10d80b90f4a014c0f781eb065a055446d8a8930b6259c53a428d8056006c02b81df043650449bd80b900a60a32131c02b0036015c0ef821b28224dec05c87a500a6098c0f6828d830e236c544985b14ae25f453892fd14dd098e05c82930036015c0c181d30e322234488421b8f4a0d045f98d7f002a07a63fe8cf70472060a0efc05300ae02e401588db15022a24c2d8a51183e597437d87f714f229cc53f8a6f14f60a9c9ba40b98172014cab4802b15122a1c6378a7301e74e7453a40b983be006c3d2834901e6237c05c821b03d207c47c28015006a1aec89141e986920024003805700361e9401580530306008c00f936d0a2e01e46f38bf3002a49dc9cc8034817303cc1a481df000e015c00d87a50056014c05c81a7058a51e40f491af23fa060c9b68ac0843703cc1a481df000e015c00d87a500a61ae4253912308fa51ccaf2801503e2628c0c140f38692077c003805700361e940158053051a237c214842101e62284729937b01722fcc13180152a96114401a905b27021ae42fb95e5030e01ec31d86430812295c508897d06224ebc159965881e7077c02b801b0f4a00ac029821b017246bc5f980f305ca09b401a85eb016a045a172c05308a2552cab4801b0056129c26987752bca20e431e86430812580c9468a5707ce2844159d22f15d5098e35d820c84371e9416288ce817302e454482b321290836004803120fd077e0298a890056098c005801b05ca08341a980532ad2015c0ef88df28221e8453941df80ae014cab4882d00361e94131817105ca08340058353123e0f2c488802b1e0a12640d296770436103400a9077090207c413988df282240f45ba81df23b646ca240d07726f6055423088df207911865ba839903be3622206c02b00a60d240ea81db078e5044122956b0c7a025c53987a12bce41da1e5c01b04c60b94005820d06a600ac02b891f00a655a43d2883907963b540d28ebd093200540f78349190a298c6218a751512559c5ba92ce8797006c3d28171123e00acb3b886d00622db43ab8d851dd618f21a9c01b123e1e94015840d18ee00c4017886c85cb002c48f87a529060d7476a8779034e25d2106c05304c6006c48f956900ae1e940158f7705ca11fc24c86192a96083437682b3a6f60acc05c42e5aad21de478281a710724dec05c8f75056643e45918aed14162afa159d5691a7e1beca368a73071e2ad49ba8ab084c7006c48f80532ad2015c3d2802b001a486c0d08be30eee21b41318c13005e0acc172849f011e392405c8353069238a21a9d6f115110b96029801b0f4a486c0d0877710da098c41c805700560054aa5944903de07ac467832d0692055453c84bf150e2a044e4974c8567006c00681a1123e1e94159860d181e31a400a808d068207ba159c01b0f4a247c00681a10eee20e4015808f11be3924a0888c914c6310c5448075b0aa29ca02bc01b0f4a45f4937834700ae247c1598075051203cc136861909aa12649cd800c80eb015c03a83cb0c81)) (q (ReplayFast.packedGroup 6 0x4b3453a424996aa0a0c6a98cf4815f1e2454c40ab903e1334028806d015e02ac02140af80da0144266881f0e1e02bc3cb80ab1b7609241a2908524e6003428086188493206c409805111c102ae38784e5015502be38780af0a26570c25297a5030747a41b640af8e1e02ae45186bf24a101b638785450156207c26684e5224e505c028915b0f2e444c451856326a60b2c057806d2d9a173ca5f84c70d8502ae2668a7300a23ebc3f6881b099a0144409854514fe1c3c40f87970ac6186c8ad80c1237a00d40558183078e186435d863b0c862a244598a5b140229444c18a591b86295c4e88a6f14e62a1c53b824914f10f1e409881b00a215140c1870f103e13343cb85630fda29fc8de80350a02162430783c71511060e0c191ae878f165c32c96ff0d360f1a2cbd1431166294460f8f2c8b13069ca1a8d6a8ac71444432882905fd131e8ad80ab189218ec3e98f1b1f450fa649e84c684931964300857d1ab6420c37086a10d3e158c42483e911020924bbf456396d243ac49a83d7014e56d22a2c813150e206c4098051099a207c8ad87ed0036505c27285630bf2173c5ff806d0d1e0034aa196bf14c6310c5398a890a8a5b522b1c81b10260144266881f22b61fb4387941709ca158c2c497a5221516262c48ae716aa2ae4688950303922f6c1e896c707ce0d245688d2122411626889858910822d1ca8385be8ac7207c26684e5282e206c409805122b600cc88984ab0ac63c342cb8b472a0e2d548a285bf96622c4cb1993d92b95165e40f84cd09ca456ca0b863b015e0034aa180970fda165c5738ab915a20f9caf34597903e1334272915b282e444c02887ed0b1315142c0cadb15c614a456f45638c1252fc47b90fb2ce5151642091130a8a298c5338c431b864c8c82492ad155915164638b790d1e18ec88580af016a550c006453795ba2c84b2c8ac7163a0ab466d450382da5a32272c51308d616021e3cadd155e59641c78bda80a3207cab584cd22b6206c38784e5015e18ec6dd88a300a2237c37483c701d5139640f956b0e1e139400692c50a2659dc8f8801b0f2e389c1b644e58a06139415e8ca48a07207cab5881d0e1e2d7407f801b0f2e4d4c45144e5903e55ac31f863b29f24f443e9868f0d5e00d4aa185030036139407f4503801606ac8ea44e580b6133440d87ed11be139455f8aab270e2aa2272ce1b2b0a30f454444cd8056456c058881f282e18fc2898e98898f00d44328cd6897f175c363950089532284193814d24f511467ad84508903192492744519dde489c3f14429854a1be419887851ad910369aa923e88031a6c4e68c2513a2307c62a89fb1c8a390c12d8d7887970a940b09062876f321c16b435383c2014a0d4c1a90e5658b425285ec8623002c2528d2e85df1e8c24f8c730ef220e467942bf877210aa15bc11519a109a613480b880e7021c0db406f9342269c4ad891311c6007410f86970b5643da026c01b115a413c2e8805309c21ea44708a471dc601bc039804d27ba5092026cc4f009a0ada039c01b209e173432187a90efe014c0398b4516822d1c5a19731283501ce3d4801b209e17342e88ef500e62d5c5a88b0f0a524f7459640738f52539c321805300e61ea43bf8b550d962d4a039c7a929ce1dfc02982bf143a299cbb088c90d1e0f4401497dd00e50afea73801b00a657ac692847f057e3ecc3f88e3c857f1a3c34d9441198d01be00d88ad209e1734a0b85d100a60afc3d488e11dc61dfc03783b702f6539cc4a82f11a3e27dc3a582bd00521ab43f6800d0d1e47ccb35847f14ca299c6a78dc32bae21f4bcc8d251f9d0b960c587ba857f006c270825311b61eea159d4170b9a173ca5a846d16b90a3630a8f1484e341bc5a0425391b6062a106c0751995076630491ac82e339f40b88d2483a755a4a7294e723620ef451c8b528317014c03a92c6824f062c0938bda836f18244568183869223820b8c68f08fe510203ac05700a61e9403a86090c2a184c00a818322fa0d1c9cd9569105a238493b81db03a607c40aa8175282e05c41c183a705de174c22681b716b22d3c5ad8b4716262b5c576883d0afa1e3472041b7836e076445a8a51183e2e74b35878d2a010766a6a8acf15ca0f9c5ed41b7856606dc5a68b3f207e0a320dbd0a90e5d05c60b882bf1bd905c60ef8175282e00340b881b70ba610fc31c97a103b106dea0b80710b9200945b68597036d074e1488425282e077c70b81d305e235bc17c925302e2360a0efc8a11bda247a0edccf70842519a0c1c7a500ae01d43048615002a076c1a481df0342237420581bb041a07c40aa8183043a182402995690c2618541388253150e3b6454042538c26185430482b304a62a1a159cb0b161e55445ce42538c12184c542883d04a62cfc146ca391651094e41e92b9141a2ee45078c1f1446296451a88c92356559c45996d30fe6094c06a8b9684e355a45ac8b4f21f22d6ca838b130f1a326a106c05700ea182430a81db00a62374ab4861304e608345ac8b4f16b6541c1388b12841b014cab486130c2a18241468abd20ee2adc5568ab1041a2ad2146c0532ad2184c30a85af051a41ac5a28b4316122cfc3c687992e050a3602995690c2a2a1470c8a8114ee2a1c34d82718f1a3a1a0efcff92701076e02b80750c2a0054309860900a6077c45481da84c7) (ReplayFast.packedGroup 6 0x5c8ca1680d721be10aa0fac0ab0916204c3f681f5157a2acc55c907915162abc9e18a5914a2370c60f8dc7118e2aac34a938e83eb033c40981f504ee2a0c54380ab1036204c3f6870f03920b146a4884104fa477c53642c58b3a37ec570427d90823e643d78ee50a4e3ddc7ac93d525a2231a13bc0cf03ea122c40e88130fda2c8458e960f152a21043c491df15e20cfcb918c4f1dca47f20fac0ab10261fb46f081f516422c7458b8a95160621048ef841115e2237c58c41f59026378406780ab0fda1c3c53e864f278629645288dc3183e2a0c0e48a8703ea37ec54741f590820bec8ef887f04ee2a0c080c6030392580c46381011321048e53b8a7f24fe3fda067c1f50c6a1fb440980ab0916206c067812303ea09f446f82cb0c1e3b9420f842283eb033c46f81f485372acc83c8ce7155d07d6091881b0916204c0fa827d957e2d5456b8aa5228a18420fac81b1026378409180ab09161fb47d781f504fa232c5328a6314ce25f46218dc305362ad45a08acd15360a947d8429b9d0a2cec59b9013160d09f6055915b1eb2182477a873d1dee4d320fad3d50b2e580c459907914ae29444be8c1f1196214c1528331176e0c7a091c0cf103602ac245881f22b6207440987ed0e1e0f4413e82c50536121c34293d5278a0e7ca168e7b03ea3f6c48a95e1001210fc03b8123085603ac45489730be632947ac8a8906ea1fac41c93a8824716649ea87ed0232035c091957f04221f5401a856f0d1e12d44598b5b16aa2c8c5898fc7168d12d652d8a010db629fa243c8df019d0a6e162827d07a2033c24580ab103e456c40e881b10261c3c39e848711be50b43f693d503ea55bc06b812306f655fc5d282110fb200d49bc84a1150e3d64544935f275107d69ea829b204a0974019802f06f21fac3608cfb09e207d49258a871eb22a2476893a910822cda243c8df073f4f547d7892f1f822b8a162c48b019e0f443d7839f04fa02ac40d88130fda1c3c24386170c1e0b121cfc81d0e1e50b41cf448787a2033c2458422858b3ddc16244238f5e204c3878a4508465cb41cfce7b06db32945c88ba4858b0db4544427d8c6a033c40d80ab0916456c06088130fda378446f827d2e5e28bc52c8a511b86307cb5f8853020223142a283e72f2a294c8168ae284fb204c40e915b019e237c1e8840b091602ac060881b0fda1c3ca168e7b1bc209f45ad8b55167a451458982c5168d09f66f0827d157a2acc83c8aad156a0b1634a91491a3909f66f0827d15362a8c1628a9284fb378454384b516662d045668b0910820fb41f784c70ca609f45cc8b690c063544243427d84fa0e7c8bc44c787da22cc4ac93a914b215e443b8dc314a62e6225ac2c5161a2c1c4208480858b0b143218649166e14a459297ff0c12426400642c58afa22cc4ac8a5114b621044248847118a307c5008ad10dba3aa487540cf90361fb440980ab09160b146f080cf096a0b8c76b941128120f44ba487951082131c5488ac315de06442408af70cc22bcc91284891b1919868ad867f103e453c73d91f0896b39fc25a904715f62aac5488ac30c230a941988d8a896b12d45a98abd15462b545d88191081912d625a8aa7151a2b4442091de896b488c1e38e7715710f1e5ba8def0732294403d8bdb183e1a3c4648bf7078d033e6f08a87096a39fc30880cf15962a9c5468ac726de31aa067c6112446198483c8841054a2a7c26680ce8cc318449119603099a3e7473b4611a08e2bd4a0e9602896b3b5c30882e32e921e5442084c715e22a445618aef283a4f0c0c8895914ae12d4c64461185c63b5cba488410f2a131c5788a911586195ca0e93c30f120fb4152819106624ea49b9895914ae1c14381887713a225f447385c100724c4a263c84107ba35a454642c59026206c24586110fda02ac16286df09161c3c3d78fdb2e221d22162d6cf04925bc4a08960f116a131ca5e8a5110820b1232dcad1153e2bec8ba8ae68caf2bd42ce8af08c6f34746a08aee8c6b1ebc7e146118696291a2f5d28f012117a633f91f08bb73bfc53a45bf850238da0a9c17302a516263518ac907ba2bca29bc8a90de914065528a9527862a62272cb5515a22bec58e94bd26324e9a245c70f2d06206c055915b103a204c3f684e500e21404245834517f60ae417c87430ba63bd4321867f0c123d645448cbf2d7d1406272915b1036204c470861319a5139640d80ab10261fb438785370572162447085bf0a02149c27282488b7f0d1c0bc92b08b13162440d8a888b1314dc15c881b0156204c3f685888b2f2a7c54d8aa3152a2a4c2a28fc68b13237c9ea88b314a2307c93f96be8ac71a5459b454595361a5454c4537903602ac40e88130fda1c3c6d585011be622b42fc853717f6237c179805b1bc62a249ea88b314a2307c52b8d4f13a20db4b5f8ee52146214c6f085bd239a2264a2a945b167621046ae45379b56140445685f9280e2384293853716b62cc45aa8b3d1b662c4a29bcdab0a0223842938de309cb3784a088a79098e193c27294bc8a030cb41a2833b2822092426384cd0a02193c59d8a990f121392280d3090a6d139659d8a9915c22bd442093ac899b52f458e44c79166580c52b8a5d208e25f447e8b8910822b9c5689325153d0f1e420931886db4f547ac924b05965afc96896588597557c9ea8cbe8507))) (q (q (ReplayFast.packedGroup 6 0x324446a820f1846237c16695691486539442285578aae282c5314ac7841e29cca088249055a106c61c8c4312ad1b7e92f8c9522b909ee30683a51d9a494c36f827b22b91b7e3068ecd24a619ec23b827b0ba10e963068015114e2b1ca4485d10b9a4fd41d289c90dbe21b43dd46df85725a04c1981a3033e57121d2c60d11aa0e9401886df280a4b1a563d13f087e19ec29c9253158e1ad436f88a2958f183466988df17ee4cf48bb4a17a9ce2b941e382cb099a0a0450b864f2a6a2b1c9848b1f07ba374c3f8861d11d1285e5658b392da6285c7eb4ae595ca2b0c5468ad115a6587495392bc95cb2b94ba483dd2ebe5cc4b4e4ae5a9ce26e4b018a650fe225f46a78afd16a23a545504ae3854a0f7470e8b7495c303941be4237846e0df256fcaab15722a9c9118e768a5b1fc4296466f942219bc4b5426f84de587a2dfca970b7e2cba56ec80125992b6e327895695b32cb43278da289b313645374ac1a39e2ce2554c1c9155515062a08d94951f1c546fd4a5f9a82294e52f922494872adc46d8c23192223ea517c6490b463e9c3e39372877b53945a494ff16160ef459f4a0b941e310c39388b3089a31c24fbc07b1829000e327800293c71ad49de49c98d6e4a824c6c53f253125d695988b692cf182419d93dc92a302546bb40bb8f6e076405d494fa0b229424a5c0b716f924f669895ab06421c5c3be492f91b63bf248fc609287a0222022c33b008924566a98ccc8d571aac96e48ff85725eaa1dec3bd16511fde54287f71501042e47f810b000d23feb65810b017923e656393c31595181630284a70bdd23de35383e1119523961cc91ce84373b4c10d47c386821f0a462c0ab110a4d143a348bb8f4a233c41482c3057200540f4488f8c1e127c46f93ff00260d248d7488b8c02301a442c715224d0bb630982ed02f61d0c9fa85d490f31d1c626817b02e617a243bc33b05720c8c6058111279921a619d82b9035a21a2436c2b91afe228c38b95ac90d30c8c60588638222023a430c8db0dd507860f0839490bf1fc49974843a24e4b14289828911f120d63c6857d2456278c442884912264bc2418c79720d120ae3d180b8905301dc9d8481f8d52314a409c49f0d5e17ba408c7af19051ff6ad584f28b2b11c4aec859519061d3401193668e5f210439747fb9cfa29946568d4f0bc6330c63147f39ef662dc93987a18e2256b23bdc4f30ba11dc61a0905e8113182446991ad11ba561404447418d2a19142ce8781248229944e881390b751cf6a2686d68e5f0cd415283dd1b1516d60ad85b510f1057e3c6880502be412a375c60f18c2004c6b087a3093e4ffc37393968dd306b404246e590920f7c4644003984a000c8e645b5913222742da46e18e2e1c64adb46df8ece4b02365d15b189915068a3977e87c7150441941fb855a23ac473891707c607ea35fc11328dd1ace3f8883d08211566811855888ab1b1c22a46ad85f63b82206c32f081911861668460837b50fc0de46978b5e253a348c457256d1a1637c8842852f002c14b46798f0e2e0233bc85f216516de37c85b68cdb28f45c74661866a46da308c6f92529165e17d94028b03002c674452d8f125502272d2532339131e0058c3a833345f40cc44b58e0214b2183c2a7060d082674e820882c71e040b1448b8bf64c020a9c2bd02a5081e1638206854345f415040ad85821fea03bcb7b14790036056800c809f013c0064037806e0032004c00900ed02f600480bc812300240484007800e02f2046c0070119023e003808e890f3b4c19f87c30435108e53c8a7d239e2a221e3ca990c9e2a521d8d6ef05960e24570864f15b90b2ea0e8af485372a1c53a8a6d1f6a29ca0faca5f1a39012e055881b10261fb424580cf04ee012c14d8a8903ea185c46f87cb150e3364272884114ea2dd45288c1f11920f7453841f583ea1f2c2fc8a7b150e29dc5418db314f907d646f81f514f50a6e9ea8a89150e22cc5288a8314fa29ec60f92408097206c544881b015609dc02580cf10261fb49ea88b314b6280447083491dca4f1409191688097206c544848b019e18343e587b105360c4c74c937b1036204c46f9407065a1fb4a0896f1116a310c025429b819e1ec430682771036204c46f87cb0156122c40e87ed0e1e0b2c3a4815515120a6c65287cb0546118453a429b9dae0a6a165c60d08ea002421f9397076217ca13bc0cf0f62122c8ad881301ae09dc30493dd0f9613cc039867f22ba325418686b7288109de067848b0156206c40987ed0596237c30987cb04ed0e7ea0c918e863f2cec59b8b070a522c92165ca7f1026206c0558a87019e035c3f68a8914f629dc53e86490d2245ba13ec787214109de54481f515622b245978af307ba0f1a0fad43b1ba25c8206bc7b11f85033e0fa863501ae204c40d80cf0fda1c3c6f08dfb04ee2d548a296f514be414213bc70f1026456c05580cf03ea09dc6fd80d70916207c3f682cb0bd20c7c13e42cbabba0b2c3518ab303922b8213ec0070c2619fc8ae827d2882521c06f855d0a6d0c7e067870f102637ec06b848b0fda1a3c165d6f1177e0b1646396e92bbd09de06b88131036238206bc813103a456c06781f50916207c19f88df0c6a035c13b827d8c123bd439e88ac84ef3ebc49785812d9d07d6067881b0916204c38781f51bf6556a06bc33f07e6) (ReplayFast.packedGroup 6 0x2a1c54182c10e021e243ae847f27ee17d4a8284ed17160c5c2b88585174e0de452087470fda42449ac4be394ca2a0c4638695167229946168a7c89d31ebc00880fd109a415446a84e9175f3d9c53f484d8e1e0f2440d8a410e8a3d143f446c99c5e17ec22686d926d6410a0aeca691402299465689d11c5e17ec91e86c9210605747bf44e99eb2492c0098a7f118e2ebc7bb88c714ca29a46568a0114f61b642ee857108fe13a422685bb14f119360088a7311aa3eba07ec01111aa0d6a008c7af016600448018052802302cc3d78bdf20aa004437b88a10e1a1c4c46b88d501fa324419d927b0bf2183c2a2c07b068503f682a8a73002632145418a6512fa353cc5d98b92d3a03f430793ff08fe1d743c48545151a51544cd40fd9eb2213453840118f5e00443a48465295100463d793611bee0304010801302aa05cca5488d52636235c00882b919220cec88b927b0c1e4f32008c8d50f5e02cc5ef8013096603f482a8a730bb6004207ec60f092e4ffa008d411150e3ddc3268a7f14ce29ac60f8dc311fa29e453a80110c8a03f41408a98802329ec5368a71002229f25efc70f0792206ca2687450da211bc23280332432159a5ebc2c10ba213bc86e858b111202b4a3e4bc59c720ecc160820b1e1237ec1bf871d009e17425e0c2b9192e494a5dfc11319f52ef62358e9887ab1e5c1ea4bbb8e2a58b240ec81d22b62fec5d5c06b2af909be30494410be6044c1374429885228625cec10d000d159e3f287e90ace14525cbc7a3258d2e461eb8db7039229ac54588fd1fb12e3e1cc864f0d461792529ca5311052e06a3f837896f700cc01786c496cb354c5db40af8036285c0578b36837f0f740df960a8e171c2c5a0406f80de3dc25afc3471dc52d7652388e1068a0d245acc0130b291ba619f926520521264a388a3d2d220c8c19286e900692d1e82196f913b12cce30a949896472c145988b151bfe2ca2589c5a314f52c1e30c86ec96031fc47424aed8e1a42ba575c47f20110f961f28a84931b1824706898d0ba12ba66398c171be21b84371915c95bf310c8e7452b8c8a14aa566cb11160e2c3c5498b0b160a4b9c5628aad0797168c1e54a4996662a6c5a18b3f159a2ad42d187ef07971bec1e548ff96222d4c59d88ff165d24f657a8649160123fe2d18d028e671e8439985d090db21b4b8747c3910a43ec7ad84772c921ff40118f0f1e1a5cf210cc2c11e120862188d14516a908666fd90fb2bf65664056863f22c600d49e38de8824b18349cb85f30d6e61da070c7970621022e261801b0e1a20ac3e180e1011629646e1812504310a563cb8f9e84332a1c5428a771fce29b2045c609005629cc3068043115e183c45b88b307061fb414a96ef2bfa55a404593df04321c3460e8744852b1824015860d00861c5414a46b38fe23f9a1dcca7d01c2130c304860d0c1e17e453b83b924fe388c5438a7914da356c540879313fa27ec35989d118862a148e688b70e1e016c1c193df1bf65cb22f3c05b15bd0ee653c859d0b7630944fd8122857f15f499842958c1a182402185e7052a22149b688c524f103863068a7e81170cfc0708031011623fa070c2b9067e010c07082bf28e25a4401a42bf85720cfc01580330d72129c2fb8e5528a20afc49e85670c7a3c049b483b927bd0afe19f802b1e9e0afc3cb90532bb5179e304860d00860a542f388672f4a4b1444242958c1218340218295110a129452445e78e2a1ddc1ae8775035a179c83396870c75130e304860d098629fa573c7151146494c1e28513094a0a549bc4adf87064f7a565c85b0fc9086e3e1821a90870d046bf81a711c249dc0ed81e90e1a210c70b4ac7958e164431d8bbb0c7d2b1e05b8bc0948720f494147c999ba074a39fd0dd11110be63c3873e85eb0b4c0bd87c90ba20bcc235925285a70bd416982f8807f019c000803e932749046a88e588b2b11c43d7861509de13ac2ae8594925f0ab46c542d391420b4c92943c19c720f0449747a18e261e82497c6831c72311c0bd892f05ee2284929846b0e9524be71c817b0d06311c2e5874b206e1e82422c6492a4519f655c8a8b157a1e2456f45ed950a14b453644c185025b4c54243a582ee07aa0bac60d02ea0e94371867b0cfe2fdca20813f227a17421d2c17511aa237c00a860d24be457402d90dd074a10fc23b8021004619f43e0932b2b6e2fdc27993ef0d1e416c26087a50dda46f40d295852ad207ac8f1899306fa29cc9bd977514ca298c4b88c4330aa2afc7ef8b008983497c1d2843f22ba05d423b8021265656dc27993ef20b6452c9138f5b14de237c5d88bf727de497c21f915d00b617b41a584c10ece58b4b9645ed91be2354833832b07a20ff45f58267198229cc3f3892f24410e960ba915d24be235446f860d272e17cc36f86b50d6e00840728035061a4a641d285ed258d132e22b8edb153d0e961d287a5258d0e9686e805b17621eec87191e91072219c609837d099655a41d28a728dbf4c349959672874b4884537427b8ece5012137c30d30ee11dc2e841758c1a334c00a827b272e17cc35a86b70dc6522401a915d061a0cec15c8c9102ea1eec0d796910dc209bc3be41758346517413081e702ea05ac01284672b5509ee46a860d11be0e9464888ad18460cb466e827b0dbe190c33d8ac7108a49d40bf48458c1a)) (q (ReplayFast.packedGroup 6 0x228c84b88c31e1a0a8c51e81452322007c3f2817d10723cbc0c395852822071c5384249ab3218fcc188ac680b303f402c88e0828f4154ab48d3f27263dd204cd517197a3c5a02cca8701321e8c5e080591766415202cc09900d61bac07e87a304922a2402c818f028e29d20c7c8c7078e23220a3ca6314ce310c6e18a811002394428040599512176c0158a73282232145318a6b188623f453a8add0712016204cc6c701fa01ac259801b0836595c0a38a870622231c5328a6314ce353c62189e91b86116c5528b4f167a2d5475f9161050235040c78883100620142a5857f138a271c4898b990ca202640e7445ba5b6467c1a88b3516922a74aba94570c9e1e244048883217e189a188d657107a0c44420945b297a2a7c59b8b4910020d447688a51133a08a61148628828f051c543418f831e215c1ef8a1a838b202c94e97b8828f1a3c035965701fa106c00d86170d8e12cc1d88e6d028e1194a5e8a9f166e2d243c786a70d4a20041a88a5714b229444e88dc3133a3504701884912262da44e2857f08b61474316945b03891196035965701fa106c00d884108ae2cd454e864f0f12119410783dd066606444648d5514ca226c6a797b088cb106cb7b8a7300360cec6fe931525f20f444d99603070605fcab441478c2e01ac07e8b552e720cec6fe846514e64ca40a3968288cb2d3c9b8847f0bdd0ec61c6835726321a8c22b8b3c81fb237c07e435188ae2004a5e88b2845320044598a51183e295c4e888c71196096c42380f916d226f40e2851f08a613fa0e2cc570b8200ec83940fd91ae03f2080d1551fea0db434a822908ae2cda07ec06b172e01ac46b92c7068a357c08080fc82f71794544410197822eca07ed05500d6235c1a280fd1782004c7bb8101005629cc0e2868f2a0e05ec5318b79016a21a47a795bb1e8651c420e8f011816127417892f30ab64db431e41c59eee41544638a63151205ee5128c432ad241541a28d3f205622cc1c198632dfe5b04abe8be525ee016c1a88ec10f1e13f454a417387a23d3a080c06b2ad241547ac93d527522a2207ec01b1eb255a4b2b9155071a4f542fd8e3d169e2d6c59e874116a901ae00880af01fa04041a28ee502e601ac46f8f5927aa0714544406b815e04041a28ee502e6492c3d79273002203f482a870d11be421403593d51eee3d6469788c708fe13245328a63096232b462185dd11662cc20b9c7af020202bc1a292731dca004407e9055003600ac38688df210a29cc0358d2f08fe13242588a8902e629fc2458a7882e72b24b5383e72c0501ae3d78bc1068a22ac0bd806b0d321ba429e8832820302bc08080111512004405788df27aa03f482a817324fe231a1b6cb3b0d2a2d120e2d76102e7298c6218566820300acb9340fd815e03f438787af068a49cc08080cf0e8e1d140bd846f08ca07145fd8bab004904063d7834524e62f0484281011a5e1264264881d0d3104063d78bc1068a22ac0bd88df210a01ac34c86e9099e57644328fa280d71ebc1a2927308de11945fd802500d64f7a07ec0af0e1e1ebc89a8a7329b60db2057c7af015e05cc080870f0172006c3d780cf01f904060088173015e3b941a5801320aa14dc00d83b115120bec54385270b5a040457885ed163916b657a85ed166d149e57e85ed16a1040632787f11b46295c5288d4f183e149c5488afb0f12213c08045278bda2a0a1d8cabf15562a2c55e8aaf15664f2455d8ab92786397495e4173815e2ec4008817320aa149c0158a8907622af45578ab115664f2455d8c2b197a4f0a1d8ca7b07622c8459d8b8f15fd0ec653a83990b5a2c7c58b83b1185516b62d68a51183e489453e45ad8732582c5604527a0aa29ccaad8a87155258345c8417382e61ebc38785270036162601588c48a4f02bc008852714e6556c554960f2bba0724559864f0d464e12293c70f1bf605ca1d8ca631886108a0b9c0af00220d2c29388e081fb1c3c3a380fd0e8902be00887af0492176c0b99055015e00ac53994111c9a298c5358c4311fa2a1c53a8a8907123a6c2098281154102be0b987af0022092400983b10a6e16b42c4858d015e2cea2d6c58d16422a5458e8789142d16262c6864f15ca2a1a29bc7af0e1a3b221d8c011151200443d78249150e05cc47086c720aa12cc1d88305078e23245318a671886370c29b8a99164a2ce435487f115ea0a0481988808a6f1a8c56c43c78b121e521d8c17300221ebc124977514c6310c53a85670b5a0f1c3218a6b11fa299c6e1801311c2185c82a85db05021fc474d8dc711f222041c183b1099a0f742b885270e1a105c2768119093a14dc36282b7021e00bc1be92691c2d16b659c864f163d159ea868a8682e71ebc008824902e62f0465243059d5a2c52124cd01192105ce38780cf0f5e1d1c3a2817b02e6159c237802508ca089c1249275001a3602124c5db00221c3c06787af0e8e1d140bd81730ace006c0098a73060a0924a0884e90fca20e42b585612dee13b430b8d868acf006c3688e78860b29cc00d81f320ca4f8497c85db049250442748389060a2e245908b3b15be25ea274ca9115862bec823892e860b0e241828a9f078e2104b7b4305850229342d6830481fb290423784650acd004600880fd0c9a235c2748a6d0f5e235442690550c1e3b9400993fd14fe0d2c5f18d4f150a) (q (ReplayFast.packedGroup 6 0xb26a0b8526856f0adc32a8653121d0ade45b88b3073a202c487416d8e8a1d1c239816d02ee17a4012422d941a294439488b502aa0e0ca89422382da05dc8f842158f621fca100c68f2b6616e20fec2a111c1070e2898ba483831114443843f1b3503d6305881281a7089463c40d18e1e1b5a064cb1b0c9e2cd204dc6f91651017614482b680930d2477140278192009a01fc2cd09b229b2013ca7f007e01744c28c43071e22bc1538eaf264622dc3f6852f0c86009c390804902aa08b470f8fb7121e25140e081bb11ba059c49e813318b252d2024c03f004e310c1c788b70c86026c02e896f054e382416e805b00921ea41968c3f148e0b342e985cf08d617e446e8bb12b0a2bcc5778a3d09ce1a6c57d80a789121fea024c03f004e026c1c7896f054e0b743908c43116e4c8c2978eaf183621c42d78985248e430c11183eb1f5a0d7a013c03f00ba009c46e8af8804f310c1c78c1b007e017401388dd15e9009e62193230fee0e3c45b86430fda00fc04d896f054e0d346e2802705ba016c2e98e0d0b9e025430a84771eb619dcb2480210046149c9f590ed0ada4b7c10a8bd0804f310c99187ed071e22dc3218dc5147e1ef42978eaf183601744c282a702b61c9448788f112c624e4b5980970c761a3c02480d321f600dc053802707d60804bbf404987ce266cbbf804901a1034e46e8ac2807f310c01f9685150d03460e18027014d00fe621838f115e22dc32193230a5e1fb404d85af12de0a9c01f80d116822cfc5a28b5d1d363f840e08b0916861ec438781b70e8e2c9c0aa82dd00b6034c2e789f10bf236ca068c03f18860e3c45788b70c864c8c3f6809b12de0a9c1a68c1b01a22d740e087b1036e0c7c34985d308e611ac07a870f05921d1c7878f0d271903d604d8c43115e2d7407a93232c3a41545bc8fab14cd03d6543838f1886306c45b864326461fb404d896f1d3603d459b8b511b8a44a207ac8af16ba0e3c153834d03821ec40db831f0d26174c2359129161e14a459640d198860e3c45788b70cbe0d3460d864326461fb404d8985166a2d245a6956722563a6c7f090871b8a0704499895b01a250fc3e191b124be14a41c640d1871e0d3456796971c9e0f9c53290b72efe25f49d78193032a080201fca7f15022a1c04d838f12de1c3462193230fda1e5c3a38155054e0b7445b865f0a5e16bc4c28e9b1fc2421c478895b125200fa04dcc430192026c8e28a7e8137032404d81fd18862c64068968511ba2c82068cc43071e22dc32193230fda3abc32e801b12de0a9c166834d16361e5c386874702aa0b7446e8b212bd23f846e2960f11e205b4494803700cd032646f809b94ea01764c28c43054e2dd41eb8dc90fda5dfca9f81f309fa017439087f7099a108c04d8b1d00361be434c8b1681370a9c6218dc916ea1fb44c283d72efe07cc27e805d0e421fdc266896f14aa54fc064852f21860b341a680d10c36026c4f886c722ad026e1eb898518862dd402e87210fee034415392132a7e025c6e4864322c6186c3f6977f03e613f421180c90a5e430c4b7838f069a1edc2d980f50c261b0c54180ed0df227ac4838049013503d645685cf065a3a42068cc431b922dd43f6898507ae5dfc0f984fd00ba1c843fb84232a7e102c068872112de0a9c166834d01ea263c3118f6481a313f41a685b311b603422d9c7b7123d034627e87b7188637245ba87ed130a0f5cbbf81f300ba1c843fb8423081622bc7ac919b223a299465680d1287e1dc45418a770bf24b8453e40d180ba310c6e4898507ae54fc0648b750a5e5dfc15390c312de0e3c068832d180a491448381332169034688e8a6b11fa29946568c4316ea1fb44c283d72efe07cc27e805d0e421fdc266838f1a263724a9f80c90a5e0a9c861896f115a17e4afa8a7f2136034448d9044899b16bc0fe801b08471c5456541fd98860e3c457842280bb13f44388c431b9226141eb953f01922dd429787ed054e430c4b7838f115e017460282d9121e0554515880f0f7a1fdc80b81fd0b5e16cc00d9391099907f66218b7509fa21c4153898507ae430c6e4852f2a7e03244b7805d121e28ac4078c052efe1f144a2813302ce06ec00e89f3188637244c283d72a7e03245ba852f054e07044f586c70c46199202ec40b059a2ec46218dc916ea13f4354832f10e226141eb953f019214bcbbf82a721860e3c538890f14f22a043e58a2b120e386440781fd00ba1f1468b896a8d53310c8e2935689fb310c6e4898507ae54fc0648b750a5e5dfc15390c312de0e3c27e803b121e242c4838963124e24cc0338adb0b66029c013896113d513f616c82dd066a04cc543890f16ee13f234cc62313d51a4e02d82dd02aa1b5c3a6870f2829193638a88ba892710cc31390430a3e3e042a8845f1352124a31cd41729e6447c4b98bf68c5b118c2fad30d0ba117b6acc837e8b5b505c33a8bee8aeb172c2e282f48acf5644805863e8ab715d434986d88a970ae45d9453d9be2305c089808c8a6f0ae4a9642c98e1e0b2436b4527a1da1b0c31c45018e8a079441944fd928a059a267c0e901ca31242899606892319a42484465847e36c2188c70f0dae4d14188845b914605148a589e511c10c463048310859305b40bb802505925b32188c70f1022005436b944d0a1614449a288e11152229433997a7315e) (ReplayFast.packedGroup 6 0x1b260f4943f002906367aa8a7514fa29b40c3818d22ea0a043bb83871072465452946bb91ae0d2a2c6c70d1a763af46a24567ac7e601a14dca7307ae0a6a2a6c54d0f1e33aa2a6caa30f0a2d4a283ca770f1a2a1a267c83924b512be1a48a47002a077419b8e7289232c143c98b2e88972c143c58b2a874b1e4c536433d99662a4219cd2e91aa6462218cca8b155a1e4c55e41e388e2150c29d81e3213d0b4e0848e72846b08f41d2420d83423fe20eec17924de0d1c6dc85c905a504263d683390fe5041638088410a9a231c5328a631a9e28943ae85511e3d02de019833d28e2327a05ac2c1021200d2005c02f016e02d400581dd020a0aec6c881150c821124451410583ba014c0ee8105016a002c11a80b7005e0c643478115292a3644450844b041a298c62184910ace1732248c64304122a22106d1e71a2a5dd4463820d099d112e05a800b03ba02dc0178319022a36444508231292a1a3c082823500621854544849121da190c2e28209089629442578c1f00ea5dd446384cf83621e74619449183ba02d401886311c22141a18cc02f016e07741188105092208d405a863b0c8245043218675089237ec0488a890fee0824528812d022e0f44b0194d1107241543ce8f0484635e948a0944083bb02d418c85130e3643b4a0b820b2c6e090c8c2410987fe3642082c0b5001608d424880b7005e0fdc4a584cf1b22228408482c10c7645043398231020a07742fb88dd0c2a22940c581cb0b1908c61fb894b016e042431d86712afe5b3411884cf075202d4005842b11520772084c4cf07ee252c05a800b016e04242b385078ba6141c00f930c821302d400584cf292a04241fb80b7005e3644450894b046a124433994170cea19c41d4957f046210ac45486bb06924c7235dc10908561aec01786c92ade237470b46c991ba0d24316858da2aa1f241c644cf87ee02d405b851321da4faca0b820b2afd08263fb88b2816b02dc267863b0ce65b345d2911f07ee082410586e9075a0e0c24883ff02220f4432184031952581c02d8a89116e294460f88cb016a22ac4878391196a2ad2267c209174a045408994f3099e43b2104cba5016e00c45ea811507025dcc10444cf816e0dec88f850b1a4e133c0124507801600bca0b821721da174c8c28507174e0394a1683ce846b02dc01794db046a505cb6690ed022a08dc2e9858d0a0e144c012821701ca46122c6d4db1d32082211bc46b1d3252d211ac0b7046a11ac5d28e992b1e447a11ad4db016e163488f88a1057607943d882350e96090c11b458d892202dc01883d1022a0ffc1fb84030c761b2432186730f2e1ebc3d487b11ef252445ea89b90b1a53443888a6514a25a0c6a795451b92560a364c03103ca43943888bd487431c4438985ec8427084cc0e42fd94021b2209ac5af0c2a29dc53f86490bfe04d44ec8cad188627f453288b7108a33b209ac2a50c9217fc4d585a3188a12148f5869d026a298c5348c4314023abc4228fdd206104d603e82a518ea096c3e282fd122e25c449388eb026a401c16d83a100cd1f164fe87c49357168c94989eb12d60fbc4fd8a630f8926a65ae806a931f02cc537496f94ca27447b58f7e92c3213c53d4945872e3bca49ecab10b462aca49cd35f150d24be46988af16a61be448f409b81362caa45dc1bb1bc222ea494c06b258d247e5a688d3169d246e5a48af9153a1cbc55b490f9662495c55848f9ae922bec54f8b37237247b2479ca9f08ae2a7245dd5a70ec706444638a651a9e1d8ca768a7a87630e3435183b1167522ae57b869b15e51e1ebcc8b510f0e2c3a44dcd512615218e532884f9a9e4c2c540484d94d22804406cd59150d1d062fd87408ea71ea44178c4c838b41f4351864f244a232c73e825b11ee23cc4e181c51956410c5a389d908a7114c79f41c58df21a8c3278753091a071427f8ed10c4e20344ef8a5b23dd21265588a9715e62cc47c38ac8903b2adc5678eed15f22a747888b4e9027058460147a7864e218c19143e98f4e1c541f443f587ea32e2408c7170e324eca407c37d1017042c2f947cf874e0aec1794303913a1a6c63a83030bbd1f1612d8e4524c108a6327859d10023b444598a51183e267469c82288f871e8c4474795a13e05dc71c477d8c923a1445b86270c5208bc29180c7248d1d6e1578a068e171c2c55a474d962a191459347258572069ca33833928c6285437082f28dd300bc0188b8125950b8e1ee82e3238e2be2362d32d15011afe0138a628d531c543ba988f25223ba234ccb79016a231a305c60b15ad109621281ef03e20684a0942cba8ca2942064cefb05962ddc0644693831e00ac64246779d1a26ac3f246658e9210fc5f64623a65a2c2a305d347159d17a616093b08b67376c5ee91b08a5f0f042e9847308d64544a5842f18f6605e417888a121d113f61609426899b16743e744c98576347c97c8141036600cc1328b8088b70f749a54423867641021f5c4630b990f56252812487930f241ea936110361d14a268bdf0a66578471c97c487ab1d6cbd341e190360f2438a88d311aa0fac4268a4103c22e4c22d80af07a90fae38a881b0e8a0f24059900326fd078640d83c90e2a213452087e51726219c0f0912918a1078638a881b0e8a1de426481e086bf1c54252877d0bde1afc2f9431f8e1e4b6216ec71520e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec996880114ae3e9c66c848b00c645921fbc74f115e16bc32c82a1109220748e085fb0b3600ac53e8453288a11fc5ca87f704123e9c66c916514ae018e0308d651ed9003e0318401066e25542008a7f0b5e1b140158a7d0d2a018c166800f0f720d2446e81470e2a0fa445683f7038a231c88488390eea126426a8ba51d3a10941bd414794fe19642d788af028d2556007895511ba14324aac401066e018a200ca7f0b5e1b140158a7d0b3a018c0078659159e10045328a631886372428688dd15f62b0c57c86f912a910065678a7f0b5e1b140158a7d0d2a018c463840112712c1ebb088dd1a292b3e2d786c5005629f40318a7f115e27fc200c401160d1b16031800f14fe16bc539802714c61b14796869514fa006c03a871510551b16031802714c613747954063801e16bc53f8063003600ac03a871514e620ac26e8f770d8a0a8453746c58cb21b142cd8a711e5a2a04156918714c51b165978ac916523c4c400957280c7003c53f85af14fa1a5403188dd038a232c1e88acf0d8a29ba567c6951e591b165be83a705763c04abe41c594c6310c3628a8680c722bc53788e114fe29f400787b90b5e0a8461183470bf2183c53a859d0cb22a0c03192e914c64bd45e340638b3a2b3c56486910389003e53f85af00c623740028b07001e29f459e8a70801f006c0078a6e967b4ba45318c43239e0e0c537834705e12c1e46e8a74800b29fc2d78337000a29f44a7ca75080319646e4894f14e10cde53f8659066d018e457806311c10cde53a8dc914e2294419b8a7a80c71ee42598a7f115e16bc32c840b133e0d242fc860f09ba100400d924b00c611bc9688a6f17ea5afa237c6590dee1c3c71e976123ca4f22031c7210cb22a1c031870f1c7a5d843f8815d1659100620584b30e1a1004543806314dd10061788db908de2fea031ca710e421964200806314f605744c48d231d52096c4fd88471af1100632c8a7b0b361004699473d81561cf4af08294890f121c5834b3b968216265848fbf1b662c9a045c7970e1a0cfc84283b90b12022a59cc6951b4e3c4a576d3c514ee29e45408ff114fe19148404a4381be04b251ec8d5151125a6915841291a318349cb85f30d1e01ec6d288d08c4b288c4b48625148527fe3e188e0935300ac48a80592e59114e4ec8cad184a299469e84530b790bf653282fd14d1262e41c8cc920a9084e47b825b16d1067e0cf8212922b006c3268056919f3ad410595990fce02b4288803483d3262c48997c282274fec6f886e71ac102362f785f3022602320edc3490f4a076c0f44503922a3d72214c61522d90efe0a69167036504a637c84291ab902de304818b00e61dc487d83bf0ffa02544ff8467227e453c2628129016e41721dfc60924be4f7433882b9077d070638688cf18ee2d8c0e08a3c865327f44fc8cad183e3a8496a9224835720e49a0832882a70cfc46f8ec5282e210a07acc3f002a1b8c35a86b712fe00d47138ebd0356054c1a594490a0502e607a801a800b1ebc002870d0171267e46f88dd009226a23fac5150fcd10be3c086f913d624849ad899f1e6a286451a8a292af210bc4ef8e810d0a1fd403744e584ca49a2046c08d30ee139215ec2bd25a51a36021879720a61c340158aed1b5636e47cd925308d21a346f347358f2e00a473a87352d052cd67a0870d0f2e3c62513c8a1166918763f88a2714ae3c7c30e88b281b7036c0854b378ebe4b5c9db4b358e225664bf34b3195361a6c54b4919a992433a188c0ab062120ee5a08b451536323caeb46378c6e34745494563961242f45a04239a00208e41b641c38ce64a94058914d03862b1a11cc8410ac507be2508e64817f1a0471c8673174e02fc48c406f90763c7c6e7901500de21fa0f6c1ed047207ba592d1630d852b2e400828123b90b7630a82c11e120b7433690fb093637f4ad586c1005e0ffc5654af5946a28cc6218c1f210e3a9c48945e78bce22da560ce032112404217ec9d1195a0bf207ec8dd189e03f4b964a559afe07a24bfd25f14aa3832364cd7f0d910f8e304925f1dea1a2a19bcc1f19690a462228ac083330d1477288dd11ae1ec40bc8015066e07c44bf82911b722bb40cc83e295bf131c00a825e95b3510c50346ef91b602bc3d7861508e2281c27786ef24bd097e0bc87b1068e07b40f8825f22f6487c68f85e095af06e446989c7015d09f66a78cad04f92b2e0878d629583128473c494da6f22e920cbc917129a065a55fd53929f523fe386901b0e8d12fe25f88fe95671a3c31e8f58955353bc552c5ff14ed2a666a7875f150529566ea84f28e573c4c7f78f5c834b1cac0d081a5225e00d49d98bf694a729d453f8a711506270c53e47a7946e28cc6a78c1f02e10b0e16187a68d9f1b3c6254a4d870209946c84a3f8bf20d0a515c60912ce1f2c50d871108d6378c9ee4a1b947a56ac93d4a15ab5a445c9e64a0788e213ac277855d257e4f6a4ffd3e909e527ce29f913f04dd27c65558a5f156127968c286c0938f021c46988d516b1259e4e3846b12cd271e4b395430ff907d60fa8c2c938b1ecc3418c470f29270e0c8833891db008c47640d1815603424d9c70f0e7b02ac39e494b81ca4c32455d5ad0b9d1fce2be8a76877718241dd47c990ca1faa3e2c0870d7630fa3d6ca77150e15f44ff8d1c8f1f00cc451931d05fd) (ReplayFast.packedGroup 6 0xd6c09140cd801e294460f8a7f0b5e006c53e8a870d2a363c541400f803a003c00e800314fe16bc32c808b04121c546fd810314e5022e457808b11c1003e45785af1252003a00ec00306822fcc10d800f94ee29fc2d7801b14fa1a5432c8a87000b3f1c54140038b5e29fc0018a7d005629cc00d8659000a0a8446e91c12de65bc47918a5714a24c1c4b889832b0a156453740058b5e00140078a7f000629f4063802b14e6006c38687970cb222bc8299055003a1a3c0668cdf052a079425885010a621dacb01863d14b20f441f394111b862b1456a8ad31cd615f47f38881151a09cc0bc8349079a10aa066c5af000a003c53f800314fa031c82a802b14e6196406682cb2bf9033653f801d0d3e137434785af000a003c0018a7d018e415400d8797115e414c0158a730d1a4efc0708d2f08ea33bc253851b0c7a5a1c01a8247019a5e545bc8ac515a658745468af51fcd0336350869f0cb2298c62188b3116e40e41178b9a803b16bc002800f14fe000c53e80c720aa006c3cb802b14e616c438688af0cb20074b3585e514ca298c1c1838f13a2310cafb88b32dde1a341e284b1068a0bcc2269338818f006c386802b0e79007632c8f2114c64b4462193f91165000e007800514fe16bc32c859d019a000c3cb870d0b624b42001ca7f0cb203345318c4311661a542ce89e90c4e148c45b822f0c52031c5348a0114ca353c00787210006033c218801d134e117c3008d5b096e4cc45a9877d097a3492067c0cd14ca274453f859d000a16bc32c81468007033453289d114c61674007800514fe19642d7814710e2196462188b30d2a16744f486270a4622dc1178629018e1c84218801d134e117c3008002819b29fc34a859d001e001432c80cd019e3fcc8e685bb00b611340a0834f0261050646388392e425d84b5f870f00961d143a587e50f6229041a287ce819f29fc002800f019a1a542ce87210b5e19643cb870d118e20e47d1877708fe19940a080cf0fda0a5422681478b6216ea067c69504b6231c465859d0cb23a147d3848b14ae294452d8553133a280431480f912262da44d08935019e3c4c07785c10b7a10c428f860108bd03be01d80c50149033e41c874f0d2a16742d78ac5159218046ad835d0b762b5442c8037089e0a843e388e718322a9a066c6950b3a19644e689d1133a295c45988b7045e18a406386270a46232c463825b01f2154c5cd40998cb229945318a6913a2310c500852b1ab6188a031d0551afa0822007c00f1502001446e8a7f0cb22a1c4458a76801f001453b8a8114fe1964002809914fa018c52d8a0114a2260c52b89d10b5e00aca088a73001e222c300845920ae321475385bb0b8622742d080cd07121e7a066ca7f0b5e001404c8a7d0056504400788cb190a19640318a511306295c4b88a7300362b0c57f82a12de22aac99b85588133003c32c859d0d2a5d9404c86011c42273461289d1133a27ec52b86290db622cc45b80ef045e033204ccac525d22bba007c65914c6310c031800f14f9018e2d788b7003600acb7882a12a2d003e32c8a63188608243de88b7116608bc5348a0113d2167434a86270c52148c063800f1616356c923400f8cb229944e88e2114ed001653f86590b5e018c00d8a7d0d2a051c00280cf001e392c9c28af315f61a4457c400f819e001453f800f00c6026443885af003629f434a859d09661964539817f14ae294452d8c1f133a280446388cb04b65d9431386292e92154c07c86f916d225ac49a8047014a006406181e90db905fe2d78063003629f453f91cf0706001432c8209019e051c007809910e21a547bb8337038a29bc465910905760f44a18837b04163c0490640cf80c6003c46e8098800b003c031809911ba051c53f800f00c602643da88710b5e006c53e86950cb23ddc0028a6f02fe071478b88c71196345415d883907a20d3c067870f063e2e8426b8211053107160018a6282ff16bc3da801b14fa1a540bf82fd14f505fe78b8f8d1a29051e53888af0c1e051c4cf8ee5001e0d2c53f8063013221c419685af003629f434a865902fe29cc9c28a7482ff1c8434a859d0cb20aec0bf8a63188627a445991cf0c4e18a41178523018e29b4923890b14a613ec3ad417f994a34520a3ca8100c62a0c53f800f00c602642d7801b14fa1a542ce86f9028e2374538899b14e629d497492eb14c61fdc6218f3b02fd051e53f800f00c602642d7801b14fa23744a78a6e813316bc035850c80c722bc031809911ba27fa04cc09900c61e8c0078a7f115e16bc32c84dd0606051c02c87152e5a00ac1fb849d09320714463910910721ddc4df8211036107162d78a7f0132003c18188af00b25cb401581c514f90fde38a81cb0eea1de416381491072219495187911e790c0e26e80990f46003c53f85af0cb20a847d78f7714e600ac53e83f7172a1fdc1048a7b14ae29446568c1f14e22a144638303145d0fde23f849d09320fdc3f687f723fe13d442d81b10e2a05244df43f7891629ea04cc063001e16bc46e806a80c71e8c0078a7f115e16bc32c806300d61c34150809909ba21248e085fb0b36262401592d113b229f44638e892889026638687a3093e42c46978779110e1db2031c7a3001e16bc13487a30e9e003c2598a7f115e16bc32c84dd07ee026402c802b109220745438a7d2496)) (q (ReplayFast.packedGroup 6 0x164b7891cf14a2307c963861716e61bb43478f2c8333003c2d788af0c2e0164537417f915e16bc007861700b201dc539817f2de206646ed8ab7157a2aac55887a310022b741eb88ad273a4e1c52b832d10724154351897d15961c5453e8a8b0eee24540c39343154d066645785af001e185c02c807702fe29ccb968a87004e298c4cb800f0d8e14345408a750dda20041eb958514e243d4a478c5d20da52020bfc8df001d01de00788df115e16bc00786170332236c02c802b14fa193c03b8a871df6294460f817e838b19dc3f192b503e105fe53e8a7514f6193c3518063196614343268a7080ef003c45785af11b6185c02c802b14fa193c25986c7038a376c20d817f00ed071600788af0b5e066446d861700b200ac53e864f00ee0714160822880ef2ec455e807715fd08a62d7802b14fa193c2ce88af1df6294460f899d03fa1a8c8f6922500c6189c31483d110721c5427880970fc60dec26287f883fb2ac40f2cb29152e3b6c57941c58c9e3bec5288c1f115e212440e86a304520cf4546405998c2016203bcdc90732295c03b8a868333003c46d8198835b06bc5384199915e16bc0078199035a4b1a0d7c2a507ba0cbc61c41ad8f72237c0b98617093e17cc5b986ed1d9a25cc37386b50d6e2e944518ec7006a4abc3e08590833316bc28687a304d105fe6e48a51183e29646e188f30502132c3308b4922560f841ef87891b8e180c4898883100e44c20b9c61718c2236c02c4147973a0dfa0a0c01324d625da081c5af1eee1b6453d85711a6e410a04cc3c51145020697a8a8280ef2a042418a6c80cb14b4542400f801e23740078871000622bc53f8a75013229f403b833b010201942fc86011e2a29da032c2cd0d2a19640e288cb118e096c47b8839020627ec36d9057081e245c8e7892700c9040e34a859d0cb2310c4f48bc71166082431386f70fda4382040c33b008a167432c87a9192217e45c182cd0cb21a549c28a731196096c47b83d101020e0c8e78a5b00ca28044919057122502061608081099101962ce8a5714a2296c4e8899d140216f4314923b0076019207cc2c1118e32949dd4077800629fc32c8a75013229f434a938514e60b0403b8a6e819b0e645374099801e000c53f86590b5e006c01582a114e63ebcb7b84cf1229007660f899d1196007446340778d2a167432c85af115e37241cc8a5714a217944e88c1f133a232c12d88f70c4e18a48d283d10aa6025c3e0891316d2447c4d08935137a009407780c118fe170405286010862147c155845f21aa13fa00ec25b0c4e18a407c85531321003e0018a7f0b5e196400784dd019a01dc00d8a7d2496040c00e814114c6026462189e9058222dc31483832345050600784dd00ee24e4463401d8b5e006c9258a7d05f622bc6ed838d003a17ec2598141118e096c0a38a5714a232b462a8a870d5649044d741478cb222dc8e28dc9070629cc82382c1067e313c8fe837a828316bc00d88af0cb2298c6218a8706a20572081c00f00ee16bc00d80cd09ba29fc457865907a2557c5318a691886280454383511ab6040c6ed815d0719040e457800f00ee0f44aaf800329be026207eca691402356c582815d155902665318c430b5e003c03b801b2496033453f865914e65bcc2048faf00921c3c3d885f925a101de066800f09ba000c53f86590b5e01dc04c80fd00d61e5c3868395062a54ba07ec09907a216bc53f86590006003c26e80cd00ee5cb41f98a871df6294460f80cf98ea29ea04cc0cf0006003c2d78a7f0cb2137406680772e5a026419f84fd0ed237ea04cca7f0f461e5c00784dd0b5e000c4578659019a01dcb96802b14fa02649258fbf0e9e0bec5438efb1646096c52b8a5114b631546568a010d56356c4d740cf915e238453f8659001e137406787150e1a018a067c003115e16bc53f800f019a196426e8077067e033c0d681af115a17e4081806b135203f453e807b028e021424c81410ee9051e66b814190720a2a081c0030b5e003c19f952e819f343cb964077915e069c47080cf19e201dc24340cfa40629cc3d281a707a251c41fd82ff02061c5452890551989033600185af115e033406781fd28ce1e9420e8724819f0334007800314fe22bc2d7865900b23efc0678a6514c6274462188b3116e1fb41c193df1a3e016c2de869727f200ac9a28884819f003c2d788af00b2033400184dd06760ae44348619210a3d0c62583d111950336001800f09ba29fc45785af0cb2033402c8141019e2a1a0a0c5af003613740018a7f115e19645328a6323a2310c2f340cfaabe231c1e8884118962c34595807b1462356a066c5af001e006c925800306760b3426e8a7f0a1a1ec43e58f7b0bf211ba00ec659115e46c404c89c113ea0fc2007c00314fe22bc2d78659001e0cec00e801b14fa1a540668bf3019e3fac8d840cf83322b7a066c01b06760ae44578059077232443dd808b8e62228a00ec003001e0cec15c8a7f115e16bc32c8ed313fe4f1400e80cd14fa022c04c84cd11c21b647a783d1083a23349ef8a8710ea016c8b240cd800616bc45789ff278a3b4c53f865915ce41540458cdd0fee1eb200ec0030b5e22bc4ff800f1da629fc34a8a7d00562b9c539808b0fee41540018a7f0cb216bcb7b8a0902e6580a007ca7f0cb216bc457801d001e296c50080cd13fe) (ReplayFast.packedGroup 6 0x198447c805b0c864574595406d8c2619a46bb82372132536cacc405f80ae236c0e48a730732184c16688af14fa017c321867b0cfe4fd46e4882518861a3c35188490bde06bc9e98ad5063a2b9202fc1c914e642645d2805915aa2a342968ca515a5016692b805b0b9d015e53c800f801e016404c819900be29f42d7802b14e61c54064825300ae01dc82a87f70dee237c0af806d14221c9c22c8b1125da2bba036ca570505017e064800f00da17e402f8a8080db0324540859d0c9e003c064809903321c543fb93c314ae27442dd807720aa294460f92250d8e1164672805f91be017a02bc00f00ee02640cc871520aa03243fb806d00b216bc3bf8cdd1846015c2fc860d14fa4f0c05c8a51169a2d2c1ab8ec28333032403b850c81e709fc40440c98b5e003c02c806d00ee0a2c07980990e1a1c4438980c906760662145c8df15bd066650d8a7a81930264386800f11be0322079c5af01321c3400d8a7d0b3a01dc387905500b21a8c912978f29e1026600788df013102e632785af249602e49e1880116222cbc22c8d4b244902e652b8a5113a2307ca56922516dd026603b806d00b222bc2d7800f013202e430680f314fa006c0158c690d5e49bc53985ef08fa337457384a520aa494c0af819914ae2994ab38b7907064a1cad593df28b2600a0ccc7f700f601dc03680590b5e28444be83f902aa3954196833b1eba187a0afc7f719ba2be49768b4c81e7003c05c860d01322a0402fca7500b229dc03b8a8708b2193c2ce807700da22bc400878d27864a7c9638a5714b229449378a1113a2370c60f8a6d0b823ca437288f702be39442bc854f12262da4483805f20e502e60cc80b8807300e418540b98172026402c88af0b5e5e440798a7d2496193c591860b0d460b8c4658a65045f27445408e23295903ce04c80770b5e00ac539822f0fee4154079422f94e229d42d7802b14e60ab4a08801b0172026403b8059115e08bc41c90c5132e298c99288cb0d1e29b43d289190d5108be1c9939c817301dc543409980ee2a1c0368059033203243cb85af00ee2b7c04c80b883ab25cc9d9905b018f3344713837c817329ec0cc805900da16bc03b8adf0bb6166c05c8a7d0056031c53990551c9a29c45328a63055a25f4621896b12862a1493687090e0e01f447140b98b36066402c806d01925e443cb85af00ee2b7c9df8d2f0bb6193c05c86a325a20aec78b41999bc601b20bfca57195a04f68fb8a7a819329d403b8a870b5e006c53e864f00da016403b8adf15ca3e345398adb07125bdc52e884111fa196a05cc5af00da01649df807715be167432792d10d2620e482a8dcd036209ac13280331742568c5399411052a47b43f68af30b7e2b22036c06d00ef236c007406d8b5e01dc036802b2e5901b602c8a7714fa193c03b806d150229bc536813d150d01de02c801500ee01b452a850c80ef003c46f800f11b629bc03b806d0b5e2a1cac280c9003600ac38a8a7326f65044013897b14c629c41848b7901720722064c8af0b5e003c53e80c902fe310c30681ad14e902e641c8187122101de03685af001e01dc0bf8a7d0056015c05c407780da003c2d788db00ee193c53e802b00ae5cb203bc5af150e016477d8a5714220f940078a871df6295c5088c4320aa016430687f72c065d7c0d691f480db0164007806d14fa193c0cc81d511b6237c5438077045e0b2c5288c1f160e26e434797492ebe4e5c23f82f914ed08be03b819903aa003c306828b11be56143d8806d14fa193c387804b045e1d1c53996f326f650440aa81f7188630e45534077801e075430688db033216bc14588df150e3b8c02c84c70f6201b453e870d1d9a0ddc03b88390ee60bf41fa93b327dd0bf632782cb14e2294460f928511910b2e6d1911a85170754007860d03320a2c148c8df23190a2e007805903aa22bc2d7806d0332236cb96822f1bc22a1c46f8a16845f236c387804b2c5a0a4409241d5833201b453e800f11be05fa0ccc19900da29f400788df14de29d43d48a8711ca297447e8a591b861ec43d4877f03aa0b046529055098229b20eaca73224a29b20ccc06d14fa193c02c800f115e237c0cc860d11b6501c3e5832d03aa2a2c5558abd06320a04117870f1bf629ccb7996f107ae49f2117cabd20aa2aecafb8e5d2da5075600788db11be18343e58059039229cc1608ca520aa29b453a8a77150e2a143c9949a8333003c46f82fb00da29bc53e805914ea239452b8a5113a232b460f88f70c9e16742d78a7b14ee61fc8da848523ee420c1ef8e0a80db003c2d7806d005602e653988db2e5501b600788db00d901de38687971f2e3e8c0ea866480db16bc015800f11be5bc45398059018e006c82a806d14c632146db84e680db22bc621802721cd016645785af001e185c03b8a4511b601ac4cf8e3100b2066453e801b005602e4539806d0d2608a6531802714dd01b6386883920aa3e5c03681d50dad0666457800f0c2e01dc4cf88db0b5e01640358e31150e193c0bf831303325bcc6d18e992235066600788af0b5e01dc30b88db00d6267c718805902fe2a1c0cc9285001e185c03b88db0b5e01ac7188a708333294460f88cb11921a3c4208b73150505fe5378a7b14ea29c41ee91b480ef003c46d800f11be01dc5398199039201dc00785af02fe02e453e88af0c2e))) (q (q (ReplayFast.packedGroup 6 0x353c1548a2520aa09e401e8a71065a0cd4456877f10fe5f5c3af92e7032e38c41288a9d17ca2a8201ec05314fa168ca7289eb054a29c41538a730bae22bc51e8f5911a65d845328d4f05520f6401e43df82360f8420a403da9ca234c82a8053058209e420983d107be031401e9333065509e613c8281007a27bc5858e3115390f6602988af147a3d64469976114c6289482a81f315022a145f28c9c828f234c82a8053058222bc51e88c30fda051c0f987cd15fa2d5c5a88dc70f0e50fc5504147828e0de21e6c8a308860ee698685d2817b014c4578a3d1eb2234cbb08a63144a27a446b86bd0d12415416080b30c8623043418681017e228c38f8447089202f42c880b50ade166430a862c817b29f404b80bd0c521ba42d181f3165e2cb45f28b28874311fca759441165d0e5e5338dc314ca284431b9180872b1bec6968be50e52188427d8133272a087c3ad895e872738e4147438f907e3d821bbc39705b10c9e15c8327262a49ea181c5d30a5e11cc3a197c4807b454c1558302807300f401c435b8c0e1b4a1a8c7030eb2238c43e857b120d0d3e45e8c99041638e219ecd171281098e2538262817f1a0c05f43379ede610a18fc6fd1c0d0a3e1f5828e85071ecc141431d87d622aa06dc2c11702036c1c043098732103415290cc8607169c4f542fd87e630dc806810b16f9095637c89db166e14944a3857e81f71ecc63340c586f20e041da810a80770e141538999132e25c44c282d906b256d412a80fb0076031462d42c7858e607a17cca79001e2a2210bc21706f90b8e269851885bf4374232837e842f389c10b42cb83922a2a147c5cd0b9e11b4b334249801637145d295990702458cbf041c38ce6070c5d282488517190cb85426b80261ebc523861508e2267c50384eb0696125ca5487a10da509364578a3d11a6165430a84710782173211bc6bb14c1060e6c18182838719cc0e188bf1b8907de8178b6d174905be6e48c8107320edc0fb82df113a0aa431486270bca03142a9816e83f73c7c25a81e989f601ba0c1c5130e2a4b142e98f37087e060c01a40a394ae29444c1899d0c52189c05080a309f613e44b5870903f506560ca83d9061106be32a8653248221045328a6314ce353c621898513d2370c2478f5f1ffa241c04f895b1376238c31782b51f525acc27f88b10a9221f202fc05f147904760be909e80331c4c4508a4102fa0e84476401794ea372452b897102be22bc4638cb3059a066c7d78a7317620e6453e8019002e09c200cc8cb07a22ec410782a305824a240d79720802f372452e88fd14b6280452b8a11118e20e446583e104b60e640079761226608dc48989650002005c00c80c1023a09346bd86dd083215c40f484bb04e609ac3d4946a84d753fc3fb94e502c21cb2000c213124a372452b8971073205bc00082a900ce0b6211bcc9310a22d420b7cdc914a2267446583e104b60e641098917126a16a431480ef02dd083e39f85cf046e17420b7c16f055602920cdc15f115e29d4166800f20be1dc41968a79041e09ac34784dd0bde17c49ee897f087e01ec29f86431bea11dc42987b1033606da135c00f02be29d41cc8a7921de29945318971195a310c6e4864312fe173c53f805b25ca0b645688ac5159222749f8420f915e057c3b8905f065a29d413584dd041e29cc14586431b92294460f8a3a85170b3445785cf0b9a016c2318ba50e7e0f444658a6512e24b94538426b915e057c470877114ea0e64166808901ae22bc3b887b911c202241898ba504d60f44113840304ee0acc3ed868f17b61fb43fb828382ee427a13bc0350d8217c418689730b9e17444d6859081af0c4c5d288e10ee2035c654826b22b2089c201803528420a3c10882770f72504c8a781eb112e134426d96730ba109de2f6859113ca5b2c2f8426b8e7e173c2e88639046f14fc34580dd1785083e45782cd069a3ebc013877114c63c5a0b8ca1914c605c20dfc2c1001632a4a1082191e1248444679416835f1ea477b419b88d61edc00a808912fe13cc5d28e990b5a505c4b986390e760a4c118826b03d5066630987cb148e510c377415f80be29d209fca1d1a9e299c30e976082432d8474c40f3804e46fa02fc05f11b61432064c6691aee03fc10c965e80cb094c4dc976107ba0ec4107943f02e9017e02b805f00ca01de3d882770e1e05b2032c8db150e015c46d805f0c261f2c5429055037e29c202fc05711b60e6430986c7059a017c03b81c914e601b453e86f320aa019405c80c915420cd4140878901e645e4403813f14c629ac62188fd05963a0c8d9865507c223c449f8120827f23dc30192250dca231c5cd8b2d0d1e03040cd40c9ac1614b452b8a511a9e307c9128a9702e242746f040b991b62a1a032c8db20aa0724539806d14fa0e6430982cd0c8619fc9fa8dc9260e179410e8a5714b229441f083df0d1e1a8c3528d4f1452307c5b4895d00ca2cbc5ab8bf702e204fc3698de080cb019454b8aa10bde1fc43808dcf08fe432c3b2407780be015c46d861316a62a7c140809914e601dc32186f31b9241545a88a590fe2370c8ef88810efe37844f3857108e2510c277407780ae236c5a98a9f013229cc02f86f300ed02660138bca80ef2a7c5a9905516a21fc48ef91131bc1017e02b88db039229cc036805f16a62a7cba48ad124ae) (ReplayFast.packedGroup 6 0x5ac0cf40c59002115c43880b5008e1c8446f88af14fa031459588f300be153452f8ddb1c564152062c8010e42004446f886d10e229f40fe80c501b72a3c82a40c5a44a298c5338c431b862dd43d540b5808e1c8445788db0022184c4e488df02ea50fc4f18013006a044c1fe805f1bb64be49a7826501b5011e390801111be184c53e88db15fe34343768f4b008e05d40098112808f004430988df15e61a8c023409da25a5eca023c801058237ec5d98afd097242e2008c01105f100066e48399066a29442f28c1f133a214400086290c4e05bc109809d09f6055c4734011816a00ac53e88af11a602cc46b8a3d008e031482a8c9d00222c6409c8b410b1201ac1434011808e031464e88d320aa235c05980b502ba440458a802b115e28f47b188d3016a094400888c7163a2c0c13e8a6482bb011c0628c9d11a622bc51e9055016602d40158a7d02723d644638a830c8a3f1c07e8a7b00d61d040ae8ab6827303140158278818b00ac02388af147a235c05988d3016a29f437980c5151e0aa47ac8a87002612cc53f82cf163a2c5409c8a6524810b3e9af82ab855629ea154c8af147a234c0158a7d1f7e0b3c1e882a91eb206cc0b4935f29d50b3e46988af147a00ac1608f59127229f40d98fbf1f76231c03d8a65065632b40c39861150e264c54142a9915e28f47df88d3016a3374015924b11ae29f41e88f59119a06cc5328a6702d232b46e194eb30c217f4b548741250109fe3228a7884b3234c4fe89f9195a307c75088c7044b11fc4c541b3965e2c9c5948b150e9a273c58241698e7247b2062ca8f0056011c4578a3d016a29f46fd871d114e12a4062807b07a23ddc6088a7a818b02d401582c1018a343c10881b282732bc454a8aaf16362c540b08258808f235c02380b3016a094456b8dfb29b61c44ad58a1b115252e207ec695273d011e2eb88af147a235c05988d3016a00ac53e80fd096609a409c905529ca0a1c34a8169025e44043228a830b3a231c5328a6314ce29ac6a7896b13d2370c47e8a87039e189c02382250a9a31ec2a884351ed1089655b8af916962a74aba83350f1248c463e84f682d303f413481390c1e22bc51e80b5005637f46fd94950e3e4d8c36084430abe50ca09cc0fd0c1e09a40158dfb19521c6c6fe95ab0cda126c09c802f07fe3a746b14139915e28f436041238e361f5c006837e81fb03f405a88af147a235c05988d3005629f482a8139050e1a54bb08a691402048c3229100824729f434a93c5024637aa09cc8d320aa235c05980b5005604e207ecdfb016a0b045d98103115203f209cc279220103f6654871b143502d60158341023e0be445788d30166235c51e82e901fa02d409c88a502d206e45f9801503f64a94461801f256a39c20fdc3b3243e39c20b4c2f901fa00ac05a82c1194a0be40fd816923fa01ec4578a3d05d203f401580b5027222942fc8a7911ae02cc469811f068229f4160827f07a23484759837b053a39c45d38ba909be138c112908d006a1424042427f98222cbc59383d9165505a617c81fb115e28f417480fd00563d6405a8139114a17e453e8a790b3a235c05988d3023e0d041608d35064a061c1e883ff2abe07440958a6514c627446a789e9150605a41128b7f175209fc2de862900b6025c075427f94fa19149eb8e591689089646183b3174e487c73885850a0a137c84641fb85f222bc51e8619027105a6025870f2ac21d1209cc2f9115e28f407e8a79005602d4469834114fa0b0477188ad1c621dfc0818f591f7e04e403d816916762d120b4c8af147a234c53e8645138205a41e88323030e07ec49784bf165d07ee3228fc710823eec58241698c8a557c6088a69165e4a6c58241399f7e29f41a08d35064a061c1e8955f14ca32b4c3085fd0c8a2a1c9f689c0820737ec654871b2b565b6c33640fd868200ac53e82c10bd2086c3768c8b23a617e41e8807b182209e458a40b5915e234c0598a3d0d1204e439087cb03721ec4a6d8f590d7a492cbb08de514f229a45008a6313d2299465689d10bf2047c53e8645150e18a431385bb0db203f404b84f1089a15c405a810309aa15ba09cc8d3115e415451e88d701660d040dd8a7d03f62d1457b8b3f156a2d045a18b190f021fbc09c8f590d4e2fcc2b98b7116122fe45068e0f059e0aa460f86e5044904e62ce88d3115e28f45a287811cfa374c97f8fa914ca299c5358139059e28446a78dc311fa05a20fdc8d320aa235c53e869507c22c6c5788b21163e2c7474787811cfa07d46e98e8725fe29945318a672af209fc50889e9144a370c98781fa87c329f434a88d3115e415451e8a830c8a231c5348a01150e048c1ecc3410f72357c53d8741150109e60078a8911a6415446b82c1016628f453e85af04a209e43d182691eb23ddc1ec83410a8a474a1ecc00f1512234c82a8a3d00260a1c46c82ab8c8a16bc7bb922514ca29a44e88cad140234f42268102850f2d1457b8b3f156a0a1c5a142698f46086c1344279801e2a2412888d3147a37ec54386f704f10a1ea4b8a9a84f30a1c540425185823c7201ec05314fa168c2eb94e511a641544578a3d13d60a9415482ab1eb25d845328cad032e00f42fc8fbb0bba12347ca41979a9e175c13e90bc807b175c02988af147a29f42d194e513d60a945388f5911a65d845338dc314ca)) (q (ReplayFast.packedGroup 6 0x235c51e8f59008902fe54b8b0523962cba00ec2c1179e0072022ca8911a628f482a88d32ec229946a7958314ce370c6f08a87008a011e5a18b41164e1c04b5b4045a50250dc8e58a76803b3d0400e801100022a24022808706820b0a022c01d00220b040008a89017e235c05988d3147a29f406d9055050e1a540228afb1692011c54f40db81f226946cf8184808f2a244698b5320aa47845a84045803a000454488d70166234c06d8a63008a283c4d280f9008e2be45488aff1556247457e4047803a000454480b314fa234c06d8045134a03e406e8a63141e299c6e18a2513d2001c0978a3d002216bc0238a8b15462a7454d884102c62a843f79283020a0e3c0fa81e925fd03e638e82c6808b299c6e18a63144a004416080bf0166230c02288230e3a061416340dd85820ed41b3810b0655036e8849760808f00740008a890166011c38e8fe3134a0b1a023c0011512235c05988d305825d845318a6714d628946e188fd008a0e0c023838107a232bc19a904c808f0b04bb94045a9ca004416080bf11ae234c4618e47028d0076160814d1145001e54488d30a9a247c5a4878915390006000801d0de60cfc62784fd07e60b0400388a30e225b2c526400782923a2c1c094c30756001a00ec00111ba000419f8c4f008a011c4578a7d02024554324801d01b61fdc71e40db85823c2465495aa803b0cfc62783f3081622bc16082fb069a0e3403185a31e12007452888b7070639ecb6594768003011406d850d01b622bc023804514fa0044160834d01ba00043048771018a1a5453e87f70212298c46394ff01f22a12084cc431d0903e653e86491c0a294460f8e7d15050316a7287f7167e2d0c5a08a9b002f1e1406240018fee22bc53e800114ca298c6a78c431d0a09c42b1815706760a32000c4dd0fee22bc53e85af118e232c13883d10c9222cc0008a5700f632b400b833b051a067409e80b58bfe29ea00bca7d0c92231c05a93bb23d617e400b400189ba1fdc17d8c4b064a0d040ab8a51183e231c000827081bb036c0228047115e00441608f0901f237ec38e80dd0f8204242368f5b0a721ff435e84ad02620de41bd82112d9647e2098c3ff07fa05ba084c0dd002203e445782c11e12011402381e50212173410793dd0a7614d41ff83fd0d7a12b40b74109915e011c07c81e501ba1f0400881311bf61c741608f0901b6011430486bd095a00540cf85d321ba1cfc056837f07fe00d43f087dd0211067e008860900460b04784853b0a6a171c0cf960711520b0493d83250f6e39c41b9888d0fcd067e8fe8085015a05bea10963481bb004407c88af1bf61c741608f09008e011453e816f09ba067c0f28ef90bf207f400a82130ba61a2c06e80e92c0e0dec03d83d11822232c09c8b26842700441608f092cca56dc012927b04160a4c3db82df03e107f600888a91df10796008828d0c2a1ed4a218bd6833f004407c88af02620b0478480db008e11dcb20828d287e1854a21820f07fe0ff4a1080350b1613b444b93d324920a620b7c01105823c240228047115e0b743fe83e28263036c07c801105823c24457804714fa1fb440b8eb502ae294460f813105ba489c1f1413185823c2426e91091196228c00683d10fae0e0207cc0db008e22bc008833b051a37ec00882c11e120114023871d2e1238ac4c6940b0d7a12b493a80f9010a0744a1085050213161c2b740f98582312c1b3960681b71bcc457804711c2011c53f8a7d0d2a1924022801101f2042406d40f994fa192400887a90262182464880f914c6310c0b5c58f14dd03e63d48c9114fa1a543248011008a005c07c413194fa1a5400887a9008a0b04098833b192249cc2fc927b00f628548fe82f3075e49d441784730ba614ec09c88c7119620e41e888970d9e09746c8413994ca32b48f58a7a8263011453e86950c92036e5378a75087a04c205acaf3165663545588d7d16e90116128804714fa004405a804501b6480c19f83f309fa23746278a6100f63374547905502721dbc0ae8b45167e2d0c8c08a0d1772283c60f8a2314b228d491291ab1166559c43f8b2703e6190c261838304e6203c90b85ce82bb33747428a5714b22a1c5088dc308225e64ac68aad123a2a4a09ccc3f147e22b206dc2c1176629f402380b5008a22bc0ab8a510022036c36485af05f60d3409c84dd14fe00064ce8c1f176219240008af30b460072000ca6f0c9205bc6948a9d16522d2c2d1800082af3a1445a8ab507322bda09cc01105821824107879d002230fc1ff83fd062a098c01a40db915e011c4704045808e22bc02282fd11c1011e53e80110c26237c02381390dda236c0ab8af9016a2a745a6815d067629844f381751652036c52f415d969a1bb454e8af9050202d453e8011156e2dd452c8a511b86307c5478b4b20aa0574b69944313cd05765a68a9d15f20a045a590552da630ac66e811303c9055e00886130f2e32443768b348273004446f861314fa057c09c87cb11b606646f0815715562ae483c8abd15161bcc14093c9157621fc3d389f082af004430987cb067632443988dfa8273011c54040c5941605c205cc8db105605d205aca8f0fed011e05c80b5008e1c8400888df0c2622bc160887108ae2004062943f0dda2c3402f93190f1a376c50993f5027253948998c1f045904e61608f091156) (q (ReplayFast.packedGroup 6 0x3a64b1687150161031604980c38c123f2a05ec8df0d7902c646e92c680330aec7848019074e5c24abe40a78c261bd200cc2bb1e12000465496831f1a5c24b038111003246ec053820b06ca4832053c9d30fce503c93a40198fc2274c93a85350a66174a008c00100160064203801104ce274c93a850b27d50066c1381d70a2219c4a0b8641285a082c5ec837f11426242008cca903862a2400583d10002089c20391bb003218ec31f85131d3258b438a8011008b057c46d8dda802332a40e1800b00021b0c4bf86090021006665481c3151200043218669282e5fdcb168ba30e2a0e0c2ec88b7040a29443188c1f1196137430485ef252e004606b834b051900061608011000200647848219110a329433981bf258d006600080110582014c053833b067e011439f8019223e505ca5740198002014c1608011114602c400c80a7067e0cec022873f131a47f4195814d2b32110c45485d0808b029c19d800100a62a2400c80b105820044451800b07a20ff401a804521ba03fc4c684dd018622a42e7404580a62a2411891630c8619a426e80bc803302c4053833f067600040298a8905820044451800b00da1c4c386871112ce566402283d107fa0064a6880352a8a29448b191fb14e9011638887132b3236447868a26803300040298a89002201b416088a30e1a011405880a70676259c38887132b32002c1e883fd062e534401a960714a2458c2e596650c8620bc45b8e1f07060062058c0a728860cfc19d800100a60b0400888a30c2a0acc00f862d01621c4c38686d30f5e566439f8a0707fa08c2058c0a70162229c06d40b18002014c54480a700220cec30a82b3003e02c499580ff0582228c2e786430412296451485d1089a05440a68f41025e1fdc10e80450dee002c1a6838129e60cac1bc91fd0bde0e0c11d93bd018a11fc5e980351072091c2f286a10d3e2da44ae81ff0f9a2d445a58aa10f0a383a06dc00100a62a24053801106761854159801f01624cac07f85cf0c8608245288c1f28860f44a3f83171ea217c426e88ca8163029c19d80110c2a0004159801f0c5a510c16088a300161c7cacc87a3223e0ff418b80352c0e458c2e59348814f011400080530582004445180a7148e185453088ad05661ed4011882d12a20a341f984fd285a0efa053c0450582000400888a3014e182461f898724be174477a94170162036c223876714360b9444a932a81b70044000800b20ba51041fe8cb681631c4c3868a2a814f004400082c1114602c402280a70e261c3438884a9009a56dc06d85c52b71036e00082c10022228c38987112b32011402985d30ce219d4a0b97231dbe23844178e1f06360062058c6131aee261c45640a78002014c54484dd05820044451800b014e1c6438b959901620f441fe803522c6030e32180bda1760822058c2c12d223642053c04500020b0400888a3001612a405383d11a1e05349e6871e814f00040298a89008a254c1de84dd0fee0b0400888a30dee53445ed8a0d14a20e0c39487270412055422686431a3e174c86e8ac6808b00040298a890022002c160943f0682074402283d107e602b44568c3f002a17e430984dd11c202f48e994d114a202c4321941714f6284c149911b03e238140bb80a7161502c602283d1002250fc1a08001015a30fc45686130582002c0e88015017a474ca688a0d114611740a68053151213742fc85470dee186c2d79163016256641b38711079a1fdcb5d81550186036c0538b2881b7389439440a79692029c5a540c3833a2c2c58788e917e21cb205ec32123fa07b4b6840ad8f621edc3d282e4808b047c1a0800105820044451800b1a420c946c89599088e41748fe401d81d20f3a000c0011512234c05988d7008a004400e8a8f20aa1b2453a8a6d150e2a148f08a80810b1a542d1922514d2277c313862914023eec36d86d901863e0c28e908a803b011400e80011512234c51e8a7d00220b0406d86091eb202f40428643118238e41058eb306fe0f4404b955f14c627a45898628810b00440008a890582007402280db0c1202f478480dd1146021495288c32cca1cdc2e940858022036c3048001151228f400e804501ba0b0405e8f09095a229445480150d7a17e45d380f924f601ec8fe80852b6e0d0c05680350ba620e428285390add03e646b80b311a6047c0fd40bd80220b0445180b311a61c7c05e83cd076a62ca06dc04500022a2400882c1003a228c06d808701f21c7c05e948c81f3004406d8001151228f400e804501ba0b0445180f90d024a645e240f980220b047848341115a1dfc08f808701ba228c37b88d30b9e1734b3295b7254a47e422e83d106ca061caaf8bd114ca20e454c40db80022a2451e801d008a037400888d70166234c1608181176203e478480db020638e42e7805b21ba5994adb80ad254a47e41c183d12abe29944b88a6f1502350c53640f980220b0445180b30e3e110c9ee80bd0b99037600882c11146235c05988d3287e18540c08393003e036c316871e81b70ecc411820b048a159c14f404580022a2400882c1114602cc3868045138e291c30a87af15b101160008a8911a60b04008801d194a4154451870d0dee235c51e8a2b1eb21af402297610682047c3d88a65002a353ca2f8a85030e2a0c68d8765113e0e82022c00115120b04451870d194a) (ReplayFast.packedGroup 6 0x5c842fc88a914ca079c65680071d42026a025c0f90fb21fb40588037174a0aec0088f49020a00045388a89017a3bbc4a684a300960ec40938dda817b2a2402d87ed114229f45388f3901ce037c08580bd022b243c579410b91b6224408540bd88fe10fc2b4855d0b9a029c2fc8ea11d2e055a058c0f9006e0dd45d282bb114200447a481050422000446b88df0d7a02c42f580bd0b924c3401080df022e00d428787e3129a128c02588dd1dd1026e5588b2b16522a5c04d8812817b000401b88a100223d2407c820b020a2e9446f85eb0d7a0dd410880bd0ba604543f185090a1e00949c18034822b00447a480bd0ba6190c0008037114203e41058105174a237c05885eb0c2a17e435e88d7151213741ba8a7d04221fb43ec8543129a00940718117006a128c53d85a31b9653ba05ec037017a2e92058c8d70162173477c85430a6a1f8a05ec8d701632374777403780223d2407c81050422082c0008f091146329438a87e1022a0dec0588037115617342e7828f253214e4adb897f095a04b43e08427017a047a096c0111e92228c38a800101623c2407c820b006e0a3c4bf84ad0b9e56dcb328ca50b9a4a6429c81150fc2041410888d511ae1af4096811f8ade045c01a403780223d24058811506f603e400088a30e2a39bc3f086f7194a041453e821114e218243098615002a00dc46980b311ae487c7468ab31152079cb90867d14ca0a94589896a806f184c3048a8909ba00447a480f9020a29f4451871500023c2408a8ca514e200dcb0397091112102c06988dd0719034e309813514dd00de3098609151213740088f4901f2041453e88a30e2a000430a85f91e12045437b8037194a29c403d809301da034c5be811f0c92466c55a82a50261034e0008a71027a168c2ef813118222774157830107ba0fb4ba48a1d15f22bbc3c180d2827b2bcc5938139196502c6008811506f60e0c7a48f0901f2041453e820b0c8603a471c8025151214fc05896070186174403d85f902fe22da08fca8909ba000453e801114e2102c5be88dd023d04c62d198d70bbd047e8aa838d1bb60a944d540b181f200441058e39022a228c38a8ca51e125c240588888822b03e40088f4911461c543f08f09020a0844105800d009e3a7401280350186047c9fa853f0a76174430a8114823f00447a488a30e2a3c2402780f90416003401280c304223a7401a87e1020a173c2e986130c2a14e408ac4ad02171af42b741058422082c00597cd282e00d42b291632b360dd478440f980223d2407c8101114231945d241019e1256641c040f980223d2407c810102073c240278380820303e400882bb174a4c3486e8ae081f3040407c85430a6a1f9a07cc011020248a407c88d7285a1a2c1bc8c990c262e9475a8eef0ba104062e785d30c2a2ef45e840f9804a03e4b168eb713463bbc2e985d10c261a2a07cc011004a508c45087150e1e3acc08080d7808a1a2a008c00100220dc41b9810d1e1232a4acc804f001a329406b91bb020203e45bf8681044e1fd207cc00101ae089c07c41018b9e174c30a8bd081f3035c000801106e60dc47848ca92b32013c006810d2376040c54488a30e2a32941b38a7101f21f9c3f6940f004a090417b80451bb6040409341039d6a1f9c11380f98a2a1b4429a85d281af00441b88ca911461c5437b8f092b3229f4652800d2d96013c1b383d1000229c446b98272afa035c46e80dd9bb602141c640d78c1238344c680c327821a2a042c2a5252500466548010803312048aa40118032000406b80dd1e121c6c1b780110c12100c8dd87eb0882111477a86df0ba1004606e8f0906de0d8c151871b01ae00640088a7d07a20004538834d01f2234c46a8f59150e089c4658a6314ce29ac4f48dc311fa4df40428643117a38e4aae87e50fd2493401a883910de13c422280ed052a189c31585a30b5624f45938b2915e60cbc19c8945030e02943bc89330efe1e943d192f10c6d021646a80011196299c6e18a6313d229944be89711e120a8c38d842d14e20d3495288c321a6007c3f680eb00b6561453f8a81020629bc16c82db045604143f58839010a17e41c98ea314ed02160428a7a820b13c4589862682070304075805b2b0a29fc540830b14de191c16c920105b608ac48588eb00fa29ea07cc0dd1e120dbc38d80d70032004453e83d100022a2408187eb0fd220e48dd87ed110e00c4083811501f2063c5318c432c06190c2e6846308ce164c053815682070374784836f0e36035c00c801114fa0f442208ce301f32a241a685f90c26137485d81570fda29fc3f2864914de20e453d88450109037606b801907a22e94b1680dd0fc20dfc08180f9070658b438a800114e2234c46a8ba7118214ccaaf85d32b0a299402d8a6f12e24b8a081cba52c5a03743f0837f01f22e9c460853324bd037606e962d174a035c000822701f20b5471c8103006a04449e7966516fe4a941b287e68207099c2c88ba90fcd03e606b8001044e58b438a8e99174a006400883d11512011407c8609080609da07cca7d09ba29fc85d864902d501160228a8881bb58b438a8ba501ae00441e8800110721f748dd837f1ef20e0c4698a8911b629f453f8649260d035e06b88d71512609c0088a7d1e121c6c287836f0fd61fa43e4883910ba1fb4025848101b7237c8aa40d791ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3d1c43e404b950e25c453e859d12d662b45418a7d0e0a1be457c8b3f27ae0f741b0832f1aae18a48e480410ea20d42022c42d14fa29c47ac8045006e0a947768aaf15622ad455c874115790116538802108fe12647df81b302d23a841ee89dd15e226dc90340379eb2492c53897211eee5614532897d195a2a0c53d89050bbe41f45e64011801a00ac53e800114e222f446b881b16fe2ea405988d3137e27943f584f1088a228c151801106fa025c05495e5006a492c7ac82470c5e27b44f48cad12d6298c543869311965d94659884707de2bc45798af716d241c403e907280230dc40088009820e0022010d1a90ee900460958009801203aa006c021006e20e40088ca90122012c5d28e992c5a003402795990e2a1f741bc809b017a23549fa83a92846011205ec64307063d6405e868102f502f65d3868a813700dc654809100963a74a10962d0e2a3a6404d80b3258d026e654804b0122013cb1685cf0c2a00540109599006e3a743098f590ba6113453e8011174a1f741bc80010e2a508437b8e99107229c4a09809b11ae22a4452818f1506178453288bb262e2a1c4da8a9b152e3704549409b951203741c683dd01a5012e04880111e121c6c1ba804b0fd2110404d922921b5026e0488f0906ea1c6c02587e9088213c465480df0576025c04d83b914fa008401b88390c863d643159263118d026e0488f0906ea1c6c02587e908820aec30985f4809702447848375004200dc41c801100021fb4025922916fe02f406c88df013503665448643013603fc9d483c72c0502f600880911e120dd402592290205026e544864309ba4ea2025cf090576024402585d301b24c32025cf090576119c231846b00962dfc75a8025047a026c98685ce81373c24048836b0022184c73588a91395012e01b87d30fda02441ba8021107200448a6804b0152184ca108f59118e299c6e18a7f150229dc7518a86812300dc008812d1e120aec04887d506fa090c2ec8ba90136119c2358887106d026e4a585d28123004401b812d1e1232a404880e301ca17442e9809b0c2602f2072c46701f2009205ec6150bf2037c53e802109ba000438d85eb1e120aec01b88390022190c2e2868b11da2eb42849699129a11fc05e8119118e29945348cad14023a8436d8b2681c7004401b812d0122049206fc1051725026e4608e3904160df2048c011006e04b478482bb0e3632a40108839000229c4048805b01ca039c06f837d0492230c2f582110fbe2a2404d846308d6172405e80d7006a045c34788df118e5614532897114de4b9453a40d78ada158437a40bd89ba20e435e8117284200d443288c715060e3443191b08137004401b812d1e1200844a68ef50ad6184c08f80348123004401b812d012211043ef92290ba502460108001002200dc096871b012217ac30985f919521fa40828a7d1e120da4b4c88390d7a3d6404d88c301d62a2408c88c7017a29a204dc5c501c6253408b8be8812332a40088037025a1c6c3f481052d32007c01088391dea173c09084630c8638e49fa80e309ba024435e8117284200d443288c7071a455442691b0812300840008090804300dc00880011952026c010800d025900863048ef50042042a04dc09b195200dc00880d7004a030c0808127025b2e946b3962c824f035c01280c3024b3c24081c2bb261904060278f090e361424bb640d7813632a430480110416035c2e68e0d020603e64508ba5088258da06bc0110c12026c07c83b30416008c00080d7223e22845d2963717261114092868a81af0044304809b01f20ea41d983ad0416008c654836b1e1232940808bbb01ad03e6105837906fa22845d2963717261114405409b8c1200dc00887d101621f548a796832c5a0df4025802516fe3ad48ad8909013643742e8409b8c12118c21f81750bde18cc476404b803e48a45164037800203e4105803711422e940258609013602c40128ef50217118c235843f04dd02c62a18fd481371f8c5b385091dea0092025c0f9006e0dd45d288a100223d2408282110416000402587e316ce14242878025006a3bd430985eb0d7a045c07180df0ba5012e01b8ba5013610fc07c8211009600d40588375114200447a481050002042c2e985cd0c2617ac521811e821700dc07c8211009600d41ba88a100223d24082820b00024fd42a181270049026e07c8211009600d43ec87ed016200dc1ba8369174a0aec45080111e92041410580011f424de42318467004a026c544845102164fd4093c0e30bd6047a085ca7d0bd6042c46d85cf01be047e35e8116821717e430985c909ba03ac08c815714b602f65008c6d14fd026e01b8ba501f21f647d0820b26f2119c0128463089a084402580350fda02c41ba8369057622840088f49020a000453888d311aa0d3c55986bd0bd6005408b80df0b9e22a445281c5264e2a1c48d972114ca28449b2404b80961fb40588037174a03e4105800114e2026c21f85d30c8638e49fa8a8909ba4e9c53a409b81f21f6401b8ba5114200447a481051f424de42318467013622bc085845081372a2451e88d30d7a578a025c0f90fb202c401b837506d22e9415d88a100223d240828a7d0422082c000805b009622bc46988d5069e206c410829d15661af433b809b26f215bc2318598813729c423f8495087e128c00a85cd1cde) (ReplayFast.packedGroup 6 0x2a2403488e0805f019c004802f016649bc0ee8bdd22fa2a242fc86090c261fdc03a84dd14fe29f40848649150e27ec042402f8f4a019c004802f0816237c46b834911ba30fc53091af002a027438690531d8a029445181f7059102960048a8909ba41544638a63188629f40528b2d165e466c6d140a58002034c538409d80ce00bc3d28349187e000400488d71512237c26e88dd20aa231c5318c43235e102c5388075041229f4069919a805f019c0048001013a00bc052882b0a7a2ccc6f88c170626228440880750dc25b2c062866b1c1a16443718892814b019c30487a50012000400a80a511b605d41ea870d034a05b405882351065029603387a50c12000447080bb0e1a0e2c0d4902f1df1025e3048f52810b1fcc36c402f813a019c00095850f4a002453880970c26236c82a80a5031e29944be802f0e1a2ccc0b680151f363ae40608234805f000404b800900ce236c82a80a5031e298c5128c4314fa184c04e8a8914e21fdc10488b50c860e0c01786f71142173c02d90dd111204541bf83d103e602143e68aba805f000404b800900ce236c82a80a5031e298c621809d15121fdc45a83830412190c532897d0c2656143d28a710b9e173486e802f279602f421f8f0501ae1d82017c02f1c2e03060c38f7d120902f63d280bd0066031a05ec8db0f4a00240008e17006a101c0d08757042e008c23b40a580ce00240368074812f02740338009012e002c03a88e1205e1c3468c88a3206a2e9204bc0a5013a00240008a71151229f43fb8157012e295a054ca5712fa0004ac28a71217624141528ed6814b29f4033800114e2027454484dd0f4a00243868b33014a0e2c17180a9030e29fcac28a7714de0a9419c8afd15e617fc19c8af30c9224144bd8687135502a6599870d24123e944438d9c814b238404ec067000256143d2800914e2234c029808720aa063c532897d14de0a94482818701361c345998f970f360bfc00a95a31e5e22a465d409b800229c400488d320aa014c0c78a65012f29bc1528a7d150229ec048c5a3281a25aa041d05515022a1c5428a770df61fbc3c690fd124101e65248b2680cf29e40078a8911ae29d453c800f147a29fc01bc02b001e2a24059800114e229f42ce834d0c8a1a5401b404b813a1bec022c625141901063d188dd111d003602b8a3c801300240068a3c80432bc4557832f086e251401c806727ca020a006c00f001a29e2004c009001a0be2004c00d005600840008a71008232a400488d70166234c022807911860ba404d8a6514d2280404888a32c5a0a8c04b91ff0095025e01588d301662a1c4be800114e20d3433e809715e2195c57b8afb1ab625ac57786f915ae246a04bca7d00624c7c2ce930928b502464be8a7d0dee1c5433e82a512d6167432b890128b501e6022800d004200040208ca90012235c05988d3076a0244052962d0e2a5c8453189e914ca00ac53e8079012e073c53c407992fa2e9400080792c0e01ec9168a75000229c41ee836108aa10da052cba70e3614246cc88a281232e9c1d98383008a00340108001008232a400488d70166234c0be809b01223a6423490c681375c84463871523fe20e4b1681b128f50246015800114e20d345328a6b12e223f4543809115562a4457c82a50662293a048ca7d07ba488c20982811516515401840459952008400488d70166234c006802b14fa0004538836d0d2a2ad457b804511860ba454d872f16821c548ff962d009706c4252835f114a072a022c00114e2235c006802b14fa1a5457b83dd01662ad419782a50d4e1a94469836d21460e0c5d3851b008a23245328a6b12e223f48108968808b0ed4469800d0056012a020c0210bae002446b80b311a600340158a7d000229c4321804111860e0c1da8ba70a360f7402288cb1192012e41c82390e2a228c1b48eb6808b01041ee8a6514d625c44be88fd008a2c6455a922d0ca20a9419791c9066e1052022ca6b11fa29944be897107ba192c3228aaf086e0a9419791c905b20f7c5cc892d14950086006802b175e0082020caf10c8a2bda010c021001a235c059802b249629f40008a71069a29d401bca6f00630a941978cb306c209d46ab8a6514c604ec4b889e90c52189c02080f7087623ac49b80ef06ee0292010c00d00563d62008c74f14fa00dc7c98a632e4100266548ba916fe02f4060881b0fda02cc469800d005629f40008a7111ae03641518ba5001200440198045013607bc25086a707de198c01097210c1e29945318a6714d617cc4be89e91b8623f403d804b086d002606c8ba5085a0a8c006802b14fa000453888d716fe030440d8ba90fda02cc46988390fa61f5401889e5001202a47bc80912a221a9c23f88c714ca298c5338a6b1a9e27a46e188fd150e012c8688b1a81531294891866326f10026000800d0056234c05988d701b22e9421680310faa0a8c45e8ba916fe00dc4338035015200241be4031854600c42b6856b10ca544401b40d999522ea45bf88a3017b2284091401196fe030440d87ed195200340088211006a03b4b16809b91ae02cc469802b0002011445182a301221294010409194fa29c404886950472428c7fa8af7168216741ee86f922710246538972114ca298c5338a6b142225f44f48dc311fa2a1c0258b19155e2bc458d8b1d065e06543c081632b4e)) (q (ReplayFast.packedGroup 6 0x3a47e44025806656dc06180252a2a00ccadb80c3004a00fc30485d1174a0004020971b0c1230fc3e2834b11be3352020c6090b9e190c00e8009000229c40438049151233540af88db277606d49e49602807f00ccadb835b002a18242e785d10186008c5d2801d00120004ba3804d0c7208c44518edf22b2107c130873b271500ce0118ba50c120074004800117ee17ccb0385692b5a59942558a4708e21ebc4e3948900660acc5ae826b104e0a0a019d09d11da1a2c0f180b10239008e304801d29b6013cb65835b0ef5007601187ed003a1c34033901d05290076011805d00121fdc54488d70136019c00480230fee2a2400e87ed118601740008609006617443e287a313e500ce0338f410c12007401187ed11861a04004805300ba00042e5803300821f12019c717094a3ccc2f7401d8046019c004801d0fee2a245d386810066229401f925f01863d042338041ace61d9cb16403f8012008c00e87f71512017446b809a80670024011801d0fee2a24033800100ba235c3e2809a805f1fbc550401d80461fb402e802f00ce1c345998797052a1d1c239846b08ca08fc0be942d174e23fc00e8e0c8047008c033805d005e2cd2011c00100461e7401f802f00ce00240208a7d00163d0446e8033008a30fc361847b00ce0004011804114fa002c01f8009005e1e747a088dd0066011461f86c311a62a2426e8be100ba1c5c2c087770b72061c32180a9116501160118001005e237402e834a806700cc3c788a10e2e566433540418046234c54480451166295c3ce803f00da102c031804080db0174017806700120004538834b14de207461f82a501222122031c02311ba0004538805d0046234c54484810d2a01143ce802f00ce00241a58a6f15fa30fc1528a2f1091011630d803f0046234c5448ef100ba192455a802f153605840008a71054a1184020c8dd15ed008e004802300a6011482a803f00ba00bc033800114e23d644638a671b8608dc53e8cdd159a010468e80788047011401f805d005e019c0048a8909ba01b430a87a3012a0acc7a08023003e018c00991190c5a190cadc4095808a00fc54484dd00ba002482a802f000229f403188c70902466c7928ef114ca2ad42d186fb0cdd01b60178cdd008a00fc54484dd001220b402e9055000229c4031864300da29f4020815d00f101b602e802f00ce0024000800b1e8201b42e985b900eb4374592406dab723d6c04a87170f1e149a022c009007e011453e805313fe01b402e802f00ce3d040c0800900a620b400586090002025c86e830d046217ccbbe84a5282e56e42e6406d808a29f401f80090097014c47040458012415401f805d005e00045388045151227fc0ae8cdd16862d1455a8a9b167e4604152804a808b019c02e802f000208dc0049055007e01740178cdd11ae0a1c34a88c7072e2a1a020cabd16ae2cbc5a683cb154500fe04e870d0002019c017805d008201d43bf806d0012236c82a8a3d0c261b1c538803f15161364022404191b605d45308041069500fe04e870d00da002403388db20aa28f430986c700ba00bc0008a7100ea1dfc01f409d8002019c309805d005e0a44036800900ce236c82a8a3d0c261b1c02e802f000229c405c80750efe011401f84d9151500fe01f804594de29f4152809d118e48941ab903b165a2a5c59780451239027615285af14ca298c5088971188622cc3218a812ea21e642268aa11bba175203ac00100ce184c02e802f115a237c1a5406d80ce236c46a80090cd235dc0368f412b2256e441686b10e2e10fc04a826c80bb019c00480b305762a2403a8613013a017453e8fd1227502763f687f70e1a1e5c43c405d8c3600045388075005e019c46f85db0166236c00490550c262a24166834d013a5dd45318a6714d6310c6e188fd00ba4ea432186530caa02ec05e870d0f2e421443c82ed0e9211cc41988b5043a0e8c1ee8a8714da0a0405340bd80ea236c543800114e201d41a68009005e0b340598a8900ce236c46f9055013a5dd45318c4314ce370c9d486530caa02f41ee8a651422017466e861b0c8602ec53588fd144a176c0538d412aea0e5455040bd95fa2be405e8d128177002403a88df11b60004bba8a63188602ec033807511be236c309800100124264386879711560a2407a814a817702cc544973f000201d403388df11b605d45bd8c5f0c26360408792430b9d017600480b300ce01d446f88db00020274bba8a671b86298c621861b005e41543098a89059a0d3411988610f46018c45a86430ca619541c1831d0e3202f405d8b7b00ba0a2470b803509ca460a05eca9115fe464c0ac40bb80ea236c54380b315120024033807511be236c0008a71013a5dd45318c43005e176c3098233116a0e6c1ee80630c860c740978a6b11fa299c6e18a2520aa0d3405382812aea2a848d582b712c6087a053c881082e15c408c80a6813b186c03a806711be236c3098001005e1d3c004868f0d4602745338dc3017608cc43090ab06ae0f1c5968a971d9e2cba05dc07511be236c0049055005e02ec5798a97165e12446a040bb80ce01d446d800107aa4aa40ba409d800201d403388df11b6002482a8613005e004c0c788c902260f545fb860528820f44669817512e63ae43868797075a081c0ea407580ce0aec03a83a7068a077c45140758166) (q (ReplayFast.packedGroup 6 0x243fb88af003a008c5ee826a8047102c0008a7107ba0064532801700ae00243fb8d4f003a000c00a8e730bb6013c82a8de1012a011c66384dd14ee17fc011404f8002002400b87f7003a015c00a8e730576000c0338a77009e102c0008a7107ba0064532801d002e015c00487f7115e29f45418d4f003a236c0008009184e32b4001806d226e635403c406d8f1629b200bc40b000229c41ee801914c6310c5328d4f001e00740018009002e2dd4036809300562c5c58f8b1d162a54d445988b525263a04474865507360ac427b40938012102c0008a7107ba00645318c4316ea005c5328d4f000600740499565156e2f74a8f40938816000453883dd0032298c0048c4316ea01b400b8a651a9e0074001809311b60254a5d96030c86444a04ac6131a9e25f40008a7107ba000c00e800916be08cc5418dad286d024e205800114e20f7400c8a6318862dd4036801714ca353c4578a6f11c201e600e80010006002415d8067028239cc1358cc714ee2a146ba8a8280db003c001801d0012000482a8d7129fe4eec46d8067057609c40848a7d009f002c45194db01261c446504019803a000400180091372345446d84dc802f298c621800f000229c41ee801d0006002445988b501aa0e6c00b802b1ae22c5c58f8b152a6a23a432984fb25261d6c485401794c6310c45a839b116603541c1864316ea28945328d4f115e000453883dd0816000c00c82bb002e17e4309861509ba013c17988e11502019e03887a10ea5013e001801d000229c41968347004601062258a96804732b44be83dd29de2274a5540178efe005c45640198c8600740018009069a4eec55c8abb156e2ac43808dcf222623a455685210912241c8308c62802f00741a38a81222642646f088ab0e260af4038875280070074004800114e2000ca7280230032234c54487f700821824027801715f253fcab28a9d16920f74199877f0322580c4648ae3187e236c3218a65156e3bc47068d4f05d62bac3b24017803a2a0c01180090032007400b9763009e010400188d315121fdc00094e514e2212c0c8878515fa5d7c505833312f6298c1878fef23cd005e02780410012000c00c88d315121fdc011801d29ca018c0338afd002e2a42033c0630032234c54480410c12002400187f7003a000401194e514e20f7497792672c062324474864314ca298c290925f00b228446218a25089a22d4bdf87cd0e5a0354099816480c70074541404f91ba006602786090032002482a8023000600740008a7100c62a2400380b300da019c57d8aab02522a42033c06d00ce000c0049055004600640318a8901660a1c0298a7d003a001c027800114e21a54170867d24ce4ba49a883610fde27dc1cb406d800600240118019003a000447d40638012000c3fb804f0032008c00e94e5000229c403188fa80cf013c00c8023003a002400194e5000229c451e88fb0fee018e2a68556809f00640118003003a0024000804f147a23ec0079742809f00ac53e8019001241540118003003a000453880630b3a003c54480b3009e1c2a031cb21163a2a5458d8af11d1e16da027c02b14fa167400e8023000622bc00380b300320024a72800114e223ec33e869504ea2e7a00cc00920aa008c001801d00321824306860f0056254c46b8a892ad24f540078b2122fe256200cc8d700060074544800f2cae237c001801914fa002c0048001009e018c3ed82b30d725e941d48203304e0de2031c00b009e0074000897f0aaa351c31c404f803a000415d8ba519f617cc24b843f27b9008e001801d00120104043804f004601760c58a7d0033002482a8a890fee007400c402380ba00740018041009e00240438a890fee1824a72800114e223748d6958515764eec0da80232c0623a453e864309e2242431f405d8082021c5448609003a017446e819a80bb01040438a89003a000c02780090fee41540c5801914f9013e0438a8911b605d425988df02be16ca020c04114f101160048b211d1e415458c8b1b003a2c740158a7d16061e0c0228aaf082202cc5444045800229c41528b1b003a2c74581878300122c7c0158a7d29ca0d3482a8b2122fe3a3c43e8a37146a28446a7896b144a3f940b186111d0216ac2cf88ef12c6432a020c009150a00745418003003f0004538800f151228f446b8009005629f42ce801d29ca007c1528fa913d61a54531845b15ed007e0078a89147a235c0598ab5006e2aaa001c003003e00ce007910c803f007c53c402596422c0458c4003803e00ac53e801d0012000453880330082000c51e800f11b62c7c58e9535152a2c846b88de1027e3572001c0410066007c015801d0012000401288d31512000c8518b1f163a2a5458193090f16374a012c02b14fa0074004800114e241546f082f9016629bc54182a5004a2c845ab8aa30b3a465a012ca6f054a3784012859d029d010600f803e8067007c019803f83720be2019cee5065a007c0158a7d003a00240008a71069602cc0b98a8927aa003c58f8b1d152a2c645788d710902428c61689c30ffe1794531889d055e0ac41ce89e909ee189a012cb19163a54d454a8af113aa2c0a00fc609003e11ac2e88ef50e225a0c986401fa9b6007a011c01d000218240048a7100462b8c53a4023a776120455a401f80462e943048009006656dc2e78025003e) (ReplayFast.packedGroup 6 0x2e0048a3d000229cc005801d0d9250440088613227619a412990dd176a5e4c1f4400b8012184c51e800114e61f2ca08800b002329f411491ec8017184c000913b0cd235dc11180d1282900263098a3d000229cc004801114ea002c0e4801f150e0b2c18c93ab15761c3c012913b0cd2034484c88a3028a452a012c2810bae00045398a3d07120f5c53e893d0d4647b453588fd08260cb48429079004a2ae200fc00b14ea00445368a87000229cc51e8613003e32443bf879709c229f435185a315062104012c1af2ded007e0008a73147a0e241eb8a710bb60ab48ba8999132a25f460f9233200a47b43cb870d150a29f402888788017002c53a80110c2600045398a3d150e007c54b8a8b004a009c0d640258c262a5c545805f0f2e1c347669126803f00045398a3d14ea0264537400b8022007c008800114e629d41eb800914e2176c156802515462cbc0059055038e0eec86b402594da184c0008a7314e2334c15680110bb628f453a838922ea25e44ca86ad1656307c3cb870d1b6e1b2c82a401f8c260ae4648833b0115004653a800114e628f40088a8707120f5c00f4011950e29d40048613065a22b43dd800114e60044165886d0bb500460008a73147a0e241eb8cdd02ea0ccc1408a71150229ec400931117b6415435180c914f9002651e88af002200241968a61258d002651e88af00220024530841b000229cc543838907ae23cc56582811692104c89596ec801300045398a3d150e50e40008009067650440088a3d003f29d45368acb1501007651e88af02be376a008c613147a08cc599815f033219f2005c8db0c1a05d4387800919a63ae42c186cb20321e5c4bf88a70ae90026000972c80070bec2ed88d3000229cc156860907ce30e462182fb12fe190cc0c4001803e2374001802b09ba002c00e800100125d845328d4f150e00445a096252bad0046015803d15120024001801d09ba5d845318c43004a299c6e1801116ba3cc2008c03d003a4b1a005c01114ea002c00cc03314f1002e0158019059a004400180090062185400a803d14ea0d2446e80a50016062c0568ec529b6505caf794170ba601d4af6403d80224452018c011221e00ac0088003003a00244578a750692012446e88ad085245541c6877f03a5006600c802b91be007a00cc01911ba007e0088a748033004453a898f0012006473a801f02f2017200fca890012000c00e84dd2ec2298c621801f004b003c004802b163e009458b401f803a000c26e8345003e291c963401f80124154001801d0002007c538402f8c2a01aa00fca6d150637843b140199512003c001801d0012376c5578b5d2a890046031801100122a12008c02f00320044390801e805f00640158a7d0006492c0088721003a00240008a71163e2c7458a8031115e234c0598a3d20aa2c845578b191d1e0a94017842e806300240088a890032007458f802b000635c41829393001a4f52017c4b3003200ac53e80110e422a1c7e68044803300c4004801100c6000453880190f0612249d04019807a006400188d3151200bc26e800900221c843fb800114e20f7453b8bdb17ba033201ec0030032234c544802f09ba002400887210fee018c00e8e1508160004538803d1dba0f7465a8479274e4bac5ed8a650c2a190c32e865f14fa0e641cd8a110b9a113423195b90e5a1c9c097878502c900f6031848900221e0c259802f0012007470a87210816000c0008a711dba0f7465a92c914ca353c849402f91b6006603180110e42102c00e8003001241540178019147a23540af8065071a226c2d94019800629ec00880630e420024017818b150e1e0400c8a7d20aa16bc00e8e150002000c53885a3007a2a2426e804705762f741168c0113ae2aa42b140478b461e04390840b02ae295c52c8a511422353c0cb896b1b8628a4abc899d17fa38042478e81054a4b5c342825500de2aea01ec0110e42102c05980030135006654380110e420024ab480b3102a0004538832f11aa018c00187ef00322cb2017c00920aa018c00e80111c2a1c842058001000629c42a68047007a55a402980b314fa236440a85a3054a23d40178aa2808f07e451e403d803a00442a6800920aa000441d8a8700c6004401e8457151100f6004801d002238540318003000229c42db8a970cf22a842d78053016629f454585a3054a10ba01bc9d9226d00c60018a7a804718543d78a06802f234c17c40118816007400080030012005c5448a3d11a6014c0598f59004600c40088a828063008c00b8a89016628f40008a71054a2abc01b8ab48047000c53d800114e2102c00b8a89147a008c1978063069a00045388009002e2a240298a7d003a000c51e83dd11a6557c5318f59150e168c20580230062190c1528a671b86415400c90c11696444c3c34023816600244698003003a0004aa2867d156e2714889401981660024469840b0006007400087ed00322054aa2867d22261ebc3ca40198fda00240298a7d0b46000c00e800114e20f74469955f14d623f45318a651a9e25f45438f5920aa0d34152923f07b600c40c986431f7a230c1c18413082a00f443d86d52226011a00bc00114e20f74205801914ca298c535897112fa310c47e8057002e29bc1528dc9065e46e491f933b23920c243218193049e059c02c833d1c31005e000801700ae)))) (q (q (ReplayFast.packedGroup 6 0x940048673114e29f4a0893ff0d2a2a0c274847f058a270c5328aa3153a353c4f7401d805e012c469801d010e015478587bb1c56025c61f98492b5900760178a83004a00bc025801d11a601740008347042a0ae47848063193a019602f8a7680c71a3c7ab96492e123ffa02fc841058a299413e8a7a80bb000400a802f001239cca088a772abe29945438a8310822582028d143004900760008a730096234c01780250012365c2ed9411001629dc2748b312a020074a81404b805e00244708033009600ac001404b94f600045398a89005e002426e88e1002a012c169803320be17e40288a691402298c4c28c4314ca009453a83d700ba29c453b82ad0aee40e48618b99150632b4244884f0bc6215442b807f16d101760008a7315120e24017800909ba238400a804b05a600cc82f85f900a2298c62187b7215a00944358957270e306c32187ed14fa51a4ad685d327be548423b4051805e0004539911d1e2e232c57d8af315de2be41e884890f06312c97c807b030e48542f1404b801213740178d970015011e0128a7d005e2a0c5328cad14f6011689b8a7680170004a0885db001500ce000802f00120cb41a3833b0006504426e800b8016354c78b402f806600bc022805d1072234c82a87151882015402887a500962294453804714fa00942d8800114e61a5453c86450b3a02144fe89fb13f227444f48c1f0b7a189c789805b09e229c4ae7942f0fd5017641c88d320aa1c541ae94a8808b00bc019804503721e5c38683c51e39011601988d3008a2a1a028c609010e234c3758a0310da025c65884a52b59012e64e8032808f2b9c0294045808a00bc01988d3004a1bac0238a7914ee2a040e68a84808f00bc01988d30dd6005402280250b6200045398715008e0d1c3d2821b237a228c538945f24a62de40c384a5052e2994534897d140229e49d7807b0bee30d43478a7d0c8a0212023c02f0066234c3758045004a16c40008a7315ce29f434a8a790c8a021402589f8808b00bc01988d3010e18243758047008a1c542a588a319621dbc1e24047800229cc019802f010e234c375802500a629f434a80471466012e60f8cff14e9011e66e86670c6d00f613d808c806700cc02c402f94f600f417c85d7007a0024469804b0f2e1c349b0805d0c3232341e1804705e200ba025c8d3150e00f453c803d00a21e8c02e84b30bae00247bb88d3000229cc0258a7d2496009434d874f0c8a2a0402f926b002613544c581bd08a647dc4638a7114ea01f4531899b24ba27a4249405f809629f42eb803d00123ddc92580250c8a1e8c469869b0bae002422982ab044a177202ec8d3008e22b2028c5d7007a00247bb804b14fa009434d8a790c8a021411789fc809700f415080250d360004539805d00a2392c0258a8680bb00f4150805980122382028c54b00a5012e5348a0114c626145328cad0bae00f40048f770c36009434d800114e629c453c8a75001e166c813923d24762a244cd807d063e014c37b8a810f2e0f22023c009004a1a6c2eb800114e60cb41a3833b1eee29c4a088e4b055a140c5328a6914d629e403f89d112fa32b450088fd0b36410c53a8a8714da032c4cd923d031245d421c838710e500f601e80470012000402587151406228c929804f0ce62382027c51321da060a025c0090095011e000802514e629f4023804f14e200f402c81dd0f2e2ccc0f08a89150e29dc1cf8a0511fa01445364059809e29c453e85a30002009434d8a73282233345328a6314ce29a465689e91b8628045438a8121ee29d402c8a770bfe3f74242869d106901660278a71004a00045398ccd14ca29ac47e897d008e1c545ee87a30bb646840c64051a64a29d2027c0470e2a175c15c88690e45011e53e8025008e17e42ff926f14ea2a145368a77007a29845998a8706762a0402c8a70808f011c03d805128c6013a028ca7d0b46009434d800114e629c453a8a85007a2a1c02e8a8900be2a04028805914d9017e3cb870d0782228c181925305ce11ac66f405d855a0e243f88649014622e202cc00114e60ab443887ef20aa39440488a3680a300045398a71055a00948be8bdd0105011e53e802523d632b4532804722fa41549124047808e013e15c8f1d10d9011e53e802523d627844c0800114e629c42ed828514e90116304871506be52a201ec8d3006701a454440318572308450a927a80570024043860920bd00960048a7e803f000c5438a7514da2a0c0008a7314ee007642093e68023000453982ad132a1ab460f801b2585000e4698a8900ae00443d4800114e630fc0048faf0676000a008c8d31512003c53c8a8311a600444a98003003a05c46cb8a84803b254c5448e2b0fee53945058a808007000c53840118012003600095328013003446d8008801700045398a71055a52aa004c613000229cc51e800900160044b78801d0f961ec4538941126f6561453d86ad1872310c0138aab1e9a09cc00f8015004a1c341ea816d034a08d40f593f504450096004800b002228f40008a730c2600743e5937b282229c4ac28a7b1872009cb788c43115e01dc873401f915e03ec873401d8012002c00886130002007436491af0f4a29c4a08937b065a29ec0ba849f15d220e446840118c2628f4457926f17ba2d7c0ba838c801728f445786130012002c5af926f258d) (ReplayFast.packedGroup 6 0x2b0444c86fd0dfe200c4028b8d1851007e006821b005616bc134800f1512005c3cb835314fa2a1c00b800f151200042d7883120aa1e5c0018a6f004a19142ce8003176200045398a750b5e16c400f8a3714ee472c536402b94f200bc0198341001a00ac53c4033800600045398031108229d41eb8a6f1b6e3ee45c34031802e2a1a006c00d001200045398031003629f49258007054e005c0128f5914f25ba4541864514ca25ac37c8f7f14f500c6018800d00121864376800a806300340188a7d14f2003c54480531052002a018c00d004a09fc0068a79001a015c54480091eee186c0008a730f46001c1538017004a3d645438a7514f60f5c12c88cb02d24a4c2ad896e803f0e1415389d112e216ec0a18fc505ad003600b8a87005e002c00f943f002e000c0128009000200340188a7d00a619cc1888a770402017a018c001002e009434a8064803f50fc00a801e805f002ca1f80151506007e1a0801700061e942c686c8803b2a9453d4017800600240008a731f5e234c544800f14f2005c3ce8003003a0704364401d8002234c54480890039005e4698a890006005c005800d003a18240cd8a6e803b000c004800114e6137453786bf1c950036004800315121dc430484dd14de000453980f314e9002e00480030019001e5378003805e001c001834700160074018802b00dd00760058003005e00240008a7311a646b40ec8a890986006c0078af121464e12005c003000e0054005802f001200045398051003a234c8d68a890c320b4c3fb938714e90076005802f0002000c02896df14ca32b400e8007004a002400f8a7d14ee02d453d92e1150500c60018347000e00543d8927304bd007e1a38043042a062a00ec003000e007454488d300b900760178003000e0054739800b0012000453984dd0fee00749c38af2803b0004539802f14e22a0c0058003000e005473987f7001229dc26e8489003a2bf457c878328224b2200ec8af07a60e245104003803a2a24004802f000e007c00184dd0016000403196df00662a0c15c8a6514c6353c5428031192217e4022804129da1fea022c02f0016001c00e8a89003e000c004803300c60ae400084dd2dbe298c5328d4f150a00c4541884b008e010c55f92f7030e0ef460592f910ee019c21191fd05a24f7c9c494012a42145c31e40318efe1ea497b951e803f016400ec02f15060094005805314fa1a54003802f11a641540008a7314ea5ba45328a67195a370c00f8045017d001e0038031003a0cec52382f911a601aa018c0070f5e0d1c5ee82f102f2287c17c401d800e00bc00e88d304d60be200ec013000e007412680ae803b00245ae80ae800f00bc541802f00165394012800114e6012c53e80310b5e003c322859d1512234c82a801d06760ae402a8327000e3d0c097931525f20f440888405048e1a54162939514c60ad471f89e9039e189c05084350aa22daa02ac00f1512234c53e802507b22a1a00ec00b009629f4018800f1512234c82a859d005e5394004800114e629c4156896b14ca00741a38bf30d3100760258a7d006216740058a71005e53940008a73055a248450e800f15120074536404b801600bc004800114e6010c0298bdd0c2a2a2414687f7065a0cec538941100c60ab461c8a851886212c0e392cd129100c6025805514f21854648877f0f6a002c82a833b0c3600bca7280250012000434a82c514ca353c3af875d030e11fc60592f905a204443609441011e00c202ac04b05720cec30d800b005e00240008a7317ba31845f98b1f15e22c6c17c85f9162a3d8c4698d711f761fec59083d727da01ec3aa8e628097012c5ee8a788097186c017806c803b539445788d320aa001c6ae400b803a29e402a802f003a006c005804b05f201a4538800114e629f42ce80770bf231845418a811e4629b437c8f8a80ef00bc00e801b14fa0154005804b05f201a42ce80250c8a00045398a71055a504434a899b1672232c4978a6514d227444be8a010b7a16ec2cb80f10ab600e42198bc915050156017801d0036002c02582f900d229c453e8009000229cc1968a790bb616745f98f590102266a005c00114e6012c53882ad005e007400d800900ea005400e802f0036012c17c800900aa39cc7ac800a80eb29f45768a828097007400b804b005e00742c1806f803629f4012827f004a006c53e8695001216c40008a7300de0b145328a6913a22804042852a80df2bc459086f10f7d012e15c8001005e007400d8a7d004a002417c88d30096492c7bb80691c563d641628a6513a2353c037807b185e312c0c381a3080a043445193cf00b601d453d85bd163a2c844c98b1a80eb29f432293d7163a3964590406f9eee04e2034c0010f5e2f7a025c02f06762fcc7728e2a803b01a4017801d17ba012c031c00909ba002a025c01d0c2a2f74017800114e618d40348a710bb6018c02582ad11a62a24a088c39188601b47848f0b11565c2414594170ba22064486807514ca25f403797f480eb1ed40008a731e2e3934347883922e25102037c2ad176e255c548406d800250445398a71055a176c0128a7d0d2a2a0c78b8b6514d901a600e863517ba00bc715404b803a18540258063a4a639b424b8bbf1819012e00e86151e160c745ee8f092e12308402c800114e629c4156801d17ba176c0098615005e)) (q (ReplayFast.packedGroup 6 0x237c53f88410f162a242948a7b0016003453e88c70902299453188071a9e3d7c00b40118e9e000c46b801b003200140018a6d000e4b1a005c01b0032001400992c6800f1ec425740058006235c54480570016001c002800300461b2446b88df14e20044544401b91ba000a00acebb1a39002e00380090966000c0008a7311ba05d40058a89010e3eba005c005000e000453980090966000c46e8175115e3ebc00188dd0f4a06da003c005000600043cb88df11ba001c00188d71512001400484b311be0004539801114e20054593800b2269005600280030f2e1c3400484b311be235c544801114e20cfc84285f909ba237400a800114e6006c5588b2f004e15f451a89310c86466c4628843165a1acc165401b800a000c00484b311be235c544801114e20cfc84285f911ba0004539800b05960724543885f0afa2aec0178a7d06524cc2008c4dd000229cc1148f12800b000c46e8005000200ac008802d14fe0094014801b136618c499a401b802200b40028001003629fc010800311ae2a2400484b314e6376c011802714c602dcb5f402d800a00ac00484dd005a00c45588ab90a522af2018c00311ae2a24004840b000229cc01389fb14c6096c75396bf005e0e3454390ff0afa207c489893b0bfe3e3a017c00101a202ac9a29128805b000c46b8a89000229cc8008ab50d7e231a015c00f0006235c54480090966000453986c7004200acbb086bf2a8900ae002801b001212cc304802505ca413c9ee4025800a1b1c00d8001000d008600286c70036000434784dd0052001e039972c800b001453c800311ae001c2fc800300422a2446e800f14fa192434a8009000229cc012802b0afa14a44988ab0805700240008a73157a2cbc0138036800f29f4007869500420024001800114e6235c46e8a890c920094015824b226e001c55e402b800600041c680492bb9009653e800f0c9200240008a7315722cac5a9802713f6463a010c00f0006182446b88dd0d8e000453992c700923eba007c01114fd00160078a3d14fe29f432280090d2a00140078d0480330064001401191be000a004c01f1512015c0048a770022000c46e802111ae237c5ae92c68047000c000972680431f0c00140118006237400080110c2a000c46e801f0006267c1c6401f91ae000a00bc64913d2310c0008a731ffa40e44858c1b0b5218a41aa8f93013d004e3048003068a0bd40388c3f0e66329c026400d80061a3c34a873514f900260048a770006000446e800d00230044530400d8006237430a800d000200461a283492e5900360018a4511ae036a005c003067e23742eb86ed0f4a069c10685f9002a33e40ed81530842496c0d58a7c8013000c0048a7711ae000c46e80130d8e175c0058023258d002e001800114e629841a28fae8013000c1a4842914ed000e0018a74800f009c4ec4003801a29c40008a7307a60044012800314ca033a001c01114f6001c00b800d14e20cbc0008a73070a25c4704815b07a625f4001937b05b200e48c48025001606ec00880090d3633345318a6b11fa251401085af1f22169437e8f88802f2a0400b801114f5005e0068a71004a001c197800114e60e141e9800b03760044001937b00121a6c666850314ca298c535807f00fa355c4c2802711fa475c1ac8a89026e008400b8a7d0b46007c2fc8aa5138a427200fccad003d00866668a6b11fa0cbc1c291d714ca32b4281807d00fe0f4c53c8f770b36007a00bc017001200041888052803f3ef40164011800600240008a731f5e007c008803e803f00240018001001a4dec00880210e9e006c00f807480432a0c0018021001a29bc008801f000229c400b8a7314ea0f4c1c28a87170e26644b881431ae61e5c38680e11b51008653a800314de0004539802500060034538937b003e0044a0880211512005c543958514f206e454085b10f4a0e1453b8e230a0e497453e818b13621ef48de803501da00ac5328a6314d625c44c285b511fa0b6481091c92b6a0d640309044805700940068a7124ba000453980171b6e447462e90f5131600ec489847f1a0e25149788dbd0d9a3a7a010c00d14e2000453994110022175c001937b004a003c5578af1065e009c12b897b132e298c8d38020802329d400b80090022021c470401180020034538802b0e9e000c00b8025244619f4008829a80572a0c003802b0e42175c00680030f2e00bc53e80310f8a2a22018c00114e60034538832f070a0f4c001937b002e0094013864912ea25ec4cb8391076e1504543811b22ea3aac099822102ce0c1c4a0892b149500be00f801700120d4c470402b800e007c0018001001a4dec5388a73070a0cbc017802b05b100be0068a71000229cc4b68c1f170a1caa015c05b012d007e0018009000229cc7d7801f002e00243dc8072803f000c015801f05f22b5c540402b801a000c00b8009000229c4ac294110c1e4dec177849f0dee1c542f985ef187227ac03d868f0056014c4ff402b8cae0d84a29401f802e00040018a87001a50449bd8025003629f434a8a8314f2210437c859d272900360018009000229cc006801f0c1e38c47d7401f805600942d7801f003629f43228a8301fa00c200fc00314de00045398003002e00ac006821b0b5e09a400f8a8719ba2ec401285b1054e29d45408a6d14ee388c1c2857d1a9a) (q (ReplayFast.packedGroup 4 0x235c46f800d000229cc1f388cb14d22804544800714fa004400484b3164e2cbc00e82be800b0054002800f003641540038a7d0006235c544956909010016007801b20aa001c53e80050016007c54492a900421202003c00311be29fc00d8a87000a001c15c80150046228a003c013001215f400280190002002c00884b3003a006c001800d068a29cc5388f1314ce29a46e18a010db2190c00b905500460094003879724e6072c23f83a5199d009600188d71512006c46f80090966062c3fb958c8047002c00d8019000600141a2870d031636ba010c00b00321fb43fb846b0529005e00c80050002002c38a88a31406013c9294013801215f400188d71512006c00280190002002c53987210f1a20040098715002a228c5018a7124a639040278513107219c477440138026000c46b8a89100200243c680110036415451c8b2c802b00142a5800a8027000c46b8a89100200243c6857d000a0004539883d0df6240c72f801514e20e0c0aa85368017002c541401180162a0c0018005003218241a28c3f222249bc436803c801b00640018005068a0004347800f001a30fca20869514fa09ec014400d8006237c26e400b8036000c002801911be0d140048a8714fe007c00585291c3222b2005c01b001212cc00881bb0e9e1eec5438003000a) (ReplayFast.packedGroup 1 0x188df14fe002c0028a710036000c46b800d000229cc1f388cb14d22804544800714fa0024324880c80170014538801b0006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835596 : (runProg 6 (evenMask 217) (s1835596,get4 s1835596 0) p1835596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h58 h59 h60 h61 h63 h64 h76 h105 h122 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1835596 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2764,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1027 u5 5),Z3762,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1582 u127 127),Z2234⟩,⟨⟨(R (R Z495 u3 3) u12 12),(R Z2883 u64 64),(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,⟨Z1181,(R (R Z4025 u12 12) u76 76),Z1181,Z1181⟩,Z1748,Z2372⟩,⟨⟨(R u7 Z706 7),Z3351,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1333,Z4100,Z1333,Z1333⟩,Z1879,(R u57 Z2499 57)⟩,⟨⟨(R Z895 u66 66),Z3579,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1480 u125 125),(R Z2034 u8 8),Z2648⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2787,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z3792,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u128 Z1622 128),Z2281⟩,⟨⟨Z596,(R u121 Z2943 121),Z596,Z596⟩,⟨(R Z1215 u72 72),Z4043,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1783,(R u63 Z2392 63)⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3410,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,⟨Z1365,Z4119,Z1365,Z1365⟩,(R u6 Z1914 6),Z2541⟩,⟨⟨Z928,Z3632,Z928,Z928⟩,Z1500,(R u57 Z2074 57),Z2680⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u63 Z2811 63),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z3837,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1673 65),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z633,(R u128 Z3200 128),Z633,Z633⟩,⟨(R u121 Z1255 121),Z4063,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1820,(R Z2432 u127 127)⟩,⟨⟨(R u65 Z821 65),Z3488,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u124 Z1410 124),Z4141,(R u124 Z1410 124),(R u124 Z1410 124)⟩,(R u70 Z1950 70),Z2583⟩,⟨⟨Z956,Z3666,Z956,Z956⟩,Z1525,(R Z2142 u58 58),Z2704⟩⟩,⟨⟨⟨Z431,Z2838,Z431,Z431⟩,⟨(R u71 Z1144 71),Z3881,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1720,Z2346⟩,⟨⟨(R u70 Z673 70),(R u128 (R Z3314 u127 127) 128),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1297,Z4081,Z1297,Z1297⟩,Z1841,(R Z2461 u64 64)⟩,⟨⟨Z860,Z3522,Z860,Z860⟩,(R Z1454 u61 61),(R u71 Z1994 71),(R Z2618 u59 59)⟩,⟨⟨Z991,Z3724,Z991,Z991⟩,(R u63 Z1544 63),(R Z2194 u59 59),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2768,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z3767,Z1037,Z1037⟩,(R Z1586 u127 127),(R u124 Z2252 124)⟩,⟨⟨Z516,(R u128 Z2890 128),Z516,Z516⟩,⟨Z1191,(R (R Z4030 u12 12) u76 76),Z1191,Z1191⟩,Z1754,Z2378⟩,⟨⟨(R u71 Z721 71),Z3373,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1344 u59 59),Z4105,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨Z900,Z3596,Z900,Z900⟩,Z1485,Z2042,Z2654⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2796,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z3806,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1633 128),(R Z2299 u61 61)⟩,⟨⟨Z609,(R u128 (R u124 Z3097 124) 128),Z609,Z609⟩,⟨(R u57 Z1225 57),Z4049,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1794 u67 67),(R u63 Z2399 63)⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3417,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,⟨(R Z1373 u123 123),Z4125,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1921 6),(R Z2563 u58 58)⟩,⟨⟨Z935,Z3642,Z935,Z935⟩,Z1509,(R u57 Z2081 57),(R u124 Z2684 124)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u63 Z2815 63),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1113 7),Z3854,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1685 65),Z2332⟩,⟨⟨(R u6 Z642 6),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u121 Z1261 121),Z4067,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1827,Z2436⟩,⟨⟨(R u65 Z830 65),Z3498,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u124 Z1419 124),Z4147,(R u124 Z1419 124),(R u124 Z1419 124)⟩,(R u7 Z1962 7),(R Z2591 u122 122)⟩,⟨⟨Z966,Z3696,Z966,Z966⟩,Z1530,Z2158,Z2713⟩⟩,⟨⟨⟨(R (R Z447 u2 2) u12 12),(R Z2853 u127 127),(R (R Z447 u2 2) u12 12),(R (R Z447 u2 2) u12 12)⟩,⟨(R u71 Z1152 71),Z3885,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1725,Z2356⟩,⟨⟨(R u70 Z679 70),Z3320,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1306,Z4085,Z1306,Z1306⟩,Z1848,(R u128 Z2471 128)⟩,⟨⟨Z872,Z3557,Z872,Z872⟩,Z1459,(R u71 Z2002 71),Z2624⟩,⟨⟨Z999,Z3733,Z999,Z999⟩,(R u63 Z1549 63),Z2203,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z2778,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z1045,Z3778,Z1045,Z1045⟩,Z1595,Z2260⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R u128 Z2899 128),(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,⟨Z1200,Z4035,Z1200,Z1200⟩,(R Z1768 u3 3),Z2383⟩,⟨⟨(R u71 Z729 71),Z3380,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1348 u59 59),Z4109,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1892,(R u121 Z2522 121)⟩,⟨⟨Z907,Z3610,Z907,Z907⟩,Z1490,Z2051,Z2663⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2802,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z3824,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),Z2304⟩,⟨⟨Z616,Z3178,Z616,Z616⟩,⟨(R u57 Z1232 57),Z4053,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1798 u67 67),Z2410⟩,⟨⟨(R u1 Z795 1),Z3427,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1377,Z4130,Z1377,Z1377⟩,(R u70 Z1935 70),Z2568⟩,⟨⟨(R Z945 u67 67),Z3652,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1514,Z2121,(R u124 Z2688 124)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u63 Z2820 63),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1122 7),Z3873,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1698,Z2336⟩,⟨⟨(R u6 Z650 6),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1274,Z4071,Z1274,Z1274⟩,Z1832,Z2444⟩,⟨⟨(R u65 Z837 65),Z3508,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1430,Z4153,Z1430,Z1430⟩,(R u7 Z1971 7),Z2598⟩,⟨⟨Z977,Z3710,Z977,Z977⟩,Z1534,(R (R Z2167 u105 105) u122 122),Z2727⟩⟩,⟨⟨⟨Z466,Z2859,Z466,Z466⟩,⟨Z1158,(R (R Z4017 u12 12) u76 76),Z1158,Z1158⟩,Z1733,Z2360⟩,⟨⟨(R u7 Z691 7),Z3327,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1317 u122 122),Z4091,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1852,Z2476⟩,⟨⟨Z878,Z3566,Z878,Z878⟩,Z1466,Z2011,Z2636⟩,⟨⟨Z1003,Z3746,Z1003,Z1003⟩,Z1555,(R (R Z2219 u105 105) u123 123),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2783,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1055 u69 69),Z3786,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1613 u64 64),(R Z2271 u76 76)⟩,⟨⟨Z584,(R u57 Z2926 57),Z584,Z584⟩,⟨(R Z1210 u72 72),Z4039,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1775,Z2387⟩,⟨⟨Z739,Z3386,Z739,Z739⟩,⟨Z1356,Z4115,Z1356,Z1356⟩,(R Z1902 u69 69),(R u121 Z2529 121)⟩,⟨⟨(R Z921 u3 3),Z3616,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1494,(R Z2063 u72 72),Z2676⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2806,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z3829,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1656 1),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z625,(R (R Z3182 u61 61) u64 64),Z625,Z625⟩,⟨(R u121 Z1246 121),Z4057,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1804,Z2419⟩,⟨⟨(R u1 Z806 1),Z3446,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1403,Z4135,Z1403,Z1403⟩,(R u70 Z1944 70),Z2574⟩,⟨⟨(R Z950 u67 67),Z3658,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1519,Z2135,(R u124 Z2693 124)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2829,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1129 7),Z3877,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,Z2341⟩,⟨⟨(R u70 Z664 70),(R u128 Z3305 128),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1292 u58 58),Z4077,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1837,(R Z2456 u64 64)⟩,⟨⟨Z849,Z3515,Z849,Z849⟩,⟨(R Z1450 u61 61),Z4160,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u7 Z1978 7),Z2607⟩,⟨⟨Z981,Z3718,Z981,Z981⟩,Z1539,Z2179,Z2736⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z2865,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,⟨Z1172,(R (R Z4021 u12 12) u76 76),Z1172,Z1172⟩,(R Z1743 u66 66),Z2365⟩,⟨⟨(R u7 Z700 7),Z3335,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1321 u122 122),Z4095,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1866,(R u57 Z2490 57)⟩,⟨⟨Z886,Z3572,Z886,Z886⟩,(R Z1476 u125 125),Z2023,(R Z2644 u123 123)⟩,⟨⟨Z1013,Z3758,Z1013,Z1013⟩,Z1565,Z2223,Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2765,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z3763,Z1032,Z1032⟩,(R Z1583 u127 127),(R (R Z2247 u12 12) u60 60)⟩,⟨⟨(R (R Z496 u3 3) u12 12),(R Z2884 u64 64),(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,⟨(R Z1184 u8 8),(R (R Z4026 u12 12) u76 76),(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1749,Z2374⟩,⟨⟨(R u71 Z714 71),Z3352,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1334,Z4102,Z1334,Z1334⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R Z896 u66 66),Z3589,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1481,(R Z2035 u8 8),Z2650⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2788,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1067 6),Z3801,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u128 Z1626 128),Z2283⟩,⟨⟨Z599,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z599,Z599⟩,⟨Z1216,Z4044,Z1216,Z1216⟩,Z1784,(R u63 Z2394 63)⟩,⟨⟨Z768,Z3412,Z768,Z768⟩,⟨(R Z1370 u123 123),Z4121,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1915 6),Z2547⟩,⟨⟨Z929,Z3633,Z929,Z929⟩,Z1502,(R u57 Z2076 57),(R u124 Z2681 124)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2812,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1103 70),Z3839,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1676 65),Z2329⟩,⟨⟨(R u6 Z635 6),(R (R Z3209 u122 122) u125 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1257 121),Z4064,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1824,(R Z2433 u127 127)⟩,⟨⟨(R u65 Z824 65),Z3491,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1412,Z4142,Z1412,Z1412⟩,(R u70 Z1951 70),Z2586⟩,⟨⟨Z962,Z3670,Z962,Z962⟩,Z1526,(R Z2143 u58 58),Z2706⟩⟩,⟨⟨⟨Z440,Z2839,Z440,Z440⟩,⟨(R u71 Z1146 71),Z3882,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1721,Z2348⟩,⟨⟨(R u70 Z674 70),Z3317,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1298,Z4082,Z1298,Z1298⟩,Z1843,(R u128 Z2464 128)⟩,⟨⟨Z863,Z3524,Z863,Z863⟩,Z1455,(R u71 Z1997 71),(R Z2619 u59 59)⟩,⟨⟨Z992,Z3725,Z992,Z992⟩,Z1545,(R Z2195 u59 59),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2770,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1039,Z3769,Z1039,Z1039⟩,Z1587,Z2254⟩,⟨⟨Z519,(R u128 Z2893 128),Z519,Z519⟩,⟨Z1193,Z4032,Z1193,Z1193⟩,Z1757,Z2379⟩,⟨⟨(R u71 Z723 71),Z3375,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1345 u59 59),Z4106,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1886,Z2511⟩,⟨⟨Z902,Z3598,Z902,Z902⟩,Z1486,Z2043,Z2657⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2797,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),Z3816,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1634,(R Z2300 u61 61)⟩,⟨⟨Z610,(R u124 Z3098 124),Z610,Z610⟩,⟨(R u57 Z1226 57),Z4050,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1795 u67 67),(R u63 Z2401 63)⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3422,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,⟨(R Z1374 u123 123),Z4126,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1923 6),(R Z2565 u58 58)⟩,⟨⟨Z937,Z3644,Z937,Z937⟩,Z1510,(R u57 Z2083 57),Z2685⟩⟩,⟨⟨⟨Z391,(R u63 Z2817 63),Z391,Z391⟩,⟨(R u7 Z1116 7),Z3861,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1687 u105 105),Z2333⟩,⟨⟨(R u6 Z644 6),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1263,Z4068,Z1263,Z1263⟩,Z1828,Z2437⟩,⟨⟨(R u65 Z832 65),Z3500,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1422 u76 76),Z4148,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u7 Z1965 7),(R Z2592 u122 122)⟩,⟨⟨Z972,Z3706,Z972,Z972⟩,Z1531,Z2161,(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z453,(R Z2854 u127 127),Z453,Z453⟩,⟨(R u71 Z1153 71),Z3886,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1727,Z2357⟩,⟨⟨Z682,Z3321,Z682,Z682⟩,⟨Z1307,Z4086,Z1307,Z1307⟩,Z1849,(R u128 Z2473 128)⟩,⟨⟨Z873,Z3559,Z873,Z873⟩,Z1460,(R u71 Z2003 71),Z2626⟩,⟨⟨Z1000,Z3735,Z1000,Z1000⟩,(R u63 Z1550 63),Z2205,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z2780,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1048,Z3780,Z1048,Z1048⟩,(R Z1609 u64 64),(R u124 Z2261 124)⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R u128 Z2902 128),(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,⟨Z1202,Z4036,Z1202,Z1202⟩,(R Z1769 u3 3),Z2384⟩,⟨⟨(R u71 Z730 71),Z3382,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1351,Z4111,Z1351,Z1351⟩,Z1895,(R u121 Z2523 121)⟩,⟨⟨Z913,Z3613,Z913,Z913⟩,Z1491,(R Z2060 u72 72),Z2666⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2803,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z3826,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1650 1),Z2306⟩,⟨⟨Z618,(R (R (R Z3179 u58 58) u61 61) u64 64),Z618,Z618⟩,⟨(R u57 Z1234 57),Z4054,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1799,Z2412⟩,⟨⟨(R u1 Z798 1),Z3441,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1380,Z4132,Z1380,Z1380⟩,(R u70 Z1938 70),Z2570⟩,⟨⟨(R Z947 u67 67),Z3653,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1516,Z2124,Z2689⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u63 Z2821 63),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z3874,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1701,Z2337⟩,⟨⟨(R u6 Z651 6),(R u128 (R u124 Z3301 124) 128),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1275,Z4072,Z1275,Z1275⟩,Z1833,Z2446⟩,⟨⟨Z840,Z3509,Z840,Z840⟩,⟨Z1433,Z4154,Z1433,Z1433⟩,(R u7 Z1974 7),Z2600⟩,⟨⟨Z978,Z3712,Z978,Z978⟩,Z1535,(R (R Z2168 u105 105) u122 122),Z2729⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z2860,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨Z1163,(R (R Z4018 u12 12) u76 76),Z1163,Z1163⟩,Z1736,Z2361⟩,⟨⟨(R u7 Z694 7),Z3328,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1318 u122 122),Z4092,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1857,(R u128 Z2477 128)⟩,⟨⟨Z880,Z3568,Z880,Z880⟩,Z1468,Z2016,Z2639⟩,⟨⟨Z1004,Z3749,Z1004,Z1004⟩,Z1561,(R (R Z2220 u105 105) u123 123),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2784,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1056 u69 69),Z3787,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1614,Z2276⟩,⟨⟨Z586,(R u57 Z2927 57),Z586,Z586⟩,⟨(R Z1212 u72 72),Z4040,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1777,(R u63 Z2388 63)⟩,⟨⟨Z749,Z3388,Z749,Z749⟩,⟨Z1359,Z4116,Z1359,Z1359⟩,Z1905,(R u121 Z2531 121)⟩,⟨⟨(R Z924 u3 3),Z3619,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1496,(R u57 Z2067 57),Z2677⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2807,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z3830,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1659 1),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z627 u69 69),(R (R Z3184 u58 58) u64 64),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1249 121),Z4058,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1810,Z2421⟩,⟨⟨(R u1 Z808 1),Z3469,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u124 Z1405 124),Z4136,(R u124 Z1405 124),(R u124 Z1405 124)⟩,(R u70 Z1946 70),Z2577⟩,⟨⟨Z951,Z3661,Z951,Z951⟩,Z1520,(R Z2138 u58 58),Z2696⟩⟩,⟨⟨⟨Z421,Z2833,Z421,Z421⟩,⟨(R u7 Z1130 7),Z3878,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,Z2342⟩,⟨⟨(R u70 Z667 70),(R u128 (R u124 Z3307 124) 128),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1293 u58 58),Z4078,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1838,(R Z2458 u64 64)⟩,⟨⟨Z854,Z3517,Z854,Z854⟩,⟨(R Z1451 u61 61),Z4163,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z1988 71),Z2610⟩,⟨⟨Z982,Z3719,Z982,Z982⟩,Z1540,Z2183,Z2738⟩⟩,⟨⟨⟨Z474,Z2872,Z474,Z474⟩,⟨Z1174,(R (R Z4022 u12 12) u76 76),Z1174,Z1174⟩,(R Z1744 u66 66),Z2366⟩,⟨⟨(R u7 Z701 7),Z3337,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1322,Z4096,Z1322,Z1322⟩,Z1869,(R u57 Z2493 57)⟩,⟨⟨Z889,Z3574,Z889,Z889⟩,(R Z1477 u125 125),Z2025,(R Z2645 u123 123)⟩,⟨⟨Z1019,Z3759,Z1019,Z1019⟩,Z1566,Z2224,Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2766,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1034,Z3764,Z1034,Z1034⟩,(R Z1584 u127 127),Z2250⟩,⟨⟨Z512,(R Z2885 u64 64),Z512,Z512⟩,⟨(R Z1186 u8 8),(R (R Z4027 u12 12) u76 76),(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1751,Z2376⟩,⟨⟨(R u71 Z717 71),Z3353,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1336,Z4103,Z1336,Z1336⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨(R Z897 u66 66),Z3591,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1482,Z2038,Z2651⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2791,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1069 6),Z3803,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1628 128),Z2287⟩,⟨⟨(R Z601 u5 5),(R u128 (R u124 Z3095 124) 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1220 57),Z4046,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1786,(R u63 Z2396 63)⟩,⟨⟨Z769,Z3413,Z769,Z769⟩,⟨(R Z1371 u123 123),Z4123,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1918 6),Z2548⟩,⟨⟨Z931,Z3635,Z931,Z931⟩,Z1505,(R u57 Z2078 57),(R u124 Z2682 124)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2813,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,Z3840,Z1105,Z1105⟩,(R u65 Z1679 65),Z2330⟩,⟨⟨(R u6 Z638 6),(R u63 Z3231 63),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1258 121),Z4065,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1825,(R Z2434 u127 127)⟩,⟨⟨(R u65 Z826 65),Z3495,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u124 Z1414 124),Z4143,(R u124 Z1414 124),(R u124 Z1414 124)⟩,Z1952,(R Z2588 u122 122)⟩,⟨⟨Z963,Z3689,Z963,Z963⟩,Z1528,Z2154,Z2707⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z2844,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,⟨(R u71 Z1148 71),Z3883,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1722,Z2351⟩,⟨⟨(R u70 Z676 70),Z3318,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1301,Z4083,Z1301,Z1301⟩,Z1846,(R u128 Z2467 128)⟩,⟨⟨(R Z866 u2 2),Z3545,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1456,(R u71 Z1999 71),(R Z2620 u59 59)⟩,⟨⟨Z994,Z3729,Z994,Z994⟩,Z1546,(R Z2196 u59 59),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2771,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1041,Z3775,Z1041,Z1041⟩,Z1589,(R u124 Z2255 124)⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u128 Z2894 128),(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,⟨Z1194,Z4033,Z1194,Z1194⟩,Z1760,Z2381⟩,⟨⟨(R u71 Z726 71),Z3376,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1346 u59 59),Z4107,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1889,(R u121 Z2516 121)⟩,⟨⟨Z903,Z3602,Z903,Z903⟩,Z1487,Z2048,Z2659⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2800,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1076 6),Z3817,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,(R Z2301 u61 61)⟩,⟨⟨Z612,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z612,Z612⟩,⟨(R u57 Z1229 57),Z4051,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1796 u67 67),Z2404⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3424,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,⟨Z1375,Z4127,Z1375,Z1375⟩,(R u6 Z1924 6),(R Z2566 u58 58)⟩,⟨⟨Z939,Z3645,Z939,Z939⟩,Z1512,Z2086,Z2686⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2818,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z3866,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,Z2334⟩,⟨⟨(R u6 Z647 6),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1269,Z4069,Z1269,Z1269⟩,Z1829,Z2439⟩,⟨⟨(R u65 Z834 65),Z3501,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1428,Z4149,Z1428,Z1428⟩,(R u7 Z1967 7),(R Z2593 u122 122)⟩,⟨⟨Z973,Z3707,Z973,Z973⟩,Z1532,(R (R Z2164 u105 105) u122 122),(R Z2722 u61 61)⟩⟩,⟨⟨⟨Z454,(R Z2856 u127 127),Z454,Z454⟩,⟨(R u71 Z1155 71),(R (R Z4015 u12 12) u76 76),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1730,Z2358⟩,⟨⟨Z686,Z3323,Z686,Z686⟩,⟨Z1309,Z4088,Z1309,Z1309⟩,Z1850,Z2474⟩,⟨⟨Z875,Z3563,Z875,Z875⟩,Z1462,(R u71 Z2004 71),Z2627⟩,⟨⟨Z1001,Z3737,Z1001,Z1001⟩,(R u63 Z1552 63),Z2214,Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z2781,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R Z1051 u69 69),Z3783,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1610 u64 64),(R u124 Z2263 124)⟩,⟨⟨(R Z526 u67 67),(R u128 Z2903 128),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1204,Z4037,Z1204,Z1204⟩,Z1773,(R u63 Z2385 63)⟩,⟨⟨(R u71 Z732 71),Z3384,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1353,Z4113,Z1353,Z1353⟩,(R Z1900 u69 69),(R u121 Z2525 121)⟩,⟨⟨Z916,Z3614,Z916,Z916⟩,Z1492,(R Z2061 u72 72),Z2674⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2804,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1091 70),Z3827,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1653 1),Z2311⟩,⟨⟨Z619,(R (R (R Z3180 u58 58) u61 61) u64 64),Z619,Z619⟩,⟨(R u57 Z1235 57),Z4055,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1800,Z2413⟩,⟨⟨(R u1 Z802 1),Z3443,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1386,Z4133,Z1386,Z1386⟩,(R u70 Z1940 70),Z2571⟩,⟨⟨(R Z948 u67 67),Z3654,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1517,Z2126,(R u124 Z2690 124)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u63 Z2823 63),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1126 7),Z3875,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1704,Z2339⟩,⟨⟨(R u6 Z653 6),(R u128 (R u124 Z3302 124) 128),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1286,Z4073,Z1286,Z1286⟩,Z1834,Z2448⟩,⟨⟨Z845,Z3510,Z845,Z845⟩,⟨Z1434,Z4156,Z1434,Z1434⟩,(R u7 Z1976 7),Z2604⟩,⟨⟨Z979,Z3713,Z979,Z979⟩,Z1537,(R Z2169 u122 122),Z2730⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z2862,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨Z1168,(R (R Z4019 u12 12) u76 76),Z1168,Z1168⟩,(R Z1741 u66 66),Z2362⟩,⟨⟨(R u7 Z695 7),Z3331,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1319 u122 122),Z4093,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1858,Z2483⟩,⟨⟨Z882,Z3569,Z882,Z882⟩,Z1471,Z2019,(R Z2641 u123 123)⟩,⟨⟨Z1006,Z3756,Z1006,Z1006⟩,Z1562,(R Z2221 u123 123),Z2757⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2785,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1057,Z3789,Z1057,Z1057⟩,(R u128 Z1617 128),Z2278⟩,⟨⟨Z587,(R u57 Z2928 57),Z587,Z587⟩,⟨(R Z1213 u72 72),Z4041,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1778,Z2389⟩,⟨⟨Z755,Z3390,Z755,Z755⟩,⟨Z1360,Z4117,Z1360,Z1360⟩,(R u6 Z1909 6),(R u121 Z2532 121)⟩,⟨⟨Z925,Z3620,Z925,Z925⟩,Z1497,(R u57 Z2070 57),(R u124 Z2678 124)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u63 Z2808 63),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1099 70),Z3833,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1661,(R Z2326 u125 125)⟩,⟨⟨(R Z628 u69 69),(R u128 Z3198 128),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1251 121),Z4059,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1811,(R Z2429 u127 127)⟩,⟨⟨(R u1 Z809 1),Z3470,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1406,Z4138,Z1406,Z1406⟩,(R u70 Z1947 70),Z2579⟩,⟨⟨Z952,Z3663,Z952,Z952⟩,Z1522,(R Z2140 u58 58),Z2700⟩⟩,⟨⟨⟨Z427,Z2835,Z427,Z427⟩,⟨(R u71 Z1139 71),Z3879,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1715 u2 2),Z2343⟩,⟨⟨(R u70 Z668 70),(R u128 (R u124 Z3308 124) 128),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1294 u58 58),Z4079,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1839,(R Z2459 u64 64)⟩,⟨⟨Z856,Z3519,Z856,Z856⟩,(R Z1452 u61 61),(R u71 Z1991 71),(R Z2615 u59 59)⟩,⟨⟨Z985,Z3721,Z985,Z985⟩,(R u63 Z1541 63),(R Z2191 u59 59),Z2739⟩⟩,⟨⟨⟨Z490,(R Z2880 u64 64),Z490,Z490⟩,⟨Z1176,(R (R Z4023 u12 12) u76 76),Z1176,Z1176⟩,(R Z1745 u66 66),Z2367⟩,⟨⟨(R u7 Z703 7),Z3339,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1328,Z4097,Z1328,Z1328⟩,(R Z1874 u5 5),(R u57 Z2496 57)⟩,⟨⟨(R Z892 u66 66),Z3575,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1478 u125 125),Z2028,(R Z2646 u123 123)⟩,⟨⟨Z1022,Z3760,Z1022,Z1022⟩,Z1571,Z2225,Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z3765,Z1035,Z1035⟩,(R Z1585 u127 127),Z2251⟩,⟨⟨Z513,(R u128 Z2887 128),Z513,Z513⟩,⟨Z1190,(R (R Z4028 u12 12) u76 76),Z1190,Z1190⟩,Z1752,Z2377⟩,⟨⟨(R u71 Z720 71),Z3372,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1343,Z4104,Z1343,Z1343⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨Z898,Z3593,Z898,Z898⟩,Z1483,Z2040,Z2653⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2792,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z3805,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1629 128),(R Z2297 u61 61)⟩,⟨⟨(R Z602 u5 5),(R u128 (R u124 Z3096 124) 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1223 57),Z4048,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1789,(R u63 Z2398 63)⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3415,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,⟨(R Z1372 u123 123),Z4124,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1920 6),(R Z2562 u58 58)⟩,⟨⟨Z933,Z3641,Z933,Z933⟩,Z1508,(R u57 Z2080 57),Z2683⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u63 Z2814 63),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1110,Z3841,Z1110,Z1110⟩,(R u65 Z1682 65),Z2331⟩,⟨⟨(R u6 Z641 6),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u121 Z1260 121),Z4066,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1826,Z2435⟩,⟨⟨(R u65 Z828 65),Z3496,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u124 Z1416 124),Z4145,(R u124 Z1416 124),(R u124 Z1416 124)⟩,Z1958,(R Z2589 u122 122)⟩,⟨⟨Z965,Z3690,Z965,Z965⟩,Z1529,Z2156,Z2712⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z2845,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨(R u71 Z1150 71),Z3884,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1724,Z2353⟩,⟨⟨(R u70 Z677 70),Z3319,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1303,Z4084,Z1303,Z1303⟩,Z1847,(R u128 Z2469 128)⟩,⟨⟨(R Z868 u2 2),Z3546,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1457,(R u71 Z2000 71),Z2623⟩,⟨⟨Z998,Z3732,Z998,Z998⟩,(R u63 Z1547 63),Z2201,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z2776,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z1043,Z3776,Z1043,Z1043⟩,Z1590,(R u124 Z2257 124)⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u128 Z2896 128),(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,⟨Z1196,Z4034,Z1196,Z1196⟩,Z1763,Z2382⟩,⟨⟨(R u71 Z727 71),Z3378,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1347 u59 59),Z4108,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1890,(R u121 Z2519 121)⟩,⟨⟨Z905,Z3606,Z905,Z905⟩,Z1488,Z2049,Z2660⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2801,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z3823,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),(R Z2302 u61 61)⟩,⟨⟨Z613,Z3158,Z613,Z613⟩,⟨(R u57 Z1231 57),Z4052,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1797 u67 67),Z2409⟩,⟨⟨Z792,Z3425,Z792,Z792⟩,⟨Z1376,Z4128,Z1376,Z1376⟩,(R u6 Z1925 6),(R Z2567 u58 58)⟩,⟨⟨Z942,Z3651,Z942,Z942⟩,Z1513,Z2117,(R u124 Z2687 124)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2819,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z3868,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1695,Z2335⟩,⟨⟨(R u6 Z648 6),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1271,Z4070,Z1271,Z1271⟩,Z1830,Z2440⟩,⟨⟨(R u65 Z835 65),Z3505,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1429,Z4151,Z1429,Z1429⟩,(R u7 Z1968 7),Z2594⟩,⟨⟨Z974,Z3708,Z974,Z974⟩,Z1533,(R (R Z2166 u105 105) u122 122),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z457,(R Z2857 u127 127),Z457,Z457⟩,⟨(R u71 Z1156 71),(R (R Z4016 u12 12) u76 76),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1731,Z2359⟩,⟨⟨(R u7 Z688 7),Z3325,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1312,Z4090,Z1312,Z1312⟩,Z1851,(R u128 Z2475 128)⟩,⟨⟨Z876,Z3564,Z876,Z876⟩,Z1465,Z2005,Z2630⟩,⟨⟨Z1002,Z3739,Z1002,Z1002⟩,(R u63 Z1553 63),(R (R Z2217 u105 105) u123 123),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2782,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1053 u69 69),Z3784,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1612 u64 64),(R u124 Z2266 124)⟩,⟨⟨Z580,Z2908,Z580,Z580⟩,⟨Z1207,Z4038,Z1207,Z1207⟩,Z1774,Z2386⟩,⟨⟨Z735,Z3385,Z735,Z735⟩,⟨Z1354,Z4114,Z1354,Z1354⟩,(R Z1901 u69 69),(R u121 Z2528 121)⟩,⟨⟨(R Z919 u3 3),Z3615,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1493,(R Z2062 u72 72),(R u124 Z2675 124)⟩⟩,⟨⟨⟨Z368,Z2805,Z368,Z368⟩,⟨(R u70 Z1093 70),Z3828,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1655 1),Z2317⟩,⟨⟨Z622,(R (R (R Z3181 u58 58) u61 61) u64 64),Z622,Z622⟩,⟨Z1237,Z4056,Z1237,Z1237⟩,Z1801,Z2415⟩,⟨⟨(R u1 Z804 1),Z3445,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1402,Z4134,Z1402,Z1402⟩,(R u70 Z1941 70),Z2573⟩,⟨⟨(R Z949 u67 67),Z3656,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1518,Z2130,(R u124 Z2691 124)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u63 Z2824 63),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z3876,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1705,Z2340⟩,⟨⟨(R u70 Z661 70),(R u128 (R u124 Z3303 124) 128),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1291 u58 58),Z4075,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1836,Z2450⟩,⟨⟨Z847,Z3512,Z847,Z847⟩,⟨Z1440,Z4158,Z1440,Z1440⟩,(R u7 Z1977 7),Z2606⟩,⟨⟨Z980,Z3716,Z980,Z980⟩,(R u63 Z1538 63),Z2170,Z2733⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z2863,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,⟨Z1170,(R (R Z4020 u12 12) u76 76),Z1170,Z1170⟩,(R Z1742 u66 66),Z2363⟩,⟨⟨(R u7 Z697 7),Z3333,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1320 u122 122),Z4094,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1860,Z2488⟩,⟨⟨Z884,Z3570,Z884,Z884⟩,Z1475,Z2022,(R Z2642 u123 123)⟩,⟨⟨Z1009,Z3757,Z1009,Z1009⟩,Z1563,(R (R Z2222 u105 105) u123 123),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z2786,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z3791,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u128 Z1620 128),Z2280⟩,⟨⟨Z590,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z590,Z590⟩,⟨(R Z1214 u72 72),Z4042,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1780,(R u63 Z2390 63)⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3405,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,⟨Z1362,Z4118,Z1362,Z1362⟩,(R u6 Z1912 6),Z2537⟩,⟨⟨Z926,Z3623,Z926,Z926⟩,Z1499,(R u57 Z2072 57),Z2679⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2810,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z3835,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1670 65),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R Z631 u69 69),(R u128 Z3199 128),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1252 121),Z4061,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1812,(R Z2431 u127 127)⟩,⟨⟨(R u1 Z811 1),Z3472,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u124 Z1408 124),Z4140,(R u124 Z1408 124),(R u124 Z1408 124)⟩,(R u70 Z1949 70),Z2580⟩,⟨⟨Z953,Z3665,Z953,Z953⟩,Z1523,(R Z2141 u58 58),Z2703⟩⟩,⟨⟨⟨Z428,Z2836,Z428,Z428⟩,⟨(R u71 Z1142 71),Z3880,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1716 u2 2),Z2345⟩,⟨⟨(R u70 Z670 70),(R u128 (R u124 Z3309 124) 128),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1295 u58 58),Z4080,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1840,(R Z2460 u64 64)⟩,⟨⟨Z858,Z3521,Z858,Z858⟩,(R Z1453 u61 61),(R u71 Z1993 71),(R Z2616 u59 59)⟩,⟨⟨Z989,Z3722,Z989,Z989⟩,(R u63 Z1543 63),(R Z2193 u59 59),Z2742⟩⟩,⟨⟨⟨Z493,(R Z2881 u64 64),Z493,Z493⟩,⟨Z1178,(R (R Z4024 u12 12) u76 76),Z1178,Z1178⟩,Z1746,Z2368⟩,⟨⟨(R u7 Z704 7),Z3341,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1330,Z4098,Z1330,Z1330⟩,(R Z1875 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R Z894 u66 66),Z3577,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1479 u125 125),(R Z2033 u8 8),Z2647⟩,⟨⟨(R Z1025 u5 5),Z3761,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1572,Z2228,Z2762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835596 ok1835596)
