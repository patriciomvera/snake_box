import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2471943 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 25233924152) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 12482723845) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 16980353229)) (node (node (lf 385055) (lf 3260687) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 15301640209) (lf 1400875) (lf 1400875)) (lf 11953940559313576148996) (lf 15772442819)) (node (node (lf 1237139) (lf 3506491) (lf 1237139) (lf 1237139)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 61030076801099)) (node (node (lf 12684894365) (lf 3424613) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 14564253847) (lf 62129856929895))) (node (node (node (lf 1335443) (lf 141304224522429) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 16643981317) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564847) (lf 14967070927)) (node (node (lf 270353) (lf 3490073) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 119856968712216) (lf 837765199746654370) (lf 837765199746654370)) (lf 15503843527) (lf 128108474179749)) (node (node (lf 119307817394327) (lf 3211591) (lf 119307817394327) (lf 119307817394327)) (node (lf 1466419) (lf 128658296356966) (lf 1466419) (lf 1466419)) (lf 100949364644900102929465414) (lf 8781713157805590528170)) (node (node (lf 10805829783) (lf 3162479) (lf 10805829783) (lf 10805829783)) (lf 12416622745) (lf 16711884953) (lf 132507192058063))) (node (node (node (lf 319495) (lf 141304224686305) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 589831) (lf 127005338443943) (lf 127005338443943)) (lf 17248526521) (lf 123710025179345)) (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 131952670539816) (lf 11611234469) (lf 11611234469)) (lf 58829979607107) (lf 128108608643239)) (node (node (lf 10404224882845128286226) (lf 3490125) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538930286629) (lf 62127843434569) (lf 62129722662957)) (node (node (lf 10805829789) (lf 3252619) (lf 10805829789) (lf 10805829789)) (lf 11584825526706189451290) (lf 122610245001371) (lf 1657386792661942320))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724715757726105608) (lf 16912449543) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644342851) (lf 7181475939)) (node (node (lf 99516339626131) (lf 3178801) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (lf 1053962173398221003) (lf 136905372803301)) (node (node (lf 2214830107) (lf 3244381) (lf 2214830107) (lf 2214830107)) (lf 828761849185206420) (lf 1080987069898653840) (lf 139104127639757)) (node (node (lf 87650737709102135901454371) (lf 3539325) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504349) (lf 12839492372788972978204) (lf 9445818464107210014896)))) (node (node (node (node (lf 286727) (lf 140754200363192) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 14630469637) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16980091053) (lf 53332690034767)) (node (node (lf 1302673) (lf 3391763) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 15704342545) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15369543875) (lf 55531981545509)) (node (node (lf 31338296188949) (lf 3162431) (lf 31338296188949) (lf 31338296188949)) (node (lf 11216124826914795126800) (lf 138553095848026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15906480325) (lf 13355938164705535279146)) (node (node (lf 14832607389) (lf 3408231) (lf 14832607389) (lf 14832607389)) (lf 1405189058262794264) (lf 14899937430) (lf 7584211023))) (node (node (node (lf 1089541) (lf 140754468700348) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 139271) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819341497) (lf 53332690051153)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 128653061865496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535120453641) (lf 1044961022799544484)) (node (node (lf 6789122479188201341064) (lf 3408201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 131957099724906) (lf 3959840787) (lf 3959840787)) (lf 16040730831) (lf 1941613)) (node (node (lf 12819095707) (lf 3342703) (lf 12819095707) (lf 12819095707)) (lf 12416524441) (lf 51133398278219) (lf 1080995317913796814))) (node (node (node (lf 1368199) (lf 17249018097) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 15033171975) (lf 15503515811) (lf 15503515811)) (lf 12416589985) (lf 123709890961617)) (node (node (lf 12013723795) (lf 3227943) (lf 12013723795) (lf 12013723795)) (node (lf 12685025453) (lf 12080185396) (lf 12685025453) (lf 12685025453)) (lf 113813212455107) (lf 127008828350631)) (node (node (lf 120407194837147) (lf 3293521) (lf 120407194837147) (lf 120407194837147)) (lf 11363446580124630417428) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 10805813401) (lf 3449251) (lf 10805813401) (lf 10805813401)) (lf 103916399583387) (lf 120960977551514) (lf 132507192107185))) (node (node (node (lf 1286277) (lf 3514795) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 11274616849) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 6913024067)) (node (node (lf 10537345173) (lf 3375413) (lf 10537345173) (lf 10537345173)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (lf 6241755211) (lf 1117024664621465828)) (node (node (lf 2214830101) (lf 3162463) (lf 2214830101) (lf 2214830101)) (lf 12416606375) (lf 14832836805) (lf 132507057823917)) (node (node (lf 15235063971) (lf 1089543) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 139103322218715) (lf 9445818463007429755056)))) (node (node (node (node (lf 548899) (lf 2072701) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 15301640197) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 6376087631)) (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 16643981329) (lf 129204361732267) (lf 129204361732267)) (lf 43435608825923) (lf 1603336999258325028)) (node (node (lf 10330428900450345598996) (lf 3350935) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11879702697) (lf 131956428636256) (lf 11879702697) (lf 11879702697)) (lf 5436465223) (lf 131407546245291)) (node (node (lf 4228128799) (lf 3359083) (lf 4228128799) (lf 4228128799)) (lf 16711622837) (lf 1843417) (lf 7449960527))) (node (node (node (lf 565253) (lf 901214) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 10200743943) (lf 56628003266595) (lf 56628003266595)) (lf 12819308721) (lf 1585320401457348688)) (node (node (lf 1543675923) (lf 3178785) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 98967321215016) (lf 7315234859) (lf 7315234859)) (lf 12101424440460528091144) (lf 61029808365607)) (node (node (lf 7969822190145161576584) (lf 3539273) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148170899) (lf 138554572243056) (lf 12148170899) (lf 12148170899)) (lf 14966972615) (lf 62129722712109)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 12765570287955625001034) (lf 1076488969238724782))) (node (node (node (lf 756683911430455428) (lf 3162371) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663461) (lf 15435874311) (lf 26940786663461) (lf 26940786663461)) (lf 1153025970829459616) (lf 9445746397716005191888)) (node (node (lf 29138736029715) (lf 3457321) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 126455917625396) (lf 15906349229) (lf 15906349229)) (lf 129206375243971) (lf 1044962122311188646)) (node (node (lf 102815008776339) (lf 3227987) (lf 102815008776339) (lf 102815008776339)) (lf 101716973740197) (lf 101553901350691461298487312) (lf 110016824868412175078228012)) (node (node (lf 8264866511433774596240) (lf 3187075) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 102816351084699) (lf 68725987057755) (lf 132507191877809))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 12482723857) (lf 128105521160357) (lf 128105521160357)) (lf 15235342531) (lf 106993846205060452603936802)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 15301640264) (lf 16040468655) (lf 16040468655)) (lf 7315529805) (lf 1117024664621465768)) (node (node (lf 6241361941) (lf 3440993) (lf 6241361941) (lf 6241361941)) (lf 12819161239) (lf 14765719748) (lf 139104127590573)) (node (node (lf 12013887651) (lf 1089553) (lf 12013887651) (lf 12013887651)) (lf 12685107381) (lf 14832853149) (lf 203416228479026)))) (node (node (node (node (lf 1597573) (lf 208915598639164) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 15704342533) (lf 99517413531813) (lf 99517413531813)) (lf 1432179320012783646) (lf 123710025195727)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 92369177608216) (lf 102816082649251) (lf 102816082649251)) (lf 12027736546106338197510) (lf 128108474425509)) (node (node (lf 88520954929301) (lf 3227973) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 128658162139236) (lf 132503030833321) (lf 132503030833321)) (lf 7449731147) (lf 131407411765419)) (node (node (lf 4228112407) (lf 3195245) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 15101272217) (lf 110620845065368920025317422))) (node (node (node (lf 1613957) (lf 7382745150) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 12080021511) (lf 96218610196643) (lf 96218610196643)) (lf 17248542897) (lf 1585320401323032608)) (node (node (lf 5570224147) (lf 3359011) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 123156577386536) (lf 4094009381) (lf 4094009381)) (lf 1663051) (lf 1612345298024710182)) (node (node (lf 50029725442067) (lf 3260747) (lf 50029725442067) (lf 50029725442067)) (lf 12550824099) (lf 1712209) (lf 68726792478797)) (node (node (lf 53328528793625) (lf 3359091) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 12765570287405265141786) (lf 1657386792662171728))) (node (node (node (lf 237573) (lf 3227907) (lf 237573) (lf 237573)) (node (lf 26940786647049) (lf 16107044871) (lf 26940786647049) (lf 26940786647049)) (lf 1597507) (lf 9445746397715736690848)) (node (node (lf 10182836931262867980292) (lf 3195179) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3288719399) (lf 138550545711156) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 3391835) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973625493) (lf 132506252353743) (lf 132507057873069)) (node (node (lf 6644080675) (lf 3416479) (lf 6644080675) (lf 6644080675)) (lf 846779546229620890) (lf 68725987057741) (lf 141303419314385))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 14630469649) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530236715075) (lf 15369789603)) (node (node (lf 10671562903) (lf 3277113) (lf 10671562903) (lf 10671562903)) (node (lf 12819226791) (lf 16643981384) (lf 12819226791) (lf 12819226791)) (lf 100344827939109294114947140) (lf 61030211084363)) (node (node (lf 10537361557) (lf 3228003) (lf 10537361557) (lf 10537361557)) (lf 104465954029718) (lf 14765555860) (lf 9298240007368015970476)) (node (node (lf 29139809902627) (lf 11274616837) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 16980386013) (lf 3080313))))) (node (node (node (node (node (lf 286725) (lf 141303956185305) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 12483338298) (lf 55528894308389) (lf 55528894308389)) (lf 12685058221) (lf 16980353181)) (node (node (lf 647199) (lf 3293455) (lf 647199) (lf 647199)) (node (lf 58827026554915) (lf 15302008932) (lf 58827026554915) (lf 58827026554915)) (lf 11953940561512599404548) (lf 15772442787)) (node (node (lf 1302679) (lf 3522875) (lf 1302679) (lf 1302679)) (node (lf 62125695688745) (lf 128657491050586) (lf 62125695688745) (lf 62125695688745)) (lf 14027432133) (lf 61030076801067)) (node (node (lf 14832378013) (lf 3457381) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 14966907031) (lf 7584211051))) (node (node (node (lf 1597587) (lf 139104127525053) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 16644087928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564831) (lf 14967070879)) (node (node (lf 401425) (lf 3522841) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 123155503644696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1035941177349128326) (lf 130307497435301)) (node (node (lf 119307280507017) (lf 3227975) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959857203) (lf 131956831289446) (lf 3959857203) (lf 3959857203)) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 3211631) (lf 12819112095) (lf 12819112095)) (lf 16711622837) (lf 1794139) (lf 132507192058031))) (node (node (node (lf 581639) (lf 17249050865) (lf 581639) (lf 581639)) (node (lf 15503532199) (lf 1105992) (lf 15503532199) (lf 15503532199)) (lf 12685025441) (lf 141302345490649)) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 136350717116456) (lf 12684992683) (lf 12684992683)) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 10404368998033204142098) (lf 3359055) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661720085) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 10805829785) (lf 3375481) (lf 10805829785) (lf 10805829785)) (lf 11584834533905444192282) (lf 122060556427466) (lf 1657386792527724592))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (node (lf 10920724719606218145800) (lf 16912539772) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5033746499) (lf 6778806339)) (node (node (lf 10537312403) (lf 3211569) (lf 10537312403) (lf 10537312403)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 132506789388457)) (node (node (lf 1946378261) (lf 3277149) (lf 1946378261) (lf 1946378261)) (lf 846776247694688404) (lf 6107586627) (lf 139104127639725)) (node (node (lf 11208532131) (lf 3383707) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 12839492374438441746460) (lf 8892402629997261095088)))) (node (node (node (node (lf 548871) (lf 140754200232120) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 14630821978) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16980091037) (lf 6510338139)) (node (node (lf 1433745) (lf 3522835) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 15704662122) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15369609413) (lf 59930162274341)) (node (node (lf 31338296188937) (lf 3211583) (lf 31338296188937) (lf 31338296188937)) (node (lf 11216124826914660876304) (lf 125359358771296) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15906611405) (lf 13355929156955920744490)) (node (node (lf 8117414157133615939732) (lf 3424615) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515701) (lf 14497136790) (lf 7584210991))) (node (node (node (lf 73733) (lf 139104060407996) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 12819341489) (lf 53332690051105)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 1062975421309026468)) (node (node (lf 7969714099905612644488) (lf 3424585) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482931) (lf 136355146301546) (lf 1482931) (lf 1482931)) (lf 13893198023) (lf 62129722712165)) (node (node (lf 14966579355) (lf 3375473) (lf 14966579355) (lf 14966579355)) (lf 16711622825) (lf 51133398278171) (lf 1080995317913796782))) (node (node (node (lf 1630343) (lf 17249018081) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 15033491552) (lf 15503581351) (lf 15503581351)) (lf 17248493745) (lf 141302345474265)) (node (node (lf 12013756563) (lf 3309863) (lf 12013756563) (lf 12013756563)) (node (lf 15906250925) (lf 119858847760436) (lf 15906250925) (lf 15906250925)) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 3342673) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 62128917192777) (lf 110016824881924623630630956)) (node (node (lf 123705863938201) (lf 3473785) (lf 123705863938201) (lf 123705863938201)) (lf 105015911276715) (lf 122060489179290) (lf 141303419363561))) (node (node (node (lf 1417349) (lf 3547567) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 11275477032) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 6913024035)) (node (node (lf 12147957909) (lf 3391797) (lf 12147957909) (lf 12147957909)) (node (lf 11879702699) (lf 138550948364346) (lf 11879702699) (lf 11879702699)) (lf 7315497035) (lf 9150666052579048063144)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (lf 12416606359) (lf 14832836757) (lf 139104396091597)) (node (node (lf 11476983971) (lf 1106053) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 123709890977949) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792364093) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 6376087583)) (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 16644186232) (lf 102815948431523) (lf 102815948431523)) (lf 56629748359235) (lf 1603340847750348836)) (node (node (lf 10330428896601853558792) (lf 3547567) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030849705) (lf 136354475212896) (lf 132503030849705) (lf 132503030849705)) (lf 6376005711) (lf 130307900334283)) (node (node (lf 6375612447) (lf 3391851) (lf 6375612447) (lf 6375612447)) (lf 1515689) (lf 2040025) (lf 7449960495))) (node (node (node (lf 1122437) (lf 901182) (lf 1122437) (lf 1122437)) (node (lf 10846892702916925472774) (lf 10201653272) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819308705) (lf 1585320401457348640)) (node (node (lf 1812111379) (lf 3211553) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 102265856147496) (lf 3288703013) (lf 3288703013)) (lf 1477220814650114056) (lf 61029808136231)) (node (node (lf 7969822190145161560200) (lf 3162443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1532083) (lf 138555109113976) (lf 1532083) (lf 1532083)) (lf 16040714439) (lf 68726792478821)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 12765570287955625000986) (lf 1974385))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 15436144742) (lf 22542605918217) (lf 22542605918217)) (lf 1153025970829394080) (lf 8302034753247350751392)) (node (node (lf 29139004465171) (lf 3506473) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 128654940913716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314784459) (lf 1071983720075411622)) (node (node (lf 120407194820755) (lf 3277139) (lf 120407194820755) (lf 120407194820755)) (lf 103915996995733) (lf 101553901350691461298454544) (lf 132507057873125)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 53332555816989) (lf 141303419347177))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 12483436602) (lf 128105521225897) (lf 128105521225897)) (lf 1017924579749298371) (lf 15504023779)) (node (node (lf 1252017190627065862) (lf 3522869) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11745452199) (lf 15435874376) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 1117024664621449384)) (node (node (lf 6241624093) (lf 3490145) (lf 6241624093) (lf 6241624093)) (lf 104465954128038) (lf 120960776175764) (lf 9298240007368016167116)) (node (node (lf 15235113123) (lf 1187973) (lf 15235113123) (lf 15235113123)) (lf 12685107373) (lf 139103053766861) (lf 1859763)))) (node (node (node (node (lf 1204359) (lf 1711436585126035516) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 15704563818) (lf 125905692598437) (lf 125905692598437)) (lf 1564859) (lf 123710025195679)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 98966247473176) (lf 129204361715875) (lf 129204361715875)) (lf 13893165251) (lf 130307497681093)) (node (node (lf 84122774184073) (lf 3293509) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686381) (lf 131956697071716) (lf 16174686381) (lf 16174686381)) (lf 6375989319) (lf 129207851638955)) (node (node (lf 6375596055) (lf 3244397) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 16711884953) (lf 132507192090855))) (node (node (node (lf 1105927) (lf 141304224751857) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 12080701492) (lf 11342766243) (lf 11342766243)) (lf 17248542881) (lf 123710025212113)) (node (node (lf 3422773267) (lf 3391779) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 125355600674856) (lf 7315234853) (lf 7315234853)) (lf 50032947060803) (lf 1612349146650951718)) (node (node (lf 50031738724379) (lf 3293515) (lf 50031738724379) (lf 50031738724379)) (lf 12550824083) (lf 53331750412365) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 3391859) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455804051498) (lf 122610379350219) (lf 1657386792662171696))) (node (node (node (lf 368669) (lf 3260675) (lf 368669) (lf 368669)) (node (lf 31338833158153) (lf 16107233392) (lf 31338833158153) (lf 31338833158153)) (lf 4765294659) (lf 9445746396616225063072)) (node (node (lf 86321931657363) (lf 3244331) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 12482838586) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 136905372803303)) (node (node (lf 981871590655615122) (lf 3440987) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996881045) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 2886000675) (lf 3441021) (lf 2886000675) (lf 2886000675)) (lf 855786745484361882) (lf 68725987057693) (lf 141303419314353))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 14630920282) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505150531) (lf 15772475619)) (node (node (lf 10671562903) (lf 3359035) (lf 10671562903) (lf 10671562903)) (node (lf 16040452263) (lf 16912449608) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 61030211084331)) (node (node (lf 12684861595) (lf 3309923) (lf 12684861595) (lf 12684861595)) (lf 104465551376534) (lf 120960776175764) (lf 9298226494919463764140)) (node (node (lf 55528088969251) (lf 11275378728) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 15101304989) (lf 25233924152))))) (node (node (node (node (node (lf 548869) (lf 141303956185273) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 589829) (lf 55528894341157) (lf 55528894341157)) (lf 12685058205) (lf 9298167940976811278492)) (node (node (lf 647215) (lf 3326223) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 15435874321) (lf 58827831894059) (lf 58827831894059)) (lf 13758931139) (lf 1876069)) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 131956025983066) (lf 62125695672361) (lf 62125695672361)) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 12684861589) (lf 3539301) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 14899937478) (lf 7584211047))) (node (node (node (lf 1597603) (lf 140754468831452) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 16912449541) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819325103) (lf 1008928926708908190)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 125354526933016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120453701) (lf 1062977070778040516)) (node (node (lf 101715631349909) (lf 3342663) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 136354877866086) (lf 3557187619) (lf 3557187619)) (lf 14027448519) (lf 1062978719843958954)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 52233044189259) (lf 131407411994831))) (node (node (node (lf 1122439) (lf 17249050849) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 14630469639) (lf 11745419427) (lf 11745419427)) (lf 17248526513) (lf 123710025113761)) (node (node (lf 12013707411) (lf 3162407) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 87421711769747) (lf 3178833) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608782372) (lf 53331750395977) (lf 68727060930605)) (node (node (lf 123705863954585) (lf 3408249) (lf 123705863954585) (lf 123705863954585)) (lf 103916399648939) (lf 122060556427418) (lf 141303419363565))) (node (node (node (lf 1417361) (lf 3449251) (lf 1417361) (lf 1417361)) (node (lf 10920724719606218129416) (lf 10200743953) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5570617411) (lf 6778806307)) (node (node (lf 12147925139) (lf 3244337) (lf 12147925139) (lf 12147925139)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 136904835899561)) (node (node (lf 4093878299) (lf 3293533) (lf 4093878299) (lf 4093878299)) (lf 846777897163456660) (lf 6107586579) (lf 139104396091621)) (node (node (lf 11476967587) (lf 57349) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 15101305051) (lf 9445818464107209818288)))) (node (node (node (node (lf 286739) (lf 136904768684216) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 15033171973) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 6510338127)) (node (node (lf 1695889) (lf 3178773) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 16107044881) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1026932878448541828) (lf 1603340847750594628)) (node (node (lf 84626873552489231146975240) (lf 3277119) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11879702701) (lf 126458870415456) (lf 11879702701) (lf 11879702701)) (lf 8707854109071898132676) (lf 13355938164155175485482)) (node (node (lf 1302559) (lf 3457383) (lf 1302559) (lf 1302559)) (lf 12416622761) (lf 122060287819926) (lf 7449960551))) (node (node (node (lf 172037) (lf 1153060608667254972) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 1105937) (lf 56627600613411) (lf 56627600613411)) (lf 12819341473) (lf 53332689952801)) (node (node (lf 1712273) (lf 3490077) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 136349643374616) (lf 3020251173) (lf 3020251173)) (lf 1477224663142154308) (lf 1062977070777794724)) (node (node (lf 7969822190145161576596) (lf 3457353) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550840499) (lf 138554169589866) (lf 12550840499) (lf 12550840499)) (lf 14966972619) (lf 68727060930667)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (lf 16711622809) (lf 52232909905995) (lf 1080995317913600174))) (node (node (node (lf 40134926082057) (lf 17248952545) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486285992611741450374) (lf 15301640199) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 855787295642878112) (lf 123709890961569)) (node (node (lf 801725406134829203) (lf 3408169) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992677) (lf 123157382692916) (lf 12684992677) (lf 12684992677)) (lf 129206509478091) (lf 1071984270166999238)) (node (node (lf 120407060603027) (lf 3162451) (lf 120407060603027) (lf 120407060603027)) (lf 11363464596172608667668) (lf 101553310987325458780586000) (lf 110016382146554406048989228)) (node (node (lf 15100813469) (lf 3506553) (lf 15100813469) (lf 15100813469)) (lf 105015911276699) (lf 1810525) (lf 132507192074449))) (node (node (node (lf 1679493) (lf 3383707) (lf 1679493) (lf 1679493)) (node (lf 128104447402121) (lf 12080021521) (lf 128104447402121) (lf 128104447402121)) (lf 15235326147) (lf 7181459523)) (node (node (lf 12147990677) (lf 3424565) (lf 12147990677) (lf 12147990677)) (node (lf 11879702695) (lf 14630469704) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 1080992019110461608)) (node (node (lf 6241394717) (lf 3342687) (lf 6241394717) (lf 6241394717)) (lf 12416508055) (lf 14564237461) (lf 139104396091565)) (node (node (lf 12013854883) (lf 139269) (lf 12013854883) (lf 12013854883)) (lf 11658617006051033448476) (lf 14832853197) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 208915598770268) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (lf 4228341807) (lf 12913153249393756454942)) (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 16912449553) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 130307766132963)) (node (node (lf 10330428900450345598984) (lf 3178821) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16174686383) (lf 138553498501216) (lf 16174686383) (lf 16174686383)) (lf 7449747535) (lf 130307900334251)) (node (node (lf 4228112411) (lf 3441003) (lf 4228112411) (lf 4228112411)) (lf 1515673) (lf 1777817) (lf 7449927759))) (node (node (node (lf 1220741) (lf 770110) (lf 1220741) (lf 1220741)) (node (lf 10847144907794660253702) (lf 11274616839) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 17248542905) (lf 12986944728738600452128)) (node (node (lf 5570207763) (lf 3277089) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 11274879016) (lf 4094042157) (lf 4094042157)) (lf 1477224663142154248) (lf 1612349146651181126)) (node (node (lf 1269787) (lf 3195211) (lf 1269787) (lf 1269787)) (lf 1466531) (lf 16040845519) (lf 59930565189709)) (node (node (lf 1318945) (lf 3506545) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 12765570287955624935450) (lf 62129856946257))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 31339370061863) (lf 15704342535) (lf 31339370061863) (lf 31339370061863)) (lf 1153025970560958624) (lf 9445746397716005191840)) (node (node (lf 29139004497941) (lf 3522857) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 132506789404901)) (node (node (lf 120409073901723) (lf 3342675) (lf 120409073901723) (lf 120409073901723)) (lf 99517816152213) (lf 123709085573325) (lf 139104396091627)) (node (node (lf 2617548835) (lf 3375485) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 68725718605901) (lf 141303419347153))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 589841) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 15772459235)) (node (node (lf 10268893331) (lf 3178809) (lf 10268893331) (lf 10268893331)) (node (lf 12819226795) (lf 15704342600) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 1925227)) (node (node (lf 85837127663781805736280084) (lf 3514795) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104465954128022) (lf 14765719700) (lf 9298240007368016167084)) (node (node (lf 8338730055520019054755) (lf 10200743941) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107357) (lf 139103053766813) (lf 1851570)))) (node (node (node (node (lf 1335431) (lf 141304224653533) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 16107044869) (lf 125906229469349) (lf 125906229469349)) (lf 12819325103) (lf 15101321423)) (node (node (lf 1187857) (lf 3408153) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 102264782405656) (lf 129205167055019) (lf 129205167055019)) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 101715094462613) (lf 3342661) (lf 101715094462613) (lf 101715094462613)) (node (lf 16174686377) (lf 136354743648356) (lf 16174686377) (lf 16174686377)) (lf 7449731143) (lf 1071986469458690250)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 16711950553) (lf 132507192090831))) (node (node (node (lf 73735) (lf 141304224751841) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 12482723847) (lf 127004935774371) (lf 127004935774371)) (lf 12685090993) (lf 141302345490653)) (node (node (lf 5570256915) (lf 3457315) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 126455112319016) (lf 7315365933) (lf 7315365933)) (lf 58829040083011) (lf 13208364209366475784230)) (node (node (lf 50031738740763) (lf 3342667) (lf 50031738740763) (lf 50031738740763)) (lf 1482805) (lf 62127843434573) (lf 68727060930661)) (node (node (lf 10625473221738958618640) (lf 3424627) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11584834534455804051482) (lf 122610379350171) (lf 13577312605488510795824))) (node (node (node (lf 630813) (lf 3293443) (lf 630813) (lf 630813)) (node (lf 10920724719606218145828) (lf 16643981319) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033730115) (lf 1859683)) (node (node (lf 99516071190675) (lf 3260715) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 119859250413626) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 132506789404841)) (node (node (lf 981886983952629915) (lf 3178845) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163571364) (lf 1008921229322190992) (lf 130307900350669)) (node (node (lf 3422871587) (lf 3473789) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 12839366271999406604316) (lf 132506789224625))) (node (node (node (lf 253959) (lf 3211535) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 15033171985) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505183301) (lf 15504007363)) (node (node (lf 1253527) (lf 3391803) (lf 1253527) (lf 1253527)) (node (lf 16040583343) (lf 123159932829786) (lf 16040583343) (lf 16040583343)) (lf 13758980293) (lf 59930565173323)) (node (node (lf 14832345243) (lf 3375461) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 14967054535) (lf 9298240007367613317292)) (node (node (lf 55528894275619) (lf 12080021509) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 139103322218701) (lf 25233924152))))) (node (node (node (node (node (lf 155655) (lf 140754200363224) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1089608) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091061) (lf 1826911)) (node (node (lf 9961593105864873607174) (lf 3358995) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 15436226662) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 18143619751945) (lf 3309885) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215841098488869093392) (lf 136354072559706) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832738501) (lf 13355938164705535475754)) (node (node (lf 14832345237) (lf 3359079) (lf 14832345237) (lf 14832345237)) (lf 1405154423310975000) (lf 122060287819926) (lf 62129856897071))) (node (node (node (lf 873787397950718084) (lf 140754468831420) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 16912523388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325087) (lf 1843297)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 126454038577176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 40136939708425) (lf 1062977070778040484)) (node (node (lf 119309428007061) (lf 3375433) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187603) (lf 138553901154406) (lf 3557187603) (lf 3557187603)) (lf 14966989007) (lf 1071985919098699946)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 52233044189211) (lf 131407411994799))) (node (node (node (lf 1237127) (lf 141303956250849) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 14630838362) (lf 127005338427555) (lf 127005338427555)) (lf 17248526497) (lf 141302345490593)) (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 102266661453876) (lf 11879686309) (lf 11879686309)) (lf 12175328519692063694914) (lf 128108608413863)) (node (node (lf 102815008792731) (lf 3211601) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608782356) (lf 62127843418185) (lf 68726792429645)) (node (node (lf 15100813471) (lf 3424633) (lf 15100813471) (lf 15100813471)) (lf 103916399648923) (lf 999920078253801626) (lf 132507192107217))) (node (node (node (lf 1679505) (lf 3482023) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 10201735192) (lf 128104447402149) (lf 128104447402149)) (lf 5570650179) (lf 7181492323)) (node (node (lf 99516339658901) (lf 3309873) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 136905372803241)) (node (node (lf 6241361947) (lf 3342685) (lf 6241361947) (lf 6241361947)) (lf 12819308723) (lf 1522266157645053970) (lf 132507057823949)) (node (node (lf 12013838499) (lf 1105925) (lf 12013838499) (lf 12013838499)) (lf 68723570860061) (lf 123709890977997) (lf 9445818464106941382832)))) (node (node (node (node (lf 548883) (lf 1153058409375531192) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 15033475168) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 6510338079)) (node (node (lf 1302663) (lf 3195157) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 16107315312) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 1603340847750594596)) (node (node (lf 10330320810210796666888) (lf 3309887) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030849709) (lf 128657893703776) (lf 132503030849709) (lf 132503030849709)) (lf 1695823) (lf 131407546245323)) (node (node (lf 2214846487) (lf 3506535) (lf 2214846487) (lf 2214846487)) (lf 12416622745) (lf 14899789974) (lf 61030076833839))) (node (node (node (lf 303109) (lf 7449862207) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 1187975) (lf 56628003282983) (lf 56628003282983)) (lf 17248542909) (lf 53332555735073)) (node (node (lf 1204243) (lf 3522845) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 138548666662936) (lf 4094009387) (lf 4094009387)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 7969822186296669536392) (lf 3490121) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170915) (lf 136355548954736) (lf 12148170915) (lf 12148170915)) (lf 16040714443) (lf 62129722712141)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 52232909905947) (lf 1080995317645164718))) (node (node (node (lf 684626317392527492) (lf 1157563659344281824) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 1153025970829459632) (lf 123709890896033)) (node (node (lf 1220629) (lf 3424553) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 125356405981236) (lf 15906218149) (lf 15906218149)) (lf 120410282221763) (lf 1071984270166999206)) (node (node (lf 120409073885339) (lf 3195219) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447603) (lf 101553901283135817486237712) (lf 110016824881924623630434348)) (node (node (lf 15100813465) (lf 3539321) (lf 15100813465) (lf 15100813465)) (lf 105015911211163) (lf 53332555817037) (lf 132507192074417))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 12080783412) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 7181459491)) (node (node (lf 6641530511650192507012) (lf 3473717) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 15033172040) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 1117020816129425576)) (node (node (lf 4093878293) (lf 3408225) (lf 4093878293) (lf 4093878293)) (lf 12013854871) (lf 14832672917) (lf 139104127590605)) (node (node (lf 15235080355) (lf 1187845) (lf 15235080355) (lf 15235080355)) (lf 11658900734477227884572) (lf 16980353243) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 208915598770236) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 15101321435)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 16912621692) (lf 129205167038635) (lf 129205167038635)) (lf 12027628456416746422278) (lf 128108474425541)) (node (node (lf 10330428900450345582600) (lf 3195205) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11879686313) (lf 126459138850916) (lf 11879686313) (lf 11879686313)) (lf 6375989323) (lf 130307900137643)) (node (node (lf 6375596059) (lf 3457387) (lf 6375596059) (lf 6375596059)) (lf 2039993) (lf 16711950553) (lf 7449927727))) (node (node (node (lf 1351813) (lf 7382745150) (lf 1351813) (lf 1351813)) (node (lf 10847144907794593103878) (lf 11275395112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819243169) (lf 1585320401457250336)) (node (node (lf 1812127763) (lf 3326241) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 119858042454056) (lf 7315267629) (lf 7315267629)) (lf 1477224663142137864) (lf 1612349146651181094)) (node (node (lf 50029859676187) (lf 3244363) (lf 50029859676187) (lf 50029859676187)) (lf 1466515) (lf 8781650092566125297862) (lf 59930565189677)) (node (node (lf 53328528793629) (lf 3539313) (lf 53328528793629) (lf 53328528793629)) (lf 34638576115755) (lf 12765561280206010400794) (lf 62129856946225))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 31339370061861) (lf 15704580202) (lf 31339370061861) (lf 31339370061861)) (lf 1153024871049330848) (lf 9445746397716005126304)) (node (node (lf 10182728842672787832836) (lf 3162411) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288719403) (lf 136351522422836) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 136904835916005)) (node (node (lf 120409073868947) (lf 3359067) (lf 120409073868947) (lf 120409073868947)) (lf 103916265447573) (lf 132505178595533) (lf 132507057873101)) (node (node (lf 2885984291) (lf 3391869) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 68725718605853) (lf 132507057660081))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 1187912) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 42336097181763) (lf 15369789635)) (node (node (lf 10268893331) (lf 3211577) (lf 10268893331) (lf 10268893331)) (node (lf 16040452267) (lf 16107044936) (lf 16040452267) (lf 16040452267)) (lf 7315628109) (lf 61030211084387)) (node (node (lf 10805813403) (lf 3195235) (lf 10805813403) (lf 10805813403)) (lf 101167016493206) (lf 14497120404) (lf 8855504637150434525356)) (node (node (lf 1351717) (lf 10201636888) (lf 1351717) (lf 1351717)) (lf 16980091067) (lf 15101305037) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 141304224653501) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 16107217008) (lf 125906229502117) (lf 125906229502117)) (lf 12819325087) (lf 15101321375)) (node (node (lf 139273) (lf 3424537) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 10201137176) (lf 129205167022243) (lf 129205167022243)) (lf 15503777987) (lf 130307766132901)) (node (node (lf 119307280507029) (lf 3162439) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855234388183685070992) (lf 138553766936676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449862223) (lf 1071986469458690218)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (lf 12416622761) (lf 15101272217) (lf 132507192090799))) (node (node (node (lf 188423) (lf 17249050873) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 12483354682) (lf 11745435815) (lf 11745435815)) (lf 12685090977) (lf 123710025212065)) (node (node (lf 82814444134824463330082835) (lf 3195173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 128654135607336) (lf 11879686315) (lf 11879686315)) (lf 58829979623499) (lf 128108608643271)) (node (node (lf 50031738707987) (lf 3457357) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834789) (lf 53331750412361) (lf 62129722662989)) (node (node (lf 10625756950164884652048) (lf 3473779) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11584834534455803985946) (lf 121510733373595) (lf 13577312605488510795824))) (node (node (node (lf 630829) (lf 3326211) (lf 630829) (lf 630829)) (node (lf 10920688686960707141640) (lf 16644104312) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5570601027) (lf 6913040483)) (node (node (lf 10268876947) (lf 3309867) (lf 10268876947) (lf 10268876947)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 136904835915945)) (node (node (lf 1286173) (lf 3195229) (lf 1286173) (lf 1286173)) (lf 846777897163571348) (lf 1080978823360118928) (lf 130307900350637)) (node (node (lf 6644129827) (lf 3506557) (lf 6644129827) (lf 6644129827)) (lf 33539064504365) (lf 12839492374438441861148) (lf 9445818464107210014928))) (node (node (node (lf 647175) (lf 3244303) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 15033573472) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953832472922519257092) (lf 15504007331)) (node (node (lf 10671546515) (lf 3440955) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 125358956118106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738507) (lf 59930565173291)) (node (node (lf 10805813397) (lf 3391845) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 14967054487) (lf 1957999)) (node (node (lf 29140078370853) (lf 12080685108) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 139103322218653) (lf 25233924152))))))
set_option maxRecDepth 524288 in
private def p2471943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104c1ee845299af30ac4ed4cd5902a334e64989d699a31ec43f24ccf96822602666c0870f32220c4b589a6999702f40a1493393a224ca5ffc84319922f743b58bfe999320a441386031861317e2ad8c5e998f0e4c662c24304f92f762058bdc9987141428186a499831e8c12386ce997f0e4c1b94cb9997232f62fe876f104932e66058cb8997707342ff86549973209441385ff17b932de5b884dc990f12846434cb58a1601d42ff877a9967127c366858f0f461e84081809a995b02a40568a7f0b2e1962655ccab0ede1dc46564cb18ce61aa2657ccab0eda1dac656cb5900ea102c4144cab904a209c2048b5899530dfc653c04d022d32960d081ad08a52d662fa8b589947122424d84729323206c4ea886d132226e438285ad0fe12f86203835e91d72f844754ca18b2a162a64fc61d0ca132763038c9b8efe20c264cc5f70ae1325e18e844e992b2da43fc4c9390c632464e287f8991f08ec1bb4c8d98521fe2496c9b31259322e24e8ba10da53226195836090cf24b443389cb0ff1321e3d086cc990b08ac3694c8394321ccc50846c98d921fd2640c2cd00e931fe1d3880a98fb19ec3664bef84560dda5f0c9d911992eb65c6897c921b28546308a10910b021c20c8881134a2432434c22b0d75016633a87f4800303c45d68a2100020e0c5f0802f005a23ac5d5834914020c8460b841b07260dec4fc822b17dd00065d68a2101e227f45f8832b07160ddc2098001070a27e41218a150ff22714431897f106631843c2878d1422287450c821d0dc619d43a986a680032eb451080f113fa2fc4209805913da00b4015800113ca1ff44e589cd10ce21a449688a1106a045c0cd888501e606fc44a89d1116130f62898c3c98f70e7c60c4be7873e2f9a4b4c9d112d131e6188844c98d700c40158c6a98ef0cb41f8835c989f0e7c18e844c910b00c401586070c5a163c2478c4e90c3021c430888498eb0f8c1de4c738a9618da638c7f30e3d31be0ab85ca975b164c5d68ba698db11a42514bad8b2603c44248a1d107e28944258a0d13de279c018802b1712162c303848f0a6228142a584af125621944b886310b9a17442b88a0908d2188c251809b04962eb2635c54b096d31a61c8880c98cf1d9c03a48d5880e20a2435c86b11a931963ca8830919f27244674c6398ba206241bc60d106d3186018802f177d317e3b387e898631dac6184c5d967e23b262dc78518b3197c35a4c578cbe1ae262ac65f0f0a1ada60bc41b182d314e12186ce98a330cc4664c4f895e2812626c60b18971e144184c49805e00b40158117069a227661b889c988f0be404d4c4590ca25c2621c5931875310636d8806987f183431b8c3d8a2a20c261dc3a3101530e608b88a110d227343fe4c3793b223aa61ac6170b1130ce4ec897e98631db403a4c2f939a30b64ba88a08d7b1e3435e4c2b8ff630a643289c6914b27444524c27906a147c4194c25810e050c43e88a793a6229a611c33307ee0f525d2cba5096d30862648472983f20c41748418983b104c41a4c1b8f1220c260cc31d08a9305e1998374982b1e2c4194c13891601d2608c32b07220dd2468c86711a1303e31084d90b953036242857098171dc403a4c098dbe301e1d58808980b1e54601c60d10613006303883097ff18044124bfd938a2fee4ec89d697f3165c425880697ef164c4064bf58b26202a5f9c60b10692fc6195838b06e92fbe017802b17db2e641304bbb977623425f5c6230b1d2fa6303883497cf0c7422b4be58bca1712479c86b11e52f8e1d5831d04f92f864318bdf938a1ff25eec40900e92f6e017802d17b31ffc4e289d911d60d225ebc83f10152f561d2880c97a7260c4774bd18cce2f3e3c686b4979b1e144194bcb971a270a5e4cb690ffd2f1e3e08bc5938e27244d74bc38ba220625e0c4950d692efe32f8690977b24b45ddc9b313952ee62ac8656976f279c0148bb5866e0cd401348c9938223225d9c83f17630e5c4044baf877623ee43688fa975b27bc4f3839706f2108c210809a97570c8c5d4c02f005a0d225d3c39710152e665cc88d0974b234c497c869125d2e8e3ad882697431dfc4194b9f8746212440449239382248a5cec6670fe12e561c58b949737123c35a4b9990ce272c3ff4b978ffe2d9e5b388ea972b101c22b4b9386560e441bb4b91908e201a46ec9a511b92e3e19183e306892e364f189869717197c3474b7189fe2dc25c4c5930b112e1e49989d112292e1635486a70a121da403a4b798a662de25c1c29f0e4d2e06330872b0e0d2dfe33087330e092df64ea8b7b93c626425bcc2fd01352dde33f802696eb19843864b738a020b1403a4b718a0220925b7c3c70b892db623a847296d719e43fa4b6992fe2d9e4ec89c4931b26cc4c64b45968a004a5b2c34516c707dc3554b6187aa06c42e24b5f82ae171229bc48f0a6d260e433898296bb19ec3fa4b5b8d561a94372822096b317cc03a4b5786720cec0134b558e3e1c9c168850100e92d4e43e8b5180c22d3e42b8870969b1e0435b485190a2004a5a5c68109b61c925a4c6810d06009a3b1c01300c221444e8886e8ec31d8c3b08074968f0cb41f883d4968b021c42a89d310f92d0e43e80869683205459fc86513b52cf6236846b0e392cee07e858a9673090c3684b3781d615da59ac035018605e40ac808900e9) (q (ReplayFast.packedGroup 6 0x29ba4e3c585093e02b405486591b4e276c4e489c71a821ff26d3c9f3145e35dc539884d16ae2a3c02c8d7d151536964f98a2f0716040419580270492085c1b98da3885e0d726cfc0ad0152212c32c4d9b811628bc0468a8709461e140128391065620343728833049a366620983729b2b275c40a4d8590862a3a403c80714ed346e1be8132900f201c6ca882114f6173468d8a930c1636126cac8071526366c6978a7b10c602b405485cd0cb229fc41e8a8f14ee36063058d4a907b02b40558d80900f366c6978a7b10c602b40548d99151e367c54588070dae2a1c3c0883d1b2926c64d989b0907b20f432c48079b36367c5458d99151e34bc53d8807107a29fc6d0c60b1a2d367e045806513e60234033875b0cea1c7c38e84dd004a11ac1508b5b1b3b0cb43fa4d9b8efe29ec2fc8d949b331d9405680ab1076365e37087e89b2b29fc6c9c60b106134be2c88d2e9b2319cc10e86d90d51357e6af86aa9b1f20cc20984529b1b1cac68a4d8b8db21a9243fc87f010d36266698d7c9b0f1b543524d2f94f6018c0338d2f0c0935fe6bf8d469a5f361c6974d5196ae35426c3ca7f1a7729dc3058c8d015a02ac05485cd12e2351c4188835151e1dfc20988431a75361605580a910862a3c6a389711392271c400883506fa104c2264d3b9a761f926c1c78d106136063b287e49aff3114400497392ea25ca6bec72d10292df65be87069af702a405383a70b4235326bbc3e3103135a639487e496831fec39e8b409aaf2e344ea49ab93c626aa6a9c7af0e393536075813290c7354c54987f91a9a2a3c6b48a970c0e173405680ab0152023404489c510c6275c4188835103220543bf841307ba1ca43f2863d0c4a11342de838b14de0f8c6ab4d7596821fea6a6cd69152e354c54986070b9a353431e8d7706fa35d4195833314de29cc6bcc3e319c135d66ba88309aef02ac0548835082611526a6cd531526181c2e68d4d14fd354e6b48607011a022451789f30b260e5c405863d0c4a16ec4248a8f1aee0cac3fa8d79085e30440808d529af328bc4f9835f01ca354e5a48d529aef02ac054806500c620c441a8d170efe1e142098a8b150e113433d872708220f143fa4d759a2e1e145458b5d150d35ce31988191ae32fec4b74d6f872e20326b6c0a9014e03f46b5c39d026135a604680890bde17e43124d678f02199c35a4d6586660f4a699c48f1a65358e0678d5a9ac303941b14d5f843a1bc26aec0fd1941356e23a85769ab3080c5c54c7f8b3631fa6abca731aab0ccc1ea4d539a2e2a2a6a8c3350541353e394868c9a9b29dc6a5cd471a9331143fc4d478a9618c24c5c9c91315351605480a71a8703f41ca81309a8302a4053837d0706299c69fc0fd02612e5605580a9172934f619583d496ef28bc4f9867d16ed34ee4118452988b31144e34d3987ba206269bc3850ffd34d63bf87e29a671dfc35a4d29873634a2698c5ef0b8534a605580a719892196432859514cd219612888651a5234be2c98a929a5b0e944044d2b837218da694ca8b1a4f1984692cc950d1d21be03084c3126621ba691c7f91525348612486d29a3f09243684d1d8bd220a268dc84514fd34665478d178f0620c24bfc7fd138a218c4bf868e9a2b1984347486595161ccc3958a97151e210c4324d1389be172a432c8650e522a2c3998827152d219654588650e662a5c203859315260f7406782511a2521962c98a9307ba033c12888651a2729bc1c18cfd972e0d32432c3dd15161984347898110ca276c2038cfc9927276c42bc86513021a3a3bdcb3f19f509466498a9304a20eac1d18a6b040629ba128ca8b10ae218c6498a93135a0944404884b14fe1dec4248a8e8ef71cac3c187b90a9629da128ca8b03ee198442b88631312324c5498d1314d6080c5378685015602a403380651006115c22a8407152e1dec12886db151e33463c18ce484a3324c549880310ae218c4d68989151602b4055808d011609446688a8e84a32a1c3998a6b0cc21e0435b82510f75344e05580a704ea09fc11586e70dbe2a3c5a68a86967f2cfc4c04d0187223402688c54b0f71343e2a587c29927324c42b4d0d8156029c12182749a1717342bc4d0588fa1a32681c733103533f667e8a8a90af215c53582031a0a340a684c8411059341e394882a9a0b0e2c5374d0390ae29ac1018a6f13ae07dc5458d03152e1ccc40b83dd1a01340e42b8a6b040629bc0fb84071a030cac1ae4cff865e0cc40134cfd952e33ee399881699f31984395868c90af215c54381f70156029c121839304e933de209837a90ab274c42a4ceb8a962d4e3c187b890db2d4c0434857951619846758a8f0e561e044bf868d0b262a4c3fc89c310da261c35b81d5049e27bc3fc89c3138e21b44328987135e1adc35a87b90f76116c27684a519ee215c48b847e99ef0b6451588c7046533d6386870709d6130a677c0d5068d33ae0fb8a8b0cc202ac0538ceb152633bc1be8275045633c435b8cf3930e21b44e187f899e31e345454cef951619840fb8ceb152602ac05387ff138621b44c3839304ea08ac676c78d0d6d33ae05580a70dce0e6c13f4ce98c0e1712673c86f00c13396209883290a7181c305885299c7106c2264ce199ae20625a0cb41138d337e1c28a6a99bb32543464cdb87061ff2429c5c314f52146429885099b3) (ReplayFast.packedGroup 6 0x2a47014db389fa36ca732c6e51019398e1998df09cc31e0c4194e5f89b2170a72ec4d90e492e7625086d2937727644dd8b9c9cb71d544134e5989b21c7272bc5350a4e1f9a72ac7e10a521fa2729c4d90cf61e9438e49979366265a4ebc9d70ff93946115848f0da1393e10d827e9c9b1c4435348ed939223b2725c21b0d4d38c64e2899393b2264a43ec17708a121c671a8791010e21f44e988711c621cec39c806093af275c4e24e4983560f52723c55b0cad391606881109c871d5c3ac80749c831ca43dd4e3f8ec2209a71ec29707a538ee0b8881890f721ec0434e39858a0a8a71bc4b5096e116c2414e358bb638ce1f588189c63205c40a83eb07d217640304e2f8c1e20d2716c0d507d60d1a70cc3011c3138ae0b8834690ef01844b588769c5332344d74e278e521aaa712c72d102d388e2cb880a9bf337e43dc4e21839a114a42ac8550025246e4b5891a969f0c1c0308b4f11c531c663883d29233270448c4e1f87ba033c1a3491793a6245a70ec3f7104d386e0f282269c3306d42264e1783da07ac1e94e15891e1b32709c5d1102938461ee89d793b2275c40b4e0f85820f4a706c2f307b5382e3058d829c130a7c1e94e07843a31da702c6b7060208ac13a4e03833e05dc0e84e0199e61ae26ffc6e7101126ae3728808930f26ac4c34dfd84d211526fdc4d708e537e640b8df797f626b25aac3db07a605ec5aa4c678e521f0a3bac76918cd1dce3b980730ee937d6183808710f6238248fc9d1123d37ce34786930cc611fa6f8c24306e537be124837a9bdb01c403787769bd717bc4148de98b8a170c168817b16e201d26f3c1ad03622e226e1c9db12e2176c6e188189a3f19fc68f4de58a661f8a6f1c6030c0201d26f0c5fd0bfe01d26efc441085e0dca6eec54b0f02376e39687b89bb31fec5e586b89baf108c07c83749bab00e43544d2d8dce34b26e9c9bb0fe1374610886a6988f01246234dcf806a00e42bb4dcd8dc21ab26e5c89d068d37262c9857497a7080c5e98d589b8f297c04d4dc5835a163a6ddc65f0cc22c826dbc17b0b9121ee4e8887a97a72f4c1a24db388d6137a5d6c6b5175a1a326cdc035030a30c26c7c035007215e24d0c9d11341344e191834499ff1ccc40a4c938e5220525bbc33306f52d5e4f98a2f19fd0f461e887f4900f1ee440389ac9693324c40a4981939226021b3c3671526164c1b38a93174e218c1b38a93023a16240808b570b0a2ddc3fa882110762a3c5a484131b75227e4e4889e96ef36cc6898bb49693022403189f3145e023403387f316ee2d241e981589a2711bc2e54cdf909231025a4cb490fe932b64248c3a96af0d9c549886316ae189c4258cac96af2a5c1b38a9310c6173453f859317122d5c2c24b49969211c46894b578b260e5c4058849151e20346b68a67091e04045ab8a8f091e2a1c6a88a830dca337a6a8c73d18b6355c40a4cdf951e018c4f98a2f011a1bb463685771b3603ba5abc6d70dbe29dc5418a6b0a961cf40268815096a24ae4ed88a1939224aa1b3cdbd0ff2228454b8367151e04742e689c513b2275c40c83dd102a1ca41be80ad015602a42268413083620cc539877f1aee1f8c537832b16ae0d7c54380eb0dba337c53348a18ffa2a5c2e689c513b2275c40c83dd102a1ca46c7811d11422a1c5ab8a6f1aee29cc199841b07aa0f4c0ab87f516ef022c03289f3145e36da5abc0ab0152022c03289f3145e0cac1c5844d06be104c07288330efe1e345458b491aa122862e689c513b2275c40c83dd102a1ca44e6897511420d9c5478863015a02ac0548b5714e635dc537832b071611341af8413019e15ac07588330b12299c3bf80f114ee044c3f1804d0dba29aa5abc729023a0ccc20d8b5707aa2a0c2df81570e66271c5bb8a8b0f961c726c7ca9706ce2a3c05680ab015217343fe89c513b2275c40a88190e520f743f2877f1b1d2d5e4f98a2f0ce61b543fa86a509122d5a6e1c16b0c653706072835e9b7f19d43524d518fea1c7438f84db1aa136f62f7811c9b13008c0638d1286cf04742e685ef152e362408e85e50bde2a5c3d987f7015602a42e68dbd150e19ec3fa884f0ff227144ec89d710320f74229836708ad36f608e85e50bde17343fc89c513b2275c54b87b30fee02ac054884f0f0a206466cccd9106536ee6dc88328e371c6c1ed4db98f0a1e0c543867b151536de0f98b49054536d604480631b612ed64f98a2f176936ce0448063066636c619b81589b1336245454daf8ce6369a6d6c41b08a536ae19987f49b5308ac65f4da58efe1ee26cac04d14d534ee4f98a2f19fe1fd2697c3a90899201e4ec8d94823b201c549811d0bf229fc69d8a7a900f201c6978ba699e333c45434807907e04766978863015a02a403180670c0a1964403811d150634bc03180670c0a218c05680a90cb221345478a970b9a367e39e8cd4938f02b405587290e661f8c3cd8a8a900f212c5494587847a1b3a08ecd2f100e018c0338605152e218c05680a90cb202ac04589f3011a17346cf8a93138e2a1c6d28a6f1a821fec4e289d913ae205440c872907ba213454787af0f0a35f44198a8b082619d438e844d09ba008c235846f0aee161c08e80ee9b4b173443189c70b0a36942388da786561fd26d2ca2f011a128a4e3ca93015a02a432c8a970b0a162424f89c71b4a))) (q (q (ReplayFast.packedGroup 6 0x21b2777c7f306e93bb61c087fc9dd7288c5498edb16553ba636d8808827f04fc3b14ee79a2e2b02769c5a11da53b965548a6713ee3b6a771c89110e53b8619185d30b9e339c1ef834b1a2602c41bf80d69dbf152c25a4edd814a028431b4edb9da2180c3008ed98ec22f744134ed794f6007c00d801d12bd24de49b84c49dab0c8c4a74ed3875a202a763cec702813b46412882908161d82767c33504993b360de885f11693b2e2628859126d3b2645881bc9d8f229c5a14ec585221c8a761c57708d2162a760cb130ba22c1a75fc29f16a9150e2a4854310d93af65fe8cfa9d7703b4202835e9d730e1402682649d6f023404486249d6b06940e84eb38eea01d424586aa9d630bdc17d81f49d5f0a7c721871e9d5b390c38e4eab813214b4754c72713d60a82753c5310a5a11ca752c06d00d218146c74ea38096011c2c54ced8cce33b2750cb0f0ba22c0a74fc7810e093a760d581589d3736ec399868c9d3326944ba8e7d8cc21a3273cce7d16521ccc58d47218cea12242b88e790a1613fc039872119460a8404a86249bab00dc6ea4e97803219d45198e7a9d2b152c02684b49d2714d43128095035e1ebc361858a9d2300dc01a83609d1f1a0c746c32f0fe93a2e31284a3035e162a744c7cb0fa61c72743c6810fe93a1633e86cc9d070d7c1b2832f04453a0605380509cff01440994e7d8e5a1cf458c4e7b8cea122426d85790e3a27ac2e4875d166939be5618ae915ae308c58e49d99cde27624f1c6750e3a14b44f14e6f9cde205273cce750c0a15c273bc0390912297a73ac577030e15c2739c3310fe928ce43185ed146539c608083749cdf205c1f18acd0ba22b2a736c31f05960afc38f4e1b92be17444dc4dd388d612145294cb99aee205439e8ace99671bcc3674c2387c61cf451d8a6398ba205a52fc04700920de252dc5c914a601c40ac4a57809601243694a538e3a27ac3be4a4f9366292e0f5837293c719d44f18a478e3e290e35589e783ca279a51fc6750e3e1a9c0f889e69477080c5c74a378aee15d42838a338b7617c44f58074945f0d841af82cd0445063e0c7887a945b136c26985bb13e712342b849d993b220524f5c71d058a1c9a4f3c2c10441278e59e86750916137438e49d995be174456e49d384022e2a4e8c67d196527264228cb8804f287c01349bd944e26f24dcca0f137126ce51189b2934b286c4d24999940e26624bdc9ff12f525e64fb897892ef285c4bb4975942625d24b5c9fb12d52596501896492bf282c4af49c18836308a04dc9f3013525664f9895892af27c44ab40458066011201dc9e9007524460148910937f00dc70d405180660142027c033009d026e4f5809a803f007c04d401d803a026a00dc01b0135009e52d8026937b298c01349b99496009a4d9ca5f004d269652b80269333290c013497b9476009a4bcca33004d25de529802692eb293c013496b946e009a4b2ca3f004d257e523802692b328bc0134957945a009a048c091004d023e04780268097012c01340498092009a022c045004d00ee01d80269223279c01340938126009a023c047004d018648880608027244400948b7922222da043c96b010d21764b5885c92ab25ac4b2494992d6252249dc96b127521d64d2887490bf269442f485b934a216a49cc9a5127124fe4e0893e915b2704456485993822162460c9c1118122664e0889891232704448467193a619c245dc9d31175254e4e9899892a3274c4af493593a624d246cc9d311b122fe4e988be911f274c44748b993a222e2484c9d11211235e4e888d6918b2744462489593a222523f8c9c90fe1253e4ec8dd29113276444440bf93b202fa4a6c9d912b123f64ec88fc9287278c4a1452193c61482443c9e3110d21e64f188789227278c4ab4175922605d2440c9131101240e48989029147244c451488b92ea222a441c975110513e64d984f883c326cc0f047f1937a1fc24a1c9b90fe125064df87f08ce325dc338493f92f219c245ec97b0ce1159e4a985669177253c2b348b9929a159a457c9550acd22b64a885668a43250c29044f9927e13e2445c94109f1078645e81e0911322ec0f04887917207820bac8af02e9220e4568174817f222405f4881911602fa43cc887017d021e441808690eb2204043406190f20182439c87300c1217e43a80608027217c009485d90ba004a42dc85b0025216642c801297071a0c5c14b498e7a2d225d6c65f175932ce00f8cb2995f210c6574dd98cbe376235ec6670d7939ae3728c069bdf0cd46f74dd7872a375a660c67f198132ee4228cba994719dc651430981460c22185c0a3061506f605081bc837f02840df40d7805a035a06cc02d01b10c1e0518306841700bc1054207805e081a104c02f041103ce01f80f2846701041194235808208d211bc041046d125e02184968933010c24c447f806211fa241c0310905120601884808a9b02942a64551814a15422a7c0a50a9d154e05285529c370b0470d4e69907e3872733c3a318ed381e1cf8e069adb166c6b64c6d809631b2694c6df1a51128e02584a280a301140284561815a15822aec0ad0ab9157e056855e81df00d4077431f81560c7a027c045009d074605481d096f3012c5bc4229806e08a2126c0490499123601c848c844f00dc1134223806e088a112c0370449088601b82209c07) (ReplayFast.packedGroup 6 0x382c6c987f91de61e4c4648235138a22263308323129e3c642b2885903fa0a1c4444ef38c16364c3c9879110fe105c41a472183c21c845848b1f0c16289454a8a61122a2f3e7948b32922b080c33083810ff627146198c370d1e3bcc689472186461c8448a86070c162bfc58386610406164c2c2880b091e0df41298989135a2f3c5808c4115da2c143958cea922b1c8468b89149e0b2a14528886c922b3ca448a4dd586361f9248aca2315262ffc597472186460e04390860b15fe282453c866104061fec4e28c33186e253c3478691068a0d2405a87350e6e117c1f088b919cd1c861c083230ff627144e18c33186e20d44188d17082e10543c8872115fe291453c8aed0cc2080c43a89430d220d2405a84790acd1c861c087fb138a30dc4a68c330e420e04191866104061a3c1a287290df20f741da882d0b9a16d2390ca8314262ffc58d4253986630dc3488d630691078679487210c0e094c58a8a0f14fe2ae457e8acd1e4e18443098b0f06462c4c1c08a7f14fa283452486850ff627144e58c371e3226c449681e1161a24546ea8b10922b2c4c5778a7d141a29243c18833082a21ec4308915124a126478f8aa3009a3c14259854709053c7e2ca8f1b81fa1622129c7210c0e3ca4305860f0c1a2adc5658b09160e282c53d8f2716060e0453c8a4514121a1457687fd138a272c4e68c37136224b44c68c2d04a62c0478d8b051bab1b546ea4f1b8a961e0c7824253986e0c8c53c8a4514121e343338ced0d6a253c117822d091e124c43f8859017202d42c283490b2a094c0898aa09e3319b4786c563129d3c2e0de86389e0b0c8c1c087c10f720c14181872f10f624546738e3707c209641a241e1931a0c8c333894f0aca158c78186b70f1e21fc42c828703f20782781c22f045a2d1277dc31b0a721f92745c1b910f6245241ec5950ae11c863908b15141e29fc7938b0f107a360c586483d9e3629fc68b8dd516211c86794883d15b2298454a8ac516660e0477d8b270ff627144e589cd186e23444968c2d12e620d44188c650826105c20a877f0f0a1e3443d8b4316622cb43a98a25152a2c2434283b115f63c0c5578595072a03f42c583750b120cd439085311d153c0e48a8381009a3cb429c85450fca3b8418086331e063ae277dcb091df619cc54b88310efe1b343678afb091e128424f822b0496092478489bd0ff20cdc00d89cb1bae23444968aaf009a12d4131854b06021f9c5984efb944a2a5453086850daa1fec5988afb139627346a5854b125a25cc2e986371b2620d43c58789082e21ec4588915037a0134796483d907a27fc5378acb1e4e2b4c7828f1e923f173c65b483d907a247a65bc5450c6120f63578835106231947868417082a1dfc3c6883d1df63c3c3fc89c51396273461b88d1125a30b44b98cb713f63c9c55f4cb7907a3c2c1c08bab196d3c2e33a8a1b17fd32de41e8cb71b9e2ffa65bcedd0eca1a142ca8cb71dca2c0c52a804d10fe21ec5a189191e5a14e42a287e51dc20c0431982651e0706ec7814dd58ce637543b28c870d4a3c2424587e917ba0c6c6f1882c9a832c947768abc923f247c4188efb0efe350433986cd1baa1b3c24784a1093e3c2478c8f211e163c3c2a582490ff2272c49684ad08ea3cde35486a51e6b0b3c1104f218ce620c43bf883508261e0c5828ac10492295c79a8337072a39c278cc7650fbd3c26661855c9a83285c5438bff1e19247e48f8f191e121b547858dcf06463bec3fc89c5186e3cdc2b88f2109161a746a08bdd10593cde2e6811d1a963c9c57a4f219e4215d278ccf371e322c0279bc91f1b9e3ce436a8f3b1e6d3cf62b8882d09162f7279dc835082603f41ca858b0d8e0de279cca871b261e0c5ff8b229e630e5478bc0fd06e9247e2ca891f1e621b5478b8f379e6a36845604f3586461a1441a88311df6345c20b84150f220e043fc8a1d151a296457b8aab168621ec4e289cb139a013448b8c37125a30b44b98f2d0a8a3b8431981bb16a23cce1ef81ff06893b8644785d30c5e2d4408a81ff1dc13cc63428b2516022af45428a51142a2a9c3788af307021fe46c9804d0eca272c4e6877f0f261e44468892d12e620d420b8b43010e245c4658f2d0a721f941808f2f84ca098c0ea82369e5b18c42e78e36923f1a1478486730daa3c2c65b8b2b14322c0c55f8af51e462aa43fc8d931a9601344e587890b9e24b425a84b71c6e116c24c891f122932de3ad8cb7104a04746f18569006e1aaa795cb09162a2cc46268b269e53164c5d34f278eb632dc6f188249e4b15942b1813d16893c8e594854b15e932de3b88675104e0b3416186ab0e3e1c94244852f196d3c862b880cf0d3a0d1c1ee882c9e1b20c47868d170f1a2c8a78fc8311a2e1dfc3c68ad515a21d943f086730d9e1a9c18d824904413c764b986309e371b5468b8b109e331b5478bcd1716093c565888c4b16193c4e5988c4b164d3c4636b8bb09e1f2bd45038a771db53c3678487851e172ca45478a1f1db53c2650b8a871db62c82783c6730dae1b32782cd930f061e3456a86d515a13c0e0ff8ce69e0312242394eff929e324277ec6730d493bee418877f1dd6345c3c68b2f164a1d9436a86730d4a1f7c366848b1df314942ae4ef786061f0277ac68f16861cd45a84ef3906a20c43c887350e6e0f84778c417082a)) (q (ReplayFast.packedGroup 6 0x245648a80bf958a2ccc652860d0c1e181c1c087fb138a30dc79989cb11a20c8c7b780be9ee70d1c0b183bc9edf2b1459983811ee63cee61b83490efe168c78f8aaf01a23dbc59686750fea0cd419b8f3b137a2c9c26d87850e3a1d4c5984f6f952a29843c98f6f168600443378f759176253a7b9cac516660e040fb8f7183f22b147b88f6f9e3e2abc54a8a610f1a1e0c3c9887b010e23844658afb061208dc7a4c04d04c502fe5628b3307021fec4e28c371e6627344b989cb131a23444c988fd0b46289454a8a61064620cc20a8b4310f6021c78f88e111962abc05f8345068e07e406880d51eca21545a884bd0cda253c382846509ee1cbc27886b5061218e411b810704c502fe78f8aaf152a298441984151686104c5628b33186e3ccc4c98381144a0c8c2d183e1076a0ecc5a880bf069203447a48b2d0cea1fd419a8337137a116426d8f0110aa22ec24f894f0cd62c9a7a4cf6f0cda3d2205fc32303ee0d0c05f8f71965a19d43fa8335066e26f424484db1e021aa4355849f0ea61bc205fc993144a289c54a8a611ede1fac33686671e922c9c05780bf01e2163c6f7849f00953dbe38384eb0e193296306860f0c0e2b1459983810ff6271461b8f33139623446198a25152a298458f82031eb60f84652877f1bd63b9c5968b270cf61fd479dcafb1e3e0cd419b8aaf137a013424f8c85990a0982652c9cb11a226c45128a9514c220cc20a8b4310f62d444708f1f1dea0c245578eb915f524565628b33122a329458f4f358d521a940f18f34994b2b141c087fb106a105420b8831138a30dc79989cd12e6272c49688d1136223f42d18a9514c20c8c7b68ca5068a0d1c0fc80cf1ede3d7c59686751eca2d0c6328789164e3cec5984f65914e236414583c10166050a7afca25152a29842d187911ebe2d0c43d85f116a222c47b24f6f906a105420b8831152a29840af817102c605a47af83c10c6a0a2c61e88d91685329641a8415082e0f741f08ca49edb1dfc5628a97144e07dc1a480cf1eda2cb433a89e70e4e1c7c269875f0d4601d42f885789edb1dfc54a8a611a2e1e343c88b31164e21ec36a867311c21b3c1848f6b84560972652c835082620c46528c650f121e445938b31165a3d363398f3b8ea63cea652ca25152a29842d18b4310f62d444588ca51ed22cb433a8f630d561ca43a98f4d166206d42a4845306021f0a7b4c77f144e345c3c68f5f16622c9c07186730daa1b3c3548249091201227b3c6750ebe1aaa652c4e30b4632947b2c5791ec711d47a68afb037a15147b0c04d096d32963bf8a97144e17c403a8f5f165a19d43af871f057e0a4414a89eb152e16fc26c84db137a0cdc6524f5f952e289c68b878d16622c9c7aec7751eaf19cc79dc6d50d4d245659983810ff620c43bf89c5186e3ccc4e68973144a2a5453083b11eb624541f08b2d1e762c9c33d87f5066a0cdc4de84db13d61c9c150824b1e7f127c3694ef58e7e15243dc4ee78406197c6ac87971e7d37ae33087931de9329600d8ca5019937a62f78d8f1dce37ac1c08a931dd637a465786071ea937ae77385ef1052209416883dd1b1e0ec468c86071bd617142e18067011a2a4c59a8f5b0af22a0c3ad8db29a333b9c2f7882907ba20946c78f571eb63d74655875b0eca34645454f5d8bde363c5418edb195e2c6468b8b1a9eb7080c7accb971a253d5e2f78d8f15263bac6578f559a2e2cba7a9c72908ea1a4a7a8c2030d253b9e2f78d8f14d637a43038edb195e3b9c55f4f4f96621e145934f4d944a2a54319863709de01844b385e0984b0b8c6124de9905237a44124ed99da217cc2fa8ed896e317bc414882505a2363c6f58b710eb61dbc03a817b030a17242bc8db78a5a36ca5b8c5ef105220941688d8f1bd636dc0c2807516e217240618e9c9b6f0b442f78d8f0af21424246807508d636da7a4c66f10aa3d245a14f4b8f361b327a4c4150f2620ca7a3ced315453d1636b86e11e872c343c28b109e670e04796c3231e653c3e2a284b69dc33b4c55048898b16162424f849b0c4a025412642358dae32c20f0c1e1046a292458a8a0d14fa283c53f8ab915fa2c2c566820306463ca458983810ff627144e58c33186e234468983e107be3b6c5878661122a094c34786110c26165439a8aa315de21cc6738eb911120b6443d4235846a27fc5378ad915963b8476d8ad29dc3182c53789ff1a2e2ffc56a4c419e32253c5e7c56510b108d60f0823518822f3c7708b1f1dcb2a0c5098edb16313b86796820307020c8c3fd89c5186e0d144e68973185a272c46888350826105c20a83b51dca2c247708f0e9e83080c32f8d5918ca3cfe3488b4309ea2d42770ca9514c20e04191834507ba2eac2ca8aaf15f6013475c830108a606d461f86370c662d0c43d85451dc13c3e61b8349019e25342ba82530b9a1fac2d94ee584060e0461b834507ba0d2479f85951dba3c3c772804d1d72034413083010082114c0da8c3f022a21fc44c80f29e7f30dc1a480cf186615dc23a86930e52209a79dcc330406197c6ac87850d2213d476e8f398e9e01844cf4f2d8c16282c53d8b091db62c0a793c04d10fe12d425b89231e43116c24c4bcf979e3bce7948eea988308d45628a6b13f61c8676d8abe846b07843908abb156e182c11a8ac30b26360c55e8c411dcd08d651a89f914d2) (ReplayFast.packedGroup 6 0x30dc47e8d771c6a0ef441a85d90c1e3f0a12dc1e104b63f6c7efcf2915853f764ef89730c6532de2ec8cb69fb7168c05b837d07063ee620a84170826334c54c8fbd07c6205c7dc88309fa716547ea4fb98e522a6451a89fb13f229ac534877f10e23ee455f40b7946a27e45348415082e0c8c1f18fd30ffa27144e68bfb186e23f46168d771c6a205c68983470bb20aec06880b716a2217c673887710622d0c45588d7133a21c43c481430e9a0f040fe828a9fa728d44fc8a6907c61ff44e289cd17f630dc4b98d771c6a205c68985d905763b3212dcf2904b53b365a88ecd16853f3e3708bb09f6f1e34592425b83c20ec47e9838106fe2ab47de8a9114ba0df420a841708260c8c1f188111f6e23b44508fcf13be25cc7c485cd0bb2176c12d4fd9819e15d27e7c37d07020dfc7db88a111da105420b832307c635dc71a85cd0bb20dfc1c0825b9f9e096a7ebc1ff0695096e1c08a9114ba28842ba80cf0ae22be41a5847503fe096c5a884b70a7e2d0a7eac0fd06ea32841bc8335066e15c423480489f733c7c07e86230c420dd41bc87f3066a1c7c1798ca49f6f2ab47de8a9114ba2a4c5108415082e104c2d1832307c60ec447f89db1b863edc6bb881710623ee42e685d90e521dfc4388b5116560ac43a483c1163a04d40a186751cf617142e480af0e3e14b44d981eb05360de407c801c9fa73ca424844bd882a105c19183e30c1a20bc43f8b4310b22d447b284bd0e7219b43824ecd8c1a245461e85d91d9a18da015c6ff05150006016802b0002044a358c415082e21d45a188ab0d61391627d855c816f105420b83230c1a18ac43a8b43189222ac44d8b5105620f040a180b71c893f467698a308d6335dc2ec83e3102e38d420a841706462d4443881ff05621d2415b83c1028602f4006800f128619c4358825c976f276c6bb85cd07c60c8c1a384af819e3722248c4af13b630a42488b718ffa2a42248c4af13b623b44ef897313aa23ec4ee89971852262c45088cf092104be07e812e89230f8c19183470ffa12442ed8e2d02d22ab4319839516e112463fe83e31a2607e419183471e5a2ea42d18bb70b9a17642484bb794ba105420b832307c6245443a808710fe2d0c45a88cb11ce2d447b28739176e18cc4188d17037a041c3c68309046e098a5dbca5d0c0e20bc78f8aad01a2216433684bd0e0912be6bb8e350b9a17647e68bb711da228461484919f9a0c8c5d48f2d07c60d1c0678b51082a105c3fe8a5d168615d42bc847515f214fc7e780d1009a3f2424884ae9f9f16545564fcd86460f8c5488fc5813e02943fe89c5139630dc4968347019e15e423a8d41896e29d25dbc323176e3504016802b00022ea44788c2d022535065db88ff1aee17641f188171c6a105420b85a30646350401f8009007a29743fe89c5139a30dc6168f2d1f86045443b83c10c56237c41886fb051535062d18fcb11e6273c47788d111fe0f8c40b87291aee17642e68e35082a105c1d887fd14463f34418877f10e22cac6a082ab0e922c7433a8e7b0fea1c7c19a833701220a826a0c8310efe23fc3948415082e168c1918b51168631946a0867b0e3e0a047e283c09f9b105420b832307c6181c3068b4316a20ac41e081350b893f2e47f8d770bb238d420a841706460f8c6898f2d1f8607e45a8887707822d0c46f860d051621c44184bb79aee176471a8bb7155a28c44fa8ccb882a105c6654fc99a263cb47e3c1f90ec5332e3fe89c5186e3cb45a88b430c1a3eda5dbcd770b9a104c1f18bb7199629747ad83950b2a03f45268375066a0cdc73b8570976f28847ad8595072a03f45088375176e3f0624485709997168c6658fc09f8b2d4443b885f118e238c5a1899d115631943c4814306121d340068203046e09727e1c3231e5a0d1c42f80b31156050a7e0c417082a38d47dc88ff07c6205c3948d770bb2104c2d18323076203f47de88311f6e1dfc4388b511e5a0ac43a488e911e60f044a189cf028619743fe80af14462cac58e85951e3e0e5438f8e971d4607ac1bc4ccb9aee17641f188171c6a332a7dfc00d0022159a665c8ff082a105c1918fb91f7a3edc5a882b119960f027dbc97111663edc5a14fbd8c0e3c7a7ddcb971e653ee64b888ab114a21d4458860d1f6f30f40de8636975f3cb41588baf11d13ed66698d769f670a2c1e04f898c6620c431881b50a2a114422a887b059222c4208815f03792dc651184130c0e20bc07e837506f2163c19a833714be08ac247849f0d762c9248ac60d1f1107861d881e1122a29bc5b88ad89f632b543c28ad09f5f2b4c3c18ad49f5b39542ae4fab9052209c3b88b589f530ac41e04fa78cca198c42a491583c20ec448a8b1514fe2dc24b6c86112da18527d2cb110f062c3a05bc0b701e53e8e33a86a69f432cc45e68b269f3f07ac1504f9d8c0e3e6e2cd8f1a9f333e5c124858f0c4232927cbc249094232927cac09f014609927c9c2dd05ce09727c8c2e310d93e3e230894e9f1b11d43554f8b8a8a12b27c4cc3d0c613e1e6b68a669f0b129431b4f838cf61c7a7c0c78315153dfe509875b0eca286c3c18a1e9efb2c6c3c18b189ef71eec3dc83030a853de63b08f778d060a5438f4de99a8e2ad248ac1e11e5237a448a4f6f8efe3ae402682dd04c22d0c1158b510da611f42a2848f0961329600f801b0091)))) (q (q (ReplayFast.packedGroup 6 0x3bb27ddc843143d3c2e1c08fba9dc3150c78543bf90f6150c4588f0a83c32abc4218aaa8017078400583bf1e522ac456b8acd1596182c2e88811076220d420b84151dc2276c4ef8c2912e634dc41a841314da28e4566900115353b865668acb0c1620d420a841715ae17445368a3913fa0ec44ec8819057a0f9c77083850ff631144534ee195ae29b451c89fd1dc22b32807c3e5102e0ac41dd4ef78f163bda806c417082a2d0a1dfcf29077d400e61e851d09693fb63a489d2946f10847c443bf80162b5c0f083b114da28e44fe8acd15623fb41c287fd138a272c4e68c2917f623444b983bf106a370c20b8415114e17342ec900f10621dfc41a8413159a20442878c3f18ca1e443c481b515a22b4c56a867b20060f7440b87290e3e0b0c208818502f6171433d8a6f13fe188c7c4824b0da615f451b500393fe114c18a8f890c46040c2e185c51bde136c0a9808e914f20d420a841710322054318891507ca13c443643bf95620e143fe89cb11a2271447e8bfb0b4629b451c89fd0c1e183480185d90bb64044419900d1686229c5a883e5102e0ac41dd83bf0652050a806c385201940465368a3913fa1054807cb4316a20f9440b82b705763ae456450038c1a183c55883850ffa27344b989cb125a23444e28bfb14da28e44fe8819102a0f741f283e7200620cc8068b4316a213c427a8f611591403616e82e704c6013456450038e5218343078a6d147227f41d88413082a2d0c5a884f10e8e1d0c39c8639159e2b5456981b50cea114c3fa831506360cd419b82a1169625ea7f6cad719a62a6c4ff8fed0b9a3ef441a84131ff70e547e94fed95ae29b451c89fd159a206440a83e507ce3fb441a8417082a3b827f6cfbd15353e767ce88349dc332344b88ee09f1329bc00d801f003a25ea51fca3f0fe93b8648a887b1d9a22c42788f0a9b9714cc3d7400b80160ec40f088111fbe0df46e58ab9156e17445f98d770826105c20a89df12e63fb455c8ab70c1628d4534837d07063e226e5cfdf00160e041bf8dcb1dc23fea7f3cbfb1aed3b865f98ee1160d372e7ef837f07023fec7948fdf06fa0e041bf81e10016372c20a841708260ec44088ec114ba2a446bb89df12e63e22444c0fd06f20dd419a83371112297a7efc00b03c23f9c55c8ab70ba235dc4ed8c290ffa3f7a7f3c00b064607841f18fe715fa400c80688e911e623ec4f083bd106a169c6bb500da006402c51d8b0b10663d145d8500b95fa2c4c66b83e3064635dc3fe9009938a23f41de85a71069400e794802b96262e5c5898cd707c6344c0fc8323068e3cb45898f5b15fa105420b8a7d141a29241d889d91aee13dc2eb8b5110ee2d0c46f899d0c222f7c0158fc91e32306c3a6402b91fa00aa7f3c00b03c2400c5f98a0914f23f6c3fe8b0717e629e45228a091ee63b4c7f38aa0a0073ca48014ec99dba2454319887b02d23b22801c415082e104c19183e310220ec47ff85d11aee276c4ea89df11da30a448989731752344c796834703f21ff452e8a912006401e7f280d1200b182c48a863116862d4442a84e50ac616c2801ca9114ba182c5569001872a3e227ffcb0719ae29e45228a09172e30ac7e54ffd8ba235e27fcc199032204527e1c1951f8500ae05980b50782253c170802a8017168c0f0800b1ff22ae25d7c32307c635dc40b84f7175e3fd40b38171077a0d1c47688fe9ff33fe41c0837f1ff73d1c5894ff99fe63ca45894ff78a8e12d244ec32307c635dc40b84f711d63fd40b681711c5a227408b4ff58bba217c4b148eb83fe3cb415b88eb04c93fce66b83e314fa28341918d77102e096c7f7c171184b2e5c1a3425b89ee17744b38fbb00c1002e2d181e104b6002c6128fef10693fc600e896a9fdf0df47f58fed97ea2b0a7f5c3831fd33ef454c4c25906a3dcc51a8a6906460f8c307860d1fd2276c4ea88ed11f60d1c1de83bb106602cc6124fe98c1a183c3038f73146a27e4534832307c635dc40b85cd0bb218a47c887fd1586164c6e485710b0a033c23a848f068e2ad4477892d09593e4619189c5186e23f468983bb10660aec7c8400b80160e041bf8dcb1069371e5498a231e3e3f4c31186210842371a7f0c01d1365372e79487039f7a2ab2005c5a306460f8c7b98fcd1b96276c4ea88ed11f62ea46898f2d068e28ec1de83bb106620d40fc80b305c6183c0a188a91156224446e80d705161e3438187f1115a002c7f18a811e222a126e5c835189335dc31586070b9a0c8c1f18c491fc2027c78f8dc91712299406780f11b9604527f0cd770c56183c30383e3102e2ebc2ec8f7306463f8442f8007007e00f44558f1f028628c41de8115113e23fa7b9c32307c63dca7e6c5a306460f8c7e689db13aa227c47688fb1752344c7968347077a0eec419883503f202cc171860f028622a445588911132237406b80f305161c0c3f888ad00163f8c050809f02293f362d18d770b9a3f3441a8d7707c6181c3158fe91893312478f89f49fd33f6c7f087fd14b93dce71a89db13aa23b447d8f729fcf3f8c41a4fe59c6a31747164fe38c1a183c19183e31fc2276c4ea88ed11f60d1c1de83bb106603446124fe18c1a183c1f18d77102e17645d78b5110ee2d0c4ce883306460f8c3c982e30f160eec3a688ff11da28ea5d7c323175d3b8e77180d69fb70c8c1f189c517f6) (q (ReplayFast.packedGroup 6 0x271461b8f33175627344b98835082617bc6c781df1ff628c20f0c00b017e3ea427288350826078453d85951b9e0e544444fe9837a21d445a4ccb9d3a0cd42e487f50d0636ca53dc83520860e0420a84171dda27144e68c29186e25cc5d58fe91dba332c53d8875116a06f431b84ef0c6529ee418850f0c4640c2272c381106a105466d8f0b138a272c4e68c37129a24b44b98bab19de3b7453d9043207640ac81b900d16a2173c31884e50b6216d41da8f2503f2344a81bc831206e40fe0269002a07720d466d89cd12e63b741c089c5186e33bc5d589cb125a3c2c41886230c4240c48068b51206e15147b084f30c6140c63bf8c650f22210c5478b29164619ec3fa8337066a009c24f801f204f092c369500188ea3d8253dc38119b6271461b8cef175627344b989cb125a30cc7858831106a345c3c48a7b1dbe17bc6c78edd186e33bc6198415082e40342a18b510c62138c27984f71ec23d448138af09f5302fc0058fa9200240c41c090350ff627144e68c3712e62eac79981df9dba077a800c381106a1054418800b19b63c2c4e289cb139a30dc468892d12e62eac6778edd200240ac81b804d2006247c8205033848a0dca815c843160940061c08cdb138a30dc6778bab139a25cc4e5892d18663c2c41888351a2e1e2453dcedf1dba105420b8543201a18c45a885cd0b9e13cc27184f7141629ec5818f5117ba40a457f4fa9870220d42f78d8f0b8617147d4810519b63c2c4e289cb139a30dc4968973175633bc811857908d613f48008d171dbe11d476e8415082e150c7b0848d204f29dc57a8bdd20514006821883519b627344b98edd0702271461b8cef1756272c4968f0b200220c2811c179018603ba800d037009a40fc8018ef083bf20c43c48835082a105c0ef4fe9906a105420b832307c238ac76483469f530e0441a8415082e20c419183b120621e243fd89c5139a30dc4b98bab1e663fa42ca8edd1462077e81588751c5622d481340bf8016181c30580bf15862ccc5838a23152617bc2e185c503be20cc4218b2f0f062cac26984db17ba20ac8148761091a05e42bc41df8c0e182c58385ef0b8a04d45488a5d0c1a183c20a882f201a1c0c1bf8843165e077c770c32307be0c1479688ef11d226c447d8fa90f75077e2f78a9114ba2a4c5118a2103be23bc47889b1185a3b8406a81bb19522be2770cb511ef6138c81941df86fe04142f785c5152229745498a23144233bc5a8854309c62be45ee804d10561ca47bd89af114240ea05fc60b03be02fc58441df9dc20e0c3fe89c5186e33bc5d589cb136223f4306860f0c16181c191800b03be29a451a8ab70bde171409a8ab5200220cc1e183bd055e0b8c1ee8b43010e20ac5a888e70e52210c2a283070f862b02800ca3514d218343078415105e021c47388431582152c3dc87c1056e0c1a0efcee107061ff44e28c3719de2eac4e68c2d139624b4468860d0c1e182c0058f0b200220cc0ef8a4514f2210c58287850f16150c43f892315da3dd602684b51e4212da0efc383186e33bc5d588fd0c0e0c8c2f785c5026a0f0c1de81df0142027c08b83431f29077e30385ef0b8a0b8c306860f0c16408c3c18edf16862364145800d0022077c7ba5023a06e408c821c84314b1408e306860f0c0e2d0c81f8b50a0033c2c1c187fd138a30dc6778bab139a25cc4e5892d11a226c4306860f0c16181c0058413105e40048218a45141629ec806884316a22c14271854917ba408c7bd8ef50f8218e427a872f15fe0c040da8b03089a19d43fa836b0b1e123c2568aeca0870e0c6778bab208540061c187fd139a30b40508057013e400408b81150bc203444ae889501e5410e82190451dbf010c01e8edf1481411630385ef0b8a363c417860d0c1e40347bd8b510e52138c81f882b14ee2f72821c6070bde171420a860d206e013481f904196a2238c80683090082098a81fc105009a151481dc4b5096e123c23a858f0af204040bc80ee9fd317bc6c785710aea17142e180cf02f2030c0ac846b09fa0d1c04b808907ba137c3b0882a9dc33b843058607001640e43038fe9207640f678f8a64a077181c81a83811dda271461b8e2b1756272c4d888fd1e16181c2e685c5026a18a4306860f064640ec41983c305c62d0c44788d920621e0c145800d03f2035c1a4503b8c0e408c8184e2b864638aa770c60b0c0e002c77090399e3e2a82770c6071dc23c7c5574ee1a002181c2f785c50b8604d47705001814a02848008a689dc3181c7708f1f15313b863038ee1206b3c7c5184ee187023bb44e28c37175627344b9899311fa3c2c306860f064640d441983bd07860f841718b4310ea2d4445a81bd1dc218e42a2903790862bda6f5c2031bd540d6306860f0c0e1054417900d10ea22d446c84b91b1e0c8c8188ee107c2344c1a383c103f2033c069828b0af2215437a84fd1b6619b4046870520672f7468350319e3e0782817d00d204613bc5a8502d882e25b2815c835082a105c418878910ea22d419190271d920f841a350298eb620aa715c3e11c55409e0de85430c6d409652c90170f0a2942811c82f201a1ee427b8b50a0432364145501f891e407625a8a74a03707e41a450198eb61aaa677c32307c233ba80bc0fd06ea0de46f783370496297c7cc849f17d540561e0901385021c7a800c639188a) (ReplayFast.packedGroup 6 0x2a5453088351062345c20b84150efe1e243c28b2d10c24034593867b123a2bec026854b1d923db447788d1125a12d459a8e369edb0dfc6778f2d16a13b26026891f12e222847b084b508fa123c7838b1e9cf7002c41f802a973719745cd4c85837221b259ac48f0406321252dc02b0016296c59a8593106a181c2c28b89106639ec4248b309cf71e0c3c28b2d164e19ec24f87f501920cd44de4b3594b620cc01583b10efe17bc6c788350c0e164c2e185c50aea15c427e846b204603a406f8b3502b2019404b808f1ef236ca52dc02b14b6002a6e3c32307be3f5a52dc3b11b8e296c303883f1f362aba6e3c4130762296c303882f020a212441f83971662164c5c48585101a04042478cb30bda17c4077857708d226f42468afb066a1b5c026854b096a0dcc593892704562e3435d4cb39b92408c2e24a5b90621dfc52d85ed06ce17c42f78a2700ea21245988d170f0a2cb4593867b0fea27ac19b833509b626f252dc8310efe212441f8b311a2e1e145968b270cf61fd419b8335137a124673d84db14b602fe65985c2805700ac56180bf00162044248837f1626213c1f187031b8e3b047644f5d8ea61a926e3c02b158602fc005881109222c4c1bf8703109e0f8c6e38ec99aee276c4ea89df11da23ec4b98835082a105c4188a9114ba2a4c51183231d922454319834b201a21ec0fb81f903fe080c46c88b1163a06f40af816107820a2c3c68f5d1649371e01580bf158612441bf8aad06fa17346e34491952229745108b1315860f8c1918491160e3b043058bf31aee105c20a89db13aa277c476891312e62e3c1a38f2d03f2401c76440b790aa4032015c0bf016e2ae41c08f6d0056402a7b6c3810b463fca05bc0b7070202fc7b68ab70ba23ed27b6c3811fd60e0c1be8fb9106902de05f8f6d016e3ff455b40b7946a27e453485a3016e20d4613860f0ffa3dcc1f189c517f635dc40b85d91f213db605f8f6d0c1612447ff87fd141229e47ed449189223dcc2488fcc9edb20d42488ffd1ffd3da619b87f49e831b5433987650d4d332e3948f8c8933152c6a3816d0c6d07862f785950aea037c07485711b1e3c7c31080fd0b1611a4665804a817f002c05f8b1515720784303849914f73c7c551472f8a8e1cbc3dc44998c0e29ec57e86130c222c4c24c8f4116193d8e19a8f5f8d061fd27a0c3810ff63d7c5e68f409ebf271461b8cef139a30b453e8a49082a21fc43a8899116a06fc5778f3b809a32a408a80d101e51266589838106461abc577804d19b63c2c4e289cb186e24b46778f3b161e3c6424c88330f063d064218b10893329f45068a49082a403443f8b511246210c24c8ff716213cee53f867b0fea0cdc19a89b9093e163c081836f0da61e943d3801e94f7041458985ef0b861714811857908ea11ac66d89c5139630cc4968a7b16162bbc02684b3091e3c862c7810113722dae19a8b6a94f70e047ad8f5107ba341a0f0cb1315720e0453f8a0f14fa292400588351062104c20b841510862c443c487850ff6403443f8b0d138a272c491892d03c229ec5514e978b6613a42dc41e196262ae461b8f3310862c441c08a7d141a33bc5a88aef009a151c0efc4b51e423d8205fc0bf03be07845994a7b872a207e80b902a83c30ec4418800b106a210c5978785164a345c595867b14461dfc20981e10fea0cdc19a8a7b14ad078633d884303c21fd419b8335103e295a0f0c67b0fea0cdc19a8a5709b63a5c0f041df817e002c0ef884f1e762abc1ca8f1f155e289c41a841320562abc54b8a2710621dfc41a841301fa3f4c80b83750be216ec59387f31d5a1e345964f3b83be2b14005884f017e3d8c7b78ac50702336c4e28c3719de27344b989cb125a23447858835082a105c1918c3718662b141c08a25152a29844188f5f164e31947a08b1f1e763db47b84f5f958a0e045128a27152a29843bf8f69165a13946f58b1f1eda3d7a7b1c1df158a02fc005884f1ec63dbe584838119b6271461b8cef139a25cc7858a25152a298441a8f6f164e319481b4f6f8702336c4e28c3719de27344b98f0b144a2a545308831106a3dbc5968791206f40345a8891f15f53dbe1c08cdb138a30dc67789cb125a23447858a25152a2984418877f106a105c33d9037163e080c57d804d20063dba81bc67b0ea61b5435286cd15f611d42478fa9809a12ca7b1c1df158a0e0466d89c5186e33bc4e68973139624b44688c331e1602fc005884f144a2a545308831106a105420b83230b46188c3108f63152e28945138a9514c21dfc7b48b2d1bd62c7c36a86730d9e09241258ca49ed319ec3fa8337066a295c26d849f1d123a127b1cb2718ca1e347a0900d10ea2cb458f8b51116a1d4c33a8f631eda1aaa6f5c7911bd51396067834903ee080c7b48b1e83bf02fc0ef84e4996706ac2e444e5801620d44218ac11a2e2afc4188785157a1dfc20983b109ca345c55f88310f0a2af433d877f0fea0cdc19a896b14f7127c2c7836f0da5278e19a896a89cb19ec42184e50fea0cdc19a896b103f3aac24f86250d9a1b4c04a81a506d239b422686f3103e278a272c67b0bde1fd419b833512d6136c73d81e18e4e27ac150824b1965077e05f88350826002c1c08fa909ca07843fd89c5139a30dc4b98bab1e6629ec0ef903193d228c41ca902b8b2a222253dc3810ff6))) (q (q (ReplayFast.packedGroup 6 0x2c5455c8b11092220d4303853d06fe29ea29ecc231616164c4198f451add058643b88df07c60c8c0b04491801600ac02d883f16222c5455c84910c0e14f46bb89db13ba23b445089b10d6220bc1f18a7d141a2924191837f1c5a0d1c79680cf15de013444e8ef10a8e27663a187b8913b146c28984b10b26356a29ec6070a7a1ac67cd8aa28a7b20bc53e8a0d14920dfc577853d0c22169c2eb85d5201a3b845a8453d809a0dfc4178a7d141a2924191889d13b6277447689b11c5a3cb47fa902f0a7a13dc3dc44918056002c02d883f072e2c442488b14897b19d42ba85710fea037c19a8e7689230f8c55c83231062124455185a1101a3d1458582030e7a205c4ed898111da3d446b1834a89232ae4418837f18462c2c7a28bf681932d0c3c1902080b7016c015800b092203244248ac0819320d441986070f061e142c9858517122afc55e849f0cf61fd406489e2892300ac02d8a3514d2296c3fb800b082e10541cb8849158212f454c85a11f7a20342488d7713b6277447689b110621e243c2887b157a238447a86d707122ad455d8b8f0a961cf410283070f8512f602d802b001621245608415082e28d44fd8a6b14d2296c08284bd0c0e182c306882f156e21ec4708cb30b9a17b42f88d7700ea277415589b1060e1f042a58ab4897b2b041cb84911aee277c4b98de88923104c40883b10b9a174455b8ac113f620c468b877f0f0a2afc55e867b0fea0cdc19a849114bd126662e8d76877f31741a34161971e3f0c7da405b8056296c005884902c2181c305805b160a40e43058a79148a2824306860f06460dfc7f28fe3105e276480689db13ba23b44d88f6d1e5a1d0c7bd405b909212641df84bd0c1a183c305860707c60c8c1cb903d206a1ac46bb89db13aa23b447d83bd077620cc3c58783010e21d446f88ab1466050c02d8163051607e41a54a33801a02cc6e3828a8d63164c3039035207a183430785cd0bb2176c2ba80cf10660f8c191878b0f0a2d0c40686b1102e276c4ef88ed12e622246e38ecc8d631d1439e8f6516a112f630384bc877f164c306860f0c0e0f8c19183b1105e0e5c25e903d206a1ac46bb89db13ba277c47689b112e6222446e83bf02be28cc396873d0b2620345c4858501fa040c0808aa9154a056407786d7181e312663685769467181c3dc854b1e3e2a7a46ec3050e8a1eea444c02d005e0d2a1dfc415077d1ac62098dcf0b9a3dc431485db0bb2181c81e882f0c1a403477886b11ef112f678f8aaa8933183c305884907c60c8c1bf8fe5093212f462489db13aa23b447d8347171e3cb41de83bb01a207e40a188ab11ba20cc3c58783051512f61bf83231fca0f8c4448d7713b627744ea88ed114226c44cb88fb17520d1c5c78f2d01a207e476f882f082a183c3058543097a240605187c09113041430385cd19651ac6182874511de26c43df449986460dfc7f281050c1a182c3038a59143a2a345478a1f1fc6164c2c28b89201a123c0808cb30b9a17b42f88d7701de01d44ed85770556228423a8b511f162bda0b0c00b0056296c3588901106a104c818888910621e2441a8415082e345c0158a5b0d62002c48083e313b2276c4ea89df11da23ec4b984991466403446c863302c23fa2519c0a5014218d224cc9d913be25cc20a84170ba229e443a8aed116a12624ecc3b11aee38d44ec85d90ba21d145048a791de12226005802b14b61ac44808849143e2aac58285a1075a2fcc20988889203212451988351062345c3c48901148a29042e88bb79a8e35c46bb4901882a105c191837f1fca2edc44f88ed00023cb42a189010ba235dc6b88630920329e44804a3386460dfc7f283e314b228745468b050ba22fcc6bb8417082a276c4ea89df11da244c4b98347171e3cb406881f920091ac6015800b14b61ac45194f7385021dfc3c5828b11be21dc5448f831509150e05285429467212441a883108260e5c51989e9145640945184a33872e20d420a8417082620c44248a331a2e1e243c285931f0e373c7b989db13aa277c47688fb12e63e44532901715093e4620a841708260f8c80688d91f22176c319816180b60c8c0b4816106963ed61e081f905153e467f486331ef3373c2e685d90aea3dc40678dc716a13dce2c9880d1b9e0f8c6bb8e35102e17342ec87450e7a3dc478286d71fa62a927b8cfd313e93dbe76e8fe90c6d3d9650886d7142928ce418877f106a104c5478a1f15563c7c7e980fd202e0dd459187f30f1a28cc5944f1d87c635dc71a88170bb21d2467346b186fe00ac005884914b620c43588a5918461e141cb8593149a3b2452846b18056296c00588490b4620c435887850f12345c1bf8c23106a0e5c5db889f11da00044808a8515023c3e2c98ec98dae2032358c831106a0c8c1bf83e3143a2a3457b804d0d6223b44508b8f068e400c0fc80d1201a21547b684771e1d24061bf8b8f03f23cb41f18323068e105420b8fe5201a150c7b68f650bb23c744804bb7882a105c191837f1fca0f8c4b889db1dba35dc40b887b176e17643a288f119ce30b400046b191fe276c7e588ef11d2234449690030d61296e015800b14b620fc5624e7b8a9635ae3c287b8966b03f42cd8d6a8933152c31b84990379296e0158a5b1cf6002c5848b35155e0eb43058a27106a104c8154b3586fe2124598860b144a) (ReplayFast.packedGroup 6 0x40941a380cf205715d46bcc5cd1af140961c08b96a043073c32a501788d2123268ec5e50ae9282e5058d1d1605282e6df88290bd2282a808c78d1065402e2ff88289fff195432d85270abd3f76390889903bd3f5e4258ba69b1b080c6c64f8b9f161d6c1b38824997720c468b8785164122664258597174d1c8644c89fb14d62b140ef88450e42181c65d4721958221144fd8a6b1a2e1c826dfced10bfe3f5a44ec61f0c3a329244cce811b7e077c7ee8899113a2cca44cc1df1ffe2262803cb43201a305279ec983128132ee2fc85911e7a32ec32a86511fca15c40e780ef0a06008c246500593621ee27ffc6071d0234fc2c88cbb1fca16247fec10101dd3fee01e8041149a080c1304901814a24027fbc5911fc53fce20a8c149e7b164479e8cbb18171dbc6054feb9f2a080c5404eeb839e0e5422848999a2e077c44c8eea9f9b0dfc69f8aac9e7b17e479e48999d0222642c888631fc63b6a7c5cf8b1f0719d43ad803700721aaa44cc3810ff620c43c48835082a105c68b89c5139a30b43138af514aa2a2469f887b10fe2aa445888991f05218e4318fcc9fc700d401c85f90af5218e05480ad10c6196a7eecb2f16620e043fd89c5186e3f747f18b1b0b220e0419182030692033c7f2c5f90ae93f8e2c88a8f143e181c65d89c89fbb2cbc1c08af70ff6273461689cb125a271461b8a8d14b23a0431388351062105c20a8d3f155633bc81f8fdb90f621fc45888991e753f5e7688e3f081237827e6c0a9015a19627e5c5f910513f0e1328fb984c20b641844f8b9746102c4e44dbf83be3a044228b33166222766df8afb138a272c4e68c37136224b46168f8b113a3e1a7c8c59f0bca170c32984d909a6157a44ec3811e5a289454a8a61009a33bc7ce8f9110661e2c44e4fb5916a06fa44ec04d0c0e16442c28589091e03c425a81150a8e064c44e4f9d987a146c25a4f91905e3bc42a387b909ea3d827c5cdbf139a30b44e28afb16622ccc54a8a611d02189c41a8831082e10543c48875113622d47c18f87955e34fe0e783950b3234fa7c1cc37070233bc79dc1bf1e753dee0ed828a9b7f3bb459941df8016082c424820b03c200ac5368a3913fa2b34558800b15aa077c307860d1592152c6df8c1510f621847bc892513b6228441987851eea3e7454d4dbf8a961834307860714da28e44fe8415105e21ec7cd8a9b009a3de44ed89dd114226c47b084b50f7211d424787290e7a1cb42c28acf15a6200c6df4f7990d23d946738f6f8bb21d0c40a4f658bb60f9c40c4c85866a40ca0efc1df1069207e2a58d47196e18dc2ed8c8483bf20c40158415082e104c5588acd03c2082c56a8ac90a9629b451c8a6f13fe1e143c48ad110c2249440f8a9b009a3d940ef89da903f0e5c40f4f6590d2105451c8a6d082e1e2443d89fd1eca228451b4f6590d21e1456887890efe152c5368a3913fa01347b084b5091e3c1c5678cb908fa176c7784a3792e2370c65b8ce690d30f94173c745102d082e0f0881100562b34558800b15ae213c3d9820b10d22b2441987f9139624b446889c517f6182c565860d0c1e181c5368a3905ce1e343cb8b4310f6254c4708f71146e3c7c54d4a37870a013475c82630d6612cc25a84ed0c52206440a83e50d161d32173ca6d14722b441738a3715350b9e1c2804d1eca0b7417382629ecb21ec43f88e111923dc47974869906a082e3d98ad714da28e44fe8acd1562105c20a8f6f0c0e182c306882f1596403443d887f117e23844648f65138a272c4e189cd17f623444c68c2d10d22a6c1c28ac9009a3dc475c8f2f04c6120c7bc865f04160f9415d88169ef3013435a848f0926163c78180f10652044c05a89429ee30c2415b83e5102d3dbe2098ad714da28e44fe89ff159a2ac456487f9138a27346148bfb12e6370c45385cd1ede3fec54d4f6f8ff227344b98c291b8627145fd8cb71062272c49688d1082e40fc8084f658ff22b5a6f4c26304c20acc1844d638e76205a0f0c02b00162b6441f81e083bf22840ef4c5d8dae1a9a0f0c02b03c22b6251bc0fd146e12842c74a3794de27fc1ca9017084628da434c60714de27fc209882f072a03f480b858f06f22b442478868890719ac11686b683c300ac56b8ab109062b346f487f9139624b400583b110862b54379854b1ac62a6c62e81e09ac72b342a58105009a3d8425a8475091e3d94303860b1ac53d964188d170efe1e145698c7d15a13d162b88ee188d639de27e848c9bd300ac5644dc7922e2d441008df2890700ac56b8acd1562002c241838510862a6c56a8ac90a9631747de8d4a98bb00ac3fc89cd12e62a6c51c8acd1f7a3172241c02b15ae2b34558800b0762120c5648dc71536210c56a81e19a96182c0f08aca9b8f2b343fe89cb125a04144218ad50a96352c7b086070c1611d46b1cacb0bde17146add0230af1120e0158ad714722b34558800b09062a6c56487fd139a25cc7de884315aa152c62ec835106218dc20b84150f1205b47b744838b9a1a145368a39159a1ff44e589cd125a30b4564804d10862b542a584b51ec2116c23a84f30906245c2bc80cf022e18ac41a8831207e403253dcd710c71296e7ee8d76946707dc7c649e3819e15e244ecf6d16851ac62ca85748a7b0b6c13144918bde15d202dc19910f100ae005802b1092016c005802b107e)) (q (ReplayFast.packedGroup 6 0x105c3138afb009a1fec4e289cb139a30dc4968c2d19de20c48018fda8bbf21047f1886317fd154e0678c2489cb104c272848109f32abc4268eea89cb3bb41c08f5b064627144e58c37125a0d1c41880cf0efe12045138a97163e21342ba857715f617ec2fb8475009a12dc3ba8efb00e90ed61c0832307ba131c2728c2b076913961c08bda898f2984240c8411f95118622987d70cb50ed677683dd08c220c44ad83b507be0f841c08323138a30dc24084c7201a3bc44478e970aca158c06b901b10a9131e1c087910a3216d42e684c7040619c2263ce811f0e210441687651dc912064e28c3718660f74230883107be0f841c08417064624ac2408deb147e131c272448187ba22547408f8688c33bb4418899512b60ecc1da83df07c2105420b87b3064627144e189cd186e30b42308481201a3bc443089a91d2e1fac2b2856310aa07e44438f030f3212fc38584f70b691206418895b076a105c28c85b90b6a15942b185cd1fb20f841c083230c4e0d240fc8855116d118641883df07c20f7420a84170c4e11848068ef110c221d448b893512a2254c4a5889b116a177c0df893f10620f7c1c084170f660c8c3138480898f21044168d190eca2bfa240c9c5186e0d2410189cd185a272c65481110aa603cc00780b90902253c26386f70e0213e2263c74b098e13e2230c3dd08c224fe0678a3e917b08dc184825c88c31ecc23048959082218c50544618a3214543c88795139624b44e28381082e0c8c313903f112a11844a748958c4e24ac60d4461938a30dc1918349040607e44e583df07c2118400788bd127e246c4aa8877133612044ae4461938a30dc1918349040607e44e68c2d07c222dc23088949837271461b83230692080c4e68c2d13960f7c1f0857108ea225405c8111037e22cc4a889531eda25762ef895c912b271461b83230692080c4e68c2d13960f7c1f088950bbe22dc4a98f6d12bb1d2c27c48b7912e22cc60d489592ba259c44a88b7183703cc0df8110947f24ac68e8b09108220a2495c5f90bca2c22338cfd9069112f60ef8fdd00a22b0425e892b146a27e453486270b3e167454c8ac319b627143388834925728d453483e3064624ac56188351fe620cc613877f0f061e1455f8abd147e276c4ea88ed11f60eec1de8197010e237c5d78b8f06fa212c4054baf83ae0ab41454a3f8cf60f8c40b87290e7a2aec36b8a3e925728d44fc8a690c4e20d43388c90897b226456184bd0b22181c560892b07063c6c54c4b6799a6205a495ccd7146a27e453483e30c4e35dc40b88690e8624ac2d344bd95862b0451a89f914d212f45b383830b322a625b3c3e30ffa27145fd8b6683b3076410444bd9586334c5618ac1175e0e0c54c837d07c635dc40b873d0e5a2aec55f85cd082612f25d7ccd7146a27e453483e316cf35dc40b886910621d0c3c48ef112571fec5b38e2a80a3077c44c80508ce30f8c1918bfb11fa35dc40b8869175e0ef43a181671fe912ee425865088ef23fc25d425b90963b4a0b0c73d0f8503264258fd080a33f740ef84770b22096c0b08a9300a219c412d81611522297451083e3064624ac3088613175e276c4ea88ed11f62e3c79683bb1fe620cc0fc80c8975f184c3088d7710d217542eb8b51200d24ae12d816107c60c8c583892b13b623b41a380cf1a3924ae12d8161152228843138bae8ce3096c0b086070ce20dfc78d8aac91171cf43dc467184b605845488a5d14420f8c33888f313c235dc40b88690e5a222c58386112065222e59585cd0c0e15d42e29023039e3e42338c161105e2a4452e860707c6189c33889dd1362222c308900d1522288478f8aad1eda1d0c57c85470f71222e1918347019e347458346719e5a2a4452e8a2107c635dc40b8e2b0e86169e42f8ef112c618442ee416187c60c8c1c087fb138a272c5fd8c3711fa26c46bb881710d222241a28ff31c561ca43a1872d03f205841dd88330f0a3dca0b0ce2b06460f8c444882f1202339c0b088d70b4e3eca12dc3e30646189c5978a59143a2a341c08f5b1dda3c2c4e28bfb186e23f46bb88171c5613dc43b899d0e9a096c25dc3bb0df620ca12dc9c517f635dc1f1881709ee30dc1c08e2b1de2184412d44779fba077c25d888b106a19c423b837f125511de33883e3064639bc5c7834703f2306c20a841715222974806847710fd24ae2cc8aac88ef2a4452e8a2107c6167c57c8aad01a23db442c87430a8e11dc40b892b1ec119c61f1832307021fec73789c517f635dc41a88310b9a3f14338488b87c62cbc52c8a1d151a0e047ad8eed1e1627145fd8c371aee205c41a88311c5613dc77888770f2226743a644bb9fba077c817883509760e04549805180a23f3225dc32307c639bc1a380cf106212ec8158a908f6f17346bb44bb8f120c8c1f18347019e2e3c0fc8ba90ce229748068e8115f234fc55680d11eda21543a1854708ee347440b8575160e277c2e684bb111519c63c487851e5a0c8c5d4841507c61fec4e289cb17f623446bb88171c561d0c3db88731de2232401e8f2e88c3118433850338baa175c778501593aa244c2d8490392062782737c3e306460ec447488f311f627844e788351062345c6bb881710d21fec3bf878916561ca43a18a2114ba2a4473786751de2059c80a50318ff62eec131502f965e0e04812c3e30646) (ReplayFast.packedGroup 6 0x3e443bf89bd0ffa27145fd88150e521aac3f28a130c921ccc752855d1cb22692005c019002e00546f589b3007200d4195897b0af2173400589bd0ff227145fd8d771e15002e00b8019002a0cac6f589b3007200d42bc85cd1f2217e450787f9139a25cc41a8633082606d422a8451063a0fdc0058a029fa30e041018fcf8cc225fa7e6c1cf08a93dee01980371ef53f1600c8017002a37ac3fc89b29f67080c4bf4f9d836206ac1eb4f91807200d400c8017002a15e42f785f912be182c5074f7b863a09fa7b9c7530d553dc62cb884b18753db602689989eb7198c33288509e970e6c3764f3d93ee3cee01a8033025d3cbe2cd83ad10193c2e199896494c7298c1a34efb812e157a775c32b13fd3b9606480269d531ca439e86ab14253a5e4a189d49cff14b42e44e6f806a00cc0e180f9025137ae2c98dce9b8f16442ba4d15840a34526ccc75f0eba01d26c3c0eb06bd35e6206840f00e9320641388250d4e06246404d51829e17226a0c9db102d34661ea82c307b5335e3dc8c9f978a1fea16fc2df03b60a22615cd3d07b20bd471c4c1b843a1a9a609c6611e7a36325edc54d1b8e251a5a6c98111da28fe3478a2d8fda0d12513cd1d0bca408c2e28a2d0b91282e273847e931f08743af875d06ba0d840c28074930f08ac6cc49558cf63d2a490c3e9122f1d2440b44a58cca0c944a740c98e7a197c3c28833106206744aa84a50d6a2eb46a88989131e262c01884f318662fec61689af1716205c48087b90f7605cc15c887710e6339c61e862911ce224443d8307000e00fc01e80411492356412b80d91bb2044c0648a5c894b1e14418865f0e7a129428d8987135e26b44c08bfb0d1a205422d89171242125a48bc4f3122e11fa4cdc39106e52576021895c930f1e14418851b094a010c4198955033a197c39e89010f7221ec4308945124a261c346898313ba205427786290a99261e28d845b092d12963c28831091e1e1430384a5120226bc61487f9152212ee2c98584894b181c3c2873d130e1ee425285390a9631845068983139627743fc8815144217342cb84ba930f010c3c2865f0e7a26bc4d6898117f62e2c3468c61102a205c41982b908fa05cc4aa895d96a225224adc5910ae1129602187850cbe1cf43dc87bb0a8e1294346898313ba20cc40a881712aa25240b982b516a125563c2873d05ca0b6c62a89870f75254633e867f1349252628d88f1833a2d0a475c0d1064e0d1a45bc8491f9d226e2ba85770312304a338c6671699131e3f98ea8816f077c2c880b688c3007400f8046816f02dc25e81df0762226c4088461109a218c1f18413098e19c447544c7916e02de25e81df0762226c4088461109a218c20980b7098e19c455644c78702409444d40b7897a077c44d8461109a218c1bf83e30646131c57c804d11e2276c47688a1171e0d1c0fb81f9019e034405b491b8c22319205bca9114ba288c51085750aee17ec23a87751eae2c942598495092602da478c10511e1131e25e81df1136189c26348f187c620441d88d77102e173439485750ae20614077841101820b342c4858b1eae1874636446183be164423048eb955a2a94444c3811eb5169e3cd86ce898f0dfc34283e3082a105c3d983231dda3c2c4e289cb17f630dc4968d77102e22246778b8f0e5213dc0fb8f57098e01342d388311f3a0c8c1f18eed138a30dc1a380cf17f635dc40b84f70b9a22244e5892d1e1615e47e284751de2010c25945a7809a40fc782878d0e9a267448d89490aa238da263ca7514822bcc77885a718c9118625e81df109a226c1f1841308c222dc26388f11eb6254245bc4bd113610543d9837f11d628ec45b8d79163923ae1bf83e3064623bc47488f311a223ec4f089cf1aee205c27b87ff14422a4457c8b1d009a080c67d874904c209947b888e111c6235c5a881671ef60f0245bc3e306fe0c8c45b4461897a077c426889b0826118447889510ffe27145fd8c371aee173447549519dd62ab2478c37d070211440e78aac91d70c8c1f188b79fb20d1a230c89b06fe118401a8039144635e42bd446183be226c23088f313c235dc2e689cf06fe189c45b8575019e0f8c47989e1102e35dc20b88f3139e3bb4548837f11e230b4000804d09ee32a40b681bf116623ac5a8493f8ab2327a495c58b0a6231b245bc7fb15f111860ef84bd109a218c1bf889b07c6104c1918b8f068e07dc06784611eae15d42bb85fb0bee01d418d84530c7e193c3f285850a6631b2230c84d10c61dd42fd8460913712f40ef83b50b2e211c5d343b583be16441da48958916361a3a5c4b314811c06052809f1a811bde30888308ce3073c1ca8455059210440c28e7e8bbf156c32d44f9839e0e5409944c79dd62a92230c84d0eea07342304481938a3bb21dac4bd076a288c5498bff16650ed625e81df076a0e0424085df0ff62a5453086070702105420b83230c4e27144e68c37185a0d1c0678d1d1612184443a889b116a3c7c5578cef1e762bea240c415082e104c1f083df07ba131c1c087b30c4e120454a84f915f601343fd89cb139a23444968c2d1f3a21d404388b511ce06fc184811706863ae21dac4bd076a27c404e8bff152913963b2882c876b12f40ef83b5082612f40ef83b109ca177c513884d0ce22abc0e7839508aa0b2420885fb1fa919c61c08a61082a))))) (q (q (q (ReplayFast.packedGroup 6 0xe450982030032005c00a8f510d222efc394865d0cc2285c4d2879b12aa1b3c247822b095a0974737c53906021f8a0b2c24f1d5200e45098801138a253461b8c330032005c00a80271d2225ec1018d8d1f061cfc39e8741137a40f40b2893788f2198c3484165802a006400b895f137a25ec4f4802920d639bc1a4834d0fde0c9c192816502e616cc2db88590a2e24da737c0690032005c00a816f01aa344c4fb89651cde056c4e0506b802a005c00c897b0fee27c40148ce710be24148208721068941064f48029064e0c9442847218e420fba7c1c019002e005401c8a131d5220044e28c331d2225ec7b9c20300161a3c32e87f497df03c45f74f0b8ab21f7a5cec7a517393aa600c8017002a37ac4d9837d1d2225ec1c189f70b2a005400c80171bd626cc1be8f0b1d23002c7484e1198aa009a6e6c36113fd31062e18c358a6a1c720c9c191032620d211ac39500db03f460b406b81fa166461a4039807200dc6208a2300d601b450f87651b9901b600b801500323104511823500da104c0358f83143625dc3c0883293570be41264235807200dc11a4121931633b2036c06b1882288c0058069002e0e5c41f837306ea26ac40588090dae093404a82ed08aa04842cb81d080d7005c00a80191882288c820897b001601ac01c806d006e26f483580271ee63aa437286d712d625dc3c2805112ca0e5c20d8373045609341798e110d5601643bc4e118cba1adc1e98e11131141ae62088b7144541060058035006e3fde1c883609ee701ac01c806d006e4102620cc41142e19cc00587f49c4f10646134e05849a0dea620c019002e0054702896b1fee1fec4e589cd131a30b48358c410cba1ad435b8a0709261254672822b002e005400c906d12f6002c4f889e9007200d4014837306f60e540788979009a044c08a80d11e0606e42bb8591141d310600c8017002a38144b58ff720da25ec3fd89cb131a41ac2418e27143e27144c98bfb007200dc3558f730e521d9450d89bd140e199c40a89d707c61ad435b870507d20fac249849509d23102835ce27143e41bc7b9906aa0df19d4835c78d1435389e00c8017002a38144b58ff720da25ec3fd89cb131a26c43d989f113d200e401b878500a22f34418819d1c4e41ac20c8cd7121e1ca404386ab0a36197435a4e278032005c00a8e0512d600e401b82e506061adc3dd865d1c4d41b60058035006e0e2c1b04ff780160df41c08ff6a0d727c44f48833187a20c40ce88849c0b006400b8015072641ac01387f91c0a272a81ac7850d7538165038019002a005c81a89770016373c2c88a0f0a961fd44c689b1006600dc32e867514361e0470287c0a0d70e4c3718f7aa0d30e341b04c41932627c44f4802910e6339c46b893305be1c342618859064e310281ac039006e40d280cc6752031154627b86308a2314442a84f73807200dc7b94ea98032005c00a872d0e7a3aa44d286751425419e2a587c0a0cb16542bb5063853a0f6a830c8c10411417e28d86b4a0bb0a743934fc783fe3f1a82dc66310b1416636f880ca0af00e401a90558b2215ca829c835184e25b2828c027189625da827c783170141363c8887aa097210c41350498e8e3d44823c4f310294116059814085cf0fa417350438cea1aaa820c6ad0ef219d4354503d807200d42f78578a077182c41a85b3082604d41ea503787de217c4824c979086325a390c019002e0054390897aa06b1b64658442986c210a41b1502f88ba130a815c34f1aed409642f890507d9406e251858ea00f101c1b14ff79d2227fa7f1c3f107a53e4600c8017002a17342e18e1a9d4b0bc418f400b9b1e17347f18a0f1f8a27344b98019002e0054752800b004e3e447754e2f882e38ba7f1cff71d4920de3c488369fbb1e246014fdb878a0a82752c0150032005c75289bc9fb30c4417f4fd5908a20a27bfc3e313ad3cf611f842106f13c2e4bd83831e793aa601c80371d513bae6a389988017006400b801500163bac42189bc9dd7006400b80151d4b37ac4d987f9069e27145fd88190666280c1f18eea9cb32454418883513e227a4014882f05d2370c75286329c3b136404d455d853a1c7a1a7c5cd1b1d002e6c7800b06fa15741a789c28c9306ec31c455d8032005c00a8deb0ffa26ca1a7c5cd0032005c00a8deb1366002c1be832113e227a401486490aba26f42f78f910bf2257c41a8831141e0ba41a7872910463dfc3aa8a1b0ffa19843c889c5139a250c6198f1912e6159431981b50322114c5a1831d10aa25ac0fd868e869f006400b801506fa209c70e834f140625ec1c98fde8abb2e346e785cd0032005c00a8deb1366002c1be87f3007200dc40887fd138a272c4e68c2917f623446168973102a206439482bd0d56284c3998747134a396478588310b22181c3f98039006e1aac5098dcf0032005c00a800b06fa27c4014855d0f361e744bb85950cbe1adc25189790d6a0b942c7895d01e205ac0b781109e17373c2e689f113d200a441782e90b22283c31989151b863a960c8886c9cb3373c419877f0b2215763f9871f0e3a00e401b86ab1426373c0058019002e00546f589b300d601b475284d90b2a281c2ae89790fca1f7c1808273062a25ac1508eb9065a080c4bd46499b9e173400c8017002a37ac4d9800b06fa1fcc01c806d006e104c21888351066) (q (ReplayFast.packedGroup 6 0x1ba42a58da50da5388e7028cc91a1615c470fc509091938167028e1d9b7e26ca702ce051c37002c7514e05801626646648d0b0eca009c3ad89a50e521fcc024804b0ff2272c4d88e050af21a7436889770f021ee46e38e118a9626e2702c00b1992342c3b78dfd01261d6c26f89591816023c0bc81850b9220a432186249bfb002c023804b0b1d37ae24685789b1f0d4c0774cc99332002c6858959103a208c66480270bf226e42e6800b008e012c2c78dbf0c0e352c4d94d0b8016011c0258d0b004e363c2e685f9137236fc4d987f9139a25cc2c786071dd536fe0058dbe9b1f20946c7882a9b9f13f426e4dcd85863f6a6dfc5931d45363e005842f0882297a685c00b12b22ffa511c17b02b1287e3bf86d2943717e44208824942f0b04150495f8016257a509c17f0899283e2038183105127fe0c181d093ef05f40ad49f19b0625da478c51311e127a61be837892bf1dfc3c28a5712ed254e1af8363074a088a3b1c00b0ec521762f7882b1c3e15e23b1c8451b7d12661c9841b1cc501a60fe8325069100e61c983788067040c1ba40298dce203a00cc499171d002e019800b072a27da00bc67b0f4e1572005c03300160e2c4ff40158bf2371a005c0290ec6276c01c8a13040a00cc7548019002e00541cb8393136625ac40089c5139630dc4688f3312ca002c49089bc8017106c0058069002a40f41fb89c102b6069c0cf837b0456097418083051f76114a3b1cc291f891c863e3865681371b746294029802a006400b8039142600cc75489f100520e5c1c989b312d6080c40089c5186630dc04d834d068a03543f6868f0d2213d4507409b9d52006400b801500660e5c4d9803914260e4c4b58801139623444e28c371866080c04d8a17001627c401489530692035406887210fd61a3c34884f508be2d4443988e3123211fc0268eb904c20b641848d8d16ba2692390cea90032005c00a8033072e26cc1c9896b10022714619833d0ec6257c394894f002a005c00c89bd07ba00e450989e900521994331885d120e412c390495f80723dcc50947639d52006400b801500660e5c4d9803914260e4c4b58801138a253461b8bfb1866080c04d8a1713e227a40148a3b12ca106c4af868f0cca198c824876292bf005400c80170072284c51d896507ba002c39488130e7a1ccc50f89a507aa0f4c3cd867b026a0a7438e84b90b6e257c0aa8e1c92a70f747548019002e00540198397136600e4509839312d620044e2894d1866080c4f880290fda1fbc191868f0d22259439484f512a60fac507cce7208224dc4cc4953802e006400a800b137a254c413895f105621142e6903b141d281e3c287c0894f175c40c409b8d5e00cc754800b00d2006400b8015072e0e2c1ca8393136625e43fc89c518662fec61b809b12be129c4b2841b140e056c4e083d5137a0f7440c85cd20ae386a503c00b002e02540818e04894f246c00c8017002a25ac4bd80b7094e280e30988348137026c4a9c019002e0054501409b802a006400b8ea900660e2c4bd839312d600e450983971366197c7d987290d5e03243998a1f134a281c4a980150032005c019838b12f60e4c4b5803914260e5c4d987f9138a30dc7548a3b12ca106c357800b049a026c081837a92a70e4c1cb80390f3e0c5437787e08137005400c801700660e2c4bd839312d600e4509839713661fe44e28c371d5228ec4b2841b1866272c4c6839512f227346168bfb0d5e002c126809b06f6143c078895303263db408a4a07802a006400b8033071625ec1c9896b0072284c1cb89b30ff2271461b8ea91476259420d865f1f661ccc4d28c33139626340648a1f072a25e41018bfb140e2efc27a89cd12e630a4005884d0882283c1e983d5053a055404d850f0c4213644a98f910c1e39624a9c0391426006400b80151366197c4bd896b1f6627c44f484a7140e254c35b8833045e22124a9c78512a5281e01c8a130032005c00a8921140740f44de495393e227a43cb8b4312a61e3401c8a1304062efc27a80291dce1d3c4fdc3eb01aa0d32253c019002e00544d98039142625ac4bd89f113d200a405b8cef1e663b9c419434f85b620ca019cea90066006400b80151bd626cc40089cd12e627145fd8e9112f6373c2c88a0f069e104c20d8a03106a182c4af903d205626f21a7cdcf0b22283c00c8015002e3cec7488a07001601a41ba8373020607441a789bd207a363c4af815b0b9a182c4e08d471406287c0f088431bf90d3e408820b07ba0d3c40c420b88a211343ed884e82cb342c40c40378a4a128a01ac84b1c4500ce0198deb144500ce7548039142600cc00c8017002a00dc40089cb131a00d44fd827b04863dec1158e1112ed00d60058035006e373450381651d5200e45098801139624b446889c51866006400b801504063e0c1058b8b0d1e285c330906b1349082e01c8a1304060cf41278a070016006400b80150e52082c50d8733137a210c2538a171fbe0dd41b9822b049609741808e5508aa068404d4fdf867a106c21084231406026c3d08f0b1fbd129e01c8a130016129c115837320db104c808420b802a006400b80391426281c127800b20d625dc10583730456129e6ec84a704c1082e3fb841b0842108c501809b04161e744268f0aa0d7281c3cd867b0d9e08ac130804d13ee3cee2ca8f3a9f07) (ReplayFast.packedGroup 6 0x174467f50a58e82339a851c27f04fa078c11350a18112018c8508021053e0562850c08b00ca25640ab82a0a13f11bc25150838f161f0208ec11d14ed3ade05680ab0e521ccc3f186d51505374e2eb85d516a1218e2448dd2823b218c4268a8f10962a4c3fc80a9023a02b42c886530c0e20c43c28a87106a104c3c587890112022c0468eb71dae273461689c517f6029c69f8a672106105c5398333212629ac1c29099809a3fe2841d083152e218c4268a8f145602744f7887b213228ac04e8884a13b0a8484dc7af0e3d426643490331ef5425e0108158823b179408e4ecf86ea3b3c1bc50958dae2022849c3931be136d612885c50fea0cb46da508b819636d419c8958a10f144c28f87b8a1072114431508189b6170a83ec78b16852ce636c8b3890c71644431507b8d6a1aec33582329d6f02b405486170ca533c63958d2490cb06e4319485d88e2128a420c0c70b890946420806720ea0942429c37b04d60dd2389c7f916d21a42128c25106ce256a128c08d10820d9c2bc8a830ae22194341868112b203048458eb704a22a5c42083670af22a0c2b888650d061a044ac80df14ce41f4549808d011602240728f8907061fe44e28c3701861724389885d10560c8c1fb8a72908319cc33a8251152e33c484188530b9a41f45498673150e19e433b89590cea2a2c32e869510821fe454789cb0f02263435a848f1b71214e339867504a22a5c4298cf199e22a3c33986790cee256433a8a8b011a345c303908699e302b4055808b011a41ea429c69521022a3c1b3884180ce023433a867709be094454b8825108229fc4298cf0a1030d9c32e8673150e41f454990810ff2272c4c6867515161e0435a848f0d2a25c433c867712b2094454b882514ee04042c5858f0c0e190c6a38a7ea10330a4840507b8eca41ea128c36704a11c560ab83d884a3094438a80670ae241d42b8846d011a19cc2518584a1231ccc347508f97961ff2844c0f50251094638a82510cee19e44ac8673211142363a38814a1171a0433d901a84a3094433d86810d061c548454e3b986e2fec1f58e3b0699422e4ac9089811a421e2518db98202163a128ca8320fa2a4c32e82508e2b41f4549865d1b72420c54187150cf6094654582510e66349238ad07d152636e48418a830c0e02b40558a8701921fe454789c518662fec418883518ca1dfc3c6841315161c543f1857f0dde42163f9839306e91c5620987f30cba28ac04e89ef0e521c5440a88170d1a1a3c1ee8173057213cc1e98ef114e5420e3038cf199e220c26dccdb9151e181c418877f210615c2678c6730cea33c2841c0ad0156019c83a86970d361f8a840d07d1a4541fe4a3854ea0fb164c1b380670ae211b424683670ae211b42ba808d0ce619e425189590182162a83dc7b10fc536e63038db9106141e63038d16a0ef055c2e4507588da1232839c46d1c3d41c605580a704860e6413e506f84561b42835c5c31dad415e0758574a09708f413c50418d221fb41a4503d952e0324547503b8eba121c38e853308e540ae20d900502f22d1a802c38b06bd3f7e18e87e09fb7102c3b04c078dce301a7e9c3fd065a0f4a7e2c72b0e0939de59e8e769f770ddc4d583749f570a7c3924f8386c20d740c28f829f330cb41ae8f9787f20fec03a4f91865e19e41b0835d0d4e1aa40c285091f070b4403a4c1585b630525eac6df17a93dee40a88190e860f9c6734f738cf21aaa2bec5930ae115ce2e485c3018615f42b94f6d8a16062403a4bcf8ac62f3a79dc3ff104d3b1e2dc85b1032a059c7634eeb945a1a42773c6dd1db709043674d058e8e341276cc3e307d23b4620c890919cd3afe65b86310c6614fc0b5886c9d6717946e34eaf806200bc349474d80c2267c3a64ead8d0e28b2754c7fb16d233e273fce7f0b893a8e0c280ee9af31e04569400b801635e244ec00b1139118600584609817002c6054d998016366271fc00b1c7d3a460058eda931f002c4c74c818016320244dc00b1135390e0058faa9c47002c7e94e1d80163b62708c00b1f2d32960058ca49c0b002c7cc4de380163aca6f0c00b1da136960058eae9b37002c75f4091801602426c7c00b1d59023e005808e808f002c0234a5f8016297a049c00b0125012600580488097002c0254a578016295a685c00b1bc51dd600587749993002c6f04b5580162d5265ac00b1c8532be0058cb49863002c6184bff80162ffa655c00b1955272600589c897bb002c5ee4ca1801632ba5acc00b16b12dce0058b72970b002c5c24b5b80162d6a03ac00b00e91d86005876086a706240be83d6808b38740058cc906a620a46858e051c3e15e4024804b0fe6363c368897712ea1ca402287f9138a30cc5c581f7194203b44bd8d5912d609e4225827a9943002c024804b0fe6363c36889771c4633241a988290ff2272c4d889991a161ca44ac8c310ec2009c4d28dfd0f02190c70887b886a7002c6648d0b1c0a387c2bc804b008e06141a98ca101dd363e7118e051992342c6cd85a11006387c6c788289b3733246d288291c463814685872912b2366c74889b90b3e387c6c7c579030a363a6cdc76b1b3637aa748c00b133226cc3f980490096009c374854b0da61fe43bf8e59a00a272a6d2c00b1366388c7028d0b0e521fcc024804b0fa61fe401389cb1bfa26c432189b91332))) (q (q (ReplayFast.packedGroup 6 0x18b612b8a830e521d6c694406384ae2a0c1288cc7151e1b8437186d5152629ac825806306fa0e041c28a6f14ce0cac07e86b30d56078c7dd4063998e2a3c825825715061b8436a8a870dc629ac128808b00c629bc3558217049a18b4359c32b01fa0e3c1bb462d84ae2a0c128904b0d5607dc5338a930656013408e8a7f07160ddc1b980f1082620044e589cd11a224b46168261106620d408a86b30c5a12d2031ccc7151e412c12b8a830dc6018a838c0fd072a3b3a031c33d06ce095c541825100ca018c35585710af208842ca905b804203ba825c25715061ca43b28d28998f0d9c663857d1525331e6468cc69a53256454b4cc79a521ca46638a970e5a2a2c3a28743023a29fc2a58cc7152e40f61b3811d14fe09440458089011a3e04303860b1dae170c2e284db2003422c3fa4f81823a29fc7ee8971145602744f78dc30c6e20c45a8819320f9331e08e87b306ce095c541808b011a20440339029198e101c1fb87af14e61b640f0406786ce047453f808b0112018c04680671516345c30586071dae17142e1882b09be0fdc6b5c02302b134a64d7811d14fe152c1b389590f722a5c3bf8f81198f095c5418251011601943ad871f20521aac0f283f70541029e12b8a830156029c36c8cc694c70f8c53149599ad62564549839b1ad6256454982571506338e2c98e6496af181c60e495992b2299c046808b01122d5c7c48cdb138a2fec6b588171ea60f746718a7292b335ac1d48257150634a46b590010422256406f80a9014e4222800cd291ad602ac053900101be25641cc823b04e940066b583a90152029c2ca813296af095c5418d6b043a34a45ab87f9138a2fec40b83dd1e3934a66948a87023a29fc6b5825715060944031802309120d9c2b885790b2a29dc3fc80ef139608744d886a90dc639ec5474d9184ae2a0c36c80ab014e08448254d299ad6095c54186d9011602240468d6d1b223e247bf8a731ea634a483889db1526299c7dccc2919b53dfe1998d6c9b23095c5418b57091236427a9c3e3102d3c761cf835c9b0b16841d7880c9ad729ac6b58d8515253b4615c82b504b9361612887f5011602240468333065629cc7c483811efd35b612887f49ad7164c12b8a8314d60e5c7648a871ad62a3c370880c9ad7047453f8a771ada299c1b3854b1af6047453f854b135e35aa6bdc8a1200215f26a2c46f098d350e0f282229a470ff44154d0d853e1c7a678c23b06e528fe6198c37147d30ee33281d50d1d271e3308cf084af30ec4e588d1138a30dc046808b0112348c7c48257152602744f78d4314ce0e0c6868a6b040635143f587ef1f661c4c1a28349057a13d422f83dd01aa018443b89c7123a239c54b847f0e7a01347dc8eb89a8b023404580891a463e246868a6b0406047453f8c3b138a2fec6198a2b013a27bc6a28a971c6a248482484a510e635ec1938859126e29da6bdc9ef013a095c549808d011602246918f89023a29fc6a18a67070630ec4e28bfb1a8a2a5c4908e3518663434535904910e612941018c3714560d244a780d120b535161b382571526023404580891a463e2408e8d0d005629cc53582031a86299c1c18c3b138a30dc61983f71a8a0d24067882b1ea615e26a2c2571526023404580891a463e2408e8d0d005629cc1fb8a6b1a86299c1c187ed138e3eca686cc3b139626344e28bfb011a022c0448d231f12047453f8a2b013a27bc6a283b11c5e35ec6868d85152e3c74859887a9b0b0e4c35780ab01523b4441a883108261e146c284549da30d9c08e8a7f01160224031808d0c0e182c76b85c50b860564080909f0b1d3436543811d14fe095c5498c3b1a8a35ec717808d011602246918f890646350c5338383138a30dc6198685145602ac053809d00ca27bc1c98cc71a1a1b740fb822714ee2a3c1a4893703a63fcc0688b449af7047453f80ab014e18346328831150e1e2466386dd151d3516046808b0112348c7c4811d14fe30ec4e68973138a2fec04e89ef14e6351454b8e35124235ec0418085184e24542ec8ed09d5b243c20c4d7b84ae2a4c046808b0112348c7c4811d14fe350c5338383187627145fd8d45152e248471a824f139a25cc61689cb131a30dc515809d13de40f46bd874700c221dc5a8894b11960e4c20d833319c637c41ee8a871d5a42cc5a181b90c1e18dc41a854f216b3fe425584a90e261ae40fe8232a1671e5c41982e5215935ee1c18d7aa07b095c549808d011602246918f8907062a5c39e8d7b93ae0f746714d4587ee338e05580a90726338a6a1c5951a89348e1288da6922f0f9448b4d0782b2171261dc2571a4527ce330872b03ee34924e3c3671a0d095e1b3868500c6019c2c989f30aea30ec12b80670d0a0d9c4f980a9014e018c6e48d4301dd095e53b8849151e047453f854b207a20fc54b89c700ce1a141b38593074635ec4068a670dbe29ac0268dc90afa033c23a848d1ec2127c49489311142162c61988a3135e03c43498d0f04ae044a81ec685150e40f48594c3b9da630ec07749f3804627ca859c36700c6019c6e485930afa3b4c61d848d2163008c077503d907e212481e50a1823a29fc0458089011a181c3058ed721421712857c38f06b9428626d90a0a15b197c35b499b8656266a4e3c73d151e1b6c4e350ab8e66198467d868f21530f740fb835ca14f) (ReplayFast.packedGroup 6 0x2fca85fc38b1d7542f6124823b0de142ee1fa83f300e942e620083ff00e942de41488250802302a5bec66119f61ccc5be50a188360dca666c833184e333284fc29307a53f6e3ce879f0035018e0318fda9edb018c7b64f8380c63e0a7ccc0631f313e460318f908ec7018c3b1400b80c6002a44ec0631139302e0318c0a9b33018c6cc4e3f80c638fa748c0631d21263e031898e9903018c640489b80c6226a721c0631c8538460318e109c0b018c7024de380c6378a6f0c0631bc136960318da49b37018c6cd4d8f80c6363a00ec0630039006e031801a803f018c00f4d0b80c6342a3bac0630ee933260318cc896ab018c5aa4cb580c632d24e8c06313a132be0318cae9863018c6184bff80c62ffa655c0631955272603189c897bb018c5ee4ca180c632825acc06316b12dce0318b72970b018c5c2404f80c6013a5bcc06316f101d603180748ec3018c3b05091857a40924fbc3d907a606a44fb508b840a2e2c15e8344a113018c2f885ed00e9420e3309090a0fb0b34113507380c6013c13a506b8cfe19f44d9504b8cee19e44d9504580c6002c41382cf06c53f86031801f1fc11de60318d0b0ef140f6031821d18361aa42848f829f2f018c7cb503b85a20b3c1b24e8381ce0e847414ff180c61d8438f47c580c601d45ac84cf0b851c863e287209fd3018c00f8ff0951f018c1bb86d1151e1b3a7ecc17d17b539260d88e489d1738dc74586368a7f125429f84b49f8b018c2fb85fb00e93eae2f685c89f3f1c9438e82f705413e06031801d0036007c4b24f7f8e3a3dfc3914897911e225a7bfc6831e7b0bd41504e1d80c620fc70e4029875621240144f0781320a742704f058a5611bc26e4f03804a135c1514f0182020dea758c2111d612f6e0d38bda8fab19543ea86529dcf1b5436745dd8cc233ec3998cff0f261a3c68281730572217c5a889631686183c30985dc9db3053c1ec4eb78a8e11f42564eab839e196274dc5b70b62065c8224e978636115a738c0630fc21f7c18d855b19922f744164e4581fe023a6e6c5231c8936f60e386549b6b077c5634d9781922b526cac0630c8a073465a87e49b2308fc65f40bb817605026bcc24b0d9d35b63c68ad29a77078c7ec82289a53244c41a88310b620ba428c8ccc9a2b13fc26f4cc79d2e2052652cae104062aca623cae70e7a2b825edc0c702b11186031801b08c12ed632f868c972b2b546bc8ad0952f08fc1b94a9380c6007400f801b13792a3e0d68b7895170bec0454a8782061622045c06301150ed619e83b4816f0cf405b4051849e0142015c33d0055295e3408a5695071bd474d4a7f8e6e345253bc3371ce11eae031817900e91ea63d480990f5529be0528bda94d70fac76c40b7849e02da25ec33d0979299e0208f0294af132481d4a2b87023eca50bc0a11fd1218e23688629417285478249ef8cc23f1244ac7671129278e29a8eaa92b31e8c77348f1814a23c24a4c043129125463418faa8c5b0e4c79e43cb88ba282a1b3c6771e01095e1798f9e84a314ac84f411d8d3641ca056c1e5142d02ae33d89508153018c00e801b003e25da053c0630036007c00e8a56813b2b0c1218b24811b018c623408b803a3292044c9e30691019e1fb882880c7018c53b406586721fd2031c063176a35b2031c257150602240318251015602a40458065011a0094235809d00ce35b4424883f151e2a5c4ac872d15162cf439287af0542373436b832d07961a9c11083ab08990276031846901120d9c12b8a83023a29fc045808d0e52412c3168a8f15161eb42a58f071a522a1a033c02504ae2a0c044806304a2022c032808d013a019c59e87af0dae202435383a318120882033c11d14fe022404e8a8f0a96095c541806308d211d4045808d0f5a3c1c5438067096e3b4c7358d9514cd019e545811d14fe2a3c45089af00ce377454b409d84ae2a0c05680ab1b2d022654989ef013a29bc0538a8f0112210c5ca4089814e2a3c08e8a7f00c6022c044808d152e28ac5458db306ce29ac663883096a73d947784a6b92b21dfc3c68eb7150d28ae1b3809d14de018c51588310efe29aa539c1931d7d29ae1288b3d1a7528ae08e8a7f0116022404686070c1636d476b41e18c16174431840a79526047453f809d14de152c3fc8c2906ce029c54b89590e5a1d0c3a2903d1515029e12b8a83080e40a4033409d95260cf404e89ef03c2029c54741e1952e095c541811d015a02ac045808d10861f943f486e30daa07843d88a7307ee2e8a053ca9713de0474128808b00ca019c053877f0f0a1c7c5438dbd10560fdc53982a11b220782053c9ef152e019c3d9811d06ce20ac1fb8a7303c220c40538a6a93df047453f8729209618b45478a8b0a962d4a04ec11d14fe2a4c4ac8a2b013a27bc3fc89c5139630a45fd89b11c6a3dfc547854b0e861d147ee8f8119ce183c43d9001982a420a7bfd001067a04740158f7f14e5400608e8a7f12b21ca403182571506094405680ab0116022404686e30fc61dfc4188d9306ce181c76b85c30b8a11ac8004a6b84a2022c04687af0e3e428438e406384a2095c54180630d4a412c547906b14d62a4a5a9c7f9139626c45a9506b86ce15f2694c667151e1e0408e8a7f0116022404687b9135a264c3828d170972331e303860b20d529ae394862d151638a408e8ceb14fd)) (q (ReplayFast.packedGroup 6 0x45dc84491bb036239748ca51bb972a46d434b82a50ade15a48449177237639748c951c595d235dc56b43cd8046136c1e651c38bd601d28dfcd77235f2b546be8ad29bef061c0c48362972b46d415285070b9a17942f791bf172a1a848b286e50dae077c5728aeb15be2b8c5738adb1bee35f25cac5ef0bca15bc35085cd082646bc37891c1172a46aa8e0c38d191146be36c85e50d42141c2099165235d46fe15291b50d421b8c36a84130bca45bc2839164a3572cac5998b1315f22c94597910f1bef37dc6ee4433886610d432c4fa183ea02425cacfa10ff227144198bfb172a35dc8d551bd871e32228ddcf632371397614a801d0d0639728ccc32b233146e60d681a9011e0cdc06651b596ae46d2879d0170b1643cc83a86d2a36f090c3694d278e66349a8dac2a50a0e405c2b48584a34b0a948d0c5070919325600f801d003626944ba8733192a39f28c3c335066e024a1e6c3cd0b953dfe41f8ba69cef0c6c8c343cd82fa06a40ac42a58826469415291a117d217141e680589cbf3e5c1b142a59cee0a948bf91a50d2e2d5c8bb84130b8a397c0ac806f1e7a3b165d0871e9cbf397c00d4e779d8a46948bf919b1efe008c00d85351ced3dfe15291a522fe3b842e4815900e201bc83a8f9e9cef39dc7bf848c9d8b469417e8e771d89457e58e915f16653dfe0398f7e9d8b0bf47628f7ea3472d7c8d185c2a367006c2969076a3631a5c6d5510f95d22cac5998b2f221e2b5a8d7c1df15ca39845734d6188060cc46b051a588262fa48d25165865645928d6d01115c60c8c1f184771ea5029e3d680a6a3572b8c3c28ae6a34b46841528697234946a62308c6d0b1d469e57584bd15b1000600089f497572eac50051a58fea17142e180cb234736cc2358092a3432d5c8cd519f994a2b1a8cec5912325466e77085c2a31f463c2e34d6d9ada2b428ccc38b145d465e4248ba6a32b188400f801b1c35464e2c4858508c2040424d804aa3230e6c405518fa30615d2321c6410c861f927e8c1df15ca2b845758ae915662b1c3998fd0a31b2cb43c68b26a3172da4541518986562f828c3c8430fc94616511882aa307030c8a5517d9cf2205a8afcb2501922cba152c2a522fe00748be915ea303084c169515f854a36cc8af517f836206a42e251799cf245e458f517d8d0645da8bdc29903e945e6596872b166145de17e82f50e3d45d65618ae900a22b5a8b9c84d0fc9456e0158aeb15662b848ad8ae4a29705e40ac42a596d6452a08dc3350de242f4152839306ee013c08d81230ae945c60ef8aea854b0cd437890bd072607d41528274a2df077c571901115c945b619a87f4a2d72c7c8b58b3098eb0c8c63a516b99f22cb28b4c6670d6d459e5ee882aa2cb100c8b1c38b06b945865e68b30a2bf2d5c2e1514b96ae452a8aec3a11b0d456e3998a2aa2b32cac8088b249f6f3edc595515796321e3458b51559656360c592514b804a452c2e151538cfe1fd28a8cb231b062ca28a7cb191b062c5a6ddcdbb1632199c58b514d965a360c593514b899612328a4cb2915822c6c5978fd115a9451e1fb882aa28b03245865143847607d28a0cb2d138e2c7a89fc6610e25257e5988d17165902ae4af87850f0602ac4bb513d865a408a89dc7bb0f72205c40a854702e60ad47fa513989de3fd2772cee512e944de03a84d31b1d3b667cb8ed8a26b17c46e4508f80e201cc2084eab909a3aaa805d08f21592726422900b139144ce339858b0b1214c442e5131837218cc0cdc19b02291e3e117878f0d6d44be33d8f9e8bbf21342ef512d8e7a3492895c3112253108422a5127863a1b7413e5125889e114c1ca81d0a24739fc6d985c88aa7154c2bc50cf80ea100c86751218fe60d8207fc0ff0b1d447e2ca9056a23b03ac832511b8ce61b64367413f827604fa022c337066a011274acaaf16623a5458a511980920dea481c3e31ea6240c1de5117866a023a88ac0cf1b8d444688883daa22703f41ca8378a2230bcc1bd510f87c63892886c23f06f5442e2bb8e7501dd442611f83788c7b190c31e8570a20f03e41bc510589b61c72881c49f00952ce63398b38a203040c211837aa1ef1284211842121ed43fe1c987daa1fb106c1ea50e18202438287dc17f03a10a9618b82a4a1f3108c046832b071610842308376a1ef007487550f58f4e1e9423050f38f421e8c23050f1918221ca877c4db1f3d43b6195838d1be143ae24f84a10036012a874c32b071a1f6a873c24b1c22163a288c4b30a2212da872c075091615c2871c07102fe157c32950e18cfe19f40234c2f870a01344008c2f0225437e1c2804d17d9437670f8578a1b70b1c18f50d98b3e3f142ba50d785da0c7a2f4c50b107e435c229844f03060eb403a82c507ae0f4c701819f067617a40ad50d78a160b2c03a817d06a60f541758339063e1d5415150d58756113c2288317030601d2869c7230e3a07cc150504d8f264132868c395182d433e073835e8fb7090c1bb47d38fb61f4c1694403880a100c03a50cd9b9215f40c2850900e9432e2e285c3029e134c03a4e3d87fe38f2864c39b1019431e16182a4a06720fc7484f7b841e0d726e9c9c517f63fcc6e98f7b0def1e2437b4f7b882e21a4819887b1ef5374e7f989c517f621a441a8c270c2621ec5a18dd31ef543162eb886ca1870a6c00e50c18826) (ReplayFast.packedGroup 6 0x36ec83481f7041e46ea834d0690ddd32561968951136625d44bb865f0e2607dc1b189798792326c391453f8d42122c72f418f814e348c23a857501ca063c6d78ee1017e14fc36e91e71b5619fc8358091137a024c64a453f854a063c6d790ed0de5063e2ba80e51c36029c23a82a51a46415c2ba80ed01ca4924067818f0a7e13f42e1804f0dde02fc9258621248d14fe1968f9700ea0f4c1498297136625d44de89a523161fe20c7d24b065a1a5c350848b0dc6378c7cc8f9705560df41e98293052e26cc4cc803b1222255c4de89b9234625e44bb896b134a181c4008667009a30bc4e589cd185224b44c68c2d146e14fc3c7818f022d492e374832d0d42122c7cc8f9700ea0df41e98297052626cc4cc89bd137225dc01389a50a961e043968cd6a493029c6088ee11c0941e64d291a320f2009a923c32d041e007414c823906260f4c1ab827498230cb48e3477b8ef62a0a2e3d0b310d9091660883910b8e0912922cd571c49490e8d880a6a2f745ec00e524199361c7291fc951012648f638e86c10f5d486e6758b18814f029c90d8ee1091a141c91dc593247347a42ba4ee58122024c0478ee4a46f0324570523584960dca916d1a11f75486e05386e50dc21a5c916921a9b6747a48918db3012e460a919ccbb1661354e3608c411aa507a6195839119121fd40f48a2e9b63172405f8db08197181c91540a7814e15a406586970fea0cd419b8e1aa463123c5e84cd399a62062917cd3922df0e4c227509d81f21182053c0cb014e20ac2458bdc9d8b21144124e058c2e170a022c0450fe9190e1408ec4814f032c05386d50dc642743218e05245e077c8b78a3d14e22ba45728ab315be2b8c563878d0cce3bb441889cb033a18344c6878f110948be065922d8d42122c8b251ed8f1a2f44676883100860b9428d819d12d945665748ac322b202dc56b518f811611841bc51878a62128a8b6c7f9177a3d82702c6170b22463c6d9852b0b0932165718f5315a1046e39687ba814f427432180cb0d421a5c15280a70de20e4c53b920f190a046a053c697054a029c080916d008d029e8f68e05014e461c1bd522ba3a620c2910c001244148a65728ced15c5489e57384bd15a9487e57284bd15a5031e0638046a41724bc4da51ed9bde092c048833706f5427632180971b6602fa2e3c1af0b8d3f6e0d3858e8b8f069c2e3464381961a5c620848b213a1b8c35082a5243e190c8b281df1fb63e048f98f690121190e620884d22ca3f6c38f91f3241617143218dd505860c6c32284528c870a848f683150c8615d27edc77f0f3e3f6c7c08fe91f1202dc419520ba416378c14891d8a43f032c34b91170fe91f3630d85c523ca067c3e587cd0cad09ce105827308a54876074857498831364620521985220c3618682d2a407430c7d0509da43e032c3508697054a489c37883930916480c427820b089e0c4418b807510fa070473f909ca4071bc490c9203243a483c19a90bd218607d2913c0cb0d2e1b646d7921a986b136461a51a9a35236e43fa833501213c761958f1ca44b0b24208522399361c7a910ce2b1fe9487e0658697054a487c36c921b08060cac1c584fd06e61b1438e521ba4361fd290fc0cb0d2e0a9437887f524230cd4908521d8726006c11f862d062203d48395203a432186c90185c4a4370cd419b8965097a25ea90cc4d90c32170a7d0c71f15163e843d75217877606540a152158f820adc3dc521387820ef4170828aa4230cdc907c39314bd21f60bd887c84d309a4226520d961e19c4586520b80de053404882a0a4133b7453e5207889e114c1d48e02a343030402346c18e3a0bdc39240cb8d82032c8d086e89dcb006c54980a9003a3b9284ec01d2139481600d8a93015200744ba80270e7a2ed2901c0950f5e4792900c0950f5d47fe5738d7715a9054e0a9808ea22f0cdc88b51fd8e7a3d4a8d0ce530cf63b8424691dd0e3a3eac03887a703564762360c0cb054a46848cd912303561234374807117b636c436051fb84320d728fcc6170b0947c67a98acca28b2c2c8a28b1081974684065518181da039420180752302023a8f7c1df15d22b84559919f158e2b8c1c091ee8197032c15291f1239a01c403984fd23ba172474e80c7004242147cf51f787c60f028fac58b0182386a8f9c68321861c7a8f2c14902a6479403a51f1a3ce032a8f7c7fb16d22efa8f6c0750542038c04851eb8b161fd40808683008d47a62e191e30b91479e77086ef0f3619ec38e51e59eee023a122c37506e6011c1228460a3c706ac8c140cb97fe032a8f0c6c10dde0e348e0826706f11b063fa86c106f5032e8ee86170195477e3d1831522e5443664d82fe819747741528ee1091a01c47d58e9d17b606ac06591df0c4244348ec51df8dde0dec3608e731fa14776770848d0a0e170a8edc20315b1476600d8158a3af080c89f51d59066474e8e987850f062c828e9cb230f1a2ca28e5c4bb2396162a8dac32d23694696370848c854b0a948d291d188da36aa8e7c2970e494736371848ca397188423051c98fea0cec19c8e1aa38f1a5c3fa51a5854a46c48d251bb92ea1c4c4d951b58672089272fc32d1cbd39768bb82970e3e1c9426c87ae972b0f3c2e543cd96b20ffc72142a5854a46d434b8b9522ee397401283cd13c606c400f4e5d854a15a45ca91b50d2e)))) (q (q (ReplayFast.packedGroup 6 0xf141eb40a7831e15a41528507014e405c2c240a78d2e12246d580a6861f0c6c85d82d2854b063c187836b0b76141c152901720ea27c4360895e99ab2bc490d8b0a901742ec1eb42a5831e4224310830f0b7a0a9436b91c7091231b405389f11b6e0cec048436b861e063c28386e1234a41d42b4856f1d861fd41b588491015257e06586071aa911b60c88ebe861f3a64707818f0b9a12242f7895f1dca063c2f290890be215a4707848908da11a428382a50c462dbc1878da708ea162c07e87f506d60dbc0278eb521e647bc13a82cd06d11dee56b8b3315d20f8c3bd495f8c0e45e44af8cd50d413b96152818f1d3b16f484483331a313a667078c9d1679383e0c782a5014e16f42b490891b6e346419d8e1a9b6f0ce414983da9aab092c620cc9b0da52dbe3108623003d27c631189e98b26472a1e3c5350f590a9e1538e7d15a50a9e73e8f51157d09ce1e982eb089d09ae18a8452831f09ac0c7846b078e48ea134c39304d232fa135c18f08d6170c0c7846b00460f1c13585c9017e4612135c18f08d617241e3846d03e602fc152826b13d2008c74e817714461bcc153884f04e50a9e30c801f06220a9a4f4c2a5031e0f1c23580bf08da07cc2e4802314463a740bb826b13e2082c4f486dd07163f424f8c84d0c32114c18a801e93d31bbc1b4c31d054f0e4c226426b804a008c23585c91d3a01bc1538177017e288c303836904d61b646d7922712d7345c90f426b8f521bc4310801f0622113413582fe86d30094011846b0b923a7403782a702ee02fc5118621003e0c54229844d0f960bfc1b491c68d433d54595430d87e60a3c1864527847e0bfa1e8c20315850f1e8e8818e8533149c29a87e483e702fc62086c1003d063e053818f236247720c7c1f307a21a8405386071b6e41dc2e483c7031e2094401883b1c36454c915418f814e1a840f983d11b6e17241e3829922a6181c91583d1014e063c3508db70b92053c83b88491da603bc6e442999b6e181c4b589f083e70f4435080a7054a20ac0f991a323ce0ce484f41f39b6e02fc30389e913e20ce470b83d3053207cc00e85310a6a1b4c91549f19b6e41dc30384750b4626944888957137a009c3c1872d13e23a644c18c33133227744d68ceb227527c683b86d713e127a66db860712d60ce41e981f31b5525e66c18abe92d71b6c8ed43d18d42029c1e8896b16be170c2e290cb23762dbc0aa83c9059a13f48d284d9014e25e4341906b240525e627e91a509b202444bc871f0d2e3b924b5c3d10d42029c15291b312d610041ff882500ea200c27e90771c3525ae15280a7236625ac1e882a5014e46cc6aa8e0f20ee27a4772c67b1dc9383e7708d55854a029c8d986a10d2e1b5c62083c500b10f4641583d092f31ebc36b8ee087a325e415280a71c12490c77090770b923b9433d83d10e4925e615280a71c1225ae35086e1014e3b8483b80470092477430391a500e601c415291368d4344344b580a7054a1a848d989791aaa383c38d90770b92024404983c90f5e1c8a6aac96b1aaa25e415280a7221a1a848d98fa10e3620ac83b8ee49f434434620896b12f20a9405386a1236602aa4bcc0a7221a1a8430391a91f42473427e89790b9146ce4a885c104891c6e3f985c10e3546a63508607221a029c1528e091f424734038807309fa41dc0248047226f414484dc7f306f5414664d91369c130ce47044fa192d635543774e0f93d213f4375c9e90b8209146208607078a0f6c14b829d00ea061482886eb23650f1619d83c50122426a055c607247a170405583d49aab1a5c350910d014e0a947078607248217046aa4e0f8d2e1a8488680a70c0e01641e2922293d317241e48724848b0ce412246eb835e0332350d10d12d6029c152847516be170c2e290cb237613f426c8155052e1a8437591cd1f420f4c19c89b3012227a47074fa1852e05545af8b6f059a3e843418ee49c1f2f2490246eb8d42443405390cb052e25ac15286eb07e60f4c63891b50f9e0b4a350c0a7221a432c14b86970e3e1a842e184d912d6383c16987cf05e21eba707d10d014e170c26c85c502aa432c14b86970e3e2a2c3508b5f12d62dbc707804b0d2e46a28f0c23905fd4436053924d1b6e02fc8f08339054a44341e982990c420072886d24b248e029c9268db70b9202fc30391e1054a0f2418e8621003a08e48865247a48e25ac377524da48e4772925c96b248e1ba2924c23b06e609c40fa477b96562ccc3bd8b1ca48f029c34b806523c1479e2e185c509fa053c03a51e192d6029c8d186071b6e476e83b91d792ee360c4d249e9808e01244f451bb814e432c1ff882a92d725ac05390798cf636aa055c33b004e02ac418496ba486029c83c8ee1031e1b7483b91bb08ea25aa83cc0a72246055c83c91bb8cfe01928c5c5310a6a1b4a835c67f22f6091c00e4e0f852607d24b5c9b312f625d44b591d7134932568ed8ac490df27144e58bfb132626c44374c118f062cc2437ce251afa1cb40b987bb0e0e1c2415a866d10dd14fe4c98706848b0a7c1ed418f814e0a94196818f0a0e15bc8448f971c1e397a0c7c18f0b2615d407280a7031e304419682a51dc247743108244831f029c19682a508ea063c2b6853f1dc212348ee8fab20ee3254835804723c141ae1969152a0d30cb41f8915c992b181c19686ef192a) (q (ReplayFast.packedGroup 6 0x31bc12791d302ee298454a8afb15b22cc41c18aaf00d62c542a587f9139626c490a87c11fe638bc7ee8df482ef02a41da86f10a8231bc1be87f923a61ea46db89c510662fec47e8993082646fc9158a770b9a181c74c85c30b8a21bc0bb8251026a1ca44098321066a297c2c783c10d5613541b78103050209bc17f901a84d312545e841778826214c0818101237e17342e28bdb144605dc1344c6fa3a61fec4198413138a264c5fd88310c0e43f46af872910de31bc57d50fd8fe63a6408088529abf36dc355821b1e3e063c8448d5a98df1fec4198417082a272c4d889c513262fec41886070b4621bc5308a951662335c843854b12d921be7a9881715aa2b4c1d98c6e8a83474c2d18a01147a29c45758adb15c62b9c5728ac70a820e0c54e806b15be1fe45e28ddc8a831cb43fd883119ae20cc2a585470a82067443782e112d90ed61da8d5f208719d46d34f2d811e02441c5918e948f03b48d243b58152357c3a986e31b6e0ed456b8ae9158619d405b8a471065190e47f864307750ed60548d5f0ea619d474586e31b6e0ed26dcc3e306460eea1dac5a31b72298454a8b2715d62b1457d8ad922e20ed41c086270ff601ac4e68aaf185a01344198835184e1e5c4b6819b8326066a6dcc5a31b722a1455e8ad115c60e040ef87fb0c4e01ac4e289cd17f630dc6168d771ea63cb427b92209b7319d42d190fd03be189c30b806b2276410c3bf871d09b609446dc858f020647cc023513b95622a641f18323070630940678eb2a08720cc05b9043159144de1c083851535410e20a8417016e29b451c8a9b070a01344008831139625b44969042a1fb19d45238ac715660e043fd89cb125a234456d8a71147a20c44198607082643f456f9137153a03f42c782510d8241c289bc60d033a0e043fd89cb11a2013429e8884a1fb06745388a3d0b46189c0358a9d009a14f44b69043987a125425a453d845e14f2523c77f148d357e6af86e307160cac6d386770cf21a6491691209cbb24d48064db78d3a029a6afc0a90dc6168c6af8a95164e2ccc5968ac515b245c41c086271b6e1fea6afd1590b46357c5368ac715a62b440ef86270ff236de4e5898d1b6d357e3fc85a3138a272c6148bfb186e263472e81df1aee3d4c31384f71abe410c5348db7157d410e19180b71e660e048088ba91c562a247fa4e5d939626344e28bfb185228045388adb15c62acc57292290f1a46b45e88831091e146c2498607033a299c193858f137603c407e80b5185e2a726afcabd164202dc8d64d2387b21c5c2e44c3587e60b141e946a18c0e1a82375c4b90d2b264c382440188264752054c0a90d2a36aa1e6d0bb06a70ccc87e418fa1121712055c5570fc902a605380a906a619d435580ab079a1bac8d8818f16b240a4200807509a641dc91f418f8cea0b3472e818f20511bae33a86e30f96279c38f43cd879a20921ffc4b90e190d4e375835323a602a48a38b5907fe33943f983d502ae1c5633c867723ae181c74c46eb8152029c35586eb04362d648a346eb86a61bc22e0c6071b050d4e65080a884170cec38a40ab9a46087c5ac40a9a34619d405480a71abe468c33a80a904162d5c61a923d09b617042dd84d3048a1bac055420b814e02a48d190430cea46c489b923f0416134c26c829f042a1c7c86580750f5e45dc1a951378676055c3298b5f0b9639748bb84d309b201d489d801a8417029c8d88093012248fc4bb80270f5e134c3c2871f10660a5c4f38413219601d489b82710312060c10551b189b611cc38e91a98a6648f28d2d0890af1468e0548dab01961fcc8e98e9919ca194a74cc6790cee3a628c2c5c50b86053c2678074a0a3123c6b34d3d965a359c5984c6f8e5a35f43848a438b9a12e42e1465382ae41ac5af44478ca2111c32940a998de02a433a86e3014e290c355821f0c0e19d45f4841320a2053c1fd8d3ca19f0e848674a438cea290c64e871ea27706b489d4fe180363f8289dc187019915763cf855ca26f179c8e1510d8b323aaa80dc01f08c2406a745c4d90f3a1c72236c5cd2112206431982ab08d909ae20e826a9ac70fa46b140a998de181c37180a70c2e188431180a9065a455488e86170c0e1a143fc89c5139627346148bfb125a30b44b98831106a4824174910d0f221e345288a15164e2af45798b0d154e370c65b8385009a29cc7fc8e8b0af2282c067873b022e18bc40a510d8c2e181c9048a5514322cb457a8b0f14e615e407287f50cee19e44d240a9a2aa44345428a51142a2c9c55e8af316422b4458680a907020b543ff8831138a27345fd897310e220d453981990ae215e42ca80cf185e2a9a886c6850ff227144e589cd18522fec4968c2d12e620c441a8c6524120ba46b6878d14aa28645968af5157e2c3c6e18cb714e615c42bc8595019e2aa4617804d195206647458b430c5e2d44879c3e9103129ce41a883105d2173484488190c660aac539509f8f2e21ea637cdab0cee19e46378ee59b723b92835cd1921113f462f2895a9f431e5c35a488783f20c9411688869eab135400f4ee59aaa163a74ccd550096163a707cd3d07b20bd41514db7a3da4042219c559086531be1288c6f0095355633b8679008d27c65928bd11655257e00f81550b950f160be85ca86d70e4c22a42a58c9e114a0c7d1cf052e16fc26c8db71a32) (ReplayFast.packedGroup 6 0x1bc30385e516be0fcc426891101de4152549c3f912f7086478e4977961a2c3c5068a7d131d00ee01d8cb50eb2181c0549089031e170c4abc1790f973b842bc403b8076029c3039089031e170c26987ab0af11c664908ce68ad71a0c745856b003915ce012868121dd15ae3cf91f282b321345f3403b814e00ec37a8607015242ac3d982ab02b228445408b1f15c21f34585860d0ff227145fd8f650ad62b3c6bb8f530bb21d322b5cae1149a2a045088073055615ac2e685d91e7a2d4c5d0456b843225da0acc06f014e00ec30390ab02b22c9c575865f0ff227144e588fd131a083438c8ad906461f2c4de8101066e16242c7825109461e742b9856b019a2bac09a85bf17b61c8c6c782810786104c84247cb8d060a547bb8e8b0efe1e7c4198a930826445c924471984323a3c4de80e52381083634084db08e634cc6c741598c0e00ec05390ab12f6171438c8159018615e20acc5c521020c640378073014e05644ab91e50352067c10687cb08aa0ea475185788e33170c26c85c521020c6403780731e7a1e7c38c8579230247624bdc0a90c0e00ec3e682ab215617344bd87f9138a272c5fd898d103220543a38be50c1a183c4dc8d7707ce2b4453689fd1472171a4dcca0113712f9656f8d77159926e65638a3d14e2432c571497b8ff227145fd82190b9a25de69c8f1c8f9b01cc2f28be521021f348c18dea92af023c683420d841a0a5416949118752073c22b455d8d02136c4f5420b873e09d201dc60700761d64846403b8c0e02a4855855d00762c7c84687f9138a2fec10585cd16be17142e1895712e9082e039829710320f74187820b041a25d201dc6070aba02a48558c6f211a0a5c01d8b270ff227145fd89110b9a2d7c2e285c312ee255e0aa84d922952446039881907ba0c3c105820d12ed00ee303908d052e450c303908d21fa0a5c155855d00760fcc105403b937225ec01d891112ae26f4306860f0ff227144e58bfb17362634865ce350b8d31be303855d0bca2f945af90cb029e179487e8319052e029c637884d07e60c3c1388457039e03bc6f5455d8d02136c745855d12bd3b661968ed900e9450e341820d0672450a8a5c6830aba0072637c55b18dd43f61fc8319052e08641694d23865a3e5c6914b9586662e5487e91050f3a1e7c7f081551a32063a882cd9b13661a048824b95884e10947f084d90f3a2e54391465382ae0cec3298c0f07b6188c14e801a9b371a0c19c8d9aa277064c31a50fd8676194a695c06116a2252c5a1854f1a5542f63068a9114ba2884209882f16a6276c4c5832b071642b41158372a15702a4377508da112432a825ca4700e9411e11a8ac6a05b38d4436501b8b9a422440c829707ba31c27f4c32d1f2e357a79ec5c5210205dc2bc91e522953c8e00d8fe89d33002c4154df595be0f9c7784d898f3e0c5420e8d9508a5357e1ea83d3029e324a6a7cf9310660b6c172825c9a871d5c0538c6e99d308bc3cb90ac995713dc3464c93852e01d2637c75709a6179c2864b9b97f630cc3a3904717691ae602180410d712d8e2ec908c96b301845a8894b1686153c52fc1930c6d293e23a8d4f014d290e1608d4287db217c4828831106a1e4477883ec9447145c817498f938a272c6198bfb131a420c5418cff19f62f448599011057213cc0b9895c90df30cc5fd90aa90a70fdc4164841923a11fa409c20321051f164c98bfb19fe290c5bf475d81e2045238acb2319da2ca2375c84d0716156c3ee8559080643e4227469fa1f20dd2321c38515510f16026819a876b2b8c3c68ae482ef03942bc40a99b6e05dc321875b0cea1aac1da91b101520f14108821b04e23e7c5ac84d3205201d40bd869f0efe1c7c79e8a7714bd1a7e67488308c870ed40bb8db70c862cbc655884516261a7c57c854b072632ac5958b250cce2cbc8e9922b1066181c2098a7720961fd490887150e5220743dc85c30dd626b238ac6ab04362d643e2807122cd1a7e32181770d3e0ed405491748d3f0cac1c5840706ba1a7c10f8b591055190e1da80a902ee0f14655884523a6475491584130c0e190c394881d0b8612e43fc89c51396264c4d886a10e0a199c5798b231a222c32350cb29161e3c8c3dc46439b6e190c415840b08121f143508267217a1aac907884121091a8601c8bdb0b89190e65585f316b2208410d83170d560b4c33c90850e2a0aa404c8d88878b1bc41dacca102ef0f141c983c50c8619d40bb8b25076a2cbc3c28db7106620c4209860714ee1a849088a4f2492483a350c67509b646c484085cb02fa3662321c177164a0ed45978785166602a42d18b2b078a1a843ae821d06560e341ae83dd248a190a3aecaf9164a2cbc3c28ae91522297488791ab13b6189c4c589f1245620cc7f98495205905de0bb832b076a36dc1e2838d0eba1ea610e8675131e1aaa3aed1d52456104c30390fd1b4d03d607a80468c87369c5cd8ee4878b0ed4378436f8d3e1d747c1426fa10e146c4d7898b17a105de3fc80a9076a05dc378836f1b6e19d43fa832104de104c90884db236211cc6cc8643078a170a321c5830c5a2dba2a0cc3717f63d4c5c7872916c50dbe33a8db715d61fe45738ae30f0a27145fd88310c0e1fd419a833712ca42048d885cd192509be4198fb11e9e27145fd8c2907c63d4c394864282ef02a41da86f10a82))) (q (q (ReplayFast.packedGroup 6 0x260423689b30d02136c74485c910fa293c106446d866a33c21e7cc3317f6341414d410ba11217c43ac8831106a1dfc2098f77072629dc4d9868109b6363a083c0ef007620c441a877f0826194c6cd910513661d6465a84db21123542077c03b015242ac0778a111502293458b8af1163e177458587f9138a27346148bfb186e25cc6e18831106a319465b8a730efe104c0838ae11de20f9440b87290576029c1c98ae11c46240c5528acf07062e3a083c0a901de2c7c01d8af10bba2c2c3fc8835082620c43bf89c517f629345408a11139a25cc5398d9b0ca61f644ba40ef8ef60f3c01d8831106a0ba4209877f01de42ac3fc89c5139627345fd892d131a25cc904831d08da15145288a15164e2b8c5868e2f1eca245c1c98cb714163b3428a851d187e400c25681b50216041c23a844d12060f745688323184915164e689732412272c4c689c5186e30cc41a841310621dfc37a865f18c21ae46328a4f1206231456c8aeb162a0c8c1c98e23155e0e0c677908b1de211f42a285510d192316632865f1396263435c89c5186631844e68973241230b45fd8c29106220d41748413049e2e6c4bb829b158e248451b89b9118a064c31b83931c462a741c190b492ef2b7c4418acc9207447c2bc80ed23d232d42698f3d08063ad4627446da4122fec418883505d242243ac80a71206294450a8b2708da2c32481d0890eb220c43bf8f770be230cc41a82e90826197c63086b918ca083448189bd072629da481d089055617349048bfb173611b46fa88188ef702a42eec5e51c0a3b847e843cf80760f3c593865f0ff227144e58c33131a293c2ee8831106a1dfc2098d9b0ca626f22eec4db041a053c2f885c8879f177401d80a9215620c441a877f08261fe44e28bfb12060f3c3bd47d98d02136c840905d16dd1dee41a841310621dfc5fd8903063a1dec3ab84d31f56143439183c90fb2481a481d0890eb2406a2eec0a90bca256c1e7c0a71dc2354465a40ef807642ac57d80ef079e2b2456d8af314ea290450286f518ca240a1e7cadb15e629d45208a05191a25c44ed891718ca20d420985dd15de3d945a985d9114d03be8558afb15e600ec3d983cf159203bc57787f9138a2fec5cd89211c6a281453a8aef1482319441887970ff231145ac40ef81de2546199841b2176357a1e7c32d12ee42241e7875709a6254483b8e8713310f3e8448fe91db201d41e78a471a46029a481c7f911070c8c1f189c517f630dc47e8b9b1aee245c41a900d1de223640b8816706961f360fe92128ef742ec1998d5e8bbb03bc11c429b922e2d4a11cc31d073e2134201844e81df156c6a1403b815242ac2d1803b14ba2a445928b1d15f22ccc32f80ef16561ccc3c6823915ae0a6c574877b1ea611f423c89db13ba262c4cb89f10e0a20cc28d8e5d09850a6e59587c5164a1e3432f8af91522297451083b10bba26244f88ced1066146c172819d010e21ec46f829a8f8b29fc59f892085371ccc16f8b7d0e0e0fac4ca8ce71302341211ccb250f1a2ccc303839f0f8a262467688330456104c07fc32b06e503be01d8b330c0e42ac4c78ad7134a2ba419180ef2112063c84085c3026a134c26c8075029205347f089b30f3e0c4c14d91e10ad6104c394890281df2ba456b80a9163a2c9432f90ab15f22a4452e8a210c0e0aac037875906321f340538b130c1a183c11c89db1302262c682820d01fe176c07740ff93b623b44ef8b130c1e1834155832307c62c945488a5d1442181c07787031e3e38b406a81bb009e0df41a5888303ee04d413a85cb181e08fc11d808b04a203fc4d9423995d22a4452e8a21238a176411c49a58c0e42343ac8b94931f181c054898f211242042e191dd09a6412a4c7c03b2156181c4c78ae9166602a458e8b250cbe2be4155806f0eb21f3410c80a7162626944ed8981131634141068c850efe2f92642d0bd10652f960398f771ac226ca077cce71de203ba4d2cb63152229745108238931f42344bbc75921f908e6306860f1eca2d4c67380efa13e20ca01dc0a92156093c2d1803b1b7603bc5408a4d162e455c5788239163103be01d80a91b7642ac12785a301de298454a8b27165a2bec8c682398ff227144e58993131a33b45e8901105ca146c4a48493033a21fc49a88c919ea076c11940ef807602a485587f91b7603ba105cad307c62b92077c9c51866293c5fd85a301de082c11c8733190a271461987331d5e2fec67d89930f1a263c8088707076629c211cc9c517f62b9448b831d12ed082e4e28bfb1866082c8418cfb03ee08e2105c9c517f62b9448b820a92ef272c4c689c517f62a2452a8a1916422b945698b9b21662f944e28bfb1aee173419183e31736286454488fd186e189c6838ff50fb238ac0b3837d07060ef455484131f9908e61ee8f1c8417272c4c689c517f62a2452a8a1916422b945cd90b31fa225dc306860f1eca21b2077c9cb131a27145fd86070bba2a2452a8a1916422e6c85980ef2112063c5af85c3230a053c0aa89a500ea13ec265801d062608e41058ad312422f94683c607109a31be2c886508417083c2bc80eb009e082a077c9c50bba2a4c07745dd97f630cc30387330f8a3abc3c68791150a29442ee8af281df0aac4e5898d138a2fec5448a5514322c845698b9b216603bc5f2c9770c1a183c81640ef8632) (ReplayFast.packedGroup 6 0x87c7b34ef58a964854833865f20163bd435a82d919ce125443d4f7990f63de28e5c7290e4540862cf90208ebb123c254875c9c9f0c5c7274d358a7234d210ac679042a1a9a5b4c7f916d22ed28e1c451244a11528dfcb1f15b228ac5625141a2822cc28ddd1f115bd39663958e590ff134be0e18d2ea36b2cac58e8733166546ce120911aa35b42ec1e951ab9a962bd28d2c33522a5468e3c08df88153168482b80eb074e02a42d083a7166e029c406519b823a029a8cac773014d3b6e3d38edaa28b4514237914aa05b1b6c816518f812a023c19d8fe89983330400e5189857e0a8a8c2c5310a6a1b327f4cfe907b50bce17982f70d9d46061018ab48eb30a5c3ac871ea2f72bdc3c18af4a2b31274239404ba29602345bc86ce8093012402586d0a2ab14bc2958d20a29f20fc033514b8da22a2c36651458a5e14ac36651438d9e14cc368512ba1c62aba88fc6670e0d44667108774a2130b3c113510595c22b8c57380c915d543f633a82971b321c92877c04f04fd435686a86a50a0201d2871caa7155603245524d579aae35f26aac065066636ac33b8d552231435635482cf0d49257e04a809712bd433665c91fea19701c4037877c9aaf355c5e850bd94322954544886ca16b28445268a8110d937fe1d588491bfd42ae07e839d205e3c5a84fc313047e09f2032c67900c915162a283d8a11b1ccc5695077820611827afc3391ebd41ae3ba86a49a2b172c68a85c48ebb1d742c7505d8c42188c00e8f3c952f0ccc2128a96a0ab0e6c732504b859a08a2822c58504a2170a647c0fd191d40be0468376877f0efc40c502d90922ec22f4d0d50bd140ae1798276a03701bc10f8b84a0071aac05386a69fd334641514fe186660dca721c4750965235e72188d721713f660dd86329b2f2b445678d9715b1257e26d895e9fa320d441884130efe366a7e6ccb522e53d7633a8f5c9ae335c46a34fad873244227b6c741040a2e2a438c79310e134ee69d82269e7b188c8ca4f018c4e00aa2f4c5e91cd13a0e2028e829dbb3a7c7b64cbd866e3c021fdc3fb1e79272642289c9197a2f72453cedd114d34ae76e8d2a9d7f3b7475f4a6f9d5e29ba6f9ceaf1be534ee4df8d3a84e710741394e0f865a383a411c18721c517a641185e89b2b191c6ca4f9180e64112741c06f1d0530ae1968c2a80a30cf402842318cd608c228ac6470a290c3e039830e9e5b024c7964db38ade36ca73bc33922f51e3e333878e9ce321347384a638646298a462c59f11890f3e18b83ce910f19ac443476d8eda39da7c5c32323ed3dde2c891f89edb0b448664d218cfe34827aac39322551de628587789d6319e47584f3d865640aa507c43b141d38461258e109b4b1a0c6d24b538cf22d4a511c4e714453c0e1c591889db302647814eb589ce40ba44ac67311293a8e4228f8a9b9f11ac6e74e9f85a23db23c3c75b1f4508c63c382310d6d26e63a989b89d1b02cc9094e8b8a021dda72ecfad0fd138161a3853711d137d610e8f1c9bd7085c7c84d778a0e1a924dbc86b136d35a636080ad0e4935868a28b149abf2b3c3958ad29a87077c5714d398a962bca699c45108ae108418f4d23a41612d2683c785166133c63c28b1a997f025c9004cab8cf23a32650cb7d007532162f2859d0ae131862f6908904324592627c52309f6157a61fd1a1145d2f9691b8ae696fb164c5be8588972b0e8c747832b03d21fd47dd868123412df62c2825116b12dbe16382cd08a5235e3b788d696b3170c7ec85ca96a71dc410a86aa94e708748e0417b82f601d2527c4f31955291e567865f15a128ee1608b4a946f086c7b347a9873e1ea24f8c6671d3d26f618b844c8bbb466c2ee49b98cea3a2a4d9c3230aa517762e291830af10fe61fc85dc934b0e0451d45bd8b7a41aa4ccc1cd0cad07ce34084db03e5263e8f4857892ef0f7c1598d1292eb15d42b890232245240e56383831539235e2f98824918b03a468e48838ec220aa3ecc52f0f5d02a681d9088807700ec05486e88fa705fc0c0835e8ef702d406b4653891e315a2eec29304261f4a2a8c33907b1151617a83d48a6f0c8c4a14515862a1e7c6ca43eda176107422943cf873e086413a42df91b224d416f8cf48077328401d43b5872608362368a77241d042e56f83231599041e05280a10c7103be34884f50e9d00ee01d80ef22aa03bc01d80a9229e00ec077914d015200ec077810b1b7608345428a51142a2bcc5908ae30e661fe44e28c3317f634140838cfb1ea60f9c1f6420d815242ac01d80ef021636ec63287f9138a272c6198bfb1736263463081070d7220c441a831d0efe1e341da8a8911060a6c7788ad3161e0f9c42688170dd635a2085c0ef007642ac054914f015217748a683b11b76168c0858a8514a228545798b21161a1ccc69287f9138a30a46198bfb1326370c6828a83020e33ec41883ed08f228dc3c9879103fa235c499828909861c2a085c0a90bba45346dd8831106a31943bf878d0f2e104c5448a5514322bd458787f9138a272c4e68c2917f626344b98107146e21ec0c681930c6e0ccc1c98a770a7232fc236822b047e012462b808b1eaa2dbc29b41078e92349415c881681df03bc0838ae90ef642ac01d8b3301522c740858b1315f22c9432f8c6515222974510883508260e4c53b83cf12de262465b829b13b6)) (q (ReplayFast.packedGroup 6 0x2a640e791292562006c2ac841108a2104c41a86072219104654c81cf22524ac400d855902523a7c208841308562e848b9441183122a640e7841108a94ac654c8129039e108c958845108aa0624208c2c908224ad61998f168253073c89492b7256a006c21180f908a211541648e81025206148688410a56b073c95a52b7839e44a4958801b256b15642cc865a9d2f102474b52b3905a10ac14c52b1839e108c6fe85fd0ed62092894c31522514abe0e788430742101c5f384571d060c6c6188cc9255934262fc8d08a55b101c63fc84510590e9e63f83a7065610ea955c48700e90cc61978331011d4aa6073838f06bd0386070808ea54f182c91550e1a49a0d7219dc33b011d37c612186dd1be21f6c8708a8ea20f0e6488352a58cea3d7c02c8f370676122404740d9822a045c05880d8a3af1f7c3f085591b9e475c391479f8f3a1e7c00d52a390aa11ec5a852a18e3e14bc392529f88360f4a94ec393182d418e2129062a5372bdc57d8af101922bca94cd06715d917a685d883f0bd14a5e1ea8c3502fa01d294ac0e3011d4a4e85d83d4a5230fdc1e94f798c1e3de25afd08116be023a7c1c67319621a9c2848f82a51f1f4c0e850c5938a272c5fd8b9b131a205c40c90b30e9243122a8c29f0aa14a363cb841510654a2e2e890151c25266642689989e1b19a478642478036091c86187a705fd4a2633e849f0b0a1874911c58b24461612872cfc521c94a1e29684e0a50b1a9c352821f091601d2941c0ed0bf615d2940c783155149fe2828776a2970b3c1115117a30a452a280c67b0a023c1488b527d8c162bba93dcb0b0c162bfa93cceaf142149de20f83d2a4eb1e943d3801aa4e7039c7814dc5a2061b4c6e2808c8f5b1b3c8a187ac9b8b06c46e252718f062cba89ecaff1606271c58241778656024c284850b02ee454c89e51fb8dba0c7413b513d8656024c2848501011e19f4239849d012343e4876408f811e0242049c39f1d76100c8fd40918126024400d51178e1e1b3281bc5090af13e4627d871c9f131e6c03887570fc613ec6fb414982921722796c7570ab61f7a791d0bb083e114a771c2430dba169a407c3ad0b36203a3d1c7a30f42006a75fc89d0b1d383e2c885849bfb21145ee84508b4f19ec2d34df78cf6363a18fc2bf063d32068f4913d0b9130ae1c78f1698332f5c75f406983fa0034034834502de3b8a59cd11b0092090c59c8b79035a0ddc24f91168dfb17443f58bfb129a205437e85b0931f42244c74bd790620ba441a4ba38db61b7c25e49f7875230624b2c54b0ba2201a4a9c6750eb62094352850719011eae41485ff1c7d0ff61d18bd6858b14242b8408b907e022a061c5710aea14243d5408b87fa20a404585ef0589022e1fe88271052142c045832d0042254c71f80751856030c7c8495380de061c4a942c587fa209c414832d13ee0b14685408b865a0ff441388291746302c3b8817d1bee085c707401f8e7a384a00ec7391029006e0458dbf241e3c8c00f801d003625946fe8413016e3cb47c4446186920d140b782bd206d022e230808b16ed49be63287950a361aea5bbc41b16ed49b65f881dea4d7118c262520f803e007400d920f082637f2934c915142e18ca933c39304f936fe00e801f003636fa5f1c6e717c5072e07481cb025549963948bb4a4c701bc14b8ff09cb7210c72d4dfd803e007400d88350c0e37f2930c5710b7611ca92fc57724bb141c6e4503d8b3e3f0207bc32b2079011e07d80f71982011a911c583035e452a758c7ef07060d1a024cb39093e090c36c86732286446c65e8049066a37bc75890769c3712242bc8e9f0d5532ae7398cab1b3a386c24492231f81496e6db8c849a832d346a0525980de181292bc60b161140be57f8b090e662c0a5cfc6db173d379e1ce8f1f1c4603f46ae83350a62379c817525595ce2b8462d8ae2a32320fc8c852538b9a15f28fdd1fb00e9494668b8aa8a49f2b7c56d8d4715cd24ae2c9892aa323164c8c8492b92562e22885cc6d097542962bb910b0182008c5c491870b152cd639f90a488772cd421d8f16a49b087c03a524b892612545a24fd98ba63f62924c67318a62ce42118b78a48f197c692524584820c4413e427b841e08ec13d52438aca253a920c383064e03441a4523f9866420c0fe8a7f17f6198467f8cfb149e0cfc1f5894f10e62f3c7fa523b83ee35a432e8690a46f0cb41af8f9901da48b61678074a36f1fcc8db52298b2615f47709238a44b2b747a98aca94c72ba45318ad6a44719d46cc86ab043e085c7cf84ff00e94886305859115bd28ee2f785f915ba182c56f4573947615ca90dc03b1b6e15f2908c6730fe90b2e16582d108a5481e0a1921298371b6460d520591be0a22901c7390e7621ca68fc2491a3e20141b94d1582aa3452900c7690fc547fe33986d50d9947e60a181d707813bfe3308efea3ef19fc51751f38a721f8a8f8c2c10545446e121911aa3df1cc418287ba9dcf19cc77348bf970a086c03a4207917e081a0c0c44f08aa42ec20182d1030210428f6cb0f16162b346c68ab8a3cf0c6c3f051e5822a2992092c453024a113a293ca6d1fd629a2189c3130a4d47865df8b1ea3bb2c7c62c8b269ee72cb459889f1164d2e1e10b8f7287970f2c5c38eb4a3b72cb43308b1ea3b32b4c56a8e2515b1475e17580aca39b) (ReplayFast.packedGroup 6 0xb361668ac7171a32cc41d883f1d222b9c6048ae515b62acc7888ae10e56363461989ad113233ac56f4f11971a32cc41f8f1099672e346598ec98dae4b8a659cb8d196640b45734cb3971a379c9758a9d059a2b1c559837f0f66226456d804d15ce2b7c2a58cb3171a1abc5388a3d15d6311c620880713b6277c5fd878b113e25cc898924f106f20bc41b42cd971a37845c6905d0b260e44644832b06be0b345ea8ec90446009492e848ca0bb164c5c685771bc30cac8d287f50cfa023a659c89915be3784573883b15d6174456e8b8d173e1b6c2e685931b9215f42cd8cb320ba092c2d38db2a5d31fd40f980e49bc34bbc575883f15be056c2e68de115ca1e0c97452ef95be174456e85cd171a0e5c2c98dc90afa3b248f4cee123d14bb60f18220a5d7166c5c652e7839a2f6a5c6cb8d15c622641cb88b715be2b9c97185930f0a4b9a971c39717ed2e463708b9098d3164c6345255820224aa07bc0f714e637ac8f5c677011d2e365c68be58b26465a5cacf630b2647ac0808b890c42128a5c6cae315c2197c5f28aeb25c62b7404585ef2322164c2be8b95247211d48cf84db0d2247ac4be848f171a4952971d2e311322b7a971d2e315c54b9e97392e99b262b72973c0c11942486c8de86750b764b966b49002a5c7313457352e1839e0e5422a52df8bde459a66ec72911aa337457052dd86620d8a44ec6b3258608fc44e4b95972a022a96dca3b0c0e182c2e18adc9f9f1cac7e745c79736171a620cc471029160e303858318814b667de8632837b064c0de52d78c1e064c31948658c1e219296ac6d92492424a951cfa70d1e1a340fe92a2a5a719f433f91a0a5a33f142b852cfa1ca085406f52cd835e43d2965ce45028a0332964c72d0f062592963c55f0a4a18742c252c5891e181c2c252878b22127c7e083670b0a17dc94352c38b323c6a954cb150a962cc28f5c0e523d5463e3fb80b69a3f0cd468f4c3f866230fa5d6cbad0075323e19a8c8ea0c705448c741f5865e07d270ec32b255137de3cd8df68bd317a48a74c2b8666418a19bc32b1855056e70e808a81cb0cd40ad408f81ca023a0a5c14b011d05160a2808e82a3054404741018202023a06dc0db011d037e06f808e81bb0374047415782ae023a062c0c5011d056e19b808e815f02bc04740238046056a010c02102b53ffe56290df15f505fe108907281c717ec6e3817f1ffd030e3ad8b270ebe36643a992c30bf616446e392831f82030c0718185011e15448b091a708260e4c23652c38ea61d6c8de8b31164e1ca46838b1516662bec960ce291a214afe2cb9054a467164c82a51d1959612f456e51bd9b320e5c2c98e750d3a20328d4c0271555445e5828b0115fa39ec57650c995963ec46c98acc83eb085c0fa4e739ce63a1c04750ab8c162c0282ccab90c162ada7b4caa30c162a82431c45710c6114246ac8d50ebe263e33a898f1e7b3da47b1808e9d271fe462589c50c1a2fec7f98f78966f336c553414d829a023a070cdeb01c20d7a4c7c4db0912263a46acd99029e1d7c84485c909b60cee02c833986720cea3bcc40711aa209c0c382cf0ec21de20f7c7f306ee07bc7dd486385de436a31ec0e90be215d2013c5a110c6009c59b8ad4804f218c2d08ed30c7a03f41ce880d182e009c57386e50055371607591bc90c7166c07e892a8c7b18f478d443b9dc210ea27fcd93160910ee4318e1f0e3909b630284ff0a161c748d48e96804f166c1368335066e009c199833511321bb42d080fd1e362cec31686071e7a3a4c23784c7245509b6769859b0dda0eb407e843b04da0dda631c13d10d920a641486031c7d020e04080830f312de663183448b370e742cd8f1b1676128453b81b116f21fcc8554a7794ee41625bcc59b1676128478d81b121562de419a83371b89012e0259143230a4322881d0f708461b4488b90c986e2439a82cd1030b0637ba6aac1b1009503064068db70aee030465086070dc248aa060c41b182e03046aa4bad8dda1a866f3808b0ee63cec053808b190a35848bc8bad0afa173440a89db13ba262c4d8917923a64a6c3508d1116463dce6c18dc117a12eb60458d6122f22eb279dc59321912eb658f808b2466022c5988b27231a2cb42d1860704de12ec2478c5b175a26244c58993135e3dcc3dc854b07953706303848f097525d63f98dc112e9379e2c98de6844f442411380731cb90ebe2d083af20b13a1622b844f034627fa6f3c39b20b125d633e867f011d124624f8e84811717bc2be808b0bde36cc6e4408b811625d42f785a10ae2124406f8de723a2023a4bac5930bde25d23b8d0b71a161dc479d52bd95a212f457152bb96162c3c3958b109e4f12f456f4e978b0a162c0d78e930c4a14b438e4cbd997a023a41bc9290a9620dc793483b90763ca2326c64d1d2d4ae600d80f908463b3a8a2c67d22890336066808ea56f0bec17687e09277145c14488df1276021c3098a2290af215c4d752b5839e213422b52b183424a3a094c1291562077c559841b06fa0e0c95a8a98a52f1f8c22287dea21b2afc3998aba988b122435544118a163a7c94b42c98ff23114639412995620e0c54c837d0252213420884bd256a2aca094ca99039e2ac4094841108aa114416490d7082212f47f08ab28823106c25e8ab282532a640e7812908223a5e74b8cc88823)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5c440400f9cf21ca4408858f0b1619044b3800f082622f43108bf3205d003e3948e7917d6163c2c5864112ce181c4088bf10e2633dc785902f001e006c83687f3236e0ccc36680ab0db646d478087ff22b62b9437e89c4a0db06345f887131882204487f8dd722020dd488680ab094a08ac1cb91b50ffe437c4e589cd185220c4101892d12e6370c81f8b1917ae41b2007c7291cf22fac2c7858b0c82259c4088cf71e1640bc2e88bf10e26181c620850f001e43fc1ba837b221a02ac1cb8395045646d425287ff009a437c4e68c29040630b44b98dc316322f5c898906d923e18ca007c7f3236e03941998ea708ea3c040078ae099ef092c84d90268c83187c30e864123be006a5f5ce790f46040c5f589670c3e163c24f80e51cf21e8c081877f19ed2fae4088e790f46040c3bf906d1b2640bc5f58cf790661b2c67b506d8206039424f8beb1b2640ba7f2c04f224d3e9e399874714aa2a2450c829b15c93e06408902f1b2616444b34f0b8c46188400d47b18fc239543d84eeb962e1ccc5904ecb8df216c275bc1df0599368e18d8fc499bb21343d18f0b19b91b2624f90f701ca1b241bd4cdd8f46006c18a87e0988f127c250810319820402023c49f0942011a141c28319e9259e6238b0a910318cc58c8749217918ce39d8733216902ae3198881066e45e44b3863311020cac6eb87a306fa1ca487c8cdd1b0e100c21580aa99bb18cc440837d065610bc6c349679102259c195863306fa45e439483370d6626ac0f18da30d660cdc4d581e3116a0cac66e842b06b933763778e54988f1ccc58749cf8e661d2454485c71641259e319896722f12206440863322f244344e7871298832bd43998af0910318cc8bc8ac511022b644e7c381236a259e4248ed2917b1084211801a8d3f0cac34f48b5a1f20cda440c63311020cdc87b8d5c910318cc5968b2720da0cda319c633221a12941c28879a36a2f948bc4713a11a2b3a319cac5155e0e148da837f15b245e42f0c849188512965548733154906f6426840308a2113c0e6831b00e904e609c81a7004104e606381a70045034e2c884a10b09003e0de82cd15d21fe44e28c33117a2b9c67c8ae51d6e1a144e68973138625344e78a0114e228f42f08c4b106a2f5c4188ae30efe1e2433d800f01a61fac3f7868d0e26311c3da887f15d6064c31b876315bd034e6198ae719f22b944a68a0114e228f42528ec70972034c34686631d95034e394871c801f2f5c41a83270aca003c059813900b618ca007c565064e003c2dc84c5127a24cc43086330332034c44045e195ce33e45728685067a181c30886130c16488456f85e10d1a1ca46238aeb14763f9441581851e3e3d8c85881010b1117865008a71147a1fac3f6865f15c61614250858901e2178443d8b431f4e18cc09c80d310f118ce6738b35040a1a4a2f0c2d502063e020dec8bd15ce3adc34282cd15d21fe44e189c517f630cc5008a71147a06f4575873d05ce31043468693102e1fac3f686650cc60fac1a1834110e6339c7fa88591fba016c307862910f61e2c66b405b906a2f5c43d819500b506f645e82cd15d22b743fc89c518662b9c67c8ae50bde1d8c56f81bd1056459c205840909a64b6c7d580bf1896425c8978ae2837b0b3457487f9138a30cc45e8ae719f22b943b18adf10222b7475b89cd12e60cf45008a71147a1ca43b08cdd0d26057c3f686650cc60814439887700c2217c42c890712ce22d41f785e10c660e0c48181bd25b118ce2f78685139a25cc4e28c37059a2ba42a988eb037a18cc77092da917b0b3457487f9138a30cc45e8ae51cfa1ccc97847138ff2270c389894303fa2f3a45ecbff15d60b3457487f9138a2fec4908eb70d0a270c4e5898d067a28045388a3d1dd60fac43988c9117a2b8c32f90b30e2607dc8cf820303fa0cfc18e8943179e08cc56e839318ae00ec247827f1aba013a45eca0117fe2bac1668ae90ff227145fd89211d6e29c477583eb10ee239c43988c90f661a144e588d118660cf43578ee31566467c1c086910cca353c45e4eeb859a2ba43fc89c5186e30cc8f98ee30d0a0cf41668ae91566467c1c08eeaa3e70b3457487f9138a2fec5ff8aeb102e1ca440c89211d6e1a144e5898d067a28045388a3d15c6197c389919f040607f482f91f3106620d43bf92f50b8e184c3078ff4a3e70b3457487f913962634571865f20be0c7485989c517f6205c394881912421bd44e68973129a28045388a3d25e606340c9819d032a1e7c97a887319ce2324499823318ae47cc5e7926b0b7147ce1668a0114e22b747fa803b23e618da97ac2cd1c6a175c56f8add109a00ec7ef52f38cbe417c8598884a0bf31943ca905ea5df246c8624eb7859a2ba43fc89c518663adc57392ef0d1a1d1c978cbff15d54bbe75b8ae70d0a0b3457487f9139a25cc4e28c3717f630cc19e87ed0cbe19845718ae51dc62acc8cf838120923d441a28aeb0e5213dc27883dd1a1220ac56f8a3b0c613ade1668ae90ff2272c49689b1138a30cc5388a3d0e7e2ed47a8868d15c62acc32e8eb70efe20c441987bb210e067460a88849d6f090c369848f1d6e2b6a975ca8f06e549763039080837f064c0df51a58db200ea82ec59916752f063ca8bc09e231b7418e8fdf0fc621346e64cb3839e21344fb4c09882601225c6c67b1e79) (q (ReplayFast.packedGroup 6 0x42921b2c365043e226c2bb835f09120cc21b2c361139e0d925a9c0d7001a3a324e7c7f31c360cc2206cd0b081a273a543cc2f17de437a525c67923d5273e3018d0b1816087c4e783630fe6311419849cf9a16087c3018c0b0ade1aac5a991ea8c131744879453b8c12173c29d863092cf42c482d91f492bb2cc48278b2c913b323c44e49498bae21ca440c0751f8a194428185708a57008c19c451f95aa0ec4295851f15aa14ac567873d102e0f9c65c891715ae077c5588e81159222043fd8d3f226d2206313873d14da28e44fe89c51396374c61989b1125a2b2c7fa8f7709e6151c24786930f860964258452b93b630a429587f915ae1c4e2cb81de8a57276c6148ab10a562b5c3fd81df226e18e67408d3e8a573f5c0ef451f859a32e42e68899159a17449148aca894b181c25d43cf98662fec346881508ea494a1b5d0230aed0ca62ed8ce085bf187c54342398b260e741c890a48417029c64240ab902202ac8da8593102202ac8da91971cf1003e40880ab236a003c44c8966801f204405591b51cf2212400787290c1640bc7698bb10b26029c0e5ccad214902ae11c820b0a3e02ac2528eeb0396259c3fc89cb131a27145fd800f0a56455c859860f110238d47b2871320d2311a105c239001e36ec77581cb12ce31043fc89cb131a1ae44e28bfb0a561ad424a820b2166183c419873311022a247b2888484733bac62087f9139626340078dbb178202ac25281cb12ce31043fc89c517f6082c41a84131f4e0ccc79840ab801e36ec77581cb12ce31043fc89cb131a1ae44e68973138a2fec61487f7190639e439482390e660b7c05588311b8620d43bf89cf08263e9c0c98865066618dc750853900764a5c3ef87e307a60c6c18a844b14960a8a055ceeb1022072c4b38c410ff2272c4c68239216627344b9873305be2a240078dbb0d7230b44e28bfb0fee320c73c87290c16183c81789cf0076176c0dd8f65103218e40b7853906521dfc3f1831d221a02ac65343298d72221441942df9dd6003c6dd8bc08473072c4b38c4104172c6439d8a810ff2272c4c689c513262fec775800f1b76320c2958bc122ae33b45e88d832022364c172849312ba25247b282de839739e462081cb063a082c3038c41106a104c418877f039639e4426872922e619141b5420b8416072c62041d58e76360c808895d17a1072e007881101561fec4e5898d1b763bac82f86b9125a23444e2910d0396129473c884d0c4e1fdc641852b0e520134377823906020c6c18a8eb904c6075411783cf0fbe1dfc41888330d6a06744408053249625b4442832924850f3e15d85390ab615647b0807500361a2c0af818d216908e60e584a50ff6272c4c6800f1b763bac82f89cd185a39e4426852b0e521fa43f087b10ab61dfc16a82fd106220cc0ce888117d61c4c1c581bc841733dc0e381cd0472104c73c831d1022072c42687f71dd6003c6dd8c830e52013c3fc89cb131a1ae4419883520221dfc8ab8a891fbe45cc01d855b0ab240bc03a801b011a184c20e83cf04164bba11cce79063a20440e584a5109a1fdc775800f1b7614ac394823906fa0e0c227871307ba100c1f8855b188e45cc3f4877f007640bc62087f9138a272c5fd898d10322f0494688330bae105c440423999ee07340e38e79063a072c42686271dd6003c6dd8c830a563e042ad855900ea08e4027801b05561c4c40082d5138a272c5fd898d0d72417c8368a89163239bc4e5898d001e36ec4088eeb20be1ae43fb8c831cf2426c01d902f218a425c501509b863a1ca495b9266a12f3bac64190c5082e311c846c393152d41b63998d8320222f44540819d12ba25b4719c5d71c653bae0078eea9f0339e418e884d0fee003c39491730fd21fec3bf803b138a2fec7c086510b9a48ba737c3dd22dd33de73c831d109a0dac2098e79063a1ca4419877f22e632a62ac88bc839739e442681cf0b3e072c65490211d560c6c2e6855919ee22f44fb4cf7801e1fdc73c8729102202ac3778ce10fc21ec41ee82fd08a5072e3948e79001e21340e786070b3e1fdc67b88310efe072c32d8dd51f89072e2cf884d0ab615643778e810fc20c6c18a8075003606bc0e54cf79cf221340e78607183a27da654cfc520411f460e3884d0fa2156c7914c4795ca1ccc5704beb87d60354670816d19511b260b681168a571d1c39c8b18833714c429585c2801f003c24f80e519ee066c081837b048644343638375091e2fac620839701ca040c1bd822b06ea0df473c8729102246d43ff89cb11a224b43648dd709491b2602682631cde12d20cdc19b19ee003c24f80e50942123c6208e791022384400d837b06e60b540788c4701fa0df436d86dd094a46d4886804d0ffe30bc4e589cd125a30b425a81151ff213c461e906c833733dc007849f01ca12842478c411cf220443648e1100360dec1b982d501e2311c07e837d0db61b7425291b5221a01343ff8c2f139627344968c2d096a309c41a811509e2066c836c16911011b2600781030d9133de87b800e8dfb348408083710cfa1b4a320c61d0c3e006a007cbeb1a42310473c8811001e03c408180fd0202129433e849101361b4c81386db221a02ac115836d06e2006c8da804d0a1e1ffc4e589cd11a230b41318113022a0c040da816908aa113442683dd12ce33840dc84f70c56) (ReplayFast.packedGroup 6 0x253c1048d55017a075c90b4eb197f60f8c40c8f5309ee0b9c712854111fa30dc1918d1306960e0c0168171171f217c43b889311be2d4a5afcbfb07c620642eb8f5309ee150447e832316be2e3a6d9cbaf1b7135561f18323077a3e2c1708bae971f1edc4a749ed8b9a371a337c54117f60f8c7a988190bae19bc901474b97f63d4c39d83e319f620642e684f70c4e150461b832317522e3c1a38e2b0aa63fd4067920308ea3c642ba88c10b3e19bc004803d14621d2c104466f89ee150447e83e3064619bc5af894e8cdf19bc39d89ec968b29745108b4498c71b8c7ef49bb93762c92603c4af144229742a088fd1b7231d4142813b18c52e46371831d072609fa4f6c8fd1e321bfc4f64b5f8b562f3c0eb8f8a93db04fc1e047b7857643c40ec46e1a30a3552257c899095d15762ce8b90895f30dc1f1855d095e21245af8b0b0dc2344c3db8c0715711ede1bf8f468dc307dc10187b7157112be2ae84af03ee1edc01544af8aba12bc1f18c371a261b841be8bf6895f2fec1f188190b9a3d4c27b87291c6a2f0c2ae87b30a8230dc19180ab0dea12bc57f8a1110921d3415d834b019e15e40538bb0895f2fec7a980ab0dea0f8c40c84f71c6a2f0c2ae8541124212bc504887710be212446f889313da07dc10187b7156d27b647e8c3707c60c8c689834b16a60dfc6038ab6895f2fec7a980ab07c620642e68c37064627b4257834a93db2fec7a9872907c620642e681f312421bd427b8e351786150447e8323005e07f443b885f11be22ac9098f63015e050c0408417051636e22aecbfb07c627b434291fd22fa2c445e1855d160927b64f68b5f161527b64f68b5fa46600aa514c6751e7927b65fd83e310322f0c2e68f530e522bfc8be81f316bd1ede01486e707560c742d090ee8a8315045488bfb0f6e2a341f1889914fa2f0c7a988191c4a29e4394873d0b9a2a2454088c58cea4ba23dbc8491132301c0154541986e0f8c19187b7019e0d1c1c18a6500ae014c03c807b00aa01dc2a090b5069607f40fb837d134a29a43fb8a2913da23f45fd8f53103233ec39480ab0e7a1a1c2e68a8d129e0c744628a790b562f3c68ec8db242523160f98e6f01be08ec13b47b797f60f8c40c85cd1a3915063fb8c3717f60f8c19183b10a8229e47a988190e5217343db802b234a231468ec57908ea3f5c2ba83830b2a2992462c0cf069607dc80186ad0cea36ca3dbcbfb07c6150440c85cd1ea61ca453c87f70f6e0e041c18a6914ca46942cf903d118a4b3c68e47b797f60f8c40c85cd186e3e9a2a0cbfb07c62f0c53e8541186e2fec1f183231d62033c3db8dc69d6316441a38eb1070229944e78a689f931ca47a945418646253c32e8fe70ba229f47e48541205f11d47ebc7fb139624b43804fc987020e0c5348beb14c93e9e1919115068d166e2cd8a6483b31a1c0ec474b86fe0f8c4758cef1f9234dc02189cb125a1d2a7c7c45f1f1d3e0627a84f3103514460268f610a2213c4277881a9eef175c6704a2d8d261a3c23e8a2d1eb6337c15a8ce69dfb0f7467049ab86561acc4d58f169dd73a1c04743ed87da006a750c01700353a362b7856906c939e636a803a9cdf1b7401d4e6586621fd270dc3e12425378619591629b631fe45e2cbc50f8535ee0768c0a96cb090c13b41898fe60c845b24149831206140a484db019935c691a909d06e933de2cc82de99bf05ac0b78116999f037c2bb4cb9804a1a0c5ca4cad8bde20aa0eac73903a9321607287f483370e4c31683751e1622f40cd858e9907358493d8c810c16495c0648b0099032c143058b10988f0ce43fa41cb8b26337c0e54c41838e3c8a60cc84b03bd2e5638f87250a5e13725c6c3d316c3109c212801a874b0e947324a0f889e115c0d18a0f03a12d26047835e92a31fcc33f867d12a1082e10592e293bf0c143a28d0e92a3023c8fb420b841620de2c98f7e8ee72c143c18b028e3717346bd420ba3a61b5c38d8f7d0416304436f878315821dcc409895115a91dce10591d30dae1c6c6088773014e45e44c189dd24a62052105d1d30dae1c6c3b9883704162c3a41bc71b23a61b5c7be8b2d0dbe2bd43b980a722f21abc9298b290f162afc5448a55102a277c5fd897316924a046a38865106d2d265948abf01522b4c1018b49243e21b632e8daa8e37474c36b91790e362cb45948b0315ea21b444c8b0e90db174440a860b1ae11c6e60891d30dae1b7c7be86610f061e4c3c891a915ee2b045828899151a287452c8f7d22f23e942e88e130c162d8438d89df130208044b98d0510ca3f644364b8994962d6634b857692a31a840f491d28e3745e45948b31199e420a0f4cde103d115762ae871b0bda25422aecc19211215745c68b948abb136c2ae877f1062181c5ac8b889833009c5af8e8709b636c4640913496bf15f45c68f6324a91c6e1998e871b563d8c5af81571856172473f801b22fe1c6a5f7c6d71df92d864b889db1032205415e88650c16351c52c8a1d183114b65b085450b8a1724296801a96c305545b04a778f0627ba3d7c027165e0e546ae80fd1e3e123c29888bd0d3e3c5c8898eef14ee2b5419a822b164631b412887af15821bc41c08f371bb22c6a3d7cd5d1e3e14c445e83951e2e0cd453b80fd21a218b43d784c722a12fae2cf89cf81fa0b7c78f862d0c3a006a44dc5930dae))) (q (q (ReplayFast.packedGroup 6 0x2c7461b837f068e033c4758e2d0b5614444f6881a8a231ca439c85108b57080c58e8a5d005e07dc7e385ab1d662c1a2d5cf0d1e322c947a68b2a8a4312bc23b807f0e322b0c42683930d6114467d18b2a88ef01fc38c8627186e2fec1f1881903f211dc71582d688ef213419e837d0d6204a216bc3230a82035c0178bfb07c620647a984f70f6e253c15d887711be189c47e8ff503fe16ac004874b242507e606b8bfb1ea60aec1f1881909ee00bc0ec854111fa30dc4d2918f070231d4715874d0dfe19aa03fc62701ae00bc0ec8541186e2fec1f1832303f23d4c40c84f7057601fc4d2918f070238ac3fd874d185211da03fc4af00fe28c454c81ff1cde2a820ffc0d717f63d4c15d83e3103213dc017854116be252203fc0d717f63d4c15d83e3103213dc0178541186e0c8c1c18e2d0d723fd4439807f16bd07e606b802f095e150447e8bfb18660f8c1918a5d155a0f4458381f915861b8c36e8b1d15f22c9410281fd1e1a197c4a78d05179e04fc46d88732426175c68141f9895e035c1e88b070a8230dc5fd83e30646080c1bf8b1d1c5a23ac36a876915f22c947c085d5009a206c27884eb03f2125430887950a42249c25841f9895e035c1e88c3706460f8c1018b1d17f62c1c2a0837f1c5a23ac3b485d510361ce40ff802f14ba07e436a8b251e1a216446d88fd242604f4428894510aa2be40268f810c4e07648068a67168a36e416b826311a624bc28843d19cf239bc1e88b1c8ed3297401782031f8e2c7436a8f0d16491c6642685590e32189c42d84af14ba143c04b80d7005e07642a08bfb07c63d4c40c872909ee0aec3b48b070bae3bc46038b2b0e9a1e7c10187e5063a2b0a42dc50f01ae00bc0ec84af0a822fec1f18f53103213dc15d87690d7228c4550866f0bae1d34439820316bd1ae606b8bfb1ea60aec1f1881909ee00bc2578541186e0c8c1c18e2d0ff63fd44e59009131a105c05b8ef1082a1edc35c8a350dba282a3b4c7291cf200ec72980aa8e33156442680d703ee2fec7a987290fbe1e7429a80ab0ab2213438c8e550d5a0c6c2458fc5133201d2390c31d072643ba38cc7690eea3f144cc42b1839e0ac495a46ff8b563fd2358c31d117a11540e3801b0ad7013c84f42b18ab239543f38e571d3e1c8206bcc3706460f8c1a5802d1a2607642a088fd17f63d4c40c84f702e215ac34287190562217c3a688930d620e0c4a786ff078202cc06b46b1864612bc38c854103b22fec1f188191ea613dc61b834b005a15ac342817105621d344dd86af0d62344c1be885b155a0dfc561809d1fc9216e0828bfb07c620647a984f7186e0c8c1a5802d02e215041588b5111ee07642b586850e9a1c6468983890cd72fec7a984af11fa0c8c4a780b70dfe36e2158cc3706460f8c1a588fd17f63d4c15883c1016604d480781950e761c642b5881902e21ca435880cf1a260cf433583810706253c09480d70cba223445281430b462f0c42d488f909a4b8242dc6e307621a9c35282110912039406680f51c8a2a8c554879f109a475a335cc3706460f8c1a588fd17f63d4c15883c10166403c40c81711a2612bc33580d7111e23dc05b83888cd71ac45fd8f530e5215ac257873b165619d419188fd201e105461b83e306960ac41e080b3026a065438c80cf1a260df42a0810506fe013c5618b910dc63b8c10886a5213e2c94244894f0cd619a40728b45019a143c722801a8e3315ac61b832307c60d2c5fd881902e23d4c3588d1303b212bc2a088fd076202d438c82ab0e760ac480783c1032a16ac0a188a91122035c1c18b2b131e2c1a38cc0b50d0a05c42e684f70e52033c016837d10be1d3444986f501ae04141c1837f15860c7437185790912122c072804f25aa427c13f87b10436084442680751d82053408080cc8ad730dc19183e306962fec40c81710b9a3d4c27b87290d62033c0168d13095e150447e80ab0e3202d442d80d707060dfc52e8b1d158624847718b250ad60ef477888c50b46371c76048c5980a3fd22b5c85f1156173409a85ab02862c1c0c681f31cfe15ac90781010c59216e5fd83e310323d4c27b854111fa0c8c4468893114a217c158900f0782105c2d581428e3330dc19183e306962fec40c81711ea613dc0168d13095e15044a7885b0706034452e8b1d1eb61c6242dc323129e2fec7a980ab0dea30dc1f1834b103205c427b86b1005a344c0ec84af0a8223f419e88c5163a29343a68381056204a477183c1162e02cc335866910b6224c06b48c597f60f8c40c81711ea613dc016854111fa0c8c4908b8e8d6307641f18c371a2612bc597838315560c8c1a58bfb1032173406786b083b312bc2a088fd186e2fec1f183231ea6206471282e709ee23142d185d703b2344c1a5802d019e217c43b889311be2d4c1c189ed1d81076646288fd17f60f8c3d98e2505ce20647a984f70a82175c017887711be35542d588c30646253c02881d8918b2fec1f188191ea613dc1738541186e0cf44628eb1005e3cf4127838103be38ac7a3c6271fe93cf64628eb117f63d4c39e83e310320b9c71288fd1e7923161d8833d10222fec25787b31ea61ca439e83e310321734583910f118a2c7279ecf3d02ce3e2c6aa81d720c2236a79ec02f17f63d4c39e83e3103213dc1738e250a8223f4191885f10ee1edc45588c311be) (ReplayFast.packedGroup 6 0x47c54a80350cf6028c052859b15223cdc5f78f3503ce1ca436791430efe1e9c6df87bf135a2fec257881714e20f7493b46b18d4619ac33d824f0d722d2c62386b08d7319ec38f87250f4a373a358c4bd14e119ae33d836f8f361c7a08fc035023e2a043c3895303ee20fc548836f0bbb29b42cdc38107231fec5dd8f9486df101c2069028823f00d408f8bb31521047e08f8a8d0d0a093c05180a506de0e443fd89cb136223443e185270e521486203882687230e141c08a6514da49cc2038e3e86df19ec1b783810b350dbe4228a7d023e2a34342824f014602943fd89cb139a26c446889730f86149c394840710561734083411f806a210c33d879b0eaa1c743ef84fb17ba396a01ac03507222a4201ac035023e0df41b7867b049e0e141c08a6514da101c7818e8306560d743b08dd7148614842d586c31fe10e4633d83910b37369c5364391823e05861bf859a806b047c02a805700ee01e403d805306de42d433d80a3152a00d453e816115221b6c5468a750e7a343c4d689b517f625cc00f8a79102a17343fa839114da12bc1998a7087230cc492e920882c30e141c08a6514da0cac6eb8a9514fa1fe44e689732412041c30385cd0ba229e483485dc806b2a5408f837d00aa015c03b807900f6014c1b790b5049e00d45488385070229945368e830b3e0cac6eb81cf0cf60584394873d151a213437591291d023aac00d84f90a42462a0b0c32b1bae028c052816113b6277445089b10f862a343588cb51d02148427c41618656205c1ee915c806b047c1be8034823f1ae454886db151a015402b807700f201ec029836f216a093c08f8527119e26bc1c890331529047e35c8a910db62a3402a805700ee01e403d805306de42d4051809f014a047c1158263119e26bc81981611529047e35c8a9114ea1b6c546867b013e029408f88d3119e24bc4d784b5091e19aa362c77f1201047e35c8a9114ea3e540fb811e8723028c0528160823f027c05080a5065634044cd8391172606b41b080f10b56123c25a893111460454532811f1bbe2e9a35cc36f049e028c04f87f70ff6272c468892d04c608ac37986b18cf6027c052879b0cdf407c36944818cf6127c3698585259a162a1b7c4810daa2a3436b8a910cf6028c04f836f14da0e043ff89cb13622344131822b0cd7287c480436f8dae29d436a866b0dae2a441c2836f14c919ae5468a910cf6028c04f80a50ffe272c4d888d1125a3e5425b81f708ea319c355436f89020df4195836f1bae16ac36282490496148400d836106be087c1f884030542133439145ab8cf61b4c87a83768a4319ec36282490496037400d84d70e391206363848f14ea1b5436b867b152212041c2838114ca1acc5364481951a2a44051809f014a1ffc4e589b111a224b43e18f9509621ca45194477982a0c1a1e8d18d23b90f062bc847524750b5e32f912c85770024240427786564012113c1c70c9e1e7c8b941ff873e31da0fcc31700e907ce84085c30662134c049419b8756212418e86e717c634b413f81e3044d059e26d8338828719d46d5407f9c221b3a035c5591d55002625781d9000e297403f80d7005e150447e8bfb07c63d4c40c82bb09ee01ac0a18db903ae002412782030e9a035c0178bfb1ea60f8c40c84f70576150419e866f1e8e077a004cbfb1ea60f8c40c84f701ae0aec017854110e612bc52e83230f6e2d7c004894e8287035c0178bfb1ea60f8c40c84f70576150403f800700d6217c47c8893095e041461b8323016e1edc1c483470ef6253a035c4af03b22cbc47e8c3707c62044191833d0762057c2ed81671c562c4c1de837d109a073c20991c2800f01fc47e8c3717f60f8c19188190b9a001c0b38e2b077a0df42098e22800f2fec7a983e3103213dc06b82bb005e150447e832310be21cc43b88ab1182237c035802b049e1edc4a7800703fe002400681d707760f0420b81428013035c5fd8f5305760f8c40c84f70a8200bc43b88df10e6230442f88ab11fa0c8c1048cfb242602f40a18081032a36ca003c00700fa00245248209178633ec903406b81ae00bc5fd8f5307c6206427b82bb0a8201ac03f88fd06460cf4313884d039e07e43db82d7129e04a44fb84130dfe31d2035c07f03b2296402881ff160a066c0358b10833707640288a5903fe2c141d8833d244e2fec7a983e3103213dc2e680d705761ca403f802f0a820c8c71a88730f6e253c13b868522fa07cc07280fd033509de46082bb0412003400888ac80ff035c01781d9095e150447e8c3717f60f8c191807f165e296455580511ea620640ff83831c5a23ac15d84f710be21cc23b8ff480ff2fec1f1807f07a200ac12782770a422f0c52481fe8a432fec1f188190056093c7a984f701ae0aec017854111fa30dc1918aa115fa0e0c71688eb10be21cc23bc4771156230467d852084ef01fc01580d703ee09dc0278b908a43082471791f884ef2fec257807f1ea61ca41f188190b9a02ac0f9802b1cde0c7406b81f70726039413b823b0202066a23bcbfb1ea60f8c40c84f701ae0aec01781d90a8223f461b8323070638b442f88771fea1d3445588df03fa484c717814287a32fec257807f07c6206406b81f71d820f4423b8721158514461c98b6488ef0cf412781de80ff035c257854107c60c8c03f84770a422ab45fd81f70406)) (q (ReplayFast.packedGroup 6 0x106c7f090b504560dba045c1e30d6500d60b08a6d0116015403d805700f2014c03b8035217a093c0878a9104522a3407390b50d5a2a5416181e70449039e1148a8d02c229b40878a9101161fcc0738765152a0aec6d58a7081cf08a4546810f1522039c150422982c229b40878a9101ce022c3f9805500f6015c03c805300ee00d485e80a3014a08a43fd8391139607dc4d8892d0f86332c380410f82c229b4073808b0fe6015403d805700f2014c03b8035217a028c052902d151a082c11486d7021e3e540fb8cb10d4e11d4394870124161ef22eec8491dd10586195808a81cf022c073808b04be0584548425f8702039e1958a6c8117022c54880e703ee177412f8a9501162a4407381f707220e14532863381d63c0a12fc05500ae01dc03c807b00a618cc85a808b1522039c0fb80351a4e42f2045c03500aa015c03b807900f6014c31990b501ce07dc045805500f6015c03c805300ee42f405180a51f2a23344678c33135e420c54a883b151a082c39587bc8117015403d805700f2014c03b8035217a18cc85a866101ce07dc05180a501161b6c546820b0e56215c3de408b86fa015402b807700f201ec0298633216a039c0fb8035217a20244258a7d04be23344698c3312e648248418a950116182c53c425f86fa18cc07381f7049e028c04f825f04561ac433f867d044a30fc5c946b180aa015c03b807900f6014c31990b501ce07dc01a90bd013e029436886cf091e1dfc80e80a3014a24a44508c33135e420c3e08a9510762a32319c0e703ee00d4051809f014a19cc53a863315221b5c3588a8d0416043c12f822b0da2123c69189008d6318cc8168a908c67039c0fb805500f6015c03c805300ee00d485e80a3013e18cc5468783120226bc4678f9504be39841be89868c67039c0fb83910daa039c339837d07020e145368a65043e085c6eb90cf0f46330c3b386cd252e1a941af846901b9166e5b78220821f26dc48040e780aa01ec02b807900a601dc01a90bd01ce29b40878a910b362a54356863315011ab61c08203102631447ca463380aa01ec02b807900a601dc01a90bd021e2a440738a6d0702166c54a8633151a1b54658810f1522039c5368381205d18ce05180a50e5a1ab22cdc0e714da043c548838100aa01ec02b807900a601dc01a90bd014602941618a8d045219cc3fd89cb136224b438084750d561ca43c187bc85870e0402a807b00ae01e402980771e8242d41018390845301ec03c807700ae014c02a90b51fd631446c6410f821e2a5441d8a8d006a039c536805500f6015c03c805300ee42f411489af130222846c68a810dae0b0c658410f806a039c536805500f6015c03c805300ee42f4087902d006a015403d805700f2014c03b90bd01460294546820b0f7e26bc4c08d8d24222a02087c07b00f201dc02b80530e5218cc3398c5c81cf039c5488ff701ce2a4401a810f04522e7c54642298f66082c480410f81d6299406780e71522015403d805700f2014c03b8035217a027c05089af135a227c5fd8117021e0df4078835d17e20f74203842f152a425467d90b4823f027c0508385022d039e02a805700ee01e403d805301ce42d401a86b1152a047c85e87f90b3627341ee8c2d06ba033c04f80a106fa045c1c78a6481cf1ac454a811f019e015403d805700f2014c03b8035217a027c05086730d723e0c1be87fd045227345468c2d170a045c0738a648d73028c05286d5151a1cb46d846b18b4e047c067809f01421fe44e68c2d022e299420390ae8b4f0df4203835c823f047c8038a94823f169c5328385006a1ff44e28bfb00aa01ec02b807900a601dc85e836307ba275c7128729023e02aa2d3c3a106c1166e75e87f8823f3d5c5464035806a047c6348a91013e02943fc89cb136224b480f867b12aa1b343628a8c8a030e840e78d4c895f29f43fc89cd12e6482408386070b9a174453c90811cc90b0e23a870085433d5c0fb83908453028c05283910ff607dc4e586a71362319a08fc11f152a028c03d807900ee015c02980a500aa12bc5468229216a1cf43e1811f152a29b402a805700ee01e403d8053045242d410180350cf6028c04f89af135a233c2a08feb04be29c41be822b228622f47f04229845200d433d82a10b4e2a4428086a70b360b0c6cc86cf07ea095a2d3c4af151a29b401a867b0b4d1ab65e287fa854312bc5468a6d006a19ec15085011522169e1c087fb0b4e272c11589b10d8a1b3a280c4af151a08a408f8a95006a19ec05180a50a021a9c3bf872911aa29e43df89ad17f6384c5fc8a7c8b4f028c04f83812061140611480350cf61a9c46a85010e4d0a8601a867b0b360a84367459b845200d433d8e4c854319ec01a82f3045207ac150829706a6166c3d2871115161ab40a881472555166e33d86cd0b3636640a58147093a006a2cdc6ad0e3a11a427e81571e090a860f582a10ebe1a9a257c229095e3d3454044af94da047c54a80350b4e08ac1b788cd0a8241e4538436f8406028c04f825e845329b433d824f00f601e403b805700a601540fb89e70d6242d411282292096079c0f182cf095e0dbc54644af823e2a5401a867b0146029439e859b15221b3c8a1877f0f4e1ef46df89ad095e49dc538466b8ea619aa358c24f13ce29b401a86b10d723d7454646b994da093c4f386b103ee) (ReplayFast.packedGroup 6 0x29344dc8a448b4f03f43f980e50936163c30389e30b4d16be25786af049e01ec12683810d6628e22ccc599146a01ec2d78381065628e22ccca4100ee010401e80430b3229243fc89cb125a263425a8edf0d7a315c35d853914b22954526877f0ea61b8c3ef4599895e03f42cc92c305be181c00d8c1d1f5919be1cc8c8e8b5f12bc03d837d117a3c5a2d3cd8314a912be51884af146a0e1403dc077008200f402187ff13962344496898d04c601ec35e8c570d760c0452c8a55149a1dfc3a987e51482149e29c84b4895f28c42578a390706010401e80431bb2336c52689cb125a263403d86bd14b229543718a411c863d72257c7f90082010c4e5898d00f6296413f84ae80ef01dc52e852719e601ea03cc38500f1165e1c292c31461149e03b8a5d0082010c2cb85271499165e52c85a70b2e29022d3c0290d0a01dc52e8a59108629844268a4913ca39e45208a450c1617443fc8d83138a27346148bfb12e6370c40a8819123e0af43a6459780ee2974020803d00861fe44e5892d131a12cc35e84751eba295213fc21d1e3a0e7c371821d063a09fc6f58405170a19dc89080dd009d150633b8da68a4f197c7004113819e044c51844af98ae29320cdc7f914b901ee0208043206901de0358077149a032441f8a6080ef01dc91986af008620fc53088491096306452c8a49059a1e1441886070c1629142c98585208a09442e685f12112355c87e8a5480ef01dc4258a4880f30cdc51840778d5e01dc522859318d2486c4028db72112473406040778c16312c035c84914b1015e33c8677199d0156195824321da0e348748a8f25a60d7a029c29f052e05440a384d100e900d64df91090e3d00a60358a9100ee01e402a807b00a6015c2578a0b006a29a42938a950336165c95f8029216a0324546419b8a4e2a5401a8a6900d62a441d58541151a1b9c424880f1cd6013c0cd454180d62a4403b807900aa01ec0298057095e282c01a8a690192338c5404527806a29a40359191152112be01a8a6900d6379c5484429938a2fec66c881687231d945ee8d0886df156400d42c38bee177a08fc40d0af2122c244800b25b902c63958cd681471dac5ee40a187aa027e0a5807480d700d4534839300d629b4051809f014202c454a811f0ffa29c44e68c1700da30b407891e4823f028c2a08bde800f001c5ef40f3872637c2058cbff023d029629888bc80d700d4534809f014a0e3419580b100d629f453a80f3139624b425b84751b0e03ac2bc83dd080e17341618a9481e7028c3fe40b194ca0cf4051809f00ee028402987ff139a30b408b811501b202c444b80f2820f08740b040a3823e041c536838314ca3ef40518a7d014202946a48636858702840528a7b103107ce0278cc4820f00d4534837d01460b0c1b78a95065629f43fb807b00f201dc02b80a100a6029402a81070b9a174453c8e6f01ee42d43fc89c5139a21bc4b98a890c6e181c0f941078146041c53e436f863a3c0c2038843192e115c21190fa820f352408342c38ff2272c496870108ea44720e5cbe90cad028e0518a650706072c53642b18ede4ab2150c72d2345003e426831d138a2fec4198831082631ec0de844f038e0f743cf8817001e097e3718c5e839700d4534832b0ff2272c496870108ea164464c80928147028c08fca8d0ff2272c4d8892d12021dfc01a8a69013e02943c1878515122a14121867b0cdd043633d82430da61264849846d01cf351407240a386fa01ac53687f7006a29a403d807900ee015c0298055063a213465992b50826106c45e83dd14e20ac419186e30dba39bc3fc90b5141629e44e2865f11fa3b541de85af106901ae01a889d14d100d60738a9101460e14532838114da097c1be807700f2015403d805300ae00d4505824f0d6603f419b88b5135608ac0f7841303c6169c54a87f913962634676883510662a243038785095e2a342cc806a814701dc03c805500f6014c02b803514160a843c68a890efe028c04f80e71522072c08f8a950ff6272c46882630456093c086838b14da149c15d87530cea29c4199841b1b362d5438e910106f6040414e84d7003504361618a650146027c0738a910396047c54a87fb13962344131822b139a30b41c881f701420d8c53882bb14da0cac1b9837701e20434067842886c70ccc85042c38146027c0738a910396047c54a87fb13962344131822b072a1acc0368a6d057629c2150c0a3013e039c54887fb1396234413188310c0e20cc209822b139a30b412780a11e3e299408a80f106f61624199832b0b22077c53841cb80ee01e402a807b00a6015c01a8a0b01ce2a445468785193e240208fc0e715222e6408f8a6d080e027c0738a9106563e540fb80a106ba0d8c1c780cf187229920b0c32b080e458a08fc24f067a05844e589cd11a224b461689731f2a149c0fb8843049e047c53e8f0114e2235c53c860b2411047e0738a910396299408f8229819e00520e5c7650b3203f438091331f1905860738b70821f040c49540e781ce20dc54a40e7821e22840738a8d00ee01e402a807b00a6015c01a8a0b013e02943c28a751062370425a410f81ce2a3403b807900aa01ec0298057006a282c05180a5135e281a073c84901ce1c0423a8ed30395039e03b807900aa01ec02980570bc229b44948931001221ac5388397116e)))) (q (q (ReplayFast.packedGroup 6 0x10401e89c5139600244688a3d04c63fec18088950eea106c1ca90bb03921132021c06b14ba290403d8a5900ee294402080431a6e437c4e581f7040624b45268fa90ce616ba03dca4100fa28e40708a3500f6035c51840e180d629741d08a6100ee294424c87f9147a07644e240d780d629741d08a61057608d451e407d94820cd4524807900ee29440bb8a351d0201ec518859f0a0101ee014806b14ba0cd4020803d00fa00fc4f28043070a30bc69b90df13962734468892d185a098c25a81150566151c0b4843a80f301ac52e8a4100f20cd4524859100f6219c06b407b948201e4070837d00d629741d08a61066a292403d8a3900ee29442e685f71f8a100c4ba81831b3e29320c1c21f1d1a1aaa070c06b14ba0e8453083351492164403d8a39250601dc52887fb138a272c5fd892d01ae17345a08d7d149a29543398caa81af00f40218e430ae101ee19a8a4901c2164403b8a510f6601ec52680d70efe20c430385890b0a127c36582df020201dc52886730d5a39dc3538a3d0db212f206bc07b149a0cd452480e100ee29443d981830c2e187c00d80d723664a1c25e80171479060e19a8a490b2201dc5288585093e0b7c06bc07b149a01dc5288673066a292407085910f66006c8d984bd239228f203dc06b14ba0e845308335149201dc528807b146a035c3fd8145938a002424c8a3c81af16440358a5d0706273c518407980f2296203dc2030b4d01e652080d700f22924426807714a2164403d81c70c3e195416185890b0a3f142fd80fb035a127c18d8453091a3914201905b0aed01ee52080d700f22924070807b0035038603b8a5101a71874069407b80ee294452080d700f2292466e86dd146a1e8c2c891df0a72156c03d863b0ae241d480b902680f716440358a5d149a0e845308041007a010c2c28597202e1fec2b889c5139617345fd88d1125a2054130868b096101e6526806b14ba0e8453087f9007a010c4e5892d096a14e4259847511a227145fd804101c201e403d8a35028a173440a868b21be169c518911d147105160358a5d007e15c42bc8595019e30bc51840e18742298403b8a510efe1e6c4188a550c5233fa03cc06b14ba010401e87df0fc60c0421c831d146a098c1c080791471035e03b8a510ce61b547ab8569028a1e8c35680d7190e3c2206bc07714a219cc36a86a509123d5c44a80d70fbe1f8c358831d089601d4110833101c105162b4818300ee294433986d50d4a12247ab889501ae1ab40e08a39028a4a120e0c1f70d5a169c51a821b00ea05160e0814481af01dc5288f5703ee22541d08a6100d6297420190bb147228f406b81df138a336c257456980ee294436a81830ce61a942448f5703ee22541d08a6100d6297466e81c70ad201d43569295028a436420190bb146228e451e8cdb01ae2712356c1f70422085c51a85a71471051694a81450315169e03586ad14b915a60e38097109a22f45b7418380ee294433986d50d4a15bc2b486b90b9a12247ab81f7112a29041d08a6100d629740208183147a006451c901b18360cc48678a3521be28c20c1c07714a219cc36a86a50ade15a435c8f5703ee225485d8183109a1ac452490890b4e291235cc06b14ba0df41b28a3907020e0c51a84af895e28c22d3c60b00ee29442d38835181228d2358c06b14ba07dc03b8a510daa19cc80d821b147228d4356c3810b4d060e2e6807714a23d5c0fb86d5112a19cc1d08a61030633747e281c70636406c22b8f2314720df400c8a3c830701dc52886730daa1a942b4856f1eae07dc44a8a4100d629740208e5d063a0c6c51a8e8100ea437c2d381831a3628c21d0c07714a20e8435686b10d72296442188950daa2f74362ce5d105a0c6c68546b98d5a0cd452446b18d5a29241d087290eca1d6c52c8a550f062904688920b1dbd1ab64e483a08d53164487243a18d52292442285f9104a1ca43548a490bf21ab451c83a1146a1d8c52a8a4d00ee29441c986b1138a1ae42b885090d8a442416781e71be21dda362c3a1146a1aa45248763108a0e4c03b8a51048647ec2848bdd0eee0c5c48890728d7301ac52e859f0ffe0e0c51846b1986639f423a895a8d5b0e8451a86a9149217e403b8a5102ee4ab21d0c6a9149217e4526876314aa19840358a5d008200f41d08a31070a1ab451c92ad080e1ca435c86b104c11ae64668c330d1e1ac60fb8de08d5b01ac52e8385149a010401e86ac874329340358a5d0d52292442285f900ce28f43b18a550cc2167c1d08a3907020c8c1018ffb04a623321d0c6a9149217e42cf8845039e196c3b192ad01d64abc1d0903b24fd1ab61018bec8d532ffc19a8a588b5f11d436a86a88b4f01ac52e8041007a2fb22ccc3931671066e035819a895f01dc528809b8ce61b74121809b2492441c3d1443b90be3ed219ac06b066a297203dc06b14ba01dc52886dd066a2962035cf29107e01ac5208a6100f6293439e87b31096292403b8a511dbe24a44508bfb135e205468885cd0efe082c2be867b087501ee1cb80771e1e294203bc07b00ee3ca203dc07b14b90cd63fc8bbd1dbd01ee25785990d62292435684130b4e0cd43378f17146a0df403d45a78b3212bc3588a490d5a104c04c85af146a0e6478b83330b4d1ac630e92c28d5b010402187f92022272c52a892d131a3b7c62b8bf314b2) (q (ReplayFast.packedGroup 6 0x1a0c06f88c1199d18f62f7863d2472220c2698bdc8f0f19d43ad87870d4a122c2448bdd25be2e5481482c11a1521063f68325064e1a440098840852b180468585ef052a32e228ec3810a39212e7548b1090070c240a288e68fef044c2d3894e8a3b080c5ec44b78c16181c81c44a586761fe4583433b8676226457e43cfa2e615642ad8c4100350e9e2ec85db10110cee19d8be516090cee40187b3074e474419d8aff0fee2c240648b0115da41e41e743a786762bfc3fb8b0901922c0440183a312a2367457688031d021fdc58482cd0a960cec57f873d10062adc5048593074e2a8402684a517f620544348f650b9a17640798ff30ae211d425b88a1135e38bc68884b58f120aca252c04d0a9624a44b789ad096a34444ef8ef7091e14742528542879f0cec57f873d0f66189c581899b0cc20f3c4d647f7907e1fdc1668c430c4e200c0ef47f78fee25b2401cdff1006464458448039006379c5804803960a0cec0648afe8e3711bc4c3433b931e212c41f88490e361b9440189bb030e0b344dc84bd1595061e33a86d71b3a0cec7e0848904da061c832889a9377263c4258849107e2c2438d86d716022bb4581892f133526e64c7871b100620365c48da68e37164c4c7884b15fa20fc4248aed1e5e2a84582854b161241544068ab7074647449528b030416266c39689af0e36201a4dbc6790ce6235a4dac6770cf21dd434d9295029615e474f83d4934b050c581499d8d7220c24cdcb0315fa2c14105872d1a21263e3fb8f29160d261e24d923c92db17a4583495f9cc22c0a2f4d14f1cd2142c20d85e892b70cb47f1440f830e103c1af495384c62324119494997ba40a23d4c7a90916024a364c1710d911b165ee8c7e87231d9442188950daa2f741c886c4928b0e8c787493b9eea248c13149319d1e3baa497c9af13163dca11cc5930472415449586770912369c852492b81ca04047dd4927926603823a8c145133a1d42480cf9d0c4923de312910a847323dc244823891ef08e45b5925491e306542d948d78cee03d40f748d380e64962462c67511aa4b92460d0750c0215d2197c32f22a5229e10791c091470cac8ae489f811e15d244ec67b0f4a1c9a44bc81d243a1d82449c82b05a6342a446c4071fa92216244833890ff2c4c303860b1a622c1a43dc935056521de24f8366904716244118ffc90eb01bc90082c7170921ce448811290e303ac1c7859506c903de1c680f690cf49348b24861891e161242fcc6d0d49216e64387a31af2006a137c5911629001600282558f0a09bc41840059a2e00146468994800b14fc5e6819d04c623240e0893d05661e144f8911f000a276c4ee898b185226c467687fb0f76076c12a8232800b205c40a8173055e13a42d280f3000a130a29fc6670f0a398460a82e10a7e046a42cc785139626c442bcc150f750916105824490ab19dc33c80dc90a31dfc88d91d28b7b02641c988bd18f1063e199818f0035137e10781fe86af0ae4093c173096502fe1ab812712be136c34080bf21120a5c8e782d11f390d5e093802502aa0254199818f884e3fa20a4c0ab1029049e0aa8127031e0ce42138d18824f049c19c81b1035e16f40a480be824f0ce404b8d15036216f405f84df00e205541ed906303d6448c72481af0af215c41ab905b024e0de21abc35706f109169388b2a829305541ea8d1909a609140a4807490771cec39c80e08a7f14fc4d648378b7216d42d385d3022501064b88040903f1b9494d480f85d60382404c1e701c100a60148b448e9b00a43a6403d805200f45164805805244e202dc029007a016a0eac02903a91efe01e802920a51ef601e80291d251ede014803d25451e9e01e80291109171e014803d0b8d1dde01e802912751dbe0148b3480d300a40344769807a00a47bc474b807a00a49254721805200f491f44618052118238cc029007a3bd2388c029169d1c060148f38853700a401e829a8dff00a481246eb807a34aa36dc029007a25b2368c029007a333209fc03d005204fa365c03d1eb51ae601e802920991ac6014803d1ba51ab601490908d1700f40148d288b5f00f40148ec68b4f00f45e74597805229aa2b4c03d11e1150e01e8029103d144601e802920191406014803d1de112ce0148ff4895f00f40148ecc889700f450b443b807a150a1d0c03d114d004e01e8012866b00f40148f24863f00f442c42eb807a2142159c03d00522d0a131c03d005221fa0f3c029007a21ea0e0c03d005221820cdc03d005221d2043c03d0052021a0c1c02910bd0516014887680c300a40304113805221ca079c02916a103860148ce681af00a4533409b805200f4438407d9f8a371a035c33100d501ee0e180fb025901e61eb80778272162a035c0dd06bd010e175831e808300f45eb8dc324d100fe68b8b02807b066c0358a5d00ee294403c8043147205dc51a807b14b20e8453089c5186600f41be838514620cac6e28ebb03ee1dd465a8a4d2106295201ec9cd185a272c468807714a201e40218a3902ee28d4020803d04c207dc0218a39007a00fc1c58dc502263222021c3a114c201dc5288043146a05140358a5d0ffa01ec52c8043146a0c7403b8a510dba0cf403c806b14ba0e0c518809b0a2203cc0f39108808701ac52e83810ffe010c518806b14ba0e0403d8a5900f20e84530807714a2) (ReplayFast.packedGroup 6 0x164c5d38aaf15f622649548b1f0b0a162c0d783591a3e040433e821100361894125926109024652108c67d158a01348c58ea7045611d45d2821086b3108437e88bd0f4a0f1a197c32f011d0d4623f869084db1534030894a83a3074444c8f2a83a304640e888991ac1074604681190c4e164c05386ed1add029e3508f3b1ec609b492a80a7021e121480b8edd219607442de89e884db164c2be8c612149023604683af1b0a1b9c7a785a103e3300478d408d9da607c41368333011909b68d3884722e102361ce85a11e362cec07e8f170a620ddc0d8808c83e30e7408c832b01d637140458a2e830f496c5fc4119916e22649718593023219dc33c913323422d6208cc6d70b262cc40f891bd030e122424580a702323a5a0c3c6d71662061c0f891bd0b2615f473a86ab04da15cc51441f1964e2c5457d8593165a24bc6758397190a2dac6d38729018207c20c3c7f50dae2c542c98d9d0672122485283ad030e45340609256830f1fd419c84890dae164c0c388d523610c5e5398fba852b078c126426197ea3d2c5d84211958a2b6464a837f04c107c62448fc111a62d6a0dcc67708d61a920b3c7671aed037e36b8ca11cce1a646ce405b91b20aca01ec03b007a1d840768f02807b00ec203882b1a1600f41608160807b00ec203882b1a161d8c5ff803d0fe60cc438f8725197e11ac297801b22ee4864178835506a215dc226859513fd00f601d84071056342c30182950ec62ffc8ae803d00b63c0a031cf430ade320202dc08f0d021c7c3928cbf0a5e074400d921905e20d64226403d880e20ac14a8e9117fe10d45f0808f0d021c7c39291770fb100ee819876317fe00ec1fb80df088200ec1fb80df1d221d8c5ff803d0c06342c300881d052e016c7a18833082631c471e880b197e14aa02dcbff20661d8c748821100760fdc06f87f9139a25cc01e85cd1a160aac02d8297103a272c4d88063131a059c5768b01154228240dc854b0f0a0e0c43287c10e320c0457f88930f0e086c37841679b021b0202dca1d15ee2c445558b2319022c140f8891f10ca246c7ec8797101100f65ff876300760fdc3fc89cb1362018c4e689731386271461980df228e220c814872902be445c93c803d15ee2c445918c811636247c6328b69171611d423c81fd040a15e40708113019e0bac2d3832700b5037e2f78883029e35440b3852c80c72b3456a8fb11b262b2c65687290b1900ee3b18bff007643245ff90330ec6084401d84410ff227144e68c33186e25cc0318a1d15ee2c445558b2319022b9c5828bf3180a0e0c7ec891f06461404155908b1a16037c58d406397fe40cc3b1821100761104031842f0d820e0c27f81df062e19d43ad80df0b9a342c3008d81146e3c54244860702323c8218bc7631d2240cc5ff82110076110403186c109fe077c02786e9007a1ca4222882b0b9a342c18b839304fa08ac6c08f431616402c58644ff95be31345714441962613fc597403b8422013c819876317fe17bc01d9029110620ac0af8729088228845898b2f15f22b5c5928b1d15d21e1432f8d11135e26044c58f6d176a2f04419847d0a0111063fc89cb13621924220858d15a9192656d8ae715be39ec57144418ff227146199279139626c461b832308822bdc5888aab16462c6c7178c0507064a345b4908b03ce11f4070444188820e0c5518a9f1cf62a9a220cff300a249e42208f4315de2c2c5868cd70f763db42a3871088833fcc7178fdd03ce23840f787bb0f861e1469c41ef92ee11da031cafd15da2c045838acb15422b742a5878519b6014441889cb179a183c30689b1082a079c90a87c111c211da01dce911042018c5ee8441081640cc5ff803b09a63eac3c384451aa62f6c0f7463d95422b741c18cee83730fdc8a38cad0b9a2bf45768aa10a96192201ecbff0ec63a4481987f9139626c42c689cd12e6271461b86e90422013c2178383007a11140dc815f01aa33bc3b088831a160c5c31e8297112607dc1a48321253d18f62e68a3b249d06e6360803d03723fcc31e44458812111422090a28d832bbc6268af28c7b18f47a1854b0c162fcc6d882c908260e4c70c463d8ff227146199279139626c46c987b9106220cc5858b0d0a8e15a47b680f28b1b2b345648fb11a2110be2d18f6918962a9a0dcc5a30ff227146199279139626c437b81b90f0a216462587b90c2649ec93e854703ce3db407041b98dee1fe44e589b1161a2bcc688860b17e61e2c16481b90f4d00f61c187f9138a30cc93c89cd185a30dc2178b0d15e62c5c55e854b040601346d89241007910be2d18c4b24f6356482c421197fe01ea06fce9120662ffc33a875b0f0e40a4378840b085e11045ee848b203235a4108826709a215e406f8ffd06f115be3c290aa89ff2c1c6268b2483e313fc58841199e0a128c299871c80f73a443b190330b2a225c44d81191a1618042f7882103e201ec91385cd03be45d456d8adf1476352a0f8c297239e2e5478284d71202161208cce91112e20ac21784411c4501ee44d807b105615c42ba8bdd090a13f406f872503e21fd203dc3a9113618f43b18e911a16180414a8821062e01ec2b780df118224a400d862522ee1b044de8f0502321632494c4231a5d230624d8dfa80f70ea4832807b118211a459d48c181ea2e54148801b13c6162244dc6750d02))) (q (q (ReplayFast.packedGroup 6 0xc742ac87dd0fae2adc00d8e71083e2c2415d8adc857f2bfc180833b160e2c143fd89cb13621f0c3e087290e7a1e143b98b09160220b433d871f057e33220e9c42b0872104c19d8b07001e074c582838715fe1394584873d0a431fec4e28bfb08364892272cb05086339843d58b02870f074c582835785de104c5e68b010ce60e1c1ab43c595ba15bc3fe4387979a446c5804357906639b43b942d9888213920e9cb57063a2adc21b843108720cec583800f1596196432b864d16123bb44e2800902b3106c56e41178cc20cec583806b0ff627146198aff1a0a2fec5048b03029233ec1ab9082801f045c582884d03a601ac19d8b0708fe1fec4e28bfb078a0c7400791730fce0b6436e838702b22c0420981cd202232d458143c58116074a1c3c31d073e113a007c39f001d0ca615c82b51d710b661ee8403102e156c3949172859f1d1c0794117822e2b74158c41b01ed045e19d8b0703a601ac08b8b010ff6273461687b3056220cc41a877f0ee60b3c57682d921da0cdc55b83c515410b6633d8421117a43dc5ce8d210dfa3afa167c1d3022e2c041588ff30c4e1efa158c41321da022a08bc1d30c4e2f34209832b071603dc56e841500d60cec58387fb1396263408b41d39612058458481d3108a1d8c290888d059e32ba0e9c845080e058410f821d1992074c95681cd0eca0e2c43141d380ea3324158413984fe2ada08bcbcd0f0a104c20b883106e61b6c115926e81ef2fc41fd8139168d022e07b8aa110e2022a07bc0f715fa2adc576811703ee074c2018277019e0e1a0e9c33b160e01ac07b8afd156e2bb4026811703ee2fb416e87fd1396234475c82d9020a0e2c50484e303a60ca467085cd09160cac2bc80cf150d0ca6180833d07ba0ad40d086ff01e6143c71782b283a7138c03982d903ee0cec583806b0ffa27146198a0915fe088c0e9832913ae2e2c15a852c86530adc39e880285bb1ff44e68c2d19be0ca208bc04d06762c1c03587fd139a30b44e5892d138a2fec1c5832b14120d7463b8c8922ca0f7456e80cf09c6205c40c8c2f022e1ca4078862f0c563d8423a88351062104c81f8eef05361aac57f41a187160cac45e844d251e068434f40f787160cac55b80f71b0e09dc1ae8aa1019e07dc16e438786762c1c1c5832b150d0b761c5832b06762c1c5438aec81ef0e2c55b83dd08060fc456e82dd154203dc0678aed09c61644313806b06762c1c5048d37009a27144e68bfb185a045c0da82c3160a21a4670816d096503de55084e30c4e0e2c035833b160e282464481f715da34dc02689c5139627345fd88d1185a3ae440b8ce1056e1b24259406b86762c1c1be806d00d603dc55b838515420b760e7859f1d02353207bc06d00d6189c1be833b160e28243fc89c517f60cac04984e301ee205440b83dd024e0ae41ae83e5043a2b7457f924709322c0207bc0f7160a01b439e872d15fe1ea458140f780da01ac1be833b160e213407b8aa1070a2adc195847f063a09fc0498aff0ff22714007886f0fca1d5c58141658656024c2fb847f109a177c3288165085a11b414ccc0d113d05961958093063a113c45e82c5053103de0e7859f0586353420181591d01003e3bf800e80d701ac03680f706762c1c55b838501172a840758dc501164662035c33b160e03dc55b8385154201b403583dd08061294075848b138a2fec0b2406b80da0cec58380f7156e0cac1c28aa106fa0d7c1ae8e1d10aa085c433806b090e0b5e4d580fd116a0cdc87b8ea70b1d067e19d8cd3160d03de576806d049e0cec57e8b0714120cac0cf8b050ff227144e58bfb13620b5c56e80931eca21a4271814511ce0b7457f80f70db21ea45808ddd16050b762a5873d1116343c16e8306833f067c036827f15fe2bb419d8b0715fa1fe44e28c3306fa0cac4378b031dc62c0432f8d0517f6093c19e8a09020a41a46c3838715ba0f7447c8f65102e1d240c1419f86fa01b413f8aff06561d9c56e83f108360da45a3819f251d1db670183688ecf01b4195833b15fa0df45838a090ff227144e58bfb10de26347b28917160638bc7718b010e33197c82f85c685af01b41be833b160e381c63b841b1cc62bfc0fb82d7160101b61be833b160e2b2c1c18aa115960cec58387f9138a00240368adc86831a3c1a08816821b181c41888350efe104c6598b050ee61e140868b008daf2b7400489c509491b060048c908d5b0cf4110831d109a09ac7918e5500351a8619d87fd160d1a660c1874d120a35d41f742f387ae0bcc15140e380e2164407146498f361f8a240c9cd12e6120448a87a6808330a4240804083470c742278be71fbe068c3d14189910a0622301c65f18ae3e844a9460188f21a321d0c97113b6370c318881510320e8427886ac8b430cac5ae458d8e8a3b4440b4573870a3d222b7c9c503b21ac4565452d846e2324089452b860e13fe04388e6890327344b992d688ff0e2c2ad8559117a06f2222c8430a4111063b68cc8885f0c7448843c7909a1b8c18e91191fbd07164bc8abc803b176400e413197ae1e9a07cc1c501f204c21d7c60b122620d45eb8c050b6606543d343ad93ce0f5a1cec20b10610d661f38500842342c470f41d182a20f5208ccbd7056502365f281d11bce07441cb8bf7011a127c87b86c701ca0dca046c119011a07440f4839717ee) (ReplayFast.packedGroup 6 0x417c36d409f813e1392086c31d04bd027e04f8b03109a01b43bf833b160e003c565806b021a2c0436a8cdd038e20c43fd8607138a002456e87d10cae368c3f4410d80d60cec58387fb0cce01b43bf8627139626348b486b5092a20c4419819d05ca1b6a04fc685109a1ecc036877f06762c1c0078acb14121bd475186750f3e2c240e3806b0ff620c44e2860717f6002456e841f0fa2195c2e6881907ba0fac1f4869908a6382427187cf06361ab4353406d801e2b2c036809f160a0434584818903a60f1c0ac8b030ea619d417789c500122b747048c710e3a279c02983d506722cf43554159821a2c241778159054a2c04036809f160a06240e983c7156e0434584800f159627144e58009070f26341abc78f0cce417c8088d8305b306743d342a580da027c582818903a60f1c55b810d161221340078acb06762c1c36a8cdd0fbe1f842ad831b00ea0aec56e8147075a3d5a0e5c83305c2072a0acc33b160e0434584806d013e2c14426818903a61dd40e684530fae0c54394806b02b235d20e9c10d1612189c57f8aed03a6045e08b8b0283a7003c565810d161201b404f8b0515fe0bbc4e2800915ba272c468818900d621340e98c71054a0a7414b85590ab60d5a152cc711c122bfc19d87df0fca0c0418e8ab70dde080c12e867b04561c7402983d5067211bc36941d3801e2b2c036809f160a043458482ef138a2fec0c48921186621343138a090e5232d440b8815039a114c18e8ab72092049a0c4c10d1612027c582800f159606242ad90bb0dad06261ee81890e520434584806b0676275c583418987ba027c582810d161201ac426833b160e1f94221831519c205662e686410cad043604f8b05109a01b4086818915fe1d940ac8bdd0ab61f9418a864082b31d94426815905b10626036809f160a0434426818903a6056432287d708a5074e0c4809f160a2134036833b160e003c5658441105a1ca43aa8c3116060734330845108a60df418e8fb3156d062604f8b05109a0cec583800f15960f741fb8bdd15ba156c3b587e5063a222455b410d909a04345ee85fd0ab61dac32b84430fc90436426810d02b230c43eb8e2082b3156c4268e710d8a1f74152410d909a110441689991861027e19d8b07001e2b2c3d9809f16120624581815907620fdc4e48aff0cc21cac3b9810d12fe3aa43fd883103fa08144e28993085627bc5c082e10eed05660e9810d813e2c244228159001e2b2c19d8b0706fa0e041c18ab71542073c2fc8f550219074e56e87b3001e2b2c25e8393001e2b2c56e832303122c0c04f8b09108a1ecc036833b160e28240e984e30bfa1dcc2748aff086202c441883dd07be0f842898501070d13a604f84e593922c2221ccbcb19d910c6581833b160e2bfc75484750aa5062604f87631611027e0078acb141210c417789c50ade2fec61b8add03120b9c04f418980d60fac40b87290e7a2bfc0c48058813f10c4036800f14120bbc4e289cb0ade26c456e8d9b08721ca439e8aff0cea1c7438f845709c9014e14e829700a6006c2668ed9013d1396504874301c225a448480f30c4e1394042861517ad139671382b288af0a7414b818d0036133476c809f079910e65fd881503f21e1415fd079160107e619d8b0700d628244188833057e215c0fc443186762c1c03587b3001e2b2c5048b030e5a0bbc3b989c513962fec4c989b105ce38946be8e611a2e0fac0e582e103f20afe27787b883f303cc2b48cd683971c1c384866d09d2145c49384c282b31ecc29c815916120bbc4e589b1057e003c0ac8b0914120bbc2b78add086227145fd87b300da072c40b83dd087219ec22b8efb03f1115e2828f908873003c0ac8b0905de01b4504856f15ba10c433d8d9b0f6601c421c85230a4a294c1e68367029510e6038855e88630cec583806b0a722c04064878515fe335c394872d160619d438e871f0a4613ec14b8f0721760d5e03a801b028e0d4a177c06b0d410afe58187731bb507e603a89eb052e148c26e802307ad072e33d87b30e52313c38e4159908a14e43d9806d06762c1c0078acb02b22a841c181cb156e1fec8e889c507ee0ccc61989c906ae2bfc15f8d8d08a62c0c0e68e3d00e9072e0ac8aa100da003c1c981d3009e072c1c981d300e60c4411f89c91a7609d20e9c84517ba37f422781cd03f1072e19d8b07001e2b2c1c188450a721ecc03680730aaa141427d835700360fdc0e390d308aa20043b98301178d056642287b300da003c5658395039e4b842288dfd07ee155456e84bd0622028e67b801a80db0cec583800f159605641be806d07020e0c5848ab71542211421088bd039e028c58285f9021a14e42aa8bdd0d8a115c39483011b6104360e7810d0cad028e422831d0ab245cc051842e82b3003c565833b160e072c58481d302b22c142ac8b61000e2b720acc1cb02b1074e0e581d3160a05663508b09001e28242b7815883a70cec58381cb1612074c00791730e5214820e5c1d308260bbc0e58b0522e611046188be91331072e1778413039610ae4228430870f01c42fe882d0ec2257a0e5c84508262f7421685fd03950bbe20982ef11790d5e2fe850510590bbe42285590aaa2c145ee843083a7074c1778b0506ae10aa177c2ef001e2b2c19d8387160d10ae0e9853908560bbc21c833b160e003c56582bf070f)) (q (ReplayFast.packedGroup 6 0x2c1c0318acb15fa282404582ef138a272c4e68bfb131a30b44b98e35180a04e457f8b631242171c079860f0326251c41a841303320ccc31b854f046a2a8408a84a9009a37646d48ab68273003c57e82ef180a272c4c683b10272183c199805916064044676814b85ca1e9a062cf630cea1d4c7ae848909160ce4062814b25250a9635387e3063a08820ecc71d1b9a1f8a09ccd83134903de5eb848081171e14045824f06762c1c0318acb00d6003c3fd89cb136227145fd8afd01ee06241738e35027106262a489d8827328241a7871081ef003c94c8afc81170cec5838063159601ac00787fb139626c44e2899317f60ec457e8a09156e022c116822f01ee2c0c3c083ad0e5a47bc88f8e35028a481207bc08b04560ccc20d8f6306f63a1c080408b86762c1c03587fb139626343c2886d0d6d018e1658b0901ee04e4582808b0486018a09cc0f705962c241528b031dc6022a07bcb0101ee0f1458240f796020b2c58480f70826106c0ec8adc81ef0b2c58482ef1602003c57e8c05139626344e28bfb141203dc56e8f651c5e062409c43c585962c2419d8b07001e2bf450487bd179a2b7420980f685970a94581833b160e0b2c582832b00c608ac02c85a115fe2c043fc8bcb18a90eb62ec87391ae90bc639d83e513ad07d610b81f506ba31dc86342a5854a08ac178848f078a2c041d686bc878b0e2c250849f0492092c8758e450d3d0eb64c689cb09490bc6152800f05e2090c12583c502c2101c1d690db160a33441e3c32b07160cdc5f892b108990f160458b08875b0a941218ab70456210c1d68d5d15410eb60b081f7080e0e2c007833b160e041425283851396234412e8301141d0bc658082a5045610e425242a5871603fc45e841306560ddc419877f054a2c0c8088b0109421bf2152c0ff08260e2c1b18add00c62c1445e832b22020a9458082cb161207660ec813995fe04e4127808a8597101c72d40638716003c07f88bd08260cac88087b31cc220cc41a8b0300c60a9625085aa83df2a84730841301fe2b2c25289c5139630dc4d882a506762c1c550800f15fa398420980ff15960e0c68b860f1fba2824127839306c62b7431e8ff303ce23840f787bb0f821cc421d42a5801e2bf419d8b071a2e183c7ee8e61156e0e1440089cb11a23c043d38c1505ca097e2b98aec81ff0e2c07f422988260cec583837b00722fc41998ab71596463c56e41f9933a2c0a0ecc33b160e003c57e8a0900d620d43fd860f0c1a27144e58bfb131a3d940c441d383b22f7a0c4cbfb122e171a08bc7fd138a30dc5fd89210406038492086cb225902863398daa813f164414c406d853a19d45aa400f80da327404f800f0312074c584811703f208a411a80a0833f0e541998d70818b324c5ca40a186762c1c0078acb00da027c582806b0e5a2c0c39e8aff0cea07e406287430e8a189c5048aa104be02841ee90bb033e122c25986ab03ee2e5c4fd425f95422bfc33a806d001e192c1528fc5052e473c1eb852f1b9e0daa114c00f00da027c58281d31612045c3968b030e7a2bfc33a81f9018a0624114825f15420a947e285fb0bee0a5c8e783d7172a14bc6e78023146e3d9c04a81c721b63c8a152c5cd06762c1c0078acb07ba20647dc89da84bf08a42e6833b160e003c036809f160a074c584806b022e1cb4581873d15fe07e40628189039e3bf433a845308a20bc41d48ea521b6473c2978dcf1ecd08a6007806d013e2c140e98b09022e1cb458181f9018a062411480a1039e195c22984510a520ea42af80731d490286007806d013e2c14035872d16061cf457f81f9018a0cec583800f15962e5c05040c588262d845e687a51601028633a8e09018a097c2448b9506720a5c050425f8d5615e40fb80cf20460d2419083d4818b01c424585792162408c06283d48453074c584800f013e2c1408b873d15fe1cb4581867503f242ec11489c515960f745fd88190e861d1403581890c4e282424584b30d5607dc71d422983a60bbc58441f980d62c1419d8b0714120f120e9c189108a2094422818919921024413418986762c1c3fc8729022e2c2404f8b0500da1dfc0078acb138a272c0c48c33136207343b08c0b16062bfc6c68d171cc229fc3dd9087033a0b6c27f847683131ca408b8b09108a027c582806d0efe272c4d881890cae14e43dc4189908a027c58285ff19921d841658cd11605045e04f8b0500da1dfc0078acb00d60cec5838d750ff627144e58bfb13620b9c40b83eb03f1027e036833b160e003c56586271412213404f87290f8e0624584806b022e17340e986571332071c65a87750f461fec5818aff13ae2c044e28b9b0f8a049a0e9c607193601b20c4c7c70f9221343b58c3117ba17fc0e684530cae056617e81b10a6a006a08bc06b013e1ca419d8d75160d027e576809f022e2c242fc800f1596027c57f8159156e080c19d811716120624583884d105a0f741fb8f5915b9056604f81171612062419d8b07109a003c56585f9105a0f741fb8add02b20c8c6598aa119b6271461b8229068d056604f81171612213403688bd0a6a17e4416842d02b10626426800f15960cec583838107062adc5508cb3039e17e445e92b302b3213472386c4822f0cec5838aff00da1dfc313806b0ff620c44e5898d02b22c043cd811682b320cc0ce865f2166) (ReplayFast.packedGroup 6 0x2eb47cd83f920b50afe03c80bf13d212ec2128e9c847319e433988d704710ac61cd807917ee1b9437386df175901e603c85e9011905f67e8922a80f301e41cb841b06c6305c15882bf059607ac11a85930206429424590bb07ae00840bc817d1b910b2e1cb82bf00f222641b18ce30562093404c8095046a164c47b90a4857f2f941cb8c1700f222644088c8324560a961998e871ebe040212fcbfb1c25082e7cb923680f33b2444c800f04be0ac424c839708360d8c2ee907904162fdc36382a516222c2c58791ed12fa260c6198b7b13ba26b4827881522fa1eec14085cd0b260f741808079142615d2152c60b0739097e83c80aa84530b3457441f9898212fc40741238cfa04041bd411f86320b4a08cc579023e122c3518e98812f03cc83f408b8d063432035cced0466076c0088cf480c70ccc6d58b5d0cfe19f4831810121ce0dea005c38f0656002c70e90e0807f19e4339885501ea0e3c18b4013802622ba01dc67718890076193831e801f00fc58481191606018c565833b160e01ac01d8b0101161ff44e2800915ba30cc04b8b05001e1e4c419841309322adc4098aff0ce61b5442d89d1020637bc831400f801e2bf419d803f16122c1c035803b16021ff44e28bfb00c62b2c08c8e3514122c0c00e8d63012e2c14079800915ba30cc091818d09322adc4098aff027319cc36a885a8247031430682b28233018c565803f16120cec0078b0700d600ec3fe89c517f62bf450486f51c6a025c08c8139102e0fa40a289a70356048c2cb86d0824700ec5808063159600fc584833b001e2c1c03587fd138a002456e8a0902322bf45fd8e350272205c1f481131246048c4e5892d010a2f5c3148aed096e12647ba8ab68357183c04188308273003c01f8f6300c62b2c584833b160e01ac01d8b010ffa27140048add012e2c143cd867b0eb22fec394871d0272248457f86d51b9a0a9209cc063159600fc584833b001e2c1c035803b16021ff44e2800915ba19ec04b8b050f361ca438e8f630e3e115c57e811917f638d437a8a09028a1d34487813908321b4209cc063159600fc584833b160e01ac01d8b010ffa19ec04b8b050f361c744e588d11e222adc1018d4e824700ec5808063159600fc584833b160e01ac3fe89c500122b7404b8b050f362fec33d881510321ca41ee871d0e3e0a7c0298352823300ec580803f16120cec0078b0700d61ff44e28097160a1e6c33d8bfb15fa138c2ec8b63102a2bfc39486d50e3a3c143664097807e2c2419d800f160e01ac3fe89c517f62bf47b7803b1602003c04b8afd0c1e00fc584806315960cec583806b0ffa27145fd82e71fba38d40048add1396234450480f305661e2c60a883305ca126411a8ab704be2a8204bc03f16120cec0078b0700d61ff457e89cd12e6025c0c98c7315d9025e19d800f007e2c24583806b0ffa2f5c0318acb138a2fec1738afd1c6a27344b98a09012e10ec07985d90c61025e0078afd1fba0462045c08b024606c4007803b1602018c565809715ba01240154097801e00fc091818d0c0e0cec5848b0700c62b2c57e8a09012e2c1425289c517f638d41738bd71fba0acc0798aed0bb2352a04bc00f007e048c0c686071612018c5658afd1412025c58182ef018b27145fd809b1061025e045803b16021b5409181b10189022e091818d0c0e003c01f8b0900d6018c5658afd14122bfc17789c513962fec00488d10116080c5b188351a9e248471a81451d59022e55b8063159600fc584800f05de27140048add17f62bfc09181b1031a025c303803b16022bf45048b63124238d4418813901c21dfc3c481f9160a0c7436e8f89092242ec04541238c0e003c312850f02462bfc09cc03b16020cec007803f161201ac583806315962bf450482ef106a20c44e282e918662fec004892116c638d456e8145134e126411a8ab71542204c08b87988247003c312853500762c04250850f007e181c19d8b0900d62c1c57e8a090ce647fc8c5918515da2c14350822b0db20b246a589c5139620d44188ab702da06442ec8bfb11a20ba42c68808807f00ec5808123045200fc0d88049024608a401f81ab00c6003c0ef89c115b900fe01d8b010ce6048c09c833b160e018c0078afd0c4a128429a918523fe1b645828aed23a2352c1fb85cd205200fa114c22917fe2c12114caff00762c0419d8b0700c62b2c3d982bf156e47441c087fb138a30cc6c68228857f1ecc01d8b01057e07bc3b942bf827220c2091cbff001e00ec58080630272048c0ef8add160a345c114d0791605048e01d8b010726090c59c8aed15fe20d41658229009e048c78d4139801e181c19d8b0700c62b2c57682bf15fe3c7c02782cb156e077c1018add02722ffc89e42cb80762c040078afd06762c1c0f7839304862c0c8938b050ee6152c72c42bf80762c041c8867300c636ac2cc91d083df19ec1218b9d117a424c01c80e5020643d479f413980760afa045ce0906720f541e98151053a3b5a01dc08b16121abc01e803a822b1adc35d8669092d00ee0458b0900762ffc58287851606129411a89cb131a19c411581ee8077022c58486af00c62b74576803b16060cec583800f15fa1fe44e5898d138a264c33381df17821e346768bd120224a34717824f0a22254c0ed8493126a33d2045c06315961b5c19d800f00d6))))) (q (q (q (ReplayFast.packedGroup 6 0xc8420d83d31a160a4c2ffc1570cee1fd2139c41b07a60d8c139844f1c2e46222fac7911805118e15989350cc22dd467a846317a117ce70583a28be3210c42945ef8aa60e9c00d45ed904e20942ae8bdc8bd717741cd45e986fe0c4a2f3c68506322ffc43c45e5876620e22f0c8bd22490cbe80882e8831f16542c79023093e0cba091c59d23c6003a031cdab00c619fc091867d074e055c0c745dd9b060ba22e7cd930745142e4158f1d0432342a18cc39b072e1cac13c42a98a162aba10dc39b0e5a0e5a08fc6e3063208543f082a90436047a154c2f70551172e59e84a48b930cf41c1846f00122aba2e2c3231c09170e33f824925d516fe3dd84f10f810be635982f9066d125632092c288ef0a7424a430b88ee0c2a034c02500d1000e192800281771fbc05d41a38dba068a29cc49f0a7102a604580a8800b1cb4002403f8cee00fa2ddc06f21f9168e2d186048b57168c31240218b460082011c5a3004513862d184e089bb168c26e415d8b460572007c5c9001d16762e1800e8b271714007415382a6003a0abc157001d05360a6800e89ab1354007458d8bda003a2bec5f1001d15be2fa800e8ac316fc007414f829e003a0aac155001d157e2f7800e899f133c007455d8be6003a2a9c623001d153e30d800e8a931864007453f8c2e003a26dc5eb001d13662f3800e89a7179400744cb89b2003a1d3c621001d0e3e265800e85af136c00742af89a6003a150c72d0f02152c3dc89ad132614fc418860f180a26bc4508c6b223e0a8415783a7100d01a61c782d68007000c03441a3873e068a29cc6810e3514b675787b685372d8c14d435987ca0d620b2c39f02c9148e3f989b48a434b1c2b0450b9ffe0d52282c395257113fe8a0835489f746fc1aa44e98dc622fa08cc40d023113961c28ca68983039496544bf966e0ba225dc641233912de2108d90807f0cc401f419f917a067a252c6811181128633e8f3e892b0ccc5c6447187161a7a1ccc67312a109ee1c6827a853f19ec76d415987320562029c29f00a511be4818228825304a41d2443b8f4610ea0acc0fd02b1115e3fc8d4b059227144e685db0bb22fec4b982e717ae064c257415984861f6c1bc87f301ca127c79f81590b1d0dde2e5800e85eb03f4961905d0c8208fc7d6837705ea0bf43f980e508de1c9a21dc6dd18a61fcc6f84037806e163a1bbc0fd07320dda21cc3970746419c1a741238fe619fc1258122886319dc33c8100885b12342bd40a781ea029a215c37307160e4c0ef4027804e3eda20fc02710fd00a601380288813009c53143fd804e45221fcc02722bd0f1601391c48757009c8ba409d804e027205bc027016d0ea60138702874b009c56143a3804e2c4a1cec02714410e6e0138b2a872f009c5974365804e213a1aac02716650d3e0138af88677009c56b4313804e2ab2177c0270de10ba60138b24859b009c3744279804e2c72130c0270de5096e01386ee83d330cc2b884751769074613c83a9009d065e316842124d902ee2d885b7032e02ea0c3cad90ba22b320adc59501d23b0a0a0c1410b69037e0268fc2818336ec3fd89c513261c1c55f8b1914562b4a05fc33903a102a638f80530e39029e06d80cc811b07044d44079853a1094189402797ca009c7b883a30b262fdc1fe80df00f202a406080a70dd901e605f8be501be2c8c0138f71161a164c1fe808d00f20bbc00785d125922c846a3896f17f6007c8218b1681bf0cec0134079804e0e8c03c8607030e164c5fb860b01be003c0ad8ca0830f009c7b880bf06762c320adcbd503d102fe5f280270d5e02fc12792e30dda164c40640bf817e2f9456086af02b6312a05fc6af02b62f94013839d0656024c49880be82b7009c1d1815b107e2fd20adc60717ca009c7b883a300f2164c5fb8ca119060e9482c4027804e379c03c88991d6d009e03c82cd02b637fc013855d03bd009e013815b1bfe01e4166825b030e17940ef425b82b637fc03c87130599061e01380790aea47a42b8415b804e01e41a792e31942056c46285bb2435056e1a78187004e01e49718ca11e16056c13082e9014e03f43164187804e061c12d859d144d0d3e915802700f2181c5be410f986630dc51f8a7f11d633bc0fe880e804f0d3c00782ef00f20b342c9860b1efe465c04685d1004e2b445db8b22804f0d3c2c98f7f232e189c03c82cd004e429423a810f11ee143c1aa905503bd0d56007834f011a174430582ef00f20b346cb912b219a2fcc0048c4b13b625bc50e8b1b13023f6465b865f0d22081428040278b26465c0078c4d004d0d3e44c859300f20b347bf8ba7232e358482a8c1885df164c44c8aef05de17841d183fd15ee2fdc1a78af325361e1406f88308183164c1d1836501da2fdc5c48cab0181037e303860b01be003a1a7c2ef06770e8c5fb89450dbe07a218bc60d0ed10bbe44c8ac905de20fc424839717ee01e4166802b1746207a177c079059a2b2444c8bf5075600aa174c07918320b32169c3551dd50b2e41b85cf0b690b160f291f080b7016c14442bf86724842158c77f1b2501de14b83d307ae1fcc19c91cf169611bc03b42398a160b1205fc59324bd01e61998079017e08e47438f6302ae30ac607801a84730e5c158833300f21fd42c98bf717ea466c2be85771cea422411c82bf08e21afc42e85311256) (q (ReplayFast.packedGroup 6 0x7ac624413d801a06bc7e28021109a1ca42ac8dd5027714cc70740c7801a06bc2fc8879069e17ec2fb886706760e6c1aa87391f8a0c6c15584d3109a0e743948413083622f411480c71caa04f400483e306460ba437189890276199c41c83a50d6a120c3c787f10c2615943a541af801a1ca450d800d035e071c42680210e5221e40f585910b0a19447e08559094506be010800d109a164432a40d7909a1fa472a864f01ad069e26c84db00e9031e0068559109a1ca43d084410fbe1b5443c4021801a2134394802110f2031c426882d199218fc31d8441063614d406bc8bd08a5031e5ee85fd1049008600689c9001a0d5406386d505d2035c2108315111e0d3c303884d0e52069c141847f0c7600820d3c355018e1b5417480d7001a0d3c2108315111e181c426872901fe008431f84211f8a2dbc01d8b6b1979008619d813d07361ce439d800d073a00841148009131220e45e882690b22123c2808dc70b16057c7fe40d78c820032063c00d07361ca406382e90f1a1ca4006884d034e22f41cd8355018e0ba433387390e76181c1ce861f00360c5444787e9062611fc31d8645069e0cec0108f552252114c11483a506fa0f74004898922d22f4413488390926105c280853f01ae03542b285c4834f156429a87de818f21343398cdd0dc2071c0d78bf11bde00e42cd86a68073090c01c4021801a213439483330836008406381e506a60f4c0a781a700ea0c6c14783cf003614d4297859c834f106c19980c707a60794426855b034e006c2a48273871e1672063c41b0666213485d855b018e0f6c0aa853f04e61674141838f00350436426810c80431ca400680212176156c4268273050619046374283862a0bec3f24273a176156c20d8333109a0d8c1bd843f0bbe15fc32b41eb8daa3372063d0bb0ab6213406381a7862a0bdc3f240c787e60a8c32081eb0cae10fc1b14021801a1ca42f8887908360ccc426835307a6008418d83150546385c139837b0892069c00d86411771008620d884d08a607340e38021083621342278453038e073414180c722e6156c03a828f07ae0bfc011836d0c8a1f8436a8036818f02641998a8b05ee0dec1eb8023018d0a0e42683cf003614a429a8c6e842b15642a4865683cb05542a78592827b086c006884d01560e6c1ce87290efe009c36a8cdd0fc21f7c0c6831b0ab61ae403a815f107504ee47f83bd077604f409d86fb050a038441c861103cd07466ae91871e3d05464e8855310b5051e12187ac82630c740e891fa80cb0ccc6d580650bfe15142f78ee504a20dda02dd0b7104e157485c400d8bce09e41cd8729065e0d5410d873b0e720034114805b028e04c43718da703bd051e17481472022104c2189084828f077c3f9861b0bb904c631083a30d4a122c09881df066242fc942413185d20e74274815f01e64044602851080b719cc44a86d50c42016c2748013252a1b540098673190e2564260801a80b73d5c114805b042e077a02dc6d50c42225411481df011e100c13b400d865e0d5410d85e704f21ca40068673112a1b547ab90bb0c42321c5b0813100b6216a098cf570daa08540f28cc100ea051c1eb405b812a054416283d6801b0cbc1aa821b0bce09e409883a30736009c2f982e906aa1ce439d872900b600341d2405b85d21ca437186210672004c0ab88312022181c209859307aa163485d40138cf23742006c66706aa0a4c4c68941073a016c00680110025016e418860f180a40444c489930cce0ec4141805b08ce1c32149cced0456106c19983911b550a0e33383b1073a26245fd89931062404460286070c1e016c3868cf5097224f42ce8061052638d419d405b85c2016a009c6670ace004c45d89390906360c4c4860f0c1a264c14182b28be717cc17446218cee1224352432f8bce09e4394832f07ee1dc441588430abe09142e7439188620dea197c5e704f21ca4197862105d20e4412282790b9e19cc4158bdd091615e409184cf0089188619785e704f21ca4310882b080e2f7424585790c4620f418946238736041481185c10b2518861d18e0b07350cbe2f382790736188419782e88c430e8c2af860b0722091441846178ce61b64725432f8be6157a187c229064609fc19d4131873604c41878229065e0e8c191833b21820cda197c32306760c8407e833705f217bc3598dd70826439c1974069890e01a2187c23502610a4e2c6857d00ea087c18782931cbe00ec047440f8c160e82098c5e704f21ca42078355043604c430b861b871609fc7468619970e150230bc3210bb915066d78541125517761c58ebb10ce122c2bc85b19496369a098c40f06aa086c2f3827907460e6c19d8323045216c409885d10c2a0f342c988950c0e1772098c5b1081e0cec191822906aa086c18985e704f20e8c1cd81310c2a0f342c988950c0e17aa30ad0230af2122403281568c0b12e42ce45b1881e179c13c839b0b9a0cec191822906260c841d1872902620b0620d858d0afa42ec1e6807507a60b04149803b02ad04c6193832506460d5439d87ef073a182c30281f90b6225344b78865122a04c441a460586aa1fbc71989d51062244c765440f8bce09e4394840e888b345c1cb440f8c0a08a4191833b0716101c19083a3088a20ac122840f10ce364c2ae460587460fdc4138843048a364c1fb882b1382) (ReplayFast.packedGroup 6 0x4742098243212600e43f980e50b0612843bf8d93090902c65068b0f15463e9495d8adf159a171408583830ff60ee405889c51f1e13b408783b31cc10a061408611076d0a061408169084a1fec4e5898d023a3f7430881df233e2acc54e8617257a33a42268c4a8c2f19ec022849f15662b6c130906f21bd18460f7803c889b183c3d34435831a1e9a140c169084a28345518adf159a077c1c180510ff6271461b8cef050207bc58642818ff63fcc4e5898d138a30cc7b6865f179a315482f8501082e254c39f8c3a82d310944e08e030c0a05a41db8e29089905a6212841b06664a4414089c10c0a171470187fb139626c422687fb138a264c20d833325220a0421a91d301822e040b48d5e886b10941e589c11b56197433f867d02ae15bc6d084351455113620d83f7072612644de844d23a6342c1808e41228d17165878aa31f4a2b345c083830b89181683c803c84a707f4129432f8a960cba2ffd2c115e117f62f784e087971fec4e2899315722afc68b878314ee3aa43958fdd0c164b041e542ff8abe0bfa270c4e10b26055400d45ed84a2167217fc3f71056220c17f82d709961c5c19c8b61252112162af858a876f44dc09443418bf221147e5834110490ab625b8ac083af1e0c4e38cf914ee398468b8b811dfe075c17082ad076e1dda240cd1714ee181c3024425939221142fc8015030a03b4071c5910ae2038c24286510cb618740e78c6d12cd03b62c880150bf24ab40b080ed047248b20c2c0d3117a164416f801b0496444c07f85f90ae20054422818510490b4606985911045019642285f900ce1d8c2f689c91f960b447458bdd024640da02dcb6b066636ac33b843102ae016c0d785ef084a444202dc05b10420192018c03105f217ba100c6610e6e080434740318d6603f411586530b1d00be2408bf2805b00c4016802f208227f22f9c993186633e475a8a768adf2b4c6d08acc80b742dc02d856f181517c629f8dab086216222f3cab305ea2a720a5c19d029516fe29f858484db16fc13641dd83ba08ca2a3c54709ee1f0a1a2c01d0689177e1018f6a85fb153c00d426d84da1f02046c08d0f31012633986d92236012417e81468b8b38c43fd440b8cea498c68586750eb620ac1ee90b9091615e4067840a803b0c9400e413f8646169c09f88db1c36044a073cf6301ce1fd22c5c58b0b2616742ca90230f9516ce34084d10e3914be157800f042314bc0aa879e830b08443b081851051166e29f858b9e8a1672108cded042114865e486928a23455444e45038fde16da242c5030a410dd626a8374823335ec08c4483853201d20aec299011e15b42c08c2080e301c419588a70af21214080820d019a46e40ae409d9b060272235c1cf0b3e0b0a0b4c72902d217e47624169801a2ffc3948b0f02d2474c6c9855f1056451c28883dd17ba2b9458c848b136505a65ff8435161e00345948a190e52112458c87410a2217342af816908d6120c5724511961e003459487fb023a271447e8c370e7e1d0450c87291056451c1ee8ae51a263f7419184830a2207f428088d902c6484a224c4490c2e122c685916689070c8c61283e10ede38bc7f98fdd03cd11ae24c8435961e0034594833d0e52487c8a385cd0abe182c8d54169961e182c594800d0e7e1fec37b8831139a1e2c3da8973023a18d40b481912179102e35581f719f90ee6587884b16150e3e241802884171fbc1dc85b2831f34441a74179872a029678f8e23014a357208ecbf30abe04745ee83f7081620d441986070b3a164c27e82af17b615c42bc818f23a5047641a8bf30abe20ac303859d0b26082c1c78c0b02f215e4235811d00890e3e2af85930b3a37b47708b730ae215e42ca804b20463f4c5ed818f23a9082e2af88832052255a0d4c18312c5012e2af8413041620d4303859d0b2606a48c1857909fa3b845ee90291056475408e869d0095082e2af914716c2107403384350abe17bc2ce8593071e13540a7820b035e302c82d90dc89c3132c2ce4025804a36945c1807109b906e633b90d5037201c438784e0886f073421b8fcc8b0f1c2c383879109850cc61988f7b011d15fe3f986830d022d222b0c2af0e4915768ac81568a6b02a45a3452f829e14ac6d281568a570b5c340871c8a532d8c59f8d04896b19fc2c34467852e473c5b08561101511263398d8a8723132c2dd8390888326c419740bf802e19ec045871d09960b5c1578b61003642ec05f443f8f1612d21dec67b0f4a0ef21edc8311a6a18c2183c78b060d0d0611c8bdc840f07f43bb418b98662fec1a040db829e15440c580db05ae003a0e1c2b50e220c2c682847d11c61994103869282f7152c96087f91b621e2c6cf89c50bb617645fd8711056a205a07dc1c31a5e03ec168817b03650ef6265871c8723069c26583758a9216721b6c3f307ea4392197c60f0c1a20bc3e09215182a14aa020c60b0ba2010218cc2af0b390bfe0a7800e85f72c8c3968b2685ef0cf41c08128858b2fec2e4881515b1074e59481d315c90a3e91a828e8527217442f400d8042003410d835513920c62147d07706e90a1630e85911b8e15c47e08c6d16d647d20d7c1570b2504f600d87a3204d031e2518c6d007615dc10f90b0804300343948021035e17e47e288790636031c447813d03d717ec2fb88670b22162470782df1ffa))) (q (q (ReplayFast.packedGroup 6 0x61628e84c502f302cc30985b8810b021460a826c82c308d418941478eda0d4a08cc1471545042e3cd80be820f21340e79129092903b611a822881c70fa41028d4081bb0fac7f78ce080cf053c032ccb50421018e426831d072602c4839879f047e0dbc8b9405b9ff220d2025c53f2585011629f858880730fd40254015909a0c741c980b10875002e00589c90071002e01c80ed0072211400a85f90ec6019c00583a5067609e4779822904060c8c5ff839700ca3634609897d130a2dec4798dc7048a29dc0678b810b5a17941a5400b97fe002a01fc2030cc230cc61b82010d22344c1a4847d07c221cc3bd403997fe00e201ec145009a239c7e14039807a046401c403d8072002c1d18397007e0e6c6d0800b002a0eac20d806300b500e60058015008a101c0b08039048a20cc20983c703c603fa01cc045002a05842038039007900565ff80148197032c56940b1838e108c22a4049863a1b74024404b96c2114a024c39302b207ca00ac015020e002c0248611001a0e6c122800b04f20e8c1cb834f088a344420f89ad0972264c53b40498b220d0200ac049139201240c28049108a17e407180148093002c022803f00920ba41c9839b0746382c2af80a50b82012a034c14f10150116005803f0736002c1d1810b072d00fe308800b0c0a0eaa01cc38b065613b4288400b80720114058803f020e3c0c0b0800b042e01a406e40b1816201142af817882db3c9c5664147846a2b7a058c04501621094588860b0f5d02c62128045016205b4140814705ee3684569416d807201141ca80b1136e1d6c0fc89e70e3e1dfc0f84147808a041430581471b2502c60228039016221440f841478f161e248bd82c91afe20d40c8816d0895011601c8119044610940228b1115562b541c1803903b6051c913804b10a23002111c425008a2c445558ad519b6273461683830072182c5f9883117ae076c59488510f222b040ef8af721321e9a08ecfbf12a5011601c81190089043e43b84c900f722f41474045821e00e408e804523a63004025c55f0b26408c2bc848900f6039434d87f4808b012c01c811d028e157c0878673008a12242bc90230b26181c4b541478abe18544e0404b823a043c01c804b009e051c1c9855f1976181c10685930912356a08ec2870446182c0878425023a345c7ee856f17ae2bd425e87a703260b22143c2230c16043c01c88511061051e1c986730db249140a34223821e00e42128b0f15463e945668383044612f43fd883115be272c30380a11b56263458690511dc9088e7d28aa3159a0e0c587824f072601243fe8b0d138a272c37b88310cce2f344c9898d033a104c9068d67041a0b944a9848f06ce1e9c14383fe821f00e43ad8675016204640fc89e7021e15842af8948821f00e43ad8675016204640fc89e70e3e1dfc6c9810e83f31d6c01d80e516ba00f2087c039023202c41db810e83b702c408c8ad5244e0bfc158840a826b19d423384cb0b7504662068407023220aa087c0390f0e1d6c2128acd097a2b7c1fb840b10561dfc685883110660bbc14b8607082649d43618fdb07ad02c63ad8449007901ee2ce882b09fa2f7201cc0390c6602c401c807b046a489a03dc0b10072109403d824f16220564087407b80f600e6058813515822aac01c838b065605840fb8f03019e2a1c57b413580720584781842501622c44127820f026a0ee4087c10f0ff104d61698039884a02c45558b1b162228744088ad519b60e0c4e289cd186630dc4a6897300722b0491381df0406270492090230c0a2ca41fe8a7f227e1cd423a8461064a15e409a92a70abd04d64e08135083615e403185cd0c163f640fc8502807310940588b1115562b5466d824f0c2200e4087cb29139626344e289931636474c5918715254e47549158c0505ca067423181db12a500e6058842500722c42058c2f901620e2c0b0832b080e1094151810f1632398420983c706e6078e17690da821f1094058816103ee0be4151832b1486043c16384010b16088c0f1842a858f02c419582a30716088c13085c284471094058840702c20a8c11182c7078e104c17c81f7138e047458742a385f202c40b08f03084a083c2e28b0b1efa0ee458b8b190656101c4bd8161041e12dc151810f1e06364c25085ef02061de42859183103a164a2e2c2f901623c0c0b0820f077205846dd840703ee142c3948d248b17271c57243b9a1da43a4048824308264b4c64591a085f302c431983b8852b0be414a86b289db13b445e8d70877302c40b08407084a0ee401e851187160cac27688bd034248d486d44ed8cf6290c950851122950ee605882d39e0605840b4c20f05a5043e20d929081631094058810f077205a47be8b19046a2b840ef8159162e03f431684a18ff2364c4e585ef131a48c42c741698772043c058842502d2077c0ac91d3090b03f4316844d9b2617bc78f4169821e02c40b48235243e2b1c8cf86610e560bdc4bf41698772043c058815923a605a4572872b25822b6a1dcc10f01621094140cfa503e316540f84169846a02c2087c07b0161032e1c18aa8816310940588b0b01962c64085cd170c0e182c24240cb8162109430881df0c0a2b82058c42502d20a0405883b7243e077c8cf8fce8163042c2128169050202c48e98d930abe032c2c5410b884a05a414080b10073) (ReplayFast.packedGroup 6 0x2fec4688973102624841118e351a9e2ca4070814502262684473891903563f0c0f3860d10621dfc05f8729046e37ca016c20103be004402982590ffa27145fd825d102a17344c98c371866275c1f583e9005a088c0a2811300c212cc46f8919127a099413685211a4a11d43f6808884db080c0fe8ca504da01a608585fd0eae32d420e829d00d109b61538abf0d1211e42fa858709860a243c98b7e84cb46046f9425d8e5202ac33d879b0a56321212cc00b03be00440298ac5192a2bac3fd89c51866096427d8f510fda476c23a851d0216033c65a857d0af1096600587fb139623444e28c3718662bac512872902162cb439a846115f624dc11fc00b144a00744728235155e013475c82b71f8508de02684ae84472d8c8248ab8840300442698201109a14fc2c885850b12084632890210caa127c2ad81cd091a3ff42bd420180160044269862700a62cc450e922715821fec10189c518662fec61b87211242412459481f90e52205409e84b283f302fc00b92750a9e1382008c0110ff9028e36e92890f36255414f84b521d6190472285888023028c02989c50012004402480b283e31ca405586490f363e2477c8c7c838727344b989c517f6384c2e8872907b502ce24c8ae681470044012c00b00922cc2008c053002200940058abb16362c7c50887fb057635d44e289cb139a2b842e885d50bae2fec4688c2d1616205c1ee83e915e2051407988e7116606fc069808d154a013427283431f85023642681cf04d6028a012c00b163e02ac33d872916361e6c55d82bb15c21c7425c87fb138a2fec7198759002e27344b9894d0dea28443578025161617443058d930c122fcc2da8bd70e9a065429d808c804b2c6c7e2884d0b22034c3208dbd00350046029801101661abc3fd8d75138a17342e88c3317f6002475788170e420f740b88ab915662b0455f879b109a16440698025035216142c48651093e46842ad842c835321346c4864082e335d42eb87fb138a30cc75785d517f624840898919028a239c46589cb11a230dc00140b3801600440298ac5192a13ec3fd85210fda476c33086650cc6271428e8a3f0352002c3fd89c511fa2b140b880b28353002c23e8afa82e3002c1ef907915d502ce005816f144a051407088df120e0bac1f780b3231e0f0c41982e30515053e02e84f509ee13ac34890410fd619943318e9b0b6e22a4059831e81b31d243fd89c517f638cc3a3803f828a239c08989191196272c4688c371866000a008c72900a61abc3fd89c5139630cc5fd8c3711a200b401f8e3301561ccc3a487470012051408988cb11ce243c4d389190006004455c860b17e606ac60f401181b22b02001c2031a9e0c2412e82370022000c3328eb906a10366426879b0cf62acc199841b0152005c38e8353079a0f3c266843d051d00fe00587fb138a30cc61b802d192a036401f81df162a182c07b8bf2807f002c56287fb139623444e289c3029e2bec7408171007e0adc75c8f8682e3002c4e68c2d138a30dc0b8834d02d613947c341718016033c06a8aaf0b3e13e20a7c00b158a13d42788afb1d0245b47c3403f801630dc6198701028a044c33088e71f862bec49b804d003a118401f894281b3002c64a8ac50ff627146198c37005a272c468894d0e5213dc09e80d903be2c5457584610c16364c5f987ef064e2f5c3bf814f165a1c0433d808b0152005c15b871d079a097426684d10456006c7228b76829f182c2fa86f90b5d0366005813d09ee189c57d89370bc603644b082bd068904f60b88173069903660d485e28073073401c40658c16370a02fc04d01b1014e0058acf15b201945a087fb138a272c6198bfb1362014c02f800b15b21cf440b89fd09322b1c7f9813d062e3f7414d8834827b002c24c8ac71fe62b641f2824f02e61cf44fe88050f86070c564405f801627f456c86b109322b1a029c00b15b227f45678065156207c45a0873d0ff627145fd881702e60f744c985cd0f66017c1b281df159a36d42ec833308360d4c1e986ff090205540a7804305562b4c93a80750bc219ec05f8e0900a614242ae405f80162b644fe8acf156207c45a0873d0ff627145fd881702e6272c4d88c330f66189c0f9865d159209840fc805f11ba1e2409e41f9968205cc3fd89cb125a26c439e8127100a13cc2a3888b0a4209643bf8e15096107c65a0873d0ff627145fd881702e61bdc358801f0baa1bfc09ec7fb139623444d889c518660ae418286930f8609942558a6e80cb2b54024800b0ff627145fd8c3315aa2b3c4fe8ad9156204f40ef8acd1b6a2d8c199841b03e235d440b8e130bb60f7437f83d50402053c0328ad283e3002c56c8729015619ec3cd80bf0152061c77e8352827b002c55887fb139624b446889c517f630cc56a8acf13fa2b64313813d1aea205c2e6817315923a040f881f304222a6c0fc86931d7211f415a84b2842321341ca81cf0b3e44a410a80f9003507e60b982b90d1220147b041f382e61a3c52782b9096507c60058ac902e6189c3fd89cb11a227f456c85d51a7e2a6c026832901b1078e18a801a827b002c56a8ab115b21ca4055867b1d0204f20d9c153036504f6564859101a634fc16f813d1536006c247804d0a4e477a06cc9cd185a03cc08988b3112206fc06c41db87d208145a64191846a2a9208ad0670229)) (q (ReplayFast.packedGroup 6 0x166a02fc00b00a6004456887fb156227146198fed1736365c060859105be1e7c55889fd0c4e0044426825b1d022b247968d3f1536017c0af8cb523ce01d2060c0530022189c06080ab1b761fec51589c513f21c8455f40c1815600445688ad3156235b43fd900b106203044e2822f045a30cc5fd8993176a274c40b8b7f10660ecc3bb408180162cb45938d590e6a2efc51288d1131a0f4422d823f1081014e0058011164e197c5628ad90ff613ec4e289cb186630dc4c690b320be02040298b3100a23d3c5e682d91061014e0058ad9158a2c9c64a8bbf09ea1bd43d9805315d611d43948591046a0b7c3cf808b09760dac6154053801628940298f330e0102060058b270cbe417c859918d106220cc0ce918f0f4d01fe0058aeb144a08fc0a7846080a70f8444440118022014c03f81d7022e093c09380db02f62c2c50887fb138a272c5fd800913620b9c71a8ae11fba2bc42a59001010235d468785d90e2105ee029801103ae045c093824f0e7a1fec4e28c3317f6002493c819102f6126456d41918e7a072a06dc00b0f6645e406d8b0b1efa17fa06dc00b0f6645e45a087fb03f217644e285db18662fec004927905ce3f74030893d0be6036a093c127022e075c02987fb138a00240c84127801601fc100867b0c4e045c12781d700221ecc029873d16821fec4e289cb18662fec4d8927905ce205c0f983eb024e2014271888b0f861dfc3c5878906020c2c52988e105ae132c0f386cb031a02bc00d8421048d0806313811703ae01fc00887b300a607e45088f7d00161ecc8bc87fb1aea335c4e284ef17f60b9c093917c83f3002c3d991790ff62714619800924f21c8406d411783ae01fc00887b300a612f43fd89c5139627345fd89b112e60b9c0fc8215022e2aec5858ae11c6a3f74578854b1dee020440a85d9040242d2040c7290e8642d40c68080822f07e4029801103ae1fec4e28bfb05ce30cc03f873d1682088c7578817024e0fac08980f3123209940bd92c1022e10fc3078456842b002c0fc80530022075c3fd89c517f60b9c4e589b1186601fc3d9917923da052493c8e350bb2044c0308919127a33543fd8fdd138a2fec71a82e7139a25cc4e588d118660f2c2f982031a9e37cc85e82018a96183c52f41f98016075c03f80110f66014c31384d3040219ec0fc82d706ea1674007854f24ea006c38e872721960a746b541f9801619ec31387fb138a2fec17387b3097a07e45088ae103ca0ce493a80810e5235d440b812709c608520fcc00b0cf6189c3fd89c517f60b9c61987b3097a1cf45a08eaf102e049c27184ef2092335c559877f03f20ce410aca530efa132c5b08c348403002c3fd89c517f60b9c61987b322f245f40a4927907d6049c40284f319ae0a9c7be41d780fe00443fd89c51866264c0bc81ef0016004458f87fb03ae01fc4e28c33132605e433d89cb125a1ecc64a91a704c208d40058afb158a0aa47288e9483af01fc00584d30c4e09bc2cd417980162c7c3d98b2d22d6257453b8d171cc20b8428b8a23033a21ea051c00b15f501fe008805300fe028c0bc81d7161617443058d7f15e1075e39e8b410ff617444e28bfb039712648dd41798ff61bdc0c289c518662fec71982e703961cf4757801f02f21c84070810b1571072e3fd89cd12e627140c28a11161603cc2e8860b1b26097c21f87b5227505e600f80888147002c03f80110f662c543fd8d930dee272c608878b125a2cb40f7800b162a182c3d986af158a2bec6a592a90592174c0c9893b089501fe02987fb138a028c004807f02f2064624c8ae082f301fc00880a300a61fec4e280091866189c39e8eaf0e4207bc06dc49915c901fe05180110f66014c13080db00221ecc13080a300a61fec578807f02f106163a185d51ae905e650889cb136227145fd87b316323df48be8d171cc21cbc08d8613182a165a06dc7fb138a2fec1738c330dee189c39e8b4101123abc2ea872101b601fe33d80d30b2201fa085c9330ff627146198eaf139623444a682031456353c49b87eb0fda1b2c0c281e681b71fec4e28bfb1c6630cc75780e11266272c468894d157e0a9c1018a2b08f2353c3f587ed0d96131485e81790a39028e00887fb016607bc05140c58c821612059c00b163e27144c98c33165a29dc68b85ad03ad028e0058b1f00221ecc3fd89c51866014c1308ac51b1a2cb4005867b0c4e09bc069807fa44619ec16f927500fd02263fd89c517f60b9c71989cb136230cc37b873d16823abc2ea814501e6044c4738947123215346f9888b0f86080c1834081877a3a82034c5910145009600b85fc802300440128052805b042c3ab8cb5217615f40e480da804b012401287fb138a002405940118022014c0168b1b157602240ef8ae100162c7c58d80bf161628443fd8d75138a272c4e685cd0bb2176c5fd88d1185a205c1f4814511ce2bc40348b1901360204100830906863ae40c8409b80162c7c3fd89c517f6205c1f489931aea176c2ec8a110bea031404d81cb216908060c984e5032102fe394810b015502260058abb163e284431384d3109a2bc43ff82bb138a2b845fd80891aea205c1ee83e907d6049c40284f322da2a940e79021042a09ac17e40898e5207e4055402d8016004402986af040200b45988a1d244e2b0458887fb040627144e589cd1866) (ReplayFast.packedGroup 6 0x2efc920845f05d501963fd89c500122b7c32f8c3317f605bc4e5898d11a201941f58e3319c2019c2e68c2b0bf901960048adf08360c848598b9b0f661c640898145031a0074473879f08b20c246cd8101253a0dec2ef8ab8807f014c001800f0ff627146198bfb002224346148acd007e3d942ed8ac7029220641ee806500ce0d4a01fcacd0cbe1fec4e28c3317f605bc4e5898d0e32183c7178831158e35b40058b9b0dfe33842e681870bfa019c615400380a62f7c01f8011001e2b445868a1517f62d8c4908e350226246407088a501e6268c47188c703060024571894d186e30cc3d987fb139a30b40018abd01020e4c20d8235041a2a9c94e845901e2159c05a88eb02220f740da83688103182c6c990a70aca17445eb87990a32020c0a040038ff6272c4688002807f00440078ad1161a28543d987fb138a270c5fd800916c638d44908ae301e6038408989a3007e2af404080b9129e19746dd86cb00ce02bc3038377055e0f32057c8311fa21dfc05782d70e4e0ddc14e85ee8173285400e84590726106c10640818c16429c2e881ab0d1500fe3fd89c517f62d8c4908e35007d014e005800f00222b64029808100162c9c1c98363182e08ac80582a5231902060058aeb00162c9c3fd865f1396263482f90b3162a38bc04388df033627146198c3700fe1fbc845824f139a30b44c988fd0f6601ac37a80811f7e180c145848f08ca35742b38aaf016a02f405c88eb02220f0c1ee81b508260da2040c563018101ae0058b2720be098c46481c1127a2cb48c68e0b00d501fe0058b270ff62714619865f1daa2bac1c9841b041a2a5c1b18c170456040c805801b0efe463402ec4a508ea499459e405380160044593800f0ff6272c4c690b30cbe417c46889c5129a30dc6198b1515b228943d98ac5192a13ec0ef917123c21ca427a84610102014c03383cd0b1a14ba029c00b144a13d423083270fde182c5f985af08ba01fc420400f80160044029805d001e365c005810b0c4e1fec4e28c33121a1c840049105139626340648b2901de134c0b5c53f0bfa167414e841d05ae0abc093c339235903be0058009220a2fec4908c33121a38cc07787188217002c31387fb138a30cc4868721001244145fd8921139626c41278b2316421cf45a0881702e6042c25981f3100a138c32e888b0f861dfc1858a5311c20b5c26586cb16c2366c057410b80162c8c5a087fb138a2fec39e881702e600248828921186624344e589b1049e06140a280f311ce0c2c3dd843f01df0634309817d211a12ea007c00f0216014c02e80110ff62714619890d01de197c3fd89c518662fec0b789cb131a417c4e68c2d063a213409e81271c66171c0c681930c261e7c41a8413033205ac0a79173079e156c14e90bb18e105ae2c88cb3109a2a74088839301b2033c10684690aed049e09e87fb0cbe272c4c6905f139a30b44e28ac7024e2a6c0a7816b02e2171a0b7c749102e0ae4347416b8b22175c67083dd02de05ac0d4811101e216220b8c31d109a06343cf8079079d04f63fd89cb131a271403183e71eed018e5fd89170cbe417c5cd85c70a02280a007c10b00a60c74426805d00222b443fd89c50012018c57184d303ca019c3cf8593001e36542a482af07d9018e02e801115a2042c029800915c6049c5538bfb1c66248461b8a1515e616440a7813d02e220542ea80e10d96018c92041718e8e1a1c07092410d9504f60048ae318662854682813d0225053e2c88cb50bf607341fa81a90fa904f60938c33142a04f44a782530b4d04f650a801d126e018e0fb8062824f213409340c58b220ccc25b80c4824f10bc23590ba821701740558591021635d43fd85cd03d22712085c05d002228545688b210ff62714313872081df134c29f85ed0111036e18e839317d60364839825103ee26fc8e58b8a81b316442c286410a2a3d52060c00b186e30cc32f8a250382098c4cf801d129e422c2d381fd01de2e2a044c5910b7d0176005801115b2014c0058627164e1fec4e5898d0112164402e8b311e9e316c05dd2c510610176005859115f6036c00587b30dea2c9c32f87fb1396263482f90b3138a30dc619805d17161a4449b872909ea02ec0c686130216045c41a827104ce105c1b18aea8177002c51281c104c6267c00e80c080bb002c3d986f5129a30cc593865f144a07dc0fe810b0336098c06c88ab0b4e017423e8a4f129e3b5405d84eb0d19042e005831d109a184c41a82f50726018c209875703010366005820503fa30cc593865f144a0704131899f0b4e1d3c4a7860100390306845874e8113002c3fd89cb131a46341e88831091e181c137858480bf096c08b40538022189c02980c10dea017c3fd89c518662fec61b890d01b202240648ac104062efc23a89cb131a164408584d30ae1042e005859101922b046198203177e11d432f8a2b0e5200248828bfb124224347198719031a184c0be822509760c34968408992422c8c55e873d1682080c824813d0966038437b810b0111036600887fb138a2fec4908c33121a272c4c68627109a036432f905f1736049c12d81170e5232d46ba8b8b102e057c25981fd067e1fda093c59117f624840c681c70c3e171c32a8e3309a5045e426879f0fbe1f842ac81e281b316443d987fb138a30cc4868abd01b603640b840db89a6)))) (q (q (q (ReplayFast.packedGroup 6 0x20d420983b480530ccc94e84b720ed007600183a304f200a4174801d001a0e6c0af8003067609e405a80df13b62604409813180920e9206fc00304f20cec05a87c5073a2d8c67f8e351c2605142e688e70262420c4c2886b069e1ecc0018049046a0e9406f8312826307dc10183a50dba04c4120823d0bde164c2ce81af02aa45120afc00303290076001827900520ba41d1833b016a06a400785d10c16064470989db13aa076c4c0834f05d21e6c37a87b3016a0e7441a81ab0fd61a3c00e820302be0e946fb8cb51e2106ae48988f10d1500764c08d050d1e1a3408981fd08f2169c00e87f083230e8c05a85d10f3619ec13c8729032202a438e83a50972080c1a983dd16f220643f790148353000c13c802905d2065611481938092077a0c8c31d0dba07c2005c00b0589063600582fa830f002c2d14183801617220c0c00b1e2505f6005910482f7002c0c34175801609ba0b8c00b1e9d058e005916082c3002c9544141801634f209bc00b23b1049e00584fe8243002c6cb411d8016358208ac00b22e1042e005918c81e3002c1fc40ef801645e206ec00b234d0356005908e8193002c51240c180162cb205cc00b06c902d60058354815f002c56c409b80162aba04bc00b1661022e0058b268107002c58a408180162c7a03fc00b158901e60058aea8053002c1d1833b06aa0e74357865f005200341cd80270f8a01e403f89db13ba26044c5899715061a3c5bf911f2166081c418407f9b261f145b18cff1c6a17340798d830c0e1834307859d056612e44198b7f05ca04844ca40798cbe0c8c00483e317a626246a0905f19da42cc71781fd12a500a6005865f07460cec1aa86f500f20ec4007860b00fe384c6c989db13aa27843ca8797106a26040ed868f0d1a07f4014808b010100a600583551c262754489839d09ce11ec94582cb0aca0654014408180160d541ce81130b4e020a03fc00b0746182c1d886f50cbe0d541ce807f13b627544f0898b20be42cc41a808101171e9c005835507d617440db813702ea03540b040818c1620d448987470e9217440308053127a0acc0ca80af075d01fe00583550e520e8c2e886af10320f7420d8333046a0d4c70483d31c060a741b4824d06f64404080879f0b96006a03cc00b0cbe0cec1aa839d04520c8c00483e31312417c8598e2f04c6021c159889111be01e403f8817081235044ed89d5175e1fc447d8f8b02c61dea03fc3e306461d240298e350bb627541df8b7911f6058c3e6407980160d5419d822907c60e7400f8053102e10246a089db01a208144c0852c80a71d24167401f87c60c8c2ed80d5077d000e0018acf0022007c0058b17163633c403c8b0b179a2c7c3fd8831033a181c0028b19082627140048ae117f60b9c4e5898d0b22014c0c28e330dee42d417288610d75014e269805309c20b5c157829d024d01e60058bcd163e1fec418819d138a2fec17389cb131a26c45088c051c6a062485a8067822630541728923022901960058b1f1c262c2a029c4d30b39007e005805300062c7c008801f22ae36ec58c80ab0ff620c46ba89c50b4a1a5200fc00b003e000c58f8011159e1fec4e2800915c201760a7859105be1e7c045814f0b220b7c25d811700f2096a029c01f002200fe269884d0b22022429f86550ca240840e6855918da128c858857a803f000c00f8b0a806b182c0e1401f8016000c58f87b300222c5c5678a110ff627144e68bfb12e638d400f8e130c12382c3a684f103c1007e0058003163e00443fd8acf138a0024570800f00162c7c8ab8b19015620c4307809a801f02e403383cc8007002c0078011000635846cb87fb138a2fec4c98035164e2c8c004873d1682007c88288170b9a0f742408b210bfa026423b40358016003c00180110ff6272c4c690b30cbe417c6cb8d61006a341c41888330c1e00fc1d887a6807f002c007801100061fec4e5898d0cbe417c8598d611b2e00d468388310c1e066c6c986b722e2093c08e807e806b002c3fd89cb131a42cc32f905f138a30cc4868bfb1ac22e6c00489211c6a032488287190ff6183c9158333106a2714619890d139a25cc616823521c621943758ff90b9a174402682ad0bf9000e0298003007e1fec4e280090cbe30cc5fd816f002224344e689731386272c4c6894d186e003c5cd905f2166017471a871902260514030818301c2183c0c988911192248c46f893d106220d46c1828d0efe104c0ca8065010200d40578fbf012e08cc0558dd9176a11947c28496815f158c2e884c50b69025e41a84131f7e019c05c8233217637641ea84650fe602bc45c403595ca00d455940818fde1474040877a806b0e4c106846d08b2131401a85d10b6900d60058681063a14ac16b8e87006a1d5c0c08727098e3a248154065801e1fec00889c51866243432f8bfb02de00245cd89c31396263482f90b300ba38d438c860f0326044c46489cd12e61ecc4a7801d0106019412781dd1bb2124c04b863680cb0c8441a8413121a1ecc03280b500ce4a4c05cc58d0eae14ba05ac0ab14560712041c5d1075d0196089801d0642329479889370dd62a7202ec7fb139626344e190b3138a2e6c004865f18662fec0b78c370e422b7c587806501ba253c38c814501c2063446f879f051a046420d808115720e4c03c820d00ba006a040c203110e) (ReplayFast.packedGroup 6 0x1dd47e2884d0cea1e7c6ea855900360a4438f40e38b2202d41f1832305d2371c2b88fc1127e033c24584a309ba0d1c07188ef11d223b41cd800d004e265c4ed86670a6e1c142d4881a818f008400b80f70206031c05740d79f8a0c6c2fd87750c421fa472a863b0946383a063c84d00f216442fd8fc50eea04541ee80d70dc63a0403f918f106620d469f877f0c0e37547078559018d035e18d80d6822b17ec3ba85910ff6271447e8323184a033c2bb81170d2e1b8c03f918f10660eec3bf90130215040e07b85cd0042005c34287b3022a27f45688ac7159235d467081030e520f941f38ad30e9a21343cf84f509e2318c5588fc522da375454d863b1e3d045607b81150041047e2fd8b84822f21342fd8fc50aee1dd418d87e91caa18ec6368584822b21342e680170bf63f143fd8ce10eea0c6c1ee81150f3e089c8b98ca908a5045608f80cc82071fec6ba8ce113960f9c4c6928d03a903de0108017109a16442b8893f18da0a142c240e38ea61e7c39190c323e900fe010803f002e1b543398c870a7e04e445e8151038e040c6f781b2808f2134371831d0162011a066c9c5139600244c68ae3156603161ab8ae4807f00fc01040478ea6045a010c047018a005c01083a30c1601240ef80e30736364c3c88793106a10d409c40c5802e011c010804903be03341144047808e005c01080c50092077c36a867301ee321c43b8491091206e207bc673188e2b7a062c0470042005c02481df019a2b7a023c0c501ee182c00b80210ffa272c49688310efe0124740807f0146225436a8673190e3b9c8ff8f09091e21d403a92ed196211d47d4809b0b2a07240748047025503de0628021002e01240ef8079019b1b543398151057d031600b8021018a077c3fe80570daa19cc09c910302a2040c2a980e51bde162479b81530ada0332071c66b13ce3d32062c049004102361ab8a9880d34a740148037076a10c485d84d50936121c239403b8726106c01483cd14ae083201bc41b046a051a017c501202100860178017067600840ef822905d20e8c01d839b004e08a41d18d93002e404420980c4804302341d18229016a38bc1748c0507c60c3c009839b0042199c6c18e0b20223d4c209841513b60ea40e088ed0fe20ed44758459115d004e37186750ea63d7400986210916037c27486070c1615f40a68592805f00dc0ef802f022a020c04587fd13962634602803b00ba030201dc03b001d00be00b802f00d2038c5868b0f15721fec1c389ca81c7005c017801708361ff402b80c58152148c6d540a9846a106c1998dab16d60b0433b8431035e18545bb8e0d0bdd01a60a180168077005c30587530cea2fcc4188fd108261dfc3ac80a9044200ec6f1833907ea0f52017cadf15662b8c3fd89cb131a0d5c57287530cea01a401786ab007603948e3402f8ff6272c46881f71a9e00bc3fa8d6905ae0392017c5d1005d015e5f9860b0ba203da01bc03715a22b3405789fd002e1b8c0468ac70ff227145fd8f65180a38bc94682b300ae02de56980698cea1d4c3108c8480af0bc41d680f2806f01a400b8083063a1b8c1c9808d00f2015c24483b503a2013c20988bd172209f45f983a70d460dc42c780371bc9015e04586e3049e3d7402b80c10136199c66d89c51396264c4c68e2f251a01aa02bc59500ae39d48354069802e01a4046c33308360e4c3718235041a2a5c23680590c4238e43ba83f506d2380c1eb4069863a1b8c3fd89c5139600244c68ae315be301402e8ae50cea1d4c7ae80130c42122c274929509821e7c0ec405da022360c0a58cec80a7031420d802909360ed2022c045007d00f620d8d64802f000c00e8627067609e405a839d002e00341cd80e30e4226b401e8397048a345c73087bb1116144c0ce82db0ad2079c1a788e10e5e0c2c079820307d6350201ec00306760e7400e862704f202d41cd8721119a003407187b30032034c0228053045201241d2820310260d3c6a0898307ba0fac4ee808d19fe0c4c2ea803c80a7000c19d8279016a0f8c6a0820302610116426859109a614fc2df82110089006619d839d0c4e02d41cd8721131216441748bd1258a360a00bc003002e03c483c81ef0755005e00c801d0b22000c19d8279109a06540298229029e017433d879b002d017613c81ab00a71bd405a839d07c6014c6a082e9040601a41d240538cbe0c8c00483e31ea626246a089db13aa417c859820503fa26043f888fb031e293c09f4019803a1644001833b04f202d41ce87290e7a0e5c426819500ba01a433d879b074a00641148017802e02a43ac8641079e0d4c7e284430ca900661018009003202dc46685d7106a20cc61380530c263e4c159405d803a000c05a82790e7a0e5c0ca87470e921bd419d82e90cbe06a402e833b016a0e7411483c5064600644ed89d503fa1fc447d813f8ac604fa0d4c27905d202d439e83970e8e1d241ce85d700a606a40d5c05d045106a632f80091312417c859850114060aca0cac84d0b22134c29f800f0caa164c9738588831f0c8c66385a7066a34720afc92116c638d4079401d800602d413c801d072e1cf405c80f107460cec0af8229031e0e941018d4107ba064620d8333046a0d4c1e98e030086114a0c7c279074603c40af84990451057e05a83970e7a002461189ad074a07bc122818e81bf)) (q (ReplayFast.packedGroup 6 0x2c3c5fd89b111a20b9c0c883dd217633842e683190dee38cc3d38c1505ca15cc0424037804600cc00783b70006077c00680b9006e4af425f805703220f744eb8729015100de1db87fb0f0a2f344e289cb139a20c45fd89b1131a30b4307860d05ce38d40c4800100ce1e9a019c00f076e000c0ef800d16462b043fd89cb131a0d5c5948675005b00346d5922680470034007802307062aac8718aa7154627d43c2802d0f7a11ba016caa31b2600a2011c00d005a000c1c980b9006e2c343fd8005179a2714587841300120ed456f8333005200ec019887d004500de0168003001e00dc25f800700ae00a457140378006093c3fd8785179a27144e58d93106200244d88029065e2b6a016c003001e00345888aab19b6001c02b8ae70053106c01483b509aa328a015c23501b9005657382bb1581003e00781df020a046411a800d001e077c9138d430f0a2f3441884130c1a183c83882d50f4d003e00a800f159a2b440068ad513fa08d43de8ac6801f005411a800e802b093c009c0a30116003404b80830ff205840b181810882272a007c013001e003407e862d002a21442268b0d161e0014588401581fa19d43fc89c500120054010c05715bd005600680391b96039a009c00d0ff227140098009046a05f2009c00d023a05c4242400f802608d4127800d001e020c04580c100f2025c3fd8667179a27144e58415082e264c4c6806a8027004c11a800e8027007400681710116030c04b8bcd1062104c30383b501fa14e42c7400f849e00343fd89c5139600244d88ae715be2b8c56d8bcd065e312a006c00f001a008400a81290026006689b85e90675004e010800d001e0054426837d039e44a42cf846b1d0204cc07c80e90f46006c03a85590636375432d8e9f2569003e0078021001a0124094833b06fe0c4c0c980ec801f0084006804905ee2b340578129070a0edc1be81df158e067c1b190d10f42092407a867d093a47fc56787f9138a0104619802d09aa02fc5b682a6801b0034009833b00420df4426810706260dfc1d2831d016200ac174827900420df4083833b06260dfc1d280b5003200841be810700a611bc0048989009e003a009c00d00420df44268107076e0c7400980af15a200dc3718047021a35b4027909f1c9e1ec403a87f90e5207342144037815e27f4010837d020e0edc0228acf00a611bc3fc89c513962fec4c68063006b0f9c253402b81ee1b8c2b584ba80270084006837d020e0edc02980a4801f213418e80b10f3e0364247825118ae08ac06d8275130626fc4ee8fc90e45003600783a305d200dc015800d0c160cec010831306fe0e944188013004d0036010833b06260dfc1d283a300d211bc05a8e2f180a0f8c191831300260e6c006804f0cce404440b8b91082610544ed81f7076a098c47687f10696116406888ac805700dc00782e90676008401a8105074608d4114802b17e6093c20a8417071230140f388f4806b0df411a80350452029c0154037801e0e8c174833b016a00841be82790cbe00fc189837f074a00dc30580df069e30142948095066600a41b18033013a03541cd40958c1602d42e8831306760e7423783c517e60c8c1f18a5b13b6105420b81bb021223b40f380e1040a0d2a01bc33b00420c4c1bf83a507460e7405a834f012a08a420d8029006e0ed41d384d5217616342ce40958cbe3014191800907c626248598e2f0566066c46c815f13b6275447687f111f63efc30189530e9633b406880bd06960814909403f86fa041407e8f1f0b2a35741d48531007e16ac04a81a5036204b47118f1706f23bbc76780e9066607b41278251030e027403982391f3e0e6a01fcf1f0bde00d607e8235032e08a2007c021001e00fc1db86e3063a02dc06b80af006a2b3206bc0d7016f003c01f80e3016e2b4207bc23b02fd00e601c85ef0b1d02de01083b7063a1b8c1be804f04fa1fe411589cb131a33b405b40e38042003c01f83b701c601a620d806881c702940104035806a1fe2053c66f063a1b8c07e85ef0b1e038c45e85330936149407287e30eea053405340e381fa17bc2c78251063a1b8c1da8eef0936167400d829302ce03ea007c00f01c627f40578acd02f6182c64683a081c7003c06bc021007e0edc1be838315462a9c30580a5066600cc20d8029076a360c55480d58d021e7c26b8d8f07ea00da052c1831921003e05289fd159e02bc5238acd15a21fe44e289cb18662fec4c6816f180a031c563805d001e2b4a063cbfb1eca38bc38c40a5807e00841c18aa501362a9c32f87f9138a062c0c1800f015500fe010837d01fa3c7c11a80a51aba14c445e8f1701ca056c01c85ef0a0a006c0c3831d01aa34ba01cc62d032e0bdc5634033884e00ca010c0170072008409c8591109a1b5433981c70c3e19542c48fc5023e06b45b74039807e008401c861f038e21342c882c30caa368c7914039807e008442680170b220db401c85fb1f8a1dd418d80c71b5a18fc3279173027607aa063c84d039e4ad413584530036190421940398b220db4426893f1f8215d400d8b6109460c54092803912cd00fe01f80210b220b7a01fc0c7045200844268017007e0cec1a780b5001226241f1832305d2038c2e680d70dc60e9407b839b001a009c333878f04d22f444c8881b092620e44ed84170fe215941c740f78bf6) (ReplayFast.packedGroup 6 0xe7405a800f06260044114801f001226b421c921503123fcc388401180520072007c003001a0e5c1748785020a0ea44184007869e0a840a1839a8007001c057800306fa003c17b400380060034003801501ba0284008400b882e280a003c00d0016000c003837d001e0bdc1db82350026147c563400f8006002c2cc8beb0486164406982df117a006c106846d0622127c839858520fa16f4323844e800f000c008800b0b32003c009800713fa2ac43fd89c513962fec4d880230d620614563814313fa00347d791af026e23742eb86fe800f00ac001800b0022004c00785990b22034c16f88bd0ff6006c4e289cd05aa092c5fd8009185a0b9c719802d006600040038613030a03cc3fd89cd185a16443398627000e20c441a8d17004a1dfc7fc80cf0d9e01346e3807d0aee1a745598abf0bf60fcc03b4033801a281456d80070286184c8bd8830805b27d454e80070286184c928402b8006002c00880130045009645987fb139a30b40df8831106a04440cc843e804714fc00684d305a2371a009c5990c71003e00180110b3200340509226801700340058097010602bc007809b19b63f744e68c2d139624b44d8800307060044357859900fe028c0b0804d20023dd449281c10c1e016a007c00b000600340ac802a8017002c0ef800f05ee411c1db400f8016077c006801313fa2b3456a8ac715621fec4e289cb139a2fec4d889731fba08d454d8ac90a9601344ef8ef705ba150c307800e80271ff44e68c2d00460004006800b139624b44d889c517f6000c008868503be00b4173801302322bbc56f8ab9009a0094719818500c203cc0a1891d161e3e9471b8e610236345c1818568804b002c0ef8adf001a02e4001819107ba338471288170b9a2c3c39480248027008c01689cd185a00040058973139626c44e28bfb0006004433981df1b563f741738a9d15662b6c2a58ef70026183c2a1402d80060044339800b0059008e00581df0ffe272c4d889c517f6041400682350232489c5598a0115b6152c22b8ef70c1e004a005c00d000600541be849902b207bc59c846f019603bc3fc89c518662fec004800b24f245f48dd8ad50bb23f741ac8e60802b000c2cc801080270b9c71a800f9fba0acc7b780f2800f1bdc0c288088007001c006808b015e004c04d83830ff605c441880330762272c4c68003001e005448d805d0286030200ac1711066104c0ce89cb131a022c01f8015004500ce0038033001a0372011c3b11396263404b8023011500ce0198007015e004c04d8383001a025c04587fb138a30dc03c8cef139a30b44e5898d125a26c40018685001e05c4418928d10660674303824f0c4e028c02281e7010e22c447088cb037e00ec3ae907a808b032461e90870a3609a4256921509ea1d42009c2350025008e02e802280270034003801301b9008e01180c0802b146c0a0401397d6003a003c013001e001c56882f707062fac5534013802600540068121000a2b4c0a18013158e004c00a89fd008a1ac43fc4045801e004c0068121002a001456986751f62001c313804b076e1fe462589cb136220cc9468413082e0ed436d82d70a1e421c394923c8027001c009803305ed004e003838307020054009800e8077485418587c08027001436085e715c9001e00a800700262b440028ad30286000a011c67508260ec419980230f4e2164394803a807f0ccc0b581a709b2104409a403b872248f400d82af02aa0f32009c0070762000c00a800f001a004c01c805302861fec55e91d31642272c418818d13621bdc30987bb23aa0c0c3d34013800e08d4007800307621a1400a86270ff627145fd82e700a600ec71981850ff6272c4c688d11362271461b8785179a246c41886130f4e08c417286b70fda19a45d480e1121200fc0098a988077003c00380390005001e0018007002a2b44007800515a619d40068fb110621fec4e589b113fa2b1c3588bcd082a105c31386db0a1e421c394923d05ae3212003c015001e001c3fd89c513962fec61b8009136223444c682e717562b8c559803b1c660614079890b0c4e00fe3c28bcd1062184c20c9001045e021429e84a90d7500ee3fd8003001a14fc06686750fea00ec0724007807e005400780070ff606144e28bfb1c661fec4e28c3717562fec17380f311c6272c4c689b10012093c0018685001a00143c28bcd0616074c41884130f82179c1da856908b208c4009403f807e001e0038ae2807f003c29f8003002a00340028bcd03a6104c33a83b500770b5c2ce8377034e136c6b58cbf13d5008e1d882d500da1e9c5d04015801a2c8c56a802305ee1fec4e5898d1582000c00a83b1066601641ab8b28807316442f8403780de1d7c03b4023801a2b5401b83831556008c3fc4037801a2b543fe89c500122b9c019c053001d008e4e28009046a2b9a009c1450226230c019400f80260034011808b012e003c3fc89cb131a02bc04d83830006020c05c817101ba077c6258c051b2601743038191018242ec33a80c3055e15841e483768027093c011801280670824920831e8047003c00680b9004627f40908fb1159a2b4456a8d93000a312c3de8ad30c0e2b1c0148191076e0f7485d8ce10b9a0c62011c0230066077c00783b7001a02e401b8a0d1e8605b45868ab9154620c43fd8005179a181c0ce89c51396))) (q (q (ReplayFast.packedGroup 6 0x1062a482fc806b21342c884d3011224fc6368570800f008c00340159852010400f838513f1004612b9072800f002400a8007006e00743fc89c518662434614801f0041001e00a8007005e1fe44e289cb131a0042010cab9070a2a8a00ac003000e09fc3fc89c5139630a46198bfb131a243400a8021006a007c0318b0c809b000c2ca809320ae141c88e4015800609fc3fc89cb131a00544e2400f800641dc238400780062b8c003827f15661fe44e5898d005a0312003c00306562b7c004837d0ff2271402b8c3317f6001c3fa8e8f0d02003c495400980a2013402e80970ff6017c059800900060cac02d81ef04c1017e004804d00ba025c3fd89c5132630cc02a817880bb000c004838b00b301241cc802a809b0134028c0090ce600aa01cc00301720cac1c5803910ce16342bc810f011d013602c80510ff6271461980ab1aea173402683dd00120174001839f12ea0cac87f80911bc209dc049820f02b90146028805901561ffc4e28c3313ae0f7402ec00311460172028c0090dba016405587fb138a2fec40b83dd00a10176001832b0716378413b81f7019e01748418af115762a1c552405d80060cac57a8aa9150e2afa003c0ab24f2052440b817315ca2b843308a4f000d016e001867b0716170c8818bf1051e04043d2849080b3002402ac5a10005014602a8002809b1fec5fe917c800f001c570816f0dfd012e6c98082808f000c94286ab043a0bba022c003109a0cac1c5847f1d761dd4433848b0bee2e1c2bc850d1496023c26486ab117a0d6c228844f038e078a01fcbeb0c7100e6001838b065601bc20287d31bea34ca014c0290005002600480390077000c1c5803b05de37ac2a0403b800616c45394039806e002200fc007003d00de001827f06560e2c75d88670eea122c30c403385de000c195838b1d7637ac433892b1f7616347e084cf0b020d9a017c00306560e2c75d88670b1a1772016c6750057369c00140298b224a0c872807310cd002e001858d055e048c1e083608013002400580810b221fec01189cb131a022c0b880bb18b1008e42680030b224a0c16f8023117a108430e893f232622042fb821322c9008e001847f0716164494180ff037a01cc11c888105061902005c0030012008c2c882df065600a43fd89c518662434941838b005a1ac40058b17164621bc0158b208017000c3fd800b138a30cc48686b1003a272c4688591027a4a3448d8abb16362a940f3884d08fe23840178413117a20cc30e877f22ae10dc32c402f800603fc1158de9009a2bc2016c003139626342c8928302fa2b8c559835715ca00ae65a805e8053002401487fb138a264c619800306561644941802b02ca12dc01791650033025c00c81788057000c10c820f1f8a120a014c0090b2200ac01487fb138a30cc486802c805f000c1c6859105be0cac25b80930c82006c2fb80710b0a155424d8447066100b63588003005a04f40b28b1a805b000c0b28b228057000c0b2817c80530024011c59109a615d429f82df2306164a004c009011601e404080830cbe1fec4e5898d2166008c04580810052005c085402980060cac8058833004b08ac209842a804701e43fd8e2f139626344e28993049e01ac001838d0656024c75d84b70032364c5f9877f02e2104c65a85b3076900662c685ef0631002600487fb138a272c4c680188043001c585801f8ba2103a00cc0110031007600182951b8900460018c33121a2fec195838b002e02ac6dd81490022205c58b8b0b16320f9c1f2905f0bb200ba00bc0030656005a00cc00306562b8c559835715ca005e7b18e87011e4662004c0030ff62714619890d139626345fd838d06560054010800907ba3c741af8017015636ec0088064802f05a40014015801e004e0018c33121a2fec1c6832b012612dc271858d0bde0c640558dbb0022205c58b8b1907ce0f9482f802e8023000c5fd8c3310de2c84587816f018d003e001838d06562b8404984b710de16342f7831915c900263fd8ce1138a272c2e885d7131a2c3450680631615001e19e8003800e000c004837d001b164406982df117a0a3c00d87f301ca092c24f83790b061612001c003000e003400c83a5002a0022006c00d0012000c5f580108013000c0078009001a001c2cc83a500220062007c003016a00341cb82790e7a00241d1800706760d3c2a5800f00320e9424c81ef045209141f18df8801f0024006800302b20042004c00305d200340788003074602d400683970f0a0cec2e78009000e000c11a801900520e92004c229001201444d6834f10620cbc4194007800e005c050800d000616641d54007801a000c1cb80b5000e03c4174800f0b220db400e83a5003e004c10d839b04aa00e418983b10f0a0d3c02680230b9a35f468b883313b6184c3d388cf0a79008e2c8836d1b8e408c1a940138b2200341cb878500263f146728036803f001c11a800e803b001c00ac053001d004e2c88dc71f82408c19c855107b24a5414b90e4801f1644001800d01e20e5c1748785075620c44198beb0726181c2098585041a126c24488230aed001e0068003003a001c00780a10755003e00e8599000f0034001800f07560ba400e800d00060e5c1d180070169004611a83aa801f000c006839705d20e8c626800305d200341cb834f0746152c12787850676) (ReplayFast.packedGroup 5 0x1f403285f70111002600280570012001c04b80330ff22714619899316ba05e2004c0070116010c01e803109a601040f2807d00ea055c0fb8375024e002400d4043800e00c400580b902c6104c03c804f1c06114c22880150085015e034806700ae014a041c1fb0b4e250a034c069000a019c085802300d700140254069800e00f40038031000a019c0858033002a01f403280390b1a01ac2678c010b39019e0488052808300cc2a280410b25001602980050932001a031c67b006601f40474057800e00c400580330dba005403e806500c60c74033806900ae021c5b0884d0eda0bca002c00500a700f4003401f803e2ae201ec031007a290c0384009883a0a7403c4005812a014c0488dbb00122c6c58b80051631002600a800700660022029c007063a00c420d8053010502560558091800e00c400a80911b55000e0ae8002812714d400140918afe000a047ce730005022614c8002810f068c001408581fe000a041c3c7000501fe0d0800280fb137c001407b90ce000a03cc95b000501de13b800280eb07fc00140719bc2000a037ca4b000501b61cc800280d7023c001406992ea000a033c17700050196049800280c72a4c001406190de000a02fc3fb000501767cc800280b7381c001405997e2000a028c38b0005013e5a38002808f0cac001403f86ba000a01cc35f000500ce196800280630fc40014021843e000a00cc217000500561c680028027272c4c6800707622ad4579835715e9002e11a80068013000c5b390a91a49001e001800906fa0cac75d800b10ce01cc354800b0012004c00c8007000600841be832b1d76219c24580310ff20054016858d0af2292c019803900a2092404c81f48017004c004800b0033000c009800906fa3a040758595025d004e00980590005004e001803f1bea100c20283dd14e6004c31380071496122c00c80470e522d9c0ba403f8006001c009803f0656024c2fb82cd009e09ec04f40138006004c02cc32b21da43fc20988330efe43dc37e4019800629cc525848b0472011a009c013000e00ea009c00702fa04743fc8c29138a30cc486805913962634001832b096e264c61980930026006202cc60b003e060202bc7a10aae1f8a028c003065601ea003c0070012000c1be80588017002c018c07f070a026a005c0030ff22714028832b06fa21bc00b8643157d001e0118003000e0024018809b070a01fc04580830ff2272c4c689c5132609fc040865f216601e4717806b18660cac1be809300e61d5c00584b71b26003c3bf84cd21a500c601f8007003a000c041808b04fe1fe404083371396104c4c68bf30061014655d83851549)) (q (ReplayFast.packedGroup 4 0x16003800500a201b401540078092001601b80230012001c0058001074a0e8c1748005003a0c4a002cd930002000c114860b0ba209e43ca800f0e921d1c41a8005000614041ac81bb1ae5003e0008003000a1e5c3ca82790c16174432f8e1313b627544c089131c5e20d45c5820b0106098a005c001000e0e8c305800b000217aa005c04700ca1d5c0398015063a013425b800f0f3a133439180ad0021001e01a8007001308d4018841b06a61db401e4007800208a4003800100060ba413c8051008e005c1cd802700c2262485680252021001e02380650b1a12dc2f78273001d0016000839c800702d4000c009000a000400180068003002c0008005000e00c420d805f008a01dc3ba804b00de1dfc049810a801700bc002400180160002001c41b0005002e002800706fa00cc018803900de36aa000c0010013001c05080048007002c00380330062016c028805f00ee0164042803f001201ec354806f21ae006403f800301723a12004c07300420172000c7fb000a006c00589cd185a0004014800700b600240188c29006600bc038805100ee007c0fb80cf150e004a00dc02d000900264e5898d0016001c1d88aa7011a2aa2002c009000a015c04b80530102001c031807513e60302004c0050012015c003817100d6189c0ba803d0066) (ReplayFast.packedGroup 2 0x2c0008005002209140048001001e000c0038051001a0e8c4b2834e802300bc00580090002001400380110006014413c8047048a00341d1834f0a96222c03089ac8023002c000839a801f002c00180050002086a005c05500130004002803b01e1001e0028001072d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471943 : (runProg 6 (evenMask 217) (s2471943,get4 s2471943 0) p2471943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h52 h58 h59 h61 h63 h64 h91 h96 h100 h106 h107 h122 h125 h127 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2471943 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3911,Z858,Z858⟩,Z1517,(R u106 Z2372 106)⟩,⟨⟨(R u7 Z295 7),Z3386,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4001,Z1004,Z1004⟩,(R Z1717 u42 42),(R u121 Z2531 121)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3595,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1163,Z4134,Z1163,Z1163⟩,(R u70 Z1941 70),Z2712⟩,⟨⟨(R u70 Z673 70),Z3778,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u107 Z2205 107),Z2807⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3933,Z892,Z892⟩,(R u96 (R u91 Z1565 91) 96),(R u107 Z2419 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3437,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4023,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u107 Z1789 107),Z2583⟩,⟨⟨Z560,Z3644,Z560,Z560⟩,⟨Z1216,Z4153,Z1216,Z1216⟩,Z1979,Z2749⟩,⟨⟨(R u71 Z717 71),Z3818,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1413 96),(R u106 Z2265 106),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3304,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,(R Z3955 u100 100),Z931,Z931⟩,(R u96 Z1626 96),Z2466⟩,⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4044,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1869,Z2624⟩,⟨⟨(R Z601 u5 5),Z3677,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1280,Z2017,Z2766⟩,⟨⟨(R u96 Z768 96),Z3854,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1453 u61 61),Z2317,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3328,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z975 u52 52),Z3975,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1650 1),(R u57 Z2493 57)⟩,⟨⟨Z453,Z3545,Z453,Z453⟩,⟨(R u7 Z1124 7),Z4083,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1902 u69 69),Z2684⟩,⟨⟨(R u6 Z635 6),Z3745,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1319 u122 122),(R Z2063 u100 100),Z2787⟩,⟨⟨Z814,Z3879,Z814,Z814⟩,Z1487,(R Z2354 u42 42),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3100 u122 122) u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z868,Z3921,Z868,Z868⟩,(R u96 Z1522 96),Z2384⟩,⟨⟨(R u71 Z301 71),Z3403,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z4005,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u106 Z1727 106),Z2551⟩,⟨⟨Z539,Z3606,Z539,Z539⟩,⟨(R Z1187 u32 32),Z4138,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1950 70),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3786,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1400 u27 27) u32 32),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z35,(R (R Z3207 u122 122) u125 125),Z35,Z35⟩,⟨Z897,Z3939,Z897,Z897⟩,(R u96 Z1614 96),Z2437⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z4027,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1806,(R Z2591 u122 122)⟩,⟨⟨Z574,Z3653,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4158,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1994 71),Z2753⟩,⟨⟨(R u71 Z726 71),Z3825,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1418 96),Z2281,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z3308 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z939 91),Z3963,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1630 96),Z2472⟩,⟨⟨(R u65 Z408 65),Z3501,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1097 70),(R Z4051 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1879,Z2636⟩,⟨⟨Z610,Z3694,Z610,Z610⟩,(R Z1293 u58 58),Z2025,Z2771⟩,⟨⟨(R u96 Z777 96),Z3861,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1462,(R (R Z2327 u105 105) u125 125),Z2889⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3337,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z3981,Z984,Z984⟩,(R u65 Z1670 65),(R u57 Z2502 57)⟩,⟨⟨(R u106 Z460 106),Z3563,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1130 7),Z4087,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1914 6),(R Z2694 u100 100)⟩,⟨⟨(R u6 Z644 6),Z3750,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1350 91),(R u106 Z2154 106),Z2792⟩,⟨⟨(R u65 Z828 65),Z3897,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,Z2358,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3158,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3925,Z875,Z875⟩,Z1532,(R u63 Z2396 63)⟩,⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4009,Z1034,Z1034⟩,Z1747,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3613,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u96 Z1194 96),Z4143,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u7 Z1965 7),Z2730⟩,⟨⟨(R u7 Z694 7),Z3801,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1405 91),(R u107 (R u106 Z2250 106) 107),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3943,Z911,Z911⟩,(R u96 Z1618 96),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3469,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4032,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1822 u52 52),Z2607⟩,⟨⟨Z578,Z3660,Z578,Z578⟩,⟨(R u121 Z1252 121),Z4163,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2002 71),Z2757⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R Z2297 u61 61),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3317,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z952,Z3967,Z952,Z952⟩,(R u96 Z1636 96),Z2482⟩,⟨⟨Z424,Z3512,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4057,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1884,(R Z2644 u123 123)⟩,⟨⟨Z618,Z3701,Z618,Z618⟩,Z1297,Z2035,Z2778⟩,⟨⟨Z787,Z3866,Z787,Z787⟩,Z1471,Z2332,Z2895⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3987,Z992,Z992⟩,(R u65 Z1682 65),Z2511⟩,⟨⟨Z474,Z3569,Z474,Z474⟩,⟨(R u71 Z1146 71),(R Z4106 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1921 6),(R Z2698 u100 100)⟩,⟨⟨(R u6 Z651 6),Z3760,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1365 91),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2797⟩,⟨⟨(R u65 Z835 65),Z3901,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1508 96),(R u106 Z2362 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3929,Z882,Z882⟩,(R (R Z1555 u27 27) u32 32),Z2410⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4015,Z1041,Z1041⟩,(R Z1772 u43 43),Z2571⟩,⟨⟨Z554,Z3635,Z554,Z554⟩,⟨Z1202,Z4148,Z1202,Z1202⟩,(R u7 Z1974 7),Z2742⟩,⟨⟨(R u7 Z703 7),Z3811,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1409 91),(R u107 Z2256 107),Z2829⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3947,Z925,Z925⟩,(R u96 Z1622 96),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3477,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4040,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1852,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z587,Z3666,Z587,Z587⟩,(R u121 Z1260 121),Z2011,Z2761⟩,⟨⟨Z746,Z3833,Z746,Z746⟩,Z1440,(R Z2302 u61 61),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3321,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z963,Z3971,Z963,Z963⟩,Z1640,Z2486⟩,⟨⟨(R Z446 u42 42),Z3519,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u7 Z1116 7),Z4061,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,Z2677⟩,⟨⟨(R Z627 u69 69),Z3735,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1309,Z2045,Z2783⟩,⟨⟨(R u1 Z802 1),Z3875,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1479 u125 125),Z2343,Z2902⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3997,Z1000,Z1000⟩,Z1696,(R u121 Z2523 121)⟩,⟨⟨(R u91 Z506 91),Z3585,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1153 71),(R Z4110 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1926,Z2703⟩,⟨⟨(R u70 Z664 70),Z3769,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u91 Z1373 91) u123 123),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2803⟩,⟨⟨Z847,Z3905,Z847,Z847⟩,Z1512,(R u106 Z2367 106),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3095,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3912,Z860,Z860⟩,(R u96 Z1518 96),(R u106 Z2374 106)⟩,⟨⟨(R u7 Z296 7),Z3388,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1017,Z4002,Z1017,Z1017⟩,(R Z1718 u42 42),(R u121 Z2532 121)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3596,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z1170,Z4135,Z1170,Z1170⟩,(R u70 Z1944 70),Z2713⟩,⟨⟨(R u70 Z674 70),Z3780,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u107 Z2214 107),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3934,Z894,Z894⟩,(R u96 (R u91 Z1566 91) 96),(R u107 Z2421 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3439,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4024,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1795 u100 100),Z2586⟩,⟨⟨Z562,Z3645,Z562,Z562⟩,⟨(R u57 Z1223 57),Z4154,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1988 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3820,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1414 96),Z2276,Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z3305 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z933 91),(R Z3956 u100 100),(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1627 96),Z2467⟩,⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4045,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1874 u5 5),Z2626⟩,⟨⟨(R Z602 u5 5),Z3680,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1286,Z2019,Z2767⟩,⟨⟨(R u96 Z771 96),Z3858,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1454 u61 61),(R (R Z2323 u105 105) u125 125),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3331,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z976 u52 52),Z3976,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1653 1),(R u57 Z2496 57)⟩,⟨⟨(R u106 Z454 106),Z3546,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1126 7),Z4084,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,Z2686⟩,⟨⟨(R u6 Z638 6),Z3746,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1320 u122 122),(R u57 Z2081 57),Z2788⟩,⟨⟨(R u65 Z821 65),Z3881,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R Z2355 u42 42),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3101 u122 122) u123 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z870,Z3922,Z870,Z870⟩,(R u96 Z1523 96),(R u63 Z2385 63)⟩,⟨⟨(R u71 Z302 71),Z3410,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z4006,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u106 Z1736 106),Z2560⟩,⟨⟨Z544,Z3608,Z544,Z544⟩,⟨(R Z1189 u32 32),Z4140,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1951 70),(R Z2725 u61 61)⟩,⟨⟨Z682,Z3787,Z682,Z682⟩,(R u96 (R u91 Z1402 91) 96),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3940,Z898,Z898⟩,(R u96 Z1615 96),Z2439⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4028,Z1057,Z1057⟩,Z1812,(R Z2592 u122 122)⟩,⟨⟨Z575,Z3654,Z575,Z575⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4159,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u71 Z1997 71),Z2754⟩,⟨⟨(R u71 Z727 71),Z3826,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1419 96),Z2283,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3309 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z942 91),Z3964,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1631 96),Z2473⟩,⟨⟨(R u65 Z411 65),Z3505,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1099 70),Z4054,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1880,Z2639⟩,⟨⟨Z612,Z3696,Z612,Z612⟩,(R Z1294 u58 58),Z2028,Z2775⟩,⟨⟨Z778,Z3862,Z778,Z778⟩,Z1465,(R (R Z2328 u105 105) u125 125),Z2890⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3339,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z3982,Z986,Z986⟩,(R u65 Z1673 65),(R u57 Z2503 57)⟩,⟨⟨(R u106 Z463 106),Z3564,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u71 Z1139 71),Z4088,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1915 6),Z2695⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1351 91),(R u106 Z2156 106),Z2793⟩,⟨⟨(R u65 Z830 65),Z3898,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,Z2359,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3178,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3926,Z876,Z876⟩,Z1534,(R u63 Z2398 63)⟩,⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4010,Z1035,Z1035⟩,Z1749,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z551 u44 44),Z3620,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1196,Z4144,Z1196,Z1196⟩,(R u7 Z1967 7),Z2732⟩,⟨⟨(R u7 Z695 7),Z3803,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 (R u91 Z1406 91) 96),(R u107 (R u106 Z2252 106) 107),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z919 u27 27),Z3944,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1619 96),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3470,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4034,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1823 u44 44) u52 52),Z2613⟩,⟨⟨Z579,Z3661,Z579,Z579⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4165,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z2003 71),Z2758⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,Z1430,(R Z2299 u61 61),Z2859⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3968,Z954,Z954⟩,(R u96 Z1637 96),Z2483⟩,⟨⟨Z427,Z3514,Z427,Z427⟩,⟨Z1105,Z4058,Z1105,Z1105⟩,Z1886,(R Z2646 u123 123)⟩,⟨⟨Z619,Z3703,Z619,Z619⟩,Z1301,Z2036,Z2780⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,(R Z1476 u125 125),Z2333,Z2896⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3988,Z995,Z995⟩,(R Z1687 u105 105),(R u121 Z2516 121)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3570,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨(R u71 Z1148 71),(R Z4107 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),(R Z2699 u100 100)⟩,⟨⟨(R u6 Z653 6),Z3762,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1370 91) u123 123),(R u106 (R Z2165 u105 105) 106),Z2800⟩,⟨⟨(R u65 Z837 65),Z3902,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1509 96),Z2363,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3183 u58 58) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3930,Z884,Z884⟩,(R u96 (R u91 Z1561 91) 96),Z2412⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z4016,Z1043,Z1043⟩,(R u107 Z1783 107),Z2573⟩,⟨⟨Z555,Z3639,Z555,Z555⟩,⟨(R u96 Z1204 96),Z4149,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u7 Z1976 7),Z2745⟩,⟨⟨(R u7 Z704 7),Z3813,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1410 91),(R u107 Z2259 107),Z2833⟩⟩,⟨⟨⟨Z88,Z3301,Z88,Z88⟩,⟨(R u91 Z926 91),Z3948,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1623 96),Z2463⟩,⟨⟨(R u1 Z385 1),Z3479,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z4041,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1857,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z590,Z3668,Z590,Z590⟩,(R u121 Z1261 121),Z2013,Z2762⟩,⟨⟨Z752,Z3835,Z752,Z752⟩,(R Z1450 u61 61),Z2304,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3323,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z965,Z3972,Z965,Z965⟩,(R u1 Z1644 1),Z2487⟩,⟨⟨Z448,Z3521,Z448,Z448⟩,⟨(R u7 Z1118 7),(R Z4078 u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,Z2678⟩,⟨⟨(R Z628 u69 69),Z3737,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1312,Z2051,Z2784⟩,⟨⟨(R u1 Z804 1),Z3876,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1480 u125 125),Z2345,Z2903⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3998,Z1001,Z1001⟩,Z1699,(R u121 Z2525 121)⟩,⟨⟨(R u107 Z507 107),Z3589,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1155 71),(R Z4111 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),Z2704⟩,⟨⟨(R u70 Z667 70),Z3773,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u91 Z1374 91) u123 123),(R (R u106 Z2169 106) u122 122),Z2804⟩,⟨⟨Z849,Z3906,Z849,Z849⟩,Z1513,(R u106 Z2368 106),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3096,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z863,(R Z3915 u100 100),Z863,Z863⟩,(R u96 Z1519 96),Z2379⟩,⟨⟨(R u7 Z297 7),Z3390,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z4003,Z1019,Z1019⟩,(R u106 Z1724 106),Z2541⟩,⟨⟨Z527,Z3602,Z527,Z527⟩,⟨Z1176,Z4136,Z1176,Z1176⟩,(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3783,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3205 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3935,Z895,Z895⟩,(R u91 Z1571 91),(R Z2432 u127 127)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z4025,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1800,(R Z2588 u122 122)⟩,⟨⟨Z565,Z3651,Z565,Z565⟩,⟨(R u57 Z1225 57),Z4155,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1991 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,Z2278,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z3306 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z935 91),Z3961,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1628 96),Z2470⟩,⟨⟨(R u65 Z402 65),Z3498,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4046,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1875 u5 5),Z2627⟩,⟨⟨Z607,Z3689,Z607,Z607⟩,(R Z1291 u58 58),Z2022,Z2768⟩,⟨⟨Z772,Z3859,Z772,Z772⟩,Z1459,(R (R Z2325 u105 105) u125 125),Z2887⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3333,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u52 52),Z3979,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1655 1),(R u57 Z2497 57)⟩,⟨⟨(R u106 Z457 106),Z3547,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2688⟩,⟨⟨(R u6 Z641 6),Z3747,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1321 u122 122),(R u57 Z2083 57),Z2790⟩,⟨⟨(R u65 Z824 65),Z3895,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R u106 Z2356 106),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3102 u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3923,Z872,Z872⟩,Z1525,(R u63 Z2390 63)⟩,⟨⟨(R u71 Z303 71),Z3412,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z4007,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1742 u100 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z548,Z3610,Z548,Z548⟩,⟨(R u96 Z1191 96),Z4141,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1952,(R Z2726 u61 61)⟩,⟨⟨Z686,Z3789,Z686,Z686⟩,(R u91 Z1403 91),(R (R u107 Z2221 107) u123 123),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3941,Z902,Z902⟩,(R u96 Z1616 96),Z2444⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3456,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4029,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1820 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨Z576,Z3656,Z576,Z576⟩,⟨(R u121 Z1249 121),Z4160,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1999 71),Z2755⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1420 96),Z2287,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z161,(R u96 Z3310 96),Z161,Z161⟩,⟨Z947,Z3965,Z947,Z947⟩,(R u96 Z1634 96),Z2474⟩,⟨⟨(R Z417 u105 105),Z3509,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1100 70),Z4055,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1881,(R Z2641 u123 123)⟩,⟨⟨Z613,Z3697,Z613,Z613⟩,(R Z1295 u58 58),Z2033,Z2776⟩,⟨⟨(R u96 Z781 96),Z3863,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1466,Z2329,Z2891⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3341,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z987,Z3983,Z987,Z987⟩,(R u65 Z1676 65),(R u57 Z2505 57)⟩,⟨⟨(R u106 Z466 106),Z3566,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u71 Z1142 71),(R Z4104 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1918 6),(R Z2696 u100 100)⟩,⟨⟨(R u6 Z648 6),Z3757,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1356 91),(R u106 Z2158 106),Z2794⟩,⟨⟨(R u65 Z832 65),Z3899,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1502 u32 32),(R u106 Z2360 106),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3927,Z878,Z878⟩,(R u63 Z1549 63),(R Z2404 u43 43)⟩,⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4011,Z1037,Z1037⟩,Z1752,Z2568⟩,⟨⟨(R Z552 u44 44),Z3632,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u96 Z1198 96),Z4145,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u7 Z1968 7),Z2733⟩,⟨⟨(R u7 Z700 7),Z3805,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 (R u91 Z1407 91) 96),(R u107 (R u106 Z2253 106) 107),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z923 u27 27),Z3945,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u96 Z1620 96),(R Z2459 u64 64)⟩,⟨⟨(R u1 Z377 1),Z3472,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),(R Z4036 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z580,Z3663,Z580,Z580⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z2004 71),Z2759⟩,⟨⟨Z739,Z3831,Z739,Z739⟩,Z1431,(R Z2300 u61 61),Z2862⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z956,Z3969,Z956,Z956⟩,(R u96 Z1638 96),Z2484⟩,⟨⟨Z433,Z3515,Z433,Z433⟩,⟨Z1110,Z4059,Z1110,Z1110⟩,Z1889,Z2674⟩,⟨⟨Z622,Z3706,Z622,Z622⟩,Z1303,Z2039,Z2781⟩,⟨⟨(R u1 Z795 1),Z3873,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),Z2337,Z2899⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,(R Z3991 u100 100),Z998,Z998⟩,Z1693,(R u121 Z2519 121)⟩,⟨⟨(R u91 Z503 91),Z3581,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1150 71),(R Z4108 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),Z2700⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,(R (R u91 Z1371 91) u123 123),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2801⟩,⟨⟨Z840,Z3903,Z840,Z840⟩,(R u96 Z1510 96),Z2365,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3198,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3931,Z886,Z886⟩,(R u96 Z1562 96),(R u107 Z2413 107)⟩,⟨⟨Z315,Z3433,Z315,Z315⟩,⟨Z1045,Z4018,Z1045,Z1045⟩,Z1784,Z2579⟩,⟨⟨Z556,Z3641,Z556,Z556⟩,⟨(R u96 Z1207 96),Z4150,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u7 Z1977 7),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3816,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1411 91),(R u106 Z2261 106),Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3302,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z3951,Z928,Z928⟩,(R u96 Z1624 96),Z2464⟩,⟨⟨(R u1 Z386 1),Z3483,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4042,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1858,(R Z2620 u59 59)⟩,⟨⟨Z596,Z3670,Z596,Z596⟩,Z1269,Z2014,Z2764⟩,⟨⟨(R Z760 u32 32),Z3837,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1451 u61 61),Z2306,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3325,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z973 u52 52),Z3973,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1647 1),Z2488⟩,⟨⟨Z450,Z3522,Z450,Z450⟩,⟨(R u7 Z1120 7),Z4081,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),Z2680⟩,⟨⟨(R Z630 u69 69),Z3742,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1317 u122 122),(R Z2059 u100 100),Z2785⟩,⟨⟨(R u1 Z806 1),Z3877,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,(R Z2351 u42 42),Z2904⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3384,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z3999,Z1002,Z1002⟩,Z1705,(R u121 Z2528 121)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3591,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨(R u71 Z1156 71),Z4132,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1938 70),Z2706⟩,⟨⟨(R u70 Z668 70),Z3775,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u107 Z2201 107),Z2805⟩,⟨⟨Z854,Z3907,Z854,Z854⟩,Z1514,Z2369,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3099 u122 122) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z866,(R Z3916 u100 100),Z866,Z866⟩,(R u96 Z1520 96),Z2382⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3401,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z4004,Z1022,Z1022⟩,Z1725,Z2548⟩,⟨⟨Z538,Z3603,Z538,Z538⟩,⟨(R Z1184 u32 32),Z4137,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1949 70),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3784,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1396 u27 27) u32 32),(R u107 (R Z2218 u105 105) 107),Z2813⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3206 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3936,Z896,Z896⟩,(R u91 Z1572 91),Z2435⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4026,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1803,(R Z2589 u122 122)⟩,⟨⟨Z569,Z3652,Z569,Z569⟩,⟨(R u57 Z1226 57),Z4156,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1993 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,Z2280,Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3307,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3962,Z937,Z937⟩,(R u96 Z1629 96),Z2471⟩,⟨⟨(R u65 Z405 65),Z3500,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4049,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1878 u5 5),Z2630⟩,⟨⟨Z609,Z3690,Z609,Z609⟩,(R Z1292 u58 58),Z2023,Z2770⟩,⟨⟨(R u96 Z775 96),Z3860,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1460,(R Z2326 u125 125),Z2888⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3335,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,Z3980,Z981,Z981⟩,(R u1 Z1658 1),(R u57 Z2499 57)⟩,⟨⟨Z459,Z3550,Z459,Z459⟩,⟨(R u7 Z1129 7),Z4086,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2691⟩,⟨⟨(R u6 Z642 6),Z3749,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1349 91),(R (R Z2086 u42 42) u43 43),Z2791⟩,⟨⟨(R u65 Z826 65),Z3896,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1491,Z2357,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3104 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3924,Z873,Z873⟩,Z1526,(R u63 Z2392 63)⟩,⟨⟨(R u71 Z308 71),Z3413,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4008,Z1032,Z1032⟩,Z1746,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z549 u44 44),Z3611,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1193,Z4142,Z1193,Z1193⟩,Z1958,Z2729⟩,⟨⟨(R u7 Z691 7),Z3791,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1404 91),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z3231 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3942,Z905,Z905⟩,(R u96 Z1617 96),Z2450⟩,⟨⟨Z368,Z3458,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4030,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1821 u44 44),Z2594⟩,⟨⟨Z577,Z3658,Z577,Z577⟩,⟨(R u121 Z1251 121),Z4162,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z2000 71),Z2756⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,Z2289,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3311 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z951,Z3966,Z951,Z951⟩,(R u96 Z1635 96),Z2476⟩,⟨⟨Z421,Z3510,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4056,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1883,(R Z2642 u123 123)⟩,⟨⟨Z616,Z3699,Z616,Z616⟩,Z1296,Z2034,Z2777⟩,⟨⟨(R u96 Z784 96),Z3864,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1468,Z2331,Z2892⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z3984,Z990,Z990⟩,(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨Z468,Z3568,Z468,Z468⟩,⟨(R u71 Z1144 71),(R Z4105 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1920 6),(R Z2697 u100 100)⟩,⟨⟨(R u6 Z650 6),Z3759,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1362 91),(R u106 Z2161 106),Z2796⟩,⟨⟨(R u65 Z834 65),Z3900,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1505 u32 32),(R u106 Z2361 106),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3928,Z880,Z880⟩,(R u63 Z1550 63),(R u107 Z2409 107)⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4012,Z1039,Z1039⟩,(R Z1768 u43 43),Z2570⟩,⟨⟨(R Z553 u44 44),Z3633,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u96 Z1200 96),Z4147,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u7 Z1973 7),Z2736⟩,⟨⟨(R u7 Z701 7),Z3806,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 (R u91 Z1408 91) 96),(R u107 Z2255 107),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z924 u27 27),Z3946,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1621 96),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3475,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4039,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z584,Z3665,Z584,Z584⟩,(R u121 (R u91 Z1258 91) 121),Z2005,Z2760⟩,⟨⟨Z743,Z3832,Z743,Z743⟩,Z1439,(R Z2301 u61 61),Z2863⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z962,Z3970,Z962,Z962⟩,(R u96 Z1639 96),Z2485⟩,⟨⟨(R Z443 u42 42),Z3517,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u7 Z1113 7),Z4060,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,Z2675⟩,⟨⟨Z625,Z3733,Z625,Z625⟩,Z1307,Z2040,Z2782⟩,⟨⟨(R u1 Z798 1),Z3874,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),Z2339,Z2901⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,(R Z3992 u100 100),Z999,Z999⟩,Z1694,(R u121 Z2522 121)⟩,⟨⟨(R u107 Z504 107),Z3582,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1152 71),(R Z4109 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1925 6),Z2701⟩,⟨⟨(R u70 Z661 70),Z3767,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u91 Z1372 91) u123 123),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2802⟩,⟨⟨Z845,Z3904,Z845,Z845⟩,(R u96 Z1511 96),(R u106 Z2366 106),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3199,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3932,Z889,Z889⟩,(R u96 Z1563 96),(R u107 Z2415 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3434,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,(R Z4020 u100 100),Z1048,Z1048⟩,(R u107 Z1786 107),Z2580⟩,⟨⟨Z557,Z3642,Z557,Z557⟩,⟨Z1212,Z4151,Z1212,Z1212⟩,(R u7 Z1978 7),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1412 96),(R u106 Z2262 106),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z3303 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z929 91),Z3952,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1625 96),Z2465⟩,⟨⟨Z391,Z3489,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4043,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1860,Z2623⟩,⟨⟨Z599,Z3675,Z599,Z599⟩,Z1274,Z2016,Z2765⟩,⟨⟨(R Z763 u32 32),Z3839,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1452 u61 61),Z2311,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3327,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z974 u52 52),Z3974,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1649 1),(R u57 Z2490 57)⟩,⟨⟨(R u106 Z451 106),Z3524,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1122 7),Z4082,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),Z2682⟩,⟨⟨Z633,Z3743,Z633,Z633⟩,(R Z1318 u122 122),(R Z2060 u100 100),Z2786⟩,⟨⟨(R u1 Z811 1),Z3878,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1486,(R Z2352 u42 42),Z2906⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3385,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,Z4000,Z1003,Z1003⟩,(R Z1715 u42 42),(R u121 Z2529 121)⟩,⟨⟨(R u107 Z513 107),Z3593,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1158,Z4133,Z1158,Z1158⟩,(R u70 Z1940 70),Z2707⟩,⟨⟨(R u70 Z670 70),Z3776,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u107 Z2203 107),Z2806⟩,⟨⟨Z856,Z3908,Z856,Z856⟩,Z1516,Z2371,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471943 ok2471943)
