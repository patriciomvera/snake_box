import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471334 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727060930661) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 3547567) (lf 10805813401) (lf 10805813401)) (node (lf 16711622839) (lf 117660227125306) (lf 16711622839) (lf 16711622839)) (lf 5704933395)) (node (node (lf 647175) (lf 132507192107217) (lf 647175) (lf 647175)) (node (lf 127005875314855) (lf 3424615) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148527) (lf 16711884953)) (node (node (lf 117110136316053) (lf 140203706269886) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992683) (lf 15301640197) (lf 12684992683) (lf 12684992683)) (lf 14161633475) (lf 17114587355)) (node (node (lf 102814874558611) (lf 3424537) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824099) (lf 15301640209) (lf 12550824099) (lf 12550824099)) (lf 13758980291) (lf 130307766132963))) (node (node (node (lf 1597603) (lf 16980484269) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 3162443) (lf 15235063971) (lf 15235063971)) (node (lf 34638710399003) (lf 17046683720) (lf 34638710399003) (lf 34638710399003)) (lf 1744981)) (node (node (lf 139273) (lf 9445818464107209818288) (lf 139273) (lf 139273)) (node (lf 10920724719606218145828) (lf 3391859) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17114325167) (lf 121510733439131)) (node (node (lf 84023517438318590189256710) (lf 17249018097) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 10200743943) (lf 7449468971) (lf 7449468971)) (lf 117111747289283) (lf 14967087313)) (node (node (lf 2214830101) (lf 3227941) (lf 2214830101) (lf 2214830101)) (node (lf 11363464594523139899412) (lf 10201137176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 100344827939109294114947140) (lf 61029808365607))) (node (node (node (lf 1122439) (lf 69826438291503) (lf 1122439) (lf 1122439)) (node (lf 95119098552483) (lf 3359063) (lf 95119098552483) (lf 95119098552483)) (node (lf 855787295844221098) (lf 125358956118106) (lf 855787295844221098) (lf 855787295844221098)) (lf 990909030104334484)) (node (node (lf 82814444134824463330082835) (lf 140754200363192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17248542905) (lf 68725718556701)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 14630469639) (lf 62125695688745) (lf 62125695688745)) (lf 56630687883331) (lf 1153043565163249872)) (node (node (lf 14832607389) (lf 3178801) (lf 14832607389) (lf 14832607389)) (node (lf 34638441930775) (lf 119858042454056) (lf 34638441930775) (lf 34638441930775)) (lf 7449747535) (lf 1044962122311188646))) (node (node (node (lf 630829) (lf 140203773452495) (lf 630829) (lf 630829)) (node (lf 30239321546787) (lf 3318163) (lf 30239321546787) (lf 30239321546787)) (node (lf 12685107357) (lf 138554572243056) (lf 12685107357) (lf 12685107357)) (lf 118211661586583)) (node (node (lf 46732801122323) (lf 140754468700348) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816082649251) (lf 11274616837) (lf 102816082649251) (lf 102816082649251)) (lf 1153024871049330848) (lf 16980353181)) (node (node (lf 7969714099905612644488) (lf 3293455) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691421747) (lf 11274616849) (lf 3691421747) (lf 3691421747)) (lf 44535120437257) (lf 15369789603)) (node (node (lf 14966595743) (lf 3178809) (lf 14966595743) (lf 14966595743)) (node (lf 855785096552530070) (lf 16644472884) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040714439) (lf 1117024664621449384)))) (node (node (node (node (lf 286727) (lf 68727060930605) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 3195205) (lf 2617548835) (lf 2617548835)) (node (lf 12416622761) (lf 131953878499386) (lf 12416622761) (lf 12416622761)) (lf 6107586627)) (node (node (lf 9961593105864873607174) (lf 132507192074417) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005875364007) (lf 3309933) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 52233044189211)) (node (node (lf 7822230218758660702340) (lf 17249067261) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906250925) (lf 16107044869) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 14967038111)) (node (node (lf 120407194820755) (lf 3162395) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638579237) (lf 16107044881) (lf 31339638579237) (lf 31339638579237)) (lf 14698537163) (lf 125909316706469))) (node (node (node (lf 172037) (lf 139104396091597) (lf 172037) (lf 172037)) (node (lf 12013887651) (lf 3359055) (lf 12013887651) (lf 12013887651)) (node (lf 11584834534455804051482) (lf 126458065109076) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 51132995510293)) (node (node (lf 1187977) (lf 811059) (lf 1187977) (lf 1187977)) (node (lf 10920724719606218129416) (lf 3539315) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551866551) (lf 122610245001371)) (node (node (lf 100615985504407) (lf 3162371) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 12080021511) (lf 11879702699) (lf 11879702699)) (lf 954875284410613892) (lf 17248805081)) (node (node (lf 6241361941) (lf 3227943) (lf 6241361941) (lf 6241361941)) (node (lf 103915996995733) (lf 125354526933016) (lf 103915996995733) (lf 103915996995733)) (lf 15906480331) (lf 1612345298024710182))) (node (node (node (lf 1122313) (lf 16175194319) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 3490135) (lf 125905692565667) (lf 125905692565667)) (node (lf 855786745484361882) (lf 138553095848026) (lf 855786745484361882) (lf 855786745484361882)) (lf 52232641470487)) (node (node (lf 14161191059) (lf 2072701) (lf 14161191059) (lf 14161191059)) (node (lf 8560118009301034123400) (lf 3473791) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12685090977) (lf 14832853197)) (node (node (lf 10330320810210796666888) (lf 3178761) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11216124826914660876304) (lf 15435874311) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 98531217821735768159698950) (lf 1153043564894748832)) (node (node (lf 2214846487) (lf 3375413) (lf 2214846487) (lf 2214846487)) (node (lf 30239992635415) (lf 16644374568) (lf 30239992635415) (lf 30239992635415)) (lf 6375989319) (lf 128108608659625))) (node (node (node (lf 1679505) (lf 62129856946257) (lf 1679505) (lf 1679505)) (node (lf 56628540153895) (lf 3195235) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021045) (lf 139654889193596) (lf 139100906021045) (lf 139100906021045)) (lf 972895731106496662)) (node (node (lf 46732801187861) (lf 69826438225983) (lf 46732801187861) (lf 46732801187861)) (node (lf 837765199746654370) (lf 12214255621) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 1826911)) (node (node (lf 7969822190145161560200) (lf 3490067) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959873587) (lf 12214255633) (lf 3959873587) (lf 3959873587)) (lf 1477220814650114056) (lf 1859779)) (node (node (lf 12819095703) (lf 3309881) (lf 12819095703) (lf 12819095703)) (node (lf 1515577) (lf 12214403126) (lf 1515577) (lf 1515577)) (lf 62127843434569) (lf 15906660555)))) (node (node (node (node (lf 1204357) (lf 16175177957) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 3211591) (lf 3422871587) (lf 3422871587)) (node (lf 136901614280873) (lf 14227767368) (lf 136901614280873) (lf 136901614280873)) (lf 14295916739)) (node (node (lf 1302663) (lf 132507057856689) (lf 1302663) (lf 1302663)) (node (lf 8486322024707362447494) (lf 3342703) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11732696719070832476190) (lf 12765570287955625000986)) (node (node (lf 30238247673875) (lf 17249067249) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 16912449541) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042021443) (lf 140202699612375)) (node (node (lf 981871590655615122) (lf 3490077) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 29140480991253) (lf 16912449553) (lf 29140480991253) (lf 29140480991253)) (lf 5167996997) (lf 130307497435301))) (node (node (node (lf 1220741) (lf 9298240007367613317292) (lf 1220741) (lf 1220741)) (node (lf 55528088969251) (lf 3244369) (lf 55528088969251) (lf 55528088969251)) (node (lf 105016045559963) (lf 139652204838996) (lf 105016045559963) (lf 105016045559963)) (lf 12544200348022960848916)) (node (node (lf 1204243) (lf 1859763) (lf 1204243) (lf 1204243)) (node (lf 128104984289447) (lf 3219847) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833759) (lf 999920078253801626)) (node (node (lf 118208171532435) (lf 3227907) (lf 118208171532435) (lf 118208171532435)) (node (lf 11745452199) (lf 12482723847) (lf 11745452199) (lf 11745452199)) (lf 1026937276964839556) (lf 14832836817)) (node (node (lf 10537361557) (lf 3424553) (lf 10537361557) (lf 10537361557)) (node (lf 103915996881045) (lf 138548666662936) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 128108608643239))) (node (node (node (lf 756683911430455428) (lf 132507192058031) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125906229469349) (lf 3440987) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860085) (lf 16644866148) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755446358038)) (node (node (lf 12013756563) (lf 208915598639164) (lf 12013756563) (lf 12013756563)) (node (lf 1342097980676988962) (lf 1089543) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 17248526497) (lf 139103053766869)) (node (node (lf 10330428900450345582600) (lf 3244301) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849705) (lf 2031623) (lf 132503030849705) (lf 132503030849705)) (lf 127008023109831) (lf 6778806339)) (node (node (lf 4228112411) (lf 3506485) (lf 4228112411) (lf 4228112411)) (node (lf 11437233557518980268054) (lf 102266661453876) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448523) (lf 136905372803301))) (node (node (node (lf 1417373) (lf 1657386792662171728) (lf 1417373) (lf 1417373)) (node (lf 88858040197222780681601030) (lf 3375461) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685058205) (lf 136903762043093)) (node (node (lf 86321931657363) (lf 1720444884026638398) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 589829) (lf 3288703013) (lf 3288703013)) (lf 97322144410151951708749891) (lf 69825364451407)) (node (node (lf 32437673615379) (lf 3227925) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959840787) (lf 589841) (lf 3959840787) (lf 3959840787)) (lf 50032947060803) (lf 59930162520101)) (node (node (lf 1318945) (lf 3506491) (lf 1318945) (lf 1318945)) (node (lf 31339638497305) (lf 125356540198966) (lf 31339638497305) (lf 31339638497305)) (lf 132505178595533) (lf 16040878251)))) (node (node (node (node (lf 1335431) (lf 16980484325) (lf 1335431) (lf 1335431)) (node (lf 87650737709102135901454371) (lf 3424585) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16711622809) (lf 15435874376) (lf 16711622809) (lf 16711622809)) (lf 14430134419)) (node (node (lf 1695903) (lf 132506789224625) (lf 1695903) (lf 1695903)) (node (lf 31338833174565) (lf 3457393) (lf 31338833174565) (lf 31338833174565)) (lf 17114325179) (lf 122610379350227)) (node (node (lf 47832447000599) (lf 17249050873) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 139271) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 2214830107) (lf 3391779) (lf 2214830107) (lf 2214830107)) (node (lf 93089501971846011145191444) (lf 92369177608216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315529805) (lf 1062975421309026468))) (node (node (node (lf 73735) (lf 62129856897071) (lf 73735) (lf 73735)) (node (lf 55528894308389) (lf 3424597) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911276715) (lf 131955757547606) (lf 105015911276715) (lf 105015911276715)) (lf 121510330671253)) (node (node (lf 5570207763) (lf 141303956185273) (lf 5570207763) (lf 5570207763)) (node (lf 97318121808009) (lf 3441021) (lf 97318121808009) (lf 97318121808009)) (lf 12819341473) (lf 68725718605909)) (node (node (lf 7895918115861830975622) (lf 3326211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 14227767303) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 17248788641)) (node (node (lf 12684894365) (lf 3162411) (lf 12684894365) (lf 12684894365)) (node (lf 846776247694688404) (lf 102265856147496) (lf 846776247694688404) (lf 846776247694688404)) (lf 1695823) (lf 131407143297191))) (node (node (node (lf 237573) (lf 16040911055) (lf 237573) (lf 237573)) (node (lf 8412526037914533249156) (lf 3277149) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570810909) (lf 16644882534) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881991)) (node (node (lf 29138736029715) (lf 141304224653533) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745468587) (lf 1089553) (lf 11745468587) (lf 11745468587)) (lf 1153025970829459632) (lf 14832804045)) (node (node (lf 119307817394327) (lf 3162383) (lf 119307817394327) (lf 119307817394327)) (node (lf 16174686381) (lf 17046683655) (lf 16174686381) (lf 16174686381)) (lf 1035945575865442438) (lf 13060754226330580041762)) (node (node (lf 6375858207) (lf 3424567) (lf 6375858207) (lf 6375858207)) (node (lf 101717107957927) (lf 119858847760436) (lf 101717107957927) (lf 101717107957927)) (lf 13893198023) (lf 1117024664621465828))) (node (node (node (lf 253969) (lf 1657386792661942320) (lf 253969) (lf 253969)) (node (lf 100616656707747) (lf 3506533) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971885) (lf 136903762043033)) (node (node (lf 117108525670547) (lf 140754603065566) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315234853) (lf 14362001413) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 12913148743045081579550)) (node (node (lf 10404368998033204142098) (lf 3227927) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170899) (lf 14362001425) (lf 12148170899) (lf 12148170899)) (lf 113813212455107) (lf 1603340847750594596)) (node (node (lf 10805829785) (lf 3162431) (lf 10805829785) (lf 10805829785)) (node (lf 101717107974297) (lf 138550679928886) (lf 101717107974297) (lf 101717107974297)) (lf 1728595) (lf 130857723052202))))) (node (node (node (node (node (lf 286725) (lf 62129722662989) (lf 286725) (lf 286725)) (node (lf 1319069) (lf 3359043) (lf 1319069) (lf 1319069)) (node (lf 101717107875993) (lf 119859250413626) (lf 101717107875993) (lf 101717107875993)) (lf 6107619411)) (node (node (lf 385055) (lf 132507192107185) (lf 385055) (lf 385055)) (node (lf 100617059360931) (lf 3457383) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 1117012018962530456)) (node (node (lf 117110136348821) (lf 141304359002361) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218155) (lf 15301910628) (lf 15906218155) (lf 15906218155)) (lf 8338874188302428700867) (lf 14967070879)) (node (node (lf 120407060603027) (lf 3473689) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824083) (lf 15302008932) (lf 12550824083) (lf 12550824083)) (lf 14698520779) (lf 128108474425541))) (node (node (node (lf 873787397950718084) (lf 139104396091621) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 3195211) (lf 11476983971) (lf 11476983971)) (node (lf 33539064487963) (lf 117661971955796) (lf 33539064487963) (lf 33539064487963)) (lf 51132995625029)) (node (node (lf 270353) (lf 9445818464106941382832) (lf 270353) (lf 270353)) (node (lf 10920688686960707141640) (lf 3424627) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17114325151) (lf 121510733373595)) (node (node (lf 84023517546408279781031942) (lf 17249018097) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 10201653272) (lf 4228243495) (lf 4228243495)) (lf 125907840311491) (lf 17248805085)) (node (node (lf 4093911069) (lf 3309861) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608667668) (lf 116558433779736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432139) (lf 56631493189671))) (node (node (node (lf 1237127) (lf 13503521126143398363182) (lf 1237127) (lf 1237127)) (node (lf 99517145063587) (lf 3408215) (lf 99517145063587) (lf 99517145063587)) (node (lf 855787295844221082) (lf 126458467762266) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573102740)) (node (node (lf 10134659219) (lf 140754200232120) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123428) (lf 3383707) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819243169) (lf 12839352759550854397980)) (node (node (lf 13745439023113) (lf 3514795) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 14630838362) (lf 62125695672361) (lf 62125695672361)) (lf 56630687948871) (lf 999920078052524192)) (node (node (lf 8117414157133615939732) (lf 3211569) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772698647) (lf 125355600674856) (lf 31339772698647) (lf 31339772698647)) (lf 5302214727) (lf 1071983720075411622))) (node (node (node (lf 9887797121271134814212) (lf 140203773452463) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56627600613411) (lf 3342687) (lf 56627600613411) (lf 56627600613411)) (node (lf 16980091067) (lf 139654083887216) (lf 16980091067) (lf 16980091067)) (lf 122609976533143)) (node (node (lf 29139004497941) (lf 139104060407996) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452195) (lf 11275378728) (lf 11745452195) (lf 11745452195)) (lf 1597507) (lf 139103053717709)) (node (node (lf 7969822190145161576596) (lf 3326223) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 11275477032) (lf 3959857203) (lf 3959857203)) (lf 1477224663142154308) (lf 1892579)) (node (node (lf 10671579287) (lf 3211577) (lf 10671579287) (lf 10671579287)) (node (lf 828762948696850582) (lf 138550545711156) (lf 828762948696850582) (lf 828762948696850582)) (lf 16040845519) (lf 16040960227)))) (node (node (node (node (lf 286739) (lf 68726792429645) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 3227973) (lf 2885984291) (lf 2885984291)) (node (lf 12416622745) (lf 16644522042) (lf 12416622745) (lf 12416622745)) (lf 6107586579)) (node (node (lf 1302673) (lf 132507191877809) (lf 1302673) (lf 1302673)) (node (lf 6715398561535624495238) (lf 3342701) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672815) (lf 51133398278171)) (node (node (lf 7822230220957683957892) (lf 141304358969585) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992677) (lf 16107217008) (lf 12684992677) (lf 12684992677)) (lf 55530236715075) (lf 17114587343)) (node (node (lf 120409073901723) (lf 3195163) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638579221) (lf 16107315312) (lf 31339638579221) (lf 31339638579221)) (lf 14698504387) (lf 130307766132933))) (node (node (node (lf 303109) (lf 139104396091565) (lf 303109) (lf 303109)) (node (lf 8338730055520019054755) (lf 3457359) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11584834534455803985946) (lf 131955623329876) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1531274456545771588)) (node (node (lf 1319057) (lf 679987) (lf 1319057) (lf 1319057)) (node (lf 97318121824421) (lf 3252619) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 120410684874907)) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 12080701492) (lf 11879702695) (lf 11879702695)) (lf 1026932878448541828) (lf 14967054497)) (node (node (lf 6241624093) (lf 3309863) (lf 6241624093) (lf 6241624093)) (node (lf 99517816152213) (lf 126454038577176) (lf 99517816152213) (lf 99517816152213)) (lf 14027432133) (lf 1612349146650951718))) (node (node (node (lf 40134926082057) (lf 16175194287) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436579) (lf 3539287) (lf 125906229436579) (lf 125906229436579)) (node (lf 1548349) (lf 139652607492186) (lf 1548349) (lf 1548349)) (lf 47834326425623)) (node (node (lf 10403111059) (lf 68726792364093) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034107016) (lf 3539327) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 17248526521) (lf 16980353243)) (node (node (lf 10330428900450345598996) (lf 3211529) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524526761) (lf 15436144742) (lf 97318524526761) (lf 97318524526761)) (lf 118211393151171) (lf 1153042465383121056)) (node (node (lf 4228128799) (lf 3391797) (lf 4228128799) (lf 4228128799)) (node (lf 34638307581975) (lf 138549740404776) (lf 34638307581975) (lf 34638307581975)) (lf 7449731143) (lf 136905372803303))) (node (node (node (lf 1286277) (lf 62129856946225) (lf 1286277) (lf 1286277)) (node (lf 56628003266595) (lf 3228003) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021037) (lf 999917878962077846)) (node (node (lf 83417800140907063963435012) (lf 210015244632158) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 12214902838) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 52232909938767)) (node (node (lf 1269787) (lf 3522835) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 12215001142) (lf 3691405347) (lf 3691405347)) (lf 1477224663142154248) (lf 1859747)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (node (lf 31339772813353) (lf 116560447045686) (lf 31339772813353) (lf 31339772813353)) (lf 62127843418185) (lf 15906660523)))) (node (node (node (node (lf 1335429) (lf 16980517101) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 3227975) (lf 6644097059) (lf 6644097059)) (node (lf 136901614280857) (lf 14362001480) (lf 136901614280857) (lf 136901614280857)) (lf 14295916691)) (node (node (lf 1433735) (lf 141303419347153) (lf 1433735) (lf 1433735)) (node (lf 8486322024707295297670) (lf 3375473) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819325111) (lf 12765570287955624935450)) (node (node (lf 47830433718291) (lf 17249067249) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 16912523388) (lf 1433647) (lf 1433647)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 981886983818403986) (lf 3178785) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538930286629) (lf 16912621692) (lf 33538930286629) (lf 33538930286629)) (lf 7315497035) (lf 1062977070778040516))) (node (node (node (lf 1351813) (lf 1957999) (lf 1351813) (lf 1351813)) (node (lf 55528894275619) (lf 3342673) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399648939) (lf 119861129461846) (lf 103916399648939) (lf 103916399648939)) (lf 1531274456545656852)) (node (node (lf 1543675923) (lf 1728691) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160359) (lf 3375485) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 990912328639266970)) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 12483354682) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 17248788697)) (node (node (lf 12684861595) (lf 3457321) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163571364) (lf 139648178307096) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906480325) (lf 131407277777095))) (node (node (node (lf 237585) (lf 140203907735759) (lf 237585) (lf 237585)) (node (lf 125906229502117) (lf 3490139) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860077) (lf 138553766936676) (lf 68723570860077) (lf 68723570860077)) (lf 1540278906820018198)) (node (node (lf 14161240211) (lf 1711436585126035516) (lf 14161240211) (lf 14161240211)) (node (lf 1342104577880981547) (lf 1106053) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 12416589985) (lf 121510733455517)) (node (node (lf 84122774184073) (lf 3260685) (lf 84122774184073) (lf 84122774184073)) (node (lf 16174686383) (lf 2031751) (lf 16174686383) (lf 16174686383)) (lf 963883583311200390) (lf 6778806307)) (node (node (lf 6375596059) (lf 3522869) (lf 6375596059) (lf 6375596059)) (node (lf 11437260579666835849238) (lf 12080185396) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448519) (lf 132506789388457))) (node (node (node (lf 1679517) (lf 1657386792662171696) (lf 1679517) (lf 1679517)) (node (lf 88859811084653856798556166) (lf 3391845) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16980091061) (lf 119311441764505)) (node (node (lf 99516071190675) (lf 141304358887615) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094042157) (lf 1089608) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 50031738740763) (lf 3277077) (lf 50031738740763) (lf 50031738740763)) (node (lf 12282405043) (lf 1187912) (lf 12282405043) (lf 12282405043)) (lf 50033081278531) (lf 55531981545509)) (node (node (lf 1297054836638056464) (lf 3522875) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1405154423445192728) (lf 126456051843126) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 16174948559) (lf 15235375275)))) (node (node (node (node (lf 1597575) (lf 15906676941) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 3457353) (lf 11208532131) (lf 11208532131)) (node (lf 136901614182553) (lf 16107044936) (lf 136901614182553) (lf 136901614182553)) (lf 14698569923)) (node (node (lf 1695919) (lf 9445818464107210014928) (lf 1695919) (lf 1695919)) (node (lf 22542605918217) (lf 3482023) (lf 22542605918217) (lf 22542605918217)) (lf 12819292335) (lf 122610379350219)) (node (node (lf 47832446984211) (lf 17249050865) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 1187847) (lf 7449485359) (lf 7449485359)) (lf 97926090784102505085681668) (lf 140202699579551)) (node (node (lf 1946378261) (lf 3522851) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782372) (lf 98966247473176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 1062977070777794724))) (node (node (node (lf 188423) (lf 69826572574799) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 3473749) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911276699) (lf 16644751446) (lf 105015911276699) (lf 105015911276699)) (lf 990910679573217476)) (node (node (lf 1812127763) (lf 141303956054201) (lf 1812127763) (lf 1812127763)) (node (lf 128104984289445) (lf 3473789) (lf 128104984289445) (lf 128104984289445)) (lf 17248542909) (lf 68725718605901)) (node (node (lf 7896026202252887867526) (lf 3350935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040583343) (lf 14228185172) (lf 16040583343) (lf 16040583343)) (lf 47834058006599) (lf 17248755921)) (node (node (lf 14832378013) (lf 3195179) (lf 14832378013) (lf 14832378013)) (node (lf 846777897163456660) (lf 11274879016) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465227) (lf 1071984270166999238))) (node (node (node (lf 368645) (lf 16040911023) (lf 368645) (lf 368645)) (node (lf 8412526040113556504708) (lf 3342685) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11658617006051033448476) (lf 138553901154406) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 119311441649815)) (node (node (lf 46730922074131) (lf 139104127525053) (lf 46730922074131) (lf 46730922074131)) (node (lf 102815948431523) (lf 1187973) (lf 102815948431523) (lf 102815948431523)) (lf 1153025970829459616) (lf 16980353237)) (node (node (lf 88520954912905) (lf 3211535) (lf 88520954912905) (lf 88520954912905)) (node (lf 16174686377) (lf 17046757502) (lf 16174686377) (lf 16174686377)) (lf 44535120453701) (lf 15504023779)) (node (node (lf 10805829787) (lf 3473719) (lf 10805829787) (lf 10805829787)) (node (lf 105015642841255) (lf 125356405981236) (lf 105015642841255) (lf 105015642841255)) (lf 14966972619) (lf 1080992019110461608))) (node (node (node (lf 385041) (lf 1657386792527724592) (lf 385041) (lf 385041)) (node (lf 127004935774371) (lf 3539301) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 16711885013)) (node (node (lf 117110136283283) (lf 140754603065534) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315365933) (lf 14362386518) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 12913288357382577569822)) (node (node (lf 10404369013426501156891) (lf 3277079) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12550856883) (lf 14362484822) (lf 12550856883) (lf 12550856883)) (lf 120410416455883) (lf 1603336999258325028)) (node (node (lf 10805829785) (lf 3277119) (lf 10805829785) (lf 10805829785)) (node (lf 136901614297269) (lf 139650191573046) (lf 136901614297269) (lf 136901614297269)) (lf 5839167571) (lf 129757540335786))))) (node (node (node (node (node (lf 548869) (lf 62129722662957) (lf 548869) (lf 548869)) (node (lf 1319065) (lf 3391811) (lf 1319065) (lf 1319065)) (node (lf 136901614297257) (lf 125356808634426) (lf 136901614297257) (lf 136901614297257)) (lf 5839151171)) (node (node (lf 647199) (lf 141303419363561) (lf 647199) (lf 647199)) (node (lf 127005338427555) (lf 3506535) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705591) (lf 1794139)) (node (node (lf 6641530511650192507012) (lf 141304359002353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686309) (lf 15435874309) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 14967038159)) (node (node (lf 120409073885339) (lf 3490073) (lf 120409073885339) (lf 120409073885339)) (node (lf 6863008549520194945170) (lf 15435874321) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410416439491) (lf 128108474425509))) (node (node (node (lf 1089541) (lf 132507057823949) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 3342667) (lf 12013854883) (lf 12013854883)) (node (lf 34638576115739) (lf 119860995244116) (lf 34638576115739) (lf 34638576115739)) (lf 51132995624981)) (node (node (lf 401425) (lf 9445818463007429755056) (lf 401425) (lf 401425)) (node (lf 10920724715757726105608) (lf 3473779) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 105015911309487) (lf 122610245066955)) (node (node (lf 100615582834835) (lf 2105593) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468967) (lf 11274616839) (lf 7449468967) (lf 7449468967)) (lf 125908377182403) (lf 14967087265)) (node (node (lf 6241394717) (lf 3162407) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447603) (lf 117657945423896) (lf 103916265447603) (lf 103916265447603)) (lf 13758980293) (lf 1612349146651181126))) (node (node (node (lf 1368199) (lf 16175194343) (lf 1368199) (lf 1368199)) (node (lf 125905424130211) (lf 3424599) (lf 125905424130211) (lf 125905424130211)) (node (lf 855787295844155546) (lf 131956025983066) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367)) (node (node (lf 10403094675) (lf 136904768684216) (lf 10403094675) (lf 10403094675)) (node (lf 8560081976655523119240) (lf 3408255) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17248542881) (lf 12839492372788972978204)) (node (node (lf 31337759301653) (lf 3547567) (lf 31337759301653) (lf 31337759301653)) (node (lf 11215841098488869093392) (lf 15301640199) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 98530627489893313900199942) (lf 1153043565163249824)) (node (node (lf 1302559) (lf 3244337) (lf 1302559) (lf 1302559)) (node (lf 34638307680295) (lf 126455112319016) (lf 34638307680295) (lf 34638307680295)) (lf 6375989323) (lf 132506789404901))) (node (node (node (lf 1286289) (lf 9372026984762097385646) (lf 1286289) (lf 1286289)) (node (lf 30239724216359) (lf 3514795) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399665325) (lf 16913465468) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962176198)) (node (node (lf 46731190542357) (lf 1153060608667254972) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550791339) (lf 12080021509) (lf 12550791339) (lf 12550791339)) (lf 4765294659) (lf 139103053717661)) (node (node (lf 7969822186296669536392) (lf 3391763) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 12080021521) (lf 3557187619) (lf 3557187619)) (lf 12101424440460528091144) (lf 15504007363)) (node (node (lf 12819095707) (lf 3227961) (lf 12819095707) (lf 12819095707)) (node (lf 855785096552431766) (lf 139650057355316) (lf 855785096552431766) (lf 855785096552431766)) (lf 8781650092566125297862) (lf 16040960203)))) (node (node (node (node (lf 548883) (lf 68726792429613) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 3342661) (lf 6644080675) (lf 6644080675)) (node (lf 16711622837) (lf 138550948364346) (lf 16711622837) (lf 16711622837)) (lf 14430150867)) (node (node (lf 1433745) (lf 141303419347177) (lf 1433745) (lf 1433745)) (node (lf 8486285992611741450374) (lf 3285391) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672799) (lf 52232909905947)) (node (node (lf 7822230220957885309060) (lf 17249067257) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906218149) (lf 2031621) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 17114587295)) (node (node (lf 120409073868947) (lf 3244315) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834789) (lf 2031633) (lf 33538661834789) (lf 33538661834789)) (lf 981897982156300482) (lf 130307766132901))) (node (node (node (lf 565253) (lf 139104127590605) (lf 565253) (lf 565253)) (node (lf 1351717) (lf 3178833) (lf 1351717) (lf 1351717)) (node (lf 11584825526706189451290) (lf 16644735060) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1531274456545771540)) (node (node (lf 1450129) (lf 203416228479026) (lf 1450129) (lf 1450129)) (node (lf 128104447402149) (lf 3449251) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866527) (lf 999920078253867210)) (node (node (lf 118209782161559) (lf 3195139) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819243183) (lf 12214255623) (lf 12819243183) (lf 12819243183)) (lf 1026937276495052932) (lf 14966988961)) (node (node (lf 85837127663781805736280084) (lf 3375401) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916265447573) (lf 131951596797976) (lf 103916265447573) (lf 103916265447573)) (lf 14832771277) (lf 13208364209366475784230))) (node (node (node (lf 79790579942186610048679940) (lf 140203907735783) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413531813) (lf 3359067) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504365) (lf 126459138850916) (lf 33539064504365) (lf 33539064504365)) (lf 52232641372183)) (node (node (lf 12013723795) (lf 208915598770268) (lf 12013723795) (lf 12013723795)) (node (lf 1400875) (lf 57349) (lf 1400875) (lf 1400875)) (lf 12685025441) (lf 14832853149)) (node (node (lf 10330428896601853558792) (lf 3178765) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11879702701) (lf 16107044871) (lf 11879702701) (lf 11879702701)) (lf 127007486173379) (lf 1859683)) (node (node (lf 6375612447) (lf 3424565) (lf 6375612447) (lf 6375612447)) (node (lf 11437260579666835947558) (lf 139649252048936) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449862223) (lf 132506789404841))) (node (node (node (lf 1417349) (lf 62129856716849) (lf 1417349) (lf 1417349)) (node (lf 56628540137507) (lf 3309923) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 999917328870719638)) (node (node (lf 83418980732527781374738436) (lf 210015244632126) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3020251173) (lf 12482723845) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 69825364451415)) (node (node (lf 32437673631771) (lf 3178773) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691405331) (lf 12482723857) (lf 3691405331) (lf 3691405331)) (lf 1477224663142137864) (lf 1876069)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (lf 12396576851988690042896) (lf 15906463915)))) (node (node (node (node (lf 1597573) (lf 16175177933) (lf 1597573) (lf 1597573)) (node (lf 3422904355) (lf 3375433) (lf 3422904355) (lf 3422904355)) (node (lf 12416524441) (lf 14630469704) (lf 12416524441) (lf 12416524441)) (lf 14698602707)) (node (node (lf 1695879) (lf 132507057660081) (lf 1695879) (lf 1695879)) (node (lf 1384489) (lf 3408241) (lf 1384489) (lf 1384489)) (lf 12819325103) (lf 12765561280206010400794)) (node (node (lf 30238650343447) (lf 2105599) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719403) (lf 17046683653) (lf 3288719403) (lf 3288719403)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 981886983952621714) (lf 3211553) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538930286613) (lf 17046683665) (lf 33538930286613) (lf 33538930286613)) (lf 5436448837) (lf 1062977070778040484))) (node (node (node (lf 1613957) (lf 69826572574823) (lf 1613957) (lf 1613957)) (node (lf 29140078370853) (lf 3375445) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399648923) (lf 125358687682646) (lf 103916399648923) (lf 103916399648923)) (lf 121510599237781)) (node (node (lf 1812111379) (lf 15168323762) (lf 1812111379) (lf 1812111379)) (node (lf 128104447402121) (lf 3391869) (lf 128104447402121) (lf 128104447402121)) (lf 12819341497) (lf 999919527894007962)) (node (node (lf 118209782210711) (lf 3260675) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 589831) (lf 16040452267) (lf 16040452267)) (lf 43435608825923) (lf 14832836769)) (node (node (lf 14832345243) (lf 3506473) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163571348) (lf 98967321215016) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906611405) (lf 131407277777063))) (node (node (node (lf 368657) (lf 140203907735727) (lf 368657) (lf 368657)) (node (lf 6641602578041397330052) (lf 3178845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860061) (lf 139653278580836) (lf 68723570860061) (lf 68723570860061)) (lf 1540282755446259734)) (node (node (lf 7748434236364146507923) (lf 1711436585126035516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218878664867) (lf 139269) (lf 96218878664867) (lf 96218878664867)) (lf 17248428193) (lf 139103053766861)) (node (node (lf 101715094462613) (lf 3293453) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879686313) (lf 16912449543) (lf 11879686313) (lf 11879686313)) (lf 1035941177349128326) (lf 6913024067)) (node (node (lf 4228112407) (lf 3359031) (lf 4228112407) (lf 4228112407)) (node (lf 11437260579116744491030) (lf 116560312827956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966989007) (lf 136904835899561))) (node (node (node (lf 1679533) (lf 13577312605488510795824) (lf 1679533) (lf 1679533)) (node (lf 88859811120685952352403462) (lf 3424613) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16980091053) (lf 16711885015)) (node (node (lf 117108257235091) (lf 141304358756543) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315267629) (lf 14227767301) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 50031738707987) (lf 3162391) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550840499) (lf 14227767313) (lf 12550840499) (lf 12550840499)) (lf 1486230763086635074) (lf 59930162274341)) (node (node (lf 10805829789) (lf 3195197) (lf 10805829789) (lf 10805829789)) (node (lf 12416639157) (lf 131953610063926) (lf 12416639157) (lf 12416639157)) (lf 16174948557) (lf 130857723248842)))) (node (node (node (node (lf 1335443) (lf 15906676909) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 3490121) (lf 11476967587) (lf 11476967587)) (node (lf 9150418326558640242840) (lf 2031688) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14698569875)) (node (node (lf 927837191354318982) (lf 9445818464107210014896) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 31339370061861) (lf 3506545) (lf 31339370061861) (lf 31339370061861)) (lf 12819292319) (lf 122610379350171)) (node (node (lf 47832447049751) (lf 17249050865) (lf 47832447049751) (lf 47832447049751)) (node (lf 3154468903) (lf 1105937) (lf 3154468903) (lf 3154468903)) (lf 97926681079912863791333380) (lf 9371950412022486253726)) (node (node (lf 4093878299) (lf 3178789) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608782356) (lf 100065759117336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 1892455))) (node (node (node (lf 319495) (lf 69826572574767) (lf 319495) (lf 319495)) (node (lf 88253503491431971867082756) (lf 3490133) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911211163) (lf 138552827412566) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573217428)) (node (node (lf 5570224147) (lf 136904835801273) (lf 5570224147) (lf 5570224147)) (node (lf 128105521160357) (lf 3506557) (lf 128105521160357) (lf 128105521160357)) (lf 12819308721) (lf 68725718605853)) (node (node (lf 7896026205551489900678) (lf 3416479) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8781505959783715651750) (lf 14362001415) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 14564335777)) (node (node (lf 12684861589) (lf 3244331) (lf 12684861589) (lf 12684861589)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (lf 5436465223) (lf 1071984270166999206))) (node (node (node (lf 368669) (lf 17114718415) (lf 368669) (lf 368669)) (node (lf 8412526040113757855876) (lf 3244383) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12685107381) (lf 139653412798566) (lf 12685107381) (lf 12685107381)) (lf 122609976631495)) (node (node (lf 29139004465171) (lf 140754468831452) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234467) (lf 10200743941) (lf 11611234467) (lf 11611234467)) (lf 1153025970829394080) (lf 14832803997)) (node (node (lf 119307280490633) (lf 3244303) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855234388183685070992) (lf 10200743953) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 1876195)) (node (node (lf 10805829783) (lf 3506487) (lf 10805829783) (lf 10805829783)) (node (lf 105015642742935) (lf 126455917625396) (lf 105015642742935) (lf 105015642742935)) (lf 16040714443) (lf 1117020816129425576))) (node (node (node (lf 647185) (lf 132507192107241) (lf 647185) (lf 647185)) (node (lf 100617059377319) (lf 3359079) (lf 100617059377319) (lf 100617059377319)) (lf 9298010295745849426076) (lf 14564368537)) (node (node (lf 99516339658901) (lf 140754602934462) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 14630469637) (lf 11879686315) (lf 11879686315)) (lf 14161600707) (lf 14967070935)) (node (node (lf 102815008792731) (lf 3375385) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388643) (lf 14630469649) (lf 12282388643) (lf 12282388643)) (lf 13893214411) (lf 13134568224772871192612)) (node (node (lf 1319071) (lf 3309887) (lf 1319071) (lf 1319071)) (node (lf 12416639145) (lf 12482838586) (lf 12416639145) (lf 12416639145)) (lf 6107603027) (lf 130857051963562))))) (node (node (node (node (node (lf 155655) (lf 68727060930637) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 3178821) (lf 1335331) (lf 1335331)) (node (lf 136901614297241) (lf 126456320278586) (lf 136901614297241) (lf 136901614297241)) (lf 5839151123)) (node (node (lf 647215) (lf 132507192074449) (lf 647215) (lf 647215)) (node (lf 127005875298467) (lf 3539303) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705583) (lf 52233044189267)) (node (node (lf 7822122132367603810436) (lf 17249067261) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685025453) (lf 15436128358) (lf 12685025453) (lf 12685025453)) (lf 42336097181763) (lf 17114587351)) (node (node (lf 102815008776339) (lf 3522841) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 15436226662) (lf 1482805) (lf 1482805)) (lf 13893198019) (lf 130307497681093))) (node (node (node (lf 73733) (lf 132507057823917) (lf 73733) (lf 73733)) (node (lf 15235080355) (lf 3490125) (lf 15235080355) (lf 15235080355)) (node (lf 11584834534455804051498) (lf 125358553464916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 46734814781461)) (node (node (lf 663569) (lf 811091) (lf 663569) (lf 663569)) (node (lf 10920724719606218145800) (lf 3506547) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 105015911309471) (lf 122610245066907)) (node (node (lf 118207768879251) (lf 2105585) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449600047) (lf 11275395112) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 14967054545)) (node (node (lf 4093878293) (lf 3211559) (lf 4093878293) (lf 4093878293)) (node (lf 101716973740197) (lf 119856968712216) (lf 101716973740197) (lf 101716973740197)) (lf 14832738507) (lf 1612349146651181094))) (node (node (node (lf 1630343) (lf 17114734831) (lf 1630343) (lf 1630343)) (node (lf 99517413499043) (lf 3473751) (lf 99517413499043) (lf 99517413499043)) (node (lf 846779546229620890) (lf 16644784218) (lf 846779546229620890) (lf 846779546229620890)) (lf 52232641470535)) (node (node (lf 12013707411) (lf 1153058409375531192) (lf 12013707411) (lf 12013707411)) (node (lf 8560118005452542083208) (lf 3441023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12685090993) (lf 14832853205)) (node (node (lf 31338296188951) (lf 3383707) (lf 31338296188951) (lf 31338296188951)) (node (lf 11216124826914795126800) (lf 15301927012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 98531217785703672605851654) (lf 1153043565163184288)) (node (node (lf 2214846491) (lf 3309873) (lf 2214846491) (lf 2214846491)) (node (lf 34638307680279) (lf 131952670539816) (lf 34638307680279) (lf 34638307680279)) (lf 7449731147) (lf 136904835916005))) (node (node (node (lf 1417361) (lf 1974385) (lf 1417361) (lf 1417361)) (node (lf 56628003282983) (lf 3162467) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916399665309) (lf 17047683198) (lf 103916399665309) (lf 103916399665309)) (lf 999917878962176150)) (node (node (lf 46732801155093) (lf 2089087) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550758563) (lf 12080685108) (lf 12550758563) (lf 12550758563)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 7969822190145161576584) (lf 3473683) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 12080783412) (lf 3557187603) (lf 3557187603)) (lf 12101424440460528091144) (lf 15504007331)) (node (node (lf 14966579355) (lf 3277113) (lf 14966579355) (lf 14966579355)) (node (lf 855784546461073558) (lf 102266795671606) (lf 855784546461073558) (lf 855784546461073558)) (lf 1712209) (lf 16040960171)))) (node (node (node (node (lf 9518817198302440767492) (lf 13429734148748914294828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2886000675) (lf 3162439) (lf 2886000675) (lf 2886000675)) (node (lf 101716973658265) (lf 139650460008506) (lf 101716973658265) (lf 101716973658265)) (lf 14698586323)) (node (node (lf 1695889) (lf 132507057856721) (lf 1695889) (lf 1695889)) (node (lf 8486322021408760414342) (lf 3309935) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11732412989545260630046) (lf 12765570287955625001034)) (node (node (lf 1237015) (lf 17249067257) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 2031749) (lf 15906349229) (lf 15906349229)) (lf 55530505150531) (lf 122610245099727)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661834773) (lf 2031761) (lf 33538661834773) (lf 33538661834773)) (lf 1679437) (lf 128108474179749))) (node (node (node (lf 1122437) (lf 139104127590573) (lf 1122437) (lf 1122437)) (node (lf 29139809902627) (lf 3211601) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584834533905444192282) (lf 138552693194836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1531270608053633044)) (node (node (lf 1712273) (lf 1859795) (lf 1712273) (lf 1712273)) (node (lf 97318121824393) (lf 3187075) (lf 97318121824393) (lf 97318121824393)) (lf 140200551833775) (lf 999920078253867162)) (node (node (lf 100615985488019) (lf 3219847) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040468655) (lf 12214919222) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 17248805025)) (node (node (lf 10805813403) (lf 3408169) (lf 10805813403) (lf 10805813403)) (node (lf 101716973625493) (lf 16644243480) (lf 101716973625493) (lf 101716973625493)) (lf 15906513101) (lf 128108608643271))) (node (node (node (lf 684626317392527492) (lf 132507192058063) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905692598437) (lf 3391835) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504349) (lf 131956697071716) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446358086)) (node (node (lf 14161207443) (lf 208915598770236) (lf 14161207443) (lf 14161207443)) (node (lf 32438747488291) (lf 1105925) (lf 32438747488291) (lf 32438747488291)) (lf 17248526513) (lf 121510733455565)) (node (node (lf 10330428900450345598984) (lf 3195149) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11879702697) (lf 16107233392) (lf 11879702697) (lf 11879702697)) (lf 127008023044291) (lf 6913040483)) (node (node (lf 2080595991) (lf 3473717) (lf 2080595991) (lf 2080595991)) (node (lf 11437260579666835947542) (lf 100067638165556) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 100949364644900102929465414) (lf 136904835915945))) (node (node (node (lf 1679493) (lf 62129722499121) (lf 1679493) (lf 1679493)) (node (lf 56628540203047) (lf 3342691) (lf 56628540203047) (lf 56628540203047)) (lf 12685058221) (lf 14564384981)) (node (node (lf 83418980840616371454885892) (lf 210015244501054) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7315234859) (lf 12483338298) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 50031738724379) (lf 3195157) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 12483436602) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 59930162520133)) (node (node (lf 8191210140627843104918) (lf 3440955) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772715033) (lf 119858981978166) (lf 31339772715033) (lf 31339772715033)) (lf 12396716465226540220432) (lf 16040878283)))) (node (node (node (node (lf 1204359) (lf 16175177901) (lf 1204359) (lf 1204359)) (node (lf 6644129827) (lf 3408201) (lf 6644129827) (lf 6644129827)) (node (lf 16711622825) (lf 15301640264) (lf 16711622825) (lf 16711622825)) (lf 14430134467)) (node (node (lf 1433759) (lf 141303419314385) (lf 1433759) (lf 1433759)) (node (lf 26940786663461) (lf 3441009) (lf 26940786663461) (lf 26940786663461)) (lf 12819325087) (lf 12765570287405265141786)) (node (node (lf 47830836387863) (lf 17249050873) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 17046741118) (lf 3288719399) (lf 3288719399)) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 1286173) (lf 3277089) (lf 1286173) (lf 1286173)) (node (lf 31339638464533) (lf 17046839422) (lf 31339638464533) (lf 31339638464533)) (lf 6241787981) (lf 1044961022799544484))) (node (node (node (lf 1105927) (lf 62129856897103) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 3391829) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399583387) (lf 126458199326806) (lf 103916399583387) (lf 103916399583387)) (lf 119311307415701)) (node (node (lf 3422724115) (lf 141303956185305) (lf 3422724115) (lf 3422724115)) (node (lf 101716705222821) (lf 3416479) (lf 101716705222821) (lf 101716705222821)) (lf 12819341489) (lf 1810525)) (node (node (lf 6715326495144419672198) (lf 3293443) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 1105992) (lf 12819226791) (lf 12819226791)) (lf 47833655337027) (lf 14832771233)) (node (node (lf 10805813397) (lf 3522857) (lf 10805813397) (lf 10805813397)) (node (lf 828761849185206420) (lf 100066832859176) (lf 828761849185206420) (lf 828761849185206420)) (lf 8707854109071898132676) (lf 128108608413863))) (node (node (node (lf 630801) (lf 17114718439) (lf 630801) (lf 630801)) (node (lf 8412490009117514285188) (lf 3195229) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810925) (lf 131956831289446) (lf 68723570810925) (lf 68723570810925)) (lf 12617996332616565440534)) (node (node (lf 1220629) (lf 1711436585126035516) (lf 1220629) (lf 1220629)) (node (lf 102816082665643) (lf 1187845) (lf 102816082665643) (lf 102816082665643)) (lf 855787295642878112) (lf 139103053766813)) (node (node (lf 119307280507029) (lf 3326221) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030833321) (lf 16912539772) (lf 132503030833321) (lf 132503030833321)) (lf 1035945575395639430) (lf 6913024035)) (node (node (lf 6375596055) (lf 3408183) (lf 6375596055) (lf 6375596055)) (node (lf 105015777091763) (lf 117659824472116) (lf 105015777091763) (lf 105015777091763)) (lf 16040730831) (lf 136905372803241))) (node (node (node (lf 918828892453732484) (lf 13577312605488510795824) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 96218610196643) (lf 3457381) (lf 96218610196643) (lf 96218610196643)) (lf 16980091037) (lf 14564384921)) (node (node (lf 99516339626131) (lf 140203773386943) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009381) (lf 14228168788) (lf 4094009381) (lf 4094009381)) (lf 14161584323) (lf 69825364418591)) (node (node (lf 10404224882845128286226) (lf 3211543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170915) (lf 14228267092) (lf 12148170915) (lf 12148170915)) (lf 1486237360290627659) (lf 1603340847750594628)) (node (node (lf 10805829789) (lf 3277117) (lf 10805829789) (lf 10805829789)) (node (lf 101717107974313) (lf 16644489270) (lf 101717107974313) (lf 101717107974313)) (lf 1080978823360118928) (lf 130857723248810)))) (node (node (node (node (lf 1597587) (lf 16980484301) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 3539273) (lf 12013838499) (lf 12013838499)) (node (lf 1531963) (lf 16912449608) (lf 1531963) (lf 1531963)) (lf 8043744303020015894674)) (node (node (lf 1187857) (lf 8892402629997261095088) (lf 1187857) (lf 1187857)) (node (lf 26940786647049) (lf 3359091) (lf 26940786647049) (lf 26940786647049)) (lf 17114325175) (lf 121510733439179)) (node (node (lf 84022336846697872777953286) (lf 2105597) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 1187975) (lf 4228243499) (lf 4228243499)) (lf 97926681115943859833552900) (lf 14967087321)) (node (node (lf 6241361947) (lf 3195173) (lf 6241361947) (lf 6241361947)) (node (lf 11363446580124630417428) (lf 102264782405656) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 61029808365639))) (node (node (node (lf 581639) (lf 69826438291535) (lf 581639) (lf 581639)) (node (lf 88255274378863047984037892) (lf 3539285) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102816351084699) (lf 139652339056726) (lf 102816351084699) (lf 102816351084699)) (lf 972894631594852500)) (node (node (lf 5570256915) (lf 140754200363224) (lf 5570256915) (lf 5570256915)) (node (lf 128104984289417) (lf 3539325) (lf 128104984289417) (lf 128104984289417)) (lf 12819308705) (lf 68725718556749)) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 14362402902) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 17248755873)) (node (node (lf 14832345237) (lf 3309867) (lf 14832345237) (lf 14832345237)) (node (lf 34638441930791) (lf 117659019165736) (lf 34638441930791) (lf 34638441930791)) (lf 6376005711) (lf 8781695141208057757862))) (node (node (node (lf 630813) (lf 17114718383) (lf 630813) (lf 630813)) (node (lf 1368103) (lf 3277151) (lf 1368103) (lf 1368103)) (node (lf 12685107373) (lf 16644964464) (lf 12685107373) (lf 12685107373)) (lf 122609976631447)) (node (node (lf 46731190509587) (lf 140754468831420) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550774955) (lf 10201636888) (lf 12550774955) (lf 12550774955)) (lf 1153025970560958624) (lf 16980353229)) (node (node (lf 6789122479188201341064) (lf 3260687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466419) (lf 10201735192) (lf 1466419) (lf 1466419)) (lf 44535120453641) (lf 15369789635)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (node (lf 855785096552530086) (lf 131953475846196) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966972615) (lf 1117024664621465768))) (node (node (node (lf 385031) (lf 141303419363565) (lf 385031) (lf 385031)) (node (lf 127005338443943) (lf 3408231) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 136903762026649)) (node (node (lf 117108525703317) (lf 1153061708313116862) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611234469) (lf 14630821978) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 14967070927)) (node (node (lf 120407194837147) (lf 3408153) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388627) (lf 14630920282) (lf 12282388627) (lf 12282388627)) (lf 120410282221763) (lf 1603340847750348836)) (node (node (lf 10805813401) (lf 3350935) (lf 10805813401) (lf 10805813401)) (node (lf 12416639129) (lf 116560715481146) (lf 12416639129) (lf 12416639129)) (lf 5704933443) (lf 1941613))))))
set_option maxRecDepth 524288 in
private def p2471334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x360e49288be9a9334ec4e44d1d95f22c340028147039e043c0008acd1a92048c68e89749b0319c44614d7d873e35de4e5893d135e0a92683c02d0052341a6abc671117d35266bb8ae51a922b846ab8b051afa0f3445488ab081a00b40158029004e0a944d7893d146e29cc317877b15ea2c043388d7f8f8e23126bec02b004e35ee4ea8947135a0a926bcc40d1181355e016802b0052009c15289ad135e251c49e89d514fa28dc1e688a911561ea4317853315ea19c430686689a9335dc5728d57160a1f3c6a44d77805600a41b0839f079a35d664589c89ae7243c4604d71893232126abc79d03e22b3c016802b0cea35b458a8d5711520d845728d3f0faa1f5c5808b090ef620d453987a71adf24f453f4d57805600a41e689d5128e27241cf8ae51a7e1f545788b010e9e355a6b6c675121a1c1c3a486670cd6174c30b85549ad71ba43334d6786e60fd41f04d658e2619b2499c35b09c10f2641987bc800b051c0e7810f000a0f2408c89329907183c6b2493395d22b8412f81f1005600a4586840519fa0f8c1f28ae506be0dec23f8aed1ace0e8c4e5893d142e320c4998b049ad3162c35a4c83805a009c3e78c831a1314cc6844d6795ae009422584511622246446f88e109c216d41aa89a98dc201da499c05915aa00ac014800300022b341d189c9128e27ac5208427063a09c44d389a9125e24cc4c5895d02f21bac0444d658d8e1aba4e9c94513a5358e20b835b0591356633a8cfa9a87251c56088ec9a0711d403b43c9839e016456a8001159a0f240918d0312e90f2657c800515c2043c1e48b0d1a861f543e78af116022c143a78d589ac318bc6afc94314793576539877a9ab724644614d598cea355e016802b004e1dec5388a73128e24f454f8a17115a15a42fc85330cd135563bd8d538c5e354653b8a9b1475353e317839f1a9b28f46a5ca6513a1350e20b8d429a9319d469f4d47942e351655b8a369a8719d44624d419a76285269fc411118934f665e89ce9a772b0c5604d39955a2a5a69bc53d0f4934c63a7877a9a5f2aac4d44d0f8802230202dc8450f79001602d825f028e073c087805915aa00ac0138001159a001408c8ae9161a343c15489ad135e251c49e8ac1139634c4576817706f634bc4c583e70b7224bc23f84a912b62c54044832511d934c667e8d2b15c934961b1839e9a1f097c5748d25062e33f4572805915aa00045668d310112256c497898b02ee0d8c6918d0f1a6b109c699c94713d534c62dc8d309a5f0dec69783e69a632b5c567840107ca127424d809c9a5f2b5c56784a7094a0272696cd0313113476495899300b22b540f9400580b6097c0a381cf021e0164015802700022b340028ae9024625dc4bc892f1266262c4ae8177161a33f45728d2b139624f44d78d1d055134ae1b18d29805600a41cf4d278802230a68ec25f19fa2b941b18ad5159a0c5c0448d231a1e251c68e8d2588fe10041f24d23867e07c422584511622100448c84e09a3b0cfc0f889eb1582109c22584011a3a1382682c5690733346c4da400580b6051c0e783c9079609a41328005161a0e645784cf7881a23121ccc05915aa2b34682833f03e200ac0148cf7142a285c4a3893d13d62b044e58d23084e0e645768ae51a3a117420684e09a470cfc0f8802b0052112c68e84e11a4310341cf8ae49a3f1f1c45f4d1d921e248c58a8b09107623b268dc9431439346640c88de9a2f150c32785cd0f4934565228aad158d344e2068a1392462302002cad5005a00ac0138005159a0aa44da8943143a2bc467b8569011215244ae8aab142534360448d0d12b53446578853f0ad11bae30186eb0a86193a687c02b005227241cc8ae519fa2c32686c92f13760b4202dc1cf063a016a685ca1b1a1315a45784d078bfa18ba682c0891a06256202dc05b00b22b5400182d11372340e495899303e533de016802719ed34062fe8af499ff11cc2704cfd86e60fec1f14cfb924222fa67cc47311bd33de2b485bd0ad933d61b18451073533ce5618a7c99e316c403b4cef8a2e1dea676c74f0ef133ae4868ce98d02230a673c5270c6e0ee42388ce588de01da668c5a719a1338e30686710ccd33863cb87950b66209c03b4cdf8f2e1e542d9852899af178466b4cdd85ce1ff266dc33b109e027266cc8450ff9335e19d809c99ab242c47c4cd38b521aca668c5a911b9333e45984350d5d33363b088b49997047408d8c7e99930f343d38cc793b6331654d8a829987035c3164cc1845a1e6265fc18d0d5d32f64a08a76997704641e74cb98a2e18aa65bc269079932d66538a40996716d43fa4cb1887222d2657c93d13960e72656c763116932ae496800e995303843164ca7928e28d2647c00f0476323a652c61d0c36008a651c6d500ed11b62368c8899431fdc3fe830f0b5201da64fc85f10ba027264ec95b1937018c4a7c92f129d326649580e1125324a40074c978ed2162c3fd4c958ed21dac0114c9381d232460078c8f80c624a4557894c991b2abc4944c8b95862752644c821103e01da643c5890e2a1ab2642c37508ba110a641c8b118d9320624288ec98ff09b41378c7d801e02244968ab112b531ee4ad808898f3233463bc93f157131d627c84f50fe931ce30b8619004531c613d87c098df04b43344c6d85021f02635c031018a06c40c7808b00ed) (q (ReplayFast.packedGroup 6 0x230c5608af10cf62bd46ca849f162a11fc01680271b4628dc49e8a171a4126ce228842880b329f45618a148003009c014810f079604645748001124a10045668aed00b205444d989eb15c934462fd8d4e93d710045668aed06c600ac0148027073e27244e58947127a27ac4d78a171b62367c12f8ae107ca0aa423f8d23085126ce1e5811915d2043c4928401004e00ac6b38cfd1a2211fc24f825f128e2c5453e8ddb15c20a946d08af080b300ac014897f130624f44a089cb1366286c02c8d249b4300b401389ad136a251c4a18ac1143a3486477864d0ad1342e45887f69a0f18546de43cb95f2372c1e54d0587d2230a1e5caf90cea249457c810f005600a46e08d2715ca2ba41b08d07162a36841e58d0515ea36fc1cf4d05805a00ac013860d0cd2230c5788533082e2b8468282a49a0f37045728d2715d20d84016802b0052342c57a839f13a2250c51e8d070c5e2bf42fc87110ccd342e6e08ae51a4e2ba41b08d0b1282273c6904da19b822b946938ae906c236846908af51b7f27444a18a3d1b7d342e30686690a6600b40138d0a9bd313cc2aa4dbf805a00a46df4de788d2238a6f2c18d0891378e4128076936f11cc4704945928a26da6f0c83f11d526c655689b09bbf108c4684dd59aa633ba000c001161936d63ff88ce9a5700b40158d3092b720944524005905236d2000c00512b60464574810f000211fc6ca8ae508022b341f28aed124a10844608d2b07e23694570894714fa3752211cc77139900064ad811915d20014087842307d2000458a890f093e36946ca83e5128e2b9453e83f1118237545704ddd98ee28e2000c10f000a256c08c8ae908460fa44928da5128e29f4560800115ca0fc45708ddb9182363c3eb87d5160a2bc45848b010a7e376641a8dd78e9e1e92000c10f19fa097c4608dd515c22bc40e7802d0056009c47780010c9a34141514dd584be0a043ea8b0515e22c046e9c53f1ba31d3c3d44da587d228546888ae507e2367c5704d1194e228544d6802d0056009c67e825f1182367c57082a31a222c143e387cb15e22c04584856d10de1dfa688c02d004e34426cfc02d004e363c6888b0495ab1d3c41a87a68847009c0148151130625044d98a1b00b22b94695897f127a272c0158401159a2bb4211839e959b124c6d243c785021ef202cc02d0056009c67e825f054a367c578400180b22b540008acd11de23b437a86ed06360f1a6e7ca73135d373638c886111f134966928ae49a5700ac014802702a20e8c4c5cdbb12fd256e5868059039e0004566895b077a048c4bb892f131605dc57c80051a56372e1f489251b71372619b809c994f329c5604d2b8052009c0a8897f127a272c6958ae5124a19d46e24dc78f9622fa6e2c3fb1185256e57c800515d2256c1e083cb1b66371458645c18b8223aa6e2c02b0052009c0a88983128226cc1528ae11b87105c6dc4dc1881a230a6ddcab71395256e002810f0052009c4ad83c302a225f44c1894712822b0450d8dbb162a2c34016802715e215a429987070cea19aa6ddcdbb161936fe3178d070bf22bf46dec6fd0ccd36ee6dd8af09a4300ac0148d21118536ee016802711de1ba433a866b0a6615a26d0c02b0052338c37488c3081a3684572495b9b6600140b5810f12b60fa45868db98cea230a6dbca1714e72adc539495b8052009c0a8897d128e27541e6836106d22b94576895b1ae22c526dac82b00ed261653289849b672494586495b805a00a4013815112fa25fc4a3893d13aa2b0451b895a93132abc4c44cdb91de1734476495b91de0f3437488ab161a18bc6718af4878f02240bc895b028f2ac44c54005839e043c0a38005078e046466d4db1805a00ac01382a515e22b842b4853f1b1e2c126d5c80119d936861cf8dab139135f642388fa99b72ba40f8805915aa00040f98993125626240bb8db1161a249466d8b11005635f46d08cf515c9336e492802b0052336c57283631afa0e7a66dc91f15ae2b3c24d849d013a0094239837307ea13841d983e3060a086c155825706ba0a3441185f30f8a336c44d4db195d200ac0148b0d080224946ca84db15ca112c6be83a29b5f193c2e588ea9b5b20ec4754dab928e2b044774da986b6137a6d3c6ff0b121ac26d2c37b07c135f601580271396274449e8943135e28f46d18af50cf6230c2028d7c9b4700b40148d969b4300b40158029004e33f41fd88c30cf62bd457885fb0c5e28dc49e89af142e0a946cfc56915c214fc1408b049b3b1c2c6cdc85d11f1366629380769b2f17ec3174d9586e60fec1f04d93928226ca6b6c8ad13922b0c54f4d2d8e1e34762c486b49a13148431d4c9f905e01da1e3cd1d08fe2be40a381cf021e0164016802b0052009c0008acd161a0f1c57481230802359c4bb83e115ca24bc1af88b3073e262c4e589d102f224f44a18a17147a341c57a86711a1219a21e3c47f000a051c0e7816b021e016456a8001078e35b45828c9f1a5935f61528ae0993f07c40158029004e327c57e8d7d1b23243c6c7c7cf082e23026b6c05915aa00046b68d2d962a121469681769adb1e740f88acf1ad935f65708d8f1afa2b926c7c90f0056009c20688c30ce20a9457a89b71a0e251451f4d8d8dd223aa6c5c6e311b9327e56b8acf0e2207bc64f89009b132adc55a4d87927a2ad44684d858cea) (ReplayFast.packedGroup 6 0x43c4ec84191dbd3bfe6798ab293b31f443e387d517162e1c5b1883504d223ac563893f13b22a041e888a90f4d3bf61b083e9015a02ac477847f09ba105c2258b6311a208e455f8efb93a60e6a77cc8711def2b0477acac315253bce43287f49de30dd42214eef820205a2776cdf511a13ba67748b8e9dd723346fa88ea9cab02b40558e551566251c56088ef08fe137a72ac0ad015639544684ee9928219c4200872311853b9e2498b6e9dcb02bc05688bf0f9622843e88b870ffe3a9c5c14ee3880e059a770c6db12813b7e0458b1f00d22b6c09b801f018614ac31f4edd86f6110276cc0d71db13b6e07d83b89db3141431f4ea7847233b26f6cded13a92506753870712813b5e11c877a9dab1fc42244ed38cf237ea768c29710e53b3e3e388649d8f1ffc3bb4ebf8c5633cc51a4db181ce0e7a639c2690f4d25065cb8ebf1d4e2ddc37486b70e3e1c8c37e8b7f0bfa2e3c46188bf18e62e1c6e08b671b62250420b8b6292832e1c5c1874f04722dcc28b8cef14e229dc4a38941153e28ec456863106c2039c5b5840716bd35be13488ad0f4e35bc5504db18bfa1f543e88b63171620d47638b6b080e2d7c0738db10c593b1e41a85fd04d210645af80e70c5a28d44a38a4d14fa2b0434787a70ade3b1a766c3cd1d972b1c761caad13b13a165638e4f955a2a02639c8bf1186023c58f8adb0f9e1f1c5b98b6317063a143ff87631d860d7c45a8e4f18e61fec1738b6f06c60da45b38dc516d53b0e2fe88c3117e2dcc3e78b630f8e2e0c74287ff11be112c1f48ec31d9237045b34ec984720e6c69e8cee9d871ffc46183e90ee2237c2258dc116ce0e6c4e489471d853a1628b840d08322d9c5af823901ce3a143bf4ec78e9a1d3c5c1881911be1fd4231883316de12144784ec5825a0ffc0b34ec3949a2a7c560868f115a23ac2b7874d10661fd2760c7630fe93afe753806900ca1bf43734ebd80ce2b6c10f82549d77292475cca6513b93ade5218ab715413ad607383fb16cd32d62fd853f0a2e193c65a862a9d4f1c7c7534eb386e63ac63ad88b49d4f2e3c3918ea711853abe22588d09d4f2dec5bb86e90d6e3a9c20c8b5e9287250c51e8e889d5b17ec3e38b73170e14fc6dfcdbf1d113a9e2068ea716cd3aae11c83a29d5310345b34ea78bf6039c7448a35128e290432881191d193a9642b88fa9d47035c07383b516cd3a8608c86509d3f28d474ec119128e29043284e939d260e7274dc0af015a211c40988a09d331c043a34e978bf618aa6bacd75079d3a5605680a9080a391a749cdbd13913a4630e818e9d1f20cc47c4e8d88022daa745c41111813a262fd862c9d0f0a1c3e14e859aa218ca741c6cb11c1241648288de9d0304645af4e7f91aa31de63b8a749cfb0fec1b983b29cf702b40548405059539e623f848509ba118c5b74e778a2a1dda73ac605125139ce13487a89ce3019456d83b307760de40834e6f93aa2b0c4be4e6d96362b5c04f80db01ca324269ccd39130132ae3388b730a2e2dda2aec6530aba0532496cab1125924be49785111955327664e80889cd704643294e6986c20f3a733c5fb16f53996071839c9b2f039c6cb4e6384be1e9a4a6c94d00c5398637487469cbf17ec72ec0e70c59396e28b87769257354c3bb4929925624a272cc47f0896137272bc53f0c9d395622584e09ca7039c1ce4e518a2e1ddc6a8862a9a5b18546964a8f8112210c4b08a61151d393e45a85011c6e1a7c46e4a21955e2882726c4f50b4a14ba6c5c60f0d5d20a648e8e4d1a0620a46c54e4d91c2237c37280049c971d3c4228c589c9323445598947158232024adc5f512b5033606681369c8f0a041644d0388ee340a722c5af0b561e4a721c6150c1a1b9a720c851050a1ef271fc3fd07bd38f671e86df105a237271ecc9f1c7138ee10186e10e8938e646e88df0dc2340a71bccd10b1938162a88e049c6b16c42944e338c2e153c71987bb0cda21444278135013938ce010854f0f761f04428828a9c6319d461a4e2f8cea304a716c5b10a5d38ae42888a29c5302ac0578b7b0cea1d22651ce23105a20bc6514e278eb61e5a415ce23105620a4651cca300ee389623b88e09c47237446f8475194538861f8804b02a1387e0ee81e909b9328e36b8ca29c3b127c47e4e1b882a386610281669bdf11cc1da49cb9bde272a70bc7050e81385642287ba9c270dcc1f04e1184be0a92707c83311d538361aa82ca9c1709e41f14e0991660f82703ca9b1435381642787ba9c071ffc3c94e0186ea32b26ffc28707c537f620c88c29bf7104c4614df98ec61eea6fbc8cd1beb34ec5594df18cf223126d9cb0d1b6637c26f9c94714fa1ea26f8c00115ba33a620c8ce899ab211c66a4def956e26ba6f6cac314e137ae68a864e9bb72ab45224dcb84d20a926dfccb50c9d36f65618a409b63329c4754da599e629c26d1c7cb0fa2368c582400180022c326d1cd2b16013686044848f13f7257c54689fa93eb2ac44fa4d9f8a7e1e926aec75d1169353e12887d30eba349640887948b8316fc2e04d23881236a2499c409126534862f3856493d70dd422e83b292c710241ad84d69277298c1e5c0891276258a000c3cb00020fa449289eb15ca0fc4570802d005623046cf8d8f0faa285c5828b01127a1d3c6ae49eb821e0f2c08c8ae900020fa44928da5128e))) (q (q (ReplayFast.packedGroup 6 0x3daa7b7c36306c22f9a7b6c60d0ce218f27b5c4a108ea11dc25b809d15a6001403b88dd0b5a228274dc90b1d353da611c8f611d4d3d9e5a9809c9ecb07a43364f6383661aca6e7cdcf0549256655789589ec334f41cd4da58f4a36943bb4eb7915a3adc3274f5f806200d43204f558112047c4af8a8d12f53d261b1839a9e7f18ac6a8877a9507043c3294a7789520f9a51cce8d0c9d240e48188f8874f39c436583a6946f114455c88d4874f39c43638b931e9228e45c38e7111a602bc05586b716ee17ec49287490d022d7c5b9853f14ee2e0c79f8b8b15063d543d587a50e9a1d543ab8a37156e290c32983a7172e0464780cf0116d5250e073894315790e9e12f8f550bf602bc05587490d022d7c5b9853f14ee2e0c1d387d5117a2d8c1348b6b146e2adc5218ac50ca623b40878f5b88fe0f9251bca37156a18ac31688cd0a2620247364f55906620d447c8b96950717ec0468b1f14fe2a0c55b8a9b146e291c316865301ae039c087811916ce2dac67e837307f623041db87d504960a3279fcb870bf614fc53b8b83015e02b43e88811114929de05780ad0e9e145c3158a35146e28ec5618ab7153629f450b8a770f4a15a479a883300962e2c5b187d711452b0634f88b4948328d408c8ac31482194a51ccb731e92234c7388f57172e1b2c5c986c716ee17ec7aa87630c8a02340338b1f011e1adc7ad8833108a2e2c63c8b83124a0e9e05780ad01561d243408b5f11820e9c51a8a3915862ab45608ab91e7d0e9e56d8b1f0c5a18ac0738505074e2d9a63cc80118f13d765568a389eb71d8c3dd85530042186c2c587fd0d6a0ba47acc43f11693d5e48689d49eab39c47a486b70f8e1f2c5c18b8b16e63c9c5c988010d8e2ddc2fd8c798a2e18ac63c8a389d5321c47548a948c9b19342b54f53919a31dc3bc4ca5955a29d21d3c797074e092c65288b49e8711cc1dc4981955a260275ccf431591287675c8a1c9ea3243c47e4f4f921e230a7a6c9231b8d3d2e4918dc09e932e3c46989251c513b5e3a78ed69e8f20046ec8eff11993d1655c8a19955a28624efca0113bd3d0e66287a49e83244c47c4f3f91a239644764f3d88fe137279dc7f308913ce6068818e9e6f185445a4f358e9e200472d4f3386f622d2798c8330fed3cbe28b86329e5b0d7c6564f2b922a23e2794c41509ad3c9e3658e709e4b14fc791c64f0f4a3a366628a469cf302b4055847f1cf23a3426f4e79815a02ac73c4f218b1a1fd2738ce7111a602bc0558f130e913c7e13d87bc9e3b0dcc45a4a1b9536286c2b44f1b906623b278cc47f07bd3c5e1ba8d5c9e2b0dec6ae4f13924a2e3a788cac910f23c3e54d8a989e1b0dd445a4f0b86f222d2784c60d0cc939c646987331ce23c1e7148b8e9a971d6c12887c90f2d28f651e8d4b07393a062398b669ce31ccc5bf88d300ce019456d80690d6e180c5c7867b0d022ddc3738b5f16e63a045c185170c5628d451d8ac3153629045268a7d158229dc7838b970dda193c750868f196a14cc5b5856f170e383c3b187bb0f8622f43e7828716c6095c3fa87ff11b61dfc11c8e7116cd3c1e47c883310ae2e1c6ebc53f1bad3c1641a853f1dc337ac4754ead9d760f3a740cb8f00d2019433d86e716e61a045af8b7716fe180c39986b71d022e5c3768ead19fe2d9a756c0e71d123ab451a8ac314822b0432785330a7e2e1c3ad8e0f0f753a065c7868116be01a4032867b0dce2ddc39988d30d6e23f423f8f0116d633fc5b383ed1d0133fe05680ab081a33fa30fc01d0042187a740c11901ce0d8474483cf1cab322c51a4c95879e332c1e6495d92ba02225b7c1190a7e194a4ecc7c50f25275642b88f8928f20cc45049418f261ecc281493d85ce112247acb1f15b63252469ce55171e3c045b5890f1dc22e4c4ec8b7b12821adc469847f09322dbc1b4893d1dca23445b3844b081a23d249ecab3128e275449e893f8cf6230a49ec3e908323a041e748d393b22dec72a8b8f1e022dac48788d3171602b405584df09ba0fa420684170832112c5b38b6316be23ec1b0811910663c145598ab51572251c49e893f13aa2a544e683d1073609a41168239052e2e1c5c188730f8e1d6c3ff87949e0b112c7708b931e071adc4684f01921e02b4055849f1dd3100426f48f5815a02ac26b88f509c13b9622888d09ba7183c45a48d39caa244c7708e5513b22dec35b8b93015e02b40558f0116d63b9477484df09c223dc22588a311421ffc4698ab3128e29f45c787cb0fa21f5c5c38b8316c62dcc1348dd29dd310345c74ee5972602bc05680ab00ce01945b38ee911ee126445188a116de11f43ff845109c2235455c893f171e29d420b88bd1dca2d8a774cf0116d62d9c1b08b93015a02ac26f84dd07d2112c7748ab3128e2e3c4ea8417083223ec5b18b5f109a04645c3826907a13ba605780ad1dd2235a780c49f1af93ba63ff884711413aa649e8ab5119932360078c8d132539564ec8941011e022c363871c93b3276439187071dc22e4c5cb86e90d6e39524ecc7231dd21c1c7708b93172e250437486b7171e2dac3068671117e276433485331d522e0c3e887c70faa2e2c5c38b63106a09a44758efd9d0a1eaa754cf011dfa3aa2780cac1158e251c49f8ab3150223344008b8b0fae1f2c5b18b871dbf1d3c73949d98ce222fc1f48b6b0c1a) (ReplayFast.packedGroup 6 0x3e4ff800e81132984044493794c224da4a9ca8d12a524e65468938926b2a3449a499195562642498caab1261279655589e493432aac4d04979955625e24b8caab12e11d66558875894a72ac452b4a239562288a4ddcab11375267e558899e92df2ac44b7499b955e266a4fccaaf13f126e655789b8934b2abc4d24975955e25d2513caad144d293e55b8aa089e32adc2784219956e0862060cab70181293655b8a4e93db2adc4f64a05958628124b4cac312d1259e561896694032b0c5264965940225924b0ca0112c127ce50089f2930f28044c345a194ca16820d6ca650359257e532895e949329945294a2b94ca29222e7ca9b0b9d22b655488ac94532a9c4564a27954622b2502ca9f1159280e55288ac8eb329a43ac499b94ce1d624ccca6f0eb12646535875892d729b43ac45cf9456173a4b4ca290b9d168651385a089e328142784967940613c210cc999043125964cd8218835b26440d640c192ca03024b0c96b0181257e4b480c092af259c060408992c202224a9c95f0111018e4ab806292a32544031493992a6018a007c939001d24de49b800e926b24d400749319262003a66ec76b19b9339e01a8ce6892320d42484f5390023d4a6d2c74f1b4925063b289409c67006c7194ccb8076332a63fc03d18fd3e060238f809057247441550098eba40227c7c37d1f1d3de61ff8f789c831d9c7204e3b923e38ea090c03b02410d1e052834699b31d8c66c4349814a0d220f9c0a303e503b601480ec81df00a40774345814a0d1211ec02b047908fe015823e824700ec091411f8076047a139c03d04e509c601e827084eb00f413a4545807e15122a4c03f0a91151e01f85468a3b00b428e451b805a146a2f6c0a70bd90136013804c8bdf029c2f740eb805203aa7e4c2ff1f9140b648c8fcca05710344f54faf88123eba67fc91919fd37a60238de89c6b00d471a4e958f9e3a52716c0351c59033602180cc8aa7011c2a94557808e155a2acc0470ab1155602385548a5b00d42964051808201422fbc0af0bed04160188104821300c408441078062041a085c03102150d76056835c809f01040274cd7808e335a09bc043026d04e60218138827b010c09e413b808604ea148c04505210a2e022828a827f010c09f4529806a14a2086c03102190976019825c851f01141474293808a0a4a146c045051914be01a852e8a5700d42954531806a14c212dc03304b5095e019825684b300cc12c4255806609527e5c0311f95393601a8e4ca0530dec7c950278b121ab2812c5890ff5408e2318e8294eb29d461650218aa21f0a80ec7470e8208143414a7594ea40746c74fcf9dee23b253aca75203a30b47d5c4171f5537662c487f4953307fc2704a818bc617544514a7d913a175c4524a75985230ac6168c11203a105c7d48c271f9e1d3c53e8499186220d423f88ed158e2b245568a9b14ea2a0454c87771bb2407e2ad8870a03b2494616501b8b121d8c42c87f4a03316242f250178c2a199280ac3ed1975404e3748742a0231f9c3ca500f882e3ea24e6caad139940361278794a01706bc26d500990361fd42d28792a00f079c22150058bea1d1a801c815102e01da800cc8911bd3ffe16f844092b325640444ffd8afa1fd27fdc70111f93fe637488fc9fef14fc7cf4ff58b621e627f9c70711f9147e2b5856d09ca147a7f8c45911a13fbe1938325079929f653e8c2c9fdb1d8c3e14feb81c611641ce4fe9849e0b7c1884fe783520e724aac06314c225527f0c6ed1fbf180c3274fad8e7a229255ac89d0b5e228a53ec417124a230457b8b77082e24947ef8c2f1fc2308c60887d50f9e1f5c6138c29185614fc7f38c311bb229fc53e8ab715862ad45498fac9fcf1d3c47d88fd10661ba429f8f230e023e827f2c36102320fb41e88ebb0ca93f8e6c48a429fc324946e14fdf88c6237c47084d909b60c242da81bb00ed3f7633c88c29f373e6c4384fdb8faa23127ecc20309b93f5e3a78c26925b24b40074fd5868a253e031894f1385342e685844094172aac5054fd386320c5c1e64fd181ae0e72504cab114113f3e3ff8801185e3f3623188de948b2ab452286509f9703140d8810a9f93087412d4fc7844a088c2204fc58ffe3f0e3ae87949f8320cc29987ba9f7f3bdc4394fbd82322e8a7ddcd151d413ee66fa88ce9f6f112c55b8ab5119d3ed617f84409f67215c48049fb84da1d5c3d34491906e20e404489fb09213ec617384409f5f09444f54fad906a200443988cf067e112c26c4f9f9f3e1e927d5c7d711813ea63ea88c09f4f112c4674fa59002233a77acef514f93e8e2c385029f43180c6124f9f914e194a7cec8731f37233c7cccd8915293e5e2248441036632826f1c8271bc5283e5578a0e9f2b1de43bf87510a353e4e14083de9f230da424284289f1f0a1c1f34f8d8c1e1b444708d8b1f171ab418781b319a201da7c4c48d1f0f1bdc4774f859df232027c1c8a91d7223b27c0c5530ba6178444f4f7f8dca1b8c03b49a98dbe26a27bec4cb09760f7a7bdc3b7076606f40834f79893a04a41f04cdf99be00d43cb4e518e9e39426bec90b1af93dde1af88b49eeb1f5c7454aa1954222b27b9c2450f2933261348cc89d3736dc2b44dc9808a3722482c813108e3a6c4824f71806200d431f4f6b8c2a1aba74dce9b121623e447d87190e36)) (q (ReplayFast.packedGroup 6 0x14364ac850d18f545565ef883517b944b635b912ca2a7145c2b451518e9e33ba286c94d0a1a24b28a7c2ef085924be8a68a050ef60dbc497514d8ea61d44496514b8bfe180449651498fa21f1c6308c5b218320d413490c111d9451e11182e89eab12247aa514593ae2b141e788ef1ad7043c6b551438bf630fa8a0ca0514e21de289fc37d06fe2a7a89ec2870aa2444a89dc5170c5d44e605080a5055144de1e78bf6a26b0b343fb51338a2e18ac4538ceea2630c6c19282a0a25f18cc8798519129914362ff850d0c5542361e78fef211a0482896c44b11c144ae2fc8a04a253038431751278a2e1dfa892c41908022e72712c75d0f311b5e36b8e24a247039c890cafb1bfa2b7a71cc6151c71447e40c8b02a23b206446e511b8ed60b743fb51198bf6194288bc5fb144d44561b1844f01d20e72889c01b002e011286cc7970f26086c86c5111828e26ec168842d221f02d40bc51078eb62044883510d8eba20743cc510b809615b2884c75b220f1f143ca50e984721d3c753884121d1441640c8b82a19f08e43bf4f8b91d6433c3e887c718c220d462d4e3991c223747c586ae8dab281c36a86d71c713d8e36888dd10323d8a7c6d10108513d8e36888e111ba0c3c3078f5f1f1a3d8c0de807719a21acc06290589ec70c3c30786d11ebe19042d9852b00ee13d47b151038eaa1d5c63e510193e62b2a87fc8190f31434e1b190d2a1fb0e7c313c8a70c4e1dea7eec4011fb943ee41a8c80a1f305344c38a86a1ef381c4c150f59a7a0e7a879c5ff0c0224a26fec6791bf943c645f88c31a4e10645d48b9d0f8e43145d550ef825a058a876c0e7173143ae3058930a1d31dec63d859d19351b963728c88a1cf2e145a48c9c9db308e45398dbb0ef63b641cf50e58c1a19cc871c12d0ccd43863048a4ea1bf099c1318c7ca1bb19cc31d50db8f2e1e4c86cc30d04a9435e31d88e50a4e340a86ac12d07c1434e22682350735434615482a7041209d2417c819105e3dfc46e4e378c1618240b98c7c905f20bc3ae88df06160c043cc87f70ff614942ee8e36a19f415c866cd0f17f1432e14590c98042086c66f50c79a2a23aa862d057090a0fac13490c0a1871f443e38c6118b63c1460f50c19d9641f285fc7d10f2942f62428cb6a177349c5f650b98f8e306285bc419118d42d624283cea1672b1447550b18bc2154a857c7c71a1d42b63ad87c70f7542ae07f8642a15318442928502a14f1d6c3c950a58912121c64e50a3961e2e3c371494f929e0d1a850c7cb1181427e33f909d880e230a84dc10f07c142660ba8c90a12f24b44bb811ea12b19fc6fe509392e22542848cb17172e1b8e50386e50dc638e66448e38a11f2dfc00d8017003229922a3c4ed0b7a18b431580e10ab616542a3508386c6293a507d08302ed281e46e88e108ee32222a3c51d140e283c49487570a8d3d562438f54a11b25e44ae508b86fa0a32844d057210f293c56250858a3218aa840c7512101420e0a38c7aa1031d4c63e507f8c06194283ec369079941ee16c87f8a0f318fc83bc4f30cd141d61738f96a0e7040c838c471076941be08c8654a0db378c03b85270f3141ae19a8339045541a614287c2a0cf2fdc605905718cd419617390030fed418e80187f4a0c3026c2ed905f8ffa2b4c174505d808e010c334505b8132177c09b8668a0b3079c0c75057890a23ba76fcc55179a317476f8bfaa0ab00cc01883b6a0a71dac828c3771169413e442888d0fe9413630887691169412e0f58138a0933aec1e8504783d604fa822c7650f75410e1bb88b504420eca820c3b507760ddc12b503f8152014281ec05102d140ee5878b8f00ed31ae307875d0a4a162c32087f515a61acc40d8c6aa07300440098384a06f2f246058be116a6314281acbf116562f3a819cba702322fba818c0350a4a2d3a817c63f037e18ea7e4c3790c2622d2790c13307c138f61ae83091c670bf43fb4b5b89ea148459f4b27803a0de45934b579dca23344008bda96a711444008b2b0846233a5a7c385008601141f24b4b80e6063a5a3c03300620eea5a1c047008a1f0a59fc7f515a620c259dcbf71542088c1ef4b378fee2cce3cc8acf843a2b3a597c75d0fee1e541148ace965708e467a4b2781f62c8e1db83b50616095a58fc60f0b16160c34d852b0c752c762c5850295a71fd418187fc959f0bfc12a4ac398ea1d742938f20956f08dc6764ab18eca38ca557c91f1c792ab64868db880472c2c0114aa995f62aa2553caf7154d2a965758aa495472c4c5514aa1961e2a8254fcb17153d2a6e5798a9a951b2b9c5464a6f95be29ba536cb0714d929ae5818a6a94d32b8c5344a6795de299a532caff14c9027656d809c94c32b6c5304a5795b2295a020c02f008100de568803693ff00944ff4aab80663f22028c02f00a1013e017804e809b028401c804c813b2b4c04e401b8036027200cc0190139005e00b809c80472d3c0114aa9967e008a553cb3b00452a96597802295472d5c0114aa196a6008a54fcb5b00452a6e59b8022951b2cac0114a6f9646008a536cb4b004529ae5a3802294d32c9c0114a679666008a532cb430045298658f802294af2c7401140938126008a048c0910045011e0238022808b011401140418082008a01bc037004527fe5678022812b025401140438086008a031c9ff00c5) (ReplayFast.packedGroup 6 0x145c8338ac7194a2734924924b19dd470e1f883eb175e3b145fb5067983a40fc1b1841f11d6419c41988351d8a31645d791c307e2012c0738533073e15a492ccd1b13a1435e36d860d21ad326660e925b18a208e45c68b51161a0d8c8518c2d0bf6145c92c8ac7194a3d744e68a272492433c317916b0ea21d4c4028c98a4b3307428b85fb171a2d445868363083e23bc47590670912121c4198835107631ec62c91c30a66193c75b8a43229a35148944aaf955e43fe3ae90fe91a7234c92c5261806200d457b86db0c85234e05580af11a61d2a925c7510ea6492a92fc6db24bb183431e4ec5840a19dc7624e398d9638e292dcb8f161e2aba23aca07200211d44d450ff806600d487f5259815602bc3a4524f9c76004457f86cb0c2a493c35781fd031d495e36d88e0a4ab00fc01d8652a4a71654852525185520a9418b8346a49f1b2c37e8744a49b17b40318a32a2d70d8c227916aa4970d8c8699115073e326664c894ca493146440190ce955f346423b8aaea48f07f426e51c38ec61f0c3dd8289050e1f8440c87f7159e0ba43cc8075060231d48e186db0a51491648f8c64a48719f430786c70d5a1d0c2c485830bed1936732804b21a61bdc37a924311da20f44a98c7b132e47ac0f985eb0c9a053a921c8e9214a17ac438859d221548262149209084d490610782d0a47f21e4225833f09ad48f629f923b8f4a229c3274f11907a0d04788523988aa23428e5c37d239548de22992359012233a768cad510023b4467652338a0a3a5a918c31b064a0a9a917c95912ba270469790d1245b0d1c17a922b88a6233a548c48709122a3a421ca9110853c4678888eca453047c328522784d241f2912c75704c61e9a911c63b244313d490fc5a50a55487628b8c20a43714dc3274ff58eba3fd43ae87990f2a221463a8528a43317f431551ff8a6e47fa90bc98f137e1d7464b87fb0b06481c11683a101c218940bc8a270106485610b82d0a3470d8c35b86891eda10a406b91a2a42703a428990a4a4231afc36091f7214945be11c916f2299483e1b184511ca6121435f86c1214a463c0708f55223146364aa89bf08a20d8c8c6520d88a227244e98d3b157e23ac77288cf10761afc36088092149482e2438489235540c63ae860f0c7a18ec45a80f506fa40c28edc487091211441b183f123d63fac67a839d2372467c4a8822f01b217a4498853523b5482666d88ed045e074c1908d0ca2e336244eb514b86c62acc6998427064210a455c89cd23ea02244a98c7b137e263c8b88601229605e4117916aa40f14a43cc520588463b92729c3f11ca5480e274862aa403108c1ce51aba22246e28c6ccf52356463275cc83f0a7a3ae46f051ff8c0a193a8fec29d10f147ee6c49144a3f3183c5f68c350eba22d41bf837d155240c45998c96a3ef0d0c4048872a3eb00a401583a0a3e7029443c51f19bb6195a8f7c95504720686544880e833301741b181a1033246341d051ed8bf6193a771c12d0cf23b8a8f5c3f11cca434c64d518f86c611348c751d1a3a21ab28f4c8110f25479e49691b8a3cb17ec327853f1839478e3cc91e1959e1fea8efcacf0f29477630e837f1169476e64d894d18f624a441d85730b9d47662428cba8247053c06c8122a3af0df466651d58aea1a5a8e9c04b0ad147460f386b2a39f0df48e6c76b1169472e14183dea39306c40628104a38f06c4320497592ea048a8e2cbef217a310a7f3c3631fcd46368c6842c9c1304b470490e2a38720644714fe7889e3f9a732c363089e39928e0ccc50f5544d689a842ca37f2ebc8dec61521c5002600482d0a377114c46782ef084d46e6244848718f542d64068ab6a1030da485a442595722acc50086910d1e05d421285c72102289a8dbcb67002e006c00c8a8c965f2cbc45a51b58ae21a3a8d9c9ed23512c66306863e801f15d451280631632003a0e7c1cf017605e28d8c2690f5546be18c82a6a35b07540e5814ea35707448ba51a9816a10b48d3c31f05a146961b184511dca233c2cf8d35233e067c0d4842923470e744e689eea3430d8c2288ee5119e167c4e5919f034a06a47f5898b02a1467e361893914b1272e11a90d305ea272c154519d803229a28cdc019154135d66d98d291aea2ba269ac3631a69424e84980eca333082c17682d0a32f31dc46751958166181c3285193901a20246138c2b23231f44687518592a646144b9800b01d9463e11a83a098d730b43078b8f161e31448c1875d18d603fc07a863b0fee2a8429382dd00ed463611782d0a31700a401380010299462659c90951641461e0968164a30b444463d5183985a183c31e51818ada2dc28bfc9d1130a05328becf4921a645ee1178c90a2f3181c05d8650a2ef149431d517586c6434c1ce8939016a45ce4c78178a2e30d8c55c8ab3139a289c6998429084e085c168805d046a05e48b7c0e1074145a61b1845122da336c5638ac5139a36244f6911521a63b9421486bf22d226244a6516d86c611444a98959131e45b477288cf0d7e1b044a68d35a1a60bbc69a89c8a2db0d8c55c8ab3139a34cc8b48428a2d703a41d0516986c644541ce916781c205e28b2c0e922c70e84316822f229532a63008ca8a2c33314501515f8a76456a8aec74f1d9136be37a8daea2b71bd46f58de0a2b3349c5ce50bb9bfa42ea8abc2d10859)))) (q (q (q (ReplayFast.packedGroup 6 0x28043474c99890e434c1b18d2919322b146c489ed1dca2e3461686c121df1afc8c64c9996a22e34475883b090e122467a822f21a60d8c228839d1a5246e464c8a43185a445490791111dca40de4f98abe99330d8c228839d1b1227b47728fe722212b0e2288363083e27244e98d331a762afc47788eb1dca233c91b883310761ffc4038b0d16a22e3481b875d214a067c89a439988a20d8c20f8d29073a035c860839911de2b1c5628d8913da3b94467842708522d445c69037188e1adc7f386bb0ffe0b340ba868b0c7a190c8be8a27115e184429387550ff61fdc62c88590b190e661b18451073a33d411790d31a5218841cc8ac5159236247728b51171a311c7f386bb129a24e44dc8973183a46cc8ed80ec8733121c67a822f21a60d8c228839d0c422d4c475883510760e64623860315862e345a891b8958725bc4dd82d110d210b44f789f1144e29243ac84ef0d2d21a60ba816f01d90e66475883b090e122467a822f21a60d8c228839d1a5219147f580d9188e180c1cc8ab314022d445c6895d214a24c435d91b487330d8c7f5883b106a20cc243848908a20e7406b90d31a522d4c77288cf0d6e1aec3ff886b10d218f432190e7115e184c308803516860e645a28b8121490e6628290d3090e12241b18d2921ce0504242847f158647ac85289a7007e00e459a90d10732159a561cb6915863e3c04c813896ff0ffc8774a918a762a42497cc99125e2dfc5e550f78c5e3e2e6af8a289c5308143a24b7f922e491257fc5fb177924be64c8f8b124a2bfc6308e2916fe314c11c90f7125e30f292fc925040a1d143a485ad0ba617da497cc5316222e445aa89250dd20d8c6938dfd11862fe45d883e9090a497c1cf89cf139236ec65e8c8b1a7645141e7926319b617e430681d7022231ec4978c2ea4bf035c0738c2f0c1a3c2492dcf6d0c7e1b64925c4f30a5544ee63d91b91e2143de3768c490dea1bdc4928e2916fe314c5888b9116aa1ba41b18d2717f212141f590f71392322c69d83cf24c649a287bc23916222e445aa8363073e035c8608c2f0bf6039c92f8bb118f608149368f10a183183c363863c9c532c445c88b550d0219ec33a8bb1185e30f460f923d01ce1bdc37a8ac724c631ec4a989971c4627446af89851cbe38840d281f29c47039c1f8911523d607cc2f585131c4243dc8854b7f9a4e347c5fc8c5b090a0fac8604aff924a1ba49258e230cea2bfc7148afb08e92bfe9358e230cf61a0449286e90dda2dfc57f83f124e52bfe92d8aff13a2357c89d927395be11d289dc47515ee2bcc2fd912381ce44ea711c9251a4e49cc1f58363124a349c9358e2324ea2b1c4e69122a4eb0d8c4928d2724d649cc2428d751c46234c9318cdb24b608e493a86f32246273c4e48cbd1b26322c89c9267079e31ec23a892524c244842fe8111125d448e49288d324b608e41cf84752246498293ad25b04720d8c57f89cf1392364c645913924ce0f3c0eb893b92761be2939c8d324e32bac23a4e2391a61ba41b186ed1c4612146ba9271158e273457fd25b15fe08e42258f48a4e3121437686f50dee0d8c931925b04722bfc2258f49139e27246c98c8b2272499c1e7926998f6192408d914d14092bfe23a88e10d962bfa92dcb0308e9388e4698aeb17de1b2c71188e10e8216bc681524b924a496a91ec04b0bf6039c1f883631eba26044e68a270c5e05341cf8e6521a6144c274811322f5452627d85d90aa5430e3a2874b0baa17da83cce4f1bb648f27c5cc9906c649a49258f8b18a608e483c86810cf619d45d88c2f187a344460f50799f16314c11c892506c6349c5fc848507d6415c56389cd1d860e7c1e788c301ae043c20c8bb101ce04646178c3d0c1a3db431f90790db214aa7c5c9251f162b1c6ed91490d0219ec33a8bb1185e30f42fd90c31d4243328a4cd2717f212141f59149117d492e935892506c649c456389cd249611d41d388d311c21a0433d844b16be394c5bb524b939a0d8c5798b030472492c340867b15be2bdc1f88db0a49708e456c8ad1004a273465289251a4e4984575924919de0fac9255271924a0d8c47790571cf211d45798b0315d608e469386810cf619d456f8af715f634461f880e70a2e3442937cd4d0c5d49ae4928aaf10320e9c46e5269924a318492dcb8b161611d264ccc991796247c922cae316c611d650386e108e9455e38487052225327e28280d70c5d32669228c5f18ca40fc64c86e9161e2e3c9348c3b2386327c616925b18a21f8460e851706c649a461d8b8d16a22e3c5878b0d0dd21b5462386f30bfa49ac378926f139e272465e8d331a76281492490cf24c623b43a9880518f642944dd844f02de455a937c239171a2d445868363073e497c0738c7b23722ebc78882050cee49b62f38748a4d708e45c68b51161a20cc2e68835107a31643b187bd04be31ec92f89cf197a364c867886b0541497e11c836321a644541cf8c9b01c249248a68e3b997a280a64fc6db0cde183464f8e3b0e8a1d0492f863b040a04142d5801f0a5549a65c78b0f0dda1b546235267807200f45a2926584720a928f9c0a723e5498e24390d7907a23b264fc66f21ae38ec416c82d193d428e89c82391701419e10283ff09b52dfe05580af16fe1b2c3a34c99a07e326461d91c3183a496c6288239171a2d4458690a3185a) (ReplayFast.packedGroup 6 0x24e461d89970cee07cc60e8baf0b43039c729898b1c410e665c68b0d185a19f460e8baf00964682028cb8f07322dfc2d086ed00a1168662f83eb17ee0fc45d78b8d16a21ba42288363188e46f461d86f70dea16845598d331a7610a4476816b2296320c61645a1988e0fc45d78205171a2d4458684511dca233c91b86b7100e1d0c2f385a10d82326c89d4b7f8732317c5c68b51161a11441b18b7f0de21bcc5658ab9156627346998d3b19ea434c2139263045e3432565c6f30de211441b18ee5246e1a2435d86bd0852326c4f98c7b1596498a5bfcc5f171a2d44586845106c6311c5bf8ab91566273452c839d185a035c8604b7f98be2e345a88b0d08a20d8c77288cf234a201c3608a5913920e7472980d7175e081470481d30dee075c2148c3b13de2dfc76191369c1311441b1916922ea3e349314a5988a20d8c6998d3b0852498c66d81d322d90e6662f86e908fe12145fb839907d20fc45d78a59157238244e68c3b0dda317c1f88baf14b22acc6998abb1e1e2ae4102848517ee23a45c68b51161a1ba42288363188e46f461d86f51e22460c2fd8a05207621c44038809231f42948fe916aa07717ec5a88b8d2372311c7ae848709122c342f387430d9a1b2481d82eb00be45968dc836322ca429202fc14706c6017c2ca863101c244440bc82170859460e61686c70b413c465c68b51161a1adc90885a0958720044384a59971a2d445868ee5246e2b0c35b848517ee2e345a88b0d0dd216848d486f5237a30ea1cccc5f171a2d44586845106c60e644e489d31a662afc77288cf246e201c52c8ac3988e1bc49074a598d6e12145fb8487171a2d445878b0d0dd2168436091a9129a1bd44dc8c3b0c2a341c33286ad0d5e04cc27d816b008610b410382d08b4330b48c18d8b239208149214399890a2fdc4748b8d16a21ba4228836319ea0e7411780d707322aec5598f0f14b21bc437691b918762b0c6168e530b412b0e5c68b0d21ca2ebc8f58807183a17ac4384a599a660d8c1ce80d721a612145fb848709122e345a88c47218230b47299115175e08145bf8c3b0dea46aa1ccd0d3090a2fdc5c68b51161a1ba422883631dca233c7f388071272429452c86f10dea1b0c6238c3b1ca646fa08fc92f08a20d8c1cc8c5f161a2d445c68ac311de2b1c56289b1139a376c6c489ed1dca233c91b84270852201c0cf8c9b129a25dc4c48f1107e20fac5d786770cfa30ec616811f21a3073c88c4ac3971a2d445868ac307e22ebc33b867d183a30ec6168f558bf632645638ac51bb63624327853b24d1326690685fb090a23ac41a883b231e49a40708ab91eaa2912561c45106c62b0c67a839d045e3264337867d183a30ec5d7804b1e8a20ec2f4853b11d635042b54f45890e12245c68b512372141e283895c993311441b18c2d1932394c61d8677175d141e5c68b51161a114433e8c1d175e03648f58931100e17ac28388cf1e8a442a818c59f034325540d045a1975e15c61028b7e873324bc228836318be0e642b888ef158e2b144d889cd1b1227b477288cf246e109c21488070b423c460cf836308a247d467a839d045e2e3464d894d127228bc4dc897305a2020c04383411e220c748ba85ed054e1ae402588688ae315c42d0cb8f00a330ec02891c28ae3121c2288363158634a41ce90d301ae15c45628d8913da3b944678b8d18761adc7f38807231a1ae492e8c2c8ae32b0c4758b8d10760d8c228839d01ae33d41178d29090a2d4461d8bf7237240fc60e8ec5175e039c06c91eb185a24b440385eb0a0e183486088cf0c7a311c55e86b70ae21682635cd2f007243421ccc92f18be11441b1839907e20fac5868b51171a2ebc1028c6b11de2b1c5628ddb1b1227b477288cf246e109c21487ff100e2004166819f193625346288977131226e43ae811f233e073c3fb85fb0cae1fec2ee8a2709da085c4cd82d10f3a0c4c432411f9bb6180c0b98175144e047c10b865709da24a2635c39907e22ebc5c68b51161a114420f90311392274c9068d3b157e23ac77288cf246e20cc41d86b70ffe20049078c6b188d40c6243848907320fc45d78b8d16a22e3c58683eb07d211441b19031185a17ec9368ac7158a2b246ed8d8913da3c3c772923724d21b0435f883b127225544c7897b137e48a435c9273074148a62fd80e1245149ce1b1822f053a0b4443c842d0b7a073c32b526d8bf623ac41a883b231e035c81e52699dca48dc8d4518fa37211441b1918f074208bc11c91a91dca2ae47ae8a270c6213a43ac51a98d821afc852503188fe0e641f88baf171a2d4458683e908a20d8c20f86212062311c9348ac5159236244f68f0f1dca48dc35d86bd241e253449c883b137225cc93683a101da002c8d4526d853a21e42f48c1ca4d3180c4758835107649a406b8163021e19445218d891dca48dc9075269a37211441b1918f074208bc11c920f1dca2ae45598a2714021d64277868ea41f1aec35e90a4a0630fac5fb83f1175e0fa486086c701ae0e8411c903118a10e662288363158634a41ce90d3073232644778ac7158a376c6c489ed1dca10a45c68c2d0d821afc31286b9129a19444c481ce99332d4464c8603171a483c5628d891dca491635c8c2ca41f23ac41d8cf5045e434c1b18451073a34a48dc8c2d222a038435c90a5125a3b942b891359566)) (q (ReplayFast.packedGroup 6 0x349c5f68bf11a0e18543ae80cd1169048e13a807f024612141f888e90dd211441b18a0b0a0e0e6455c8abb139a3c3c5bf86ed0846430436380d707420a7443c85e712f724943a043998dd23b9414fc6b7124a38a2091c07f11d2121c242848904ea11441b18b531a1a31ac2e7850707322ae44e68cf5073a035c86084230de21bb48dc895912a6264c4bd8b7f23d63fac40381f3053e048a5bfca0b124a42ea091c98102450a7e14f8f9c8847047c5f74399890a141c2e78c6b1a1a121c374845106c63b9446792370d6e1ffc4038399032e1af47f381a9034a067c4e489d11a66261421684230dea46e44dd82d1042e2814324814b14162a264929094941724948ac4507823e2faa211c48508fe107c2118f6d19c63c24061925f0209108e6198bed080247e21ccd19f0de2429213ac07f169a2c245c4827507321a0433d8bad18560fc4283439997122c245a684230732141e22883630a0e11441b18ee5119e1afc3608d3512aa326c544880f165627246998d3b084e10a44768cdb03a60c8463d44239856108c1f883eb175a2fd428fc925213d108e5c48b4d08a20d8c211850795722acc4e68d331a7633d48699208884730ac5c48b0908a23b948d286ed234630e213acb8916122d3403f845106c6122424384230d0219ec33a8bad185630e460d8e5301ce1bd491e89d112b22ae44c289931dca388436081f280ff11441b182750d0219ec33a85070b42147c4778ac7158a27346ed8d8913da47d477288cf246e109c2148807033e24e44c7807f07e22e8c5d286b921a101fe1b1845123ea067c4aa89bf12a233d41ce822f016a0b44041807f22ea24c435c868b1846486c608451f86c611442d0851f07e22c8456e8ba3174a3d545d0451f890a0d8c22885a116a6009c28f8ab91566273469d88eb106a21ac7298b2119322e92435cc2717d630a43cfc925215d16860518b5d16ea16845b8451f88a2233c40392371dca2d4c435879f0a3d009e01480271b6634a48bf8adc8f3f3b9435c8451119e48dc4358807091224e45bf8997007600e45908b3d03e644642b9c14f0ac3261c525451f97462ce457a8c1112a242940258a0b107617a44758d410a3d141e2288363169a2c245c48bad185630e460d83f11ca617ec91e804b139e27245028ab9158e364c6de88ef20ae23ac3278489090e1e7c2e5922e84eb11441b1850704ea23bc5638ac5159227346c489ed1e1e47d477288cf246e109c21488071002067c2b98d430ac1388e4e6822f042e0e843128a268ae701e403d807d0b9e2e0449290c51a3e439a2b0c9cd06c611441ce8cf5045e067c8fa89b11272255464d8973137e28bc1688083010e20f41a0831d22ea1ae44348879054e012c2f64275890a173c13a4425900221ea13ac507090a31ac7888275156634ec475883b06c6114455c89cd23ea3294243848918f6388c11c880122de1de213acab31a7623ac41d883515763c3c2b983f1090e121424484511a8620041a18275014e029443d42759572329411c87790ea2229c86789cd06c60e848fa8ab3140234cc55d8f0f18f609d44b78a23084a21a42cd91d4868724948c44275994a08e43bc87510ea6433c4e68363074247d44d88c7b12ba28248a68d2f01ba09d48c280610686146c43d856105453c4622888cf1002388e2b98d4387e224948784d05924a34122b9c487090a1224228836318d634342e7857315722acc4e68d33140234ec67a839d21a623ac117883b18f626ec168842d033602d464d9111125a1aec71b91b48b9f047c5b4457388a2233c4038ee50d6e48dc2428d0d18d6121c1b1886b214a24e44a88955107625cc69789bf11d62b1c5628ac9136227346ed89ed19ea0e748c6822f01ae46cc35c893101da18242b991db144e13b43aa85cf04ea21bc15381430ca630447b6811f17d9343608f8ae898d7047c5964b7f88a23b94467923710d6201c24391a9241a20ec8c6910111d521ae243848509120d8c7f3819f139e27246c98d331a7610b44758835107621ac5bf82d1137e26f4635808896ff08bc10782a08a0f11441b18b091712108c4778ac7158a36244f68ee5119e46ec214850707330fac1cc4507833e167c4aa8a89139a2cac4074423890a0e665fa811f924a349a028c92f08a2047c62f8b0d16a22e3402883990a0e108c1f88baf0cee19f460e8c3b185a1bdc37a8991859e2acc8a58d42859f17ec22883631dca233c91b86c10d7e200449c89511936263c63d9263158e2b146ed8a2713da109c21482cf02f2073c00686530a7e2642283c399171a2d44586845106c61bb45658c3b157219dc33789cd175e394c616442387322e345a88b0d08a20d8c2118ab9156627346998d3b14b233d41ce842924c6336c616822f03a6141c63d442387322e345a88b0d08a20d8c77291a50d821afc52c89c91ca638245d786f70cee30ea1cccb8d16a22c34474842307320fc45d786770cfa307461d8c2d0dea49a455c8abb1eba3c3c8fb92111d2e484c744498b81d24292211c48709122e345a88b0d0de21bb48dc89591876264c33b866f183a2ebc6168e23084649a21cccb8d16a211441b1839915722acc4e68d3319ea0e74869822f131630b47299115175e19dc61d86f52415262e3378f450dea30ea1ccc489171a2d44586845106c63b944679237100e0e6493486c10dea) (ReplayFast.packedGroup 6 0x2bec57982391a2121a6490847484eb248446984851a4e49c2091c921024619ec13a41238246141a414c52713b11d6605380a123011be636d86df0d9639c457b8d028c9b15ac2b485c124a5173e3768c348b4301fc632891b171e2c3c23a451f840a0ffc26f830708fa06f481e450d8bea1d2a276c20507fe05a2274c8eb1bc220cc62d87c50f76226c3cd85f509e614a2043c9271bc6080c04344239236208c46f42cf8bfa1a4214fc0c3020909d657b8b7708e9085e4698828841b2fe45d8892720cd06b61ac88a08247246c92b408789ba22543a540818dfa38e203fc363125e11440048b6115c22c945e3807f0102048c5e480870d0219d4477926319b62e645df8bbb0dee1bb40738089059e26fc55c8ab3139a34cc1d09199084d048e5de867b179102065928ae116c211441b180811792021c477926311da336c4198835178a048c55c8ab3139a34cc213842903a6254c0448c7b131e26fc8cc8cf5074245ac1f480e102f217f4513914d1afe2f0a091c76308a2233c3ff880117861fdc3e391de810f18845708b6108a20d8c5638ac5139a36244f68ee5119e48dc21384290d721afc36087ff10020b345e0893912aa485c5e14081964a2b845b0845106c62ef45e48081010e2b1493188ed19b620cc41a8bc502462ae455989cd1a66109c21481d3011226fc8cc8d0519e9066649288c282471d8c5928ae116c211444678acb0ffe20045e08bc30c1e1f1c5974081977a2c945708b6108a20d8c4778ac7158a27346ed8d8913da3b944679237084e10a435b819f100e20048cf893912aa2544345817512e6268c5138217047e24c467a83a109da035c4348f6d028a19545df407f978e2c945708b6108a20d8c2428bb71792047c340867b0cea2e645de8bbf1776039c03f88e90dea49a455c8f5d139a397c1d091a910120bc47ce407f8bf6039c243848908a20d8c90683a100be02249348ab91eba376c513862f0c9e083428b84e90a7e25aa02fc83b0a763b82028c3a122ce10b2013c20d047d0026497836300a201fc13a805f01021a0433d867500122b741f8802680130d8c22885a100120fc45908ba3174a2e840cc86f70dda2642004c36308a21684091819900122ae455989cd1a6634ec729842911da2c845d281d30dda452a004c45106c63b9400486b90d7e1b044e48e5316422e9437b8e08810302041f58d0d0b9e02041f883eb035a11441b1829f047220044678ab9156632944e68d331a761dfc3bc842924c6336c28b81d3166a0e668b78c7a853f02041f883eb035a11441b18c6b053e2ae45598f5d1a6634ec213842924c623b466d81d3106a452c63d86890bfa289c10b92030eb10a7e04083eb18d60fc40d6845106c63b9491b8acb0d7e1b0449c8063193625344c78a3316fe1bdc37a85fb18f620f41a09263158e2b145648e4f144e27b478784270852388c18e8179001a266c43c87ab0a7e17b20d6c29f035a2dd45448b5c853f2bd456e851f15d106b61a1845106c6021c562926311da336c0d682391002233c55c8ab3194a273469987790742109c21482170ea2074c05a8c7c835b20d45058a8910d5021e22883631b1227b477288cf246e2b2c2148807033e467a040c29f035a108c228836301020e640d684230012272404340099dca1b0491b86bf12aa26fc22886b906c634cc69d8a59084e498c0044087835a3b94360923708461afc49c8a5f08a21ae404083631ca60e74312808722ea382437c8429007e00ec4f78ddb0ca5021e0e986f703ae10a44f78ec3079e2dfa040c0850102021c3789168835b108c14f81ac88470d8c08f8d74853f2d4c5c0829f170a249468f429f906a3f3c8f941ad88a20d8c0d6829f07332ae455989cd1d8634cc69d8cf521a6109c2149263045e074c16889bf011200ec1e78c6a853f114477291a50dda2b2c59c91a3167906b63788cdb1bea469202fc27500fe11441b188e900be1a0433d86750b4206b41f88ba316422b740cc926923722ae455d8ab31eba27347878d331a7648448fb8a6322c6201c4c541ad86c611442d08027024606640d689d113a6261455f9269007600e459080e7029906b6243848908a20d8c729911519ea0e748698b21045e03848d492691bba14320ccc6f50b9216fc7178ba50096394c92c856a82470d8c22885a117462ce46118c110dda012c8d08ab915762acc4c089cd14323c3c69d864c80bf01fc13a812306c611441cc8ab9139a47d45598d3b1a662aec7878abd08460fc4243848518d6173c5058a63100e202414f805f0de246e485289bb01d206640b781ac80bf108c1cc8ab915763c3c5598d331a76121463585cf14c62024403836308a227348fa83f111d2326437a805f231d32662428b7e853f1ba414f4a6386c611444e691f51eba23a443885c12372484402f85fd14c63e748fb829d22d6326a531c5950c55017e24484870796298c1b18451139a47d4474921123723d7437c85fb144e017c1b1845123ea48448fb916480bf018402f439988a2233c4008398884723a4243848508a20d8c5a98d0d18d6173c1cc8ab915762acc4e68f0f1a6634ec88a8cf5073a434c11780e1084632644388807214a1bc48c64c999eba121c24485c10a19108e4e690d3222a1ae48774399890a173c6358d0d0dd23b9493486b70d721bd44928e29124a1d140fe89250846))) (q (q (ReplayFast.packedGroup 6 0xe643bd44e9883e2324493848508fe0d8c5878b8f17ee13a45d786770cfa08141ff903f185a137c183835308fa07040de815f021e04a4092851f15663b9435c8c470a6a17cc37f901c8a6b006400d80428a3f30b461d85fb183a249c6de8a050ca2194c3a686e90a6614fc80e8c591132222c3dd44e9971a2c34228848906c60fc427480e71ca627244e889d31a66261455f8ee5119e1ae435f86c1183a012c710814d03e6264c4ca89891936073c8a744e987e22e345a88b0d08a2121c2448363185a19bc60e8c3b0096147c55c8ab3139a28646ed8d331a7633d4869839d1cca08bc06b80d909d2311c30786c70c82141429a85650b8246aa29ac5370a76479a28fc04b07e22e345a88b0d08a2121c244886706c63b94467859f0a3e27244e88d331b7a34ec4c285351c42053c07180d90df2180c27486ed140a193c3ab8a9111d51be62cf86c3233e29541778989039e10b229ac1a503e6264c4ca895914a61bd429d8fdf0d85147e22888cf1dca0fc41b18cf5073a399411680d90a69141e03f841f024623240438927090a11fc4698bf70a3e24bc03f841f02462324043892711a6121423f850717ee147e28f8bae8b4308140b4450780fe048c4938451090e12241b1850701ce394c5a88b8d139227444e98dbd130a2afc77286b70d721b0460e8c471c4207c40f9874513261ba437e8959187614ec8f6450780fe048c043892711a60fc42288363185a3074025850715722acc4e68a191bb633d41ce822d045e035c06c85a08c9b1bc46f045a1a182311c5c68b51161e2c342748c3b0c1a18f431f86dd0a0a378c8848c590ad214f429c91e689d334ec30186ed140a13a4475864f0e9a1f147e04507828230b45c68b51161a141c4e48dbd0b42114446787ff1dca1adc20f88c902823074025848517ee2e345a88b0d07e211fc61d864d18b2272c435464d924e4424185825508fa00747c781b920961d12283cee508a2233c2cf87ff0d6e0fc41b18e6519ea434c1ce894d045a08bc8cf80d701b224a488486850c7a182428345a18c1a1144464841f1dca233c35b87ff0c7a18ec0de810508fa030c18586670cd244243828de8810f121423f807f010e249c4344087810e048c228848906c6039c72989d3157e3b9446786f91839021e091807f10ce021c2d0864d175e19f4616464d890e22522d0c48508fe249c4348c2d07e2249c228866f183a30ec025864d13a62afc46789cb13a62afc7728451119e1ffc4e48dbd171a2d44586876d090a11fc433886b18b244242d080e3206121ae772804b07e221ac8d0464d80962e345a88b0d07e211441b18e6519ea434c1ce822d01b225d43268ee492eb114467a822d21a62e345a88b0d0a6a233c326cab91566286469d88112212316429f864c8a6b434c5c68b51161a1ffc2cf9109233e45f48528c590c0614d48ad408780fe249c242847f010e21a4497c07f0246246e2438867112b22541f8845106c6273c4e489d31b2634cc55f8ee5119e167c5868b8d183a31440258239101a0a94154922d1382270c4dc8c9b033e4904216489587e22cac628408780fe249c242847f010e21a65fb9067175d02f601880350c85021e5878c2d00fe249c091808713a62afc77286b7017a3074434860d0c7a035c22889d3157e233c77284890df121a6025845113a62afc4678ee513a226144e48dbd07e2462c5a88b8d187621a43e289cb23423164435c6eb241d21a661d83f113a226148c589c906c628143a687ff0d6e36f424487950f26149437c80d701b2430431e8c470c261bb4550864f040e086c29987c109d11be65c683f113a226148c5804b0b3e38840d281f3132a272c64d45a1809627444c283f11c4205345fb81f1021e13747c7835904a902f609189d3157e3b9435b85f90c7a18ec28280d70246274c55f8ee50d6e27444c289cf1c0e12142448c1d0b42191405e464b8be6385a05ec04b07e238840a681a503e602f44ba89928b43012c1f88e21029a30ec0f8864b1a421d2a211c669041b177c6f4408780fe249c46983f10246114423f83631fd633d48fa90d3073a08b411780d701b230b4860820d010e4424283863d0c7e1adc36e86d91dca01dc559835909ba1c9439b88a108463c242f08de88a0f30b4228860d08462acc77288cf0b3e2d445c68c1d18b230ec8af90a488470d8c6de8a05084630ec62384e98dda193c01f853f0a6e14ec5c291e6884730545b88b351832304c3aa86eb23cd021e49388d31bc61b74043420d8bf2249c469845106c6430431e86b70dba1b647728de300ee2acc1ac8d331a7613741888737059a2284216883311d61a346234123890a01fc1b185a11242048c5fc8217185e083422582750d0219d45d88c3d183e039c72985fb13a2357c31785172322314a13ac9211a4d08360918921090a2fe410b8c2f08022e4c5888b1317222d5423f8363041a136c26c83f103e2080c1ac80770b1e039c6938675187a307c91e85fb1c422b1c4bf8d451b76293c31791eb073e1d3428b91b9045a314c40886f509d1085e33d8d26824712141b18123042e09d433a86810896248473c886915d62b7c57d8d0f1ca617ec3e887cb13922814581874f160d085e09189210df2085c33d8b7715ee281a10bc48524c2141c4908216824712141b1812304ea19d434089211cf2108c4348b0315be) (ReplayFast.packedGroup 6 0x16825a3c925168d3956459867b1ee12d1e2068b469c771eec6dac7c110b60a2a5a3c011002600541d28aa306e62bac1eb8afb06be22c40378033168e2304461844b0cf62bdc57985fb1cf228d45598e3b160636d49034e3b8bf62b6456880150026009400885171c762c1c3e787cb14d2008c400897b0ea21d4c72a877f046e18bc74b80e501b61afc6484e7986e62bac08c837515de0d7c6458dbd079e3a8423f84850dd223f458b4e558bf6046456c8ad1004a29c453c8c8b1b7a357c1e7886b1d4239ac317891b01b624b271dc74f0a7e1c7e5148a2b1cd50f5e0088013002a0e945518afb06be0fa438f8ae706e62bac4928dc10d0219ec5378af715e60fbc2fd8ae31f52363c7ba8b0314da0f5c011471f87d200c4017871f15be385634085a09a6b1f543e78d0d960621be0038a6c8e3f00440098015074a2a8c1f48afb06be0fb41f88aa515c6249410b8d0f1f52363c3eb8af7160629b457980230bf60f5e3a78e3b1e690e9657d835f116600540098011122e0e947af88dd11c22bdc3ff844b0bf60f5c461868114de2bcc38f8aa506e62a34073886f07e22b8c7d48d8f160629b428b874f125521be5978517223d1c7e47083bd1a690f662fd80e71d263a821ebc401122e34341d2c0150026004454d86db15ee2bec48b8011002a004c3658a65074a39e458183e90bf61adc1af85170c5628d46458dbd10de22fc340871f14de0f643768b1711fa11fc1eb8cbb15d521be57d86db15ee00441d28e7916061adc018802f117a3854374872510de2b7c203904702c138561d286b715f61b6c57b89170022005400986cb14ca39e45818e15160e3d5c58b86ed10de395270ac5fb0a2e18ac51a8cf30e9e14fc65a87a50dda385273cc8b11cf10e9657d86db15ee004400a80130d96299435b8917116201bc01988c30d021c7c5378af31ce2230443786ed074a2c5a437c5fb0a2e18ac51d8e071b2632f451a8dbd002a004c0088cb51d422c1c55287cf0f960dcc5348023151a012c88583f10472433c43782a887b3005400980111d42395c3278aa5160e14cc1ec4ed1847229a273cc01500de00cc3b6911f240d39c65818819240d399628b82391e7d395620c8ade87b322c41ec88bd0f81353642e809c874b23f424c849f20720e946a64e3989323d42711c7a9022e437a70bc4a111f5385641988f9162d382600a801300221f2c3eb8a6d14d245745794db38a3214446484d998ffe20043cc8b029aeb28145594d4d881a2d1a6a1c85902453506018802f03f204a40af4d0d9a6a23821d2d039074a343269ac013002211cc23183849a43217c47d4d11916619c47b84d0da07211cc5a34adb95b60054009801102320f3c4ee8a2b1d4244643018aa71ec62992682c66f24b933c640e881b00ed339608083b4995f194c64cce8d0f5111e646f88dd08f211ec6784c8f93be22b2635c5fb01ce35143174b7f830a1aca5aac3d11caa18ba597c5fb01ce28f43174b1f836a111a589c3cf15c332bc4eb4add88860c042244acb86c21d3c753826914e233cc64587a707a20f340ea849094c709443ca4a53994a27343bc8a0b91520e6a504c60f21821b1c8e486af163e1aca4bdce3b0eed1516128881d10360ecc1db81bd00ed146e3a98365144d13961198c8e878b2b54476825f1e310d0e3b18e14853b115c40688ce81df1d4c1b28a4e800f20043a7883514a623b447581d914160f143d28da51e8e29fc5428e4f005a166c5398d89130a2a5c67688cf23e621c443981ab05ee25544a88063129a17044e38971146625641a285ed000e00ec01c8ea7053a145c077814d06862d421e2c83514a623b4505847f11d61d3c400803f12f617245318a97152a32947278d8919da1ddc6958ad5119a233c272825f0b3606ac17b8a910a3628442a286470789146e2cd825f041211fc504892d0a3618041e2ca27171a0d7c1e2838d16d22d9455ec3fb07bd2a4601f8a9094c720d452988eb0b9225ec01f88ed141607643a7880123e621c44ac8a2d14c61ddc65e8abb119a165c2f64a638b9216542f64a53906a1d3c4008ac7158a2b246528e4f1b123c3c67687771a562b5476888cd119e47cc43982f70b360c5c0d58fd492f720d43a7880112f623ac5638ac9194a3c3c80f877692f714fc41a8a630dd214fc41a8801157a21c452985e71a562be465e8abb119a2c3435b867512f52af601f88350e9e200454b8a95152632946c48d3b19da1ddc69588cd119e23b417b85150356282c548cc9b1235298e3a7880123e62de454b8a95194a36243bb8f35119a14145ba86b70c1a2966337863a94a700fc41a874f100221c443985eb0ab61ddc5388cbd1a762aec47688cd119e282c48d81ab05e6326a505c83510020c8c18c8ad51dea21ca4eccc8b140a0f3c1e687550222045463f49cb88a21ae44c8c39d1a9a18b24c5c40b13d525fe4878dfc92eb24547f9492f83c604da48dc5c9112b076463d486b879e0c8c1e848698502101416346f981b20d9c1ce451f92464642283c63d0c7e07046cc44e9a0e633921ccc78d0f1e16da091c8b120bd021e09184511192121c242848908fe01fc1b1841f010e249c28384e9161a2c3c5c78b51171a2fdc628823912362ebc33b867d040a0ffc81f8c1d185a137c28b830706a611f40e081bd02be043c09481250a3e14d453889c90b72)) (q (ReplayFast.packedGroup 6 0x8c4008f5708b2115c8ac839f04662d544668ab91eba44bc3164b5595b22b4401286bf129a249487988c70cea2bec57981190a2e2d528acc015002600444e489cd19162ae41e888cd021e046435c8aa914ca19d46834f57a402233a585c00716163d5c5718417229f1f5c7494f578e9e0054009801104723d5a8a5c28b0f8544ee24683cf03ae23ba89bc80b219e166c466512d816a05da895c86b18f5448622b9234a23f123408a83cea22b1d743cb51118fa61e6a573c60f0c812b6e56d8015002600445504adb8022004c00a8ae71546353458b8adb15d540ee3a78eb69e8705940fc813e95b7004c00880151e862a3448c8aef090a0da48778b13222240ec33a868115b62bec5378a650232039c74183cf08962b8281dc013002200547a18a8d162643bc48c85a114de039c72a8a29140a357c4e4839d089640ec4704e559626004c00880151e862a342d08a6f01ce24649358b030e9e2c1c6c78a6915e608e41cf8d3d1ca92b6e577848506d2005400980110cea1a0457d8a6f0dda2b6a2d0c4190b413b8600a8013002219d43408afb1dc229ba888cb131232005400980110bf617f45548a650cea1bf49274b13802a004c0088aa70cf64982573caef1a9a2bac5898ae720ce2c3a73cc6bf11992c4e00a801300222a848778451162e12141b480150026004473c86750cf61a0457d8af714de04640738b129cf324941c38b17002a004c00888c3082e29a400480150026004420b8a6921de0da46c18451006a00c400a801300221f4473c87cb16062a9c5368b2b0c7e1d3c89589c88b4300c401785a0a1df00c401783e907da2b7c70a8b0e9a9b43bc6a684a109461c2c04e4d4d922a353447d510193be0f42878c1191d5a3a82877cd4d1e5542ee2fe90baa1a712fc3a24ceb883233aa4fbc93913ee116a868c5550cd935366a690c58946245438688fca177039c4e55067874a00c4019905aa0bf245447e4d4d90be35327a1c3a5006200cc7a14cc7998e41f282dc40d076d411e22e8440a07b0cbc1ae43a5802a004c00883a5154140ee00a801300221adc3658a650bfa18b281cc1ab034e3a227b1c8b31ec5407e68c8b029fe710cc174405f8dea017a7efca910ca53f3e1a7833c9f8324547fd486390c602727c6c91f11c13dc613e849b07c93d8e33b86669b3300d40198d989ec30b943fb4f559b123d544664f5f8c520e7a7abccef15353d566a28a4f0ede18aa7a8c20509c13a4e01780331d253b5e0f681e708893b460f4815e9d270d6c16543d790221e621d2c3d715ce0e94738c6751b8724946e04db9a1e6267411e49478e9e09a483e89d713b629cc6c98e07198a1ddc153856d0f4e1ffc19f85e7128d25fe3a8875312510f5e0088013002a0f5c551891912fd344611c8e5492ff0044009801507ae2a8c1d28d11116201bc0198e71074a25fc1f48db892ff2bcc1d28d1115ee191489080e70a2e0044009801507ae2a8c1af897f1caa08e46e18ae29cab145c677839f114e49ba704c015002600443e587d714da3b5c5344a3d947a18ca4bfc35f14f229ec6af89d3073a44b4319486f8836230a1ebc0150026004454d8925074a344457b8ed11606145c749886f07ae19141af8015002600444618e092242105c0738a6912fe08e446590f50efd38261d28d1115ee3b44581851710de0f5c1af8015002600447048023100239543e78a6904723d1e7b090ce9cab0054009801100460e946888af71da22c0c28b83d714da1f6c79a841b14f229bc6af80e71ca93b4674983d70f8e24941d288b3002a349c6fe8ed10cce199406680990aa93b4645980150022416c3848555019a19a2686c8351f3925fe00a80130022145c3198a3b147e32f44e9839f04722b8c3eb87cf00463cd4536486f9d260fa41eb83a5002a004c00888c310de2b7c7688aeb07d62b8c4bf89230faa1f3c58b8d0d004521be1f8886f15c61f545814ed1806200bc8c3486f802a004c00883f115c6243c49187cf162e21bc0114e938cea0e9272ac3a51a222bdc45980150026004420d84050c661adc35c8a650dfa1abc33a892f0ccd34d6453862e968f1d443a98c9087af36141d2c35f002a004c0088afb07ae395457b85fb168e2a3469a8a6f01ce0e945818e93161624847a388c115e6145c3178a3f13a6105c768839e9e8f039c00a801300221f2c3eb8a6d15e629a411c8f45073d0e960098011002a2d1c5468e5515ee34d453780e715f60e9455185fb07ae0d7c458803500661e5c3e387d515e629b4534804b0a7e3d14729845114ce0dec57581191cd615862b0814c9e8b14fc02580e70bf6273c4e489d11c0e36f46af89850ad6395c3168e210bce1ba435b81f11deb1d1c45b87429d27004c0088015168e2a3472a8af71a6a29bc1eb8afb06be3a4c0088013002a0e945518801168e2a3472a8af71a6a29bc07383d706be3bd458389251b1e29a411c8af3073e145c4e78cbd219d3c468bf839e9deb004400a8013074a2a8c5a38a8d08a2299c1bd8aeb124a112c40083d715b22b440038acb162e2b8c71c8499082e1c3438584d9069e0272770c01500260044749cb2f0a2e2a6a69ac4191a6939e63e88e09160534d63408013002200545a38a8d074a2a8c018802f118633ac0b48165118a248458b81fb004604fc1bd8aef1a6a01fa5a3c031005e2d1c56f86810826) (ReplayFast.packedGroup 6 0xbe00a8013002200bc55040318c062ab2017c031005e00ca01ac3df07c6127409c4033806a2c0c0098011002a41545468af3004a2d544928a6f042e2bdc28b80e700de29e453d8d5f13a618cc31786b70bf222ac2fe85fb073e299455482390dfa19d457186650e8200cc1d2c5d30aa901be00a801100262d545379055151a0094492821715ee039c01a8b030a2e3824011806d15c600cc536874f1e6a1ddc55187ff205a230c577836311be112c770406d847234444548cee80632c3c5098011002600548bf8aa3004a4154546803516062bec534802f00462d4c5338acd092601b40188b07074a0f7c144835d124a004446384df03ba01ba57dc01500260044019914f14da008c018c03111812b7e28587510ef52ab6376865090c317cc44d43c59292013205ec5390ad1027633d8f4e80d71bb4477402f80220054009806b154e2a841f48025002a004c0089055151a00bc53783f115c600cc8a78a6d0046085c018c0351606005400980111232243c5518007162d00be0128031005e427c33f81690e7202f2035cb0f16aa004c008801507d201ac55c8b0f20aa2a340128ab31a76393c01a8b03074a29bc1f88ae30066453c04e8a6d00460f1458b406b87d200d45818025074a00540098011161e4154546806b14fe2b144308b17161629bc1f88ae30066453c5368023078b20d41e2486180d6290c1f48b0f004a0e9424f890f07c2043c04e812d1ff22bea04ec02507d20e9424f83df07c2243c0098011002a41545468a6f07e22b8c6b982b109be0774556813880d7004c008801507d22c3c82a8a8d004a0e940358b17093e243c1f0886114de0fc4571809d03d623f2430c02507d20e9424f83df121e350404e88fb00262184825409d804a0fa41d2849f07be243c13e88fd11f6178c04e406b9d26004c008801507d22c3c82a8a8d004a01ac249849b093a2bbc0c7809d15be2a8c77286b70d72369c5324adf8026004400a83e920aa2a3448c88c122fa2b7a749c013002200541f48b0f20aa2a347498adf95be29a2749c025161e0fa41d280351606005400980111f2645f45368e930046001c551917f92322302749c3e91d2535ce1f48d7295bf0fc456f4ff99ff2446282ac3a520a945f601a8b03002a0044009803314da1d3c6a28a7307d20e943eb802315e63cd428b8cef15461ddc3ff9055151a0e5c31986b7222b245c46e4033804a00bc01988698f9e21a287fc5fb0ca5419e3568fb78bc61fd272ac1cb039a23ba712c28d067239526ccc0e71d3d197e1ff812d15990f5e09686771a0d00d687f803482b30cdc146406f82b219d409c40358026004400a8b0f20ce2a3401283a500de2a8c01a8b1707ae008c88a8d990faa1f1c5348a6d106a0024533840109260f7c12f828d01360ce4198865f1aba1ff422486ab0b19197e3a687a708823edc53f4035a2fa2c3c01a80330cbe3892825c3390519197e88a87c722fe00941d280110f0222d48c083df07ce101c45c88fd0cbe412a8c0c015002601bc146809b06720cc4480917b0ff945fe0128405121e3ea28bec49f004945ee352858ca2eb0ffc10284d687af1d741eb5169922645a28b7c60d1ab945b60fe8742a2d3127c47d5115806a00cc88a516786da180452751659a5e27122dec5bd0bdd458e2848c909a6b145c69a8e5a87af00d401983d6a25f046488c50ef8096275c4ed89dd1a8a381c4c28a2b1d2e442c0a791190d6e179c730c1f11cc136664008d990eba2c0a80fc6b911a13a7e2fe86b90c5939663b187be92c303844b04b198ce62c62431c5c90f49218643088629cab0cc43fb4d4d9a5e09ca646c2e509561122589c23522f514ee37a853b0c9d2bae3e788c495b723bc66d893a95b31b1c3204ad185ca11222aec0e70bf62cbc1ce89c913a236f44c2855c804b2bac00a8013002200cc6a68b1715b62c3c8158a8d06c2009455184631232238435b90ef16263a0c5aa8a6514de17f407385a1155219d44618e55082e281453489c9073e08e480f45a18bfa397c3768e9e804b004c008801500662b6c587902b151a2bac6a68b1715b22a9c1b08ad1006a00c400a8013004a0044877867b0b42249431f80bd218229bc2fc860d0d6e29944618afb0dda105c08c8a6915e6012c7508a43149636ec5268a4f130e277c7f586910d1e05340a7911f07a213bc05a81f304c2323256cc013002200540198adb161e40ac5468d4d162e2324575836115b22c0c5858a6f07da039c4928af31cb21ba489787d50f8e29a4536804b04d2457c0878119155219d4035801500de199c3358e430aaa174c3a0515f829a39bc1e8512f8c420054019912e9cb324945798035002a004c0088033201e29a472c8e271b0a29b457d915984d214fc7f24e59802a004c008900f14d2012c1f683610fa21f1c0118a6d106a09a44758ac7130226c44e68ec31c420a9c1ce83cd03e20cfc72c512f8eba337a585cb55161d2b660098011002a00cc56d8b0f20562a346a68b1715d60d845858a7b13a62b6453483eb04720e7c0738ade95b300540098011082e453c0118007160e2b6456f4b0b961e2c2c56fcadf16ab1a042d04b0b95d6004c008801500662b6c587902b151a0d846a68b1707da039c5858b0715b229a46888a9a95b3039c1f6836115b22b440178015002600940088033082e1f3c1638e9304be))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec57b8b5e8fd301a494288b70ec62e1c3a68833074e02bc05586750e8e2dec37487e38bf63c92034c065171602bc05680690fc624844524069815e02b449088a280cb1db41d388af00d201945b392790fd22ddc32080fb11e91fa63b187e9172620045c38007172e2dcc1d3874d011a022c047928324fa1ae474c908e9207290c7508f008fd30194033ccff16cd01963b69285074e1d3405680a900ce0e1c03287630ed61fa45c3825b0ce232ac5b98b770eee1dec79a87ff04722e4c5b188dd117622dc16547e996f62e1c032876d250a01a45b992790fd2240c5c98f350cf62dda46bceff11ad240e1d391148fd32e1c29f876b0ed2298403383870eda096c94283a7116222bc3a6808d0116023c3ff87e90eee3a9c28b8b6316ee241c33f864104be0a4c8e480c30f5239ec20283e10d663314481847f211e2b240358b9680cb2dcc94280650d022d7a032c069074e4a143b680651cce2ddc28b8a791abe039c31785fb0cea2dea733c8af24f21902032ca791abe4a1433d8065070e2dcc06b8b77021a145c33c8e670c5d4a163b1875d17064a145c588d325062e1a942c92311a54a0e48b890d1726001c5cb528189f214ba93fc18d0d6549f628b927b8eee32f455d88cca4f313e429552778eba2e0a93ac3eb1ed13c1e33d8f0716ee2dcc2fd853f0a2e193c3bb927394e6290a938c4f9231549be33a88d29e0f2dec3838f06a4db293c935c9d7197549a6301908700d549867e3828aa4bf34ec6d6525d8c2245da92cc5530f75495e2828792a4a705a40b380c3027d493e2828e031199490e3d5832311d94906080863ca47b206c29187f50bc2140a91dc493246a06c4642523587ea0ed2917c35b1139468e3e491a2a45b11dc64452298fae1014460521f98ea487a0acc3e302b20f8290dc1bf1c6a485e00f8106a4270b9c3fd520b876e0ecc0de920aa4230dd41d9920f88ca119c03b520d86ee1d841db83b30f2a1e5c0de85b324170c3c03b520987020e0c55250d785ca110419d87f686330c6486b52058f9e34fa901c8cd11a2201c22a894c9c4733cc6de91fd0c9e195441f88a70c0a181c71151fd99e636f491d51f58c1a47d28fcc7610f3147d6338863aa3cf187430d8aa4a3bf16d40e08076a1d7182487551db835e06428eac84f0e0a17928e1ca4d0d1e0b3c47785c703a202d40cd832712a6257463d898f126245340bb836f149d283e34b868f03a2067c507447b991211ec47051bf994a2734505877aa37b1f348dac27f0f7939de4058e7693f3114422b848f13f225328d9c71b2357128c47e51a996d6006400b801b154946963638d049a970de43b1837716860dcc1ba81230b5213d427d87bb0f860a2c6a591a38f9a20c28d0c02d00561dfa8b3d16706d624c28c8c7711415463e5af80190036005c537503b86c240ea01ac8b3006946360648108a30b45ec1e683cf04d204645d5517b986e489c600490384be1f545c187cf170e2dcc45e9185116e1f5c03380690faa20c43e7808d011e240c47d849f05260084112876b04461ff48bd88b49257145c49551858ffe1d3c4199184a30f0edc0648f7aa30b1e9c53f8a730eee145c04e8b76920f02b405482c5117a0b0223cc9071d310046008847889d3004427451578022455a29ac0110a6920b6008882c99e30044678500180224002371c0110dc5020600880808a8b00442a245078022141a36ac0110da944f6008913ca2270044889506d802241b2503c011140d20be008882ea0cb00448325075802241d2049c0110125418e00890628123004404840438022010a5a7c011169d02560088094808b0044022505d80224172023c011008d2d0e0088b429eff00447bf4de38022378a4d4c01113513e5e0088f96a00700448014f7b80223dea002c0110009328e0088ca29a070044681482b802220aa670c01119c101de0088076994300446504c8980223222236c01108d93a6605780ab1d31453e0e081b508892b2e1f58aca8dcb1b948a7918711c1453e00888b30dca453c8c2918b0c8229840de8c88a31716cc295518792322a828c2c819229d460e2958640a3031bb447546e58022453c53086e4a29f1b6c46e914f11c545f62d2858c9fe70c047f9514f802211cc25d84cb08c62d3a84fc1b3031d417e18087faa0ab20cc3e1502985fe0ba27fcc0111ff1225648f88949dc311cc0dd88e09d2706dc26e489588e63a4c46f45bf8b7e2252749c01114c2322423d8ee111c224247494ff9906620d45a18a6c9dc30044530882113513a4e008847b012201140218093154233f4206891911c206ec0df84db076a0dd42594475802211d2730c20f04e5139628c851109c91efe3b188450f7d35ce32985c90ca12ade6768ab71ae5073608b8651039a052a704c6511cc2052a23ac91f08e9369e11b8d73846232426a0c3fd092640a253bc011008a010c1af836106c62a9453b8a669a2308cc1b2839e96ab127c58bc3fd07c92c3e0738afa961704d41f04217924a085a583c7d719f52c0e9028cf491031d8c42d8f60805f012c88585bd0ad100960f18138802b22043a340138f9a0f1a008c02f004a0054009801108022a8257dc5171aa601b2377c1170dde446257bc53f0a2e474a05ec04b01792bce37988ee95df127c374905e95c7116407183a2955b1bd46f0406f800e008a019c32b09bd) (q (ReplayFast.packedGroup 6 0x38fa964c27b058d4b1e33a8664a58b0a243de52c38bbe3722960c30b0881085610a82d0a57f1bdc47781d50cad4af63e587bc951f34ec50088ef11d61a3c19385c7151d4aee2c4858b0aa5386634084191c314ae628b92b78a7e369295ac5fb1ca14ace5e88369179d35d66ba88cca563301411c8bb8a06b40d45db52af9812200460252ad8196063a955cbdf17aa2f7479a8bd28a6b019400b8534a5531d3c3bb52a78892088c14652a583d64a72690c4af1a41366e38c8d9aa547106426d4e0986c217ec08c80e707da32ec4eb89dd1a8a2614515862d0d6e3822570cae119754a8603280190036005c551529f83d2335a94ec33922254a6e09a8666a22701948894547914e151a043c387010d002614a8008939717f44e5407f91ce01fa91ec76924790f661b083d89e430dfc790527d80ca06c403b51679152459a4fcc45913f1021e14a8086a4e31d3c93e400991ce00226d3c02b1b4d139601584e493970d8c4e5407f870e01fa7fac8111fe9437e01e90dea47b15e491e50bb86c642ea1ecc3ed07b1144e27c8512a1cf2c148734829904a20a2830c5e320c146f642891bc8b7f029c2df491b807e246a834c76720d1484e3b59212a42b215c7f64f7187fa3dc28a3c2ef242942a63af90a8a0530cc48a34b1b8bb22c6a3c3c78724e13fce1148ff2843b0874814492f819624ba94cc0650032005c00d8a6c804b032c012529780ca005c00d8019168537260328dc8a22700648895295930e28fa949c46311c14a46242907ca51f00741258f7aa51b351474b528b803a04126bbc04b1aee36c2944c3731ef6399c00e8158a50f1f44689528588a23d5a941c0e707da0e72845c7d5211549ee0809277881e0eda937c451119d493e128910588120eca845c67f0836231280ac38311690f2612f83c89eef44045434f3d924642da793c90f21293c4e2fd8c789e0f0fac11c90cf1a7a3d22780c21d04ad3b9e06b83ba9d6b0b9c3fb4ea384f20f7a565c80115953a6624c88fa9d2b007410d8f7a9cdb0d841e84d7b86e632b25cbc75304121de25c9c0210aa52e3e2fc88b497172104476832316d52e1e6bd83d097070d8480a4b7b803e04125bbcd271bfa04da5b9ceed11d92dae3a787a696c70dcc55e4b5f900a25325adc2cb0592086c12d4b1b89f6155256bc2930581240e83c8ac691a719f477747e98c061bb472b40659e260192289c52516b502be43287f6811700740c7406580ca2ddc469867b171d0196032808b015d0e9e47781d50ca102be78988d281571b04468409f8d7e144c315408f880e2312046c3e121160f92045c681171d019e34788cd0ade1ffc3fa4065971e027c5cb8f1311a62dec2fd8b5f00ce2e4c05780ab011a022c04783a70e8e3a645b986e90fd2423c03289028a3b1f1c46040658bf601946a28d890c5a18ac80f88cd0a0a145c289850908961ffc17d8b831cda1e4c3e388bd170e3a8c29f875706be3ada056cf550a39027e78988d316f6191431080af015a02ac5b58b8b1d2a1d1c3748eb511d620cc451868316f62d7c58d809f15ae1f443eb87cb16e62e0c5b18b8715ee14fc7118a149d6b2dec05780ab1e263a543a386e916d62e2c46985fb158e376c32785331d6a2dcc72b8b871d7b1f2c1a14eb58c8a18843414e958c423c4c4698b7b0c8a0e9c3414b6b96f62dac3108f1311a619143414b6b90ce019c5c98b7b1e2617ec5af80af015a02ac1d3874716e61ba47828b8716d6103446084e109be1f1c225847f170623bc4008fb896d717ec05680ab011a022c04791b71d2a2dac08c8ea106c20fb4525855d13be112c79e8cba9d2b023c046808b236e239c05680ab1d2a100403f8ee709bd3a7630d88b49d0320f424588ec9cf7045c37b86509c070ff47c94daf9b7a34ec6d74cbf8c3a32fa67fc24b07712dee5bd8b8f124a49ba666cac7158a3d746c4924f0c5531b62828e02920f377474f4479820e0ee2033c91f00cd0e8e2c586ac80cf019c5c740a98f9231b2033ce7b0ffe02bc0558f270e8e1ba446986750cf61a045af806708f2238405483a3170e20647838b828747112c2398b7716f617ec5b987ff011a022c04791b701ce0e8c4958b8287472ddc047808d011646dc5bd80650f8e23041f483a30f2e337c28284f71eee2cba1d1c7c716ee023c046808b236e039c5bd85fb045a1e4448383a31d2a272474e8b6a81532dcc5bd87ff01524412483c06521b63af430f8ccc81532ddc2fd8b5f0a2e1d3c5c38ea510ae02a45388dbd1d42127c5b540a996be1dfc11680a916c6433c74040a980ca0234045808f0f9e3a5448387bb16d611cc12f85331fca46da033c8d30cf62ddc33a8b7b0d022d7c5b98e7b0ffe02bc0558f270e8e1ba405680a90116023c38e8e83089620645c185171d6a019c3bb877f0e9e33fc1168b8716c61f3c16540678bf629e46af862f01ce019a67fc44b011a022c04788a919fe46dc77fc3f1165d3ad61f48eb50eee22a459780669d6b17ec5388a791b7a357c750862f1d6a2daa73dcf2711b9399e1db80c31ef501960328b8e9957247c46e4b6789fe1552159c3e705660f82530c18d088d23d639488a08fd30234045808f0d721c048474069900249ea032d277250a19ec5bb8b7300ca2e2c03487d716c64a1445b85170ec62e1c3a680af015a1fa445087ff0eee29e468d86750d02) (ReplayFast.packedGroup 6 0x340c4715423a6c20fd41d95421980217ec5ff541f8132008400e86b1031e01cc294541da82e0264726801d004214bc039818f00ea1ac42f19304a837102c6724acb972a2d645e68c5518ba2f945658bfaa833315c29f8c1aa82f1624909541586aa0c42a09c7671169504613c822aa81f008429485a5242550361b083cca817393490954098b5614a27fccff9106a1d8c53651038b2e467a4ecc9d9140a122c881406f80de29aaa03c0770b06418aa02c1e903c61122a01c1e3019604faa00cc5b0d72310a9ffc53f0bf6158c68d8a28a7fb01cc03a847ca7f705a47ed903ea5bf249c96f53f9870611221d1c61b0745120e240848318f54fde128840907754fd6457875b16cf19a433385df16cd4eb600c93ac8a1b249c28653f38b5616c43a553f1869e4fbe24d84dea23b1b4488e53ed9d2e18ac2fe8c32a6cf01dc9b093668327185430c81b51c86064c2da85a724254fae45a837706f2011a9f4c8b1076d4ef63ad827b27794f9e3ad87bb0f861f2414553e5848a337a9f1c37906ee4f0a636cf0f1c0e21c46368562a7c319cc92053df849a0eea033cd89149a019a9eec10116314f6e3ad87c90f7942660b79098a7b30cdc14553d788a249bc81b8428a7ab0df404853d387fe0f929e8c63f205e04129e7c27d07c94f2e39493caa79b1adc31d53cb8e4618ea9e4c34f05814f1e09483e4a78b162c3fa53c38a9e011a9e0d3852772010a9d7d3a9275d4efe94e87c081531d6c05453bd8f921f029ddc135093a0f9a9d1c551093a126c9d153b98a9e1f0a9dbc49308854ed62fb874aa7674a7c70153b1865a22829d7c1ed0bc60cec9d6c01700362a7a9d5c1eb273d4ea62f181ed067600629d3c1330c3219b29d0d3a107c54e9624e8dc906e60fd424d853507c54e8e00c9394a7431f0c9cfc85b10b214d29cec84f10a214d29cdc9a112a14e662c59308a72f0dcc1fb8f92a72b153c2a88017008d4e4e00d801700322aa29c8c37307ee4d929c7c289227a19b29c6c1bf020d16f62b485bd0ad94e2e03b85270c754e2603981b7270f17dc3a153858ece1d9402153839ef6041c9c0c07104ad4dfe182835ca6fb174c2a9537b8cfa4c4431e537984960eda9bbd03f02cd1cfe81f81650e7e057a97fc70325fd4dd620a820502c54dce1bc8377153d4dc62fd8eb6a6df0cac1ae536d8b6a24649b684dd037601dc18184450882076c1c186cb03214db62da830900ee453c194881306b94dae20b84d909b60d540dd8076a6d3128c47d536781fa0ed29b2c28107c54d8e35c8694a6c311c42378076a6bb4d74357535f8c1e362c9aec6ad030a4d6e2c18076992b3b0c513875519294d6645787fd15a640a29abc61b0c3a29b29aac6711e114d4e01a827900894d46217842b06de0dc422a845319214d3e12183b2a69b200446650b18f7a42c43e0534b92321b8a9a4c67b03314d1e1258798a68b217c00c534385c600629a0c9090dc54cfe2a987c2a67b0a1c13c87de912f225c3a2533b88c2117c03b533985ce08aa99bc49307bd4cd63768f24a66714fc75b5331887a4c0a916c8491096005a032c0652459477e03291dea4170194905521180ca484223dc06508f54836032920c88eb019423a401180ca0042274c06509d1455e0329156905b01944164cf180ca33c2800c06520011b8e03286e2955f0194557408180ca02022a2c0650a89141e0328506a27b019489e506d80ca41b2503c065140d20be032882ea0cb0194832507580ca41d2831c06520c500660328018802f019400b401b80ca006a7bfc0651efd378e0328de2935301944d44f9780ca3e5a801c06520052ac60328ab0800b01940024ca380ca328a681c0651a0520ae032882a99cf01946734ce180ca3382027c065009d335e0328cd680ef019403b4ca180ca3282644c065191111b6032846ca65f0bec4fb532d80ca444c00b801b0032011c72c532b80ca1b4c3678076a65304040dc81bb19ca22cc31e416d92a205b44ae53278616096a992c065009e0b02991c1b30321466e032801b23353d9e03287150e2e3d9a990c5b30b6a190298fc06504a2298c3cb85b324154c766798c8b1ce622a41e8531b8e8a1d242d685f6a41f01949075319861e0c341dd401590fe00528cec0650036467294fc06507c61f0494f87bca62f06d49565315818604da803c1ed200d373e6e78d30a62722c43e0904506720a2a988c0650db21b7403b530f86fe007467e83fb01862c8a742ce8516d54c3636786b2a617102412b4e1790be385a984c7fb0fea0cd4174530780ca006400b801b14cd4c163fa87f90ed64c0e19982e88dab019448c86d4a5cb105c5758bdd1e9e2f945838bdf11863f6c48c92e4a603176427d858ca5ff01942c180770d9a05fc35752fd8f9e1ef297dc13307cd4be6122906aa5ef0e0c1c08a8ca5eb007c09c52f38bee1d1a956c1e32559224e3a288930e854bc621e87faa3ab15442f991d4a5df0cec19987f6a5db1f143de52eb8d722332974c2df0fed4b9e2d185af0fe94b965ed800717c54b8e493922ea5c312c425791b6a5bf08143a452dd93722532896c6950d1e074c896485390a623e296dc4a3094246da098c13101214b660f480d4a5af1ffc2f3889aa5ab2b146404ead890a0da475652d3890a0da41ea52d18bee1d02967c00717bd4b36032872d0406400c45052cb84fa))) (q (q (ReplayFast.packedGroup 6 0x10a82cd4c720b153be20483b6a9db063c9a185e30d6153aea74858329861fdc16c94baa9d31fd419a87faa9a330146408bf0a0b34164a6887d8a9cf539441a8bf520ae3022a72cc0720ae2fca037c01725424a6400c806f2759538e16c94df0125538642f907aa9bf09dc11554dd987a30bc5f18d971761536e120822aa9b3025c432911aa9af217ca6ac2d90fed4f561bf93d4a9a7200493754d1a0361d8ca6892210a5652ac3fa930d00e6216c0f394a6a9a31d8c80d8e2d0a5e393403a87fb23a24d0c984544f84fa0f7c1f38403289d533e12683b2a99b1bf478454cb97e2001c5fa54c98bf625ea82cd059298f183c2965059a8aa4164a5bd22123a14166a5b94a106b601cc2d2852d29561acca5c90590c7a48b447a54c588a210b2a61c76b29834d0c3fb54bf8ed60b743fd511b82fe062488d8076a97b078c0c483e704460242a5dc07705d203e404954b98d5a52c435954b7a4421f744228ec0a237446c04852b3a8860ee27b7cf6f256552d61f083df00860a0c29a54b3890a2faaa58c1e7288552be4288353285d3d0e606848517f12c9e0b48b271e8552b6358874303b6515aa55d2210a5616c435654a984722f8aa53c017031d52963638e2ca91f10341da54778fa214aa274c4e9291e13e427a861b0ff64bbc63a843d0d6a07b4a3b54a385be1feaa50c7d30a55527e45a838307024172a4ec78311694ebe1ba93aea9374bbc16f90618fee1fec2c4886491e707a429a44e989d223cc3c192ef291e008447b906103da006aa47c4e90d8e523aa4cd461187d525e34d87f50bc62192a4ac90f1b81524e3638e34a923302c7728be09a3b0e1479c8d1d002d23de30d88f6a91f38d4274548d916a414c1bc809091ef007c2c588f6a9172f345f28e53176552263668076a90f30bc2fd8c3ca90b2ffc618807f17a94bc604c92f0a9070fdca2d5481980204645cf547fa6c24fdaa3ec4bf09821d22a11c373284551ee115809299472424651545f87f2516a479c4e911e607b434d947328be31d4a3bc5e30035517e27494558b6214aa479c8f309d1409616e80190ed64092a1ac37328a9489e7618c0b179231649138bf691e716c429892210a56183c36986b5003e23caa05d36107694ec619d93b0a60b248c0d652f1813612ca47bc8f70d693b3e48c8dfc99630da44bd4b4b8e9212fc46148f7836a23ce0f2818e89d3502c2748b4b0f064bbc47985250c1e50d447b8ecf28e20254a3a87d10f8e2194a2f87f691ef183c76788f719621fda767c60f1b1610ec6ae48f391e607b42748b4b0f064bbc982940b28d64bc42f1801b1d9e51d2479c4e928d623caa2fc4391ab94ebe90783b896974c145a584e928ee51eca05943528e21ba4307847f24424bc435988330bc64ebc21e801b0ff62a6ca3a874d0ec64a644788ac71c9e367ca2f9392a8f713a419d922125e12b2e5658c62a8ef51e45a55305893213a25a5c4e928163934a16927f11e62d2c97885e3003614b2978c7f50ff222bc21e86b296970cec63a809291e71ab435888af25e113a65a593050a4a502ca1a878325de1e3c29384e920c223cc259821728eb005c55048f3a60a50d45a5878328161e3c29285270e0213a630792ef08fe362c356902702d6063c2c48a6700e206cc0d7930311c61fdc551883311e612cc54f84e9236e509c4f68ac511d93b3e3e88ece91e71ab42c488f3108e4bca982cb4b0f064bbca05930503da418400d921ea60b2d2c3c1940b0746487a813c61d204e005a90fd46b28ea14a25a5d47728162d2ca1a9479260a007c00b85e3243d4c16a058b4b286a183c91086b3031e01cc03892792611487e90f93050a5551e630792210d5951de19d921f28e550e66288c6718ca50e462c4b4b9c9a50b4a398b4b288e1ab483085e325024c1603a9304969739345a5801b0d6614bc457947580ea4c22a39c33b20f64c12a38c0170bb649fe30e927e9db74d841bc8eda89d30dcc1fa84e9076551be1b193d6a8db19b43328679125d50c66058c6728622f22869c4c121a551ae2d284f50a5151a695686b0a8cf30346348bcb00122f8a8bdcbed22f62efaa32d3610771518e6058be106c610a2a30cc0100fe2f5aa2fc67120b951769e18668a8b70dcc1db52b1a5622f426dbcdb7221551663379452a8af183c35894430c7951561fa8b22a8a7199c78485350266152c02348f58e4e23d2a28c4f30aa5513e0658138a89b0964188514b8f9e452aa25c04302b139a67618e6917ed51261b98deea88f186c30e80949697006c00b8b4b0a5d51160d992aca8870314a145441936650fe4f988aca87b186c30e8092a877230c25f874aa873001c62f5437994a1ddaa15c2470621505e45085ab0a55502ea0b940b286a50ac00c515998ae2f1c60d8bf5175a456461c46598cb2154aa1ac1ed03ca362aa15c76b25dd502ea0b80212856502c3b0878f286a00640c581ed0d62160c294543587020cdca19c2e10455502ea05942ba82e50aaa18c00917c150be49388a0a857008429685290ec21e3c03985a5285650b60f681e50d6150ae00e80191b92063c19986b3116608aa257c4b1095e0062a0bd4170c1e1dac2c487f527521ab2a14c1b1031d3ede2ed8fb6a84f0d8c4d94f0788a23c1aa0bc589282d507e0b28167036e042aa0ecc2b0bf630e2a0bd417283a1d847db941ea84b) (ReplayFast.packedGroup 6 0x1f44a358ffb2a413ffe3e3852c9f6b52a45e544798c3a11e45504de7924e407223cc60f281e03421d6c0d109d20dd423c83ad0b6218e4995920f1f6a4eba1d6c0d108f2183c1ba8cad08f20eb433d90c101f613a47fd860f01a23ffc6f392210a5601d490994ed0fae50ce12b902a875b034423c83ad0c6e50cc910927f2a49506e1ba845d283554969098aa0a8671e3c29393ae9fff0dd4a4e43ad88f2183c31e80fb01a213a47ff83ad244252ac8e88aa10dfe50ca1d6c60f0c7a3ffc07d92412a4a48843ee804f2956474437f8aa106ea090c00c82e104ee0d4422083ad058154963ec8fff82060dd4293920f1ffe01da23cce3508f214b2a19c3750ece006417084490d4e22d2726d433003111e63c780d109d2393493f852900e60dd422e898b08f1548e4239406aa43484c04a951caa3f1bfca8ec7f529d22192a8dc4370ff539361ba85a51c9a483c3c784411de24ebc16f927caa1b183ca5c863ca9db024c04a809100dd53ae0038c04a88b0a241ef40d181a2511433d90c1020a529430794f0a99b531c0ac54458a5a0416a7686c7020944fe03f8bdf17ba2ed45cd8bcf04d220d41f79079890a3b346404105a9da149c06887d50f8e1f443c78783070a546c33d860f227e18f430790670aaa53343079067288a362c37480d70bee2494a86874b0406081403b8105002e53aca5e883308963dbca4c951d11d62b1c4e6907900fe0e745dc83eb17cd41e65e9907917b9547662e8bcd18422f945fd8bb304d2012c1f5811922bd546ea76852701a21e3c2069361077618dc6e155198bee02642ea94569de753a48338ef2a9db03443e387d10f060e1471a94eca9f33d142288e52a8d351a4333530d8d02370a1c2c4e901a253e41c2930c9e0f200478347ef8fde22d2986c60f244214aca5580730b624c3438b87152972529c31e885f116e23eaa8bcc770eed4d161b983fb28b622d41108b22870b0344a7c860f09d21e0c3c78527116a243c47e88fb0e2e1c54a8c95171a4e4d14995869b070945668ac8bde870b53a4a5f801707094d16307863d018e4d141c255199b8210349b086370775545e45b88bd11fa23ec38b871510be4cf400b8019070953e629680d109d21e0c48788fd0e2e1c54a7c551587720ecc2098106aa1322cc35991d11e713fee4868ffaa9270dfc04940d1a9260342a7dc1290a6932ae30a86fd0d59034665580d0a9cf226426f54bb8cfa490299ed1130a6a0f928a1c5df0aa941b69b09104a0b3302403f8bde8197032c0214a9d9a362a726b2c6151ac9413e0f581e30d613f068a18c308997539c47540d1a0b21e3c3c184e901a2132c307852720ce3f0482c84cb0a4e3b6c0684fc1924e413c3fb94c31f82362c83681ad06020d6490fc72d09b941b617494bb06a623d431e504f909648b400c8aa09f8353ec83682d9294d3b6e3818d8b2236076c734c885110e1d1a265d05901a21e0ca358529243e1fd43fd904f0b5621248d2934281a33f0482c878f0f0613a426580d10f92406c99e85270f92183ca188edb1cd14cf6a358529243e53e43fa94bf0b5640f48e886152a1207f434184d7081650c28d2c7030d62076c3a340d19f824cf426590590f1e1e0c3ef94ed0a4e03421a5c1af1e71034630790672a2a03446c588b50696183c37e88b50dd2419c7348385298620cc6058c1d18b2319c5fb8c3b12063202734d05315410346307906728864694a3f863d0cfa22d402780d1070a0894a61801910660cbc16083e91816319c5f08bf718762ebc2428c81023239a456355158c1e54321a5c0c7002e18f4395834aaa1f03fc9bd50678b12419aa5ec2d9069a0c42a3dd34328f54cf67e090590f1e1e0c27494bd29da183c29387df2a165434a8794d906fa4cf49a1822aa9b3010c0228b16a97b3f0482c878309d21f24a5e860f1d6644faa5ed01b28d6487ca7c87fb06fa3e3ca5e81eb0d615116a6c9442869753a435481c300ee0b641a583109c7f0dcc1fb83b289973f0482c87831c7e51143e4901b0996149c9b094308e7f0c1c23e44cb88961414a35852929f21fec03985ab0e0647440fe9509059a1ac42fc86150e8e1a0c0b592ad09961cfc06b8c0b185a2fdc1b4842d0c5e357c4f854459c7e3f0482c878329da149ca225513807a1eaaa22c60f2a1654342aa9445116a544c6c586e91816307462c8c671876317c5fb9057106a240aa22c6fd0cde5112a76d46b0a52487c3fa87fb29d201cc00e94ed01322192a89c1b31e71511630a86af288a19aaa88c6150132536438986ae9c7f3f0482c878309d238fc3e4951126c20dcc1fa85a507be1ed43fa5511a7fa14a4307913fa27e22d271fd0590f0613a43ef8e3f27fa14a430788b52a070df4a81550f87fa005c13e8f71069e0494992550daa161c0ca6c86ae9c7f4d8423783730b4a1fec98482231c7d44fe89f837d06fe299c03f8a8caa17162437f86aca8f71fdc94e947b10c95426381916caa0f109c0e88178aa0b30dc7508baaa9fb22cc1f3911329fa011217ac87905ea21c28d3c42d234e10a2a6bc0170306535c03b55039e3a0dfc1fe8b4ea01706cc8055501998a39caa7fcbe91cae2fca7e0c4e91f8153f6459828307cd3a4e0de8e92a9f701c40c1809305d153e6a35921f29d20062a7bd39b047953d61b48bf6a9e74a5c8348b42a9e34884a5c54c78186)) (q (ReplayFast.packedGroup 6 0x4cec9db469b8d3633c440e881b030a4ceca4495292a5e1fb42c4858b070a111c76b8495070251d2a97d27f0d6622cc30d844705ce2a82a94d35d0d6222cc3f684468607117c1818440a76f0dec9db54a5a656362a429c71510a551c660f853f1879503e25384a5003129861c18a608d370344a07875d294a1a6a7dbc61b2a551a6ea388fb70d364bbc0f6919aa94b1d741c0921305ce54a42c185890fee092403b8865030a4bbc49e5471a8e2186c30e8aa0a8e354aca528aa08d373edca8e858b0d521a9434d8583127a51c4a9754a587060634a8d8cbf0d6a526c97785830b1201dca528016aa5b52249ae552b8b16140c3fa85e12a3954a690982e7045616243fb833910c954966fb88ecaa474cac320551f8c361abc35681850afe01daa8dc18d197e2b74a4454e18e8213443a1536788164d9aa07c75d1ec24f4c3e980d12336503c1ba879904965382a52c1e92949503e3ae93d31ec2466c3cc818b159e325ca078255092e24f2a07c30b0492503c223519b802e466aa70cd5d0c36187404854a5837e0352904c37b24113d864258f60a9131b24a4452df8cee4b7a960d2c104a9528658d866ca8f7006c29a90d0a7a7162442487f49feb124c9e94e0f892a427a1a3c95913820d1a34ec3eb06c209a46bb44e9835a01da1d6c18d19090346082869d075a16c429786d30c1e1f1c91080d10d6a383c295801f031e076c99584e9192e0c0417e86989c1f041434e83ad0b6214bc30787c724f248840688e0e8d3b041406884e91f661a726b2c61b0036062c35a469d875a16c4a3d83ad0d8e04143e287c90f0603441d685b10d6e1414a358529003e186c27986b5036a5284956818f1aca31d441994311d66319c6168c3b17ee302c74b8ca7190104161d685b10d3a14c4a52810509ea186c00f80d1075a16c427486b5036a063c03b81db1fea325c18082fd122a13727fad4a5020a13d430d80d10d6a007c1d681b5031e02643c1951d294a041427a861b01a21ad400f83ad036a063c0ed869d0b6201dc3c784e91fea31d464b888906021372350c8b30d422b72a54c73709b9529634e83ad0b6251ac06885290c361ad40da87832943528c03b549d977a09a45f54e0f9c1e1ad2940c24d076d22e6a5186a307091a7636383ac8a5f1f1c29844378fa214c21c2d33b0889034606887170e2a0eb434d85b1070a1a7494084370a5d1a761d685b101a20e1438b87150d361e0c3c78437240d0e1606883ad26561c5c38a84e90d3a1a6c45c838529c2006a45ccadd1162528a34cc4dd1172135a068c0d1075a1a6ca5284f90d31034606887c70f0652741d6869b2a3d52761d680d10fa216c4a3dc6c70a61505e19a83310f8538b60ad84d681a3034427c83ad0d361a66a7492b281a30eb427480d12942503c34e86990892527416f932b1c595056492900b117a1d12a03c67b112d4ace37f8703003544561ba845d081a110419484d8a13f0d4c26e4f59a13e4aca44bc8970e853cee61685fb18750eb61d684f909ea11aa726cbd504722ef26bec1191cd9333e13e833c951b17ec72b47ef84722f2223cc5d50bc62282235c61b23a2419c21bd4e900350eb679d847901a213a454683ad197e1ab4357935d08d6333c0c58437061635f43f789009afb1694a3b858901a235f43b58e4d28f535f62d294770b12024c7ac87f70f0650521d6cf3b222a13a406894a1075a2a3479d8ffb09d20344a5084791afa501c93f951b282b1d8ca765407a44235f627480d129423cec23c87830f8e419ca988d5c875b2a3479d847901a21f4491086b3086e1fe442383ac951b3cec23c80d109d23ec454688e31afa32fc356935d0126025416f8d0b1c723d6643287c7244135f62748f3b1ff62a3427480d11f6211e46be922124fe1acca7687631c1f3d643fd4d7d951a13a40688f3b08f21e0c3e387d51de651ac2d286a9088a0b7c172807706ba19ec86089251d252a3627480d11f623cec6be83ad9e761f44068922124fe29ac3eb8a690f9629b428283ad151a08e46988a7b128a29c469d80950126010c022847929561ba48e8947700ea01cc2748a9f1c1e23ac458883307ce2a9413483eb12460a8419f94169e77549423c80d109d25054a509407295254ac79d9528a95313a40689415294254a427480d1282a5284a96540789d20344a0a94072943484c354893c9e7722c43548f3aa80f52a4a5085a52a51383ea9194071c1e4eb27d8c3811f6152a6a9294a90fb954aea8d85a50e0251c6a8d86a9127a419ca98844905be0b9403b81bd154254aca385531870610cc057c093015d54bea96951ca9531e3c3c1941501a213a4a54952f07020b9c7e3822aaa5f54a4a96c6a9281e110aa54c783282a11e406884e92a361aa449e94a8aa37546c359493d870224f2a95c1eb01a9505623c94ab01a211e49ae82df0f1e54b4a959414aa5b034423c935d05be1e0c3fb878f2a4a54b418888890fbd54b606884792a57117c9ae427784ee0cf215ec27907be0af4115552581a213a480d88812a4a0e04173801903161122235c47901a24d7423588e2aa4b549406892212a5349fc550552588f20344a92952787023572a92c47901a252a66ae940f87062a8280ec3eb009604645c34fff8bbe178c3e14e4d8ece3934142801885b70b6c11544798c1e14b430784791ffe187445780d109d2) (ReplayFast.packedGroup 6 0x1ba4aa0836f0c1e259c5f08edb18160d8c6dc932b294a0e8c356816b0b06162403b817f0306466c550884b06a20b8c13b955108fe1ffc9eb4db9857a1ba46dc4edb8dd24d7c40b83572a9649da4b3c36f0c1e1ba415e896726560e8c35694ab0b0654fa4b3d5410dd20dbc4b382bd1b73205c76d496788ca4d7a1b7cc65057a314462c874f183a30b428b954d06de2f844b3829d101a545a4b3cb0d16a22e3460583630e9e259c55c8ca51eba289c73b8cef0c0217fc119893112a21b040748f2e92cf302c1b184510a2e1d3c46886bf12ce1dec5388a7b140a274c31283a092cf2e340558b0d129a26e44c4836308a2145c3a78b510d0a259c1198a3521e6289c4f791a703a644a40bc436f8dd23dacaa0954d0dd20dbc59bd39901a2522459b436faa9a319417583871816550460e82bd18a230b428b8c590e9e2e345a88b0d0dd20a54342902715722acc6528f5d1c9e34cc73b8cef1b7218ac51386c106de53da6dccdb90bfe08241058b6b11d217349a881d322e55536374954d1ed7223444788171ed6400aaa6d54d1cd3552c06890e9291201dc9ae8cbf030a22bc550893d05ce55440ef8e690fed5536aa5954106ae49de22f927688cb205c232527785be2984aa68aa0966f43a403b9277166e2a824b3c5170e9e02ac119894d21e628845028367125214e44b385c50aed555e307863aa45720349154f6ba9121d043a38201035e3dac341527784860ddcaa881f702fe225c357861524ed45ce45586011b7208241058b6b11d22104217842712a606748b95555a6565294356858324fa2b9aaa9c29d129955463b593d32a9f553c00c4ee7845a3b9a9ccc0210ed24e6259bc61d166d49de34180fd24ed553e42594c2a45b249c499502786ae01c412690270d6e3abc204892712663d441dd922d020d3b6e30780750d8e320c1d18edb2886460aaa6c24105ba0c42813c24d06ae01c403a8409124e4d84aa68f51297a0eec8138106a45b07f439b922d285d3d4620a8f50aa9b249c0fe8932aa530614a44952903721d1aa8dc58324254b661c1951b25b2005aaa5c7690b164f4c7b08d64aa93061435a50e98bea43a2232c46506ae0b7c1268310a78b41d45508769278934b60c683832a3634b4224871305ca005a83ac76b070241d2aa3d2131f62160c99d55458706546aaa1c83f0a861e9285ac37307ea0f7a215c4a7094a466a10aca7313da42d44aa8c9b137e31ec0e9842b042a10a2aa0c2bd0fb94d7e995935ea8570b74a15553f998201daa14cd8b07461a6c573911b285154f600b919caa77378485288eeaa73400c274552b90960d4c24a92cd09b95446907837526b7110c220818526b52c763b48b1caa07099c4208b6aa96b167c3bb535b85be01da874c8150b061b242db5071807e00f43d4417b931224a40bd8960815711640554ec78a0a3b1c0824f0185fe3c02833c51910161dda7cfc83f21d12d3e087814e96774e941f04ad78bea01da34dc0fb15cd0af623a82bd18cd0f5e36086bf12990af6a998ad720e20af41b99538857b41c460e8ad718b20f5c62f88350d360ff415e8c3b0a7e2cec5638ac51bb6393c6c489ed1b3e1eac3ab825f2a7611fc1f2810f1fed2cee8388c1d18b254cc1eb8c650d36302c62f883515ae2f841fe82bd187614fc14a83bd171a2d4458688ed24c62ab424491b912a602244f389c7167611441b18835119e343455c8345139a376c72782f119ea0e847cf814507e52cee3ae87ff1012201c3cc8c9b048a093c0cb935b26110af656b861517c21d7434d8c0b18ca0f5ca9982bd158a362493794910ffe1adc7db8ef320ce160ca88919b25de472c7908b4f29690af656b861520e21d741de8c5907ae317c41a869b2a6623b4475847f0dd23c84a91950316760af4a6c55238eba162ca9583a30d6a06d4678507195ae1a6c60583d700fe2f841fa8ad707ae1a6c605807f17c20dcc3ae953324163edc9ab825304964c24550858300ee03dc8384ad798b20f5c62f88350d36302c6328b8d161a54cc5fb848519022b1c5628ac91c9e36244f68f0f13f6548c14a8c1d2a7609443ae87990ffe33c47c28873032e17ac19f9237119e255422589c708124fdc1a2854501fa0c4c1bb804f15ad54ee6058c6518be2e345868be1292248dc3ae926f284e54dc2cf87ff033e0b343fb87fb12aa16244df886506260b42a9cc3f70a8b09443ae85450f31548e1eb87dea99b0494021535786e61e641db875f0ec25332905c78d1036482a913c0fd077541863aa87a485073894a9c828320c12b663ff8f3087af319c408875d0d3654cc1eb879904a6092c984858b15b22a828f3c6151e3940c69ab8f0b14d933063078cc0954b479c5524cc18206548a59bc1830d5d2a967858aa495b3187478543d78d3620443e988672a6631941eb8c1c8b2b0f2c519859494bf24d452f43d797c2302c1b18451179231643ae876d010e3cc44e68e4f244e0f5c61d853f15b22cdc5f08c0b06c611445c68b0d11da1eac56282991b1227b41d094912376233c0d4903095b327346608cf487af18541eb8baf07e2394c1ce8c2d01ae2b62913cbc917ee0fac9134f3193de2b1c21388ed059a3cc2a9cc2231c4954de2288363084d46be13391ae966f20cc59b45958ad215ac2ca85eeaa6b1bdc47855338f160412a98c3f1029954be2288e48a8eb)))) (q (q (q (ReplayFast.packedGroup 6 0x55a610d804495ff2bfc5df534587f6414c1b99345116a05643b494c6928f012c24283ef128d328e6a28ca31d2d559655c88ceaaab007c09b54078c1e1b1c641867b280e55a431e54b3995e194c12f8a4307be0d7c5275317a9662ffa651cca30c5d47f633a89018c2a341c3328b1b12013d065ff8beb293a0da41ea864914053cae42e958c9d130c1418584dc91ff560447f4ca383521b12550c5f526c1297e1f58be092eb0da48b08e7292031ab498b86b48fb304641f783d083131f640828ca31e821f7c0c4861b0c3a2a8430a8c3b116631943ec875d2a6631640828245183a1e6429f89011066217442f87e7233608acab2825f1572393c3d549019e5604120c4c7d92a66041448083a3190e1abc356858312ea217c8cd818902fe56424bac10512021ab42c186af190e0e8c3ec875d2b1e33c40bf9595233524067a087df020a240442e885f2336128c0e288330d6e302c63287d92a663d0462f8c5916a22c3447386852aaa30746168975187615642fd853f163a564c5f094911d120d8c55c8ab30bd23d7451391fd0df632a43ab875514bd564e3ae948c9d1317ec6058b8d16a22c345f0949106c62ae455d8f5d144e3c3c744809f19521d5c3aa82f5192525d64ba810492031f6408295932b2e466c2518900ab2f0414acac4a1122a23faac9c75d2afa5222ac8caa100ee092488644e581d21392ac7d11b2986466a659c8af0d3e32cc59f558d8942128c8cd5117a22e30eaac5c2530f3156261289482831f026400f8585031e1ad2a5ac59b2969561e5ed874f17b956162f085dd0a060252ac1c9151c3956063638d8aa35724548d5557b99e21f94366957a9bb321746ec557fa9124bfc356557b82fe1ac217fc2ff192d55963ff8cf10fca23340bf86b70d615556307957b2aa9535e3ae9564a987530ca6b8092aafb1624569557b849e44323eccf410fb155e619d84a3260e4a6400d80192726005c8d48aa714d60da42fd874f1409528647e833b294155de2c48b3eaaeb077c0f48166aae7102412183baa8171024a05555fa83a557c5fa4cb38b0632caab8c4a109464a82ab7c35509ad55b66178c3d1cbe2f8a42ac855094223faab5c4ad2a8a0242a53c6af0e8e076c0d794a6aad3076ca215567a36e11449834d8b9b162b9c0f29442aacb1fdc10e8798a6a316249a8556389461284429919aaac3215447d527586d2114493a53d3a0064f4aaafc369149d55765c28d2d16e1556e00c801b14d5556660b8c4d184e2a3461a4f5b9822304c5e985fb1eb5555e6038c0117fa508472b55519852308c6eb8c10a94312c495047118e2207a40f294a10d6918a6314877aaa9b1c04366954b84061d1a255c4ab20ea024aa3cd4792a83183c35794430c8111ae3b4858b08d52b063b587f70fea08a4560553f8fee22c42244cc180e23302a9cc71111f12c7630d8b1caa2f049c0214f41820a211c3808f40aa230b7ca278c97153d139607084e4a9b352e457354a58e9e33b427287768103247c040544f85be2982a14c33104460a4a859d08321654f5e0878166a78b063404a535f86160c1c160535b81fe430215ec61522e5041615e81050fb14d46569935ea59b3a845fd527787221dea91cc6b715921d0c78785e710e1296e24d944e8d8b018c52d86c4a2e7186c30e9352a1fb30ac0038c2ea0f730e40038c3ca0df02e40764105820a319a16dc38105b5409e1c084469ed70ccc2214f5b86c6281243ec57b10fa16da76dc35310964b32748c6ad1d221ac243ec87d0bc93a8e06b8e8887a7277c1e94e69a006212c83d4a59a676125426e49b394e636ec87e8a4e91eb007408345778812093416044f196ea145c3ac4105905604121d6c3fd056709dc79094d884ef0df47514105aa82307413b8c6518b20af4628874f1d722e3458683ad0c421a141b78a59187614fc0828c0b05662b1c5628ca5139a376c7278d8913da3b1c73b8dd11b3e097c419922b11ea395c8ff865517c25244455810f1996467c5fb8fe7033e0fa47ad89b2856723ac4779057106611fc2bb4105aa82307462c82bd075a296461d853f0d8e183ca85836f04ee31443a78eb9171a2c3408284f1158e376c7278dd123fe19540878ccb17ee0dec21582b291eb1b1c307863b15ce040c801807728520d5c47a4a598d8e32ac91086c70c1e2962696c0a701422de429f856a96ff14fc8374105820a48845bf9002966f4cec9ad44f18d8e23ac477883308fe555c1ad89272676137439e82032a710eb613b82bd2a821a145868b51171a31646288c1d18ca30b43a78eb9075a2f842328a43158a23ac477883308fe13c460590570aef2fdc1fe835b06de249c26f84d9040607f410280772a72013c18585f3058209f488944f188fe30b460e8a8d187634b437e8f6b2789119628b874f14e636246779067053a02ac119894d12a228848798577149e0d9c498853909e10eb66328c2d075a11945628eda88cb30b43a78c1d0a2e29cc6c487770ffe3b6c5638ddb151a30ec37e9027166d0eb660e83ad14862b1447588ef106611fca888815278a2a346968c3a875b119460e874f0a2e29cc3bb87ff075a2b1c6ed8a8d18761bf473443ad91d623bc419847f075a4f12894ce77114e027a874c3910c5d3b6e477847f06de259a6dcc6c12471259e1ad8409124e4d8426c436f902a0344874427798ca) (ReplayFast.packedGroup 6 0x22d406a88330e9a05ac3d38a7f14e635144f68aa508ca509c660d2ab17b52a96ab68bb08f0b16d4418469b83122a94307869b2a6633043c2869b2a662a94995919d84a64432660caa50d3654cc66082151e1541463b090509e1754cc6788f0a8f0b18ec6c588b711f91a6e10a8aa5230a1e140c484110d36183c8ce469b8312183c82984110e22330434d818f012201140209541265609349af83bb0c6a52523c2d185154a0624208860f042a1e148ced221295603443568521106218e498c478583125604208860f042a33040c787850d371a6c1bc80fb25024caa0c7cb1d031e15623c2d05329d91e063c2878126ad2af61b98097093a0a3455e4ad98c1e1b1c33d863a954b512c9b9818915b21f54a99875d23fa243447c885f10ba156458e8ffb08fe33ac8d58aa50032005c9c9919d231e2a9c54d853f0bf6520e13483d2a897062456c87d507f60dcca99875d24163c749ab861d0c36092ca25537383122b64a99821528f64dcc480c75d0c2a2404a91948d116a19e49f580cd0cd94dce0c4821515b254cc785881d29120e8ca6b93732905535e0c487d528f654cc7858cf127f6535c41a881d29120e8c3ff875d2b262ff4ac78be8ab2720d49fd87d52b263a36600942117722f9c5cf853f04d239ac74687aaab2720d49fd8aa52b1f3e142f382031de92a96552840d251f0ddc94754d7981230e4a0e8bc728322fd45d68269090a0f4a9fdc4130d0203f410093faa90710349054f0b8eba1e647db825304964c242c49483287a3c2c049548390ca535aa3dc75d0faa54cc1fd83731e3a482c30e861b0f320a0c125804319f9510e8fe81888e2318540c48901116e23f447c87111b360ceca3d4ad9831247f456c4cb183121854829821506e622d43b494ed274e04cc58d855519fa1ad404c82ad2886520a56cc21503121a1456c8b11172231846298c2f187a563c48688f9106632c2ac7cc53042a31845c88b110d0a31a441a8cb1983e328e2fd85171bae4adc53f88051006328a56cc18915b2309ca758c350bf630145c08215189e2d14580818918aa20d48c28c170a7e017cabf8bf129a212141b48ac7192b376c7278c950ca60f0c3d54ad98312085456c8ffb121a23e442f885d196255e2aafcc0918725074a0c8bad17ea39acaaf8a42aaf346acabc801b0032005c538802315363cd45534cb189624a7429a8cfc95b308542328189230a1044abf874f15b220040038c311f8230845fd851719612b663a78c631856507460d8bf50a2e18a4773848506d255c422588af15b155fe492841106e64d148b99053116a1da4a7695712846502c12680f700ed55c603980750b061b24abf8e9088cb1194607555b921e23f447c885d2ae153ae48788fd11f21284251885d28b7005caad540790ba4c1a8c2c2150fb53bfe4878e1c92eb08b406b945a88cb53ac60442158312501c10a8c5b031211948fe8c0717ba11441b181890fa2313460c8c290a2e1f5c5e28c371dfe563c5d5446583121f4410a8c4d183230a428b8cd518ba1f5c5e28c07124247f42328bf3090a539c4ba4ad992f6289c56c4975980e0da461b8bab07de04648779184842b0624a0381890fa2335410a8c550e9e303c61087d7179a30c41b791fd1f8225d4ac98be492eb3f046188c550e9e18a210ac189280e085461781890fa2314c3a78c1f181a1f5c1b791fd187a17ec4ba8be31f6a0d8c0d24b278202104c33f8b26842b0624a038214ab0319c448054f986c653e210ac18923fa1f443eb8215182e309c6028bc3186a56045ed836308a256445d4958fab1e539aac8cf451ca556063e88c27186a17ec60b853f0fae2f0c490846517e2121413483d329ce2ea21e9ce6b02320fbc1e98a4aa68b1a0484e471f86d21c7a892ca2b14513d6e3408dfa88cb37141fd93450d02187430d9581251108563a7818923fa0dbc3eb903f0d0a08545768b6d18022ee45ff942116622ff429f915b0c522f442328a17148629fc57b86531ce62e7c0879125040a1a040b34629881a4d8477342158e9e06248fe836f0fae1f444ba8215177630447ad8bd314e22acc4e4836308a208e477286290741085649087d72b363dbca7395910e9e1f5c29f901d0a2e17ec8ad9595140a085451a8d97176940765de8beb293a2f54726901d1745539e49087d7207e1064102868102ce1d2492981e929cd566e3a789210fae1a14ac79597177e308c5d28bd706c61144accc3f11d91565e3a787d70a7e052c28b85fb22b6565410a8bb506c63e2c6cb42158bf6145c3a78af7142e28545398d45210633cc6de8da31cee1ddc74b8b2916ca375ca818e570d82232c4748214ab2b2e6c5cc959386c608e40d2ca0514e233ba0a5c74f15ea2dd459c8bbd17aa39345d1836308a20fc47b48f491606464c40589c913a2467c7118a05130a038c0d286490295563e20087d7207e0814340816702d2225c09286cd021525d63a78921207e10349b0958f15fe25d45d08bbb1822304c5f481190bf60da41348c8f25a525d64ba9591977e308c5f68ba51e83145c4a34aff840a1a040b3925303d2136a4bac74f0a7e25d457f85fb17d64c5c7398a87198a277c5648f4120ad25d63a78ee7177a25d45f54ee78a2e37541af8a0514e228d46778ee70c5d375628b83b50766035c1168dd4ab1f10349a29423261a187430d9581806a)) (q (ReplayFast.packedGroup 6 0x426c8338d2b206a557492a8d171a3a120c5dd91eb17a543f661b8bdd178a2eac8188c18a17350845e88bb9173e40945fe509b8bf61d3c52789d714fe32ec68e8be8a03b30a46138401081a105c20c8f6f182240748fe8c22a06317ec812c3f1161d3edeacc8bbe9f5b039c22883630bf6281451a8ab31392365c93787750741052e6088c23186214fc0a54f8386b60b24165821b264e096c270830d1f593dee29f94829e8b0d6c16482cb04360a4c19c833711461cf426f471f9f82308461f8bb317f614fc38f4f0b8e9e2e845d285fb1dff458468e4e8d8312284a741d0fd184d362e1858076806b0dcc30e861b006a55a47bd4d1d8bf61d3c5018cbd0a2e375c9ff877710664b5a083c0c50362041a661c35f1156330c1da4cc7843a1fea658c74f0a2e128a2d6c5b50b5a2292480c4511d911cd65ee8bd517b62f5c95a8bd28daf0c3446f469b8d96237474186cb0dae340c66885af234a3a42251cf8b0c55063e28b8f3e8313063c36a8188850750b4748418f8312063c141953315b10a0e10a818f03121b1c33d8ad9244203442d995192959063e0c48283031e3fec48688f90676217425192988507063c614828317ba08540c78c5d180e062434d8c4d0e231f5403f469b831e316c603821518ae2e145a48b05031220049378ab9194a3d7460c91fd0a2e449c61b8777047617ec789809f0c5e1b04257c0e1168d0a0e10a818f18b631746148c0718ae06241418bf306d2121425795330faa42e44808bc5186e3c2c2fd819727f6017c5d583ef1976275c4ee8ec31a8a36245158ac7013e48dc73d926321cd12be0c78189095e47f461b44af831e30a46268215180e316c1418bf30fb6306428b8c5710020da42fd8f1312f61adc3a683a30312063c2089031261a00741bb82431ef50a0e10a818928f60a0cabf8215031251ec3ed428383120854a3d8cb10fb5063e0c4818f05063bfc34d9533095e183c3ae88b50c1e243c47e88f91b161284251885d0da6006468e44af8312063c14187110faa54cc34d8ffb121a11fc47c8833095e1cd46068c1f179630f45f18bf90a7e0fac1348cc70f551cd610a8189031e0a0c388869b2a661f5425781890e223fec48688f9067620cc3ea953310ba156458e873517fa4c1c74681df0d024c6a39ac7d51ff6243447c885d25b63dbc19d84510e69328e1f583f117391cd68d58ceb2726006400b8f45231d12be48693450e6a243447c8ffb0962335c19d885d19462c749c992e1095e559c00b918f06c63d165538a9b2b2229a277fc1891dfe0a0a39ac73511f1328e47e88f91a4212c4a034283a88606240c7953315b206240c787d50d360854a33869b0312063c3ea903f042a0a0c7478f6f19463d147c194851f6e52627c1cc0f17fa20d47464f459ede2f4489f8be49d1f2494340820508324c6c04c92528507085434d8283031d328e7c18bde8507062474787d5124a4d147c184012a665214a4c85fb19463edc5dc8bfd173e039c7a283f12b220e7c225822d05064434678820309b6138424d835c9f6f114403f948b18422f347a28bb299470d8c6078bfd106a14fc6514f83981230e46158bc7183653e45d64e8f831224949a284010faa54cc5f28bdf22aa2ed45e98bd7173614fc02582830ffe2074678948904063bd42f38871153b2a742b542838eba1e647db8283159e1fec3fb858910ca126c8e5949307bd39fe8b08d9e99470d7c4548f8308fe296e84d94b28bcb155c2f243db9d8e2b620c7c18f0312183c3638ad9296e51e20c7c18f0e22063c0c482150d0a0f6c5888b9118c2314c6178c1f187a24347478ca287b7063c0c494eb031e062434d8215121e23e441983db1002296c600873117fd296e10a869b031e062448788f910660f6c40088fd0946128452d8f6f2af217742eb954d1d221adc46b8a3717ae304c2288aa59cfe3cd251bc74f0bf64ad45138a3717a5235e5ea955108a2235a52dc18f1dfe062239ac85d29411cc695c8bfc87b71d3c6048c39283a306c5ef8dd706c645820c7c3db0e6a1b240c743dba30a08543988a5b07b6522252dd1850e6255c40c7c531031d1cd634d821503121a1439a8aa51ede296c64ac465204a309c60b8bf118aa30d456085fb090a14fc5f88b81168a2c04a688ac700be3252812c74f000e20046188c211f82145c4bd4a5b987230ac6278c1b0e9e145caaf93ff040a179c77a47358c2a1abc3568b1b28d91cc61d18189042a1cc439a8405124a4d148b995710d5e542c2fb94a7012e296a39ac3a30c2a1ab445a8b1b0ed619b49d380428d3f2c445c88c6118a6307c61e8cb31945090603f8bda831f06248c28417230a063ca44821503120d5449282410d3e1dac46186810e6a013c27084df26be406619b82929967318441a8c689583313c41a8c548d3f062410a948906aa249445a88c30d021cd402784e109be0c3c9af92ef15820a4a120d489115e22cc30e861b19661a7ca768241297e538c184830f10ca4bc449284d8958308a410f8ac1044a1fec2ee82c1065e2192552cb11172231846298c2f183e31a461e883519451cc61be837f29d90f6e45788b30c3a186ca76827905ba536a0c7c189230a101435b869b042a52248fe86cd124a0d5446193450e621cd40279173021a4fc426f84e1031e11fc24e830f26be155c037902504be0f6c1ee901929da) (ReplayFast.packedGroup 6 0x3c2c5fb83fd106a0d8c5a88c1d00be113455c8f31119e02ac89088072149113629f8a191c9e32543d5822d04be1e6c1638505009215a215ec38728620ff46058c3b175e0af422695710d6e0e8ca8586af004a3dc4432919b223605fc67841d798be302c2288c3b185a17ec5a88b0d0d0a239c48a958317ee324c0a0820509062ae450c8ddb1c9e345c3a385e7183a14fc54686530ad6075c08d8931125229744a486fb009a17348d84d17922a1b34a448cf11bb256347448794992711441b18c3b185a17ec5c68b0d175e039c941844d02320fb41ec8ae113921afc3608f57090236f44048fde8d371d3c6288387198d05c635b94890c5a32a41758c9280a30a0c0b88c51155e0a0c0b88c5118160d8c61d8c2d0bf631646328451140a22b45138ab3139227cc3ae869b18ce233c3ff80508d371d7460583630bf6281455984510907245446787ff1bb2563447e4051958e302c228836316a22e3458683870d0a233ca4880ab155a3cc435f90a52372122417c82ef028e01420b8c283181606240b8891f0d3505c63b68363187630b42fd8c5916a22e345868c6508a228144568a03149e29c455989df13e63314521931318be50e4400906725c22354ac186c117ee326ca528d170906046c1ea826f284e05c463d5313985a30ec493873118394bee41a90b2a5c3201411d8ceca38717f48e15203a46e480a94bc1b525c12b861b08ae0806b185401a47818f061e0246dc8db2059472e2fe936292c30d9c4b0511d86fe4bea233c467239520be88e882e9b9b215ca9c87631d4a373447c871b252d4be642b890d11f21c043b1870b11f607b494bcdc90f864a5c19987fd25de16a498051c38052470a55bd1a1156d3e0e4938f82a5b3063496c4547807e151a7cad1a11f294bde0389528a5c3080ca0a525f8c2a51a26bbc3f11aed456e37a925e810f239c04345438a86456a3c0c75b0f014b6ea738a36868f02941a352d78c1a514a955c60d28b101be00d806ea50b06fc9c448db91b64db2940c269263900261c3800884d71d5c1354edb8e5e3b6a91dc7032af5445624a9114a4370084989520d86c64a124b0c60112c147f633e935aa3d72454aa64e6980e239a2255c85f095515de1aa8576a3c30d8ca6248f791ee0e8a743c7671d0d477e1fe93f08ae319dc2b851db8ec24be28e5c37324753b862628ee0a27b0a2489e50658ed6419242ac91310a946ae1fa94488cb3177c32c51a586ee4de28c2c639243520a63ad8828955f247c557434b83b60d2a8bec37525ed45ce0ed91daa2c313d48be4839861e477a135c83904d61e9a886c0b5234d0a0e36a828292031d7440c879312021e5287ec8af0c36337a866d50517e53ef67de8c22850747f414150b98d8a0944757c2cb058e0d3c149428383120a0c73ac9251af138be5ff8c29184630c45d18beb262e30445de949d023214fc96983d313b6229ca804cc39d5e330a5b7c2511c7d250e3038e748d8b092c906428383120a0c2aec9251a1d11364a18ee485070a0c0c486851ede28dc2ae8c0d16222e446178c3d17c62fe45d883ed0232556c6348f4321022b844eb844d089e351472f94dd0b361b122aec189146e3dbc85c855d186e308c6008c3917da2f5c5d2845101ce0fb41ce89c91a76322c71789251ff6403c23f917a8abb42e40c48a371ede1a148668ecb16de2bb45b68c071662303c5e88c0917ce2e7c5fe817b82320fb441a85fb1e0a14fc2ae8e7f0dee39ac22b84590eaa1d5c5218a4b02f6351404f894c96df062451b8ecb0bf643f45ee8be5179e2e6c8aa8c81158e2f4c6ed8b6ea1fb062451b8ecb124a3dbc87e900f227d43f62288a3717f62ecc1f681190aba3082765cc2918622f545f58c2b262e2e8c41a8b831d9623b2866c189146e24947b78ffb235623e423f84a110ba4b6c00c80172ace006c8c791a9154e2b8607383ed15c13c2e41a848511da2b144f68d89158e114472486c10d7e3c2a85cc189198f331c84b50b78d02407284dc6810826231a047c681011d3c2e890926f129a26244dc8f0aa12f1d7440887930f2a51ac8f0501d8836231a77fc75d10221e4c3ca946b04a6092c9844e2fa1f630fa663c75d10221e4c3ca946b049e09149844c958a7e17ec4e68ddb144e0e8454686530eaa1d5c07081d7212d2cbe1258cde954b1e4c480d46b0e6b53a46634283831236141418c53185e316c60681890d0a30f4492955b183e1a7c398836921991cc62fd874f1dfd0a0e0c48d85120206244928283189a343c6278c0517e20da4a758c94850724944808283180e2ffc95784650e623002141c189124a343c1418c291832145c0c48a370e6a2fca51bc92511af1a0485b4735986e30a4492818917561c7c6bc8bdc8e3f0da422883ed165d0a0e49281891a1e1d3c492890103120a0c463840d08323dbcaaf8c951ff623e4250947d0bae55e2141c74f124a0624340955f000e200438f8ffb11f2128441995790bba175caa682830d6e35e47b7873511ae28dc2288aa51c5d3c2e76183691f22289c21381cf228e09bc969473191f220cc3984e8d87f6230268ed41d000e3f02480c18912423a341f4901d0802103420b84191b0a3dbc4808c0517e230d45ed8ba9182e0464228855c92033dbc87e90b90e9e34746098bd712022efa68ec74f0bf628145278f0b14e2272450a8a4314fe))) (q (q (ReplayFast.packedGroup 6 0x1aca766cecd11d93e2e90088d0991b3e2c72e42bd991a0af27d5c9231f553e0e2c494470d653b2e7c18eca9f5b06146784ecb8eba206c2c18ecb288e54727c1c81b2a353d9e3ae849306f6100457891dd159a0f7c0218fc72a8e3d5e2308cf09b7f17ec6df4c93992630a2669c8310f0a334a798c75d06ea092c99c4f2b80e2094c6704effa4fe2a7a765c75d1036160ca74951d1de6525c91e86b5031a548275cc79901a21e5274ec37b07bd38be2a09060991b0d845fd47178a0a1f4466144ad895a1c5a255c4ab070606346464717831624f404b87172ad635962c58d648957217c17284ab0ed2162c3fe4dd991de23ac23f883320e92bc63b48e9c94bb1624aa493d28c530a0c38186ff00661b5420689250e021ba4314806f14ba30a461b8c5d189a316c5f98c570bf62004a728ac7158a376c6c48ea1119e2eac225820509c20cb426d4a5d8daa2bc452e8d6da0f630d252ecd49192617ec52e8d169a93532c5fc4af1987e3f045784c939d0630c2314c2830e061bfc20689250c52347494c462985061c0c37f80330e0218a46494033881a249408f8373274a0f7c3958033267918a614186ff081a24943818629272634761a9884b1db613849b0836f156918a614186ff0e021c0c37485fb0c522bc23f1d36109c118a6314874f182e2fc45468d1520ad18a62fd8d1717e246a45f483530c521f8c03985f51066400ca174af198aa30845fd874f15e1324e206892503120d4c649811f274a1cac26f4c93984e30446188c230dd2324a665c68124a5324e5f5853f0e9e2bd45ba90571a2e3ae456386051bb6393c6e88ccb0ca91bee14187010dd22f745eb8bd517ca324c37d915511d62b1c6ed8a8d17a5324e141870117ca2f7437f87030dd22f6c6498bdf000e1b545f14c93ab0e2f6c5ea8bd70bf62f7449286851056324c5f18b9b17a61a6c5e795971a1d345e1b49088998f23f479588f890a7244c66388531ece5634ab04cc79226558c47e4cc38eba47a215ecbfb179a2ecc15e826907de04648244b858fa23bfa578c369266529166a28d891986293a34dc369224a3a82028c68500a21ba40a58c2d18762c345c68c59181617ec38186ff0e02466c63381050d361d3c6288aaf18ca282c62f88351e1601fc4758bf71ee22b1c0878a449417249c1a988111096227234dcc3b18b21ba42fd9083148647920b8c403279d052e02886e9070e1c0434d814b1802301c5ff8c0f0e9e301437d8c09106a23ac5638ddb151a2ff20a5c74d0e021bfc38186e90daa052c6148c372532317462d845102e2315c03f8a0b119e1ffc400951d189a51ac3ea879294172ae45598ddb1a764464a72810f1ee105c694c8c3718522494374838719260d4c5d583d917e6100424d8edb09bd052e36a88a9070e1d3c0a5817114162974492900f00fd29763a788a7170a30d2505c38719261bec027838718a630d460b8ba908a22a345218dbb1ca629745e14171870e1b540a587570eaa1d3c49288a9114e30fc5ac8b15172a31a49d68c5508a22bc46108a8d148635146dd809f02e2282c40d8cf10bee080c3a586811766522c1ec91df17f5282e49288a90e9a0e1ca74846b0b0651ac9038793045a1f54505903f29160fa41028681213a494a5c2cc4f1e0a305a582cd1515192bc637d8c548d37014438086ff0e061ba434d8af10daa316a578c925185230dc2fd8c0706c628144e48a291abe0e1c2288af119262eac60c80e71b2e394c1ce8517178a0fa47d48c4c95e3301c2288c5d06c628145599083158a2e145828b4918ae49bc85988d101564484477859f1076429252dc7d720391a6e02886ff0e061ba434d8bff260e5084600838717fa14fc9b8835f1ede100424d8a5a8d371b541b180510e021bfc38186e9070e052c578869b187932565468c1e95e30e1c38186ff0e021ba40a58af1192a331c68b8c350faa5262663c9250dd228dc6638417118e1cac0278d1727260d3c26f8dc90591345e1b185fb1d6e14fca0c92fb1841331e2288363070e01fc7e08d6d291532561b18d1d140a293c5598ac51dca02ac937829d0d7e20045a68b09171254ec6314af188a20e1c0a5836319262bc466385fb145228ac5468c950fa2305a663c363187e2e9461a851f17da415c6a49282992b17ec5148a2b198e5562649c925146e081420c86810fae40fc929816902ce049429a810b06a6126c7494af188a20d8c57887d719262e945df95991825324e1b185fb1d6e3eb429f8ba095e31db42288363070e2bc45d28c13009e28747db4af1924a0d8c2fd8731140a293c5598ac51dca02ac14e86bf18422dc45788b352a75052e0c48c2f1862308c492814b1d0652143ea8d0f146e3b2a0a5c68502961bec613414b86a624940a58a37040a106434087d709be40fc24d925282971db4492804f029629763eb8a1c8297052c7174a1d882e3e0c583456d943a15b237dc7d1198d1a6e9b8853f183d120e72f8bb2889b37d482b42bda59a2eca0c4c017003606220ebc0170036006454d418980322a9a028c28303123164028869b18be302c342874f18a22abc63284510eae1d543a68363187630b42fd8b51171a2c341c381d718ce50c441a80091e162fdc15e8141089a1ffc9378ab91566273469d8aad24c623b424491b912ba24b44f280e107e60e72226c45102821a142fd8b8d161a) (ReplayFast.packedGroup 6 0x216466e50318bba17647434fd98a9a140a7dcc61b0c3a3b2a7a2cb851b92335c3de4ef39ed64b62765c045008e1f0271ec919252538e600d801926b537965ed836117e134766188c2117ca2f345d9902518a93306aa293891102006c00c80471981332e83a885b003133069df94f2970b1f0494e87ba95ff17742ec87ba94db1ef42f087c0850700cc3808e390505298629f903a94bb4cec26d48b992421f5c85b487d80ea1b249ae403380661bf433a89251bfa047c83d46fb820e111a314cf671761155e7b58a610702024a1b7c361210d06261c18de4829709a4057c8351d9900ce01989210312052c14180af0dfe1c0c2068b850c5234749834189806624840c483752056117420683b506de124c9438557009e041c2238f010fae33022abca3715fe1f5c81f436f88ba321426d8205020d0626019892106de125c24984950312287481f8a5d0d3e38f42f988490df6155c45c418992421f44536804f198206242f986ff117221f453e88271bc652241018014831310dc0c448b98be61bfc4518359098652243a34437a31e4e4c0eb9299236e46a4a9e811901ce0fb4025836104d2457a1b7c03306de212c019836f1996026c2ac843706a6248455a88a314b21cf445f436f806624841b78ccb143a40fc7658a5d1c7a4e2445c4e8f9fb2378a43ec92106b252243a384d311810dbe0198921199628747478ecb06dd155e2f98921260a0344a44951f0e8e155c101887d00ed297696d870305790dbe50e903f06de4cec59b8aff116222cc71e8a5d27121a7a765c37b08024d1456683df004a4a9a747cccb143a248451b8e3d27121a7c2f986fb113538f637f87030d3d287649087d7143a42dc0274ccb8a3e1f4451b804f212e330649084171e8a2c1a537cfb911dd10de172836f198210dca9f818d14dd330640a90030a6206149fc8a6fa0ea2c7404948b990921a7a37dd2f720051b2e61e8c2f18a6307c5f18bcb20622ec234fd18f2a7a516c9c981d7031240c48db417ba912547a037c02121b500ce037814b05061bfc38180af006605ec31486d5180a301c6078c09000e30320bdc14b015e103449282830e061bfc536804f251e47a43ae817b0d3e1b2c19692ef09c2080c67846cb8eba136c26c8203065e0ca467887f68d3f12cc4328e3d09b105ee3ae936108de160c40d9308815f1bec5e8406f815e1bfc381892502f61c9436486cb29120f6445c806e87b30d3452c417b815e1bfc3818fad124a15643748685252605ec0378c93274e125488a869f1d1e35b42fd8a6f1ece3a845218a731a8a36ec6608d9706c2039c1ec83ed0a0a293c1cf844b0ee60b9458e8fb114c229aa537c925146e1064102868124a61f6c15f84de94db28dc20c82050d02494c3ea903e857b10641028cca82f72494765933b02f60dd4815840d1f5e4454129937f076a01dc0db84e082f73b2c99d80af0dfe1c0c7d689250dd2403c0bd903f18ba30fc7e08be515fe0af20bdc92525263b2c99d875d015e1bfc3818fad0dd2107c342900f207e2bfc8ac8ef30d4a162c45a952706be0e0c904917d14de2a6c5368aa913fe00dc52b8aa302f62a9a779cecb26761d7437f927f1de6547408486a719e2080c0e14aff924a106457f4fad924a047c24984010e56137c74e832b26793e5e3ae82df19e21fea79ac68110de1f6c45f4e8f98ba30fc7e08c2118c6315472b92731e691a8602782ca897f1064102868102c502be81180af097e1a14649869f0d6e1b24a44933b289e1a8424b849500de3a3c457876b27f53a3e23f8c93293655dc3ff88332a4a4fc2350d489289e3ec435093fa897f1a1481180af19261a7c4928cbf074653b41c0876b1d1e4e9c7cb847f092e125403785892a421ac466e87ff086220cc2eb93f10e8e081425f81071ece0ed46b68e0917a62f6c95c8bdc9adb35b461b4f97997e0e8ca7682e70ed60e043428c930d3e2cdcaa38f971f6216bc3ff883308961174a7093f10d023d9cab28ca5139a33047bdc36125053d9e5d58bad000e2ea2747c4930802343c13b87da815f22e47d685891d963d9c492900f207e3a3c05785f911662cdc23f8497092a4e4c8d481d7253254f47bd918e9f5b0e8c65f875d2a423eb435848b99d961d74366948919e20b7ca4d88b8a7ff200493853fba9da1da42c583a30d9214c459f8b1d2b0a15629f8cc5d187e308495c8c54a7a71f6c04753cf8c36511c02194fc815f0e8c65f875d2a161abc9ae95271aba10fc40e80aea74f2fec6a48bf28d3f1a7c62d53899aca062caa2893d0121359604b80991ac94de620d8fdaa047245c811537383124c1c0eb91a9275a54f48c792991e82516a967cbdd17ca2f8c9678bdaa6e3039c1d0536d80e601c4418536386721ff29afcb01168a2e0464e535b808e010c336535787da36c2999c49505ca111246dc91911b64a4a7e3c12d080e3f1c86a531d86a209f4164531398b645446294f6b9ed6111a6c3c44b1b0d4bee4559024a5c3049c33452cd826a14d28e6c381239948060738150a0f718543328667163641ea6f8c41b1be147a63ea84112171479667e8dc91b2946c62028fa8969f2d3c336509d849e1e6a844c04b01ce457a83dc92f0d694186185825ca09318543328b1b0d59334e1878cd29c1704b47054fdf8b6614c27e3cdc907c53ede021804507c53bce3ae8ef31f5a)) (q (ReplayFast.packedGroup 6 0x52fe3e58d12a96f1c2433a8666a9674a540a854ad8fae34faa55c4231bd2026498a53d184d214f441b87aaa65f1a443479143919a23442c9819d265d42460f58664968f2d1c98a507b8d6e47d26e5d4cf00ed108e338860d0846338a5a3c09903d637a49aa4a9f8c1a18fc9e880c3003e338c8a1866889832ecc1f68361077a0e1c4e689b1194a2f3420e82391b620e6c1cf8c310896035c06c81a71b96318c5a38919098231a45958801181e433c7d88505153e18fa5a3c239172a2d6458a909118d2115c4008c21219e1de428a8b469b97248c6108dc70096372c62e4b5f8cfe184c83d480390062d7aa53c8e1104226a2a50c12d283d526e1298076a93308e44008a52a92f14e429e8c7c82870d845388a7b191625144e98e6d054a050c1cf54939166185cab483b2a91725fc40754838f9e2302a3dc7630f9e3eb24bac9750c5d4d8e8149362a8f32b1c477546d85920b1c1aa825aa8d31d6c1e380a9093a335aa2cc8b11166140a44ac0f31129514e2bb8076820b12ac082544f8bfa17ec619544ba6c255bc03b544985561f02a21c379076950ce9b093df00ed50666b68c3ea82b19ec6c15413845a1cd43a6877aa80f175c2f18748953f18443098a9ea653040c209867f265205a29fdc5fd189533e648b8cf8a783049c9e053f988362baa71cc667025638e29f8c41715d60a0a908c375076a4844081830d00ed4596104831705e209cc8b28344a7d71d6c3e38a6d1ff54f3e910950ca7332f9c9378bce844b089445988b114da1ef442d87e523a2006290ecc0b241a2f82663c75d19e21e64129824b26120bfe2d3807683970bfc9cc41c9839607241e7472d9862487462a4701a5da30b2255c4ab0e5a24543808cc69c67205c719889ca78b094c3ca53bf8f92298a9d9cb9f1ef62f429c4c24f19c112a625488fc9cf3201c73c53838eb64faa745c7cf1d154d7627d8552a5ef28ac32952038eb61f143dd4e39802e38e21ebd23707ae480a240c36913f638bc4a192f7125209bc240811b07a94d6e111828aa6a309a4153533d82f210b2982c28127b543fe01f803b21fe2cf297bc9591252046c6b952ed983a145c62851f98eb64bb28f5cce1049e01da7fdc75b267d333e3e3875b1709321e3b187cf2029320e26c84df26764d8418781b908f913e627c852c91ff2d948518b6086a30d446674853849647e238acc6117be114460444ad8eca1d9c04944ab9ff6214c380860f095655c43638c870bee12b404b92f6895b1c0430784ab2ae21b1c64385f71ff6320c1d1919b10be12b43ae91ea895b183c3638701074612aca55891511fd12ae7fd84ab0e2a12b48cd52f7922a529a8f5d4c323d633c288dc3a30d5a1abc2c1817f2006446a96dc7750ac51c5642e858919ba1c5296cc795233e08b40d483a0a5731ffc3fc4e2984be37425a7c67d1c51157e299855f169d0d5e1ab824d05954a9e81f815e84931d841248794a50704041dd527f86ae0b2c186889e8e7f136c39f84dea4e71d943b380908f171e2c068520988be0d3426b51b58eb61494a9388b507063b2a794c1f91e51445613f93daa1a74cec22050b789f6411284bc37d28251c56307871510ba16249a886b50ed24f12843c81d0f2941ee07a863ea0d348843fc8787a4421e1c3fe4c9d8036005c889801919393fee363867b0e023fec869809ca077105c04e50239eee14fc4538e6a9eef14fc13483ef02323ddc7394ccb8f96332a80ac85b236914a62a98b8484ab337c86d825500ea14a27d6c281080a4eca776caff09f62e12297c2830a5e0342720d3831645359642d87fc999721349964c9d808e485259bc7631d9529660bd872da5f20a0a0bdc2830ec605ea0c4c9231a1d05ee0bd870303111aa6720801883130a0c0c487cb124605ec66086a900322cda354c85106a638ac55a872d14b106260bd870303111a9e77688ea831305ec35486a70c2a187430d88b305061bfc49281891f5a32746c787c7287a010415e869f2056117478084468d5305ec1418f0d0daa1bf437f81890f9e1f1c354903f222614d434f8ff50579062637f8f45170a332c37f818899a73f0468e4cc18bbe178c3dd452f8b6614ba64ec01905c2112419d855320d11aa6440885b05ca1ff4354858b19a6155a0c4cb3710b60b943fe81890b16011a59bc7032566005c765432f865e0cac3de433586620cd43de417b85061d8c0bd44bf8d8232720bdc283097e05ea554cc4f175a2f1c8128c1a94d31544963477d994a1df41c88a26890730c42418c3e897f40ec2c488592afa511ca4486ac82f70a0c25f87cb108a0d0c43e952d02f618542a9487d85be205c3fb44bf850612fc00e802114d218542a9887d00322a6e42d94f290fb0a0c25f849710f929a61c0941290fb4e2466544bfa046107c1418cc10f9e1f1c25f861b0c3a18545a18023154627fc52b8a9f154e29ac5548a69153620cc40085171e261b0435f887d08fe23b45638ac5159232946c48f0f219e233c8fb89f690fb186c30e8091287a1854459903f279e2cdc15e807528661a7a25fc28319821f1c3e7902310fa54b478680711aca41ec085901510b61ecc9cf92c7097e1a7a83dccbf289e005c41c8880a02b2d0c2c58b3e9983408c1418fb910fa54b480a8f452a8a3304765881d0b16006c42d8b3ea02b0a0c7dc8d659aca4054048503b8b12) (ReplayFast.packedGroup 6 0xfe486a4ceb9ad64202667c06b1a2a00c2665c6ed1bd601aa64ec233001634441cd81a7212531ae81487fc96ab4c1482f82810152335c0f483e30a9e4f5259bd32b29b12a9e01d803d1cda2cb2193c8eb064e23ba551c4151b5129de0ba91a694d743144868e1714cf367401b49f997d2219c4fc8475274d27e65f5828317de24945fd8bf3106a2ba45b4843717da19d45578dfd1ce2230c5fc8b9d179e0fa435c804b01ce3a7c51a8a3b147e3d7469d8d93130e2ae447691af11a239e48d689f894cb17f499a4a5797f646045f64a39924a231a370c8e10dc240024ffc5b30c75274628b8ba092bf0fec1da46fb876a3c0437d48d7984a30ac5f58fbd106a24123dfc103191111a62348d188e0f42c427e87c08d3f243c70b8d9b2366005a2e4c113125914d6025859488db09a4a0641d79bc220fc2e487aa808f20643ae91e2806700cc7e640418f9a1efa01bc017233500ce23694a68047257c4e8401b94721eaa00bc03700463274a4a8d83236e1c1c9c99299002e1f5408f8ceb03ae54f48d494eb231d005e00d8019002e29ac94c94951b061c1c9c984ab211e180c8db8033008214d488981d70fb614fc70d841716aa463c04e91a91cd62a9c521851718d5008e3839393275a00dc00c8017003600cc01180471b863fe40cc91b7082e100420c953d2352463c08c81d729d64a64667869f11ae241601886ed218d235e5048a64886f180c53b4037924a1c1c9c980190036005c02385350cf61a04553918f03ae10dc45e8037275a2a8c66787cf14d654f434f851723ca39048d4837502320fbc53390ef210100de21b88bd0e0e4e4c00c801b002e19ec55385fb03ae1a048c780330046295c4ff80370a6a444c255908f11ae46a464e92990a7e39ac5218d4508ea4a8435c8e9f013e3a5c06d8509207110de00c801b002e19ec5538681124a14d48898b37120a10da59bc01b0032005c9d68b3715471c1c9c980190036005c33d8aa70bf6075c019802325320a0c8478a778dda3c1221bc7070036006400b8041222635e464e8437201e105ca3647078cea1c1a482c40111af127c1f247078036005c00c80470a6a19ac383801b002e006482e8615211e011c29a866b0dd217e4a738aa70066008c9d68ff9124a37f473888c3231e46dc20b80e700fe23ac5338ac71eba3a7c3168aa30d6e4a4a415ce6b06c24492019cfb72352006400d80170082444c4918d63006612ac665908f253220ac68991b706c2235c9c98d57120a2a9c95085fd0d72075c658945b04aa37f43a68c8d231d235e0eb80331056344c8db8fb72352332c94c91130036006400b80411ac654f449194eb11ae463a415d1130036006400b80411ac654f47db91a90066332c94c82690956423c3e881d714d61d3c41593930a7e180c6578119057a463a415c03319964a6400d8019002e1f44535874f03ae3edc8d484ab211e2414a7392a1154e17f435c851709463cfc53b8369045a46dc8158a668067444c00d8019002e01046b1953d12463edc8d4882b236e1034a5f8ebd0fa2075c535803327263b4ca73937322fa3902019d2990e9e09a49d6801b0032005c29f8dd1150a28ac3f48a65006642548c78f77115639aa75ed1130036006400b80411ac620ac68991b69ac71f5c6b1482b870e006400d8ebd105653b4a2d87d10eba0952a76c0190036005c7db838700821db415e869e9057075c00c801b002e3af4553882b02f6423c2fe953d070e010429a94ed14d640948c784190cf2507aa76c7d11b0953ae13483eb06c204648118ebb1cd93af6a9e8fb723520d84491801b0032005ca7390952726463c0eb867b117e371c3e8929914d61d3c7bb482b9f6e46a4a9e83eb06c20e1c9d689230032006c00b8a67090a3af4a7390952726463c5c1811913ae27746dd8a2b0062299441592a12ace0e7406b92589a4b1f446924ebd8032006c00b8a67008e3af400c801b002e2a9c7db91a9275a1214a9e83eb06c20e1c94c803304d2423c1e685fd13ae420c3a6874f28b61f4412a4fb78a6a006c00c9113002e33f48db89230802147c7db83e514d60d7c24f8d0f1f561f2ca9e81d7253208e43a78217154e33bc0198a71211e17f450254e78ce2183482e52e981fe08040b05167903a4ba281ccd891a8a17ec46688d1101240e44a8916712621d5c52754e583821b9aa71c5ab0b621d1aa6ec67d22ed522e1b9931ea65b198c0f58b84a387470c47551db8896407a88ec60d195942461b98377019a4f0c8484db58eb636d4856505f8152153c14087c90eb629b4982911d1d960df47c791db25993bfe2028fda951720e40e087690f3216c427a905f00ed203e30885250c8220e43cc446b88d63bfa075cb7d09562e52056cd891a8a17f480f88cd0c560bec0d3859d129a24e40318973141a2a2c40780ad01d60e3ca458a4e815b003405b80ac901f35142fe862b0b3a145c40745c5801a02d48e582cf0b8a15d2946c78b15b131de4668c77219d49ce5299564a4b319ec86050b7a51a290a256d0b7095a2bfc92c44ad8ece49cc256809526593ee6457861b1f720a1c85840c39646030c72054db9a2a47b2a6bc6ed23d93f067e084ab1f415346422889c9f433e84a278c22a06740cc61954cb9d3e18bca62cc1f0a2e314aa61c6b92a493e86a278fa087a72e7c6008bb928420f4a715c32f1c55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11fc00a9524991f0da4647907c802b077c0f686b7002946a60ef81ed233720e400a518f956634ec4768c66a30f22bc8bec7f70bba1fea810c859204145de45786170c2a45b63fb87fd0b5216328b1c6190c2e02428abc1ed006d444e1fe8acc95a3129456851058cfe104c0808164916f22dc6a550e19836307c60b8007183140b641a91809c7b1c6c01b485d90ba00da181c443060606d403b48db88c638f4816891911b6207c9b550c78cf63b2c31e9177212703e40485091850630a462185a10d6e38f4a00508f86c24d5a65fc3a3197e024282fc5612231417648392ea813f17f474f862b013e039406d91629ad3186c6b4502785ce409a7ffc9272a953eee3aa90e09eff00dc142934310b60cf27b2c70922d93ca63b2854f0cca1c14334932d0cc93b2e988938a9c5b33c4706c7950f26094c29380769bbb040c665c6dd0c7922563ad8eb11f92225254dca9b006d31ae01b828b1ffd2bc6186825691b333045c2444d8f92113244ad09119951ede45991868c6b1d8c42b8c6b24290aee3b185a92602383215ac7cf1ce90ab63e78a3682bb37743184045881218d4079804501220ddc9a74045808a18d427e815d075632b20aec0450a9a13ec27e8635032a11ec678809308121ffc156883310ae216c3d987b9006e0b1c16181f902ba0d5469f88310f0a16bc8e8901318ca319c4758ac51b1237ac46642ad8812011431a8763055a1ef41d984fb0a9a00843b1819508120dd43fe8ad302463bb43db834f1c590ab602284fb004209fc88283750245011631a80f30126065423d8cf11fbe1d8c20482b510b20ab43e1827b008a161ca2c83b2856b18d40798093032a11ec6788fdf0ec6102415d87bb0f861f3c13f827b056a011476580372aea2c7433b8c2d1f423ca463242bb8c6a024c0ca847b19e23f7c3ff88330fca215c42d80370ec6102415d83b311665164a4642bb83f203cc3b1840904860eac0488af10576135c23f88d908fe1f3c44a42bb85765122768c4970881196e42c885b006d18d61028409032a11eca1985a9077633c498c878501263f7c3b187ff1da20d3c15d82ab05721ef43e08a6d02be05a441988570fce1b9401b904f0cb607a40f184451c2a3e84632863518ce3ca498b4ed18812510c76842ad8f760ab43e14f2998be31446f58c7918393b4620484d72ae63b441da4eeda6060ccc770c497006d3b46048847f0ec60dd4a84945926061ff441987b310ae236651b889598ca18d66338deb2a4911ee039807108e203f49fb8830832b1024239847b112a207c644882103fe03f49b383bb2ae646ac1ba837901223b4448488d9038618d426b933103ca12cc0ca858b1ac918d61a782bb057218d40f1815e9da3138426d834f05760ae476886349d9709fc1588f29006d37be9e187c30f0e37226a1cc6718762414623489591621d943b388951bdd11ee2048d43123e102423d93191b9726a44db447b923e024c9c6847a9a9711cc3704d4386f237bc07b8c88999722cc1bb945c9687187430d80908f0f07b47b246358ec600dc7768d42889b1d6c98f40958c06332a049c09503ea16cc2da87870812113422e8093004209ec121876724f608ac3f392fd116a183c3069353009e0b0426784b71d4a18d23dfc7cd06b60b0a3c3c0fb0c261902372d3a5272d113604a8409076a0ecc07d824301271134048c0910125113604a86110eca22d20fac40920e64d846e540958dca025422687bf03e911363e485b30a561f348d1851303ea1ed4080804f0aed02561bc8377116622c422680750b5216d432081010756013c3c387b728b25234049c095012600da3dbc4090f6e1ecc160834f1a951e1e48f89b6889b4d843e7837906e60dd41bb84090ffe07d40818101191201dc02783550aee09fc3db8045163a51642c38037089a4314459863b0cde0dcc1ba863598ce2ebc6238bf7181630ec37686031f76415a226c6b70c6a07f486284d703da3c246328c4717ee302c61d8c67119a1bb422646e583ea0eac1bb81031912040407d876308123b2c5a186e50f0d38363f287ba968716cc3c3c077009e3832372c763202a22cc03a85a91a96140c3dc804f058d07d63b18b430f0e40540fa93210dc91e1e45986130c2253bc1218eca8dcb102498c947f281620c44228d4a83eb2d0c20493190ec620646448065103e3dfc6f783bb2ae6484445983790dca087432084f30f0e1f0442c82ab253a07d40e181e509ad2d0e204931920ba3b845a193411912019440f8f7f23560eec0e192110576135c0f284b2968741743e487cd08124c643b1878510622d0c2d988590c8200dc7e488b30c2253bc1218090a0bb1f243e6840926321d8c04d885b04fe41743c288310b661904308860d267d417698c8763103e3dfc6f788b30f86492c3204ee183fa102401b8859168632240328ee11bde06bcab98ef106f21b942c3812296871f243e6840926321d8c3c288311a9616cca7786410486184c3088b42a07305fc3594ff9902a17d444d4fcda676125c26e4fb785021f3402d4d3d81ce08e41f583611b6234f40364ebd883219e44634e1b8d72312a6f5cc2d0d72311a428c851109e00da6d4c6830e8936768ab866c9b371bb46244d6ba37254d463d4d63923e340c26d405b8ec6016a68acba5177e304c611902518691a9e63286a718cd344617e835c87f3) (q (ReplayFast.packedGroup 6 0xc1423f8a8902f50cf66ef839a82f731845fa8bc707d640fc20c8361185605ec62286b9124a081470a84db01ae112c7c543058cf210646bf8c4f1ab6318466b8bf517be0d8460d8c63067a45146dd861908b21c542578305118a2f1c81f84d504720e7c06b949f163205a40b2851303ba4e7a257cd89053a35145c48b4d161230ac0bd8517188a1ae42fe92eb0c62293c40584ae8c33362414e8dbb17122d34584839b119e23441ce82330b3e464435b81a901ae25345278f6d21e630aa26acf8d0f5e4b82262c0210a9e36d219ec41922c6186445988af067a04ac330939f0f86086c1118a9b29260edc0de8ca0867b183433c8d7f19a240fc46188c50c3222cca0f816502ce03f46f7872f0cd615443d984d1098a07e426a9515006e3c0419e4def8c321344a494cd7880e04b466b88b31bfe458a66bc4070cf2438c63785511bde07b466b88b11f8d37be790919699af19e4637855121c607b47e38cd706fa0dfc6f7530fa74612743e088d907ba4e3a8cbd3c30cc63e3a84bd1970efd39064288e5884b71f3c202825a860b19fc9fc425b90d2391c182825a8f630fec1b990971c8222d43d8930ea35322c48bbc37727653e363b28767012139a62a79044866f0cdc1484b7785c2458c459840716ee382c81f4e1f917e011c3ed4b778cf2183430c840729412a6e17086d7924a37f232ec7d5278d134e5ff8b9f17fa2ee48128c0485c3185430b86751b0a249408f88c3082e0b8423a87cb0fa2134c2aa865d0e1200dc36b825d00ea163473446d7806e458c45988af27dd197623a89251b0a19d430686150c3219ac5bb81dd112e1d242fa889929ca387a269c60d0c2a186404c87050be604dc33587490e82178426982030dce16d445042e18cea24944618417023e361430c82e1155e1f6c36b865d0e0a4f5232ed06b22c622cc4578037050a08aca0b82d50cba26a498d84c91f191b5e12e90610dad0b8633a892520d6230c20b8d85023e1a7c30c8617115e0b848bb865d0e0a2a6a8bbc619026e19ac9ea87b322ed45ce5d88c2f27ca307a835c09903fa1c2498d42e18fb618541f4860d0c32185c45988af026e0b843358b1b0aaa174ca3e87490e82132410191731c6a1b9c22185b523510b863ed86150c1a18648b188b30bf222bc3748705006e0b847b79177106641ac116869d28ce5214a0586b9276a1e34347856f0e694ed65288a4d139a2b146d888eb17c94c8e9fe84c929ca4ed2170c2e1092a11249918440a7ab02649ea46298c522ecaa05cb9b17664fee03f8b9ea7df41ac8bb53e597c62f2c8128c52a2ef458c9a19176a7ab154409b866a8d3b2e9c6218c25182a2f645f7869d17814f1e3b093e4a7670dcc1bc93c31c754e961b18a28993314fc64c8e56a73b2f043768bcca247448c5cc5393989a4e4c60c46df8dbe340a9c9cbdd178a40945d5538d978217f45de538b9156229c3018c1517822e9c5f78f7718854e0e5f6860317dd4df661f86031895281e35b8a06a62f4c5c6185373979e2edc5f58b9d204a2fa29b5d35717dd3d066258c41182a2f045d38c03184a2fbc7a08c42a6af310460a8bc117b22e9c69e8c24a6a72f642fe8bd49a2b34545eb4b0f97a22ffc6028bb9161e2ff206ac0d501214d3e5f393b317fd04be6038bfd1ca22ffa021c12f00854d069fd8c30a12342445d5533f986e1bb462145cf8b9e3102195c3390656227274cc90f1d314b4698d807303764b4244fc205124e1382267c89f099e226a181c5b510720c0a17ec37b09ae4cfc17e8440a67f0dec1ae832908814cd61a993eea66328145388a3519de0e5e1cb862e9c3b1c2c70e532d8eae293c10887a893a327445d1527f86ee49fa913c40f244d4c861f78ead84d23b3245bc8c3116e230267cc91719f1372e2c5809099f333e46e5830f0dc1237608c83ef1d5a3a82023c04711b9331e2a79382965f00843b08b2e936f1e4c234c52300ed07061bb8379012100462348819136e346400881c1198d1c3607b80908e171c2c38653198eb6436c6da82550a9a5142981c61f2a4d4bf612f806ea5ef041c1da52a1821e241294cc4f31b694a4e8b18f0ca4ff0dd41bc930909ea0242692c75d1a49481e02790b89be306dc545c4db09c20cb41ae48dd8eba206468c88dd038201dc1858a8b240d33463e78df0808f207c46e8cd10b62011a386c70d006d155e2ab8f6b04520e0e1c18090a4eb177c0f580369f274bdc514412585021f347c9936503d24a7c9ce93850ece3964099812526fa013c93f825b058d484620193c6a3cb00843b390b0a3c719ec67d51b787da319c5fd8885924648a2037ca6d0f8242c4a28806e83c3221c442874b03c21d028d9c849109600da8d5d2ff23a146a639a8798a31f458c7585135a26a233283ec74f0ea609ca6f6cbad17ea30e4441c119199d21fe8b1866690270fac6f6450f925a143c64d40159022204c3ff884b1092211443f8883006e077c8d4849d002a41f45f18bf918b6314c0ef847f09c20fa46f68bcb082e31926f6c3611d4e37b465b507d89c210346324cc986ea111a00ac847108a20444258849006e46a424e81df110621fc41987ff08fe005462a8c5d17f61d3c27083e920fa303c1b4918f126633245e6518f981e2fec62e8c5508fe2f9493a8bcd082e463c937507d9096212477040159096212401b88330ffe) (ReplayFast.packedGroup 6 0x39d43ea878d077606dc4928a8a865b31a46068c5b17962ec47a18bf906d232cc990431398c231a461e8c5b189210dc60f4225a80230a20fbcc69181a2fe461e8bcb11ba2ec20ebc4e1065a136a07ccded188902be8ee91cf012101466078c3117662f345f283f101ce483200cc8190956155c40e8cf110221ffca4484ad003203e4028860f23fa542c62f80af03ae00dc1898be118ca2d446338b0d171a302c62c8c3b183a2ebc93788350a7e2ae45598ddb1c9e34ec8ad8e2f0f56367c7fb8d6b042617220ebd489235502be40e855700a2186c307875d1f9241440484051895a204462f80af07d203e425684ab0032041440c8811103a52242ab8cf1032e206c3ff875d18ca2d446338b0d171a302c6168c591876014441a8be126c2075c5e48225045207dc4758ac515923624787923710e217ec2a18ccd0d7e4932114d26306823efa112cc3b0bf612ac633883516a214fc78281f724c6099c77e41d788f6522c90340af81f212b46168c3b0ffe204440c8cf1032e12ac2ab84ad003203e4057803d18be041440e9489103617ec6328c67161a2e346058c5900a220d45f0936103ae07dc4758ac7158a2b246ed8d891e1e2a3473c9237193628bc43885430bd907de5c68b0d0956319c37486f70dea0e8c4ac83d7156634ec6408bf706e60fd411241d784ce09bc5e48bf704a2508a057c4ad102202bc62f41839f0e256207cc81d291233c430a8cab0dfa03e4357858b01ef060c04840af803212b462c84ad185a12b42ab8c0b095612b463387ff103212ac2ab84ad0032319467880af020a2074a44881b106a075c4768ac51b12233c937844b17c20dcc1fa93670d8a0ed401a80f71b9652e20ebc4ad095600643ff88190d0a155c632883519e202bc082881d2912206c3ae8489090e2d445c681f715722acc7278d3b11d61ba41d181d7127619140288be106e60fd49b082258d8a1c341da41f7971a2c345a881971cf248dc93790a517c2479c61d85fb0a8502be6058c6717ee0da424280af18cd03e600c881d29121854a8580f90c2a1bf4357802121a224bc33b904881f31d741be8f368033204425584ad0aae03e411485890fca07dc00c82250c2a414488a9430850b4fec5cd422580320a143c541f784521f942c4822501f20084256881d2912155c2558cf1103620440fb870325fe22cc30a8ffb04f617dc3a1868326ce50c2114c0f9003a204425584ad103a52242ab875d195614a430e87fd043a40a4114878b01321bfc3588f5927b650c23c5c0211ff5187607c885924760062294c2e31ac9089607c881d291233c43ae860f2a16089481c83799b160062112c81d2912183ca8580f900424bfc3f687e500320a14112863b0cde3fea112c75d0f161e44112822a81f32074a44855719e21d741bc860f2a16186c048818301f21acc5738d0525fe1e2c294461b8c1e162c2928b3686f3204425584ad103a52242ab875d06f2024430d83a30b164acc37486fd26c6216c58e861d1d664c14a184b1d963a1e2c72c461d8aae12ac2998c67181630b461d8bf729b6415a1bcc81d29121874a858cf1030612b435987e51022155c3ae8183291218743578703006e12ac30e88b5222a0de4a1844ad903a5224678875d095a007400f861d03061abca8590c70dfa1c0c14187c70a5112b640e94890eba12b4048861b0746162c95990c705061f1c19a8d64895b33c467284ad1bf60a0c08192589bf7092c1bb875d116a1f1c30790fc99cb2074a44855719e2206c3ae927d02fe496414187c7044a22d43558dfb10b24d6453644ad903a52243ae8ce50c1e185414187c71c3e1ac43f284ac9c3f1c0c37f86a51bf7005c6c5d3431ac9339640e948919e21acc357950b25fe1f9437e80371b160a0c8fe8ce524b1362e010828527d5339667881b7103a5224a85881b1022042433d8c578bee24943a5455798ae1c0c37f8cf1030a2074a44803719ca162c40d933b0aad3396672943d0d65339649e93a919b932fe1c18d5c98af33c40c2881b18ae4cec8134c5799e206146b48383103a32fc62b8091107206fc30e8ef298af32fca2385890d6a06d40c68077247a02421c1c3810705188e45388cd0c461dda5afc5b509b613640dd830900ed18d63b18ad30c692c169de93e68e7311cc0ca88de844f22c41f1822702b10cb6196937e82f71a0439c89190e722a240bd886f1bf6387a39cc73916092c9e81f8e14960b05ec5448283188a30ac6308c1b18ae050458286d718712c1663186b917122d34584853f0dda535c6df80ad1485104e3768b0500d50c1608084130cfe40fc9948eef220a07745af8305027e2c9c1bc852719ca362c1db43058c1a0c147694b5fa20a104c33f8eef03ba2d7c9ee813e9bdf0404a2f4ddfa3e22b1a6dac67f118933469108cd094c3180c5304cd18a26462c3fa4c9186c21d3c1f58ed8868f09a44d789d714fe2b14150913b2a06075c1a34b1984d20fac932473988323d3a397c4190331139e348868f0336139c648417b924a05ea38ac10f006105ee9a28bf502f6106484a851d185650746278c1b0d02370c51b8bdf0f9e2f1c81f83eb1c2a035c57d46199aa2433a26ac36104724502257d319219201ba0bdc17b1b9a243c0bd4127824e4e12182c4130cf2490439c8eee82f739c466b8bf517be33445e383eb0cf210646ad8c6320b2))) (q (q (ReplayFast.packedGroup 6 0x4ba13ac465025e19c413a84651f562ee46038be704d204bc338860d08ca301438d810f0cd214cc6e88a7f19223d2c5e8471b88ca301c0978be704d22ff414a8671124637f46e088c3173e3dbc95883e900962e1a232cc0708ca30349a5812f99aa2f9c38d812f0506300c6038401181e2ffc2fe8c0517fa372c60086751ce2356c5e88c0d09a628742324cd5980e0a0c601812f181e1c6c6028bff173e37b41de8c070bfa1d3c6ce8cd49bdb39c46008dcb17f933565e88f6f19191c6e141812f17fe37b4603412f8506300c38d812f1b31242e34f8c00825f2ffc2fe8c05255e1ae4097471b980a0a0c6018bff08ea303435c890b17fa145c2fe8c071ca218ac3ff8a351b7a280466a88470dd223ec34795570ade51cc38d4ded9806301420c8c0f17fa372c60086791ab6303423289231185372e3768cb51b3b1ae46ccc4751819362e36a8c028f4722a43d183d0997708cc65d80ee9ad708141ff84de954b03ec45a45cd8f8e2a9475c431b8b9a0c6c4ac4805900a08dc893471b8e321c6c9834d07a55e2332331c6e90cc64154475421985a60862056cd45015a3a7a672c36701c20e7a65dc8a7115626ca287d14d0ef21ddc119850e992b19bc68386fd0d8e413ca2b4c6da62218ea59bd26f206e54da392c67d0c7a497407a47238bee174c3828f0887b31b6498887230e4a0f6258ec67721c52b9e2ad862a95a3042445a4a678e9e3262520d4b30c59139e01484e682870fbc0a145ed8c8a17b2235c4ab08d527f6255951093f3458c6ce48fd8212431a31ac8570c691976010865c91af0da48ec485f8c2a3ee23c6c37d1c1508ae1bb822a8e2b185c79440358c1e00d20c9c19322c5184e1bd8ad087f30dcc1fc437f90ae3b02084c61106fd03ee1be8108812303ec0484181830202420c3c187012104ce099809081e303c404840f581ea0242079c0f3012106360c68090818f031c04840d381a60242064c0c901210dfe3098090818b0314048410986fe0242067c0cf012102c60588090803f007c084410b803e042a0c8c01f032104ee00f813a803b00740c84137803a04da09cc01d027104fe00e813e89072f0435c8bbc8747241c80f4285922a348470e40f9803233c440d881910221ffc3ae83a3050a23f42368a6b01f2316c6248c2f187a31a465986ed23022b1c6ed8c9481f31f5451b80f9124a46c207cc47b124a03e223dcc311852235c61140f989061f5407c847b18662e9482e80e717ad11ee23f8fa1082e080c26d844b2676233c55c89cd1bb64d3c2f684850dda2fba07cc48301f21c5423d44839f4231746258c3f0d72120a38ac715174a2e845d58413174d1c56073905d188630cc5f78c15106a38241b083ed197614fc2f38c6d13b511ee23d8be489072f945fd8c211766120c29f8a4088db0a143ea8d848683105c7ed41b997b201fc60141af837206bc8134285850a085c100c285103229ac1d1881d19e2206c40882010682519a100c32d050a206400c83a3103620443ff820117be2f648aa8bd50d724baca928abb08fe3c3c439833f080224946414201850a29ac1d1881d19e2206c4088201290a0d06200892504064cec5454201902240fc196828500320e8c67887ff0eba11b43c586b925d62ae455d8ab31bb6393c7878d3b040201fc2478835068246045dc8bbf16ee3cca247c17b17590d0641a834084032eac203868104023b8c0b38715186d0d061de91f310e60d0424785291755123e326807f2a4a23ac0ec848f13fa022401f95128f172e9c294c681023d11b63ff881119e20064142832d0746206c3ae80e720ba31145e08c43182a11b41f886450bf63c1430e86e91e664c0c3c58493252e51d2236cbc118660fc45bb8f330c390cb61428819003229ac1d187ff18d22f94625821718621ae408f88cd15723d7474f80e70d022eca0a5cbc10296310a142c28514d6206400c83a3103a33c440d88110ffe217c196846d18ba2f946258bcd17f630c435c836107d623348b88cb688db0cb442f8203124a11ec03f846d188630a460392eb26762ae45458f5d083236645d5447b97b24554a618bd488db0cb442f846d106a05ec5e38bf51856311407c82e119460d84975867523f511b642f892511da54945638ac50d6e3b0c6c487ed0a5219d434080f9194611b44fc432d98d22f8c62d8bf9179632cc3c6428588f6299c47e847f14d60e8c00c8cf1103220443ff89251b0a080c5739317065a0a140284ae7903a206c408875d26763ec426e90db06ba40f4194946b0ff911ee53388fd08fe29ac1d18019103a33c440d881910221ffc23d933b04061a641ae8329124a2a2c8a788bd0fd911ee23f892515ce080c5458699117a0d7404d85f725a21d2c37486b7065a11ec0284ae7924a53940dc8ae709be22f4991874b0baa1d12573c35d0136025c2fb874b1dea19d438e4a67a07e11fc67881ff0832249426d81bd1c290a167b7913f050a51845e88be71806243635c85a091fb204440d8cf110bf249436e867b0fdb080c86147e5a30214fc77e478d86c20fac756478b84aa13dc86d416581ae043c0b2461d97b2483460145eda19a53fc3288e5702322e82258cd210962299a115c24b0455172648688fd11f6217c38545579f924134048452997962ef49758bc081f303e4631447b9bee132a1d1c81b26c2103440e8cf11022) (ReplayFast.packedGroup 6 0x2a8e49190a09473126c24e803694270dcc59d4a07924e4d8426d84d90406246e1ac8076920324040f1801c9203032c0f1819090c719bc2a8866490072534401823b0efd217e6f0883f10c51dce94f83de8c9f39540f945c98f920412269c67718dd12c641f8d36871b1f34971429b8cfa190a0e6c74f14e636245278dab071a233a0e5c205124e2a8a047c7731ebd006e0e68be7003600d633a811e80372ee45ff8bfd039a50840478be7006a006c49293450396301428b84a31e7e0d7c1168763041222d414d83fb0f6d072e49281cb155e30320e5cbb917fe2ff40e6942117ce12c46048035003631e48578c04811f006c503801b09a630143e381cb1806023c2e441cb89a6301400d87c70e9a07340e58be6811f006c2698c050f8e2ee45ff81cd17ce023c5cf88a70e9a00d45768b6d0dda24046068ccd11d620cc85685330c9e36fc52180e71b12293499741cb90be006405781cb0f291c6e2008a3889a72ee45ff8bfd0a2e006c0e68be70e9a1db410488a7096200d414d862b1eba2ae46838cf918190a6e0e68be717722f4429484d284131f3c7d6808f06fa0dcc027825a839b07341048bb917fe006c5fe87c7180a145c2588c09006a229c2fe80690e3508265dc8bff003607345fe87c7180a12c4604803518f236620e6ce7517722ffc51b8b9f1b0a3004a4083bd284200d400d879d16da2cc45e88f6f01ce0fb472f8a35147e322c6de898713a639b44358d73029a0734847820912ba0a6c6a644b1923612c400d87cb0832284a258c6751802248400d94bf0f962ee42588bfe9b3b19ec7a640af8ec602ba5dcd34b00362ee4653c7c728292ee65348a89173e006c6538c090f96248c7d588c10312355c5fe8bb925620fa45f38f6f009652046c5cb8719f7097c02d4ca78036329c66ac4170cf62baa653cc0514d22ee495882171ede2a245cf8a6917a20fc46068801006a2bb45b68b31119a0cf455c845708b232944e6877f0ef20e7c06c897f129a14545fe4c07a622190a587c3fb06e60a1c1ef8cfd128707a409c4035806a2ffc10b892512852bbe8298090928700d45ff867b1b86250a534c67b1b85250e00d803517fe19ec45f87cf1772230c1f48d1f180a3d3460486b717a23dbc95889431a0a47d406b8505073e273c65e90cf100236624a1c01b1286281e97c8c0e928700d45ff867b0036347c5e888bf0f9e4ac47b78be71b32300400d803517fe19ec45f87cf1772230c1f48d1f180a2ff47a68c0915da2db459892af24e6115c0d58a89173e52040258b8704c209944a1859b0b2e36dc8674943993625348cf89430062017c5258c7b13be447a48dcf4d0035242e33f8b7a8e37362c60640819232281a01acd9917fa249400d8081081a147460285171d162ee49868b9f009652fc3108e71284230046bc8c0915da2db459886b9255e300c2558c0f00be00d43d88be702320fbc877865d1e5a25ec8a6911f225500d66028bb9173e188401a87b716862f9c116824702320fbc84b84910896035c8204717838222d232ec11301b61246317929502990206310801b17a212443e387cf0102508426985a38d021cba040c01b09221f1c3e587cf17a21adc33a8a9b124a020460686b918061bf4534874125a217dc2d1925e810318840408ecf180617f42694491892217266c28c008997080c956449189221a0449284b19a1e2f445cf80e70bf619143108be71ede04645e883ed17fa006c6c78bb9161e012c3ad92fd22bd12462fd8bd10c42006c51b8925118e347c20b84d2841b1bd46d6412f9cbe329c816401b97fa006c5ff8283180617f40978c07041a302423a87d10a3e30345f386b91b0a28dc60094810a7e194c5218d450e2e3a5a1e9c22d1a490836492849119d22f9c6038bfd041a300429f801b17fe0a0c60185fd025e2e7c0278e6b07a6290c3ea865d082e47a46dd8eaf17a208b48474491980e2ff41068c010a7e006c5ff828318061244a6b8a8d15de303a248c925180e0834600801b0506300c6ed8ac7096240b460743d397fa2e7c5dc804b180214fc5b68b3104d20fbca4092811cd60f4c4be8a47235a12448e0420d980e2ff400d8bff025e24947388675201e37f45e88a9b1a4e2ee45cf83f101ce2f9c7b7804b04d235dc8af822d021e4fd43348667040208343cc401b842e006a258c4b10b9111963e88cfa813b04cc211401b8996301c38d8bb908ca30245f38269025e10345448bfd0cf6027467b8e71181e4a34600883518064e2c29f86ed0035132e603871b17722f9c2328c0917a2242c6078a89173e20d41f58f6f04d204bc5768b6d166219ec4928bfd29d6012c6008d57153e41ac9468525084604dc601810f016239b45c389d713b63b0c1178fbb1b263314563892d1d9a0a9c3d584cb0632246a485cf2717fa1c6c5dc8be717a2301c5cf94eb121511962328bd1250e04ba232c12f0fa2301c38d8bb917ce248c6ab8c0108ca19fc79e471b882e24947d4812e84eb1d7c048412f8e3609d481d812e8e3709d40978c07177219ec66a82171b862f9c5e8869f0e3533560978f2704e91bae29f8603142e290c32986eb022e1652648c505153d1c6e6008465973e53ac5fe427588ca04bc33d8b071772301c602812f0cf61c6c5f382751802303c3a78bfd0a7e39cc5428a2b0fd2300c30790c115b21b1ca78471b842e)) (q (ReplayFast.packedGroup 6 0x10cc68784010f8e3174141853f18961ae42608be506e64a3c55e815925ea043ca63865312be361c52144c18d7210041f890bb1cbe006c51a8acd1b7a2a0a219cfc1184233a45d9805118aa1d745e681cd18ba1f1c73a806f16ae4364198946b1ac9073661f8bfb023214fc1348e6b195e292c45489df0fb1004648b882f002101467718c21179a20043b68b95162a2d640e6801b086630c439684c1187e3f0478986c10d721afc62582830ec6168c5d98051009603245fd836907de25ec32e87510ea624a46d3894d08a6425a064c3fb06e62c3c06444c18dae39c402844338cf6073400d8bcd1b86047c5448be519462d4a0e6c867184220043b6843309f21d8c27b8c3f0a5a130442d81cc898323243b68ad909820dd47798557209a01cc03882e710623b62260c67b17ca249408f8a8911862fec2608ab9119e233422586b70c8618ec8e49027021113e620f88c910ce1f6c3e0867b09f21c6c56544f98cf633da0e6c43310ce308440088c90eda20cc27c8c5d10ca178c2f087c115b24d549be8c3f1bae29fc53981cd1b56395c5f247c1986229646d644f99842216401b84f7187e13e4296cc3114b2386c78944f98866219c400867b09f2370c5f244f98cf6249408f8a89092e07f44618bfb263613040f38ab9127a233408493cc89ef1db44338c2105b230c452c93410f5e312a219cc2111921db49108433186229649a08dad09f23f7c2968c4b29d21fd427b86b910b23c3478980371a3a30fc09594b6886714144338c21100223243b6867b05b230fc7818f21086631743ed92a90a7e29c4679871b1dbd10ce17381091a220b643b18cd11e6622d442c828b087210cca2880370f823c9e0fe86989e431db416c8c3f1e0648842828c2120d220cc95b8c5d0ec621643fd80370b6620c418489251e0f07f47e64f038a0a1db461082e520d220cc42d92b718b93bce1ba855720ea3bcc77bc1e500393bce1ba855705ce32848134ee388ea31a2183c419040a137c26d93fd060e01dc0de8b269db31fdc3fd85dd0b1933e667c88789d9f0d845024ec1924a403a757c117022631f2756c5050a663a2e85b91ec9b6b101c6da4e7b81220ed23eccc3f0fb22fea602c60d0ce23db4602863e9ce7039c49545738ae600c24baca731a8a25d43bd416181ea058272dc60307da0d849364e57845a40aa6b9c5171e2617ec35f86c11cae2ae46528d73100a253272bc5fb07ae48dc4ac8d73214a1bdca3c4e559966316a71ec6750c2e4b1c33487092aa913163e384c49c5f11447bd4e1f8f8e429a705c0d71c15387651c9445006d14be3b18f37038245dc2c5854f0a5e5162705c44b12bd382642287f69bf704b460490e51ee21c1401b4df79b123c0a6f6c6710f8e2a7a283c80f04a6141c31f83b50a4a0702407c3b7101e0eea6e9c0ed001644326e5c5750d1d34de6e98a5892bf0dcc4af480f9162203c0e042758ec209d259dc8b10382239629287988f5f1ae463c46db9afe282216cc9250c1a1b5c33a82d9258e19a438480350a564c5459d42d987b200d416c43d98c1a19d492d42d98cea230c6ab8a690c1a1b5c53582d90a0a13cc8c2924b2956462c9f987cf0f5e1324472949f0036519c69b8bcd18d231545fd8be51e0e318a16cc0d70cea230c1f48d5714d2183436b8a6b153e2b6431d902f0f9e15443d9854f0db24c4436d928b0b1a531c8358ce3006e0f6400d82d90ff21ffca33920d01822f926dbc7af1b6d14ae3068675258e19a438493152aaa14ac31f4db78a9e1c5a6d6cc6918aa31743968c4b0e9e358635c80688067245c0194d3780fe030269ac763293d32560de8444964701dc98887410b5618ea479c33b11e51ede0fe8036819322d459187b701924e0490b40478e9e145c6b093a4802300440234c7199462e6c1f78bce96af432c037461d83fa136c26f846f06b9027e35c809e897f2e9c0738c2481832f6c5ef8bb510022d945948ae5083e12fc91588cf16ae11546d68be1006a3dbc9cc8485124a37f44618b9b17a60b841f4914514e635140608d3517a9030653986b7083e47d47b68c710a0a488406b88a70ea61d443bf8c950c3a1aec84c8da70222030269ace5b07ae34dc69a44bf897e36b633a8be0897f12fc5f04d99a07e3b1225fcd89083e047c7b78bcf090a24944618a9b07d245120c1d0590036239ca338241100201fc5728b2916ca2f5c25f922b119e2d5c08f821708aa1a045ea8b9b17a617ec35f851707ae017c8528d73158e498c0c14d73994a3d743bb862f1a6f036c4bf44bf80364164120807f17ae2ed455c8ab3194a376c69d926316ca2ca4572811f042e1a045ea8b9b17a617ec78986bf100a14ec73d84be9a0f1d8c1bd8f331102042490982e72062503c01b94051f1d33e677b918098e329cc6c48777119a141483d40ad8d7202b2604c709253530162d8927898071ea419287a4980319c420383fb153d2ffe3388f4a8e331c6471e4bfd8d7a3fc25f3d311169d2f4638588f8911707f4493888b0bea3f32009c7cd00260d6c5cf87651f012ee62ef85d90d590f76743813307ba1d943e149f99d0e39a409989f8973f1f341408e5893f3396414489f896771b647b64aed86b24c42430c92710a221845764b3188022b32576c851006e0d4c44e412795da19a4332812b024e2362576c8af18e2458a1d3c6f7074d) (ReplayFast.packedGroup 6 0x120c492836308a223043e587cf091e394c5e34869924a0c1c1418dbb090614741c388690f961f3c1204869924a14742288363146e2ea471793711ca6013c5f8822d10d22f0a241c45106c60fa420b8419080233d41ce8627045a039c5848ba8860f120c6dd845111ce168c18383e9082e100467a822d0c4e37dc584c7c70eb6389c66f80212531189e2288363073a33d41c38b2b21da3932183cd890906239c49284510a3a37dca6990a11b121144615830716122d3435c862711a937de6c4901f184d239e4928dbb1b12239c20c8a370a3a1f2c62094d31889239e612845106c62e9c25f8e53073a2f041f49482890730046dd845106c6120c4738c251882310c4928df7174e38bc7298bef23622f026fbc92515fa30949a28a371bfa2fbc3e88fa11e163112473c4831b760e1c20f8e9b184e239c3e8851f17d628dc5d183ed1bed239e4738ec129093a6e6c48451203d120e6c48451090630a480f8c428c4f202c4068c0113da36ec2288363210603bc3a887712132469c8b592dc890711441b180070e9e293c7d08307184a3114241938d0cea2c1a241cdbb14e608e431383a0860f36242fe8c2b1dca248c2fe8fa113da36ec22888c906c60e1c20f868b0cea10a4583847f1c9a120c1838f4907e22e8a72bc8c50c7a0fa47e84e0b8ec638226fbc3d319e930066008b75171a36ec7058df71cae33d2350cb070fae105c1ad867f0d41395e1168fab16c208e46928b809c172e346008b75042e2da45c48c0116ea2e346dd8d8924de1ffc4008b810eba382c67a822d0f2a1f5403f8e1b94d62e52705c3eb07da2d848458b5c9bef248c10b8b69212a0fb45ae4dc7937a469a5e8ce1717a136d63e6922e9b0f1d7475c4cd38ffe49ba600cd891dca18846dd86b916fa03ac5c682831802035c0738b5d0d02334c5c0846526f201fa669cdbb055a2d8459583e9164d3006310828300fa01ec03c805700a601542288363073a0e841f48c0116ba1a046bf935f04720ab45b04c018c420a0c1f88e2f16c227f65b48ec104131d8c10440278ee2009a442c1f3029d166e2ce859b11a9165e025910b0b7a16642cb88d48e67247c37146d586a6249c102889f09be20e49d846d180ea01c437342498d8e12ac3688bfb00a209241418a590f9e303c9f8873317661b546348c310cea39d43968c3f0e3e2f92399c4ab00a21a049f846d18956014444284ab00a21b443e786c705051b4625580510e664cac36786d1049a0dcc836473389560144202828327e21ccca4146d1849212ac0288c63080a315435b860f0da24cac6da91cf18d2013c12d835518ba0b2c3a7822d1ea509266e38249095604146c3805084931d746fb8cd30956522400c8eb90492094c18589fd180137de2558dc718ce12ac028828326561b4c9c44df5924a363a6e7c881006d371e2558dc700a2319a6e3c75b19a752241278cd2821b043408594cd01f60f826c3c7d50209347e3e281049a3b1f340824cf7916633fc8b1444f889e469a669c0191d71328ea2294fb07c1069e0d181a702a130060289430979b00843b58ed8962b0c2c0de80769597173c5d48bf1225e30d2541d4190b9e4cfc37680071891257e4669135156628043488801119a2acc69d8ab91eba23ac47783271076074463d8a2312be1644288857492bf01a431880b52299253e1f788d691b7123c6158c4517ea243461c48659ede44fa417cdf525d51f665a188b48f83124c46d471b870622d2375ce950185178618b880b101a253a2abc525197d141e080850682ab0554211452d9a8e442a27cc01b09ef11447c541cda03e382c74f411f81ae257a04ec6711e9a2ffc54f4051979a30840088c63124201446ce867b18ba02746e2830517662ffc0e6409d98422f340088c6300a2367462e8921023e30fc27b8bb3268a027227bcc631b3a317410b81cc898314fc4e78dbb198a300c375432d9d3634c208fcbcd17ca0044631805123c61f4462a82391b3a317433d89211842230c1f4811f17662a7c02585051b9e09a410b8bfa823f01440088c6312424252028c01118c624840288dc7023e2f9414193410022318c62e805112422f342328c550e5a347411c874f1a6229c49a28ecf17f5047e738801118c624840288dc5186211d4634828318961ae49a08c21179a317461f81cd0a7e2ecc84d87d10e5a3afc76f405198620044631847518d224846108bcd0cea1a0461f8fc11766014462e8283039a312c35c811f17ca3a341fd87d125123154396822d0e9e3cfa08fc47518d214fc2604051979a30843408bb3009619d47e08c3f1862004463187cb297e2f9466980e707e21d6c03790d90a0a124408c818917f50046492832d0cf6047c0288c55065a19ec68f8c5d002230fc5e6809d97f6027461041cd97f630fc0e688a7086722ac7bb409d8cf642546e18bb329d62f92008c05118aa0cb433d8d1f18ba219c0088c69179a1b5c30688c307d202745fd82691ce241ac5f28a9f06c214942118cbf021e4c5400d83d11a0a11446fb89d6813b19ec461860d1a3e300429291cf01390cb62198675023e014462a84330cea347c1418c4b11860fa41968c5d184230c46748bb3179a012c0088c690eba2fec1348e7117ca2a6c1b080e7217635dc8af801b045a043c65f90770f3110ce7e08c3f184230c46748bb3179a014462a801118d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2e40158249180227b4539845106c62d445d782ef188e06a45e487d30f9a314460e8c59047608cc7dd874f149e39dc87590991b8d06a612480b905de311c6008dbb1b1211441b1823907e231447f586f90f8a06a460e8c590b361aec02588d50b32164c117853d0de220fc4b48a150acd08be12480b905de36ec1b18451047231446c48c4718020fc47f586f9035208d40158b51045e1f1462c8fbb126226f44f691a702e624a4516892d183a012c2cd80272372437c4ce9537062a0a9c4da8d1b0b2d0bbe68f8d1d0fde31420d4cb51005608e45898c510f8a3eec62c4105924e17cc0d48249013202e4015802718023624228926f11a21ffc2cf82f9020a311c35e81a1236608e4450835b179104163ff901b020906a62f989271b1249bc3ff88491135051610280ed113d03be1ad8a3909be07f401b804f263903b62f98a7d11462a048cd40b99b760d8c22883a10052009c6008d8924de23442cf81a901de1db40d08dbb06c611441d08d8911a206a49378f4910ba09244f682ef237610b40e880b501721ae49b88179131a27946338485028902e66dd836308a20e844f68d8924de0bbc21680b5237623440d48f4910ba09246338c2d090a02e4076896f13c6051604383f281730c846c4926f0ffe03bc124875d06c627b48dd885d18ce12145fb84871b7611441d082ef085a02d40b581d10172035c7a483e9180205041f8804f179219643e98fb7063e09143c9931d18b2149452787570eaa03ec4ce80d50b72010c01b40b981de36ec1b184510742362446881a924de3d240138249180227b420f85f90c4a02e40a282eb05de46ec21681d10d1605e44c6897101da0fb46168c4717ee1d7430d8aa4828b1db40d4859f00520682077cdbb06c611441d08d8911a206a435b926f0b3e0c8406b80291e9221741248c0113da03bc31280b9090603b41f6814507e22d446338c51185a2fdc5e4829d1f6e31642e48429214a20fc8cf86851a0a350a4d1d1b30fed1726345919e8907362422888d124de167c42e8c0113da0d8c4b68973131224e414e82ef2376315421684890d1605e2077cdbb06c611441d08d8911a206a4937859f005209246008a4f01de03645a88c5112fe554a077c3631b7611441d0824918a2362422888d1035249bc2cf8029180227b41b1829d01de24e44aa898f12e626fc6e991a70d72120a190c0270492317a18fc8af1166042412283212821009e42e8249180227b46dd8d8908a20d8c93788d12242167c4dc86210b921a1435e80271e920e8401480d7193624e44aa8973137e374c0a28b5118ce31f460e8c3b0c06017c8dc8cce804f17244f68d8908a2092442e886722422344937859f18021af40158955137e0c7c34589a306c60e1c20f8a4f004e0a54a1845c9883e0e1c6c4824910ba219c93787ff1002114446889b90c42167c8908c011b760d8c5868c4718a250c43ae85c925b126e66c48c0104922c3442e8867185a0f5c4dc89890156319c643845111a249bc4f68dbb06c600246fb83a10c4a03842418a4f1bd610a26fbc02b1b1249bc400845111a2167c8908c0113da0d8c49c8955060e263c4d189bf149e08fc18f80bf0416541a241cd8901561144468926f13da0d8c31280e1149e05e40e884829bd7121c24491472679120ea9b94270906451a643cd8908a2092492288d0863b362422888d10d7a49bc2cf8c0113da0d8c18e8c869a534664a9b431f88a20d8c21491e1063e4662643c307149d31f635b8d051bd52f4648a885717a1217663e891517a2431442e4c7d922a385a5dccc270d7231025c9c74f186926765a88b0d18f90cbe44d889d0f7a1eec2f9832f17260a2a488c249188d211e488884717a11a863e9922e8cb31f4c1ad83fd05950c7634590eb04164782124ca6b04910c1e17c939b004d0926124831d060e362462a805124de200463187d723c5092612483071b1211445358c4b203e30c2124c31d060e362425580511a521f3c35093f10cb2016c124827b168519664ce8c54849312ac0288c870f9e0924422834317724eb48e8911b0b161962350c3070956014469487cf049236ec22883630c1e1a8472b4d29863a0c1c2558249083e0a0c30786a1279e18ea350c31d060e31546dd8d890d422676a698c628d4319fc5d98051236e33d411686a0863b0c7425583071d82014218ec31d060e36242288a6b1896407c33d8c3086430b341118f19084d0c76183834114d60142183c925060e0c7433d88c3082e01fa18ec3071b3a248433d8c0113da36ec2288363070e085c5839095161233d41ce822d01ae43044ce8b2b07b231041908b45206a3e44242831d2a6d0f6633d846486433eec6928c4c863b36ec10b867b160e248484a8b09073a02d40cd822f01ae08b46948d89162624c42c786bb137a23543ff9199063a0c841e68ec3158e23c43468a4f0e9a42fc33d90c11242085c84a85cf07b214aa4cecdbb08a20d8c584839d19ea34a460089ed1b122edc5cc8b25178a2f047c8848501b23eeca9b82ed0416426449486bb133a2354405823e96130e1c6388bb707da2e62473c51f17dd21a68cc8483810605e2183c30705060e1c492848310d2309c6c787c70eb6343c6c284ae90d3120c18382831b7636241c3876d29a630ac3e58a37143a189e5d1862707e22ef2241c3070506362443494d31b76) (ReplayFast.packedGroup 6 0x53c23a8b910896016c12f8259135e36243b18b8d1a6e2df4467901f0ffe341c5ba4249908a2d9423a8b91029e1d8c03e807b00f2015c0298055060a4d7c1868249062a33ec12c4315935e30045b6846119410c3602a805700f201ec03e8053029e0c149af847517220d0c02d8cd909f6097c1c1825916da02fc4d7424980aa015c03c807b00fa014c0a7830526be21145b2847517221d8c124825f04b226bc6008b6d088e33643fb9003030a0aea12cc239014a02841514249829e016a0abcb650ec60a5403e807b00f2015c0298055159e055c9af825904ba418410f821b061a09247048b88849311d45c8814f0ec602940538801171a1ef4536883310b621d400b8a9504923b445b643059022382a0abc295159e2d940a78157060a330c5c4430596ca0a54567815708ea2e440a78763014a029c5c690db1c3e436410f87ff0f7a29b4419885b002e21dc54a8d890492233c5b6844b1da1055e3c88e0b0ec60a5418284ab05da325c3fd81570c1e51aa0abc71b02ad0c163b187f70ff621648b0415780fe2db20a7c47517222e3402a805700f201ec03e8053062a4d7c0a783e9014a029c3e58b89100221ec54b8a1903322dc433d84f0829f2e345b887cb1712015402b807900f601f4029831526be0a540a788ff136a26c468d8a970eb2145c5ba83a926962e420a7cb8d16e21f2c5c4805500ae01e403d807d00a60c549af80a50142029c0a7825f054e26d44d88d1b152e1d6428b8b75269610945c8414f971a2dc43e58b890ec60284053814f136a26c468d8a970ad614cc18f414f971a2dc43e58b8900aa015c03c807b00fa014c18a935f052a44e4116814f16d20c1418c822d02ae0ee218cc7cb17120c6450c8a9707522e44216c9170dc10ea605280a708490c661ba8b6d16e21d8c05080a70eb215ac3ba85330f86485402888331f090c165b887cb17120c1445983a906321d64282851716ea0c8633d863e8633112c50b8d8908e63e945c84305845a1f2c5c4905b02af2dc4116814f0ec6029405080a3014e035c0ab87590ad6145c3ba853316ea1f0c182883316ba21d469c815082af035c05080a3142e287c6a2898702a22d740808b750a2e0c820a7c0a10146029c1b98e7d16c60fec67e81e9076e043c18c85330ad6287c4c3814f16ba055c7be8d2688531d8c2a787c30cca4eac3344321971e18ba18fd05523e50c76174857d0ff10c663b193a0862b1f1c5c641d991da23ac0ec82f9062a31ec5be918116f10c565a0918116790be637a86f118650bbe18c834485db014463342c78c821414a0942ad8eba4f1211fc373246908d60e081f4845f07f439b91b3285d082e205889e82f310244f5410586aa01da028c925020a01447d4841700a10416028841700a204143e7917f02f2318c0d4c9211eea28720bcc179045e082c0d48be4845f01449a08fc10cea4fc2105c051056a04120d4c179186231a462a880103522ecc0278051020a08245fd87cf0e5a0fb4073862f146a28ec6458cbd124a1dfc45f822d0cea0b1c61f825f1af906a602882ad020b31540bc8c5d05061d3c9a081a9187e19d40828c630416230c0bc8c3118420144208841b17ca2ecc7398475100231a20d4c17905064d046258c5518ba1d3c610872d1862014429f822f08ea248445c87d71eea31a45d9804f17ca1ae40d48d971e7e28d41168cf31c520b1a117cc5d184205e461882832682312c62a8c63041608bc63480331a963cd46078be51766039c023422f8d72200495a420b82f20a0c61889171b5905e64928179041619ec6108051118622fc20887d50f9e2f9462a82d918ba1d3c61f937d0a7e06a2105c67b020906a6028841b080a2ecc4158bfa82f305e462a84ad00a21b1c6c38245049e23f20bccad90c1e1b1c33d876d2442542ca8691d11956005c61f8f030ffe484c2354105960e0142077cde3104e543a05fc24910ba009c63340b98cfa19dc79d4027804e03bc05c802b180227b46c4845124de234417c859f020a05e4a9b820b23de3624937845111a2167c05c82f9005630044a8824916a20d8c183831d017e293a0bcc0b900563624937845111a2167c17c8c0101de041449c89e712e609240a08dbb06c61214043830707e60e74527862520dd0416124802718be27b46dd845111920d8c1c3841f032e067c7f3842907d2249c102847f0e7d02fe05c8d8924de0be422888d10b3e30040158955137e24e44c789ed06c6469c05f81790106074469440ef804e092462f80b9004e0924600845106c606a40778baf1b1208b411c8c511b76394c1f886f91fd604147e288d50d76311c4088d86820b08e4628823516a200ac1168d89162604148cf81a111a904167dd910718b103be1248baf035204145e480ef17ee0fb411740ef924e0ff4077422f84922ebc6dd845106c60e7407386f91fd62d440d48105017200ac60089ed1b122fdc7c884852a6e082c176822f11aa0bbc4a8919f134224c4345823f0ea2293a177cd8908a20d8c6008249017204140d48dbb175e3fac37c839d01ce30b44f68bf71f221214a9b820b05da08bc46a86b701ae163c35d8c4705de26344de886885df183c5a8802b134224c411f84e30eda460a117cbc906b62d44493822d0ffe48bc02782c5253a0714117880b1f863142117c02b12722544183898f1262293c30481788353)) (q (ReplayFast.packedGroup 6 0x4459e8e7116a113c654389df150a26145a8848309e22ce42b38b2d154e0fa41f58fa91649159e5a8848300222cf401c803b1fba46c45908b2501ce54c2278c9df16a2120c0088b3d1b020fa42008aa6895b212483a448788061e32241c92516a1056e128840906b61f4c36282cb058611ac9fb8e3f2032013c0ad896288d710243e9825106b60b2c362847119c21d7c9f480f3009d054629280fa82930674007401182a22d0430180110f3a00f401c803b007e2d440a48657148e381c6628dd10f521eac5a2874d106603e43c9850514d62d6441a8b4d1242226c2f3856716690f6e6ef902c82a32d442558b5900221e7401e8039007e0a0c56c850502a22d3441a87ab150a346c2b48b3482a3478c14140118f3a00f401f8b5100222d143a78dd114fe2a145398a2b014e2ce40a883db168105465a8803f007a00445a28dd1150a28ac01d86030cae052637680eb94d60142008cb510fa22d343ea803d007600fc5358011106a1eac5428a2b014e2ce49468b410c061bb432b40a78c8a43fa052c0a50f3a1f6a052cb450e9e1f5c59a8b2524ce0fc411c8cef12464622051c691084223ba050c3fb116622bc06480c302b101f617382df030e05f42c0807680f74c0459f40799b3630f202bc2c9059609ec99340558d7e4212029cb71090e2df45c6846b05062b64282925901ae19ec075848316f201e403d805500fa014c02b90e7014a2d8405080a3014e14fc2b28a17143e29cc4c3814902a204641f48b691dfe23149af874f1d8d121e075814108ea2e4403c807b00aa01f4029805708d6439c2418b79171a02945b08a6b172a1bb4243867b16ea2dc402786b90a7e10dc65a8dbf17122e040738921236247a45b24487971a02945b084f1090d03ae2358b8d014a2d845ae80eb05062df42568b951172164a256ca6b171903ae5c68e1b01d62e3433f80a516c212b4243cb07171103ae5c6867f014a2d8420d8475172201e403d805500fa014c02b846b21ce03ac2cb88c714b61f542434597924a2e322c9cb89095b120c5bc807900f6015403e805300ae11ac25690e689e3120c5bc807900f6015403e805300ae11ac8738b8d14d62e54256c43716e1120e5c68e1b171a01e403d805500fa014c02b846b21ce02945b08483172219d47608b07090f4d7c0038b88890702945b08b8d082e19d46ad446b971a02945b0846b056a2d92235c0a516c22e344fe80a516c22e343e79415090e2de42418b9108d602945b08b8d0f9e2dd42788b7d14b22db4228848515c212b2278c48716f2120c5c8846b014a2d845c687cf0d721684256ca3716b9121e5c680a516c21f3c6c24483814a2d845c687cf22fe02945b08417171911ae5ca8b8d014a36445b044698be600da212c0bf22890fe636c850c875322bc383431f830201da18cc0ff1d9508561118214861b013c72342a3909e1b9212cc7d312b5088e93d824302110856080927b049a4dea052c0a51719053e1bd9336814b029423a8b90814b088c5bc82151712053c5b8807900f6015403e805300ae439c29f80a50142029c5358b95106a47cc67c8a9716fa28641418ad90a0a159a111c2231ce22d92111c215171201e403d805500fa014c02b814f21ce02940538223152e21e441a8e1a844701e403d805500fa014c02b814f21ce28645b88d2d0dae053c1118a1913022dc41c380a316ba09245ba875919225572124c0e71c41088e50c8981029e0284051955d0cf219c45ae8b7507e2480210ac923029e028c10a8b6516e2088c3ac955d0a0a37f404e8b5d16ea0a0c0738b7d1c424a5474f422380f201ec02a807d00a6015c10a8b65142e287c05f894516da088c5b484010a3e124c74e935f04be0962111c07900f6015403e805300ae053c87380a501420fac9a84215a50e01e403d805500fa014c02b814f21ce4d7c3a7821516d209a45b88e710445085649188c900f201ec02a807d00a6015c0a790e71a1e147c9af8b710e9e0924249849f172a39c45bc8d2d044614fc50a825f1b7a33f47f0810f16fa19543748214849301e403d805500fa014c02b814f21ce147c9af874f16e20dcc206829516c6365412f822307f22ffc375422396f234b429f8df31429055e2a78e3c829f053c0ab8e751719055e23a8b91014a01f403d807900ae014c053805504922e240ab935f100221ec23a8b9116ca015402b807900f601f4029815726be08e40a78763014a028454b8a951362300485182a316da0fa41f5825f16d229b451c8e9c82af055c0a7876304462e3418c8795061a0c0467887bd08c240a2111c223171a0c661248b8902ae11d45c8814f0ec6029405383190f2a20cc3ff801916fa21dc54a8d8925d650545ba431982ae053c3b1879500320aec3fe4223829e1d8c18682230f790c360ab814f0ec64042111c763029e0cd40ab829504460a2c18682df276e0c6442c87e7253a1e6c0c3817d08d10c663b187bb063233c40c0817d0a9a00da18cc79b0fea13cc2d2818d26010c36111908705d109260ab8249220e2e02124c30d04922d940a78763052a016c19a8223051611d45c8814f00b6097c12c89af18022db41bd876309264edc5c68d370802248c5668315a0162402186c24902ae2d940a7876300fa01ec03c805700a60154883935f061a0cd47f9430d8602053c3b1829500b60cd481482230516) (ReplayFast.packedGroup 6 0x2a9e2998df895231d8c7994a8f82121c5a111c8b304452a2e51186f8950f0424306828707512a162dd8108853f199c942829e95071d743fa45bb84f647922b5c5c30b7615aa540d49b2845016660f8c3d28e2367c02c91d294cf07d420485270a89297e08182752b1601da52dc8af268e0422520ce0510a24b1401b4a1f81fe070a50dc1eb019928660e08ce6941f1d7c3b080f282f3090c0bc41ab83561e324fec4f1140927de5e48a5f17ed262e125898a85bb0b7403b473f8e7e263a4f5cbd70c062f624f3cfd7185127965c98c368f47249420c82051ea202921e9c3d31aed0be63d18050822309a414a8fa105f2279457c8c3318262f5c5d286b90de60d84073804b22be18b408888fd14691e8e14a87a322b12196432801a844b0a546218051185230dc11285a11756081420c868113ce28d46de8031021e4dda4f3c2950832316c6148c431d3e035c59349e58dda4e7460a898d174d068e0d180e51481276661b8c390f4720d43d149b994a22ae456386910d1e415c4a149b58e0e17224d8cbbd1746308c4c68c10934325a4782499d977e4e745da8b9917762e0c75d8b7e8ac31584018498d8a7e09a408c83ef1cd632bc52588a9220125fe61e8c1f176253ac5f14973977e2f045e28bc7086e2eea4b8c23914e636246dd9137073e186c06c871892df4cec26c47a384d223ac5638ec31bb6393c3d389fb0f56229c45485ed15f2304c5d283ef1d9a447c3d1848b0222254a4b4d4190dda2a0c622405380a62672183c053060d068602981a0815b014c88140118022014c05649638022014c757480380a6200a4afc01100a62b6a4aec053002235ca287c0530022143a18dc05300220c6a1a3c011068d256600880531b41139e008805309cd25560298c9c92a700440299496813f0044029809e92a3004402991c2929b00440298db29287014c8a145358022014c29a493b80a653da240c01100a612021ebc05307ad24e60298fd4926f014c78544e580a60044272493580a60044a52493180a627da496c053002224ea2cac05300221652494c01100a6426247fc01112fd23f6008805313b105b6029801102d923e60088053151d23160088053141d22fe00890ea9177014c0088e2290eb00440298da68b7f00442df486980a6004455b482b80a62a423f7c01121e51f5e008914c8f37014c0088f9e8f2b004402991b88f23014c00890a48f1b014c8cf47758022014c8464759802224da39fc01112691cde008892c8e5b00440298e368e3300444984707802224a237cc01100a631ea37ac01100a62572375c053002225621e5c01100a60f2a370c01100a6254a044c01100a6022236dc05312711966029895480c7014c031461b80a625422f0c05319351726029894c8983014c63f432d80a60044376853f0e9e2edc11c8ae916122e7402584c1065a299c75b8e2315c61454285836714e226b455b85e10551167e0fd89210d02059c463888703d61d222cdd2130b4e2f322cbc3e312860f7a2c9d3111a0915a667e8b63268a250a2b3c6030dda2372278d4f51815120e3fe85db22d907e60fc812b02c511b64808668884f03cc1e8d51702c50ca6a8b8666856f0ca468841cf884e10bc0ce81ce814f014c00886b90bfa20044af40a589c20c24545403f8e0a1c2401b403d80620f04035403b90663202008c01116a100e61fe8b5480232cd4053801115122c82008ca6b16b2029c0528b3d00222d2401c803b007e050401e86ed16822b6492c867b0a0a035c2b48a1f130e053415b83e90db500f601e8b29056f29a4053403d807e029459e80a7007a3f9410b8b2c814f029459e8039007e2ce415b8b450a2e029c50d8a46856f0adc590801116921f1c51b42b780222d241e883e9056e249428e42b7968a2ce428b80a5167a17ec01c803f056d0f460528b3d167217ec01c803f07a22d1428b82b78ad20adc50a43d19672029459e801116921f1c1e88e7516510f462fd80390076039c0a6897d056f36f492a40a580222d244928d8f164a19d44928b35014a2d1415b8b211b822ca41f89267135e29cc1e88b2d0802360459c806d81ce01b21e8c0a5056e2c841f89267135a322c01e803b1cd90ade0088b49124a02945a2803d007200ec66b86791da62cb4594836107a22c941f582b687a31f3c80e42b784722e1a052c0a508022cb40088b490f8e0f445948361056e360a1e8c40d01490ade05283e900222d243e3803d007200ec338867911762ce4590915f01ce35e459440a580222d2433a8d7e8023004459e8b5109061e7401e803f014a1d343a78b4508da13c43d588330ace2d6441a8b4d0fa2349444e88c1056e4a1c1e8456791f623e4977871887a3355c3c9879528d62b3c3fc40a596a2120c0088b3d20e229fc5438a73128a13c41e88567164a029493383f11d7a2c822b3c3d120e213c45a28a8713be2a1468d8b510b26159c59a459387d21014553456780222cf45a88483007200fc2b343d1a0e213c45a28a851a36004459e8b51090600e401f8b2907a2104459a85679b02454c59c43d196a22ca483884f1168a29fc5398a870906004459e879d164a0f4459683fb0b2636041168b3919de2cd21e8c48300222cf45a88ed31642277c4a2803d007200ec1f783d1054a0da4116859689e313c42b38b288b2f40ac00d45939da60fec6c092888acf))) (q (q (ReplayFast.packedGroup 6 0x3e8460a8419188a200402f895d045320f411444198296310418a8a69184a305428b8e711f4230cc4928f5b174e10340d48081178252fc6218f410e9e2bdc4ba8a16862b11d462481a9003602045e0814b18822f6411c891106c6275c18a8c450832273c65e84b7174e0fc42638c2500da3052263c1a9003601440408bc1042e36748e244b7829631045448a37184a1f2c60a91511885106623a8c490352006c1b180811782052c6208239089633d41d083e907e2035c5938ba6862b06a400d80510102219c03f41d987f62484a5f8b211eb64a220d4c1a9089602045e0814b188222dc5ec823900663124492845f03b23114400927307d20fc41f58ba717de053c249936f1ad507660d484612676249422588b717b200cc624805101022f040a58c4110ce076418a84c708323fe483287cb18860e6c1a9828d029e2fba1cdc23906c20fac1cd8f691b7620341a34419810240fc60a89251782052c62091b31112167ca0a88c7174e309433a944f20490c5640a85f5124a02045e0814b18822f6411c942f062a22948d981fd1dd2137c20c88bd07f21a720ecd33b102a125c24a84b7236623ea0d4c8b717b202045e0814b188207644708bef03521ffc484847f1026310c3e58d9d146e4d5a484c8e103b224840d490030406383c40b808124c2137419f88911212016c62141a9916e0764040814b11ce245c0d4849505ca342a48bc1d9124246cc422849703fa310c26e833f121106a60a58081116e076447088e7124223ec19f890918861f2c3b18d9d03520cba484c8b717b202045e088e117de0fac1b0814b188208e43a78269054226bc53989b3149e34c461285f90a0a19ec63648fba85e17cc2fa8f07006d239e03a835905be2f34a2648e183b2248415e43158f9653420ecc92503b20af62008acd09260c549db41d980a22fbc15e847f09163ec44708ba70066312445b8bd901022f040a58c4104720144622880117de0fac939845708b20d840038c430ec62bf460a9357009619ec08482d90e3640cc2718b871e22098406b80d912e218fc39b8ac519a220cc0ec48e1924a081495142bd8066312445b8bd901022f040a58c4104720144622880117de0fac939845706c22bf415e8675182a2a6c8a28a731b12449c89b81ab11990af60198c49116e2f640408bc10296310411c8c4510022fbc1f5927308ae11644928afd186623845d382050832136c81f84970579238611c8b8313ae29cc3bc87510f0122de0a580810df70dd4206845d20564c3453486fa90df02045e0814b188208e46ce87cb182a309451b8ba707e24bec6d8478187e222a43a98970882320ec37c41a9924602040a587cb1d7a4daa040c1a9010210420d4c1a91bea310a0d4ca6b00a231240a58c41000e06a46224739809a2a7220dd1f516523db2208c411184a106c33d84171185106e491841b0822309439c8cd518851ce6622814b1882001c487805088372464624441188222e9c340841b122e21ba20dc411174e22e46228a6b00a21a0420d814b188231240038aeb1885104639c8bd908221e046248917116d1e0660a87811f56311246fce8511d91e063c0814b188219d47898c328f031ce45ec814b188252b49028c4527fe310a39cc14b1882039c60a8f2f08ea31247ae8ab91f56052c620934d18891b8e27d8738829724940a54635a0ea0422113c7610eb6089a25fc5e10b7d080656792c0829729ac0a58c450fa2230420c8ba71a262f6447386351886403c5e08c15040253ac6ab8c32829708045348bd9201e080484a863500a22f0425f8bef07d6052c5ec900f17822e9c31a8c43097e2fbc60a820129d619ec6198a9f05c2155a25fc217040308043718c4284033054623900f19d208046bc8e71097d052e00d8369090a052a25fc40d251e2e9c3ce8bc11f4230cc4c68bef06e62af43c0815925ea033c552420197b23054623900f178201445d384bf07e2012c1008c330a7e53ac5f788e70802311441a88df029e2b3412f810f21f21eaa46fc1b900a10806623900f040201446c287d10371080662382e1182a2e9c8078bc100962f641f884bf0f3a00d433a8bef0d3a09a41b0822d22be043c3348b1b0eba08046928cbf0e73152ca8e46e3988e18d680787c70a3a35e468783e908322f645f78361174e1f1c3ad8bc1282a361460a84bf206601bc025825f22bd127e1ba90468377242447086b711be1ffc3718d1920022084628819703761ce45f08635093e12648a787e711f5127e62c874f0956311c61685fd1816275424f89fd126927561b184ab188e17f426d84dd13aa34841fe835c93ab31643a78bf709aa32345e48415175d24d65388a35195224d231ac90913aa3a9424c958d0bb6177c31a47398956311c48486e3185a17f44709001036a06fc0cb8d1918a21adc46f87ff047e35c470b8b3d18b21d8c39c88571b9a27549b48c6b0c3e414a59ec4f1185a1d3c4fe897b14e228d4288851919da08b41dd840b08122ebc5e4862d01b621d259cc6f51a5e09c239dc73b0e7a075a59ac3ef196d2cb681487f90f6a412a594cb4708452c9604c80970aaa00841494b218cf624846e2459786fa165a589c0fb02660562295c5b1249614aa545ca8b0ae9089e3af94cd044d2b863ae8e2c881f103c9ef4adb812218f255bc763156d141e0808507234a042255bc8590ff9) (ReplayFast.packedGroup 6 0x1004254814f159a178c952426588aa1e4212dcac715923d747278f0f043f48948fb809e8413485c0388df083ef2d0c3b186ff0e061a941bc41658e220142068d1231775033633a8ba4819311d40234079879e39bc0a6406f9d821f1ca0a84ae80db290c6ed8d45158e3a5c316851112a101660c38442808f011c98680cd0192307c02c8c2f02ca30f40668a6b01a201b42fe807900de31a463082091342316a0b2c6d7008d033603c81f706f62f8c023806f18a640fc7da821f02ca03347ee41f797c601e4023840700de314c0fb903f1f6a087c0b28b770cf204b486a8c6f21c60f8caba92c282cb30f460f8059185e01e4023840714d60344036806f298a31a4340892102ca231c3e59312843f01bc6298c1f179640fc03c8047080e01646178a6b01a201b42fe94c518d22c446308681043e335c61e816524921dec56f88050ea611cc3178a351b7a08149eb803082cb17f4538816514f1087e023806f27a601e20fbc079008e29ac068806d183e0164617806f18a631a4a3d8c5b0e9e032472a8a650dae30f2064c8b9008f01646178a6b01a201b42fe807900de531460f8c5318d22ec402780c917c645cc073862f146a33cc0cc8c5b008e30340fb825f15aa287463041f7880a053a0ccd47b06fa096a064c079006a01e41b9819928f601bc3b180590191066653580d100da31a460f8059185e316c03c806f18a60feca6285fd0e9e25d452187e9006a30f20b2cdbd1abe00c40b2862e81a32494037805900f204dc0688035268a1b2a09bc2090505034602c828300f201bc1048059050614bc02c828300f20dcc9868b0f0ec61f6203cc0d10d0201bc6298c1f026e2f2c0688a6b18d22fe402c8c2f176234f45f18675290e066403c86fb03ed066602c8c2f17622fe409b8bcb07de034433a948700de531460f804b187a046424880e514d631a432e8c531622296400d8f4303ee0da4840926d0dee27743eb8985132a221209bcdf501a201bc02c8c2f18a629ac6348c5b05061d3c03685fd0cea30f4a3880791e463eac65940d18e5e2fe40688bb081c720f41328ecc81a3034420b819881a3307c0378c5300b230bc5e58d3d1b862f8a02cc06f183e038c544821700b2034404ec41b0a560272071c21717f201bc62980d118b61d3c5448bb1187a038c5e584331319034607180d11795038e7d5805881a301643e580d103122fe2068c0590f96344c5f1806f18a608e41b08a8917620fbc02c87cb1246355c60f8c3d009604646c5405980de0b646308a89176201bc6298a6b18d230f402c8bcb042e29a460f8bf917c63ed4638804b02320d847888b8701ae038c132925900da180c667857300be12340f986e1132d016666a8a6b00b201bc16c831280b301bc6298c5b0e9e29ac72a8a8917620b6456c94710a0a01645e58da515b219ec3ff80d11a7e2822066ca6b1242519a037c06f18b629ac63480cd043e01e47608bcb026e1f442118c2f042e2a2453482f917f1108e0378a6b026e1f4472a8c1f18b63b045e58925019a51c410f8c6900f230f45468a471bb6331456388f10f5611fc12f826917f210049a28b6307ca2ec45f1804b01ce0fc4087905e826f3b045e5892500de316c0668e75146e343c4bf8bf880df033461e8c1f0f8e1d6c3cf8bf91d822f2ca0a8e75146e30bc5f1806f18e22ec41b08136843f087c12ad28d2829087e0668c3d183e30bc1418a590f8e1d6c76089251cea28dc5e588c11a1e2f8c0378bb107d22fe47b7813784be046484440cd819a1f4409b84230eb652fc3c182e10a3e3d34262867119be095410f8eb08f07033421186791e99108e06687d1084619e479e4423983e04dc5e58c5b019a1f445d8851f1246344c5fc8d5717c609a4617836107a504de7d580cd819a1f1c6c240cd8cea0d0433a8dc30dae2ec460f8bcb009629ac72a80cd185e31a45f182e107e2039c211810f029a25f469d81370a6636349634137819a30bc36b8bb117c6039c5e583f1183e012c211810f029a04dc4c144238cea1b5c53582e11caa31a433386690dd214cc09b8ac911d504de5e58c5b14d6395466287ab04d200d45fc40cd8ce239c4a0a82170dae24946f687c720d61e0c21180cd026e2b42198c33126b51a7610d828c86ef0ddc67f459f8a2e354c893434b838223dc6b4834b09b5131e7cc88d0896f26ec37c447381c203a44da442d88164a0a20cc5eb12710c562a58fa2832b11cc0ca88e2852722bc31e41b9821218f20d4c2932852212c3fb414b988e0206535806d8372311418a814b18821064612806d17b239c420694bf1f42310c60a874f1dcd01b60dc8419184a31140408bc1029631040d48c430f9621bc51b89cf182a2e9c65e83f100d906a60d4801b037211d4624845106c602045e0814b18821064612805107362fbc60a915d07e21e2a20cc475189231140d4801b00a202045e0814b18823674534821718862f645f78451073506e643381b9083229a42164419862a052c6208801083106e60d48051010206e2216c8670352014404081b9085a4c345d3442d83520204028801b178208a425b8c331f4210b225bc1a9010201444338e71037110b60a58c41184a305418a81a9003601440408bc115fa017c4ae8419885a312218ac1a9003601440408bc10296310457e892508ea312418a8f5b14d239c45d38c251866)) (q (ReplayFast.packedGroup 6 0x2cc1e740e5803235146c481cc81b703e428f40a380324a1c05140d1915e2d9a051c621003252fc14180810d7217f44908f5b1eea23245358051026e35e42068f4b1ce2055c06887ff01b6294455c8ac7203e112c072904101ae0594a658257146a0ecc815835f0036281405186ed13c9039603a8359140e039423f8f1b285d0596083844b124229ac028902711ea006c10181bf0146138437488991de9055e4908f5b1eea52fc0ec83730d3a33f42b480c2826f025c8d980970136188400c94bf050602044908f5b1eea29ac028840d1e9639c41a980e511421ffc06881d9142604e457840e58e7a17d43f140db81021ae42fe862114d601446528f5d1bb6368c316862b159627443b78517101a036c0728a2717d20dac4a640d18d7217f431092eb20ba2ae46528f5d1bb618ac56589d10a22146428b80db01ca2eec4348c18819b13ec3fe40c1837e1d2a057c1fb0252059a01ac0370be61c1496f40199192006406080cd015e24849148137010217f40ab8035182e2ea45e1804b01ce0fc44e594cb003628fc4c3814d021e2cc201ac157026e020435c85fd015e03044909229019a00643108165157232947ae80d102f62e8472f80351a2905ee11c913282cb020435c8ee5203e006c22582bc82af04dc04086b90bfa02bc06089212452219c066801915ca2f6c5e98b9b176a145c025862b14763d747038ab922164bac80f8599101a112c2de8a2f0bc2115415e801a826f0594057c0c1003229ac0288621119204dc0ab817b14b2060c33a8a9b0dfa405c2a780ae82f70064066808102f6306c2028c17100241720bdc0810d7217f409b80cd01820ef400c8a6b00a205ec5548c79124a00d46938ba9048238c42e785a082f71ae42fe8bdb18f22f7a0abc137018200643ed855c826f033402780c1003229ac0288621119204dc0cc80811ece4b3c2fe86b901ce532c7ae8ab91dca407c00d844b124a0af2066c529018324946748925003229ac02886211192033406084171b1e230c1418f6721c24e9c96786750102236c07383ed06c235b435c84f9086e4242060c0cd003218845358051018201fc00d8a59066e19d454d8d850fb6055c69a40c194d60144310817b0bf64d4c5eb8a590182006a0bdcb9b17a62f7c5ed8801176a2b943108a6b00a231e435c808114b2006c06082291a2a017c4ae40cd803228740668c7116122ed2066c16501021ae42fe8019143a05ec55c8ab3194a3d744e68ec3034606840668e5d175103364548d3b0bfa1884535805110ce4dcc3a780d122764e4c11c88f91e9a423c37680cc83431ae42fe84c517b62f4c5cd8bb50ea6068489941a38d7217f47ae84c5194a18845138de526e60d841b58bd317362ed467781a1846e027a0bdc019143a05940bd841f01021ae42fe8867124a29ac02892eb203e1ffc17d832f044a06845728bdb17a62e6c5da880b0096068c49841a18c4202ac0d0937306c2289c5028a03115a2b1c5388a35198a277c89d837901a108963b1822486f34e4c695879b18e506865808de503421674251432f82ca0204975901f05f61ffc00c85fd143a219c492874d044a561c9c980ab0e9e1d5c5808c1717522f0c0d0809f0b3a166429642259e9a1f2c4228675065d05ee04086b90bfa219c00d8f6f02f63b9446892eb15ca2f6c5e98b9b176a1154229880b0a2e012c32c84a31eaa271c3b889af24a105ee7b7801b14d6014455c817b139a3b0c5138833206a4a443a6825f0f424af49c941658c4224941418a5902c905ee55c8ab3139a34ec640903482cb1f2c7a686750ec6211402d83431c6640a495d8cd880333b0403780190cea119436b8a9b02ca29ac0288865025f19d42328a6b0eba03e438d86e31c79044635c85fd14d601445288ab902f500660b2801901021ae42fe862114d6014476084af02221194340812f0dda17b45218ddb1b1229340bdcac706f104be08884650d0218840b28ec1095e2f5c5f68c13177e30dc5d2836104d20f4a088c62102ca006476084af0222059400c8621095e04ba088ca6b00a22efc4928ce917ae2fb41f58c370c4204444ec412f810229ac02886ed025e05ec8ac412fa07e020435c8a6b00a2123c1128835025e24142e6810f1c310896535862111922fcc1128bc4891f123c5e941658032020453580510aba1f1c3e8803502ca2f4c5eb8bdf091f10dc5ee416594d615743e380350faa1f4400c808100a2059400d85c7091e14a42e6cba5174210dc5d545c781021ae42fe8a6b00a2039c4b983f108022b34087862d146a28fc6de8987006205340258c128b43397c2118a348033188400c44af8eb61f1c257406f8eb61f1c6c2855d00dd14be00d807f00a10cde53580810d72188402888db066e2ae44668801186a2fc42d08ba8866f1ae42fe8f5d139a376c2628acb014e1bb45d28bbf17da08e48474291a04e110c22382df1dd90a3e1478291066e0ce483a43df8802124c15e83e107be1184480893d0c260a3228fc75d25260b9c79887f706720a42262c02d005218c2254c107204d124677b844687bb0f743364433a4ae18aa211cd3b140223bc47583270d1e1a440e885c712b1101e0b593b6880b2f4c0738ba080330a0c3ad8018833702d40cd817686f323343ff868f0ade23ac4198a828627321422e8375020e523a00cca590032173217cce99121e) (ReplayFast.packedGroup 6 0x1fc419b80d51512301409e4337829611fc84994c701ea01dc19b85d5262216dc31b892528750cde6718337259e18a472d9418866f17c42f242f986ea413422e948f204e0242170c67b0e850a362d286408413183c8e6860f06f23e0c2c486cf26561ad499d82df0702111c458957c83bb1dac104410d8c1a2a42067c21714b20b842cc82f90f82011c00c852d06f610040a78acd019e53343b4810d07be389449180f91925043652c82e10b321f042008acd019e53341bd8769116a13f42808f7909260cdc2968aa3273e40fc85687f526da043470a40cf88022b340a7849314b20b842cc852d06f600943098449051a32b455180cf056e4bd40ee892509bd0b862968a5906f61004249865f066e0b847998cad0ab9166630f91ce8b2b3ff403b455da39a1da4589452d8f82011c00c8a748923124422045298036302a0acc37307c63a540ac40b78ed63ad2059c0b70165147e3af88e48a330d9c38c451789323eca0e7ce61039d13e63b18281204228e47018b1701f604d49cf93b8898b11741ba83b926160ed2257c1db09b912868b1848f85ce461a23ccfb1127a079c0d9801c884717a441b887088434f8c332411f823e2c72207c21d221110163378eca87b31eac3ab8b38878b1bac1e2859487970f2c42143d387fe0dec6514381867607b42f18036863f249c802942484b30d6c12c407d85ca0b7c03e80370afa161c18f4105923e340c6b184d9040604121bcc4951dc10dae49385f30bea00dc9b0885509420d4c90f435f86b6102426c434b901617821a0c0d7254d07260e481f2866f359c233890119090856080821511664dec237840e865b0dcc0fa86d90222249c2868741065a12e413b832f821234240ec41b984860ec40dc432d86e607d41ad84d9076628e41218479021227fa189c2050cfa0fe47779361245a40fa17dd2630dd60f5a15ec779056b0e4c46742658cfa18346fd425b86b6227a12bcd4d0de909065cb836b079908965cb8272843f1d5c38c420987024ce20fdd1630cd907de42891f8832b10240ca41df848a1f2496441d982122b6a04ec09d14d62fea04ec0c904122fcc0fd88c91a922fa40ec867b17e2001c0fb81df14d22f3c5048bef013a2fb49c1832c83f708240ec8a6b17d207ec5f68bfb17e60f6412a8bf5086e2fba0fdc1d914d207ec3e8820903b2077c0fb8a6b0c1a19c45fd8a9f0aae2192104c1d90c42087c5fa81f7176e077c5ce8ae917d2012c5348bcf18e208946538bf1100208e45a982d917da49cc22b84590482141428a82090b92042410382570a161c1a12bc36702260364788424183ee2edc11c880114d649cc22c845703be2e740258ae9219e29c453c8a7b197a34ec68d89451576442c15488cd015a21b452b420997da29ac5fd867b15b218ec5f793830d6e1bb410488cc844b4d2c5fc421f83ee11d45fc801917d6016e3e5805b06620d0c3b18f4d0ce201b466c420988462aca0fbc1f70f9e07ee0648019282a2faa0fbc1d9019229ac33d8b0711920d049d341df951207665f581d7803203220e6c1470335068e68088be834317cc2fa892712ce4d8449981df04063724a29419584a2298ca45931f0f2e1ffc2d988b3038251fc29284f501ae041c027918521721acc0ca82b518ca30b482e8c468333283c9f4418386b23f320b2c36110d5055e04489c6825f105454c411f890e458a088c3f50bea17cc51c8a0681cb0d6c7a840d1924e1f4c1ad8e8f245d028e78a812e814329ac02886750fd2308a040cb0f01421ec2036caff26b9006600c930d00da1d8c53580510146044431082830102034435c85fd023e1884141808101ca29fc00c83fb0bfa29ac02880a31192438403688b10e9a407c225876b0ed20ed46ea94c7189a33f45608e6281a300640ab840d01a1055e53580a30222188414180810d7217f4028811f95723d740ab818281a329ac02880a3022223243108283010217f400c86b900da1d345228ac5274e22c480f844b0ed61da41da80d7020e531ca658a35140a0da400d8ef108fe01aca0c867501a104463ae806d8146006453580510c42103498689251ce201b4807851d050625cc0408fa10d72044455c8abb15663d746ed8e4f1e1e34ec262811f0dda00c403585ed021e11fc709411f987230dc6098ba5106a087a088c62100321034492806d0a3a0a0c0408a6b00a2403c9868e71014625cc80f92eb08960bec0b2825303ae080c03b858f022230e461b8c1315f22e9441a825b0c9a23b423f82650626006a088c44b0c420064738840d124a01b428e82831f420204535930d00a21bb40888f5d1bb63a7c08f85ec80db0064051862100da05ec0c1c0191ce230d42fd930d0146313c60b8b01124a0e1c464862114d6014404085cf177210dc6268d8f0306294455c8ac7059e1a3c80f806b0842250a0c1c081186a17ec7ae8ddb29962b2c06b8b0f286901b600c8e71261a1034051862114d601440c180811f421ae40368ab91eba13149f685171836304c37680a680db1ae480f92eb089620045d68c1b1872145c77386ed0c561d3c0368a350dde23e20c1c0a3003218840bdc9250506363c52c8dc3261a10340bd816503ae080c395834b291e23d43ec417b88de4d8423894890b06542445a81f71d22025ca16861c82cb0eec1d982090381055e4648cb921c104de417806a8167))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189c726804b07e20e6c4e482a51ed2027450282632326068c019407b94d6014433a8925002e006c6c090951aae085c03d8417153e3dbc36c852b0a4a51dc89f4115924a075c0a58017003629ac028811517ae2f545ee89eb0b461bb410b867b17360274972848511ba267208aca6b00a203240eb814b002e006c05f8a43022a180c376813d1852425410b85ec827b052c535805103ae045400b801b019202fc52187e901a9045600b801b019202fc4eb8a6b00a2308c84a82170cf62e9404e88c3090a0fb420b917a81ab03540eb8c1081b7011c00c8c9281ab0354609869f00a20354609860d0ce2005c00d80c9042e39c4544809d1ede2f4c5d0848507da109206ac017003629ac0648217124a2a24534867b00a202744618ba11ede2f4c24283e9017e49aa067c4ab029503163328a1b0cd102061fd8e8d0a3a0202051c67b141101ee338860d0c7a47d40aa841a806727149284017819e031452c80c90032005c3ae80330f8e04f453a89251af236145ab4033802e033c04e80c900320314614803300f63c5c06d85f9019200642d189b080f700cc06280c9003230a400b8a6b14b2033c04e807b0b4611ec54d80a280f7032400c84650fa235643408fa1136100ce0648019018a29d200bc0c90032031453a8925019200640628c27022a30a403d885910b6035437d8017019200640628bbd019e29640d88c2b100200cc04e8bd51c9a0fac939844b06f207f476b84dd06ba01d436892f281ab03140648019022a30a403d885b10b2005c6138bbd019e29640d88c2b10021d8c04e82b701aa3c345ea8e4d07d649cc2258379248d035606780c514b2032400c8115185206c415b833105ce01ec42d8859002e20cc6138c2b100229ac028814b22c6308c1d49181158a0de40fe8d891f4e1a6203dc0cf018a29640648019022a30a40d88763177a309c53580510066052c04e814305ce0b7c172833101aa1ef403d92e7182206dc3fa8785037e458c27e8c230aa6177c3a3874103e21a045d18fbd07de012c2b941bf819e031452c81b1056e0b940648019177a30ac4008763013a3c345ea8e4d07d649cc225871b116a153421c8f27002d06de2be8581002e154c09887090cea21fa0a1c0c9003203146138bbd019e296408a8c29036230ac400876315ea027401987f70ffa4db42d49301194220c43e182eb0612304412f81b707d608e493987a308b22e8c0258143054a2b7c3bc8781135d06de0648019018a29645ea83751c023324248850101a506c63b1884512421f2c7fc87bb03621ef208ac0c9003200cc5358051018a3a0c4908c27000e2ef4067949d15ea027437d8bd519d23934608836107d60e6c5d1845908ae012c0a18b19170e26b408a8cf30f362daa0d8c33126021ff209ec76305ca220415d8d6481f30cc49ec844481ab452c3dd40c581aa0314084893d0c1e3ec40d9801d03b604f423c867b124a1d12062c0f901aa06c41c1871b0fe21104062845f262103168e681b1036e0314104871a836306dc06a904d0ed210fc0d887fb09ea06fc8a791c6837f06dc826843f0ed206c43fd84f506ea19ec0df863e836306dc8268435087e03540d8914f0b6a01dc18481e124b22494257819083c303540db904d087e06c48a781e0836341341ba81b705fe190431d81b112150bfe82683750a42149417f867b037e18f217fc0f9036e01c40be91b3269620c20dbc0f901aa0cdc8268375036e1f9c222883905fe14841c242ff8c8218ec0de890a836f035407c8337209a06dc1b783210a420bfc03b436f81aa03e419b81b7209a07861ba81bf95122dea0dbc0d501f201cc1b781bd037e06dc22282e507be18dc200803718ae0784a0a44018bc6175c3a143df8cf640ba1b7c67b19950cde1c18ed50e350bfe458838309ea528a170c2df0882111445883832946325c27d846c852716d44ff40f981f20a4c1c1837501aa41d416f8109269619ec9889415124a2a2431d863d16f6144c63a88911d250a4e06a907502122b446ae829308860bfc33d863b24f20b8449293f285ff03e416f931085f3180c892865085c3132426888c2852703e416f931101aa41d4568904d018a082633d829281f3035483a80f90412413406284488413082407c80d520ea0424458837507061ff427a863b0cfe2dec8e48c94841303e406a914f041201dc0c0830f088211141ba8a892391060699d8d0a81f303e40c082098b6a169c3fc418181aa03e48a7907502124d2c99d84411a1619ec1c190030a2618fa07cc0d520ea0424320855720d1035606a843b01f22b443b1874d209a06340a581091aba060406580c5087a10c423f80cf013a4d2c1bc8499291e082460282e11f56400c83488e70ff20bfc32042e180a24b3ca0c836124d108269a58051029611fc41983811092338c4b49419259e23c4301836e81f3035421d904d087a47343b5860f1dee01cc76c934b06f2082400a885901f24db2104d1cd0c1e035477b843b06f206d40d7876b209a10f466e84830ba20b8206ac0d5239a0b9c104918706f1082610480d5204e04f4173876b08c212ec99d84b9194216bc9d48746827b0b9c41c859a81ab04f406a84bb096a24fa09ec379209a1da42c384390ffa0e042eb867b124a2d2a06ac0cf013a1264104934b092e0de408482f9070632fc38d84470e9a1d8c16f87eb0fe6) (ReplayFast.packedGroup 6 0x149c08482450f311a0e76580ff0b251a0622f84611d9519fe33b871488c7134c1f5431f924e340c23b8463000a1b7c2fa92f12762455c18f467b812e026c7a2467986b64b7c33b85f50cce1d142d08d031c8519d627e87f485ab247c4d4874a845702446ee822b05aa3b2a338c719146107ee7c781fa87c3511496683e08cd306342c1465d8dda2a3231bc07500e2162a314c0210eca153c8b185028c4f1d6c3e28a408c3f140428780768c3b0a0458b45dd924e17cc2ee8fff09d10966493825886730d4c19c88a08c2f1f1443042a780960fbc1534615924e29f445283792951184e493818b0a5607f42c184c906b918462f9851d0e8d183e0c5852b088622cc2c145f183c2136a2f6c17b124e076c00b83ed0fa60d6c0aa8a7d06f2072a2f2ce0f006d178e04f81548bbf1f4c493835b03fa256c7e645d7a6c217d496f452d8cda14b433245d587da0552296c677021e05541f683ce889338ec5c2813508790cd61c180370d520cd422444b989722ac42968a4081ab0d6c06a87be8b9f1d847b945cd8ebe14943c945c78eb61f2480645c58c1a4372224c18d089116f62648eb08b6714b427a80368b530fc40aa45a787d652c40a545a58ece527a2d1c66f0cca32fc92e84fb0b324c42033c6b90bfa019a2d0c41509c206f40b141f79b9207da2cec767050e1dca08fc03f023d166e28e834989fa0faa177c2ef0691000e1b28002896b153c25a408f9152023a17ec49305f9016e05b805a89074454241443f8e0a10fa2ccc0711f2d1636342871c8b171a14373401d8d0a00720c8c68503211626342861e8b0b1a142c6414b8d66052a2c1c6af029506360c6814a81ef03dc0a5457f8b0a052a2bdc6cf029515a6369814a8abb1a8c0a5417f82fe052a0c2c1850295062e0c5814a8aaf1aac0a5452f8afe052a296c713029514ae381814a8a3b1bfc0a545138dfa052a287c6cd02951406364814a89ff1b1c0a544fd8b12052a27ac70f029513ce2bd814a89e3162c0a544d38b06052a268cb430295132630a814a8977183c0a544b98eca00842a78e3a8737001c1cd400380062552071c48b01c512d63b486e2895f468428742fd87fe0bf2255c6b90b890cb6204832c828b249c0a244a58c021972248c0730fd9121e306889488e71f4c8f54029805211ca214c61708510006000896289074c14582447b8812512a016c02d129900ae015893a88f300fc955437d89364b2a051c37d01450f4e51c83d28627102c18943158ed20c52236c60d150911963b293b8860f00ac183443f8c1a218a21ec3f5142510ee41c8b5e887322c493f44358ec64082218c409286510ae33e92e8884b1844a6e441d8f9251a220dc4952411105e3b1901488071d8c6b2412d880604b203ec2e700f9103642691f8855b2074156422b8ec208aa1fdc75b277d0e062799408824b2144092412d825a121c8b1838087d71ab40a543c78d62052a1c0c28126ca0f9445880fb0a9e4ee41c0866c82e31ad40a540cd825a121c8b18b1d09a600fc13e817107d60ccc19d88b1019a03ea092c7cd05022e7c9ed83c709fe22c409243a5874a19b21f5c12d08060f8a013d057004e2b1200bc01713ed06ee00b81ba87bf005c4fe436f802e13c2029c01700a502e600b80b886bb005c6d44351802e1a9a19bc01724390c8600b87008613005c97642ff802e10aa16cc017222d0b1600b958c8577005c6f34297802e50e2141c01728c5098e00b949084ab005ca184087802e021a10bc0171c95082600b8bc883e3005c58641e1802e10720edc01717ed075e00b8c5e837f005c63241b7802e30720d8c0171875068e00b86828313005c616417b802e2f820aac017175d050e00b87de827b005c62c4115802e3142075c0170fc1036e00b87dc81ab0b1420a804e8193090ca6f40a3826a37fa050c10901220764a2a863e80db01b43dd409d802e2fdc61d8c0b0d362eba040c017187630745f08a6118a101bea8b866c80b30e0c02c405b8fee01f43fa405184be0772023d003113500ce17284a506a1006e00b8ea11875006648188ea802f00cc534803301aa005c00d8a6b019239c498680510032308c5d18047177a016c04e931706d23ef41f783cf13ba28ac81180311852052ca5f876302f5016e0238033261a39c4492808100b600cc1b98047019200647388c2314d601449868dc31cea103406a8283185205640a580a11bb62b1c06187d1205a30aa02dc03306e64c344928e71081a3a542b440478192006446480331cea29ac3e78ec11f56324a019c0170192016c00c8a6b008e24940198d8f2909011e019806f00b611d4023801900661f2c51b8ba301aa028c5de804b17aa0fc400b801b017e26bc6138e4d19f60a92051cec1143901ee14b916480b700cc66a803300f61f2c0c4805a80f701ec00b905901d501ee03d83e9269101ee33d801700f6036c5da407ba696045400b801b008e2d4c0518bd700f6005c00d8a6b042e2a24028809d1736121408c8ccf1412052a08ac07b002e2f6c06dca6b0a5d028e03d80330ce23d3416c407b80de00ce019828304aa2a240514033822a075c019807b185100ce33a892503ae01ec06d8ce90065036e06488c914d6249400b886701b6403ca42403383ae2e8c00b801b01922f5405f89af08a20d8c5358051124a052c06a8c2b08ca2c1c4f38c27177a)) (q (ReplayFast.packedGroup 6 0x74c28d84b705a106ce41081b285ab06dc0eb81bf052e31e435b86b90992144c33287430aa20afa03dc397224d019608e811b00a5013642e82ed002e0a540ed8127022a05ec0d882d5036e0d840eb81f10ffe0194082804d091a1bdc7c4811d158e2b2465289cd1d86376c7278f0f07aa2e5c20c883504e6269c4d283ed138221ec1a2807b05e61de41d091950fad106600b81db024e04540eb81b710ba0bb414a817b05aa01943ff8dd710e209cc1f689a6820b17a441d8ef9041901963ff883d1d022b247878873067e247c0328f50809b21741768017052a076c093811502f606c416a836103ae07c40a087ff07d21bac37c896d13820fb402681050bf61814303873704661de45388a7b14e634ec4e98a9510f60bbc179805d20de0e82082ca03144e32f47878ac70ef221ec11d82ee809b050414a86eb1292013437a8d2f0df206c40db81f10fae41f440f811b0e660414190847f0ada0f521f6c127036e076c0bd836103ae07c408a87ff002e17ac102891f055e06cc33e80b903120c844bd87d7191203840cb859f0476178216ac1b706c2075c0f887ff037e0a5c0038763007a0b5469d8c8b1b7a3e241068e810dd61bd437c89c11a5e0fb41c982330476233c13982ef15723e7420c8a270c0a181c0294419914e1f5c08d83d511d219421f6c1d7041a1bac4e086f9037e06dc0f887ff07da425c3bf845708b229cc17785e1152a17ac43d43ed8dd629540df81b70ffe141419083090a2a142c20c805d0d860fb220cc6eb03e2172422c88cf157232944e6877907421d4c06ec1f10dd6014c06e85c887db1ffc0df88cd1572273417584570f0a0e8406b829a85ab29c4559829d119a233c1c9877f224e14540d5403d837e0d840eb81f1058a1aec35e803d14e22acc14e88cf0b920e4c16a8779023623fa16ac5e1120a20f441d86f9091a333a01ecd3b1b7a00f2162c6ed0c0606fc0eb88cd1dd635d489a8ab3106620f441d87510ade34ec59f8f890b1e2a2a15ec29310610aae5398d890579077e0c290270386134407881bb89e2052a0d9c9a9123e0b5424885af00ed049e408812682ff05fc2c14127903206fc0dd81d705da076c0bd83ed02aa049c3ff801707d208140d98037069e0aac56282c509ae11fc0ef42c587d21ffc0bd8819037606fc0ed83ed02aa081409381b3006e005c1a782ab158a075c1768f570a5212140ef42ab9b1202fc46785290896125426b41df91da20cc41a9115027906ce0ed817b07da05541028819037e06ec0eb82ed06c2049c3ff8017052a071416281df0896233c55c8ab31d8634ec40d8cf1267606cc2948485166e23bc93190fb19b61ba437a81ef1a5e043c73083d483bf33c41f481db02f60fb40aa8205002e049c0dd82ed03ae20640df82c509ae025c3ff82ab158a077c33b803f250a07e20efc1b103be32048c085290a1e183a155c1db02f60fb40aa82051b1202fc46685290d6e05f43078a1f25d606220efc197038a07c441a883d107604f437c81df158a362405f9121119a14a42f086b70d76183a0efc7c9106606c43ae81df090a23a42948dd900b241149ed945105561e5a0efc8ef00d61ba4287817f0b06070c0f784d102a6077a162c1c506c21ffc23f837903da14a405f845124de51bc59b8ac514de2ae44768cdb24c643ec4e688330dc21be409e8cf1131e26ec34e8197233206c41d086ed221d06ee162882303750b1609382c5002e0fa420c835b104a244c6414419824e0b140ed817b07da055400b83e9040a245426f843b069e1c2c3a382bf8b5e17da093c85d024d0abe1aa830f1ea106ee41684770375058e33e807101fe164c9bd8163027e0422093ccf103b605ec1f68155040a20440eb82ed01321ffc00b83e900e601c420c833f155e06fc3ae812703620abc929867d017206240db82b9027a1f2442c848303be0f0434d86ed0062019c52142b983e210dc49b850f0a3a13f435342af867e0afc15c82af0b7604f441a8d0d10e6114454985291a760774816869a8b771d7453643db8dda180c29f83da824f005c55781bf03b605ec1f68155040a0d8417685b90cee1c14093813d106a16ec23f848509161234294933b1f621a6c8b18683031217f497586b9157235d47ae87570eaa32a402945bb91da549456486b71e1e1d0c2f38876824f1f242a881268833076c0bd83ed02aa005c20c891f025f11dc097441987d2076c039817b07da055410282ed0ba601c40cb83611022075c0f887ff002e0a540df8419234606dc09e883511da2b1c5628ac91d86393c6c48f0f224221cc43885eb127209bc3d583d50a6614fc08781b10cee1c14335441987d2076c039817b07da055410282ed0ba6065c0f88017052a1aac0d88483027a06dc41a853f11da2b1c5628ac91c9e362478787ab224221cc438826f0831120e3ae8cc110b206c43ae81db02f60fb40aa8017090619f40c481370b75120e42c81b10eba005c2418ac500d616ea241c85903b605ec1f68155040a005c6c488cd0d6e120c3a146ab8cee1c1435588590d391aae102813d106a23b491c95248d4f0f1c0c285288ba711fc24284d7267614a2241c5d309051a9627983ea8d471d6c702469f80ee06142c145bb80da16ec56984d10c3e0faa34ec7c90cee39a49ed827b22c60ca234dc61f09a2166a34cc51d07d51a1699d867d0d02) (ReplayFast.packedGroup 6 0x21408a8801015a00f432286770366055c2948485017e1144a69946f158a29bc0938ab882af19dc05b888122c6013201ec1bf0ec6075c40087f507d206c48a4803d0f860b5426982b10fee14a42e982cd166d02b63b187f50ec6105c03687bd04f609aa042c7630f921fd4853946b010a171c98840858cfa11b431e85c70631017602e86b7057e081417681bf036e075c0ed817b000a005c1f48085015a115c890880915663e6c69d85e711d6320437485290e8619f40c486b9072d02b635b82bf040a0bb40df81db02f60d840f88005002e0a541f480ad158e2b145648ec3017e3c3c29481ab02ae21c443c8807067e24e43ae839709160c5c35c83d50312043c33e84250d0a4dd426b871b01ea123c1bc41ab837e05ec17680ad158a02fc29486b7057e081400280170bce104435c81890cfa10943a183830eba1a1486b9007007e1c6c2c68109080202da056c6b7057e08140df81f1000a076c00b83e91d0223ac4768c810dd214a40d580ad0bce0bac3a185e10cfa1b040c440ad8dd206ac0f88141052a055c05641ab8d6e1afc35d8189084a12eca93866882af1af41cb40ad927220ac2f0887912961ce2042c05d057e081417681bf036e075c0ed817b06c207c40028017052a045414b8801010a3e6c43883950726115c22c8a97152a2a4c7878ca5056a0aac69d912715be1454453875311d623b40d5861b0d120f044ab8718810b06fc40086b7036e07c42f385e90bd602140ab845908a2178429482eb158e0af46ed83210612156c33e80ad11021d0c7f0803f03610bae74088eb0b7e23b20abc8cf1f3a2acc69d8e8111da0bbc2468156810b06fc4008457224208ec55990971a760c84475867d2025017617681bf036e075c0ed817b06c207c415f8017052a0bcc2f485eb010a045440088cd2a4a2ae455d848b091a32944e68f0f01121bac43989c7068a0174175845705e2200c1d085050642035c33e8c06810b075c17684190bd617a40df81db02f60d840f88005057e005c1f483bf11d60d445638ac508ae11647278a4d010a186c03189fb1f76289445f8dca877f075c17684190bd617a42f381db02f606fca978529057e08140f88005002e0fa437486ed0de606c433b874307a24c440c48085077e10a453f8cc51b122b248908bfd1d0212fc47643bf877e09bca928b730df2202422c85e0885317f437485eb06c21eac2998ae70cd628d47ae810f1a76322c55c83d51d0244845fe882a810b1db409e87c9010910660ed817b037e54bc2948411857e001400b83e9072d0bce0ed817b037e0bb415f81d7000a005c1f480ba810b04f40df952f0a520d840f8839711020fb417988eb06a23bac5638ac508ae11644038a4d0db6018c4c7808487db091413d81dc810b289409e82f304d606c4301868f0d22289c277857513320214194c00b02ed09ae33b803f04d50bce37486ed036219dc135d1630cfe0ca205dd52f0a5208140f88141052a3aa44008115072e02ec1358ac515923624787923f11a109ae74088eb0de61bc417940bb9d52200408a875d2a5e14a4404880706c207c423f837911da2dcc2dc8ac7158a2b2422c8ec31c9e293478785e10db6186c031887912ee263c5128939062e020c1ea917d05ce0fb43fa8859027a09ac7dd88bf0e3215d405d869487db15bc2c380b102ee048434a86490d250f461aa845f1fd10e5e3ae820505ee0de41a7845f2add0d3e102861f061e134c99d81df00ed0c3ea749213006e134429583ea85ef13f42cc92130d350bce7548809100e022437c89c70bc20d1422c84c710f10b564408763016e1fd427e84f109a60de401b933b00b1088641e841083a717342e780f507a1058e3b188590ce904fe3fa887d09a601da093c1d30df2257c0ba868d0fae289a026c03f1c7100ae3bb877f0ea60bdc0154005857e01340029002802b1ae43084005857e0fa400b8127022a01340ed817b06c20b541ad80050396227c49382af02c6062409f8677036220e410281bf036e118400a8529017e285c52182210e8e179c4478b5b0e62012409e8aa70ac908863748727151a228c3e6813c827f0d6c44f8839124e0abc0e582050ffe1434449874b00ee4cec0f685f3111e168442384b31b920b0c9938221027e19ec289813d0bfa1d3c4bd4163840a249c33e83f917ce01dc0f6816285ab0fa400b82bf024e01341ad85050642249c102889f0cfa0abc1fc8839215601da097c0ff200500161ad8005123a04ba15fc1db0baa05ea15aca7305690af65638ac5194a0ad66c482b50efd06ce3828551086a199413d9162809b013415e82050cee06ca15ec2bd114e013442e82ed024e075c0bd81150ffe076c00b83e9037e0a5c1558ac5040a19dc16a843f057e0bcc282830f10721e142da84ff2ade0d542e9837911de14a4346946e861f10fc33b82051eca1d0c32180370dd20d3c13f88ef085211fc7bf80f485e7229c3bb8069197a1adc55d8f6529a6233c01b852908960d3c1bc84d685ab013433b8205114e17e409381d7022a062419085fd00d2144c35b874307d6174415f42bd809a2174176812702f604540ed801707d20af2168c2f3006d0af60eb82050cee06cc0df829705aa0624306843f05a20af2179d34308050b463ff82eb00ea0d5418784d70ba60de429480bf08a2534ca378b37158a29bc55c8e8119b6))) (q (q (ReplayFast.packedGroup 6 0x6dc42281b10bf60bb40df81f11f6e082411c801501ae18bc2cf8a35147628fc3ff880d101636f45008cbd13a6157429d8cef15be1ae437688a90ea61a4434783a122f2052200acfb7207e21142fd8927040a0ffc99a815f021e04a401b80150c5628d451d8dbd197a00c489387ff0ab9005635b80148b1b21143e68417057a09aa2aec16305a2154c07d8e8709a232b20eec4750aba06fc08a817b031205540738763108a06dc0ee800503b634f410489270f9a0af46da8e6922c61ffc38d833683bb11d40db817b022a06fc7db81dd041214a41f8902506c611444538ec88aff0494104456d87d613c41df425d89e218a20eec8450ec63edc548887d22c6097414381dc8abb11d42ae81bf022a05ec0c481550362076c49388450ada08241ad87cd1b6a228c80183210be6080c26e871f0a51137623084dc8adb34f40db455d822a05ec0c481550362039c2fd812504120fc457d81b6824b249c1ad83fd09f604922adc18b0c262b7430f452d86f200dc0fe84da80ff2b1403f4519822a062419094c885f31bb417c44fb83fa127426f44dd86f21372186c3fd025a0c320ffc40b03fe03f40b444ed8a4a03da275ca3907c1113e3ae81ab09fa16621b4ca391945028e8b1844f0146196a0fdc7b903f5073e87d929121020da424281ce898f13c40b843498692160c0c5803689831bd45cb8d4c897f132427884b50a0512de497817089231d8c69a88b5018b153c062448f8fae1dda241c4830c5d122e00482132521120e40180e111fd01fe1de86ed074e01ac193847f12b2380c03f4477823600c2208c43f0cde183414f419b9a8a066c654873e82cb1cdc4bb86f90242059210cc26d0431087e7dd821f149d0dfe3ae885706fe0fec3fb8331242a13eca3584112291066e2fe8d45033503ce0e080f3076d066e526862d03360b3a231c59d09a1113e3b19163050e3a1c3de8661272203aa21dc52b134510a60c5852b0b0509ce37885c30d1d09c626485130cc9084e10982728423084413844219166108220cca731a8a293c8748cee837722cc0dd80fa88230704429918e8803061403b43c38a5600da1e0c4c907d50efe268866887770deca0283e6872b0d9428c439386c622fc49489bd089e186a197c75912d50c7e2ec8584863305ac49e4317801a13ac462430b8cca199c2a785a52a2d0c26269814b002f005c0c591b286031d6c79942f38a2612ec91183ea85e340c455b42eb8b561c8a16ac57f0d310b0e1978076857f18349f042b58c1a0424111827984f2165a117c2050cfa0fe20fcc493040a35ac33e84ed07f20d6493e947483cf0a1c2cb41af8be600841c1906519ba0b9c0d784610bb62c7c3a341e58042419466e80730b09030603b9367076a068c06041d38a02187c9b08359102e08bc270418d91621dac3b48e7a82eb1cd42d383ba82e7134c3fd416f84a22cec533408382960fac0f38f3880bb016c642403d88ba058c4408379006e062c7784017830a0b44832818c800b020c02e81b1007a076c0bd8361000a0afc00b83e904b605bc35b861f0a1e13fc1858301031217ec0b984a30e9a1fec650946b042e444408a41738a0a4444190416f807a0fa400b82bf04b6081404180cf03960c7c0df817b02de4cec29480bf14fe290c50b8005036e249c176805d0362219c0a081db052a05cc6da86a1027a045429f8dd10e9e300c1e184b1078a1bdc32a4173807a0fa400b82bf04b6081404180cf03960c7c0df817b02de4cec29480bf158a4bc423f8927000a0bb4419833b11e200dc37481e50e8a2d3c3a383c70172221ca3581730e9a085c3c9811482e720cc01e83e9002e0afc12d82050106033c0e5831f037e05ec0b7933b0a5202fc53f81b700ba06c40ed836102e6211409e41738a7e3e4c1e187ac82df249c28093fd0c220de2041c083021711d40df4083810614a400b82bf007a0d6c1f4810b027a1f340e5814506f1042e0418529000a00f42f681db00ba00f442382ed03621bb4040408380ba06c40ed817b007a211c17686ed004d017601e8847002e00f41ad81db02f60d8400282bf07d20bb423a81bf056a04f412d81cb089611fc085811503a650bc2fa85f3267614a405f89d700ba0b4428984c90aaa14b202ec1b70e9e05ec29480bf14fe12c44eb847f0c8a0d840f8814102ea07e44f789f113e632945138a49157e39dc2fe818902de020c420805c82df1824322814102de05cc0e286f3006e0ccc3fc856f24421a4c35b85c482e7130437a92d312f204820b7c17302de1a2c37c88d5101a17820fcc17b0a5202fc53f84b113ae07c4141953702e60b3402e87f91082161437a84e312f2130409092d282eb182c0ba944083a719dc0e5825b06b646cc42488f30e12125c0fc866b25be4ff458a8b25110e0b0a085c6770396249c10282b506b61f4c35081d3141605148d988f3007e07e433585a102161552168c4f10ed21fd2137c48b108209bc46f41d38fa6074a15ec7671e3d0ad63e6835b040a096c49381cb25c6051442888f30e1219e2158d40711f50aae05f92d484f71324231403d88ea00f20d9c16309a64c240a583eb03ce0b420d5c2df29460de42ae8384824f13f41bc40ad93f601743aa871880bb27ec3d387a504de254a01ec85d037e075c0ed817b06c207c400282bf002e0bb4102805d106620d441e883b027a) (ReplayFast.packedGroup 6 0x8644eb8a7f0821098e0bd810b03e214a4131836316062ae45598233144e34cc1c9c6090725100e08a813d0e9e042c40081d7101620340f888cb0d7a0d242e484030a5200cc0ed836104de0e6c10482f102aa105c10c868713ae2b146f0911f0df1105e4568a03149e277c6628411958a447c42f86ea88071d3c05f8a7f158a217c5c5879115e61be2184c9270cde183427f851306121d142c184cb0ccd0d161b18d75117e1cb46e34225938608944398fd30689089641e8221044a12341e643cb85ca100c278871a874f09fc42d849505ca3f3a06ac12503b6035494840f986f6444c1be92cc80b31d8c9db80f90f8610d4232939506f201621d2c4750c6d0b1623a82c4874311d42c5439188ea4db21c7c47519a10d4623a8350871711d4641438988ea1e1214bc475052d064e23a8192869711d459f433788ea11f2184c60d0612005c1bc84f5066d0d26406834a861713fc1c4834909e2134c172830a871312ec27f83ea80670bcc337860d181246cc05b80328303249c0c0403385e619bc3068c0908f209f401980da824f12ec00b8309024e052a1c2c4ff124e19bc15785130e8a1d045a782030be637a42aa8b7b0c850c26184801726760e1422182df070601dc2788569029508661b0874f0c36196445f89bf04660862184c57b102a0c221a1c01708863dac1bc85b3066f13f40b8430b8706434a0c0d42f11f617d4172818085e719bc80186dd04061184090889285e3249c17842578cde0dec1be825685e30394117933a84cb00541ad83fd04ca0af49928b1b045a2aac95c8cec857b19bc784803f1db6477a157c66f04e10a7606d827d924e46cc44d889d0be600a2136c4ff05e5035612f80d483c7058c51c8e030c3a06ec2ae81e30cb5095e01f8f0882af11d427c80150ec633440ab936d09220a4c18593cb055e01da0abc43f0ec622040ab87f7007e104416f8c0682631c5420b8383007e00dc333813105ce5012120cc8b1a76121467588ee843f058c6e741d5890a4a4466d824104ad06fe27887fc834b19bc3e68715108a0d0c20b82bd272a00fc098866682ff36f469d86030dda46046d783a7064e0f2a096c059006d0486493952b007d023e295817e80f7172c1e540698be6015e10184dc80ab1f343ff884525c500a61a98036802b11d400a811500520a5c0eb8475037e062406786b9027a1d3c400817b00d2233455c8ca51eba36ac2728475037e033c74f8188805300a423a8005022a06fc00a81d7100206240bd8055157232947ae8057114e0c843bb4057831204540db832100f5015623a81bf10024bac047402997a204540c4801503ae015c4eb8a95158a11d417681bf100205ec0f8802903b60d8489d8e81029203a40908ab9194a3d7409685e1095e180402a412d88ae08ec5294121853a39e42f040e98df208842e08ac2805311d40df817b100200a40f8808f15723d744e680e90a520cdc67a80d701ce055409084e50ae23a5c0d840e988ea06fc6a080e90412112ca4c41218d821afc4e68f5d194a200467a920d09ca1894241877c811f11d40df880129a6233c294844b01d100a62fe86b925d6417455c8ca51eba0154315851109ca294c3bc84570ea600a202bc475022a06fc00a81d7031205ec0f88d891cf2200446680ab14e6188c6dd8d4500ae023c241411f8bfa087a074ca9109a23ec417382f1281d02e611980528093249c1028ec5266a047c81f4041a6ea15c408783cf03b500b61b183610a52197c0ed401588ea045400a813d0e9e06240bd81b706420104423802d07d2001499885f90bf617f40d88513163a05541f88209124e0d6c27d91cf2366012440b88150d3628e464140498a2650bc1688133074900b623a813d0e9e06fc0f8886705da012430085ff017203a41198719024208ec01686bf0c35048622c86c1147903a687a8cee817311d443381f1037e0bb402485fd0bf606c428985ff0c0217e4073862502aa02e487181db24e2039c074880d101617840148977197609b44eb8e6d079a075409040498e9e1064658812d140a25ec87b8a1714fe1afc538880d01c212c46778233009101063a78189034a01040eec84705d90696455838907163552020c74f031222ac20c8a7f0962285c1b081db06c614a443381a515f624ac6aa82090ffe08b424981cb0081069623a836706ca22ac3a78189037e07c40748391071e063c8df86bf15720a74024402d8c021fbc01685c90c663544833414988b21b040748f8a828b115c11d9272825b116436080e91321015e5398d451b1232ec527829d01560d9c01692770c5d012603185c914661c1c2f7850b0a72158a00bc1852006005a020c92706b60ff427d9325236609f4234942e802b211c0c4817b03ba00541908041000a076c1b080490b1a0822024c475036e19dc0bd8115037e01242fc88a70bfa3b242898451061614a2024c3a104722bec0d287530ea2164a020c12d1b3100560c481b105da05ec08a81dd036e0c8400a800503b60d840a4820908ea1f340bd8361108a06fc493820506b610540e580e51ff205142e988a306f2015c2f38529009202fc4eb8a17079a159412f85330081052623a8321036e06242fd8115037e2bec0a487530ea20e842c9c0291016186402a43a18472203422b8f46829311d40db8115031217ec0df8e651d92232c28c401588ea)) (q (ReplayFast.packedGroup 6 0xff451c8d6b264a0f9426c84fb02724c9a003c4931db9000e00181b105da05ec08a810b03e20054310803303ae0a5c4008763028a002403d8603000e082411c927308b2008c0ed836101c6135416287530ea21aec2f085c900c6020447f8a0d158e046c65289cd1d863e541cf83cf020a123406e4023821604540eb8801000e082411c92730896107c3b181f109260dec9db844102d60b7c15b807d22ea0554011858f069601dc0be865a8047200493984590c0605142f085c90c3602e48a088ff02260364011839e8173180c376880111520e543bc8a7114e634ec6de8a01152a0834035832701d20c5c95f4007821604540eb8801028a1d8c00381f1052a35040ed8361058a1aec35e85e1134e02045638ac9194a3b0c7878224810346047c4822080f71d8c25d84ff0852166c1e580368013042c08a817b05da000c01981d7100205140038297036207c400a852904aa0d8ca6980bf08a2002455c8ab313ae2b149398ca51a660834931823300f6076c034860300d6289c3ca87d7137629da034c4bb09fe166c034407ba2760752034ca3903c60e44701861d255a06ea019c1b102f60454085801510ce00cc3ce8763108a020437680b901aa14a443e931100d2082481f8239036e49cc225812703b601ec35d851518ed01ee30184d506c2042c11c927308b205140f885e10b92270c47f811b00f629c44d689c9219e49441cf85050096035c14d815480f7180c3768d3b1b7a46041938f8900f6195a093c1b70f3a249c43381b109260dec0fc93b702aa0094025817f07ce26b47084069908a249c1ad87cd1b6a228c034900281ab05ec0858451004e29bc0ed80870afd02e64228763124e06c408a810b03e21ffc02a82090472100c29488810fea23ec8a4833f108a1e744338fed04be0a840bf89ac810305ec08a810b002a043429480bf08a2275c0409273045a08e410487cd01a902064228763022a042c3ff80550fee08241668b2b010e27246999536806706c40bd81150216005409e874f006602e4294810d0dda180c04086bb119a44d455c8591286d02060d88015022a05ec09e8033017214a40868603021605143a781f10102082411c8ea709aa49cc53884591a7633cc6de8a050c3601ac5568b8b072a25642a092be810306c400a811502f6249c09e8033017214a408686ed021605140f882f106b602040aa9003032e080c230821909c20ff40ed410d89fe049a05cc10b028a1d3c0f88363017e11449378a7f158a49cc55c8ab32a862e2c1198ca5144e34cc3bb86050c0e06dc28a8719137a05b48d34033822a04f43a78867036205ec08580150ffe203440580330dda180c05c810d0102082411c81311452293c1a3833d1492076c22584070d2104c610482390362180c376810b03e20d841b2836703b604c41ca861b08b22ff455c8ab3139a46fc50084e71d5502060d88603022a1d3c1ad81b71e4a020441981db09260602086c1b10c061bb4085880b101a04f43a781f111961af41a4861b134e043410482390736076c09883951df622b2098c209027a249c0d881f10a8206dc81f8adf03f229c445d8154821b107c0d886030dda1d3c0f8829505e205540db8219193214fc792832504223ada05cc6030dda1d3c0bd810b03e214a4131836321661af4934883f0f2100ce0858115101620343a7817b002a188427f81270a520d8c05f8a7f158a550c5c580b9041208e45958087160627244778033140a191c3d440b9822a042c0bd801509fe049c29480bf14fe2b145c5874f2a86285c405880d0ffe18841ad81b71bae14fc41987a9285e179c01992db160500ce085817b0a5211441b181f10f1a3f9c0cf89c91a6628148f082830c0a181c107848900a5000e00a866f0c1a0bb40bd8115021607c400181450066075c14b843f017208ec20f83790262082411c927308963ec408681db06c2038c0ab8459119a2ae455d8ab3194a27347618f0f1a7628043bc90cf073e44ec45380e9028e17842c8912c82af107c05c866f0d761af432c85c90c3626fc169815711fe02c4075871482af0d8411c877909aa29ec45f826112c904c600a843f0cde18341d38131007e19943d981568477075c176817b021614a412a94d309f22acc12081da817319bc136403380060054337860d02f604544938309047614a41798033087e06943b18845082100ce08a823b0a52042c0a2813d00661d3c0ed836104de0d144668d7515722acc3058609194a3b0c7278d3b0ef244ec42f80b8868b14a408581f10d6e1aec35e83450432055211dc60d021607c4228823b24e604f411c81a504110d16493822f169e4cec090423b8e9e0d8c05f845124de29fc562927315722acc42f8b8b047608cc6528a271a660d14a5a839280070054337860d02f6045408581f10ffe20040eb89270612000c21f81a50ec6211410484030a52104644081e500b621f401f88fb00b24c442668744880708e405f8b03010e26bc56286bd11de23b466d83490de644c437c4003802a042c08a880103ae0c24405880d0ffe05ec0f88621027a1d3c20182630066076c1b0826f08222ae455989cd1d86393c5138d3b10be182c304913b0dd6014c2e4823315c6000a208c03303b6249c20f813d022a042c0f88bfd11a2112c090821902aa0bc45a78be701b60d6430a42198b9209bc1b0874f082e) (ReplayFast.packedGroup 6 0x45402b800507d201240bd815507e20824085805707d200140248015006614a405f8a7f009e018a036c4550d7a2342031c92706b613ec8d982bd0a662c6c6e8825f04ca0b0465e8aab1576334c3fc4057908e0bb40778063011e01b402b810b02f605540c481b1121a076a02bc13f00ae02e40b6812c81e30494493820507fe4cd40788099093a04a427d84db254e0d640de83d3066d03c63e2875b10a200dc3de92030be60a1c2a6889b299a378c07892a682773f8c01840ef817204ec02b406380ae02e4414808f124e03bc0fe8063027604fc2ef8497267617c209fc0b903aa015a09dc1250259018e03181d481df02e402b87c5026103663ad8a8723ae22d40a890da81a3129c585408f80ae02e404781f90bbe04b2047c08f124e1f14351875b006e2e143548e2b237a0e0486d408f924e1f14351875b105218340478851006e189c7a287bd06a646f419580ef03c20e2a047c66f0c1a249c3e2875b03fa1c243a28667262203440f48e8880af04f4176817b03e2042c047841f00da02e409d81b10dda180c02b81890d7206dc29f8a8d1d16290c5238509149a3314347856f265a066c3ae8811038a46cc3fa407d905e23aa02bc06d027606c430182ed0dda04f404780b910ce06dc29f806302aa1fa45218a47149a364c7038cc500ae07142ef84970412263402591d300fa076c282856b06f61d7440887990d2e0c641004057836e0bb409e81b100c61fa45238e0702aa14fc30180d9041226348e981db0a0a0dec249875d1022015c3cc84ad0401018e178820f207e018a09dc927027a0bb40bd810b011e01b405c8867036e04ec0c486b9027e05540738e9f146a28ec51f8cf31402364c70389870eba20447b08183007e07140fe85df092e07dc3a38209074a012c0a6810f03de05ac0be8193059e472c03b86f10ade538c03e92130a66140c0c34183940217f449381f102161d74408813100ae46cc3e985b9010206bc02d87f5041211849db856f0b0e09240ed91cb0162071c1b088fc827f06242fe802d027e293c3a688111ec200d424b81e2827f275c016865f02da076c1048cb708fe078c09f413b8172023c0c5813a811b025c09a84a7011904ee337860d027501f629a804b04ce48c43d5406383fa249c031822f030601f2107c9270cfa018c1788205045e40fc99d807d1c1e209c1ac82b1006d07de24b81fd124e17d4445933b00b6136ca3a81e083c71c240fe89270cee04ac96f874503de17d40da83a083171c240fe89270cde0fe43a28aed1f9904fe01a809b00ad04ee340813a80af46cc493803706f20d4c02b8de3030104ee33789270eba20440908131027646cc7b08741113223ea047c529021605ec05f8a43027a0bb4047806d017206dc09f81fd124e042c05f89d706c604f4176870903ee062c33b92df0256078c3a285f506b616841d041f78e1207f4493813d05da18343378c0907f21d140ed86dd217a08243ae8472811f14a405c806d02f606dc08580bf1486275c1b1813d05da023c0c4865d0362062c0f187d30261078e104903f217a3b140ed418b8312042c85d8154811f01b40bd81b7021602fc521813d05da023c09fc7e90361023e49380b900da023c09dc6dd1bc64c44493875d236606b42f994d5006d034636e8ce0811f1834337863b24ba192c2938585006e1d7440894e880db02e4047820f027e034403681e303fa14ac24b818b0ab607bc1c1837b0275078e49387c510a2078c10181f680db249c09f87c50eb608140f1806d0a02060c30f406d831614ac15d83c7111601b20f1c9270f8a21440f181f79bc6226c44e85f51235078e493850f08c218442f2416d924e096499d80e481a3249c09f8829097613fc0f1816d06024cec214837910a200dc068835303c2136209fc7c50eb613247028211097207dc214850f108a204409f41f78f8a1d6c0fb833484231f14108875b1c0a132428991bd006e062c21481710a1e187ca358de32139084626484ff0cde46d431d420f811e07e60ea80b883c713fc25d89270f8a08145a780ef084a1c94308852b2212154c10d8e4083ab1f1418288111416103a047c08f0172049e3ae8811002e0bdc1bc8127127a46cc26884290a0206ee227861e811f0bb404781bb0a51067e49387d306b6067a0ddc0b910221d740bd8927021602fc56281bb11da20cc35087f70fea2b3ca3587988377249c242808703b608243e9835b07fa067e27d813082af02fc56289d706c61214155913b1fde257a086c4c90a26166c1f58b1b09e219b409a954f0265023e27f80b909760e14493810d0a52042c0bd813d036e06c405f853f142e023c408859b02ae20443ae8209036e13fc25d815523a61414320879923922b3c21d858282db13fc25d85f30a3a3ffc1f58de309e617720abc67d169e109431e852b2a9e03d2047c7d304b213fc25d875d0262023c2394145924e184451c84de8263204413e412d860a2b3c88340119a8a1ae472f8010824f005c49e87f70fea04fc16882e509fa1184096411387fa124c07c9475247a0aca06ec01702e213c427e8383052103663e9881101b217341c140d98fa620446ae85cf021103561bd916e8173211c001408190fa165203ed311040a08bc99d80770856500c50f40638926081411783ff14b900ce12b849301f2152c1d640238136212447d400986b6)))) (q (q (q (ReplayFast.packedGroup 6 0x55c0ed400780120bb40eb817b03e2042c14b813d106a00640c4802d036217ec0578529000e40b437686b9158a01f41a88a4d0eba1ffc403880908b21a3c05585c90ade076c510951d06c216e47dd8574800f05ec00481d705da00640c4802d015e14a409e8297036206dc0eb81890bf63c1437b805f0a7e20d40f8810b00220824047800703b60d8413480e30f561be453f8d8901dd023e28080b8802306dc0eb8189036217ec78286e90216023c0a981a30c3e02e4008807703b6080c15c938681731d7440d84d305ee0c3a003d33b00220b7c003401fa04e463400f80c71ed603b2057c1b1027a07c40858363017e1144562808724c6083417d8ab9139a0b641ce87550eae0384029402d80320624176800903ae04f441a829702f602bc0168209036e02b405c810b0bfa0bb441a81f106c209a407181491ade3b343aa8757091a03c437886f900a603bc070890681e3042c35c82ed106a07c4475835100fa2b1c22b88071c9e17249e886ea817306dc20f818905da042c0ed865f0156055437886f301ce012c74f8a35147634ec6c988ed235e2562056c5130eba02b403a8599103a13c427e837901e102ae08586b905da23ac1a88ac5089629349db816b059d00b605780190012075c09e829702f600b40c4815501ce0a54176883503e2042c0a980ad0bfa1ae40db862d146a28ec51f8f5d1a7633cc7878987157223ac476864d015603bc80f86e90de611fc4ca89c30df2112c7d881f3025a0c8c8b1855f0f5502b626485130c3e09ec34f402d852a02bc3228019031200240eb813d052e05ec0a080cd005a076c0db808f02160524176883503e217f435c80b90de21bcc0568ac7158a27347618e4f144e36247dd89fb1cf24bac0b2830719c902b641a8e810dea1be40778ab91eba393c65480ac8173042c35c85fd02920bb441a81f111d60d4403e8ac7158a115c40389cd144e186c1838ce5023d02be00c818905da00240eb813d106a05ec08582550a5202fc1558ac503b623ac47680cd07fa1ba423f8155056609dc073916302d21adc35c804189e20faa00cc2ed00120a5c02081b1015e014410480b902aa02bc176800903ae04f441a817b036e53ac21b801903b612ec3748493061502e600481d7027a08240d880b9036e03d68168ac71c9e20d429f83db0f56043c12f82691fea076a028c1b1015e002414b82ed03ae04f441a81b700a210dc25d84ff00321ba42c1818523921904293815300ed014609e81b105da19f429f8835011e054c81683db26222b1c08784251c9e4dd407a87ab048a0142057c2ed0012075c09e883502f6042c12a8529052a02fc15581b714fe2b1429f8d9f010e498c10683d88083002414b813d05da19bc30681830d02010410481870c1a19bc00481d7106a05ec06a80ff03b64c441b080ae830f00240eb813d0082082430682970cde060c34082ed106a05ec016865f0d06076c057c2691d9a11fc05740418306002414b82ed03ae04f441a817b0066076c1b080410c1a19bc34080ff2622054e40e83d081ff18343378d0524ba47241c19027088e424c16f8eca808300cc0ed860d0cde1a0410284150d0603fc1aa824f083611fc1bc803f11da3b34563825f1d860b04020815327ea19ac16d854b01e9060e306866f00120a5c17681d7027a20d40bd810b04aa14a405f82ab158a076c47588ed019a0ff4374847f1e120acc2a58525053e18fa02cd33300b10606230933b194233c42938b3282db124c31a830082d30d8c27b401d803a12420b0c48915e5054633e820507fe0bf40a78681050e04220a6c3ff040a2b341e982fd029e4cec1438501299a134416a40a98f921d6c140841d015242c458b83a92292009497a852b02e104fe3e4846d07da1c94988881d0b8d032e1409305083a0136908865a803b19dc102843f0c1a1a0c340903f06f2013403882d7012e111400e819101960582097c0391b3104b617a82ef10f1049627890a881ff19bc3068205082a55bc34140f188be06ac7d883be81df448473c80ab0bc103b6214859b006d03963ae82fd08c2117c67882f7069d02e625d84ff2a4e1c92057c071103a0b82047c415040a0e5c40e8cf10c3e11840ef40878dee122447740578d7223345598a010d21004620094748013002402b8005024a082400880638b5205ea008c057000a0024092892707d203c41028015266a19f4117903f02d202bc07f8851006e01dc2f98359035a1d2c41c889e8013211c02b800507d205ec008815507e208240cf817b00ae00440aa83f10412018c09e82ed036e045402b83e9124e00141ad84fb036205ec08591b3001202fc2948493017220540c040098a7e00544938057000a290c53f87e91ba212ec27f825f0b360022008c0630362015c1f4800501ca023c81f80ed027a06dc17681890bf614fc02b800507d2023c1138927040a4cd4104817b102200445218ac523da194c32e86e9021e049c95385291f96021c47688330fea13f401b8a3903dd00460f8810b10ce02fc00881270a5103b64938205266a19f411780af02d200dc07f85f3280e378c27440e5840a023c02b800507d2005433e903f01b602bc0b4812f04f902e6249896e811f249c1ad8057000a072c0728205147203b42f987d3002a19f4a03874b107250ba031c17b00ae00141f4804902aa0fc4104819f027a) (ReplayFast.packedGroup 6 0x74c3a2400f80020fd400740118002044449383f509f61ffc8d988a0801f074c086400d924e0004306866f1bba30240068a3909361c1432592d716461b641239422801b000408883f50c1a19bc6ee90b5140e01d41498b23067200fa005c001049a090c98882c2801300041ad8313081219bc306896706be348c2fa86d9052606e40fe864b285e4a749924007800210240c6835b116a414c0e081a909e21cd42169324800b00041b991cf209a0244a1a4003870e00060058bd10016000c00282ed000e06c4000800900c60824982841d015220cc950861c8013000400381b10012002c0018005019609540a8814d004e0622000c00703620024176800b000600140eb817b0216005408a8801001a055403182091a8214a40db80bf29a604145218ac51572498c03486ed0c0600c48ff851b0001003600a80090006001400583e902820814006825505fa0f4c0a78acd26760a1ca6685210af204243b28fd8801b042c00481d7022a200400381b105da002c0018005077a05ec14a8d4107e614a40db89e1017e04145629263010e1baa003c00b00060014006812f0072001a006c2ed0006001400583e902f6042c00a866f0c1a10fc6048a3907c200dc458837b01f60a24294854f07ca02fc3328ac50cc5002e0018005050a003409e80030012075c0bd810b05da002c0aa80630412003c0d88051031217ec0db84370032004429440198a8620d41b180bf1cfe290c53f8ac50eaa1d5c7fb92630001003e001800b00c608240aa813d0012075c1768835001a00141f4817b03e2042c0db801909260dec06880f9222600cc0a78277056616e4087818904be458c27180e7015a1ae474f905d00fa044c51a8a3f101205ac0c88cf31402472c4b081970f4e1d5c0074019801a04f400481d705da20d4001800b00c608240db8155000a0fa40bd810b0a52060c05f84510312285c54a8ac501ce23b4931847f09120acc3af83a303ae0bb441a88eb0c8a24b42e0853d0846158c3ff8505097d002e00482ed001a04f4001800503ae08140db800b03620064104825501ea039200cc13d036e002c0d8853f0012075c0a082ed106a000c00283bd02f607c4085829500a20fcc0c489e313d217ec07785431e0a2ae455986f71c9e34ec9218088801700240018005019a002a006c003000a002414282968017197c12a400780c60822001c85d00120bb40eb817b03e2042c003879d00061db43ad8019003e107c00e81b10dda00340c4802703b60d84005814900ad009e17680090216075c37686030eb605ec1bd80ab106620ec0338a4300fd003600c82ed003a009c00f8003000e0134085817b036246045628d8917fa00240eb9121149a2b1c6ed81b70dda180c20f879d010a076c1b0801b144e05540068eeb0d1e1ffc2b7859924264c44016400d8c061db40f8810b0d6e1aec01685c9040e26244cd800d0a6e13bc32b8697023a05da042c49302da0364180865b0f6a042417383ba809b009c0018007207e06dc00c82ed003a06c437686030412007c3ad800903ae05ec0858833107a20ec0b6818103b60d848b39311009a05540258119003643c42b98a43149612346c489df0dd62ff44c981c8809b00b405b902719e2500c215402d82121c9200ec027003e006400180070012075c0bd804d003a062408582ed036e082435c807d083e1d6c3b681f1005a076c1b080e30292015c37886f30df203bc2f08abb1e1e47da03ec8070bd63aa202bc6b90bfa1e7403e88eb100e20245638ac50cb21b6c5138a4d00ce263c167868f0cb613bc0e2832912d500b61bd8493005a02ac32d86e9026a07ec9dd404d85da002400380030032007c0db8645004e082420f875b0eda1e740eb817b03e2042c419883d107600740c485fd005a076c1b08149001623a437982210dd60224077899315722acc4c08ec3144e34ec1e6826112d6193c00682490ee9002e1b081490d7217f441d883d1066019c4eb8ac522760884044814701de2ae45598a2714020b3c347817709de002c4b5402d821600740c486b90bfa1d6c097849302aa41d4073905d0c5a1ffc7ae805b1572476c02c401d81aa19bc306801c804f007c00c80030eda001c00482ed03ae05ec6a081db004e06c430186ed005a46045638ddb00360554026813f0311013620a860306c246045638a271bb63d7437681f102161ae403e91ed0ffe151c05d402d83621bb43018295083e1e7400481d702f6042c419883d107600b404287ff027e062402b813720ba07440e68220805b06c4376860306c2055408c801b199e0be4525848d13be022473689ab0425009e0bd8007003e0064001800903ae35040ed83610f920a5408583a707da00fc8b1826b0b4605540c485fd0292039c74f905d146a28fc4038a0513a60c1c1cf401f8032000c003800905da05ec08582550a5202fc562801f03621bb48c0802710664c140ed401f821602fc4eb87c90eb600e40ed82ab07924a4200cc003000e006403d808f2676007c17b821f06f206ec307401f811e4cec40e8cf10c3e080c0c281c303be007a00cc0190362000c003879d00120bb40eb817b02160954294829506c602fc4eb8ac5010e498c10680890dc226ac4c7802d03b6009c840848b039e1924a1f402da60a1074140804d01510066001800700120bb40bd810b0c8a02b412a85290072)) (q (ReplayFast.packedGroup 6 0x31600081530c1a19bc07b93110db211bca6780c5046902be000867704a2066410280af00ea206c3cc85ab0b62148c21c874301e600fc17180c8815f00049b080af1166493a057c00104a24d849279227038233c403b847b096a52f43c384b280df000428984c900ae4d84a3f924f208601bc0574153842a0002022c04507f504060008101044603d600080930ec603940fa84310ad2020a061c53104ba03d2055c001124e0d6c3e683130396096c9b085f5156a16b442881ed0575026680180aa809300041b98049001a054c0ab8099109e154438286271d0e458c061810c82af00041b984ea82a71f341ad830c802700040498012828b46cc80188a0827300041b981f50db20cb415a800d06b6249c27d81450e5604e47b886a5006d04e609c802525ea531c14683c681ff0004189835306b2053430f80ff15420aea0a8c001029e02141b9892706a60d640a6861f00ee0d7406c84cd006e13cc97b83c6829f00040888927040a4cd40a687470a02187c9b083590415053628e83c2801700049b08967245a4bc419d87b6801300040a3835b124e18343378ddd0016002499292f12032372401081fd07f208d20a3c0010cee08140e5825b028e07b425993610bea1b5428641498992249c33784ff055e192c6f4863a828f00042eb825a827f000449381d30b3501be26484f1163601ba09ac17107d606d483141238002070427888b106b6048c0df87f515a64d8c199881507162234164413180024b3421e40f98002102422640a380020dcc05184f901d50296000892707ea074c07c40138f9a0d6c186801280830004101850f08e2102c9b381ff014a22cc0e08729008101160008cf108e21d6c3e48045032904be00084c90a2616f4663812f038219b427884b6825f00042648cc70cee09c2096c37f0001047e000866f090d024600088530f261e6452d919d2622190431d809114be0ebc1d88581023d0496000840b0cfa141a06ac0d50002190431e878f0a4a286208fc73b0731035600084bb0b4e13c457740c78ffe031a04bc00102261f143ad8913081a035404b40fb8002044c3e2875b22c6331c22440cd80020fd4066849d09b503e607c80fa819b00043e2875b0f264d847228523099e213c0668850822700043e2875b07f60654128846b244e378a04bc28b012e0dac715408f800220a49b087c501c201dc0818377011d034600083f506e616742688d67288a00942c1852b01a1043600083f506e60f8c6b3866d093a44f207fc001124e102c105820506a60d6430884db006e07a4295815f057603f456b40fb80020dcc1fa8111057614ac28e8e1c81f30004289892709920dcc1fa81110e8e07f442880f907c2281c27991d481f34e8c1ee401380020a8c00940cb8002024c1b986e506fa07d442c80750afa1fe410e82e91bde032a051c0010ec60fd42ce80a3261e359c1f0813310b239a207bc0010c1a19bc6ee800b087e102415f863b009e0bac7b2803704fe4f22055c00107ea0dcc8398845124e0c4c08881e7295e06b4a1a82e900ee02442c087f88143000405580a10db24d82050c001108a249c33780ab26220d640d6942b0e4202842a78f0881570004055860d108a1d8c337843f1a0a18ec91087f906621f0c232924b012216ac7b29342815718340d240838002070427880ab08e2020a07ac00109921d8c38b40f18002211425d80f101ea2054801881726c2040c2b4859b0c82249c8c1820320d200841748eed213d03d6000876301ca1fdc1688f010382519408182dd012103c6000884501260e32071c00107ea0dcc071816306d103be25d8d7b0001039e00083f508c63aca072c4bb0ec601d42bd81b281c700041fa837302c628e421e90b5288a0f840128287006e134402181eb098d001625d800481c300043ad8f2a81b3249c0fe852b06b90356426916881a349d446c40cd808610f2065c00107ee09e2063c5fd086502fe00088110eba0b443fa81c1116a1344a358852817b353c00040bb89921d7401c40b98a0209ea057c5130992169c0b8850f020e4ab47b1407380020814205867702cd015e280807300ad02ae00084f102e9015e3ae805709a6022c678951c8117026428e808b078d01c6000807300e2080c23880c080530004493837307ea04448398de31502149c36c8a5b10a619042db8275012215e43cc8a390762136c26c81fd0051023e00084bb09fe02a40478de3005a190413a80aa805b000429385250f1e00b2055c00109fe12ec3cc864114be02442fa852f073102a600084ff0976080c2388103038619041bb84ec811f00046f18e0d0b9a22c43b0827503b219043c48ce6810f000427f84bb0eba414c2cd8a8f0ab20492042c001124e0fd403982030a1e281c3088a3880ff03346cc40698002056c1fa811100924a3c0ac928922c62c4c09a8811026246cc3c7942f062a00a2033c4f101ed018e0008a8100af01d43ae8cf109a64c22028c0010c1a19bc6ee8ecb00ea2a042378253124e378c1ac851f06220704a149465045609d452f803f19c218e432587b7112d00ce000837307ea41cc019804d80021024128880f020633c40b740399e3a0002019c14315c100b60e0809128c9009e000840b0ce6141a00fc1d30001007600084bb0af6134c2d382c7076d006611880bd0ce200ba00ac0010a26249c102840b0cee) (ReplayFast.packedGroup 6 0x42c493816d040a01cc087812b25a600d44eb83531b12476c2704009800a001c09e80090362180c0db80bd041204940148155131a076a004c0510009001e00381270009001e0078833001a00140ad82090a5200240d882ed027a001c0db81db0a7e09a477e8c80801f003405f8004801b0014408875d097606cc11e852509e2089c984400982ca14a4002815b04120bb409e80bb03b60dbc134848500123b341f7801502a900260028149106602fa002c2ed027a00140078009021606c437681890d72011c08a4009800a003c0048023021607c406d8321036e06242fe86b9027a0454104874f10ce00440ed808502aa003400f818f2432202c1b68019147502160bd8121048a249c0b692df0be614b2008c19f03760234801827c801f04f4002800900460824176823102aa062c0d886030dda003c0ed898d036d003600681888013042c002813d022a0bb400481890d7202140088209000a00240c485fd0a5204f408a874f05da02740ed836f090a09a45278c8f13ae0fbc9698155021e40fc039409d821607c409e8115041206242fe86b90e9e219c03f81b70642055400f818f243239441b88a3b101600667038018802300140048011027902160d886ed008f32d40db4011821606242fe86b9022a00441b7801f831232c40db401186b6062408a8011001b39440db40098a52001409e81150e9e0bb41188155001206c430186ed001a082400781db06de12141f7926c801f04f408a81b1124e1d3c0ca819f022206d40db80db1e4a20cc023400d800a0bb400481b10dda180c118813d022a1d3c04e835b02e2249c0ca811109f606d40a24009846205542948927027a04543a782ed001a19bc30681db06de07e42428009041209a459a89db1b2633146398833200606dc06d82a7067e2272004c00d02e20022002c017000a062409e81150e9e0bb4294800f03b60dbc00f820904d202140d885fb149e29fc09187a8810b04f408a8927002a05540db8321128d007e007836f03b600140c4813d022a1d3c1768867003e06c416c85fb158e0f7c5278a15148629fc042815502323e4c091c53f036d02162fd8295028206dc29f853b17163e241e2401f924e05c400f81470992144c0b3813f0b0613c449790d0801f0014003c19f029e04440428927003e400c00780d902a20512002c01702920bb4002836f03b606c4118815509fe12ec09e81150e9e06cc0db804f1eee08240b880071162048c0418815001500160cf82310272001200ec10b03e204546dc922b0b91001e0b884bb03b614a408a81ef0af6134c40a814b000e00740b5844b14e234cc7c840c78d72031c4664109820608446f181f680570604758810902ea00ac40d816f19e106be8b181e881f31d740c0817b01f106ae0d584d1050e078207ccfb115a100f60c080f90eb60c143e28811108a0cc4661803d0fea39648048c75063d03de306866f03f203da0b7c103039900e6122875d0072128409841598ec609140c0816f007a03b4181861f02b20de2011c927048a05ec0b88022810321f4040823b0206400a0bcc1af03c905be0bd84d105ce409c7d88557156e0de205bc16f047e2a4202dc763030205e456840598ec605ec02d80b700b105360cf8048810321f402e80b706f208ec081808081bb088c7808184802f005c268817b048a053406e418b85e6062c14e402383520d6c29682032006008a122c49505ca088a0ffc6f3091a23ba015c1810ec6215c05b8ad0800307fc0004003800600aa060c0c10001090e4298000807b00f4000405d80ba0002120cb6f000108fe15a8000847b2a3c00041a18342000211dc4c5000108e685a8000846b380400042339e2e0002088c111000108c61898000845f000c4dc417982f20002115c98b0001089e8ce8000844b2a040004223893e0002110c23f0001087e1bb800082b7056c000420b8416000210dc2350001086667b8000842b109c0004213855a0002108c2750001083e21e8000841b35c40004207a3520002100cae1000107ee38680008383070400041f99bba00020fbce0d000107d659780008127024c00041f387f600020f7c1f5000107b6372800083d7562400041e99e1a00020f1c35700010786798800083bf15dc00041d9a41600020e9c54500010746a0d8000839f51fc00041cda75e00020e5d1a500010726a118000838f4d8400041c5a72e00020e1d367000106fe9478000837b399c00041bb88ce00020dcc6c5000106d683980008367414c00041ad9f5e00020d5ceb3000106a64998000834b359c000419f87ea00020cdc4710001040e081800081fb03f40004199990a00020cbc3ab000106561b9800083270ecc000418d8006116a0c3c003047906161dc800083070ed4000418186ea00020bdc45d000105de129800082eb092c000417384a200020b8c409000105be1fb800082db102c0004169800213fc25d94ba82cf144c1e040178002005c17390270ed6483c40a817282cb0004264845d06ea0d0a0b1c00126c201dc12983b3116646a42108db7007e505c1a68cf10621057e0008205055a1b143ae867703fe109c67889b68117038c27e815907220e24045869a82b3216427e8ad281ef183420240f3887e055a064c09b10b20c72061c001040a234a022c045000102e628980b880db48ac466806d0d76178205cc0b90185))) (q (q (ReplayFast.packedGroup 6 0x740ed836f003e062419080230216121408a8019052a549464086bf0d822b1c5628ca51b12000c46740238016008c05c81b08047001c00a883b107a062408a8019052a17ec28c801b0ea21d4c6528ec31bb6019432892d30dee130200fc00b097605c4080809301ea013c072810303de086c03b819705a20d540ef87b505950076002800b0ec6022c0f6401b800e042c0f88ab9158e3e2417d4019800e042c00587ff100207cc08a40158f3a002a009c10b000e04540c483211ac1003e3ae817b09323ec40d7400b90ba002a006c1330262458c18a400b800a001c00781db001a04f40db82ed106a0a5c009820904d2002c3f281b080170014003810b052e04f40db800d001e004c0a1821303b60824134903f0eba0bb441a80f70312002c2fe86b9030205ec00a819908fe3334476401782da057a00ac75d002a060c0af8106802b042c0c481b707d205b40aa81070096061411682a5135e35146c480c68027001c002810b03e2076c1768835035a05c40268529031243ec24286b9158e104c7248f5d1c9e06c422989fb015e178a007c005000e067c00681b7052e0bb409e800f0286004400984370361004e0028007021607c409e8835036e062435c807d0bfa050c0dc82090eba2c4c8b1823309c614a4666864d11da05843ca82fb14462ae455d8ab30aea393c7878a01239648948fb89288023067c0ca81b50401003e085819f032a01340f5824103a6062406b844b0a0a17f435c815d203d0036002813d052e0bb400782090286084c00881db04d2004c0d8861f010e06240fa800d09a209140764013800a003c1048011052e050c81f80ad00170014003813d03b609a41768835052e002c1f483ef02be0552008c005000e0a5c0078143042606dc176813d033e02ec0dc81b109a2187c01981890bf63c14374856d0b060fac0338062801f0014085800703e204f40db82ed106a0a5c0d6804d0a52062400781db06de43ec5638ac51bb6393c6c489fb1cf20f5c6dc92370fde186c52787550e3200440d8811b1fed004608581f1000e001414b81ad05da01340c4800f06de04f429481db21f62b1441a8ac71c9e27ec6c483d70fde015c0e792371cf236e430d8a4f0eaa1c640b884c900de144c0df8107098e02c2007c005052e05cc0d6805703910036003810b03e2076c41a852906de43ec2428ac7158a3b0c6ed8e4f1b120f541eb811d0901002e0ed852906de41e2003c1d7000b00340078927000a002c3e28007032a067c08881f500e2378c30b81fd0199003e002814d001b002c002803d03a9002e0ee810b001e004c0d8800d03b6001c0c4800b0d7217f408a86ed036e0c8490c8e8b146a3d7429b8dbd14022ae400d911908ee1a4446a8155021e112c0ce816d040a004444f92a704120d6406b80fd0b3e01dc2c78874802700145e8810b022a001c0c4800b0d7200141909219147632f400681b71eba2ae446a844b002208243bb8751042e1d343bf8237147e261c7038a351402322c322800f03b617f43ce82ed002605541f7804b23a6069c29982730f86152412f8a11252227d40c64013802240fc493816d113e0814039808506a6136c09584b28023249c00287cd02e20d6c12d81a9009e07f40d08851114500360f8810b000e0c8442382ed001e076c0c4800b0d7217f400681b10dda48647ae822e801b07c40858115000a21143ff81b700aa08240038321001e211c176880b03b6062400586b90bfa0164294836f001a05541f7804b2432128c7aa8f5d0ee226bc4eb8ac5157208bc154911f19020c6c00e400d800a015442287ff00b214a481f884705da1d8c00781db0016001c0c48073001a04ac12f843529824f02007c10b000e0014190885d05da062400586b90f3a219c00781b11d2e05fc51a400f829a0012005c0cf05da0454003800b001e06c40088155036e0c8402780130412005c0f8810b000e06240ed83ef009612942fd88670a520dbc24288d724da275c4ed88ff14e635147038a2d225200ba009c927000e00143e6817106b606840f188a30c3e03644284011801e249c003800502da02ac81f80ff0416066c0e385f50a020aec2958144801f001426485130ec6211409a84f1038222d2005c007014a0012003c005000e1f140848829038e087c04b82ed0442076c07081130412023c0058155001e06c42b3803d0a51003e00280070f8a042441481c7043e1a8c07d400b83b6070c0e880270382486c29481b10a66121404a4007908e001a004c8830361001e0038005124e00243b1884502f20202004c00500f6001e00382090a520bb41188155000a00240ed800b0362159c078400b8012183433781f9000a400c0504009800e00140ca819f009206d404c4007800a1f341ad80130126249c97188a50bea002a002c847000e05ec0048181000a0914493800f002246cc42481fd1116401c296874902da068a008c927048a20443ae817b03021fd443e805d11f60de426184bd0be615f4060400f800a001c408815b00720a3c0f091630465001e085800705da003c0d886ed000a00240c486b90bfa04f43ae8811036e197429f8a431d162934282868f044e090c2b79308801f00140ad8209000e00240c4852905da04f403481db06de06dc81f81f1021609a424285fd001a05541f78b35191e275c3ab8d451b1227b48dd809e801b) (ReplayFast.packedGroup 5 0x4600484bb09fe02a406a8200801b001c0058003207e06dc1768011031200340d885fb00be0064009883310b22414087820e8027042c005800d0362006437681890d72067c0ca8529001200740ec801304863ab47434013801600140cf8009032a0764001801314720da41078239288a06f401b817726fe07f40218b2d09ae16040e340138012026c00982250392071c10e82210ff2161c0fd401d8016001c08581f10d7217ec0048763199a1eec0b0853305f63f8c7f040198016067c0ca800901c60764073400d8016067c0ca800900fe055c0df809b10b21c142a89163021a27e4006878f037900460058005033e065400480030ec6030c00880f303ce076401680908027002c03a80c88013002c5e8810b000e04540db8013003a002c0048181223a06c400c81db002606dc1768003041205ec0e88155009604641f78561199e035c23f80dc8033001c08580050026000c07581b70012045400c801d831217f43d7401980162a1c11a401380160564004c1f10216001c17681151002000c1048529001206240db8321003217f435c92eb00262ae455988a90ea21d4c0538229194a3d7469986f10de6201489386310dd6022402980b501be17244df807d233223a42174019800a001c0858009031204540db800301d60bb400c81b11e261adc00e810b000e14a400181151002082411481b7020a06240ed836f090a006c28c8ca51d861d443a9912700ca4b4c14c83ce803b00140058763032a067c0458a3906d2034200cc0050016000c07587630992081c45a4009800e042c00c8003207e06dc29482ed022a2004104800903621bb43018105045200740ed90571a2e2b1c3a887531bb6019483f401d800e042c0f88115100206c429482ed033e030c0aa801d00d6333c56281171b1201b437c401d800e042c0f8852905da0454400847f0f2a0694036810f02750026002800301d6002200cc00b0a520bb4077836f0016001400180eb001206c407781db090a12ec0db82090ec613fc0b48155009604641f7807911ae035c7618641158e00ec1c740098016000c103911c8007002c5e880050016011400381f102160bb400c8295022a000c004801d03b6007c0c485fd0d724bac55c8abb156632947ae8f0f1a76280474081ff036e0c84893801301d218c43a9899f1446123c0c380610955007e005805b00110076005810b0032071414080b7003a11fc0c48435026e06c2004c10b0006045400481890bfa1ae4003810b031231e40db400980160014294800305da007c0ed848502e2054c062800902a9007e00580050146032a001c00302b2002a00ec00b05fe0712001c2ed0a52)) (q (ReplayFast.packedGroup 4 0x6c4000800903a2055408c8ccf08fe03e2006c00b02b20002003c00b000a00040bd800903560c040cf81bb09264edc5668fb101a606440948024800b002c000817b030200248c78eb1223a086411584a88003217408582ed0a5200340ed848506de000c0028011031217f40db80071eba376c5138015040a05b400081b100623a7c0878340800314a4176800d03b600140088189090a06dc2fe836f000e289c00a8003207e002433b800119e2004a00ac10b002a07c424280071d863d7435c85fd00121db4001820902aa0fbc74f862b252202cc2848261065d001e003810b03e22ae45638cdb02c20bea009c00b001a001429482ed03b600440098003207e00243b18677040a05b403980010256196c0b18017004205d412181c1032638d4a3585ab29c21fe4171803e802f002c03a812b0cb6000c10a93c10b022cb2009c10b0016000c10481b7207e062435c80090ec607d43c98e3b0a0a14cc00b815523a6351c90c4011801600240018209024a05542b3811f036100160058007000a00340ed82ed0a5200240018209025e06c40db903f002206242fd805f00363d74761894f02aa004c40d8cf1103a0102009c16d031217ec004801309a2090c64f81ca8027002c0b6818900121d8c00981c1010613c416886b724662502009ccad0015) (ReplayFast.packedGroup 2 0xb00120014000802b000e04b467881811d62033c0018763048a003c10685170b1205f4635400585da07c40858001030205ec00281b1000e076c00686ed0c0600440c486b9045e3d746ed912f02aa05b475181828023003400381db000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471334 : (runProg 6 (evenMask 217) (s2471334,get4 s2471334 0) p2471334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h64 h96 h100 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471334 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2764,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z778 112),Z3620,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨(R u96 Z1408 96),Z4080,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 Z294 7),Z2888,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z933,Z3787,Z933,Z933⟩,Z1545,(R u112 Z2268 112)⟩,⟨⟨Z463,(R (R Z3263 u123 123) u125 125),Z463,Z463⟩,⟨(R u70 Z1091 70),Z3925,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1684 65),(R u112 Z2411 112)⟩,⟨⟨Z612,Z3434,Z612,Z612⟩,⟨(R u121 Z1260 121),Z4001,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u117 Z1884 117),Z2568⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u117 Z2788 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z828 65),Z3661,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1431,(R Z4112 u100 100),Z1431,Z1431⟩,Z2117⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2909,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z973 u52 52),Z3835,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1569 96),Z2309⟩,⟨⟨Z496,(R u112 Z3307 112),Z496,Z496⟩,⟨(R u7 Z1126 7),Z3943,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1724,(R u112 Z2463 112)⟩,⟨⟨(R u6 Z644 6),Z3491,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1294 u58 58),(R Z4020 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1926,Z2607⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z872,Z3716,Z872,Z872⟩,⟨(R Z1476 u125 125),Z4133,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2168 u122 122)⟩,⟨⟨Z391,(R (R Z3100 u122 122) u123 123),Z391,Z391⟩,⟨Z998,Z3880,Z998,Z998⟩,(R u96 Z1620 96),Z2348⟩,⟨⟨Z527,Z3335,Z527,Z527⟩,⟨Z1170,Z3961,Z1170,Z1170⟩,Z1760,(R u112 Z2482 112)⟩,⟨⟨(R u70 Z679 70),Z3545,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1328,Z4039,Z1328,Z1328⟩,(R u7 Z1968 7),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2849,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z900,Z3756,Z900,Z900⟩,⟨(R u96 Z1510 96),Z4163,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2211⟩,⟨⟨Z431,(R (R Z3207 u122 122) u125 125),Z431,Z431⟩,⟨Z1041,Z3905,Z1041,Z1041⟩,(R u96 Z1639 96),(R u112 Z2371 112)⟩,⟨⟨Z575,Z3388,Z575,Z575⟩,⟨(R u57 Z1220 57),Z3981,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1812,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z721 71),Z3581,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1371 u123 123),(R Z4060 u60 60),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z2003 71),(R Z2699 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2768,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z795 1),Z3633,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1412 96),Z4086,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2892,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z942,Z3816,Z942,Z942⟩,Z1550,Z2280⟩,⟨⟨Z471,(R u96 Z3294 96),Z471,Z471⟩,⟨(R u70 Z1099 70),Z3931,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,(R u112 Z2415 112)⟩,⟨⟨Z619,Z3441,Z619,Z619⟩,⟨Z1271,Z4007,Z1271,Z1271⟩,(R u117 Z1892 117),Z2577⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2793,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z835 65),Z3680,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1451 u61 61),Z4117,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2135⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z977 u52 52),Z3841,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1573,Z2317⟩,⟨⟨Z506,Z3317,Z506,Z506⟩,⟨(R u71 Z1139 71),Z3947,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1741 u100 100),(R u112 Z2467 112)⟩,⟨⟨(R u6 Z651 6),Z3501,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1301,Z4025,Z1301,Z1301⟩,(R u70 Z1941 70),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨Z141,(R u117 Z2835 117),Z141,Z141⟩,⟨Z878,Z3722,Z878,Z878⟩,⟨(R Z1480 u125 125),Z4138,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2183⟩,⟨⟨(R u65 Z403 65),Z3158,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1002,Z3884,Z1002,Z1002⟩,(R u96 Z1625 96),(R u112 Z2357 112)⟩,⟨⟨(R Z549 u44 44),Z3351,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1189 u32 32),Z3967,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1772,(R u112 Z2486 112)⟩,⟨⟨(R u7 Z691 7),Z3563,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1336,(R Z4045 u60 60),Z1336,Z1336⟩,(R u7 Z1976 7),Z2677⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2862,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z907,Z3767,Z907,Z907⟩,⟨Z1514,Z4167,Z1514,Z1514⟩,(R Z2220 u123 123)⟩,⟨⟨Z440,Z3231,Z440,Z440⟩,⟨(R Z1051 u69 69),Z3909,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z579,Z3408,Z579,Z579⟩,⟨(R u57 Z1229 57),Z3985,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1823 u44 44) u52 52),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u71 Z729 71),Z3586,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1375,(R Z4065 u100 100),Z1375,Z1375⟩,Z2017,(R u117 Z2732 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2780 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z806 1),Z3644,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1416,(R Z4102 u100 100),Z1416,Z1416⟩,(R u121 Z2098 121)⟩,⟨⟨(R u71 Z308 71),Z2898,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z949,Z3825,Z949,Z949⟩,(R Z1558 u32 32),(R Z2299 u61 61)⟩,⟨⟨Z477,(R u112 Z3298 112),Z477,Z477⟩,⟨Z1105,Z3935,Z1105,Z1105⟩,Z1701,Z2420⟩,⟨⟨(R Z628 u69 69),Z3456,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1277,Z4011,Z1277,Z1277⟩,(R u6 Z1912 6),Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z849,Z3691,Z849,Z849⟩,⟨Z1457,Z4122,Z1457,Z1457⟩,(R Z2142 u58 58)⟩,⟨⟨Z368,(R u121 Z2943 121),Z368,Z368⟩,⟨Z984,Z3868,Z984,Z984⟩,Z1579,(R Z2326 u125 125)⟩,⟨⟨Z513,Z3321,Z513,Z513⟩,⟨(R u71 Z1148 71),Z3951,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1745 u100 100),(R u112 Z2472 112)⟩,⟨⟨(R u70 Z664 70),Z3510,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1312,Z4030,Z1312,Z1312⟩,(R u70 Z1949 70),Z2624⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2839,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z886,Z3737,Z886,Z886⟩,⟨Z1488,(R Z4150 u60 60),Z1488,Z1488⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u65 Z411 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3897,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1629 96),Z2361⟩,⟨⟨(R Z553 u44 44),Z3375,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1196,(R Z3973 u60 60),Z1196,Z1196⟩,Z1789,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z700 7),Z3569,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1346 u59 59),Z4049,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1988 71),Z2684⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z2880 u52 52) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z919,Z3775,Z919,Z919⟩,(R u96 Z1519 96),Z2252⟩,⟨⟨Z448,(R (R Z3237 u59 59) u61 61),Z448,Z448⟩,⟨(R u6 Z1069 6),(R Z3915 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1661,Z2396⟩,⟨⟨Z592,Z3415,Z592,Z592⟩,⟨(R u57 Z1235 57),(R Z3991 u100 100),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1857,Z2548⟩,⟨⟨Z739,Z3595,Z739,Z739⟩,⟨Z1389,Z4070,Z1389,Z1389⟩,Z2040,(R u117 Z2739 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2784 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z814,Z3654,Z814,Z814⟩,⟨(R u96 Z1420 96),(R Z4107 u100 100),(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u121 Z2106 121)⟩,⟨⟨(R u71 Z312 71),Z2904,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z953,Z3829,Z953,Z953⟩,(R u96 Z1564 96),Z2303⟩,⟨⟨Z484,(R u96 Z3303 96),Z484,Z484⟩,⟨(R u7 Z1118 7),Z3939,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,Z2425⟩,⟨⟨(R u6 Z635 6),Z3479,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1290,Z4015,Z1290,Z1290⟩,(R u6 Z1921 6),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2813,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z860,Z3710,Z860,Z860⟩,⟨Z1465,Z4128,Z1465,Z1465⟩,Z2161⟩,⟨⟨(R u1 Z377 1),Z3096,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z989,Z3876,Z989,Z989⟩,(R u96 Z1616 96),Z2335⟩,⟨⟨Z522,Z3327,Z522,Z522⟩,⟨(R u71 Z1155 71),Z3957,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,(R u112 Z2477 112)⟩,⟨⟨(R u70 Z673 70),Z3517,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1320 u122 122),Z4034,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1958,Z2639⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u117 Z2844 117),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z895,Z3746,Z895,Z895⟩,⟨Z1500,(R Z4155 u60 60),Z1500,Z1500⟩,Z2201⟩,⟨⟨Z424,Z3198,Z424,Z424⟩,⟨(R u117 Z1034 117),Z3901,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1635 96),(R u112 Z2366 112)⟩,⟨⟨Z560,Z3382,Z560,Z560⟩,⟨(R u96 Z1204 96),Z3977,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R Z1797 u100 100),(R Z2511 u53 53)⟩,⟨⟨(R u7 Z706 7),Z3575,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1350,Z4054,Z1350,Z1350⟩,(R u71 Z1997 71),(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z2884 u52 52) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z926,Z3782,Z926,Z926⟩,Z1525,Z2259⟩,⟨⟨Z454,(R (R Z3258 u123 123) u125 125),Z454,Z454⟩,⟨(R u6 Z1076 6),Z3919,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),(R Z2404 u48 48)⟩,⟨⟨(R Z602 u5 5),Z3425,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1252 121),Z3995,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1879,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u96 Z771 96),Z3606,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1404,Z4075,Z1404,Z1404⟩,Z2064,(R (R u117 Z2750 117) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2765,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 (R u96 Z781 96) 112),Z3621,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,⟨Z1409,Z4081,Z1409,Z1409⟩,(R u57 Z2076 57)⟩,⟨⟨(R u7 Z295 7),Z2889,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z935,Z3789,Z935,Z935⟩,Z1546,(R Z2273 u100 100)⟩,⟨⟨Z466,Z3291,Z466,Z466⟩,⟨(R u70 Z1093 70),Z3926,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1687,(R u112 Z2412 112)⟩,⟨⟨Z613,Z3436,Z613,Z613⟩,⟨(R u121 Z1261 121),Z4002,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u117 Z1886 117),Z2570⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2790,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z830 65),Z3663,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1434,Z4113,Z1434,Z1434⟩,Z2122⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2910,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z974 u52 52),Z3837,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1570 96),Z2311⟩,⟨⟨Z500,(R u96 Z3308 96),Z500,Z500⟩,⟨(R u7 Z1127 7),Z3944,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1725,(R u112 Z2464 112)⟩,⟨⟨(R u6 Z647 6),Z3495,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1295 u58 58),Z4021,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1935 70),Z2610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2829 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,Z3718,Z873,Z873⟩,⟨(R Z1477 u125 125),Z4134,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z396 65),(R (R Z3101 u122 122) u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z999,Z3881,Z999,Z999⟩,(R u96 Z1621 96),(R Z2351 u48 48)⟩,⟨⟨Z529,Z3337,Z529,Z529⟩,⟨Z1176,Z3962,Z1176,Z1176⟩,Z1763,(R u112 Z2483 112)⟩,⟨⟨Z682,Z3546,Z682,Z682⟩,⟨Z1330,Z4041,Z1330,Z1330⟩,(R u7 Z1971 7),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2850,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z902,Z3757,Z902,Z902⟩,⟨(R u96 Z1511 96),Z4164,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2214⟩,⟨⟨Z433,(R (R Z3209 u122 122) u125 125),Z433,Z433⟩,⟨(R u117 Z1043 117),Z3906,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1640,Z2372⟩,⟨⟨Z576,Z3390,Z576,Z576⟩,⟨(R u57 Z1223 57),Z3982,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1820 u44 44) u52 52),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u71 Z723 71),Z3582,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1372 u123 123),Z4061,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z2004 71),(R u117 Z2727 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2770,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z798 1),Z3635,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1413 96),(R Z4087 u60 60),(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 Z301 71),Z2895,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z945,Z3817,Z945,Z945⟩,Z1552,Z2283⟩,⟨⟨Z472,Z3295,Z472,Z472⟩,⟨(R u70 Z1100 70),Z3932,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1696,(R u112 Z2416 112)⟩,⟨⟨Z622,Z3443,Z622,Z622⟩,⟨Z1272,Z4008,Z1272,Z1272⟩,(R u117 Z1895 117),Z2579⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2794,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z840,Z3684,Z840,Z840⟩,⟨(R Z1452 u61 61),Z4119,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z978,Z3854,Z978,Z978⟩,Z1575,Z2320⟩,⟨⟨Z507,Z3318,Z507,Z507⟩,⟨(R u71 Z1142 71),Z3948,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1742 u100 100),(R u112 Z2468 112)⟩,⟨⟨(R u6 Z653 6),Z3505,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1303,Z4026,Z1303,Z1303⟩,(R u70 Z1944 70),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨Z161,(R u117 Z2836 117),Z161,Z161⟩,⟨Z880,Z3724,Z880,Z880⟩,⟨Z1481,Z4139,Z1481,Z1481⟩,Z2185⟩,⟨⟨(R u65 Z405 65),Z3178,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1003,Z3886,Z1003,Z1003⟩,(R u96 Z1626 96),(R u112 Z2358 112)⟩,⟨⟨(R Z550 u44 44),Z3352,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1190,Z3968,Z1190,Z1190⟩,Z1783,(R u112 Z2487 112)⟩,⟨⟨(R u7 Z694 7),Z3564,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1339,Z4046,Z1339,Z1339⟩,(R u7 Z1977 7),Z2678⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2863,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z911,Z3769,Z911,Z911⟩,Z1516,(R Z2221 u123 123)⟩,⟨⟨Z442,(R (R (R Z3232 u59 59) u61 61) u64 64),Z442,Z442⟩,⟨Z1057,Z3910,Z1057,Z1057⟩,(R u1 Z1653 1),Z2393⟩,⟨⟨Z580,Z3410,Z580,Z580⟩,⟨(R u57 Z1231 57),Z3986,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1824 u44 44) u52 52),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1377,Z4066,Z1377,Z1377⟩,Z2023,(R u117 Z2733 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2781 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z808 1),Z3645,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1417,(R Z4103 u100 100),Z1417,Z1417⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 Z309 71),Z2899,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z950,Z3826,Z950,Z950⟩,(R u96 Z1561 96),(R Z2300 u61 61)⟩,⟨⟨Z478,(R u96 Z3299 96),Z478,Z478⟩,⟨Z1110,Z3936,Z1110,Z1110⟩,Z1704,Z2421⟩,⟨⟨(R Z631 u69 69),Z3469,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1280,Z4012,Z1280,Z1280⟩,(R u6 Z1915 6),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z854,Z3696,Z854,Z854⟩,⟨Z1459,Z4123,Z1459,Z1459⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u1 Z370 1),(R u121 Z2944 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z986,Z3873,Z986,Z986⟩,Z1586,(R Z2327 u125 125)⟩,⟨⟨Z516,Z3322,Z516,Z516⟩,⟨(R u71 Z1150 71),Z3952,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,(R u112 Z2473 112)⟩,⟨⟨(R u70 Z667 70),Z3512,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1317 u122 122),Z4031,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1950 70),Z2626⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2840,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z889,Z3739,Z889,Z889⟩,⟨Z1490,Z4151,Z1490,Z1490⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u65 Z412 65),(R (R Z3182 u61 61) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3898,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1630 96),Z2362⟩,⟨⟨Z555,Z3376,Z555,Z555⟩,⟨(R u96 Z1198 96),(R Z3974 u60 60),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1794 u100 100),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z701 7),Z3570,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1347 u59 59),(R Z4051 u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1991 71),Z2686⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z2881 u52 52) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z921,Z3776,Z921,Z921⟩,(R u96 Z1520 96),Z2253⟩,⟨⟨Z450,Z3246,Z450,Z450⟩,⟨(R u6 Z1071 6),(R Z3916 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨Z596,Z3417,Z596,Z596⟩,⟨(R u121 Z1246 121),(R Z3992 u100 100),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1863,Z2551⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3596,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,⟨(R (R Z1400 u32 32) u60 60),Z4071,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,(R u112 Z2045 112),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2785 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z821 65),Z3656,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1421,(R Z4109 u100 100),Z1421,Z1421⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 Z313 71),Z2906,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z954,Z3830,Z954,Z954⟩,(R u96 Z1565 96),Z2304⟩,⟨⟨Z490,(R u112 Z3304 112),Z490,Z490⟩,⟨(R u7 Z1120 7),Z3940,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1715,Z2427⟩,⟨⟨(R u6 Z638 6),Z3486,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1291 u58 58),Z4016,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2814,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z863,Z3712,Z863,Z863⟩,⟨Z1466,(R Z4129 u60 60),Z1466,Z1466⟩,(R Z2164 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3097,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z990,Z3877,Z990,Z990⟩,(R u96 Z1617 96),Z2337⟩,⟨⟨Z524,Z3328,Z524,Z524⟩,⟨(R u71 Z1156 71),Z3958,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1751,(R u112 Z2478 112)⟩,⟨⟨(R u70 Z674 70),Z3519,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1321 u122 122),(R Z4036 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1962 7),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u117 Z2845 117),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z896,Z3749,Z896,Z896⟩,⟨(R Z1502 u32 32),Z4156,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2205⟩,⟨⟨Z425,Z3204,Z425,Z425⟩,⟨Z1035,Z3902,Z1035,Z1035⟩,(R u96 Z1636 96),(R u112 Z2367 112)⟩,⟨⟨Z564,Z3384,Z564,Z564⟩,⟨(R u96 Z1207 96),Z3978,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1800,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z714 71),Z3577,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1359,Z4056,Z1359,Z1359⟩,(R u71 Z1999 71),(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z2885 u52 52) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z928,Z3783,Z928,Z928⟩,Z1526,(R u112 Z2261 112)⟩,⟨⟨Z457,(R (R Z3259 u123 123) u125 125),Z457,Z457⟩,⟨(R u6 Z1077 6),Z3920,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),(R Z2406 u48 48)⟩,⟨⟨(R Z604 u5 5),Z3427,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u121 Z1255 121),Z3996,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1880,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u112 Z772 112),Z3610,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1405,Z4076,Z1405,Z1405⟩,(R u57 Z2067 57),(R (R u117 Z2751 117) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2766,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 (R u96 Z784 96) 112),Z3623,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,⟨Z1410,Z4083,Z1410,Z1410⟩,(R u57 Z2078 57)⟩,⟨⟨(R u7 Z296 7),Z2890,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z937,Z3791,Z937,Z937⟩,Z1547,Z2276⟩,⟨⟨Z468,Z3292,Z468,Z468⟩,⟨(R u70 Z1095 70),Z3927,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,(R u112 Z2413 112)⟩,⟨⟨Z616,Z3437,Z616,Z616⟩,⟨Z1263,Z4003,Z1263,Z1263⟩,Z1889,Z2571⟩⟩,⟨⟨⟨Z35,Z2791,Z35,Z35⟩,⟨(R u65 Z832 65),Z3670,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1440,Z4114,Z1440,Z1440⟩,Z2124⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2911,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z975 u52 52),Z3839,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1571,Z2313⟩,⟨⟨Z503,(R u112 (R u96 Z3309 96) 112),Z503,Z503⟩,⟨(R u7 Z1129 7),Z3945,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1727,(R u112 Z2465 112)⟩,⟨⟨(R u6 Z648 6),Z3498,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1296,Z4022,Z1296,Z1296⟩,(R u70 Z1938 70),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u117 Z2833 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,Z3719,Z875,Z875⟩,⟨(R Z1478 u125 125),Z4136,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170⟩,⟨⟨(R u65 Z399 65),(R (R Z3102 u122 122) u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1000,Z3882,Z1000,Z1000⟩,(R u96 Z1623 96),(R Z2353 u48 48)⟩,⟨⟨Z530,Z3339,Z530,Z530⟩,⟨(R Z1184 u32 32),Z3965,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1768,(R u112 Z2484 112)⟩,⟨⟨Z686,Z3547,Z686,Z686⟩,⟨Z1333,Z4042,Z1333,Z1333⟩,(R u7 Z1973 7),Z2674⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2857,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z903,Z3763,Z903,Z903⟩,⟨Z1512,(R Z4165 u60 60),Z1512,Z1512⟩,(R Z2217 u123 123)⟩,⟨⟨Z434,(R Z3210 u122 122),Z434,Z434⟩,⟨(R u117 Z1045 117),Z3907,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u1 Z1644 1),Z2374⟩,⟨⟨Z577,Z3403,Z577,Z577⟩,⟨(R u57 Z1225 57),Z3983,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1821 u44 44),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z726 71),Z3583,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1373 u123 123),Z4062,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2005,(R u117 Z2729 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2771,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),Z3641,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1414 96),Z4088,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 Z2093 121)⟩,⟨⟨(R u71 Z302 71),Z2896,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z947,Z3823,Z947,Z947⟩,Z1553,Z2289⟩,⟨⟨Z473,(R u112 Z3296 112),Z473,Z473⟩,⟨(R u70 Z1102 70),(R Z3933 u60 60),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,(R u112 Z2418 112)⟩,⟨⟨Z625,Z3445,Z625,Z625⟩,⟨Z1274,(R Z4009 u60 60),Z1274,Z1274⟩,(R Z1900 u69 69),Z2580⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2796,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z845,Z3689,Z845,Z845⟩,⟨(R Z1453 u61 61),(R Z4120 u60 60),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z981,Z3861,Z981,Z981⟩,Z1576,(R Z2323 u125 125)⟩,⟨⟨Z510,Z3319,Z510,Z510⟩,⟨(R u71 Z1144 71),Z3949,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1743 u100 100),(R u112 Z2470 112)⟩,⟨⟨Z656,Z3508,Z656,Z656⟩,⟨Z1307,Z4028,Z1307,Z1307⟩,(R u70 Z1946 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨Z162,Z2837,Z162,Z162⟩,⟨Z882,Z3733,Z882,Z882⟩,⟨Z1486,Z4147,Z1486,Z1486⟩,Z2188⟩,⟨⟨(R u65 Z408 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1004,Z3895,Z1004,Z1004⟩,(R u96 Z1627 96),(R u112 Z2359 112)⟩,⟨⟨(R Z551 u44 44),Z3372,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u96 Z1191 96),Z3971,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1784,Z2488⟩,⟨⟨(R u7 Z695 7),Z3566,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1344 u59 59),Z4047,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1978 7),Z2680⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2869,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z913,Z3773,Z913,Z913⟩,Z1517,(R Z2222 u123 123)⟩,⟨⟨Z443,(R (R (R Z3233 u59 59) u61 61) u64 64),Z443,Z443⟩,⟨(R u6 Z1063 6),Z3911,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),Z2394⟩,⟨⟨Z583,Z3412,Z583,Z583⟩,⟨(R u57 Z1232 57),Z3987,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1825 u44 44) u52 52),Z2541⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1378,Z4067,Z1378,Z1378⟩,(R Z2033 u48 48),(R u117 Z2736 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2782 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z809 1),Z3652,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u96 Z1418 96),(R Z4104 u100 100),(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u121 Z2102 121)⟩,⟨⟨(R u71 Z310 71),Z2901,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z951,Z3827,Z951,Z951⟩,(R u96 Z1562 96),(R Z2301 u61 61)⟩,⟨⟨Z480,(R u112 (R u96 Z3300 96) 112),Z480,Z480⟩,⟨(R u7 Z1113 7),Z3937,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1705,Z2422⟩,⟨⟨(R Z632 u69 69),Z3470,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1281,Z4013,Z1281,Z1281⟩,(R u6 Z1918 6),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2811,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z856,Z3707,Z856,Z856⟩,⟨Z1460,Z4125,Z1460,Z1460⟩,Z2156⟩,⟨⟨(R u1 Z373 1),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z987,Z3874,Z987,Z987⟩,(R u96 Z1614 96),(R Z2328 u125 125)⟩,⟨⟨Z519,Z3323,Z519,Z519⟩,⟨(R u71 Z1152 71),(R Z3955 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1747,(R u112 Z2474 112)⟩,⟨⟨(R u70 Z668 70),Z3514,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1318 u122 122),Z4032,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1951 70),Z2627⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2841,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z892,Z3742,Z892,Z892⟩,⟨Z1491,Z4152,Z1491,Z1491⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z417,(R (R Z3183 u58 58) u61 61),Z417,Z417⟩,⟨Z1031,Z3899,Z1031,Z1031⟩,(R u96 Z1633 96),Z2363⟩,⟨⟨Z556,Z3378,Z556,Z556⟩,⟨(R u96 Z1200 96),Z3975,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1795 u100 100),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z703 7),Z3572,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1348 u59 59),Z4052,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1993 71),Z2688⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2882 u52 52),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z924,Z3778,Z924,Z924⟩,(R u96 Z1522 96),(R u112 Z2255 112)⟩,⟨⟨Z451,Z3247,Z451,Z451⟩,⟨(R u6 Z1073 6),Z3917,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z599,Z3422,Z599,Z599⟩,⟨(R u121 Z1249 121),Z3993,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R Z1875 u5 5) u53 53),Z2560⟩,⟨⟨(R u96 Z768 96),Z3599,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1402 96),Z4073,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u112 Z2051 112),(R (R u117 Z2747 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u117 Z2786 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z824 65),Z3658,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1425,(R (R Z4110 u60 60) u100 100),Z1425,Z1425⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2907,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z962,Z3831,Z962,Z962⟩,(R u96 Z1566 96),Z2306⟩,⟨⟨Z493,(R u96 Z3305 96),Z493,Z493⟩,⟨(R u7 Z1122 7),Z3941,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1716,Z2434⟩,⟨⟨(R u6 Z641 6),Z3488,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1292 u58 58),Z4017,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),Z2594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2815,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z866,Z3713,Z866,Z866⟩,⟨Z1468,Z4130,Z1468,Z1468⟩,(R Z2166 u122 122)⟩,⟨⟨(R u1 Z383 1),Z3098,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z992,Z3878,Z992,Z992⟩,(R u96 Z1618 96),Z2339⟩,⟨⟨Z525,Z3331,Z525,Z525⟩,⟨Z1158,Z3959,Z1158,Z1158⟩,Z1752,(R u112 Z2479 112)⟩,⟨⟨(R u70 Z676 70),Z3521,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1322,Z4037,Z1322,Z1322⟩,(R u7 Z1965 7),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u117 Z2846 117),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z897,Z3753,Z897,Z897⟩,⟨(R u96 Z1508 96),Z4157,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2207⟩,⟨⟨Z427,(R (R Z3205 u122 122) u125 125),Z427,Z427⟩,⟨(R u117 Z1037 117),Z3903,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u96 Z1637 96),(R u112 Z2368 112)⟩,⟨⟨Z568,Z3385,Z568,Z568⟩,⟨Z1212,Z3979,Z1212,Z1212⟩,Z1803,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u71 Z717 71),Z3578,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1365,Z4057,Z1365,Z1365⟩,(R u71 Z2000 71),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2886,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z929,Z3784,Z929,Z929⟩,Z1532,(R u112 Z2262 112)⟩,⟨⟨Z459,(R (R Z3260 u123 123) u125 125),Z459,Z459⟩,⟨(R u70 Z1086 70),Z3921,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1681 65),(R u112 Z2409 112)⟩,⟨⟨Z609,Z3432,Z609,Z609⟩,⟨(R u121 Z1257 121),Z3997,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u117 Z1881 117),(R Z2566 u58 58)⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3611,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,⟨(R u96 Z1406 96),(R Z4078 u100 100),(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u57 Z2070 57),(R (R u117 Z2752 117) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2767,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z792,Z3632,Z792,Z792⟩,⟨Z1411,Z4084,Z1411,Z1411⟩,(R u57 Z2080 57)⟩,⟨⟨(R u7 Z297 7),Z2891,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z939,Z3792,Z939,Z939⟩,Z1549,Z2277⟩,⟨⟨Z469,(R u112 Z3293 112),Z469,Z469⟩,⟨(R u70 Z1097 70),Z3928,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1694,(R u112 Z2414 112)⟩,⟨⟨Z618,Z3439,Z618,Z618⟩,⟨Z1269,Z4004,Z1269,Z1269⟩,(R u117 Z1890 117),Z2573⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2792,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z834 65),Z3677,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1450 u61 61),Z4116,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2126⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z976 u52 52),Z3840,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1572,Z2315⟩,⟨⟨Z504,(R u112 (R u96 Z3310 96) 112),Z504,Z504⟩,⟨(R u7 Z1130 7),Z3946,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,(R u112 Z2466 112)⟩,⟨⟨(R u6 Z650 6),Z3500,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1297,Z4023,Z1297,Z1297⟩,(R u70 Z1940 70),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u117 Z2834 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z876,Z3721,Z876,Z876⟩,⟨(R Z1479 u125 125),(R Z4137 u60 60),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2181⟩,⟨⟨(R u65 Z402 65),(R Z3104 u122 122),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1001,Z3883,Z1001,Z1001⟩,(R u96 Z1624 96),(R u112 Z2356 112)⟩,⟨⟨Z533,Z3341,Z533,Z533⟩,⟨(R Z1187 u32 32),Z3966,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1769,(R u112 Z2485 112)⟩,⟨⟨(R u7 Z688 7),Z3550,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1334,Z4044,Z1334,Z1334⟩,(R u7 Z1974 7),Z2675⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2859,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z905,Z3765,Z905,Z905⟩,⟨Z1513,(R Z4166 u60 60),Z1513,Z1513⟩,(R Z2219 u123 123)⟩,⟨⟨Z437,Z3211,Z437,Z437⟩,⟨(R u117 Z1048 117),Z3908,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z578,Z3407,Z578,Z578⟩,⟨(R u57 Z1226 57),Z3984,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1822 u52 52),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z727 71),Z3585,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1374 u123 123),Z4063,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2011,(R u117 Z2730 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2776 u53 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z804 1),Z3642,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1415,Z4089,Z1415,Z1415⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 Z303 71),Z2897,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z948,Z3824,Z948,Z948⟩,(R Z1555 u32 32),(R Z2297 u61 61)⟩,⟨⟨Z474,(R u96 Z3297 96),Z474,Z474⟩,⟨(R u70 Z1103 70),(R Z3934 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1699,Z2419⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1275,(R Z4010 u60 60),Z1275,Z1275⟩,Z1905,Z2583⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2797,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z847,Z3690,Z847,Z847⟩,⟨(R Z1454 u61 61),Z4121,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z2942 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z983,Z3866,Z983,Z983⟩,Z1578,(R Z2325 u125 125)⟩,⟨⟨Z512,Z3320,Z512,Z512⟩,⟨(R u71 Z1146 71),Z3950,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,(R u112 Z2471 112)⟩,⟨⟨(R u70 Z661 70),Z3509,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1309,(R Z4029 u60 60),Z1309,Z1309⟩,(R u70 Z1947 70),Z2623⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2838,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z884,Z3735,Z884,Z884⟩,⟨Z1487,Z4149,Z1487,Z1487⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u65 Z409 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1015,Z3896,Z1015,Z1015⟩,(R u96 Z1628 96),Z2360⟩,⟨⟨(R Z552 u44 44),Z3373,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u96 Z1194 96),Z3972,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1786,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z697 7),Z3568,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1345 u59 59),Z4048,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1979,Z2682⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2875,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z916,Z3774,Z916,Z916⟩,(R u96 Z1518 96),(R u112 Z2250 112)⟩,⟨⟨Z446,(R (R (R Z3234 u59 59) u61 61) u64 64),Z446,Z446⟩,⟨(R u6 Z1067 6),Z3912,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨Z590,Z3413,Z590,Z590⟩,⟨(R u57 Z1234 57),Z3988,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2547⟩,⟨⟨Z735,Z3593,Z735,Z735⟩,⟨Z1383,Z4068,Z1383,Z1383⟩,(R Z2035 u48 48),(R u117 Z2738 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2783 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z811 1),Z3653,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1419 96),(R Z4106 u100 100),(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u121 Z2104 121)⟩,⟨⟨(R u71 Z311 71),Z2902,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z952,Z3828,Z952,Z952⟩,(R u96 Z1563 96),(R Z2302 u61 61)⟩,⟨⟨Z481,(R u112 Z3302 112),Z481,Z481⟩,⟨(R u7 Z1116 7),Z3938,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1707,Z2424⟩,⟨⟨Z633,Z3472,Z633,Z633⟩,⟨Z1283,Z4014,Z1283,Z1283⟩,(R u6 Z1920 6),(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z88,Z2812,Z88,Z88⟩,⟨Z858,Z3708,Z858,Z858⟩,⟨Z1462,Z4126,Z1462,Z1462⟩,Z2158⟩,⟨⟨(R u1 Z376 1),Z3095,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z988,Z3875,Z988,Z988⟩,(R u96 Z1615 96),Z2329⟩,⟨⟨Z521,Z3325,Z521,Z521⟩,⟨(R u71 Z1153 71),(R Z3956 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1748,(R u112 Z2476 112)⟩,⟨⟨(R u70 Z670 70),Z3515,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1319 u122 122),Z4033,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1952,Z2630⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u117 Z2843 117),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z894,Z3743,Z894,Z894⟩,⟨Z1499,Z4154,Z1499,Z1499⟩,(R Z2196 u59 59)⟩,⟨⟨Z421,(R (R Z3184 u58 58) u64 64),Z421,Z421⟩,⟨Z1032,Z3900,Z1032,Z1032⟩,(R u96 Z1634 96),Z2365⟩,⟨⟨Z557,Z3380,Z557,Z557⟩,⟨Z1202,Z3976,Z1202,Z1202⟩,(R Z1796 u100 100),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z704 7),Z3574,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1349,Z4053,Z1349,Z1349⟩,(R u71 Z1994 71),Z2691⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2883 u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z925,Z3780,Z925,Z925⟩,(R u96 Z1523 96),(R u112 Z2256 112)⟩,⟨⟨Z453,Z3257,Z453,Z453⟩,⟨(R u6 Z1074 6),Z3918,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1675 65),Z2401⟩,⟨⟨(R Z601 u5 5),Z3424,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1251 121),Z3994,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u112 Z769 112),Z3602,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1403,(R Z4074 u60 60),Z1403,Z1403⟩,(R Z2060 u100 100),(R (R u117 Z2748 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 Z2787 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z826 65),Z3660,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1428,(R Z4111 u100 100),Z1428,Z1428⟩,Z2112⟩,⟨⟨Z315,Z2908,Z315,Z315⟩,⟨Z963,Z3833,Z963,Z963⟩,(R u96 Z1567 96),Z2307⟩,⟨⟨Z495,(R u112 (R u96 Z3306 96) 112),Z495,Z495⟩,⟨(R u7 Z1124 7),Z3942,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1718,(R u112 Z2462 112)⟩,⟨⟨(R u6 Z642 6),Z3489,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1293 u58 58),Z4018,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),Z2606⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z868,Z3715,Z868,Z868⟩,⟨Z1471,Z4131,Z1471,Z1471⟩,(R Z2167 u122 122)⟩,⟨⟨(R u1 Z386 1),(R (R Z3099 u122 122) u123 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z996,Z3879,Z996,Z996⟩,(R u96 Z1619 96),Z2346⟩,⟨⟨Z526,Z3333,Z526,Z526⟩,⟨Z1163,Z3960,Z1163,Z1163⟩,Z1754,(R u112 Z2480 112)⟩,⟨⟨(R u70 Z677 70),Z3524,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1327,Z4038,Z1327,Z1327⟩,(R u7 Z1967 7),Z2643⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u117 Z2847 117),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z898,Z3754,Z898,Z898⟩,⟨(R u96 Z1509 96),(R Z4162 u60 60),(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2209⟩,⟨⟨Z428,(R (R Z3206 u122 122) u125 125),Z428,Z428⟩,⟨(R u117 Z1039 117),Z3904,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u96 Z1638 96),(R u112 Z2369 112)⟩,⟨⟨Z574,Z3386,Z574,Z574⟩,⟨Z1216,Z3980,Z1216,Z1216⟩,Z1806,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1370 u123 123),Z4059,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z2002 71),(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2887,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z931,Z3786,Z931,Z931⟩,Z1534,Z2265⟩,⟨⟨Z460,(R Z3261 u125 125),Z460,Z460⟩,⟨(R u70 Z1089 70),Z3922,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),(R u112 Z2410 112)⟩,⟨⟨Z610,Z3433,Z610,Z610⟩,⟨(R u121 Z1258 121),Z3998,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1883,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u96 Z777 96),Z3613,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1407 96),Z4079,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2072 57),Z2753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471334 ok2471334)
